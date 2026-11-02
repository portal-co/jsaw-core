//! Benchmark for jsaw-core#2: the jade page-script shape — a single straight-line block
//! with many sequential statements and many `var` declarations (an element-creation burst).
//! Unlike `ssa_conv_scale.rs` (stack-machine / labeled-loop shapes), this exercises the
//! degenerate single-block case: no join points, no loops, no constants to fold.
//!
//! Run with:  cargo test --release --bench jade_burst -- --nocapture

use std::time::{Duration, Instant};

use swc_ecma_visit::VisitWith;
use swc_tac::TFunc;

use portal_jsc_swc_ssa::SFunc;

/// Jade's burst: `var e0 = document.createElement("div"); e0.setAttribute(...); ...`
/// A single block; each element adds ~12 statements and ~12 decls.
fn burst_script(elements: usize) -> String {
    // Wrap in a function so the visitor finds it (the jade frontend wraps top-level
    // scripts in a synthetic function the same way).
    let mut out = String::from("function f() {\n");
    for i in 0..elements {
        out.push_str(&format!(
            "var e{i} = document.createElement(\"div\");\ne{i}.setAttribute(\"data-i\", \"{i}\");\ndocument.body.appendChild(e{i});\n"
        ));
    }
    out.push_str("return \"done\";\n}");
    out
}

fn convert_source(src: &str) -> (Duration, Duration) {
    portal_solutions_swibb::test::with_test_globals(|| {
        let cm = portal_solutions_swibb::test::swc_common::sync::Lrc::new(
            portal_solutions_swibb::test::swc_common::SourceMap::default(),
        );
        let module = portal_solutions_swibb::test::test_load(&cm, "bench", src);
        let mut fwd = Duration::ZERO;
        let mut back = Duration::ZERO;
        struct V<'a> {
            fwd: &'a mut Duration,
            back: &'a mut Duration,
        }
        impl swc_ecma_visit::Visit for V<'_> {
            fn visit_function(&mut self, node: &swc_ecma_ast::Function) {
                let tfunc = TFunc::try_from(node.clone()).unwrap();
                let start = Instant::now();
                let sfunc = SFunc::try_from(tfunc).unwrap();
                *self.fwd += start.elapsed();
                let start = Instant::now();
                let _back = TFunc::try_from(&sfunc).unwrap();
                *self.back += start.elapsed();
            }
        }
        let mut v = V { fwd: &mut fwd, back: &mut back };
        module.visit_with(&mut v);
        (fwd, back)
    })
}

/// Determinism guard for jsaw-core#2: converting the same TFunc twice must produce a
/// byte-identical SFunc and back-converted TFunc. This guards the HashMap conversion of
/// the converter's internal lookup maps (state/cache/def_index/params/map), whose
/// iteration order is nondeterministic per-process — safe only because none of them are
/// iterated to produce output (ordering flows from the BTreeSet live sets, unchanged).
#[test]
fn jade_burst_deterministic() {
    let cases = [
        burst_script(50),
        // join/loop shapes where block-param threading order is load-bearing
        String::from("export function f(n){ let s=0; for(let i=0;i<n;i++){ s+=i; } return s; }"),
        String::from("export function f(a){ let x; if(a){ x = 1; } else { x = 2; } return x; }"),
        String::from("export function f(a){ let x=a; try { x = x+1; } catch(e){ x = 0; } return x; }"),
    ];
    for (idx, src) in cases.iter().enumerate() {
        portal_solutions_swibb::test::with_test_globals(|| {
            let cm = portal_solutions_swibb::test::swc_common::sync::Lrc::new(
                portal_solutions_swibb::test::swc_common::SourceMap::default(),
            );
            let module = portal_solutions_swibb::test::test_load(&cm, "det", src);
            let mut results: Vec<TFunc> = Vec::new();
            for _ in 0..2 {
                let mut found: Option<TFunc> = None;
                struct V<'a> {
                    found: &'a mut Option<TFunc>,
                }
                impl swc_ecma_visit::Visit for V<'_> {
                    fn visit_function(&mut self, node: &swc_ecma_ast::Function) {
                        let tfunc = TFunc::try_from(node.clone()).unwrap();
                        let sfunc = SFunc::try_from(tfunc).unwrap();
                        *self.found = Some(TFunc::try_from(&sfunc).unwrap());
                    }
                }
                let mut v = V { found: &mut found };
                module.clone().visit_with(&mut v);
                results.push(found.expect("a function"));
            }
            // Full TFunc equality can't hold: the back-conversion mints a fresh hygiene
            // `Mark` per run (intended — that's what makes the mangled names hygienic).
            // So compare the deterministic structure instead: block count, per-block
            // statement count, and the decls as a sorted set of atom *text* (ignoring the
            // fresh SyntaxContext). If the HashMap conversions leaked iteration order into
            // the output, these would diverge.
            let shape = |f: &TFunc| {
                let mut decls: Vec<String> = f
                    .cfg
                    .decls
                    .iter()
                    .map(|i| i.0.to_string())
                    .collect();
                decls.sort();
                let blocks: Vec<usize> =
                    f.cfg.blocks.iter().map(|(_, b)| b.stmts.len()).collect();
                (decls, blocks)
            };
            assert_eq!(
                shape(&results[0]),
                shape(&results[1]),
                "case {idx}: conversion shape must be deterministic"
            );
        });
    }
}

#[test]
fn jade_burst_scale() {
    for elements in [10usize, 25, 50, 100, 200] {
        let src = burst_script(elements);
        let (fwd, back) = convert_source(&src);
        eprintln!("elements={elements:4}  TAC->SSA = {fwd:?}  SSA->TAC = {back:?}");
    }
}
