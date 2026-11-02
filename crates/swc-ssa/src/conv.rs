//! Conversion from TAC (Three-Address Code) to SSA (Static Single Assignment).
//!
//! This module handles the transformation from TAC to SSA form. The conversion
//! process uses block parameters instead of traditional φ-functions to represent
//! merging values at control flow join points.
//!
//! # Conversion Process
//!
//! The conversion involves:
//! 1. Computing dominance information for the CFG
//! 2. Identifying variables that need SSA treatment
//! 3. Creating block parameters at control flow merge points
//! 4. Threading SSA values through the control flow graph
//! 5. Converting assignments to SSA form with versioned identifiers
//!
//! # Block Parameters vs Phi Functions
//!
//! Instead of inserting φ-functions at merge points, this implementation uses
//! block parameters. When jumping to a block, predecessors pass arguments for
//! the block's parameters, naturally handling the merging of values.
//!
//! # Key Type
//!
//! [`ToSSAConverter`] - The main converter maintaining state during transformation

use crate::*;
use log;

/// Converter for transforming TAC to SSA representation.
///
/// This struct maintains the conversion state as it transforms TAC blocks
/// to SSA form, tracking variable versions and block mappings.
///
/// # Fields
///
/// - `map`: Mapping from TAC blocks to SSA blocks
/// - `all`: Set of all variables in scope
/// - `undef`: A special "undefined" value used for uninitialized variables
/// - `params`: Mapping from function parameter identifiers to their SSA block
///   param values in the function entry block. This is needed so that uses of
///   parameter names inside the body resolve to the correct `SValue::Param`
///   rather than falling through to `SValue::LoadId`.
/// - `domtree`: Dominance tree for the CFG
#[non_exhaustive]
pub struct ToSSAConverter {
    /// Mapping from TAC block IDs to SSA block IDs
    pub map: HashMap<swc_tac::TBlockId, crate::SBlockId>,
    /// Set of all variables encountered
    pub all: BTreeSet<Ident>,
    /// Special undefined value for uninitialized variables
    pub undef: SValueId,
    /// Function parameter name → entry-block SSA param value.
    ///
    /// Parameters are not in `all` / `decls` (they are classified as externs
    /// by the TAC layer), so without this map a reference to a parameter name
    /// would not be found in `state` and `load()` would emit a `LoadId` —
    /// a raw by-name load — instead of the proper block-param `SValueId`.
    pub params: HashMap<Ident, SValueId>,
    /// Identifier → its single SSA_LIKE definition item, pre-indexed once.
    ///
    /// `load()` consults this in place of `TCfg::def`, which re-scans every
    /// statement of every block on each call. For the generated stack-machine
    /// functions jsaw feeds here (thousands of statements), that linear scan
    /// per load made conversion quadratic in statement count. Semantics match
    /// `def()`: the first SSA_LIKE statement assigning the identifier wins.
    pub def_index: HashMap<Ident, swc_tac::Item<Ident, TFunc>>,
    /// Per-block liveness over `all`. Only variables live at a block's entry
    /// are threaded through incoming edges as block-params / jump args; this
    /// is what keeps the generated labelled-loop functions from threading the
    /// full declaration set through every block and catch shim.
    pub liveness: crate::live::Liveness,
    /// Parameters captured by a nested closure. They bypass the `params`
    /// shortcut in `load()` so every read routes through a by-name `LoadId`
    /// (the runtime context), matching the writes a nested closure performs
    /// and the entry shim's `StoreId` seeding.
    pub captured_params: BTreeSet<Ident>,
    /// The TAC function-entry block. Its SSA params are always the full
    /// `decls` set (the entry shim jumps to it with that many args), so it is
    /// exempt from liveness-bounded params.
    pub function_entry: swc_tac::TBlockId,
    // /// Dominance tree for control flow analysis
    // pub domtree: BTreeMap<Option<swc_tac::TBlockId>, swc_tac::TBlockId>,
}
/// An O(log n) [`ItemGetter`] view over a pre-indexed definition map.
///
/// `swc_tac`'s own `ItemGetter for TCfg` resolves through `TCfg::def`, a
/// whole-body statement scan. Inside the TAC→SSA converter that scan runs
/// once per `load()`, which is quadratic on the generated stack-machine
/// functions jsaw emits. This view answers the same queries from a
/// `BTreeMap` built once up front. `get_mut_item`/`get_ident` are not used
/// by `inlinable`; they fail closed rather than guess.
struct IndexedDefs<'m>(&'m HashMap<Ident, Item<Ident, TFunc>>);

impl<Ctx> swc_tac::ItemGetter<Ident, TFunc, Ctx> for IndexedDefs<'_> {
    fn get_item<'b>(&'b self, i: Ident, _ctx: Ctx) -> Option<&'b Item<Ident, TFunc>>
    where
        Ctx: 'b,
    {
        self.0.get(&i)
    }
    fn get_mut_item<'b>(&'b mut self, _i: Ident, _ctx: Ctx) -> Option<&'b mut Item<Ident, TFunc>>
    where
        Ctx: 'b,
    {
        // Read-only view: the converter never mutates through it.
        None
    }
    fn get_ident<'b>(&'b self, i: Ident, _ctx: Ctx) -> Option<Ident>
    where
        Ctx: 'b,
    {
        Some(i)
    }
}

impl ToSSAConverter {
    fn safe_to_carry(&self, _target: swc_tac::TBlockId, _src: swc_tac::TBlockId) -> bool {
        // dominates::<TFunc>(&self.domtree, Some(src), Some(target))
        false
    }
    // pub fn from_undef(undef: SValueId) -> Self {
    //     Self {
    //         map: Default::default(),
    //         all: Default::default(),
    //         undef: undef,
    //     }
    // }
    pub fn apply_shim(
        &self,
        o: &mut SCfg,
        state: &HashMap<Ident, (SValueId, ValFlags)>,
        s: &Option<(crate::SBlockId, Vec<Ident>)>,
        x: crate::SBlockId,
    ) {
        let Some((a, b)) = s else {
            o.blocks[x].postcedent.catch = SCatch::Throw;
            return;
        };
        let k = SCatch::Just {
            target: STarget {
                block: *a,
                args: b
                    .iter()
                    .filter_map(|x| state.get(x))
                    .map(|a| &a.0)
                    .cloned()
                    .collect(),
            },
        };
        o.blocks[x].postcedent.catch = k;
    }
    pub fn load(
        &self,
        state: &HashMap<Ident, (SValueId, ValFlags)>,
        i: &TCfg,
        o: &mut SCfg,
        t: crate::SBlockId,
        a: Ident,
        cache: &HashMap<Ident, SValueId>,
    ) -> Result<SValueId, crate::Error> {
        if let Some(k) = cache.get(&a) {
            log::trace!("load: cache hit for {:?} → {:?}", a, k);
            return Ok(*k);
        }
        // Resolve through the pre-indexed definition map (O(log n)) instead of
        // `TCfg::def`'s whole-body scan. `inlinable` only needs `get_item`,
        // which the indexed view answers in O(log n) as well.
        let indexed = IndexedDefs(&self.def_index);
        if let Some(d) = self.def_index.get(&a)
            && inlinable(d, &indexed)
        {
            log::trace!("load: inlining definition of {:?}", a);
            let b = 'a: {
                let b = match d {
                    Item::Undef => break 'a self.undef,
                    b => b.clone().map2::<_, _, crate::Error, ()>(
                        &mut (),
                        &mut |_, a| self.load(state, i, o, t, a.clone(), cache),
                        &mut |_, b| b.try_into(),
                    )?,
                };
                o.values.alloc(
                    SValue::Item {
                        item: b,
                        span: None,
                    }
                    .into(),
                )
            };
            o.blocks[t].stmts.push(b);
            return Ok(b);
        }
        let x = match state.get(&a).cloned() {
            Some(b) => b.0,
            None => {
                // Bug fix: function parameters are not in `state` (they are not
                // part of `decls`), but they DO have an SSA value allocated in
                // the entry block.  Check `self.params` before falling through
                // to a raw `LoadId`, which would represent the variable by name
                // instead of by its proper block-param SSA value.
                //
                // A parameter captured by a nested closure must NOT take this
                // shortcut: the closure observes and mutates the binding through
                // the runtime context, so the body's own reads must be by-name
                // `LoadId`s too, or the two views of the variable disconnect.
                if let Some(&param_val) = self.params.get(&a)
                    && !self.captured_params.contains(&a)
                {
                    log::trace!(
                        "load: resolved param {:?} → SSA value {:?} (via params map)",
                        a,
                        param_val
                    );
                    return Ok(param_val);
                }
                log::trace!(
                    "load: {:?} not in state or params; emitting LoadId",
                    a
                );
                let v = o.values.alloc(SValue::LoadId(a).into());
                o.blocks[t].stmts.push(v);
                return Ok(v);
            }
        };
        if let Some(ty) = i.type_annotations.get(&a).cloned() {
            o.ts.insert(x, ty);
        };
        log::trace!("load: resolved {:?} → SSA value {:?} (from state)", a, x);
        Ok(x)
    }
    pub fn trans(
        &mut self,
        i: &TCfg,
        o: &mut SCfg,
        k: swc_tac::TBlockId,
        // app: &mut (dyn Iterator<Item = (Ident, SValueId)> + '_),
    ) -> Result<crate::SBlockId, crate::Error> {
        self.convert_block(i, o, k)
    }
    // Private helper for block/term conversion
    fn convert_block(
        &mut self,
        i: &TCfg,
        o: &mut SCfg,
        k: swc_tac::TBlockId,
        // app: &mut (dyn Iterator<Item = (Ident, SValueId)> + '_),
    ) -> Result<crate::SBlockId, crate::Error> {
        loop {
            if let Some(a) = self.map.get(&k) {
                log::trace!("convert_block: TAC block {:?} already mapped → SSA block {:?}", k, a);
                return Ok(*a);
            }
            log::trace!("convert_block: beginning conversion of TAC block {:?}", k);
            let mut t = o.blocks.alloc(SBlock {
                params: vec![],
                stmts: vec![],
                postcedent: SPostcedent::default(),
            });
            self.map.insert(k, t);
            // let app: BTreeMap<_, _> = app.collect();
            let _ok = k;
            // `state` (the mutable working set of SSA-tracked variables)
            // keeps the FULL declaration set, exactly as before the liveness
            // change: a store to any declared variable must stay register-
            // promoted (`*slot = value`) rather than degrade to a by-name
            // `StoreId`, because downstream lowering (and the join-point
            // regression tests) depend on declared locals never becoming
            // `LoadId`/`StoreId`. Only *edge threading* and *block params*
            // are liveness-bounded (see `params` below); the in-block `state`
            // map is cheap because it is just a map, not a per-edge payload.
            let live_here = self.all.clone();
            // The function-entry block is special: the entry *shim* (entry2)
            // always jumps to it passing the full `decls` set, so its params
            // must be the full set too, not just what liveness proves live.
            // Every other block's params are its `live_in`.
            let is_function_entry = k == self.function_entry;
            let live_in_here = if is_function_entry {
                self.all.clone()
            } else {
                self.liveness.at_entry(k).clone()
            };
            let shim: Option<(crate::SBlockId, Vec<Ident>)> = match &i.blocks[k].post.catch {
                swc_tac::TCatch::Throw => None,
                swc_tac::TCatch::Jump { pat, k: b } => {
                    let a = o.blocks.alloc(SBlock {
                        params: vec![],
                        stmts: vec![],
                        postcedent: SPostcedent::default(),
                    });
                    let b = *b;
                    // Only variables live at the catch target need to cross
                    // the exceptional edge (plus the bound exception `pat`).
                    let live_catch = self.liveness.at_entry(b);
                    let state2 = once(pat.clone())
                        .chain(
                            live_catch
                                .iter()
                                .filter(|a| *a != pat)
                                .cloned(),
                        )
                        .collect::<Vec<_>>();
                    let v = state2
                        .iter()
                        .cloned()
                        .map(|a2| (a2, o.add_blockparam(a)))
                        .collect::<BTreeMap<_, _>>();
                    let p = live_catch
                        .iter()
                        .filter_map(|x| v.get(x))
                        .cloned()
                        .collect::<Vec<_>>();
                    let t = STerm::Jmp(STarget {
                        block: self.trans(
                            i, o, b,
                            // &mut app.iter().map(|(k, v)| (k.clone(), v.clone())),
                        )?,
                        args: p,
                    });
                    o.blocks[a].postcedent.term = t;
                    Some((a, state2))
                }
            };
            let mut state: HashMap<Ident, (SValueId, ValFlags)> = live_here
                .iter()
                .map(|a| {
                    let value = if live_in_here.contains(a) {
                        // Live on entry: a real block-param that incoming
                        // edges bind. This is the ONLY source of block params,
                        // keeping the param count == live_in invariant.
                        o.add_blockparam(t)
                    } else {
                        // Not live on entry: still SSA-tracked in-block, but
                        // seeded with `undef` (not a block param, so it does
                        // not affect the edge arg-count invariant). Matches
                        // the original behavior where such a variable simply
                        // started as a block param no caller relied on.
                        self.undef
                    };
                    (a.clone(), (value, ValFlags::all()))
                })
                .collect::<HashMap<_, _>>();
            log::trace!(
                "convert_block: TAC block {:?} → SSA block {:?}; initial state vars: {:?}",
                k,
                t,
                state.keys().collect::<Vec<_>>()
            );
            self.apply_shim(o, &state, &shim, t);
            let mut cache: HashMap<Ident, SValueId> = HashMap::new();
            for TStmt {
                left: a,
                flags,
                right: b,
                span: s,
            } in i.blocks[k].stmts.iter()
            {
                log::trace!("convert_block: processing stmt lhs={:?} in SSA block {:?}", a, t);
                let nothrow = b.nothrow();
                // Calls and other potentially-throwing statements transfer
                // through this block's catch edge before their normal result
                // updates `state`. Refresh the exceptional live values at
                // the statement boundary, after any earlier assignments in
                // this block but before the operation can throw.
                if !nothrow && shim.is_some() {
                    self.apply_shim(o, &state, &shim, t);
                }
                // `cache` (below) memoizes "the last value stored to this
                // variable" so a later `load()` of the same name within this
                // block can skip straight to it. That's only sound while
                // nothing in between could have run arbitrary JS: a call
                // (directly, or indirectly through a getter/setter) may
                // invoke a closure that stores to *any* variable through a
                // context it shares with this function, so every cached
                // value must be treated as stale from that point on.
                if !matches!(
                    b,
                    Item::Just { .. }
                        | Item::Bin { .. }
                        | Item::Un { .. }
                        | Item::Lit { .. }
                        | Item::Func { .. }
                        | Item::Undef
                        | Item::This
                        | Item::Arguments
                        | Item::Meta { .. }
                        | Item::Select { .. }
                ) {
                    cache.clear();
                }
                let b = b.as_ref();
                let b = 'a: {
                    let b = match b {
                        Item::Undef => break 'a self.undef,
                        b => b.map2::<_, _, crate::Error, ()>(
                            &mut (),
                            &mut |_, a| self.load(&state, i, o, t, a.clone(), &cache),
                            &mut |_, b| b.try_into(),
                        )?,
                    };
                    o.values.alloc(
                        SValue::Item {
                            item: b,
                            span: Some(*s),
                        }
                        .into(),
                    )
                };
                o.blocks[t].stmts.push(b);
                match a.clone() {
                    LId::Id { id } => match state.get_mut(&id) {
                        Some((a, f)) => {
                            *f &= *flags;
                            let f = *f;
                            *a = b;
                            if !f.contains(ValFlags::SSA_LIKE) && shim.is_some() && !nothrow {
                                let u = o.blocks.alloc(SBlock {
                                    params: vec![],
                                    stmts: vec![],
                                    postcedent: Default::default(),
                                });
                                self.apply_shim(o, &state, &shim, u);
                                o.blocks[t].postcedent.term = STerm::Jmp(STarget {
                                    block: u,
                                    args: vec![],
                                });
                                t = u;
                            }
                        }
                        None => {
                            // Only SSA-tracked names (`all`/`decls`) may be
                            // register-promoted into `state`. A name outside
                            // that set — an extern, or a local captured by a
                            // nested closure (removed from `decls` in
                            // `try_from`) — is observable through the shared
                            // module context: its store must be a real
                            // context `StoreId` even when marked SSA_LIKE,
                            // or nested closures' context loads read null.
                            // (Found via the DreamComp corpus bridge:
                            // hoisted module functions were swallowed here,
                            // so non-tail calls to them trapped.)
                            if flags.contains(ValFlags::SSA_LIKE) && self.all.contains(&id) {
                                state.insert(id.clone(), (b, *flags));
                            } else {
                                cache.insert(id.clone(), b);
                                let c = o.values.alloc(
                                    SValue::StoreId {
                                        target: id.clone(),
                                        val: b,
                                    }
                                    .into(),
                                );
                                o.blocks[t].stmts.push(c);
                            }
                        }
                    },
                    a => {
                        let c = a.map::<_, crate::Error>(&mut |a| {
                            self.load(&state, i, o, t, a, &cache)
                        })?;
                        let c = o.values.alloc(SValue::Assign { target: c, val: b }.into());
                        o.blocks[t].stmts.push(c);
                    }
                }
            }
            // A direct throw transfers control through the exceptional edge
            // after all statements in this block have updated `state`. The
            // catch shim installed at block entry is intentionally refreshed
            // here so its live-variable arguments carry those latest values
            // (rather than the block-entry versions).
            if matches!(&i.blocks[k].post.term, swc_tac::TTerm::Throw(_)) {
                self.apply_shim(o, &state, &shim, t);
            }
            // Jump args must match the target's block-param count exactly.
            // The target's params are its `live_in` set (created once when the
            // block is converted), in the same BTreeSet order used here. An
            // edge may legitimately lack a value for a param that is live at
            // the target only via a different path; such a param is bound to
            // `undef` on this edge (the variable is dead along it).
            let params = |this: &Self, k2: swc_tac::TBlockId| {
                // The function-entry block takes the full `decls` set (it is
                // the entry shim's jump target); other blocks take `live_in`.
                let needed: &BTreeSet<Ident> = if k2 == this.function_entry {
                    &this.all
                } else {
                    this.liveness.at_entry(k2)
                };
                needed
                    .iter()
                    .map(|a| match state.get(a) {
                        Some((v, _)) => *v,
                        None => this.undef,
                    })
                    .collect::<Vec<_>>()
            };
            // let dtc = |this: &Self, k2: swc_tac::TBlockId| {
            //     let d = this.safe_to_carry(k2, k);
            //     if d {
            //         app.clone()
            //             .into_iter()
            //             .chain(
            //                 this.all
            //                     .iter()
            //                     .filter(|a| {
            //                         !i.blocks.iter().all(|k| {
            //                             k.1.stmts.iter().all(|i| {
            //                                 i.left != LId::Id { id: (**a).clone() }
            //                                     || !i.flags.contains(ValFlags::SSA_LIKE)
            //                             })
            //                         })
            //                     })
            //                     .filter_map(|a| state.get(a).map(|b| (a.clone(), b.0))),
            //             )
            //             .collect::<BTreeMap<_, _>>()
            //     } else {
            //         app.clone()
            //     }
            // };
            let term = i.blocks[k].post.term.as_ref().map(
                &mut (&mut *self, &mut *o),
                &mut |(this, o), id| {
                    let id2 = this.trans(i, o, *id)?;
                    // , &mut dtc(this, *id).into_iter())?;
                    Ok(STarget {
                        block: id2,
                        args: params(this, *id),
                    })
                },
                &mut |(this, o), a| this.load(&state, i, o, t, a.clone(), &cache),
            )?;
            // let term = match &i.blocks[k].post.term {
            //     TTerm::Tail { callee, args } => TTerm::Tail {
            //         callee: callee
            //             .as_ref()
            //             .map(&mut |a| self.load(&state, i, o, t, a.clone(), &cache))?,
            //         args: args
            //             .iter()
            //             .map(|a| self.load(&state, i, o, t, a.clone(), &cache))
            //             .collect::<Result<_, _>>()?,
            //     },
            //     swc_tac::TTerm::Return(ident) => match ident.as_ref() {
            //         None => STerm::Return(None),
            //         Some(a) => {
            //             STerm::Return(Some(self.load(&state, i, o, t, a.clone(), &cache)?))
            //         }
            //     },
            //     swc_tac::TTerm::Throw(ident) => {
            //         STerm::Throw(self.load(&state, i, o, t, ident.clone(), &cache)?)
            //     }
            //     swc_tac::TTerm::Jmp(id) => {
            //         let id2 = self.trans(i, o, *id, &mut dtc(self, *id).into_iter())?;
            //         STerm::Jmp(STarget {
            //             block: id2,
            //             args: params(self, *id),
            //         })
            //     }
            //     swc_tac::TTerm::CondJmp {
            //         cond,
            //         if_true,
            //         if_false,
            //     } => {
            //         let if_true2 =
            //             self.trans(i, o, *if_true, &mut dtc(self, *if_true).into_iter())?;
            //         let if_true = STarget {
            //             block: if_true2,
            //             args: params(self, *if_true),
            //         };
            //         let if_false2 =
            //             self.trans(i, o, *if_false, &mut dtc(self, *if_false).into_iter())?;
            //         let if_false = STarget {
            //             block: if_false2,
            //             args: params(self, *if_false),
            //         };
            //         let cond = self.load(&state, i, o, t, cond.clone(), &cache)?;
            //         STerm::CondJmp {
            //             cond,
            //             if_true,
            //             if_false,
            //         }
            //     }
            //     swc_tac::TTerm::Switch { x, blocks, default } => {
            //         let x = self.load(&state, i, o, t, x.clone(), &cache)?;
            //         let blocks = blocks
            //             .iter()
            //             .map(|(a, b)| {
            //                 let c = self.trans(i, o, *b, &mut dtc(self, *b).into_iter())?;
            //                 let d = self.load(&state, i, o, t, a.clone(), &cache)?;
            //                 Ok((
            //                     d,
            //                     STarget {
            //                         block: c,
            //                         args: params(self, *b),
            //                     },
            //                 ))
            //             })
            //             .collect::<Result<Vec<_, crate::Error>>>()?;
            //         let default2 =
            //             self.trans(i, o, *default, &mut dtc(self, *default).into_iter())?;
            //         let default = STarget {
            //             block: default2,
            //             args: params(self, *default),
            //         };
            //         STerm::Switch { x, blocks, default }
            //     }
            //     swc_tac::TTerm::Default => STerm::Default,
            // };
            o.blocks[t].postcedent.term = term;
        }
    }
}
impl<'a> TryFrom<&'a TFunc> for SFunc {
    type Error = crate::Error;
    /// Convert a TAC ([`TFunc`]) function into SSA form ([`SFunc`]).
    ///
    /// # Shim block
    ///
    /// The resulting [`SFunc`] always has **at least two blocks**:
    ///
    /// ```text
    /// entry2  (shim / SFunc::entry)
    ///   block-params : one per JS function parameter, in declaration order
    ///   stmts        : [undef]   — a single undefined-value sentinel
    ///   term         : Jmp { block: entry, args: decls.map(|d| params[d] or undef) }
    ///
    /// entry  (real body)
    ///   block-params : one per declared variable (decls), in BTreeSet order
    ///   stmts        : translated from TFunc body
    ///   term         : translated from TFunc body
    /// ```
    ///
    /// The jump from `entry2` to `entry` passes every element of `decls`
    /// (the set of variables declared inside the function) as an argument,
    /// resolving each one to the corresponding function-parameter value if it
    /// is a parameter, or to `undef` otherwise.
    ///
    /// **Consequence for downstream IRs**: any pass that starts at `SFunc::entry`
    /// (the shim) and follows the `Jmp` to the body will encounter a body block
    /// whose explicit Jmp-arg count may be *less than* its param count.  Free
    /// variables (params of the shim that the body reads directly) are captured
    /// as free-variable references — they are in the shim's `vals` environment
    /// but are not threaded through as explicit jump args.
    ///
    /// The Fast IR → CPS IR converter (`ContinuationConverter::conv` in
    /// `dreamcompiler-cps/src/to_cps/fast.rs`) accounts for this by detecting
    /// such free variables via `uses_val` and recording them in `val_args` on
    /// the child `FullContinuation`, then appending matching `Primitive(())`
    /// placeholders to `fast_args2` so the `cont.args.0` drain never
    /// underflows.
    fn try_from(value: &'a TFunc) -> Result<Self, Self::Error> {
        // let domtree = ssa_impls::dom::domtree(value)
        //     .into_iter()
        //     // .map(|(a, b)| (a, Some(b)))
        //     .collect::<BTreeMap<_, _>>();
        // panic!("fixme");
        let mut decls = value.cfg.decls.clone();
        let mut d = BTreeSet::new();
        for e in value.cfg.externs().collect::<BTreeSet<_>>() {
            decls.remove(&e);
            d.insert(e);
        }
        // A variable declared *here* but read or written by a nested
        // closure can only be observed/mutated by that closure through the
        // runtime context object shared with its creator — a closure never
        // sees this function's SSA registers. So even though such a
        // variable is genuinely a local (`value.cfg.decls` already
        // contains it, and it isn't an extern of this function), it must
        // be excluded from `decls`/`ToSSAConverter::all` below: staying in
        // that set would seed it with a per-block SSA blockparam and fully
        // register-promote every write to it (see `convert_block`), which
        // silently disconnects it from the context a nested closure reads
        // and writes through — the closure's mutation would never be
        // observed, and this function's own writes would never reach the
        // context for the closure to read either. Dropping it from `decls`
        // routes both reads and writes through real `LoadId`/`StoreId`
        // instead (`load()`'s fallback, and `convert_block`'s "unseen id"
        // branch), matching how a genuine extern already behaves.
        let captured_by_nested_closures: BTreeSet<Ident> = value
            .cfg
            .blocks
            .iter()
            .flat_map(|(_, block)| block.stmts.iter())
            .flat_map(|stmt| stmt.right.funcs())
            .flat_map(|func| func.cfg.externs())
            .collect();
        for e in &captured_by_nested_closures {
            decls.remove(e);
        }
        // Function parameters that are reassigned anywhere in the body (e.g.
        // `n = n - 1` inside a loop) must be SSA-tracked exactly like a `let`
        // local — i.e. included in `decls` so `ToSSAConverter::all`/`state`
        // gives every block a fresh, per-entry binding for them. Without this,
        // `load()` never finds such a parameter in `state` (parameters are
        // otherwise absent from `decls`/`all` entirely) and always falls
        // through to the `self.params` shortcut, which unconditionally
        // resolves to the function's *entry-block* value — so a self-looping
        // block reads the exact same stale value on every iteration, and a
        // loop whose termination depends on that value never terminates.
        // Non-reassigned parameters are deliberately left alone: routing them
        // through `self.params` remains correct and cheaper for the common
        // case, and they *do* still need `self.params` — that map is also the
        // path that seeds a mutated parameter's real value in the first
        // place, via the shim-block jump below (`match params.get(&a) {
        // Some(v) => *v, None => undef }`), so a param newly added to `decls`
        // here starts its SSA life at the correct value, not `undef`.
        let param_set: BTreeSet<Ident> = value.params.iter().cloned().collect();
        let mutated_params: BTreeSet<Ident> = value
            .cfg
            .blocks
            .iter()
            .flat_map(|(_, b)| b.stmts.iter())
            .filter_map(|stmt| match &stmt.left {
                LId::Id { id } if param_set.contains(id) => Some(id.clone()),
                _ => None,
            })
            .collect();
        // A parameter a nested closure captures routes through the runtime
        // context (see above); register-promoting it because the body also
        // mutates it would disconnect the two views again. Context routing
        // wins over the mutated-param SSA tracking.
        let captured_params: BTreeSet<Ident> = captured_by_nested_closures
            .iter()
            .filter(|id| param_set.contains(*id))
            .cloned()
            .collect();
        decls.extend(mutated_params.difference(&captured_params).cloned());
        let mut cfg = SCfg {
            blocks: Default::default(),
            values: Default::default(),
            ts: Default::default(),
            decls: d,
            generics: None,
            ts_retty: None,
            resolver: value.cfg.regs.resolver.clone(),
        };

        let entry2 = cfg.blocks.alloc(Default::default());
        let params = value
            .params
            .iter()
            .cloned()
            .map(|a| (a, cfg.add_blockparam(entry2)))
            .collect::<HashMap<_, _>>();
        let undef = cfg.values.alloc(
            SValue::Item {
                item: Item::Undef,
                span: None,
            }
            .into(),
        );
        cfg.blocks[entry2].stmts.push(undef);
        log::trace!(
            "TryFrom<TFunc>: entry2={:?}, decls={:?}, params={:?}",
            entry2,
            decls,
            params.keys().collect::<Vec<_>>()
        );
        // Pre-index single-assignment definitions so `load()` is O(log n)
        // instead of a whole-body statement scan per reference. Mirrors
        // `TCfg::def`: only `SSA_LIKE` stores to a plain identifier define a
        // value eligible for inlining.
        let mut def_index: HashMap<Ident, Item<Ident, TFunc>> = HashMap::new();
        for (_block_id, block) in value.cfg.blocks.iter() {
            for stmt in block.stmts.iter() {
                if !stmt.flags.contains(ValFlags::SSA_LIKE) {
                    continue;
                }
                if let LId::Id { id } = &stmt.left {
                    // `TCfg::def` returns the first match; keep the first.
                    def_index.entry(id.clone()).or_insert_with(|| stmt.right.clone());
                }
            }
        }
        let liveness = crate::live::compute(&value.cfg, &decls);
        let mut trans = ToSSAConverter {
            map: HashMap::new(),
            all: decls.clone(),
            undef,
            params: params.clone(),
            def_index,
            liveness,
            captured_params: captured_params.clone(),
            function_entry: value.entry,
            // domtree,
        };

        let entry = trans.trans(&value.cfg, &mut cfg, value.entry)?;
        // Internal consistency gate: every jump's argument count must equal
        // its target block's param count. Liveness-bounded threading makes an
        // inconsistency here a converter bug (fail fast) rather than a latent
        // miscompile surfaced far downstream in jsaw's WasmGC lowering.
        #[cfg(debug_assertions)]
        {
            let mut bad = None;
            for (bid, block) in cfg.blocks.iter() {
                let check = |cfg: &SCfg, t: &STarget, bad: &mut Option<String>| {
                    let want = cfg.blocks[t.block].params.len();
                    if t.args.len() != want {
                        *bad = Some(format!(
                            "block {:?} jumps to {:?} with {} args but target has {} params",
                            bid,
                            t.block,
                            t.args.len(),
                            want
                        ));
                    }
                };
                match &block.postcedent.term {
                    STerm::Jmp(t) => check(&cfg, t, &mut bad),
                    STerm::CondJmp { if_true, if_false, .. } => {
                        check(&cfg, if_true, &mut bad);
                        check(&cfg, if_false, &mut bad);
                    }
                    STerm::Switch { blocks, default, .. } => {
                        for (_, t) in blocks {
                            check(&cfg, t, &mut bad);
                        }
                        check(&cfg, default, &mut bad);
                    }
                    _ => {}
                }
            }
            if let Some(msg) = bad {
                panic!("swc-ssa converter produced inconsistent SSA: {msg}");
            }
        }
        // , &mut empty())?;
        let target = STarget {
            block: entry,
            args: decls
                .iter()
                .cloned()
                .map(|a| match params.get(&a) {
                    Some(v) => *v,
                    None => undef,
                })
                .collect(),
        };
        // The entry block must accept exactly `decls.len()` args from the shim.
        debug_assert_eq!(
            cfg.blocks[entry].params.len(),
            target.args.len(),
            "entry shim jump must match the entry block's full-decl params"
        );
        // Seed each captured parameter into the runtime context from the shim,
        // so the nested closure's by-name `LoadId` observes the argument value
        // (and the body's own reads, routed to `LoadId` by the `load()` guard,
        // see the same binding the closure mutates).
        for a in &captured_params {
            let val = params[a];
            let store = cfg.values.alloc(
                SValue::StoreId {
                    target: a.clone(),
                    val,
                }
                .into(),
            );
            cfg.blocks[entry2].stmts.push(store);
        }
        cfg.blocks[entry2].postcedent.term = STerm::Jmp(target);
        cfg.generics = value.cfg.generics.clone();
        cfg.ts_retty = value.cfg.ts_retty.clone();
        Ok(Self {
            cfg,
            entry: entry2,
            is_generator: value.is_generator,
            is_async: value.is_async,
            ts_params: value.ts_params.clone(),
        })
    }
}
