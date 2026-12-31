//! Control Flow Graph (CFG) representation for JavaScript.
//!
//! This crate provides a CFG representation of JavaScript code, serving as an
//! intermediate layer between the Abstract Syntax Tree (AST) and lower-level
//! intermediate representations like TAC and SSA.
//!
//! # Control Flow Graph
//!
//! A CFG represents a program as a directed graph where:
//! - Nodes are basic blocks of sequential statements
//! - Edges represent possible control flow paths
//! - Each block has one entry point and one exit point (terminator)
//!
//! # Key Types
//!
//! - [`Func`]: A function represented as a CFG
//! - [`Cfg`]: The control flow graph structure
//! - [`Block`]: A basic block containing statements
//! - [`BlockArena`]: Specialized arena for storing blocks
//! - [`BlockId`]: Specialized identifier for blocks
//! - [`Term`]: A terminator (return, jump, branch, etc.)
//! - [`Catch`]: Exception handler specification
//!
//! # Conversion
//!
//! This crate converts SWC's JavaScript AST into CFG form, handling:
//! - Loops (for, while, do-while)
//! - Conditionals (if-else, switch)
//! - Exception handling (try-catch-finally)
//! - Labels and break/continue statements
//!
//! # Modules
//!
//! - [`recfg`]: CFG restructuring and transformation
//! - [`simplify`]: CFG simplification passes
//! - [`to_cfg`]: Conversion from AST to CFG

use ssa_reloop2::StructuredBlock;
use std::{collections::HashMap, iter::once};
use swc_atoms::Atom;
use swc_common::{Span, Spanned, SyntaxContext};
use swc_ecma_ast::{
    ArrayLit, AssignExpr, BinExpr, BinaryOp, BindingIdent, BlockStmt, Bool, BreakStmt, CallExpr,
    CatchClause, ContinueStmt, Decl, Expr, ExprOrSpread, ExprStmt, ForStmt, Function, Id, Ident,
    IdentName, IfStmt, LabeledStmt, Lit, MemberExpr, Param, Pat, ReturnStmt, Stmt, Str, SwitchCase,
    SwitchStmt, ThrowStmt, TryStmt, TsTypeAnn, TsTypeParamDecl, VarDecl, VarDeclKind, VarDeclarator,
};
pub mod error;
pub use error::Error;
pub mod module;
pub mod recfg;
pub mod simplify;
/// A function represented as a control flow graph.
///
/// This is the CFG representation of a JavaScript/TypeScript function, including
/// its parameters, control flow structure, and metadata.
///
/// # Fields
///
/// - `cfg`: The control flow graph containing all basic blocks
/// - `entry`: The entry block where execution begins
/// - `params`: Function parameters (as SWC AST `Param` nodes)
/// - `is_generator`: Whether this is a generator function
/// - `is_async`: Whether this is an async function
#[derive(Clone)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Func {
    /// The control flow graph
    pub cfg: Cfg,
    /// The entry block identifier
    pub entry: BlockId,
    /// Function parameters
    pub params: Vec<Param>,
    /// Whether this is a generator function (function*)
    pub is_generator: bool,
    /// Whether this is an async function
    pub is_async: bool,
}
impl Default for Func {
    fn default() -> Self {
        let mut cfg = Cfg::default();
        let entry = cfg.blocks.alloc(Default::default());
        Self {
            cfg,
            entry,
            params: Default::default(),
            is_generator: Default::default(),
            is_async: Default::default(),
        }
    }
}
impl TryFrom<Function> for Func {
    type Error = Error;
    fn try_from(value: Function) -> Result<Self, Self::Error> {
        log::debug!(
            "converting Function to CFG Func: {} params, is_async={}, is_generator={}",
            value.params.len(),
            value.is_async,
            value.is_generator,
        );
        let mut cfg = Cfg::default();
        let entry = cfg.blocks.alloc(Default::default());
        let exit = to_cfg::ToCfgConversionCtx::default().transform_all(
            &mut cfg,
            &mut (),
            &value.body.map(|a| a.stmts).unwrap_or_default(),
            entry,
            None,
        )?;
        cfg.blocks[exit].end.term = Term::Return(None);
        cfg.simplify();
        cfg.generics = value.type_params.map(|a| *a);
        cfg.ts_retty = value.return_type.map(|a| *a);
        Ok(Self {
            cfg,
            entry,
            params: value.params,
            is_generator: value.is_generator,
            is_async: value.is_async,
        })
    }
}
impl From<Func> for Function {
    fn from(val: Func) -> Self {
        log::debug!(
            "converting CFG Func to Function: {} blocks, {} params",
            val.cfg.blocks.len(),
            val.params.len(),
        );
        let span = Span::dummy_with_cmt();
        let ctxt = Default::default();
        let k = ssa_reloop2::go(&val);
        // `cff` ("control-flow flag"): every emitted block's own content is gated behind
        // a check that this equals the block's own label (see `process_block`'s `Simple`
        // case) — seed it to the entry block's label so that check passes on first entry.
        let cff_decl = Stmt::Decl(Decl::Var(Box::new(VarDecl {
            span,
            ctxt,
            kind: VarDeclKind::Var,
            declare: false,
            decls: vec![VarDeclarator {
                span,
                name: Pat::Ident(BindingIdent {
                    id: Ident::new(Atom::new("cff"), span, ctxt),
                    type_ann: None,
                }),
                init: Some(Box::new(Expr::Lit(Lit::Str(Str {
                    span,
                    value: Atom::new(val.entry.index().to_string()).into(),
                    raw: None,
                })))),
                definite: false,
            }],
        })));
        let stmts = once(cff_decl)
            .chain(Cfg::process_block(&val.cfg, &k, span, ctxt))
            .collect();
        Function {
            this_param: None,
            params: val.params,
            decorators: vec![],
            span: Span::dummy_with_cmt(),
            ctxt: Default::default(),
            body: Some(swc_ecma_ast::FunctionBody {
                span: Span::dummy_with_cmt(),
                stmts,
            }),
            is_generator: val.is_generator,
            is_async: val.is_async,
            type_params: val.cfg.generics.map(Box::new),
            return_type: val.cfg.ts_retty.map(Box::new),
        }
    }
}
/// A control flow graph containing basic blocks.
///
/// The CFG is the core data structure representing a function's control flow.
/// It contains an arena of blocks that are connected through their terminators.
///
/// # Fields
///
/// - `blocks`: Arena of all basic blocks in the CFG
/// - `generics`: Optional generic type parameters (for TypeScript)
/// - `ts_retty`: Optional return type annotation (for TypeScript)
#[derive(Clone, Default, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Cfg {
    /// Arena containing all basic blocks
    pub blocks: BlockArena,
    /// Generic type parameters (TypeScript)
    pub generics: Option<TsTypeParamDecl>,
    /// Return type annotation (TypeScript)
    pub ts_retty: Option<TsTypeAnn>,
}
impl Cfg {
    pub fn recfg(&self, entry: BlockId) -> (Cfg, BlockId) {
        let mut res = Cfg::default();
        res.generics = self.generics.clone();
        res.ts_retty = self.ts_retty.clone();
        let Ok(entry) = recfg::Recfg::default().go(self, &mut res, entry) else {
            return (self.clone(), entry);
        };
        (res, entry)
    }
    // pub fn reloop_block(&self, entry: BlockId) -> ShapedBlock<BlockId> {
    //     return *relooper::reloop(
    //         self.blocks
    //             .iter()
    //             .map(|(a, k)| {
    //                 (
    //                     a,
    //                     match &k.end.catch {
    //                         Catch::Throw => None,
    //                         Catch::Jump { pat, k } => Some(*k),
    //                     }
    //                     .into_iter()
    //                     .chain(
    //                         match &k.end.term {
    //                             Term::Return(expr) => vec![],
    //                             Term::Throw(expr) => vec![],
    //                             Term::Jmp(id) => vec![*id],
    //                             Term::CondJmp {
    //                                 cond,
    //                                 if_true,
    //                                 if_false,
    //                             } => vec![*if_true, *if_false],
    //                             Term::Switch { x, blocks, default } => {
    //                                 blocks.values().cloned().chain(once(*default)).collect()
    //                             }
    //                             Term::Default => vec![],
    //                         }
    //                         .into_iter(),
    //                     )
    //                     .collect::<BTreeSet<_>>()
    //                     .into_iter()
    //                     .collect(),
    //                 )
    //             })
    //             .collect(),
    //         entry,
    //     );
    // }
    pub fn process_block(
        &self,
        k: &StructuredBlock<BlockId>,
        span: Span,
        ctxt: SyntaxContext,
    ) -> Vec<Stmt> {
        match k {
            StructuredBlock::Simple(simple_block) => {
                let span = match self.blocks[simple_block.label].end.orig_span {
                    None => span,
                    Some(s) => s,
                };
                let jmp = |target_block: BlockId| {
                    vec![Stmt::Expr(ExprStmt {
                        span,
                        expr: Box::new(Expr::Assign(AssignExpr {
                            span,
                            op: swc_ecma_ast::AssignOp::Assign,
                            left: Ident::new(Atom::new("cff"), span, ctxt).into(),
                            right: Box::new(Expr::Lit(Lit::Str(Str {
                                span,
                                value: Atom::new(target_block.index().to_string()).into(),
                                raw: None,
                            }))),
                        })),
                    })]
                    .into_iter()
                    .chain(match simple_block.branches.get(&target_block) {
                        None => vec![],
                        Some(branch_mode) => match branch_mode {
                            ssa_reloop2::BranchMode::LoopBreak(loop_id)
                            | ssa_reloop2::BranchMode::LoopBreakIntoMulti(loop_id) => {
                                vec![Stmt::Break(BreakStmt {
                                    span,
                                    label: Some(Ident::new(
                                        Atom::new(format!("${loop_id}")),
                                        span,
                                        ctxt,
                                    )),
                                })]
                            }
                            ssa_reloop2::BranchMode::LoopContinue(l)
                            | ssa_reloop2::BranchMode::LoopContinueIntoMulti(l) => {
                                vec![Stmt::Continue(ContinueStmt {
                                    span,
                                    label: Some(Ident::new(Atom::new(format!("${l}")), span, ctxt)),
                                })]
                            }
                            ssa_reloop2::BranchMode::MergedBranch => vec![],
                            ssa_reloop2::BranchMode::MergedBranchIntoMulti => vec![],
                            ssa_reloop2::BranchMode::SetLabelAndBreak => {
                                vec![Stmt::Break(BreakStmt { span, label: None })]
                            }
                        },
                    })
                    .collect::<Vec<_>>()
                };
                let l = simple_block.label;
                let body = self.blocks[l].stmts.to_vec();
                let mut inner = match &self.blocks[l].end.catch {
                    Catch::Throw => body,
                    Catch::Jump { pat, k } => {
                        let id = Ident::new_private(Atom::new("caught"), span);
                        vec![Stmt::Try(Box::new(TryStmt {
                            span,
                            block: BlockStmt {
                                span,
                                ctxt,
                                stmts: body,
                            },
                            finalizer: None,
                            handler: Some(CatchClause {
                                span,
                                param: Some(Pat::Ident(id.clone().into())),
                                body: BlockStmt {
                                    span,
                                    ctxt,
                                    stmts: vec![Stmt::Expr(ExprStmt {
                                        span,
                                        expr: Box::new(Expr::Assign(AssignExpr {
                                            span,
                                            op: swc_ecma_ast::AssignOp::Assign,
                                            left: pat.clone().try_into().unwrap(),
                                            right: Box::new(Expr::Ident(id)),
                                        })),
                                    })]
                                    .into_iter()
                                    .chain(jmp(*k).into_iter())
                                    .collect(),
                                },
                            }),
                        }))]
                    }
                };
                match &self.blocks[l].end.term {
                    Term::Return(expr) => inner.push(Stmt::Return(ReturnStmt {
                        span,
                        arg: expr.as_ref().cloned().map(Box::new),
                    })),
                    Term::Throw(expr) => inner.push(Stmt::Throw(ThrowStmt {
                        span,
                        arg: Box::new(expr.clone()),
                    })),
                    Term::Jmp(id) => inner.extend(jmp(*id)),
                    Term::CondJmp {
                        cond,
                        if_true,
                        if_false,
                    } => inner.push(Stmt::If(IfStmt {
                        span,
                        test: Box::new(cond.clone()),
                        cons: Box::new(Stmt::Block(BlockStmt {
                            span,
                            ctxt,
                            stmts: jmp(*if_true),
                        })),
                        alt: Some(Box::new(Stmt::Block(BlockStmt {
                            span,
                            ctxt,
                            stmts: jmp(*if_false),
                        }))),
                    })),
                    Term::Switch { x, blocks, default } => {
                        inner.push(Stmt::Switch(SwitchStmt {
                            span,
                            body_ctxt: Default::default(),
                            discriminant: Box::new(x.clone()),
                            cases: blocks
                                .iter()
                                .map(|(i, k)| SwitchCase {
                                    span,
                                    test: Some(Box::new(i.clone())),
                                    cons: jmp(*k),
                                })
                                .chain(once(SwitchCase {
                                    span,
                                    test: None,
                                    cons: jmp(*default),
                                }))
                                .collect(),
                        }));
                    }
                    Term::Default => {}
                };
                // Gate this block's own content behind its own `cff` check.
                // `ssa-reloop2`'s reconverge heuristic (`find_reconverge`'s "all blocks
                // owned" fallback) can place an unrelated block into a shared `next` tail
                // purely due to postorder-traversal coincidence, even when it's only
                // reachable from one specific branch with no true reconvergence — e.g.
                // two independent `return`-terminated leaves chained as if sequential.
                // Wrapping every block's own emitted statements in a check against the
                // very `cff` value this same function already assigns per-branch (see the
                // `jmp` closure above and the `Multiple` case below) makes every block
                // sound regardless of where it's placed structurally, at the cost of a
                // redundant check in the common (correctly-placed) case. See
                // `crates/jade-vm-jit/src/reloop.rs` in the `portal-solutions-jade` repo
                // for the test case that found this and the same fix applied there.
                let mut body = vec![Stmt::If(IfStmt {
                    span,
                    test: Box::new(Expr::Bin(BinExpr {
                        span,
                        op: BinaryOp::EqEqEq,
                        left: Box::new(Expr::Ident(Ident::new(Atom::new("cff"), span, ctxt))),
                        right: Box::new(Expr::Lit(Lit::Str(Str {
                            span,
                            value: Atom::new(l.index().to_string()).into(),
                            raw: None,
                        }))),
                    })),
                    cons: Box::new(Stmt::Block(BlockStmt {
                        span,
                        ctxt,
                        stmts: inner,
                    })),
                    alt: None,
                })];
                for x in [simple_block.immediate.as_ref(), simple_block.next.as_ref()] {
                    body.extend(
                        x.into_iter()
                            .flat_map(|i| self.process_block(i.as_ref(), span, ctxt)),
                    );
                }
                body
            }
            StructuredBlock::Loop(loop_block) => once(Stmt::Labeled(LabeledStmt {
                span,
                label: Ident::new(Atom::new(format!("${}", loop_block.loop_id)), span, ctxt),
                body: Box::new(Stmt::For(ForStmt {
                    span,
                    init: None,
                    test: None,
                    update: None,
                    body: Box::new(Stmt::Block(BlockStmt {
                        span,
                        ctxt,
                        stmts: self.process_block(&loop_block.inner, span, ctxt),
                    })),
                })),
            }))
            .chain(
                loop_block
                    .next
                    .as_ref()
                    .into_iter()
                    .flat_map(|a| self.process_block(a, span, ctxt).into_iter()),
            )
            .collect(),
            StructuredBlock::Multiple(multiple_block) => vec![Stmt::Switch(SwitchStmt {
                span,
                body_ctxt: Default::default(),
                discriminant: Box::new(Expr::Lit(Lit::Bool(Bool { span, value: true }))),
                cases: multiple_block
                    .handled
                    .iter()
                    .map(|h| SwitchCase {
                        span,
                        test: Some(Box::new(Expr::Call(CallExpr {
                            span,
                            ctxt,
                            callee: swc_ecma_ast::Callee::Expr(Box::new(
                                MemberExpr {
                                    span,
                                    obj: Box::new(Expr::Array(ArrayLit {
                                        span,
                                        elems: h
                                            .labels
                                            .iter()
                                            .map(|l| {
                                                Some(ExprOrSpread {
                                                    spread: None,
                                                    expr: Box::new(Expr::Lit(Lit::Str(Str {
                                                        span,
                                                        value: Atom::new(l.index().to_string())
                                                            .into(),
                                                        raw: None,
                                                    }))),
                                                })
                                            })
                                            .collect(),
                                    })),
                                    prop: swc_ecma_ast::MemberProp::Ident(IdentName {
                                        span,
                                        sym: Atom::new("includes"),
                                    }),
                                }
                                .into(),
                            )),
                            args: vec![ExprOrSpread {
                                spread: None,
                                expr: Box::new(Expr::Ident(Ident::new(
                                    Atom::new("cff"),
                                    span,
                                    ctxt,
                                ))),
                            }],
                            type_args: None,
                        }))),
                        cons: self
                            .process_block(&h.inner, span, ctxt)
                            .into_iter()
                            .chain(
                                if h.break_after {
                                    Some(Stmt::Break(swc_ecma_ast::BreakStmt { span, label: None }))
                                } else {
                                    None
                                }
                                .into_iter(),
                            )
                            .collect(),
                    })
                    .collect(),
            })],
        }
    }
}
impl cfg_traits::Func for Func {
    type Block = BlockId;
    type Blocks = BlockArena;
    fn blocks(&self) -> &Self::Blocks {
        &self.cfg.blocks
    }
    fn blocks_mut(&mut self) -> &mut Self::Blocks {
        &mut self.cfg.blocks
    }
    fn entry(&self) -> Self::Block {
        self.entry
    }
}
impl cfg_traits::Block<Func> for Block {
    type Terminator = End;
    fn term(&self) -> &Self::Terminator {
        &self.end
    }
    fn term_mut(&mut self) -> &mut Self::Terminator {
        &mut self.end
    }
}
impl cfg_traits::Term<Func> for End {
    type Target = BlockId;
    fn targets<'a>(&'a self) -> Box<dyn Iterator<Item = &'a Self::Target> + 'a>
    where
        Func: 'a,
    {
        Box::new(
            match &self.catch {
                Catch::Throw => None,
                Catch::Jump { pat: _, k } => Some(k),
            }
            .into_iter()
            .chain(match &self.term {
                Term::Return(_expr) => vec![],
                Term::Throw(_expr) => vec![],
                Term::Jmp(id) => vec![id],
                Term::CondJmp {
                    cond: _,
                    if_true,
                    if_false,
                } => vec![if_true, if_false],
                Term::Switch {
                    x: _,
                    blocks,
                    default,
                } => blocks.iter().map(|(_, b)| b).chain(once(default)).collect(),
                Term::Default => vec![],
            }),
        )
    }
    fn targets_mut<'a>(&'a mut self) -> Box<dyn Iterator<Item = &'a mut Self::Target> + 'a>
    where
        Func: 'a,
    {
        Box::new(
            match &mut self.catch {
                Catch::Throw => None,
                Catch::Jump { pat: _, k } => Some(k),
            }
            .into_iter()
            .chain(match &mut self.term {
                Term::Return(_expr) => vec![],
                Term::Throw(_expr) => vec![],
                Term::Jmp(id) => vec![id],
                Term::CondJmp {
                    cond: _,
                    if_true,
                    if_false,
                } => vec![if_true, if_false],
                Term::Switch {
                    x: _,
                    blocks,
                    default,
                } => blocks
                    .iter_mut()
                    .map(|(_, b)| b)
                    .chain(once(default))
                    .collect(),
                Term::Default => vec![],
            }),
        )
    }
}
impl cfg_traits::Term<Func> for BlockId {
    type Target = BlockId;
    fn targets<'a>(&'a self) -> Box<dyn Iterator<Item = &'a Self::Target> + 'a>
    where
        Func: 'a,
    {
        Box::new(once(self))
    }
    fn targets_mut<'a>(&'a mut self) -> Box<dyn Iterator<Item = &'a mut Self::Target> + 'a>
    where
        Func: 'a,
    {
        Box::new(once(self))
    }
}
impl cfg_traits::Target<Func> for BlockId {
    fn block(&self) -> <Func as cfg_traits::Func>::Block {
        *self
    }
    fn block_mut(&mut self) -> &mut <Func as cfg_traits::Func>::Block {
        self
    }
}
/// A basic block in the control flow graph.
///
/// A basic block contains a sequence of statements with no internal control flow,
/// followed by a terminator that specifies how control exits the block.
///
/// # Fields
///
/// - `stmts`: Sequential statements in this block (as SWC AST `Stmt` nodes)
/// - `end`: The block's terminator and exception handler
#[derive(Default, Clone, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct Block {
    /// Statements executed sequentially in this block
    pub stmts: Vec<Stmt>,
    /// Terminator and exception handler
    pub end: End,
}

// Define specialized BlockArena and BlockId types for this Block type
swc_ll_common::define_arena!(pub BlockArena, pub BlockId for Block);

/// The end (exit point) of a basic block.
///
/// Similar to TAC's `TPostecedent` and SSA's `SPostcedent`, this specifies
/// both normal control flow (terminator) and exception handling.
///
/// # Fields
///
/// - `catch`: Exception handler specification
/// - `term`: Normal control flow terminator
/// - `orig_span`: Original source location
#[derive(Default, Clone, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct End {
    /// Exception handler
    pub catch: Catch,
    /// Normal control flow terminator
    pub term: Term,
    /// Original source span for debugging
    pub orig_span: Option<Span>,
}
/// Exception handler specification for CFG blocks.
///
/// Specifies what happens when an exception is thrown during block execution.
/// Similar to TAC's `TCatch` but uses SWC AST types.
#[derive(Clone, Default, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub enum Catch<T = BlockId> {
    /// No exception handler - propagate to caller
    #[default]
    Throw,
    /// Jump to catch handler, binding exception to pattern
    Jump {
        /// Pattern to bind the exception value to
        pat: Pat,
        /// The catch handler block
        k: T,
    },
}

/// A block terminator specifying control flow.
///
/// Each basic block ends with exactly one terminator that determines where
/// control flow goes next. This is similar to TAC's `TTerm` but uses SWC AST
/// expression nodes for values.
#[derive(Default, Clone, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub enum Term {
    /// Return from function, optionally with a value
    Return(Option<Expr>),
    /// Throw an exception with the given expression
    Throw(Expr),
    /// Unconditional jump to another block
    Jmp(BlockId),
    /// Conditional jump based on a boolean expression
    CondJmp {
        /// The condition expression
        cond: Expr,
        /// Block to jump to if condition is truthy
        if_true: BlockId,
        /// Block to jump to if condition is falsy
        if_false: BlockId,
    },
    /// Multi-way branch (switch statement)
    Switch {
        /// The expression being switched on
        x: Expr,
        /// Case values to target blocks, in source order. A `Vec`, not a
        /// map: `HashMap` iteration order is seeded from process-global
        /// randomness, which made switch case order — and every
        /// successor-order-derived structure — nondeterministic across
        /// processes.
        blocks: Vec<(Expr, BlockId)>,
        /// Default block if no case matches
        default: BlockId,
    },
    /// Placeholder or unreachable terminator
    #[default]
    Default,
}
pub mod to_cfg;
