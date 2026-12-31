//! Static Single Assignment (SSA) form intermediate representation.
//!
//! This crate provides an SSA form representation for JavaScript/ECMAScript code,
//! which is a lower-level IR than TAC (Three-Address Code) that enforces stronger
//! invariants for optimization.
//!
//! # Static Single Assignment Form
//!
//! In SSA form:
//! - Each variable is assigned exactly once (static single assignment)
//! - Variables are versioned when they would be reassigned in non-SSA form
//! - Control flow merges use block parameters instead of φ-functions
//! - Enables more powerful dataflow analysis and optimizations
//!
//! # Block Parameters Instead of Phi Nodes
//!
//! This SSA representation uses **block parameters** instead of traditional φ-functions.
//! Basic blocks take parameters just like functions, and predecessors pass arguments
//! when jumping to them. This approach:
//! - Makes SSA construction and transformation easier to reason about
//! - Avoids edge cases that occur with φ-nodes (e.g., critical edges)
//! - Provides a cleaner representation for optimization passes
//! - Naturally handles multiple values being merged at the same point
//!
//! For example, instead of:
//! ```text
//! block:
//!   x = φ(x1 from pred1, x2 from pred2)
//! ```
//!
//! We use:
//! ```text
//! block(x):        // x is a block parameter
//!   ...
//! pred1:
//!   jump block(x1) // pass x1 as argument
//! pred2:
//!   jump block(x2) // pass x2 as argument
//! ```
//!
//! # Key Types
//!
//! - [`SFunc`]: A function in SSA form
//! - [`SCfg`]: The SSA control flow graph
//! - [`SBlock`]: A basic block with parameters (replacing φ-functions)
//! - [`SValue`]: An SSA value (operation, parameter, load, store, etc.)
//! - [`SValueW`]: A wrapper around `SValue` for arena storage
//! - [`STerm`]: Block terminator with target blocks and arguments
//! - [`STarget`]: A jump target (block + arguments for its parameters)
//!
//! # Conversion from TAC
//!
//! The primary entry point is converting from TAC to SSA form. This involves:
//! 1. Identifying variables that need versioning
//! 2. Creating block parameters at control flow merges (instead of φ-functions)
//! 3. Threading SSA values through the control flow graph
//! 4. Converting assignments to SSA form
//! 5. Passing appropriate arguments when jumping to blocks
//!
//! # Modules
//!
//! - [`consts`]: Constant propagation in SSA form
//! - [`conv`]: Conversion from TAC to SSA
//! - [`impls`]: Trait implementations for SSA types
//! - [`opt_stub`]: Optimization stub/framework
//! - [`rew`]: Rewriting passes
//! - [`simplify`]: Simplification passes

use cfg_traits::Term;
use portal_jsc_swc_util::SemanticCfg;
use ssa_traits::HasChainableValues;
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    convert::Infallible,
    iter::{empty, once},
    mem::take,
    sync::Arc,
};
use swc_common::Span;
use swc_ecma_ast::{Id as Ident, Lit, TsType, TsTypeAnn, TsTypeParamDecl};
use swc_ecma_visit::Visit;
use swc_tac::{
    Item, TCfg, TFunc, TStmt, TTerm, ValFlags,
    lam::{AtomResolver, DefaultAtomResolver},
};
use swc_tac::{LId, inlinable};
pub mod clean;
pub mod live;
pub mod consts;
// pub mod idw;
pub mod conv;
pub mod error;
pub use error::Error;
pub mod eval;
pub mod impls;
pub mod module;
pub mod opt_stub;
pub mod rew;
pub mod simplify;
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub enum EdgeKind {
    Forward,
    Backward,
}
impl SCfg {
    pub fn block_edges(&mut self, mode: EdgeKind) {
        for block_index in self.blocks.iter().map(|a| a.0).collect::<Vec<_>>() {
            let mut postcedent = take(&mut self.blocks[block_index].postcedent);
            for target in postcedent.targets_mut() {
                if match mode {
                    EdgeKind::Backward => target.block.index() <= block_index.index(),
                    EdgeKind::Forward => target.block.index() >= block_index.index(),
                } {
                    for arg in target.args.iter_mut() {
                        let value = self.values.alloc(SValueW {
                            value: SValue::EdgeBlocker {
                                value: *arg,
                                span: None,
                            },
                        });
                        self.blocks[block_index].stmts.push(value);
                        *arg = value;
                    }
                }
            }
            self.blocks[block_index].postcedent = postcedent;
        }
    }
    pub fn unblock_edges(&mut self) {
        for (_, val) in self.values.iter_mut() {
            if let SValue::EdgeBlocker { value: x, span } = &val.value {
                val.value = SValue::Item {
                    item: Item::Just { id: *x },
                    span: *span,
                }
            }
        }
    }
    pub fn equate_items(&mut self) {
        let mut map = BTreeMap::new();
        for (a, b) in self.values.iter() {
            if let SValue::Item {
                item: Item::Just { id },
                span: _,
            } = &b.value
            {
                map.insert(a, *id);
            }
        }
        for (_, b) in self.values.iter_mut() {
            for r in b.value.vals_mut() {
                while let Some(v2) = map.get(r) {
                    *r = *v2
                }
            }
        }
        for (_, b) in self.blocks.iter_mut() {
            for t in b.postcedent.targets_mut() {
                for r in t.args.iter_mut() {
                    while let Some(v2) = map.get(r) {
                        *r = *v2
                    }
                }
            }
        }
        for (_, b) in self.blocks.iter_mut() {
            b.stmts.retain(|a| !map.contains_key(a));
        }
    }
    pub fn strip_useless(&mut self) {
        let mut set = BTreeSet::new();
        for (val, SValueW { value }) in self.values.iter_mut() {
            if let SValue::Item { item, span: _ } = value {
                match item {
                    Item::Func { func: _, arrow: _ } | Item::Undef | Item::Lit { lit: _ } => {
                        set.insert(val);
                    }
                    _ => {}
                }
            }
        }
        for (_, b) in self.values.iter_mut() {
            for r in b.value.vals_mut() {
                set.remove(r);
            }
        }
        for (_, b) in self.blocks.iter_mut() {
            for t in b.postcedent.targets_mut() {
                for r in t.args.iter_mut() {
                    set.remove(r);
                }
            }
        }
        for (_, b) in self.blocks.iter_mut() {
            b.stmts.retain(|a| !set.contains(a));
        }
    }
}
/// A function in Static Single Assignment (SSA) form.
///
/// Represents a complete function with its SSA control flow graph. Unlike TAC,
/// all values in SSA form are assigned exactly once, and control flow merges
/// are handled explicitly through block parameters.
///
/// # Fields
///
/// - `cfg`: The SSA control flow graph containing all blocks and values
/// - `entry`: The entry block identifier
/// - `is_generator`: Whether this is a generator function
/// - `is_async`: Whether this is an async function
/// - `ts_params`: Optional TypeScript type annotations for parameters
#[derive(Clone, Debug)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct SFunc {
    /// The SSA control flow graph
    pub cfg: SCfg,
    /// The entry block (where execution begins)
    pub entry: SBlockId,
    /// Whether this is a generator function (function*)
    pub is_generator: bool,
    /// Whether this is an async function
    pub is_async: bool,
    /// Optional TypeScript type annotations for parameters
    pub ts_params: Vec<Option<TsType>>,
}

// Manual PartialEq/Eq for SFunc (SCfg contains arenas)
impl PartialEq for SFunc {
    fn eq(&self, other: &Self) -> bool {
        self.cfg == other.cfg
            && self.entry == other.entry
            && self.is_generator == other.is_generator
            && self.is_async == other.is_async
            && self.ts_params == other.ts_params
    }
}

impl Eq for SFunc {}

impl TryFrom<TFunc> for SFunc {
    type Error = Error;
    fn try_from(value: TFunc) -> Result<Self, Self::Error> {
        TryFrom::try_from(&value)
    }
}
/// The SSA control flow graph for a function.
///
/// Contains all basic blocks and SSA values for a function. Unlike TAC's TCfg,
/// this uses a value arena where each value has a unique ID and is referenced
/// by other values and block terminators.
///
/// # Fields
///
/// - `blocks`: Arena of all basic blocks in the function
/// - `values`: Arena of all SSA values (operations, parameters, etc.)
/// - `ts`: TypeScript type annotations for SSA values
/// - `decls`: Set of declared variables (for non-SSA variables)
/// - `generics`: Optional generic type parameters
/// - `ts_retty`: Optional TypeScript return type annotation
/// - `resolver`: Atom resolver for generating fresh variable names
#[derive(Clone, Debug)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct SCfg {
    /// Arena containing all basic blocks
    pub blocks: SBlockArena,
    /// Arena containing all SSA values
    pub values: SValueArena,
    /// TypeScript type annotations for values
    pub ts: BTreeMap<SValueId, TsType>,
    /// Set of declared variables (may be accessed non-SSA style)
    pub decls: BTreeSet<Ident>,
    /// Generic type parameters (if this is a generic function)
    pub generics: Option<TsTypeParamDecl>,
    /// TypeScript return type annotation
    pub ts_retty: Option<TsTypeAnn>,
    /// Atom resolver for generating fresh identifiers
    pub resolver: Arc<dyn AtomResolver>,
}

// Manual PartialEq/Eq for SCfg (AtomResolver is not comparable)
impl PartialEq for SCfg {
    fn eq(&self, other: &Self) -> bool {
        self.blocks == other.blocks
            && self.values == other.values
            && self.ts == other.ts
            && self.decls == other.decls
            && self.generics == other.generics
            && self.ts_retty == other.ts_retty
        // Note: resolver (AtomResolver) is intentionally not compared
    }
}

impl Eq for SCfg {}

impl Default for SCfg {
    fn default() -> Self {
        Self {
            blocks: Default::default(),
            values: Default::default(),
            ts: Default::default(),
            decls: Default::default(),
            generics: Default::default(),
            ts_retty: Default::default(),
            resolver: Arc::new(DefaultAtomResolver::default()),
        }
    }
}
impl SCfg {
    pub fn inputs(&self, block: SBlockId, param: usize) -> impl Iterator<Item = SValueId> {
        self.blocks.iter().flat_map(move |k| {
            k.1.postcedent
                .term
                .targets()
                .filter_map(move |t| {
                    if t.block == block {
                        t.args.get(param).cloned()
                    } else {
                        None
                    }
                })
                .chain(k.1.postcedent.catch.targets().filter_map(move |t| {
                    if t.block == block {
                        t.args.get(param.wrapping_sub(1)).cloned()
                    } else {
                        None
                    }
                }))
        })
    }
    pub fn input(&self, block: SBlockId, param: usize) -> Option<SValueId> {
        let mut i = self.inputs(block, param);
        let a = i.next()?;
        for j in i {
            if j != a {
                return None;
            }
        }
        Some(a)
    }
    pub fn taints_object(&self, value_id: &SValueId) -> bool {
        return self.blocks.iter().any(|block_entry| {
            block_entry.1.stmts.iter().any(|stmt_id| {
                let mut current_value = *stmt_id;
                loop {
                    return match &self.values[current_value].value {
                        SValue::Assign { target, val: _ } => target.taints_object(value_id),
                        SValue::Item { item, span: _ } => item.taints_object(value_id),
                        SValue::Param { block, idx, ty: _ } => match self.input(*block, *idx) {
                            None => true,
                            Some(input_value) => {
                                current_value = input_value;
                                continue;
                            }
                        },
                        _ => true,
                    };
                }
            }) || block_entry.1.postcedent.term.taints_object(value_id)
        });
    }
    pub fn refs(&self) -> BTreeSet<Ident> {
        self.values
            .iter()
            .flat_map(|(_value_id, value_wrapper)| match &value_wrapper.value {
                SValue::LoadId(target) | SValue::StoreId { target, val: _ } => {
                    [target.clone()].into_iter().collect::<BTreeSet<Ident>>()
                }
                SValue::Item { item, span: _ } => {
                    item.funcs().flat_map(|func| func.cfg.externals()).collect()
                }
                _ => Default::default(),
            })
            .collect()
    }
    pub fn externals(&self) -> BTreeSet<Ident> {
        self.refs()
            .into_iter()
            .filter(|ident| !self.decls.contains(ident))
            .collect()
    }
}
/// An SSA basic block with parameters.
///
/// Unlike TAC blocks which only contain statements, SSA blocks have parameters
/// that replace traditional φ-functions. When control flow jumps to this block
/// from different predecessors, each predecessor provides arguments that are
/// bound to these parameters.
///
/// This design makes SSA construction and transformation easier by avoiding the
/// edge cases that occur with φ-nodes, such as critical edges and the ordering
/// of φ-functions at block entry.
///
/// # Structure
///
/// ```text
/// Block(param1, param2, ...):    // Parameters replace φ-functions
///   stmt1
///   stmt2
///   ...
///   terminator(target_block(arg1, arg2, ...))
/// ```
///
/// # Fields
///
/// - `params`: Block parameters (replace φ-functions for merging values)
/// - `stmts`: SSA value computations in this block
/// - `postcedent`: Terminator specifying control flow and exception handling
#[derive(Default, Clone, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct SBlock {
    /// Block parameters (each is an SSA value ID with metadata)
    pub params: Vec<(SValueId, ())>,
    /// SSA values computed in this block (references into the value arena)
    pub stmts: Vec<SValueId>,
    /// Block terminator and exception handler
    pub postcedent: SPostcedent,
}

// Define specialized SBlockArena and SBlockId types
swc_ll_common::define_arena!(pub SBlockArena, pub SBlockId for SBlock);
/// The postcedent (exit point) of an SSA basic block.
///
/// Similar to TAC's `TPostcedent`, but with SSA-specific semantics where
/// block targets include arguments for the target block's parameters.
///
/// # Type Parameters
///
/// - `I`: SSA value identifier type (defaults to `SValueId`)
/// - `B`: Block identifier type (defaults to `SBlockId`)
///
/// # Fields
///
/// - `term`: Normal control flow terminator with target blocks
/// - `catch`: Exception handler specification
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct SPostcedent<I = SValueId, B = SBlockId> {
    /// Normal control flow terminator
    pub term: STerm<I, B>,
    /// Exception handler
    pub catch: SCatch<I, B>,
}
impl<I, B> Default for SPostcedent<I, B> {
    fn default() -> Self {
        Self {
            term: Default::default(),
            catch: Default::default(),
        }
    }
}
/// An SSA value representing a computation, parameter, or memory operation.
///
/// Each `SValue` represents a single value in the SSA form. Values are stored
/// in an arena and referenced by their ID. Most values compute something based
/// on other SSA value IDs.
///
/// # Type Parameters
///
/// - `I`: SSA value identifier type (defaults to `SValueId`)
/// - `B`: Block identifier type (defaults to `SBlockId`)
/// - `F`: Function type (defaults to `SFunc`)
///
/// # Variants
///
/// - `Param`: A block parameter (φ-function input)
/// - `Item`: A computation/operation from the TAC `Item` type
/// - `Assign`: An assignment to a left-hand side location
/// - `LoadId`: Load a non-SSA variable by name
/// - `StoreId`: Store to a non-SSA variable by name
/// - `EdgeBlocker`: A temporary barrier for managing SSA construction on edges
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[non_exhaustive]
pub enum SValue<I = SValueId, B = SBlockId, F = SFunc> {
    /// A block parameter (bound when jumping to the block)
    Param {
        /// The block this parameter belongs to
        block: B,
        /// The parameter index within the block
        idx: usize,
        /// Type metadata (currently unused)
        ty: (),
    },
    /// A computed value/operation
    Item {
        /// The operation or value
        item: Item<I, F>,
        /// Source location for debugging
        span: Option<Span>,
    },
    /// An assignment to a location (member, private field, etc.)
    Assign {
        /// The target location
        target: LId<I>,
        /// The value being assigned
        val: I,
    },
    /// Load a variable by name (for non-SSA variables)
    LoadId(Ident),
    /// Store to a variable by name (for non-SSA variables)
    StoreId {
        /// The variable name
        target: Ident,
        /// The value being stored
        val: I,
    },
    /// Temporary edge blocker used during SSA construction
    EdgeBlocker {
        /// The underlying value
        value: I,
        /// Source location
        span: Option<Span>,
    },
}
impl<I, B, F> SValue<I, B, F> {
    pub fn nothrow(&self) -> bool {
        match self {
            SValue::Param {
                block: _,
                idx: _,
                ty: _,
            } => true,
            SValue::Item { item, span: _ } => item.nothrow(),
            SValue::Assign { target, val: _ } => target.nothrow(),
            SValue::LoadId(_) => true,
            SValue::StoreId { target: _, val: _ } => true,
            SValue::EdgeBlocker { value: _, span: _ } => true,
        }
    }
    pub fn will_store(&self, id: &Ident) -> bool {
        match self {
            SValue::StoreId { target, val } if target == id => true,
            SValue::Item { item, span } if item.will_store(id) => true,
            _ => false,
        }
    }
}
impl<I: Copy, B, F> SValue<I, B, F> {
    pub fn vals<'a>(&'a self) -> Box<dyn Iterator<Item = I> + 'a> {
        match self {
            SValue::Param {
                block: _,
                idx: _,
                ty: _,
            } => Box::new(empty()),
            SValue::Item { item, span: _ } => Box::new(item.refs().copied()),
            SValue::Assign { target, val } => {
                let v = once(*val);
                let w: Box<dyn Iterator<Item = &I> + '_> = match target {
                    LId::Id { id: _ } => todo!(),
                    LId::Member { obj, mem } => Box::new([obj, &mem[0]].into_iter()),
                    _ => todo!(),
                };
                Box::new(v.chain(w.cloned()))
            }
            SValue::LoadId(_) => Box::new(empty()),
            SValue::StoreId { target: _, val } => Box::new(once(*val)),
            SValue::EdgeBlocker { value: a, span: _ } => Box::new(once(*a)),
        }
    }
}
impl<I, B, F> SValue<I, B, F> {
    pub fn as_ref(&self) -> SValue<&I, &B, &F> {
        match self {
            SValue::Param { block, idx, ty } => SValue::Param {
                block,
                idx: *idx,
                ty: *ty,
            },
            SValue::Item { item, span } => SValue::Item {
                item: item.as_ref(),
                span: *span,
            },
            SValue::Assign { target, val } => SValue::Assign {
                target: target
                    .as_ref()
                    .map2(&mut (), &mut |_, a| Ok::<_, Infallible>(a), &mut |_, b| {
                        Ok([&b[0]])
                    })
                    .unwrap(),
                val,
            },
            SValue::LoadId(v) => SValue::LoadId(v.clone()),
            SValue::StoreId { target, val } => SValue::StoreId {
                target: target.clone(),
                val,
            },
            SValue::EdgeBlocker { value: v, span } => SValue::EdgeBlocker {
                value: v,
                span: *span,
            },
        }
    }
    pub fn as_mut(&mut self) -> SValue<&mut I, &mut B, &mut F> {
        match self {
            SValue::Param { block, idx, ty } => SValue::Param {
                block,
                idx: *idx,
                ty: *ty,
            },
            SValue::Item { item, span } => SValue::Item {
                item: item.as_mut(),
                span: *span,
            },
            SValue::Assign { target, val } => SValue::Assign {
                target: target
                    .as_mut()
                    .map2(&mut (), &mut |_, a| Ok::<_, Infallible>(a), &mut |_, b| {
                        Ok([&mut b[0]])
                    })
                    .unwrap(),
                val,
            },
            SValue::LoadId(v) => SValue::LoadId(v.clone()),
            SValue::StoreId { target, val } => SValue::StoreId {
                target: target.clone(),
                val,
            },
            SValue::EdgeBlocker { value: v, span } => SValue::EdgeBlocker {
                value: v,
                span: *span,
            },
        }
    }
    pub fn map<J, C, G, X, E>(
        self,
        cx: &mut X,
        ident: &mut (dyn FnMut(&mut X, I) -> Result<J, E> + '_),
        block_: &mut (dyn FnMut(&mut X, B) -> Result<C, E> + '_),
        fun: &mut (dyn FnMut(&mut X, F) -> Result<G, E> + '_),
    ) -> Result<SValue<J, C, G>, E> {
        Ok(match self {
            SValue::Param { block, idx, ty } => SValue::Param {
                block: block_(cx, block)?,
                idx,
                ty,
            },
            SValue::Item { item, span } => SValue::Item {
                item: item.map2(cx, ident, fun)?,
                span,
            },
            SValue::Assign { target, val } => SValue::Assign {
                target: target.map(&mut |a| ident(cx, a))?,
                val: ident(cx, val)?,
            },
            SValue::LoadId(a) => SValue::LoadId(a),
            SValue::StoreId { target, val } => SValue::StoreId {
                target,
                val: ident(cx, val)?,
            },
            SValue::EdgeBlocker { value: i, span } => SValue::EdgeBlocker {
                value: ident(cx, i)?,
                span,
            },
        })
    }
    pub fn vals_ref<'a>(&'a self) -> Box<dyn Iterator<Item = &'a I> + 'a> {
        match self {
            SValue::Param {
                block: _,
                idx: _,
                ty: _,
            } => Box::new(empty()),
            SValue::Item { item, span: _ } => Box::new(item.refs()),
            SValue::Assign { target, val } => {
                let v = once(val);
                let w: Box<dyn Iterator<Item = &I> + '_> = match target {
                    LId::Id { id: _ } => todo!(),
                    LId::Member { obj, mem } => Box::new([obj, &mem[0]].into_iter()),
                    _ => todo!(),
                };
                Box::new(v.chain(w))
            }
            SValue::LoadId(_) => Box::new(empty()),
            SValue::StoreId { target: _, val } => Box::new(once(val)),
            SValue::EdgeBlocker { value: a, span: _ } => Box::new(once(a)),
        }
    }
    pub fn vals_mut<'a>(&'a mut self) -> Box<dyn Iterator<Item = &'a mut I> + 'a> {
        match self {
            SValue::Param {
                block: _,
                idx: _,
                ty: _,
            } => Box::new(empty()),
            SValue::Item { item, span: _ } => item.refs_mut(),
            SValue::Assign { target, val } => {
                let v = once(val);
                let w: Box<dyn Iterator<Item = &mut I> + '_> = match target {
                    LId::Id { id: _ } => todo!(),
                    LId::Member { obj, mem } => Box::new([obj, &mut mem[0]].into_iter()),
                    _ => todo!(),
                };
                Box::new(v.chain(w))
            }
            SValue::LoadId(_) => Box::new(empty()),
            SValue::StoreId { target: _, val } => Box::new(once(val)),
            SValue::EdgeBlocker { value: a, span: _ } => Box::new(once(a)),
        }
    }
}
/// A wrapper around `SValue` for storage in an arena.
///
/// This newtype wrapper allows the value arena to store `SValue` instances
/// with a unique ID. The `#[repr(transparent)]` ensures there's no overhead
/// from the wrapper.
#[repr(transparent)]
#[derive(Clone, Debug)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct SValueW {
    /// The wrapped SSA value
    pub value: SValue,
}

// Manual PartialEq/Eq implementation for SValueW
impl PartialEq for SValueW {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl Eq for SValueW {}

// Define specialized SValueArena and SValueId types
swc_ll_common::define_arena!(pub SValueArena, pub SValueId for SValueW);
impl From<SValue> for SValueW {
    fn from(value: SValue) -> Self {
        Self { value }
    }
}
impl From<SValueW> for SValue {
    fn from(value: SValueW) -> Self {
        value.value
    }
}
/// Exception handler specification for SSA blocks.
///
/// Similar to TAC's `TCatch`, but uses `STarget` to pass the exception value
/// as an argument to the catch block's parameter.
///
/// # Type Parameters
///
/// - `I`: SSA value identifier type (defaults to `SValueId`)
/// - `B`: Block identifier type (defaults to `SBlockId`)
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[non_exhaustive]
#[derive(Default)]
pub enum SCatch<I = SValueId, B = SBlockId> {
    /// No exception handler - propagate to caller
    #[default]
    Throw,
    /// Jump to catch handler with exception as argument
    Just {
        /// Target block and arguments (exception value)
        target: STarget<I, B>,
    },
}
/// A jump target in SSA form, consisting of a block and arguments.
///
/// In SSA form, when jumping to a block, we must provide values for all of
/// that block's parameters. This struct packages the target block ID with
/// the argument values.
///
/// # Type Parameters
///
/// - `I`: SSA value identifier type (defaults to `SValueId`)
/// - `B`: Block identifier type (defaults to `SBlockId`)
///
/// # Fields
///
/// - `block`: The target block identifier
/// - `args`: Values to bind to the target block's parameters
///
/// # Example
///
/// ```text
/// // Jump to block 5 with arguments [v1, v2]
/// STarget { block: 5, args: vec![v1, v2] }
/// ```
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[cfg_attr(
    feature = "rkyv-impl",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct STarget<I = SValueId, B = SBlockId> {
    /// The target block to jump to
    pub block: B,
    /// Arguments to pass to the block's parameters
    pub args: Vec<I>,
}

/// A block terminator in SSA form.
///
/// This is a type alias for `TTerm` (from TAC) but parameterized with `STarget`
/// instead of plain block IDs. This allows each branch to carry arguments for
/// the target block's parameters, which is essential for SSA form.
///
/// All the variants from `TTerm` are available:
/// - `Return`: Return from function
/// - `Throw`: Throw exception
/// - `Jmp`: Unconditional jump with arguments
/// - `CondJmp`: Conditional branch with arguments for both targets
/// - `Switch`: Multi-way branch with arguments for each case
/// - `Tail`: Tail call
pub type STerm<I = SValueId, B = SBlockId> = TTerm<STarget<I, B>, I>;
// #[derive(Clone, Debug, PartialEq, Eq)]
// #[non_exhaustive]
// pub enum STerm<I = SValueId, B = SBlockId> {
//     Throw(I),
//     Return(Option<I>),
//     Jmp(STarget<I, B>),
//     CondJmp {
//         cond: I,
//         if_true: STarget<I, B>,
//         if_false: STarget<I, B>,
//     },
//     Switch {
//         x: I,
//         blocks: Vec<(I, STarget<I, B>)>,
//         default: STarget<I, B>,
//     },
//     Default,
// }
// impl<I, B> Default for STerm<I, B> {
//     fn default() -> Self {
//         Self::Default
//     }
// }
impl SCfg {
    pub fn add_blockparam(&mut self, block_id: SBlockId) -> SValueId {
        let val = SValue::Param {
            block: block_id,
            idx: self.blocks[block_id].params.len(),
            ty: (),
        };
        let val = self.values.alloc(val.into());
        self.blocks[block_id].params.push((val, ()));
        val
    }
    pub fn do_consts(&mut self, semantic: &SemanticCfg) {
        self.unblock_edges();
        let mut m = BTreeMap::new();
        let mut aliases = BTreeMap::new();
        for (k, v) in self.values.iter() {
            if let SValue::Param { block, idx, ty: _ } = &v.value {
                if let Some(i) = self.input(*block, *idx) {
                    aliases.insert(k, i);
                }
                continue;
            };
            if let Some(v) = v.value.const_in(semantic, self, true, ()) {
                m.insert(k, v);
                continue;
            };
            if let SValue::Item {
                item: Item::Just { id },
                span: _,
            } = &v.value
            {
                aliases.insert(k, *id);
            }
        }
        for (k, v) in m {
            self.values[k].value = SValue::Item {
                item: Item::Lit { lit: v },
                span: None,
            };
        }
        for r in self.blocks.iter_mut().flat_map(|a| {
            a.1.stmts
                .iter_mut()
                .chain(a.1.postcedent.values_chain_mut())
        }) {
            while let Some(x) = aliases.get(r) {
                *r = *x
            }
        }
    }
}
struct TestVisitor;
impl Visit for TestVisitor {
    fn visit_function(&mut self, node: &swc_ecma_ast::Function) {
        let tfunc = TFunc::try_from(node.clone()).unwrap();

        SFunc::try_from(tfunc).unwrap();
    }
}
#[cfg(test)]
mod tests {
    use swc_ecma_visit::VisitWith;

    use crate::TestVisitor;

    portal_solutions_swibb::simple_module_test!(test_conv ["
    export function foo(a, b){
    return a + b 
    }
    "] => |sm,module|{

        module.visit_with(&mut TestVisitor);
    });

    /// Regression test: function parameters must be represented by their SSA block-param
    /// values, not by raw `SValue::LoadId` nodes.
    ///
    /// Before the fix, `ToSSAConverter::load()` would fall through to emitting
    /// `SValue::LoadId(ident)` for any name absent from `state`.  Parameters are
    /// intentionally absent from `state` (they live in `decls`'s complement), so
    /// every parameter reference silently became a by-name load instead of the
    /// `SValue::Param` that was already allocated in the entry block.
    portal_solutions_swibb::simple_module_test!(test_params_no_load_id ["
    export function foo(a, b){
    return a + b 
    }
    "] => |_sm, module| {
        use swc_ecma_visit::Visit;
        use crate::{SFunc, SValue};
        use swc_tac::TFunc;

        struct ParamLoadIdChecker;
        impl Visit for ParamLoadIdChecker {
            fn visit_function(&mut self, node: &swc_ecma_ast::Function) {
                let tfunc = TFunc::try_from(node.clone()).unwrap();
                // Capture the parameter names before consuming tfunc.
                let param_names: std::collections::BTreeSet<_> =
                    tfunc.params.iter().cloned().collect();

                let sfunc = SFunc::try_from(tfunc).unwrap();

                // No value in the SSA CFG should be a LoadId whose name matches
                // one of the function's parameters.  Such a node means the
                // parameter was looked up by name instead of via its block param.
                for (_id, val) in sfunc.cfg.values.iter() {
                    if let SValue::LoadId(ident) = &val.value {
                        assert!(
                            !param_names.contains(ident),
                            "parameter `{:?}` was emitted as SValue::LoadId instead of \
                             being resolved to its SSA block-param value",
                            ident
                        );
                    }
                }
            }
        }

        module.visit_with(&mut ParamLoadIdChecker);
    });

    /// Object-literal setters must preserve their source parameter through
    /// TAC and SSA instead of substituting `__setter_value` while leaving the
    /// body to read the source name as an extern.
    portal_solutions_swibb::simple_module_test!(test_object_setter_preserves_parameter_binding ["
    export function make() {
        return { set value(next) { this.stored = next; } };
    }
    "] => |_sm, module| {
        use std::cell::Cell;
        use crate::{SFunc, SValue};
        use swc_cfg::module::CfgModule;
        use swc_tac::{Item, PropVal, module::TModule};

        let cfg = CfgModule::try_from(module.clone()).unwrap();
        let tac = TModule::try_from(cfg).unwrap();
        let seen_setter = Cell::new(false);
        let mut stack = vec![&tac.body];
        stack.extend(tac.funcs.values());
        while let Some(func) = stack.pop() {
            for (_block_id, block) in func.cfg.blocks.iter() {
                for stmt in block.stmts.iter() {
                    match &stmt.right {
                        Item::Func { func: inner, .. } => stack.push(inner),
                        Item::Obj { members } => {
                            for (_key, property) in members {
                                match property {
                                    PropVal::Getter(inner)
                                    | PropVal::Setter(inner)
                                    | PropVal::Method(inner) => stack.push(inner),
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            let is_setter = func.params.iter().any(|ident| {
                &*ident.0 == "next" || &*ident.0 == "__setter_value"
            });
            if !is_setter {
                continue;
            }
            seen_setter.set(true);
            assert!(
                func.params.iter().any(|ident| &*ident.0 == "next"),
                "setter parameter was replaced: {:?}",
                func.params,
            );
            assert!(
                !func.params.iter().any(|ident| &*ident.0 == "__setter_value"),
                "synthetic setter parameter leaked into TAC",
            );
            let sfunc = SFunc::try_from(func.clone()).unwrap();
            for (_id, value) in sfunc.cfg.values.iter() {
                if let SValue::LoadId(ident) = &value.value {
                    assert!(
                        &*ident.0 != "next",
                        "setter body reads `next` as an extern instead of its SSA parameter",
                    );
                }
            }
        }
        assert!(seen_setter.get(), "test did not visit the object setter");
    });

    /// A direct throw after assigning a live local must forward the updated
    /// value along its exceptional edge, not the value from the block entry.
    portal_solutions_swibb::simple_module_test!(test_throw_edge_forwards_current_live_values ["
    export function foo() {
        let marker = { value: 41 };
        try { throw marker; }
        catch (error) { return error === marker ? 42 : 0; }
    }
    "] => |_sm, module| {
        use crate::{SFunc, SCatch, STerm};
        use swc_ecma_visit::Visit;
        use swc_tac::TFunc;

        struct ThrowEdgeChecker;
        impl Visit for ThrowEdgeChecker {
            fn visit_function(&mut self, node: &swc_ecma_ast::Function) {
                let sfunc = SFunc::try_from(TFunc::try_from(node.clone()).unwrap()).unwrap();
                let (thrown, target) = sfunc
                    .cfg
                    .blocks
                    .iter()
                    .find_map(|(_, block)| match (
                        &block.postcedent.term,
                        &block.postcedent.catch,
                    ) {
                        (STerm::Throw(value), SCatch::Just { target }) => {
                            Some((*value, target))
                        }
                        _ => None,
                    })
                    .expect("throw must have a lexical catch edge");
                assert!(
                    target.args.contains(&thrown),
                    "catch edge must forward the latest assigned value used by throw"
                );
            }
        }

        module.visit_with(&mut ThrowEdgeChecker);
    });

    /// `SCfg::inline_iifes` should eliminate a direct call to a single-block IIFE, leaving
    /// its body's own operations spliced directly into the caller instead of a residual
    /// `Item::Call { callee: TCallee::Val(_), .. }`.
    portal_solutions_swibb::simple_module_test!(test_inline_iifes ["
    export function foo(a, b){
    return (function(x, y){ return x + y; })(a, b);
    }
    "] => |_sm, module| {
        use swc_ecma_visit::Visit;
        use crate::{SFunc, SValue};
        use swc_tac::{Item, TCallee, TFunc};

        struct IifeChecker;
        impl Visit for IifeChecker {
            fn visit_function(&mut self, node: &swc_ecma_ast::Function) {
                let tfunc = TFunc::try_from(node.clone()).unwrap();
                let mut sfunc = SFunc::try_from(tfunc).unwrap();
                sfunc.cfg.inline_iifes();

                for (_id, block) in sfunc.cfg.blocks.iter() {
                    for &sid in &block.stmts {
                        if let SValue::Item {
                            item: Item::Call { callee: TCallee::Val(_), .. },
                            span: _,
                        } = &sfunc.cfg.values[sid].value
                        {
                            panic!("expected the IIFE call to be inlined away, found one still present");
                        }
                    }
                }
            }
        }

        module.visit_with(&mut IifeChecker);
    });

    /// Regression (DreamComp #33): a private-method call `this.#m(v)` lowers
    /// to `TCallee::PrivateMember`, whose `Private.ctxt` must carry the class
    /// body's hygiene mark — the same `SyntaxContext` the declaration's
    /// `PropKey` carries. The TAC call conversion previously defaulted it,
    /// so the call site and the declaration disagreed on the private slot
    /// identity and the callee never resolved.
    portal_solutions_swibb::simple_module_test!(private_member_call_keeps_hygiene_ctxt ["
    class C { #m(v) { return v; } run(v) { return this.#m(v); } }
    export function f() { return new C().run(1); }
    "] => |_sm, module| {
        use swc_cfg::module::CfgModule;
        use swc_ll_common::{PrivateKind, PropKey};
        use swc_tac::{Item, TCallee, module::TModule};

        let cfg = CfgModule::try_from(module).expect("CFG lowering");
        let tac = TModule::try_from(cfg).expect("TAC lowering");

        // Collect every private declaration's (name, ctxt) and every
        // PrivateMember call site's (name, ctxt), recursively through
        // nested function bodies.
        fn walk(
            func: &swc_tac::TFunc,
            decls: &mut Vec<(swc_atoms::Atom, swc_common::SyntaxContext)>,
            calls: &mut Vec<(swc_atoms::Atom, swc_common::SyntaxContext)>,
        ) {
            for (_bid, block) in func.cfg.blocks.iter() {
                for stmt in &block.stmts {
                    if let Item::Class(class) = &stmt.right {
                        for (_flags, key, prop) in &class.members {
                            if let PropKey::Lit(sym) = key
                                && let PrivateKind::Private(ctxt) = &sym.ctx
                            {
                                decls.push((sym.sym.clone(), *ctxt));
                            }
                            match prop {
                                swc_tac::PropVal::Method(g)
                                | swc_tac::PropVal::Getter(g)
                                | swc_tac::PropVal::Setter(g) => walk(g, decls, calls),
                                _ => {}
                            }
                        }
                        if let Some(ctor) = &class.constructor {
                            walk(ctor, decls, calls);
                        }
                    }
                }
                match &block.post.term {
                    swc_tac::TTerm::Tail { callee, .. } => {
                        if let TCallee::PrivateMember { member, .. } = callee {
                            calls.push((member.sym.clone(), member.ctxt));
                        }
                    }
                    _ => {}
                }
                for stmt in &block.stmts {
                    if let Item::Call { callee, .. } = &stmt.right
                        && let TCallee::PrivateMember { member, .. } = callee
                    {
                        calls.push((member.sym.clone(), member.ctxt));
                    }
                }
            }
        }

        let mut decls = Vec::new();
        let mut calls = Vec::new();
        walk(&tac.body, &mut decls, &mut calls);
        assert!(!decls.is_empty(), "fixture should declare a private member");
        assert!(!calls.is_empty(), "fixture should call a private member");
        for (name, ctxt) in &calls {
            assert!(
                decls.iter().any(|(dname, dctxt)| dname == name && dctxt == ctxt),
                "private call site `{name}` must carry the declaration's hygiene ctxt"
            );
        }
    });

    /// Regression (DreamComp #33): a parameter read by a nested closure is
    /// observed through the runtime context, so the entry shim must seed it
    /// with a `StoreId` and the body's own reads must become `LoadId`s.
    /// Previously the `load()` params shortcut resolved the body's reads to
    /// the entry block-param and nothing ever wrote the context, so closures
    /// read `undefined`.
    portal_solutions_swibb::simple_module_test!(captured_param_seeds_context ["
    export function foo(a, b){
    const g = function() { return a; };
    return g() + b + a;
    }
    "] => |_sm, module| {
        use swc_ecma_visit::Visit;
        use crate::{SFunc, SValue};
        use swc_tac::TFunc;

        struct CaptureChecker;
        impl Visit for CaptureChecker {
            fn visit_function(&mut self, node: &swc_ecma_ast::Function) {
                let is_foo = node
                    .body
                    .as_ref()
                    .is_some_and(|b| !b.stmts.is_empty());
                if !is_foo {
                    return;
                }
                let tfunc = TFunc::try_from(node.clone()).unwrap();
                let param_names: std::collections::BTreeSet<_> =
                    tfunc.params.iter().cloned().collect();
                if !param_names.iter().any(|(sym, _)| &**sym == "a") {
                    return;
                }
                let sfunc = SFunc::try_from(tfunc).unwrap();
                let shim = &sfunc.cfg.blocks[sfunc.entry];
                let seeds_a = shim.stmts.iter().any(|sid| {
                    matches!(
                        &sfunc.cfg.values[*sid].value,
                        SValue::StoreId { target, .. } if &*target.0 == "a"
                    )
                });
                assert!(
                    seeds_a,
                    "captured param `a` must be seeded into the context from the entry shim"
                );
                let reads_a_by_name = sfunc.cfg.values.iter().any(|(_id, v)| {
                    matches!(&v.value, SValue::LoadId(id) if &*id.0 == "a")
                });
                assert!(
                    reads_a_by_name,
                    "the body's own read of captured param `a` must be a by-name LoadId"
                );
            }
        }

        module.visit_with(&mut CaptureChecker);
    });
}
