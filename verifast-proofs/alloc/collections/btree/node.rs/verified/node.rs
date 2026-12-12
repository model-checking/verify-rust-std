// This is an attempt at an implementation following the ideal
//
// ```
// struct BTreeMap<K, V> {
//     height: usize,
//     root: Option<Box<Node<K, V, height>>>
// }
//
// struct Node<K, V, height: usize> {
//     keys: [K; 2 * B - 1],
//     vals: [V; 2 * B - 1],
//     edges: [if height > 0 { Box<Node<K, V, height - 1>> } else { () }; 2 * B],
//     parent: Option<(NonNull<Node<K, V, height + 1>>, u16)>,
//     len: u16,
// }
// ```
//
// Since Rust doesn't actually have dependent types and polymorphic recursion,
// we make do with lots of unsafety.

// A major goal of this module is to avoid complexity by treating the tree as a generic (if
// weirdly shaped) container and avoiding dealing with most of the B-Tree invariants. As such,
// this module doesn't care whether the entries are sorted, which nodes can be underfull, or
// even what underfull means. However, we do rely on a few invariants:
//
// - Trees must have uniform depth/height. This means that every path down to a leaf from a
//   given node has exactly the same length.
// - A node of length `n` has `n` keys, `n` values, and `n + 1` edges.
//   This implies that even an empty node has at least one edge.
//   For a leaf node, "having an edge" only means we can identify a position in the node,
//   since leaf edges are empty and need no data representation. In an internal node,
//   an edge both identifies a position and contains a pointer to a child node.

#[cfg(kani)]
use core::kani;
use core::marker::PhantomData;
use core::mem::{self, MaybeUninit};
use core::num::NonZero;
use core::ptr::{self, NonNull};
use core::slice::SliceIndex;

use safety::{ensures, requires};

use crate::alloc::{Allocator, AllocatorClone, Layout};
use crate::boxed::Box;

const B: usize = 6;
pub(super) const CAPACITY: usize = 2 * B - 1;
pub(super) const MIN_LEN_AFTER_SPLIT: usize = B - 1;
const KV_IDX_CENTER: usize = B - 1;
const EDGE_IDX_LEFT_OF_CENTER: usize = B - 1;
const EDGE_IDX_RIGHT_OF_CENTER: usize = B;

/// The underlying representation of leaf nodes and part of the representation of internal nodes.
struct LeafNode<K, V> {
    /// We want to be covariant in `K` and `V`.
    parent: Option<NonNull<InternalNode<K, V>>>,

    /// This node's index into the parent node's `edges` array.
    /// `*node.parent.edges[node.parent_idx]` should be the same thing as `node`.
    /// This is only guaranteed to be initialized when `parent` is non-null.
    parent_idx: MaybeUninit<u16>,

    /// The number of keys and values this node stores.
    len: u16,

    /// The arrays storing the actual data of the node. Only the first `len` elements of each
    /// array are initialized and valid.
    keys: [MaybeUninit<K>; CAPACITY],
    vals: [MaybeUninit<V>; CAPACITY],
}

impl<K, V> LeafNode<K, V> {
    /// Initializes a new `LeafNode` in-place.
    ///
    /// # Safety
    ///
    /// The caller must ensure that `this` points to a (possibly uninitialized) `LeafNode`
    #[requires(core::ub_checks::can_write(this))]
    #[ensures(|_| unsafe { (*this).parent.is_none() })]
    #[ensures(|_| unsafe { (*this).len == 0 })]
    #[cfg_attr(kani, kani::modifies(this))]
    unsafe fn init(this: *mut Self) /*@
        req thread_token(?t) &*& (*this).parent |-?-> _ &*& (*this).len |-?-> _;
    @*//*@
        ens thread_token(t) &*& (*this).parent |-> std::option::Option::None &*& (*this).len |-> 0;
    @*//*@
        on_unwind_ens false;
    @*/{
        // As a general policy, we leave fields uninitialized if they can be, as this should
        // be both slightly faster and easier to track in Valgrind.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            // parent_idx, keys, and vals are all MaybeUninit
            (&raw mut (*this).parent).write(None);
            (&raw mut (*this).len).write(0);
        }
    }

    /// Creates a new boxed `LeafNode`.
    fn new<A: AllocatorClone>(alloc: A) -> Box<Self, A> /*@
        req thread_token(?t) &*& std::alloc::Allocator::<A>(t, alloc, ?id);
    @*//*@
        ens thread_token(t) &*& std::boxed::Box_in(t, result, id, ?value) &*& empty_leaf(value) == true;
    @*//*@ on_unwind_ens thread_token(t); @*/{
        //@ std::alloc::Allocator_inv::<A>();
        let mut leaf = Box::new_uninit_in(alloc);
        //@ let contents = std::boxed::Box_separate_contents(&mut leaf);
        //@ assert [?q]lifetime_token(?k);
        //@ assert lifetime_inclusion(k, lft_of_type::<A>()) == true;
        //@ lifetime_inclusion_trans(k, lft_of_type::<A>(), id.lft);
        //@ let q_alloc = lifetime_token_trade(k, q, id.lft);
        //@ open_points_to_at_lft(contents, q_alloc);
        //@ points_to_limits(contents);
        //@ std::mem::open_MaybeUninit(contents);
        //@ let data = contents as *LeafNode<K, V>;

        // SAFETY: `leaf` points to a `LeafNode`.
        //@ close exists::<std::boxed::box_as_mut_ptr_mode<std::mem::MaybeUninit<LeafNode<K, V>>, A>>(std::boxed::box_as_mut_ptr_separated);
        unsafe { LeafNode::init(leaf.as_mut_ptr()) };
        // SAFETY: `leaf` was just initialized.
        //@ std::mem::MaybeUninit__to_MaybeUninit(&(*data).parent_idx);
        //@ open LeafNode_keys_(data, _);
        //@ std::mem::Array__MaybeUninit_to_Array_MaybeUninit(&(*data).keys);
        //@ open LeafNode_vals_(data, _);
        //@ std::mem::Array__MaybeUninit_to_Array_MaybeUninit(&(*data).vals);
        //@ close LeafNode_keys(data, _);
        //@ close LeafNode_vals(data, _);
        //@ std::mem::close_MaybeUninit(contents);
        //@ close_points_to_at_lft(contents);
        //@ lifetime_token_trade_back(q_alloc, id.lft);
        //@ std::boxed::Box_unseparate_contents(&mut leaf);
        unsafe { leaf.assume_init() }
    }/*@ /* Box::assume_init is infallible after the contents are initialized. */ @*///~allow_dead_code
}

/// The underlying representation of internal nodes. As with `LeafNode`s, these should be hidden
/// behind `BoxedNode`s to prevent dropping uninitialized keys and values. Any pointer to an
/// `InternalNode` can be directly cast to a pointer to the underlying `LeafNode` portion of the
/// node, allowing code to act on leaf and internal nodes generically without having to even check
/// which of the two a pointer is pointing at. This property is enabled by the use of `repr(C)`.
#[repr(C)]
// gdb_providers.py uses this type name for introspection.
struct InternalNode<K, V> {
    data: LeafNode<K, V>,

    /// The pointers to the children of this node. `len + 1` of these are considered
    /// initialized and valid, except that near the end, while the tree is held
    /// through borrow type `Dying`, some of these pointers are dangling.
    edges: [MaybeUninit<BoxedNode<K, V>>; 2 * B],
}

impl<K, V> InternalNode<K, V> {
    /// Creates a new boxed `InternalNode`.
    ///
    /// # Safety
    /// An invariant of internal nodes is that they have at least one
    /// initialized and valid edge. This function does not set up
    /// such an edge.
    unsafe fn new<A: AllocatorClone>(alloc: A) -> Box<Self, A> /*@
        req thread_token(?t) &*& std::alloc::Allocator::<A>(t, alloc, ?alloc_id);
    @*//*@
        ens thread_token(t) &*& std::boxed::Box_in(t, result, alloc_id, ?value) &*& empty_internal(value) == true;
    @*//*@ on_unwind_ens thread_token(t); @*/{
        //@ std::alloc::Allocator_inv::<A>();
        let mut node = Box::<Self, _>::new_uninit_in(alloc);
        //@ let contents = std::boxed::Box_separate_contents(&mut node);
        //@ assert [?q]lifetime_token(?k);
        //@ assert lifetime_inclusion(k, lft_of_type::<A>()) == true;
        //@ lifetime_inclusion_trans(k, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_alloc = lifetime_token_trade(k, q, alloc_id.lft);
        //@ open_points_to_at_lft(contents, q_alloc);
        //@ points_to_limits(contents);
        //@ std::mem::open_MaybeUninit(contents);
        //@ let data = contents as *btree::node::InternalNode<K, V>;
        //@ let leaf = &(*data).data;
        //@ open InternalNode_data_(data, _);

        // SAFETY: argument points to the `node.data` `LeafNode`.
        //@ close exists::<std::boxed::box_as_mut_ptr_mode<std::mem::MaybeUninit<InternalNode<K, V>>, A>>(std::boxed::box_as_mut_ptr_separated);
        unsafe { LeafNode::init(&raw mut (*node.as_mut_ptr()).data) };
        // SAFETY: `node.data` was just initialized and `node.edges` is MaybeUninit.
        //@ std::mem::MaybeUninit__to_MaybeUninit(&(*leaf).parent_idx);
        //@ open LeafNode_keys_(leaf, _);
        //@ std::mem::Array__MaybeUninit_to_Array_MaybeUninit(&(*leaf).keys);
        //@ open LeafNode_vals_(leaf, _);
        //@ std::mem::Array__MaybeUninit_to_Array_MaybeUninit(&(*leaf).vals);
        //@ close LeafNode_keys(leaf, _);
        //@ close LeafNode_vals(leaf, _);
        //@ close InternalNode_data(data, _);
        //@ open InternalNode_edges_(data, _);
        //@ std::mem::Array__MaybeUninit_to_Array_MaybeUninit(&(*data).edges);
        //@ std::mem::close_MaybeUninit(contents);
        //@ close_points_to_at_lft(contents);
        //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
        //@ std::boxed::Box_unseparate_contents(&mut node);
        unsafe { node.assume_init() }
    }/*@ /* Box::assume_init is infallible after the contents are initialized. */ @*///~allow_dead_code
}

/// A managed, non-null pointer to a node. This is either an owned pointer to
/// `LeafNode<K, V>` or an owned pointer to `InternalNode<K, V>`.
///
/// However, `BoxedNode` contains no information as to which of the two types
/// of nodes it actually contains, and, partially due to this lack of information,
/// is not a separate type and has no destructor.
type BoxedNode<K, V> = NonNull<LeafNode<K, V>>;

// N.B. `NodeRef` is always covariant in `K` and `V`, even when the `BorrowType`
// is `Mut`. This is technically wrong, but cannot result in any unsafety due to
// internal use of `NodeRef` because we stay completely generic over `K` and `V`.
// However, whenever a public type wraps `NodeRef`, make sure that it has the
// correct variance.
///
/// A reference to a node.
///
/// This type has a number of parameters that control how it acts:
/// - `BorrowType`: A dummy type that describes the kind of borrow and carries a lifetime.
///    - When this is `Immut<'a>`, the `NodeRef` acts roughly like `&'a Node`.
///    - When this is `ValMut<'a>`, the `NodeRef` acts roughly like `&'a Node`
///      with respect to keys and tree structure, but also allows many
///      mutable references to values throughout the tree to coexist.
///    - When this is `Mut<'a>`, the `NodeRef` acts roughly like `&'a mut Node`,
///      although insert methods allow a mutable pointer to a value to coexist.
///    - When this is `Owned`, the `NodeRef` acts roughly like `Box<Node>`,
///      but does not have a destructor, and must be cleaned up manually.
///    - When this is `Dying`, the `NodeRef` still acts roughly like `Box<Node>`,
///      but has methods to destroy the tree bit by bit, and ordinary methods,
///      while not marked as unsafe to call, can invoke UB if called incorrectly.
///   Since any `NodeRef` allows navigating through the tree, `BorrowType`
///   effectively applies to the entire tree, not just to the node itself.
/// - `K` and `V`: These are the types of keys and values stored in the nodes.
/// - `Type`: This can be `Leaf`, `Internal`, or `LeafOrInternal`. When this is
///   `Leaf`, the `NodeRef` points to a leaf node, when this is `Internal` the
///   `NodeRef` points to an internal node, and when this is `LeafOrInternal` the
///   `NodeRef` could be pointing to either type of node.
///   `Type` is named `NodeType` when used outside `NodeRef`.
///
/// Both `BorrowType` and `NodeType` restrict what methods we implement, to
/// exploit static type safety. There are limitations in the way we can apply
/// such restrictions:
/// - For each type parameter, we can only define a method either generically
///   or for one particular type. For example, we cannot define a method like
///   `into_kv` generically for all `BorrowType`, or once for all types that
///   carry a lifetime, because we want it to return `&'a` references.
///   Therefore, we define it only for the least powerful type `Immut<'a>`.
/// - We cannot get implicit coercion from say `Mut<'a>` to `Immut<'a>`.
///   Therefore, we have to explicitly call `reborrow` on a more powerful
///   `NodeRef` in order to reach a method like `into_kv`.
///
/// All methods on `NodeRef` that return some kind of reference, either:
/// - Take `self` by value, and return the lifetime carried by `BorrowType`.
///   Sometimes, to invoke such a method, we need to call `reborrow_mut`.
/// - Take `self` by reference, and (implicitly) return that reference's
///   lifetime, instead of the lifetime carried by `BorrowType`. That way,
///   the borrow checker guarantees that the `NodeRef` remains borrowed as long
///   as the returned reference is used.
///   The methods supporting insert bend this rule by returning a raw pointer,
///   i.e., a reference without any lifetime.
pub(super) struct NodeRef<BorrowType, K, V, Type> {
    /// The number of levels that the node and the level of leaves are apart, a
    /// constant of the node that cannot be entirely described by `Type`, and that
    /// the node itself does not store. We only need to store the height of the root
    /// node, and derive every other node's height from it.
    /// Must be zero if `Type` is `Leaf` and non-zero if `Type` is `Internal`.
    height: usize,
    /// The pointer to the leaf or internal node. The definition of `InternalNode`
    /// ensures that the pointer is valid either way.
    node: NonNull<LeafNode<K, V>>,
    _marker: PhantomData<(BorrowType, Type)>,
}

/// The root node of an owned tree.
///
/// Note that this does not have a destructor, and must be cleaned up manually.
pub(super) type Root<K, V> = NodeRef<marker::Owned, K, V, marker::LeafOrInternal>;

impl<'a, K: 'a, V: 'a, Type> Copy for NodeRef<marker::Immut<'a>, K, V, Type> {}
impl<'a, K: 'a, V: 'a, Type> Clone for NodeRef<marker::Immut<'a>, K, V, Type> {
    fn clone(&self) -> Self /*@
        req thread_token(currentThread) &*& [?f](*self |-> ?cursor);
    @*//*@
        ens thread_token(currentThread) &*& [f](*self |-> cursor) &*& result == cursor;
    @*//*@ on_unwind_ens false; @*//*@
        safety_proof {
            assert [_]NodeRef_share::<marker::Immut<'a>, K, V, Type>(?k, currentThread, self);
            assert [?q]lifetime_token(k);
            open NodeRef_share::<marker::Immut<'a>, K, V, Type>(k, currentThread, self);
            open exists(?cursor);
            open points_to_shared(k, self, cursor);
            let f = open_frac_borrow(k, mk_points_to(self, cursor), q);
            open [f]mk_points_to::<NodeRef<marker::Immut<'a>, K, V, Type>>(self, cursor)();
            let outcome = call();
            match outcome {
                returning(r) => {
                    close [f]mk_points_to::<NodeRef<marker::Immut<'a>, K, V, Type>>(self, cursor)();
                    close_frac_borrow(f, mk_points_to(self, cursor));
                    close NodeRef_own::<marker::Immut<'a>, K, V, Type>(currentThread, r);
                }
                unwinding => {}
            }
        }
    @*/{
        *self
    }
}

unsafe impl<BorrowType, K: Sync, V: Sync, Type> Sync for NodeRef<BorrowType, K, V, Type> {}

unsafe impl<K: Sync, V: Sync, Type> Send for NodeRef<marker::Immut<'_>, K, V, Type> {}
unsafe impl<K: Send, V: Send, Type> Send for NodeRef<marker::Mut<'_>, K, V, Type> {}
unsafe impl<K: Send, V: Send, Type> Send for NodeRef<marker::ValMut<'_>, K, V, Type> {}
unsafe impl<K: Send, V: Send, Type> Send for NodeRef<marker::Owned, K, V, Type> {}
unsafe impl<K: Send, V: Send, Type> Send for NodeRef<marker::Dying, K, V, Type> {}

impl<K, V> NodeRef<marker::Owned, K, V, marker::Leaf> {
    pub(super) fn new_leaf<A: AllocatorClone>(alloc: A) -> Self /*@
        req thread_token(currentThread) &*& std::alloc::Allocator::<A>(currentThread, alloc, ?id);
    @*//*@
        ens thread_token(currentThread) &*& result.height == 0 &*&
            NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, result) &*&
            std::alloc::node_allocation(id, result.node.as_ptr(), ?leaf) &*& empty_leaf(leaf) == true;
    @*//*@
        // If the allocator's destructor unwinds in from_new_leaf, the raw allocation is leaked.
        on_unwind_ens thread_token(currentThread) &*&
            leaf_alloc_tag(?leaked) &*&
            if leaked {
                std::alloc::node_allocation::<LeafNode<K, V>>(id, _, _) &*&
                NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, _)
            } else {
                true
            };
    @*/{
        //@ close leaf_alloc_tag(false);
        Self::from_new_leaf(LeafNode::new(alloc))
    }//~allow_dead_code

    fn from_new_leaf<A: AllocatorClone>(leaf: Box<LeafNode<K, V>, A>) -> Self /*@
        req thread_token(currentThread) &*& std::boxed::Box_in(currentThread, leaf, ?id, ?contents) &*&
            leaf_alloc_tag(false);
    @*//*@
        ens thread_token(currentThread) &*& result.height == 0 &*&
            NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, result) &*&
            std::alloc::node_allocation(id, result.node.as_ptr(), contents);
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            leaf_alloc_tag(true) &*&
            std::alloc::node_allocation(id, ?p, contents) &*&
            NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, _);
    @*//*@
        safety_proof {
            std::boxed::own_to_Box_in(leaf);
            assert std::boxed::Box_in(currentThread, leaf, ?id, ?contents);
            close leaf_alloc_tag(false);
            let outcome = call();
            leak LeafNode_own::<K, V>(currentThread, contents);
            match outcome {
                returning(r) => {
                    leak std::alloc::node_allocation(id, r.node.as_ptr(), contents);
                }
                unwinding => {
                    open leaf_alloc_tag(true);
                    open NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, _);
                    leak std::alloc::node_allocation(id, _, _);
                }
            }
        }
    @*/{
        //@ open leaf_alloc_tag(false);
        // The allocator must be dropped, not leaked.  See also `BTreeMap::alloc`.
        let (node, _alloc) = Box::into_non_null_with_allocator(leaf);
        //@ close std::alloc::node_allocation(id, node.as_ptr(), contents);
        //@ std::alloc::Allocator_to_own(_alloc);
        //@ close NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, NodeRef::<marker::Owned, K, V, marker::Leaf> { height: 0, node });
        NodeRef { height: 0, node, _marker: PhantomData }
    }//~allow_dead_code
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::Internal> {
    /// Creates a new internal (height > 0) `NodeRef`
    fn new_internal<A: AllocatorClone>(child: Root<K, V>, alloc: A) -> Self /*@
        req thread_token(currentThread) &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            0 <= child.height &*& child.height < usize::MAX &*&
            (*child.node.as_ptr()).parent |-> _ &*&
            (*child.node.as_ptr()).parent_idx |-> _;
    @*//*@
        ens thread_token(currentThread) &*&
            result.height == child.height + 1 &*&
            NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, result) &*&
            std::alloc::node_allocation(id, result.node.as_ptr() as *InternalNode<K, V>, ?internal) &*&
            empty_internal(internal) == true &*&
            nth(0, Array_elems(internal.edges)).inner() == some(child.node) &*&
            children_parent_fields(result.node.as_ptr() as *InternalNode<K, V>, 0, Array_elems(internal.edges), cons(0, nil), true);
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            children_parent_fields(?p, 0, ?edges, cons(0, nil), ?updated) &*&
            nth(0, edges).inner() == some(child.node) &*&
            (if updated {
                std::alloc::node_allocation::<InternalNode<K, V>>(id, p, ?contents) &*&
                NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, _) &*&
                Array_elems(contents.edges) == edges
            } else {
                true
            });
    @*/{//~allow_dead_code
        //@ std::alloc::Allocator_inv::<A>();
        //@ close children_parent_fields(0 as *InternalNode<K, V>, 0, cons(std::mem::MaybeUninit::new(child.node), nil), nil, false);
        //@ close children_parent_fields(0 as *InternalNode<K, V>, 0, cons(std::mem::MaybeUninit::new(child.node), nil), cons(0, nil), false);
        // ignore-tidy-undocumented-unsafe
        let mut new_node = unsafe { InternalNode::new(alloc) };
        //@ open children_parent_fields(0 as *InternalNode<K, V>, 0, cons(std::mem::MaybeUninit::new(child.node), nil), cons(0, nil), false);
        //@ open children_parent_fields(0 as *InternalNode<K, V>, 0, cons(std::mem::MaybeUninit::new(child.node), nil), nil, false);
        //@ let contents = std::boxed::Box_separate_contents(&mut new_node);
        //@ assert [?q]lifetime_token(?k);
        //@ assert lifetime_inclusion(k, lft_of_type::<A>()) == true;
        //@ lifetime_inclusion_trans(k, lft_of_type::<A>(), id.lft);
        //@ let q_alloc = lifetime_token_trade(k, q, id.lft);
        //@ open_points_to_at_lft(contents, q_alloc);
        //@ open InternalNode_edges(contents, _);
        //@ Array_to_array(&(*contents).edges);
        //@ open array(edge_storage(contents), node_capacity() + 1, ?init_edges);
        //@ close exists::<std::boxed::box_as_mut_ptr_mode<InternalNode<K, V>, A>>(std::boxed::box_as_mut_ptr_separated);
        new_node.edges[0].write(child.node);
        //@ close array(edge_storage(contents), node_capacity() + 1, cons(std::mem::MaybeUninit::new(child.node), tail(init_edges)));
        //@ array_to_Array(&(*contents).edges);
        //@ close InternalNode_edges(contents, _);
        //@ close_points_to_at_lft(contents);
        //@ lifetime_token_trade_back(q_alloc, id.lft);
        //@ std::boxed::Box_unseparate_contents(&mut new_node);
        //@ assert std::boxed::Box_in(currentThread, _, id, ?new_contents);
        //@ std::iter::range_list_cons(0, 1);
        //@ std::iter::range_list_empty(1, 1);
        //@ close children_parent_fields(0 as *InternalNode<K, V>, 0, Array_elems(new_contents.edges), nil, false);
        //@ close children_parent_fields(0 as *InternalNode<K, V>, 0, Array_elems(new_contents.edges), cons(0, nil), false);
        //@ std::num::nonzero_usize_is_zero(child.height + 1);
        NodeRef::from_new_internal(new_node, NonZero::new(child.height + 1).unwrap())//~allow_dead_code
    }//~allow_dead_code

    /// Creates a new internal (height > 0) `NodeRef` from an existing internal node
    fn from_new_internal<A: AllocatorClone>(
        internal: Box<InternalNode<K, V>, A>,
        height: NonZero<usize>,
    ) -> Self /*@
        req thread_token(currentThread) &*&
            std::boxed::Box_in(currentThread, internal, ?id, ?contents) &*&
            height.get() > 0 &*&
            0 <= contents.data.len &*& contents.data.len <= node_capacity() &*&
            children_parent_fields(0 as *InternalNode<K, V>, contents.data.len, Array_elems(contents.edges), std::iter::range_list(0, contents.data.len + 1), false);
    @*//*@
        ens thread_token(currentThread) &*&
            result.height == height.get() &*&
            NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, result) &*&
            std::alloc::node_allocation(id, result.node.as_ptr() as *InternalNode<K, V>, contents) &*&
            children_parent_fields(result.node.as_ptr() as *InternalNode<K, V>, contents.data.len, Array_elems(contents.edges), std::iter::range_list(0, contents.data.len + 1), true);
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            std::alloc::node_allocation(id, ?p, contents) &*&
            NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, _) &*&
            children_parent_fields(p, contents.data.len, Array_elems(contents.edges), std::iter::range_list(0, contents.data.len + 1), true);
    @*/{//~allow_dead_code
        // The allocator must be dropped, not leaked.  See also `BTreeMap::alloc`.
        let (node, _alloc) = Box::into_non_null_with_allocator(internal);
        //@ std::alloc::Allocator_inv::<A>();
        //@ assert [?q]lifetime_token(?k);
        //@ assert lifetime_inclusion(k, lft_of_type::<A>()) == true;
        //@ lifetime_inclusion_trans(k, lft_of_type::<A>(), id.lft);
        //@ let q_alloc = lifetime_token_trade(k, q, id.lft);
        //@ points_to_at_lft_inv(node.as_ptr());
        //@ open_points_to_at_lft(node.as_ptr(), q_alloc);
        //@ points_to_limits(node.as_ptr());
        //@ open InternalNode_edges(node.as_ptr(), _);
        //@ open InternalNode_data(node.as_ptr(), _);
        //@ points_to_limits(&(*node.as_ptr()).edges);
        //@ open LeafNode_len(&(*node.as_ptr()).data, _);
        //@ std::ptr::NonNull_Sized_as_ptr(node);
        let mut this = NodeRef { height: height.into(), node: node.cast(), _marker: PhantomData };
        //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
        this.borrow_mut().correct_all_childrens_parent_links();
        //@ close LeafNode_len(&(*node.as_ptr()).data, _);
        //@ close InternalNode_data(node.as_ptr(), _);
        //@ close InternalNode_edges(node.as_ptr(), _);
        //@ close_points_to_at_lft(node.as_ptr());
        //@ lifetime_token_trade_back(q_alloc, id.lft);
        //@ close std::alloc::node_allocation(id, node.as_ptr(), contents);
        //@ std::alloc::Allocator_to_own(_alloc);
        //@ close NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, this);
        this//~allow_dead_code
    }//~allow_dead_code
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Unpack a node reference that was packed as `NodeRef::parent`.
    fn from_internal(node: NonNull<InternalNode<K, V>>, height: usize) -> Self /*@
        req height > 0;
    @*//*@
        ens result.height == height &*& result.node == std::ptr::NonNull::new(node.as_ptr() as *LeafNode<K, V>);
    @*//*@ on_unwind_ens false; @*/{
        debug_assert!(height > 0);//~allow_dead_code
        //@ std::ptr::NonNull_Sized_as_ptr(node);
        NodeRef { height, node: node.cast(), _marker: PhantomData }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Exposes the data of an internal node.
    ///
    /// Returns a raw ptr to avoid invalidating other references to this node.
    fn as_internal_ptr(this: &Self) -> *mut InternalNode<K, V> /*@
        req [?f](*this |-> ?cursor);
    @*//*@
        ens [f](*this |-> cursor) &*& result == cursor.node.as_ptr() as *InternalNode<K, V>;
    @*//*@ on_unwind_ens false; @*//*@
        safety_proof {
            assert [_]NodeRef_share::<BorrowType, K, V, marker::Internal>(?k, currentThread, this);
            open_cursor_read(k, currentThread, this);
            assert cursor_read_ticket(this, k, ?q, ?f, ?cursor);
            open cursor_read_ticket(this, k, q, f, cursor);
            close_points_to(this, f);
            let outcome = call();
            match outcome {
                returning(r) => {
                    open_points_to(this);
                    close cursor_read_ticket(this, k, q, f, cursor);
                    close_cursor_read(this);
                }
                unwinding => {}
            }
        }
    @*/{
        //@ open_points_to(this);
        // SAFETY: the static node type is `Internal`.
        this.node.as_ptr() as *mut InternalNode<K, V>
    }
}

impl<'a, K, V> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// Borrows exclusive access to the data of an internal node.
    fn as_internal_mut(&mut self) -> &mut InternalNode<K, V> /*@
        req *self |-> ?cursor;
    @*//*@
        ens *self |-> cursor &*& result == cursor.node.as_ptr() as *InternalNode<K, V>;
    @*//*@ on_unwind_ens false; @*/{
        //@ let tag = precreate_ref(self);
        //@ init_ref_readonly(tag, 1/2);
        let ptr = Self::as_internal_ptr(self);
        //@ end_ref_readonly(tag);
        //@ merge_fractions points_to(self, _);
        // ignore-tidy-undocumented-unsafe
        unsafe { &mut *ptr }
    }
}

impl<BorrowType, K, V, Type> NodeRef<BorrowType, K, V, Type> {
    /// Finds the length of the node. This is the number of keys or values.
    /// The number of edges is `len() + 1`.
    /// Note that, despite being safe, calling this function can have the side effect
    /// of invalidating mutable references that unsafe code has created.
    pub(super) fn len(&self) -> usize /*@
        req [?f](*self |-> ?cursor) &*& [?g]((*cursor.node.as_ptr()).len |-> ?len) &*&
            [_]frac_borrow(?k, ref_initialized_(self)) &*& [?q]lifetime_token(k);
    @*//*@
        ens [f](*self |-> cursor) &*& [g]((*cursor.node.as_ptr()).len |-> len) &*&
            [q]lifetime_token(k) &*& result == len;
    @*//*@ on_unwind_ens false; @*/{
        // SAFETY: We only access the `len` field here. If BorrowType is marker::ValMut,
        // there might be outstanding mutable references to values that we must not invalidate.
        unsafe { usize::from((*Self::as_leaf_ptr(self)).len) }
    }

    /// Returns the number of levels that the node and leaves are apart. Zero
    /// height means the node is a leaf itself. If you picture trees with the
    /// root on top, the number says at which elevation the node appears.
    /// If you picture trees with leaves on top, the number says how high
    /// the tree extends above the node.
    pub(super) fn height(&self) -> usize /*@
        req [?f]((*self).height |-> ?height);
    @*//*@
        ens [f]((*self).height |-> height) &*& result == height;
    @*//*@ on_unwind_ens false; @*//*@
        safety_proof {
            assert [_]NodeRef_share::<BorrowType, K, V, Type>(?k, currentThread, self);
            open_cursor_read(k, currentThread, self);
            let outcome = call();
            match outcome {
                returning(r) => {
                    close_cursor_read(self);
                    close usize_own(currentThread, r);
                }
                unwinding => {}
            }
        }
    @*/{
        self.height
    }

    /// Temporarily takes out another, immutable reference to the same node.
    pub(super) fn reborrow(&self) -> NodeRef<marker::Immut<'_>, K, V, Type> /*@
        req thread_token(currentThread) &*& [?f]((*self).node |-> ?node) &*& [f]((*self).height |-> ?height) &*&
            exists::<option<reborrow_scope>>(?view) &*&
            match view {
                none => true,
                some(scope) => reborrow_source::<K, V>(currentThread, node.as_ptr(), scope)
            };
    @*//*@
        ens thread_token(currentThread) &*& [f]((*self).node |-> node) &*& [f]((*self).height |-> height) &*&
            result.node == node &*& result.height == height &*&
            match view {
                none => true,
                some(scope) => reborrow_target::<K, V>(currentThread, result.node.as_ptr(), scope)
            };
    @*//*@ on_unwind_ens false; @*//*@
        safety_proof {
            assert [_]NodeRef_share::<BorrowType, K, V, Type>(?k, currentThread, self);
            open_cursor_read(k, currentThread, self);
            close exists::<option<reborrow_scope>>(none);
            let outcome = call();
            match outcome {
                returning(r) => {
                    close_cursor_read(self);
                    own_nonnull_cursor(currentThread, r);
                }
                unwinding => {}
            }
        }
    @*/{
        //@ open exists(view);
        /*@ {
        match view {
            none => {}
            some(scope) => { reborrow_immut_view(currentThread, node.as_ptr(), scope); }
        }
        } @*/
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Exposes the leaf portion of any leaf or internal node.
    ///
    /// Returns a raw ptr to avoid invalidating other references to this node.
    fn as_leaf_ptr(this: &Self) -> *mut LeafNode<K, V> /*@
        req [?f](*this |-> ?cursor);
    @*//*@
        ens [f](*this |-> cursor) &*& result == cursor.node.as_ptr();
    @*//*@ on_unwind_ens false; @*//*@
        safety_proof {
            assert [_]NodeRef_share::<BorrowType, K, V, Type>(?k, currentThread, this);
            open_cursor_read(k, currentThread, this);
            assert cursor_read_ticket(this, k, ?q, ?f, ?cursor);
            open cursor_read_ticket(this, k, q, f, cursor);
            close_points_to(this, f);
            let outcome = call();
            match outcome {
                returning(r) => {
                    open_points_to(this);
                    close cursor_read_ticket(this, k, q, f, cursor);
                    close_cursor_read(this);
                }
                unwinding => {}
            }
        }
    @*/{
        // The node must be valid for at least the LeafNode portion.
        // This is not a reference in the NodeRef type because we don't know if
        // it should be unique or shared.
        //@ open_points_to(this);
        this.node.as_ptr()
    }
}

impl<BorrowType: marker::BorrowType, K, V, Type> NodeRef<BorrowType, K, V, Type> {
    /// Finds the parent of the current node. Returns `Ok(handle)` if the current
    /// node actually has a parent, where `handle` points to the edge of the parent
    /// that points to the current node. Returns `Err(self)` if the current node has
    /// no parent, giving back the original `NodeRef`.
    ///
    /// The method name assumes you picture trees with the root node on top.
    ///
    /// `edge.descend().ascend().unwrap()` and `node.ascend().unwrap().descend()` should
    /// both, upon success, do nothing.
    #[requires(verify::can_ascend(&self))]
    #[ensures(|result| {
        let original_node = old(self.node);
        let original_height = old(self.height);
        match (old(verify::ascend_link(&self)), result) {
            (Some((parent, idx)), Ok(edge)) => {
                edge.node.node == parent.cast()
                    && edge.node.height == original_height + 1
                    && edge.idx == idx
            }
            (None, Err(root)) => root.node == original_node && root.height == original_height,
            _ => false,
        }
    })]
    pub(super) fn ascend(
        self,
    ) -> Result<Handle<NodeRef<BorrowType, K, V, marker::Internal>, marker::Edge>, Self> /*@
        req thread_token(currentThread) &*&
            0 <= self.height &*& self.height < usize::MAX &*&
            [?fp]((*self.node.as_ptr()).parent |-> ?parent_opt) &*&
            [?fi]((*self.node.as_ptr()).parent_idx |-> ?pidx) &*&
            match parent_opt {
                Option::None => true,
                Option::Some(p_req) => pidx.inner() != none
            };
    @*//*@
        ens thread_token(currentThread) &*&
            [fp]((*self.node.as_ptr()).parent |-> parent_opt) &*&
            [fi]((*self.node.as_ptr()).parent_idx |-> pidx) &*&
            match parent_opt {
                Option::None =>
                    result == std::result::Result::Err(self) &*&
                    <NodeRef<BorrowType, K, V, Type>>.own(currentThread, self),
                Option::Some(p) =>
                    pidx.inner() == some(?idx_u16) &*&
                    match result {
                        Result::Ok(edge) =>
                            edge.node.node == std::ptr::NonNull::new(p.as_ptr() as *LeafNode<K, V>) &*&
                            edge.node.height == self.height + 1 &*&
                            edge.idx == idx_u16 as usize,
                        Result::Err(e_unused) => false
                    }
            };
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            std::mem::may_unwind_drop::<NodeRef<BorrowType, K, V, Type>>() == true &*&
            [fp]((*self.node.as_ptr()).parent |-> parent_opt) &*&
            [fi]((*self.node.as_ptr()).parent_idx |-> pidx) &*&
            parent_opt != std::option::Option::None;
    @*/{
        const {
            assert!(BorrowType::TRAVERSAL_PERMIT);
        }

        // We need to use raw pointers to nodes because, if BorrowType is marker::ValMut,
        // there might be outstanding mutable references to values that we must not invalidate.
        //@ let tag = precreate_ref(&self);
        //@ init_ref_readonly(tag, 1/2);
        let leaf_ptr: *const _ = Self::as_leaf_ptr(&self);
        //@ end_ref_readonly(tag);
        //@ merge_fractions points_to(&self, _);
        //@ open_points_to(&self);
        /*@ {
        own_nonnull_cursor(currentThread, self);
        } @*/
        // ignore-tidy-undocumented-unsafe
        unsafe { (*leaf_ptr).parent }
            .as_ref()
            .map(|parent| /*@ capture_lifetimes 'static, 'static; @*//*@ req [?f0](*closure_env.0 |-> ?h) &*& 0 <= h &*& h < usize::MAX &*& [?f1](*closure_env.1 |-> ?lp) &*& [?fi_c]((*lp).parent_idx |-> ?pidx_c) &*& pidx_c.inner() == some(?idx_c) &*& [?f_opt]std::option::Option_Some(?opt_ptr) &*& parent == std::option::Option_Some_0_ptr(opt_ptr) &*& [f_opt](*parent |-> ?p_val); @*//*@ ens [f0](*closure_env.0 |-> h) &*& [f1](*closure_env.1 |-> lp) &*& [fi_c]((*lp).parent_idx |-> pidx_c) &*& [f_opt](*opt_ptr |-> std::option::Option::Some(p_val)) &*& result.node.node == std::ptr::NonNull::new(p_val.as_ptr() as *LeafNode<K, V>) &*& result.node.height == h + 1 &*& result.idx == idx_c as usize; @*//*@ on_unwind_ens false; @*/Handle {
                node: NodeRef::from_internal(*parent, self.height + 1),
                // ignore-tidy-undocumented-unsafe
                idx: unsafe {/*@ std::option::close_points_to_Option_Some(opt_ptr); @*/ usize::from((*leaf_ptr).parent_idx.assume_init()) },
                _marker: PhantomData,
            })
            .ok_or(self)
    }

    pub(super) fn first_edge(self) -> Handle<Self, marker::Edge> /*@
        req [?g]((*self.node.as_ptr()).len |-> ?len);
    @*//*@
        ens [g]((*self.node.as_ptr()).len |-> len) &*& result.node == self &*& result.idx == 0;
    @*//*@ on_unwind_ens false; @*/{
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self, 0) }
    }

    pub(super) fn last_edge(self) -> Handle<Self, marker::Edge> /*@
        req [?g]((*self.node.as_ptr()).len |-> ?n);
    @*//*@
        ens [g]((*self.node.as_ptr()).len |-> n) &*& result.node == self &*& result.idx == n;
    @*//*@ on_unwind_ens false; @*/{
        //@ let p = begin_local_cursor_len(&self);
        let len = self.len();
        //@ end_local_cursor_len(&self, fst(p), snd(p));
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self, len) }
    }

    /// Note that `self` must be nonempty.
    pub(super) fn first_kv(self) -> Handle<Self, marker::KV> /*@
        req [?g]((*self.node.as_ptr()).len |-> ?n) &*& n > 0;
    @*//*@
        ens [g]((*self.node.as_ptr()).len |-> n) &*& result.node == self &*& result.idx == 0;
    @*//*@ on_unwind_ens false; @*/{
        //@ let p = begin_local_cursor_len(&self);
        let len = self.len();
        //@ end_local_cursor_len(&self, fst(p), snd(p));
        assert!(len > 0);//~allow_dead_code
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_kv(self, 0) }
    }

    /// Note that `self` must be nonempty.
    pub(super) fn last_kv(self) -> Handle<Self, marker::KV> /*@
        req [?g]((*self.node.as_ptr()).len |-> ?n) &*& n > 0;
    @*//*@
        ens [g]((*self.node.as_ptr()).len |-> n) &*& result.node == self &*& result.idx == n - 1;
    @*//*@ on_unwind_ens false; @*/{
        //@ let p = begin_local_cursor_len(&self);
        let len = self.len();
        //@ end_local_cursor_len(&self, fst(p), snd(p));
        assert!(len > 0);//~allow_dead_code
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_kv(self, len - 1) }
    }
}

impl<BorrowType, K, V, Type> NodeRef<BorrowType, K, V, Type> {
    /// Could be a public implementation of PartialEq, but only used in this module.
    fn eq(&self, other: &Self) -> bool /*@
        req [?g]((*other).height |-> ?oh) &*&
            pointer_within_limits(&(*self).node) == true &*&
            pointer_within_limits(&(*self).height) == true &*&
            pointer_within_limits(&(*other).node) == true &*&
            pointer_within_limits(&(*other).height) == true &*&
            ref_precreated_token(&(*self).node, ?tag_sn) &*& [?fi]ref_initialized(tag_sn) &*&
            [?ft_sn](*tag_sn |-> ?sn) &*&
            [_]frac_borrow(?k, ref_initialized_(tag_sn)) &*& [?q]lifetime_token(k) &*&
            ref_precreated_token(&(*self).height, ?tag_sh) &*& [?fh]ref_initialized(tag_sh) &*&
            [?ft_sh](*tag_sh |-> ?sh) &*&
            ref_precreated_token(&(*other).node, ?tag_on) &*& [?fo]ref_initialized(tag_on) &*&
            [?ft_on](*tag_on |-> ?on);
    @*//*@
        ens [g]((*other).height |-> oh) &*&
            [fi]ref_initialized(tag_sn) &*& [ft_sn](*tag_sn |-> sn) &*& [q]lifetime_token(k) &*&
            [fh]ref_initialized(tag_sh) &*& [ft_sh](*tag_sh |-> sh) &*&
            [fo]ref_initialized(tag_on) &*& [ft_on](*tag_on |-> on) &*&
            result == (sn == on);
    @*//*@
        on_unwind_ens [g / 2]((*other).height |-> oh) &*&
            ref_readonly_end_token(?tag_oh, &(*other).height, g / 2) &*&
            [g / 2](*tag_oh |-> oh) &*& ref_initialized(tag_oh) &*&
            [fi]ref_initialized(tag_sn) &*& [ft_sn](*tag_sn |-> sn) &*& [q]lifetime_token(k) &*&
            [fh]ref_initialized(tag_sh) &*& [ft_sh](*tag_sh |-> sh) &*&
            [fo]ref_initialized(tag_on) &*& [ft_on](*tag_on |-> on) &*&
            sn == on &*& sh != oh &*& rust_debug_assertions() == true;
    @*/{
        let Self { node, height, _marker } = self;
        if node.eq(&other.node) {
            //@ let tag_oh = &(*other).height;
            //@ if rust_debug_assertions() { tag_oh = precreate_ref(&(*other).height); init_ref_readonly(tag_oh, 1/2); }//~allow_dead_code
            debug_assert_eq!(*height, other.height);//~allow_dead_code
            //@ if rust_debug_assertions() { end_ref_readonly(tag_oh); merge_fractions points_to(&(*other).height, _); }//~allow_dead_code
            true
        } else {
            false
        }
    }
}

impl<'a, K: 'a, V: 'a, Type> NodeRef<marker::Immut<'a>, K, V, Type> {
    /// Exposes the leaf portion of any leaf or internal node in an immutable tree.
    fn into_leaf(self) -> &'a LeafNode<K, V> /*@
        req ref_precreated_token(self.node.as_ptr(), ?leaf_tag) &*& [?f]ref_initialized(leaf_tag);
    @*//*@
        ens [f]ref_initialized(leaf_tag) &*& result == leaf_tag &*&
            ref_origin(result) == ref_origin(self.node.as_ptr());
    @*//*@ on_unwind_ens false; @*/{
        //@ let tag = precreate_ref(&self);
        //@ init_ref_readonly(tag, 1/2);
        let ptr = Self::as_leaf_ptr(&self);
        //@ end_ref_readonly(tag);
        //@ merge_fractions points_to(&self, _);
        // SAFETY: there can be no mutable references into this tree borrowed as `Immut`.
        unsafe { &*ptr }
    }

    /// Borrows a view into the keys stored in the node.
    pub(super) fn keys(&self) -> &[K] /*@
        req [?f](*self |-> ?cursor) &*& [?q]lifetime_token('a) &*&
            [_]frac_borrow('a, ref_initialized_(cursor.node.as_ptr())) &*&
            [?fl]((*cursor.node.as_ptr()).len |-> ?len) &*& len <= node_capacity() &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).keys) == true &*&
            [?fk]ref_initialized(&(*cursor.node.as_ptr()).keys) &*&
            [_]frac_borrow('a, ref_initialized_(&(*cursor.node.as_ptr()).keys)) &*&
            std::slice::valid_span(ref_origin(key_storage(cursor.node.as_ptr())), node_capacity()) == true &*&
            [_]array_share('a, ?t, ref_origin(key_storage(cursor.node.as_ptr())) as *K, len);
    @*//*@
        ens [f](*self |-> cursor) &*& [q]lifetime_token('a) &*&
            [fl]((*cursor.node.as_ptr()).len |-> len) &*&
            [fk]ref_initialized(&(*cursor.node.as_ptr()).keys) &*&
            std::slice::origin(result) == ref_origin(key_storage(cursor.node.as_ptr())) as *K &*&
            result.len() == len &*&
            [_]std::slice::shared_slice_shape('a, result) &*&
            std::slice::valid_span(std::slice::origin(result), result.len()) == true &*&
            [_]array_share('a, t, std::slice::origin(result), result.len());
    @*//*@ on_unwind_ens false; @*/{
        //@ let f_leaf = open_frac_borrow('a, ref_initialized_(cursor.node.as_ptr()), q / 2);
        //@ open [f_leaf]ref_initialized_::<LeafNode<K, V>>(cursor.node.as_ptr())();
        //@ reborrow_ref_(cursor.node.as_ptr());
        let leaf = self.into_leaf();
        //@ close [f_leaf]ref_initialized_::<LeafNode<K, V>>(cursor.node.as_ptr())();
        //@ close_frac_borrow(f_leaf, ref_initialized_(cursor.node.as_ptr()));
        //@ reborrow_ref_(&(*leaf).keys);
        //@ valid_span_prefix(ref_origin(key_storage(cursor.node.as_ptr())), node_capacity(), len);
        //@ close exists::<std::slice::shared_array_access>(std::slice::shared_array_borrowed('a, q));
        // ignore-tidy-undocumented-unsafe
        unsafe { leaf.keys.get_unchecked(..usize::from(leaf.len)).assume_init_ref() }
    }
}

impl<K, V> NodeRef<marker::Dying, K, V, marker::LeafOrInternal> {
    /// Similar to `ascend`, gets a reference to a node's parent node, but also
    /// deallocates the current node in the process. This is unsafe because the
    /// current node will still be accessible despite being deallocated.
    pub(super) unsafe fn deallocate_and_ascend<A: AllocatorClone>(
        self,
        alloc: A,
    ) -> Option<Handle<NodeRef<marker::Dying, K, V, marker::Internal>, marker::Edge>> /*@
        req thread_token(currentThread) &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            0 <= self.height &*& self.height < usize::MAX &*&
            (if self.height > 0 {
                std::alloc::node_allocation(id, self.node.as_ptr() as *InternalNode<K, V>, ?internal) &*&
                match internal.data.parent {
                    Option::None => true,
                    Option::Some(p_req) => internal.data.parent_idx.inner() != none
                }
            } else {
                std::alloc::node_allocation(id, self.node.as_ptr(), ?leaf) &*&
                match leaf.parent {
                    Option::None => true,
                    Option::Some(p_req) => leaf.parent_idx.inner() != none
                }
            });
    @*//*@
        ens thread_token(currentThread) &*&
            match result {
                Option::None => true,
                Option::Some(edge) => edge.node.height == self.height + 1 &*& edge.node.node.as_ptr() as usize != 0
            };
    @*//*@
        on_unwind_ens thread_token(currentThread);
    @*/{//~allow_dead_code
        //@ std::alloc::Allocator_inv::<A>();
        //@ assert [?q_fn]lifetime_token(?k_fn);
        //@ lifetime_inclusion_trans(k_fn, lft_of_type::<A>(), id.lft);
        //@ let q_alloc = lifetime_token_trade(k_fn, q_fn, id.lft);
        let height = self.height;
        let node = self.node;
        /*@ {
            if height > 0 {
                open std::alloc::node_allocation::<InternalNode<K, V>>(id, node.as_ptr() as *InternalNode<K, V>, ?internal);
                open_points_to_at_lft(node.as_ptr() as *InternalNode<K, V>, q_alloc);
                open InternalNode_data(node.as_ptr() as *InternalNode<K, V>, _);
                open LeafNode_parent(&(*(node.as_ptr() as *InternalNode<K, V>)).data, _);
                open LeafNode_parent_idx(&(*(node.as_ptr() as *InternalNode<K, V>)).data, _);
            } else {
                open std::alloc::node_allocation::<LeafNode<K, V>>(id, node.as_ptr(), ?leaf);
                open_points_to_at_lft(node.as_ptr(), q_alloc);
                open LeafNode_parent(node.as_ptr(), _);
                open LeafNode_parent_idx(node.as_ptr(), _);
            }
        } @*/
        let ret = self.ascend().ok();
        /*@ {
            if height > 0 {
                close LeafNode_parent(&(*(node.as_ptr() as *InternalNode<K, V>)).data, _);
                close LeafNode_parent_idx(&(*(node.as_ptr() as *InternalNode<K, V>)).data, _);
                close InternalNode_data(node.as_ptr() as *InternalNode<K, V>, _);
                close_points_to_at_lft(node.as_ptr() as *InternalNode<K, V>);
                open points_to_at_lft::<InternalNode<K, V>>(id.lft, node.as_ptr() as *InternalNode<K, V>, _);
                to_u8s__at_lft(node.as_ptr() as *InternalNode<K, V>);
            } else {
                close LeafNode_parent(node.as_ptr(), _);
                close LeafNode_parent_idx(node.as_ptr(), _);
                close_points_to_at_lft(node.as_ptr());
                open points_to_at_lft::<LeafNode<K, V>>(id.lft, node.as_ptr(), _);
                to_u8s__at_lft(node.as_ptr());
            }
            lifetime_token_trade_back(q_alloc, id.lft);
        } @*/
        //@ let alloc_ref = precreate_ref(&alloc);
        //@ std::ptr::NonNull_Sized_as_ptr(node);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ std::alloc::init_ref_Allocator_for_deallocate::<A>(alloc_ref);
            //@ close exists::<std::alloc::deallocate_mode<A>>(std::alloc::deallocate_local_drop(&alloc, 1/2, id));
            alloc.deallocate(
                node.cast(),
                if height > 0 {
                    Layout::new::<InternalNode<K, V>>()
                } else {
                    Layout::new::<LeafNode<K, V>>()
                },
            );
        }
        //@ std::alloc::Allocator_to_own(alloc);
        ret
    }//~allow_dead_code
    /// Drops all kvs in this node without deallocating the node itself
    ///
    /// # Safety
    ///
    /// - kvs in the node must be initialized and must not be accessed after this call.
    /// - No kvs in the node can be accessed through any other path while this function is running.
    pub(super) unsafe fn drop_kvs(&mut self) /*@
        req thread_token(currentThread) &*&
            *self |-> ?cursor &*&
            cursor.node.as_ptr() as usize != 0 &*&
            (*cursor.node.as_ptr()).len |-> ?len_u16 &*&
            len_u16 as usize <= node_capacity() &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).len) == true &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).keys) == true &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).vals) == true &*&
            std::slice::valid_span(key_storage(cursor.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(val_storage(cursor.node.as_ptr()), node_capacity()) == true &*&
            (key_storage(cursor.node.as_ptr()) as pointer).address != 0 &*&
            (val_storage(cursor.node.as_ptr()) as pointer).address != 0 &*&
            key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
            val_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?vslots &*&
            foreach(take(len_u16 as usize, kslots), initialized_slot_own::<K>(currentThread)) &*&
            foreach(take(len_u16 as usize, vslots), initialized_slot_own::<V>(currentThread));
    @*//*@
        ens thread_token(currentThread) &*&
            *self |-> cursor &*&
            (*cursor.node.as_ptr()).len |-> len_u16 &*&
            key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?ks_end &*&
            val_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?vs_end;
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            *self |-> cursor &*&
            (*cursor.node.as_ptr()).len |-> len_u16 &*&
            key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?ks_unw &*&
            val_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?vs_unw;
    @*/{
        struct DropGuard<'a, K, V> {
            node: &'a NodeRef<marker::Dying, K, V, marker::LeafOrInternal>,
            idx: usize,
        }
        impl<'a, K, V> Drop for DropGuard<'a, K, V> {
            fn drop(&mut self) /*@
                req thread_token(currentThread) &*&
                    (*self).node |-> ?g_tag &*& (*self).idx |-> ?start_idx &*&
                    local_cursor_len_guard(?orig_self, g_tag, ?g_k, 1/2, ?f_init, ?cursor) &*&
                    [1/2](*orig_self |-> cursor) &*&
                    [f_init]ref_initialized(g_tag) &*&
                    [1/4](*g_tag |-> cursor) &*&
                    [_]frac_borrow(g_k, ref_initialized_(g_tag)) &*&
                    [1/2]lifetime_token(g_k) &*&
                    cursor.node.as_ptr() as usize != 0 &*&
                    (*cursor.node.as_ptr()).len |-> ?len_u16 &*&
                    0 < start_idx &*& start_idx <= len_u16 as usize &*& len_u16 as usize <= node_capacity() &*&
                    pointer_within_limits(&(*cursor.node.as_ptr()).len) == true &*&
                    pointer_within_limits(&(*cursor.node.as_ptr()).keys) == true &*&
                    pointer_within_limits(&(*cursor.node.as_ptr()).vals) == true &*&
                    std::slice::valid_span(key_storage(cursor.node.as_ptr()), node_capacity()) == true &*&
                    std::slice::valid_span(val_storage(cursor.node.as_ptr()), node_capacity()) == true &*&
                    (key_storage(cursor.node.as_ptr()) as pointer).address != 0 &*&
                    (val_storage(cursor.node.as_ptr()) as pointer).address != 0 &*&
                    key_storage(cursor.node.as_ptr())[..(start_idx - 1)] |-> ?k_pre &*&
                    *(key_storage(cursor.node.as_ptr()) + (start_idx - 1)) |-> std::mem::MaybeUninit::uninit() &*&
                    (key_storage(cursor.node.as_ptr()) + start_idx)[..(node_capacity() - start_idx)] |-> ?k_suf &*&
                    val_storage(cursor.node.as_ptr())[..(start_idx - 1)] |-> ?v_pre &*&
                    *(val_storage(cursor.node.as_ptr()) + (start_idx - 1)) |-> std::mem::MaybeUninit::uninit() &*&
                    (val_storage(cursor.node.as_ptr()) + start_idx)[..(node_capacity() - start_idx)] |-> ?v_suf &*&
                    foreach(take(len_u16 as usize - start_idx, k_suf), initialized_slot_own::<K>(currentThread)) &*&
                    foreach(take(len_u16 as usize - start_idx, v_suf), initialized_slot_own::<V>(currentThread));
            @*//*@
                ens thread_token(currentThread) &*&
                    (*self).node |-> g_tag &*& (*self).idx |-> start_idx &*&
                    *orig_self |-> cursor &*&
                    (*cursor.node.as_ptr()).len |-> len_u16 &*&
                    key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?ks_end &*&
                    val_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?vs_end;
            @*//*@
                on_unwind_ens thread_token(currentThread) &*&
                    (*self).node |-> g_tag &*& (*self).idx |-> start_idx &*&
                    local_cursor_len_guard(orig_self, g_tag, g_k, 1/2, f_init, cursor) &*&
                    [1/2](*orig_self |-> cursor) &*&
                    [f_init]ref_initialized(g_tag) &*&
                    [1/4](*g_tag |-> cursor) &*&
                    [1/2]lifetime_token(g_k) &*&
                    (*cursor.node.as_ptr()).len |-> len_u16 &*&
                    exists::<usize>(?fail_i) &*&
                    start_idx <= fail_i &*& fail_i < len_u16 as usize &*&
                    key_storage(cursor.node.as_ptr())[..fail_i] |-> ?ks_pre_unw &*&
                    *(key_storage(cursor.node.as_ptr()) + fail_i) |-> std::mem::MaybeUninit::uninit() &*&
                    (key_storage(cursor.node.as_ptr()) + fail_i + 1)[..(node_capacity() - fail_i - 1)] |-> ?ks_rem &*&
                    val_storage(cursor.node.as_ptr())[..fail_i] |-> ?vs_pre_unw &*&
                    *(val_storage(cursor.node.as_ptr()) + fail_i) |-> std::mem::MaybeUninit::uninit() &*&
                    (val_storage(cursor.node.as_ptr()) + fail_i + 1)[..(node_capacity() - fail_i - 1)] |-> ?vs_rem &*&
                    foreach(take(len_u16 as usize - (fail_i + 1), ks_rem), initialized_slot_own::<K>(currentThread)) &*&
                    foreach(take(len_u16 as usize - (fail_i + 1), vs_rem), initialized_slot_own::<V>(currentThread));
            @*/{
                //@ let lp = cursor.node.as_ptr();
                //@ array_inv::<std::mem::MaybeUninit<K>>();
                //@ array_inv::<std::mem::MaybeUninit<V>>();
                //@ close array(key_storage(lp) + (start_idx - 1), node_capacity() - (start_idx - 1), cons(std::mem::MaybeUninit::uninit(), k_suf));
                //@ array_join(key_storage(lp));
                //@ drop_append(start_idx, k_pre, cons(std::mem::MaybeUninit::uninit(), k_suf));
                //@ close array(val_storage(lp) + (start_idx - 1), node_capacity() - (start_idx - 1), cons(std::mem::MaybeUninit::uninit(), v_suf));
                //@ array_join(val_storage(lp));
                //@ drop_append(start_idx, v_pre, cons(std::mem::MaybeUninit::uninit(), v_suf));
                let len = self.node.len();
                for i in self.idx..len {
                    /*@
                    inv thread_token(currentThread) &*&
                        (*self).node |-> g_tag &*& (*self).idx |-> start_idx &*&
                        local_cursor_len_guard(orig_self, g_tag, g_k, 1/2, f_init, cursor) &*&
                        [1/2](*orig_self |-> cursor) &*&
                        [f_init]ref_initialized(g_tag) &*&
                        [1/4](*g_tag |-> cursor) &*&
                        [_]frac_borrow(g_k, ref_initialized_(g_tag)) &*&
                        [1/2]lifetime_token(g_k) &*&
                        (*lp).len |-> len_u16 &*&
                        iter |-> std::ops::Range::<usize> { start: i + 1, end: len } &*&
                        start_idx <= i &*& i < len &*&
                        key_storage(lp)[..node_capacity()] |-> ?ks_cur &*&
                        val_storage(lp)[..node_capacity()] |-> ?vs_cur &*&
                        foreach(take(len - i, drop(i, ks_cur)), initialized_slot_own::<K>(currentThread)) &*&
                        foreach(take(len - i, drop(i, vs_cur)), initialized_slot_own::<V>(currentThread));
                    @*/
                    //@ array_inv::<std::mem::MaybeUninit<K>>();
                    //@ array_inv::<std::mem::MaybeUninit<V>>();
                    //@ take_drop_cons(ks_cur, i, len);
                    //@ open foreach(cons(nth(i, ks_cur), take(len - (i + 1), drop(i + 1, ks_cur))), initialized_slot_own::<K>(currentThread));
                    //@ open initialized_slot_own::<K>(currentThread)(nth(i, ks_cur));
                    //@ take_drop_cons(vs_cur, i, len);
                    //@ open foreach(cons(nth(i, vs_cur), take(len - (i + 1), drop(i + 1, vs_cur))), initialized_slot_own::<V>(currentThread));
                    //@ open initialized_slot_own::<V>(currentThread)(nth(i, vs_cur));
                    // SAFETY: i < len and the kv has been initialized and
                    // it won't use the i-th kv more than once.
                    unsafe {
                        //@ close exists::<std::ptr::read_mode<NodeRef<marker::Dying, K, V, marker::LeafOrInternal>>>(std::ptr::read_raw);
                        let kv = Handle::new_kv(ptr::read(self.node), i);
                        //@ close exists::<usize>(i);
                        kv.drop_key_val();
                        //@ open exists::<usize>(_);
                    }
                    //@ drop_slot_update_after(i, std::mem::MaybeUninit::uninit(), ks_cur);
                    //@ drop_slot_update_after(i, std::mem::MaybeUninit::uninit(), vs_cur);
                }
                //@ open foreach(nil, initialized_slot_own::<K>(currentThread));
                //@ open foreach(nil, initialized_slot_own::<V>(currentThread));
                //@ end_local_cursor_len(orig_self, g_tag, g_k);
                //@ merge_fractions points_to(orig_self, _);
            }
        }
        //@ let lp = cursor.node.as_ptr();
        //@ let p_len = begin_local_cursor_len(self);
        let len = self.len();
        //@ end_local_cursor_len(self, fst(p_len), snd(p_len));
        for idx in 0..len {
            /*@
            inv thread_token(currentThread) &*&
                *self |-> cursor &*&
                (*lp).len |-> len_u16 &*&
                iter |-> std::ops::Range::<usize> { start: idx + 1, end: len } &*&
                0 <= idx &*& idx < len &*&
                key_storage(lp)[..node_capacity()] |-> ?ks_cur &*&
                val_storage(lp)[..node_capacity()] |-> ?vs_cur &*&
                foreach(take(len - idx, drop(idx, ks_cur)), initialized_slot_own::<K>(currentThread)) &*&
                foreach(take(len - idx, drop(idx, vs_cur)), initialized_slot_own::<V>(currentThread));
            @*/
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            //@ take_drop_cons(ks_cur, idx, len);
            //@ open foreach(cons(nth(idx, ks_cur), take(len - (idx + 1), drop(idx + 1, ks_cur))), initialized_slot_own::<K>(currentThread));
            //@ open initialized_slot_own::<K>(currentThread)(nth(idx, ks_cur));
            //@ take_drop_cons(vs_cur, idx, len);
            //@ open foreach(cons(nth(idx, vs_cur), take(len - (idx + 1), drop(idx + 1, vs_cur))), initialized_slot_own::<V>(currentThread));
            //@ open initialized_slot_own::<V>(currentThread)(nth(idx, vs_cur));
            //@ let p_guard = begin_local_cursor_len_frac(self, 1/2);
            // If `kv.drop_key_val()` panics, the guard would drop
            // the rest and skip the panicked kv.
            let guard = DropGuard { node: self, idx: idx + 1 };
            // SAFETY: idx < len and the kv has been initialized and
            // it won't touch the idx-th more than once
            unsafe {
                //@ close exists::<std::ptr::read_mode<NodeRef<marker::Dying, K, V, marker::LeafOrInternal>>>(std::ptr::read_raw);
                let kv = Handle::new_kv(ptr::read(self), idx);
                kv.drop_key_val();
            }

            //@ let _g_addr = &guard;
            core::mem::forget(guard);
            //@ end_local_cursor_len(self, fst(p_guard), snd(p_guard));
            //@ merge_fractions points_to(self, _);
            //@ drop_slot_update_after(idx, std::mem::MaybeUninit::uninit(), ks_cur);
            //@ drop_slot_update_after(idx, std::mem::MaybeUninit::uninit(), vs_cur);
        }
        //@ open foreach(nil, initialized_slot_own::<K>(currentThread));
        //@ open foreach(nil, initialized_slot_own::<V>(currentThread));
    }
}

impl<'a, K, V, Type> NodeRef<marker::Mut<'a>, K, V, Type> {
    /// Temporarily takes out another mutable reference to the same node. Beware, as
    /// this method is very dangerous, doubly so since it might not immediately appear
    /// dangerous.
    ///
    /// Because mutable pointers can roam anywhere around the tree, the returned
    /// pointer can easily be used to make the original pointer dangling, out of
    /// bounds, or invalid under stacked borrow rules.
    // FIXME(@gereeter) consider adding yet another type parameter to `NodeRef`
    // that restricts the use of navigation methods on reborrowed pointers,
    // preventing this unsafety.
    unsafe fn reborrow_mut(&mut self) -> NodeRef<marker::Mut<'_>, K, V, Type> /*@
        req (*self).node |-> ?node &*& (*self).height |-> ?height &*&
            exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(?loan) &*&
            match loan {
                none => true,
                some(info) => mut_node('a, snd(info), node.as_ptr(), height) &*&
                    lifetime_inclusion(fst(info), 'a) == true
            };
    @*//*@
        ens (*self).node |-> node &*& (*self).height |-> height &*&
            result.node == node &*& result.height == height &*&
            match loan {
                none => true,
                some(info) => mut_node(fst(info), snd(info), node.as_ptr(), height) &*&
                    dormant_node(fst(info), 'a, snd(info), node.as_ptr(), height)
            };
    @*//*@ on_unwind_ens false; @*/{
        //@ open exists(loan);
        /*@ {
        match loan {
            none => {}
            some(info) => {
                open mut_node('a, snd(info), node.as_ptr(), height);
                reborrow(fst(info), 'a, tree_borrow_content(snd(info), node.as_ptr(), height));
                close mut_node(fst(info), snd(info), node.as_ptr(), height);
                close dormant_node(fst(info), 'a, snd(info), node.as_ptr(), height);
            }
        }
        } @*/
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Borrows exclusive access to the leaf portion of a leaf or internal node.
    fn as_leaf_mut(&mut self) -> &mut LeafNode<K, V> /*@
        req *self |-> ?cursor;
    @*//*@
        ens *self |-> cursor &*& result == cursor.node.as_ptr();
    @*//*@ on_unwind_ens false; @*/{
        //@ let tag = precreate_ref(self);
        //@ init_ref_readonly(tag, 1/2);
        let ptr = Self::as_leaf_ptr(self);
        //@ end_ref_readonly(tag);
        //@ merge_fractions points_to(self, _);
        // SAFETY: we have exclusive access to the entire node.
        unsafe { &mut *ptr }
    }

    /// Offers exclusive access to the leaf portion of a leaf or internal node.
    fn into_leaf_mut(mut self) -> &'a mut LeafNode<K, V> /*@
        req true;
    @*//*@
        ens result == self.node.as_ptr();
    @*//*@ on_unwind_ens false; @*/{
        //@ let tag = precreate_ref(&self);
        //@ init_ref_readonly(tag, 1/2);
        let ptr = Self::as_leaf_ptr(&mut self);
        //@ end_ref_readonly(tag);
        //@ merge_fractions points_to(&self, _);
        // SAFETY: we have exclusive access to the entire node.
        unsafe { &mut *ptr }
    }

    /// Returns a dormant copy of this node with its lifetime erased which can
    /// be reawakened later.
    pub(super) fn dormant(&self) -> NodeRef<marker::DormantMut, K, V, Type> /*@
        req [?f](*self).node |-> ?node &*& [f](*self).height |-> ?height &*& node.as_ptr() as usize != 0;
    @*//*@
        ens [f](*self).node |-> node &*& [f](*self).height |-> height &*&
            result.node == node &*& result.height == height;
    @*//*@ on_unwind_ens false; @*//*@
        safety_proof {
            assert [_]NodeRef_share::<marker::Mut<'a>, K, V, Type>(?k, currentThread, self);
            open_cursor_read(k, currentThread, self);
            let outcome = call();
            match outcome {
                returning(r) => {
                    close_cursor_read(self);
                    close NodeRef_own::<marker::DormantMut, K, V, Type>(currentThread, r);
                }
                unwinding => {}
            }
        }
    @*/{
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

impl<K, V, Type> NodeRef<marker::DormantMut, K, V, Type> {
    /// Revert to the unique borrow initially captured.
    ///
    /// # Safety
    ///
    /// The reborrow must have ended, i.e., the reference returned by `new` and
    /// all pointers and references derived from it, must not be used anymore.
    pub(super) unsafe fn awaken<'a>(self) -> NodeRef<marker::Mut<'a>, K, V, Type> /*@
        req exists::<option<pair<lifetime_t, pair<lifetime_t, std::alloc::alloc_id_t>>>>(?loan) &*&
            match loan {
                none => true,
                some(info) =>
                    dormant_node(fst(info), fst(snd(info)), snd(snd(info)), self.node.as_ptr(), self.height) &*&
                    [_]lifetime_dead_token(fst(info))
            };
    @*//*@
        ens result.node == self.node &*& result.height == self.height &*&
            match loan {
                none => true,
                some(info) => mut_node(fst(snd(info)), snd(snd(info)), result.node.as_ptr(), result.height)
            };
    @*//*@ on_unwind_ens false; @*/{
        //@ open exists(loan);
        /*@ {
        match loan {
            none => {}
            some(info) => {
                open dormant_node(fst(info), fst(snd(info)), snd(snd(info)), self.node.as_ptr(), self.height);
                end_reborrow(fst(info), fst(snd(info)), tree_borrow_content(snd(snd(info)), self.node.as_ptr(), self.height));
                close mut_node(fst(snd(info)), snd(snd(info)), self.node.as_ptr(), self.height);
            }
        }
        } @*/
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

impl<K, V, Type> NodeRef<marker::Dying, K, V, Type> {
    /// Borrows exclusive access to the leaf portion of a dying leaf or internal node.
    fn as_leaf_dying(&mut self) -> &mut LeafNode<K, V> /*@
        req *self |-> ?cursor;
    @*//*@
        ens *self |-> cursor &*& result == cursor.node.as_ptr();
    @*//*@ on_unwind_ens false; @*/{
        //@ let tag = precreate_ref(self);
        //@ init_ref_readonly(tag, 1/2);
        let ptr = Self::as_leaf_ptr(self);
        //@ end_ref_readonly(tag);
        //@ merge_fractions points_to(self, _);
        // SAFETY: we have exclusive access to the entire node.
        unsafe { &mut *ptr }
    }
}

impl<'a, K: 'a, V: 'a, Type> NodeRef<marker::Mut<'a>, K, V, Type> {
    /// Borrows exclusive access to an element of the key storage area.
    ///
    /// # Safety
    /// `index` is in bounds of 0..CAPACITY
    unsafe fn key_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output//~allow_dead_code
    where
        I: SliceIndex<[MaybeUninit<K>], Output = Output>,
    /*@
        req *self |-> ?cursor &*&
            key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?slots &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).keys) == true &*&
            std::slice::valid_span(key_storage(cursor.node.as_ptr()), node_capacity()) == true &*&
            std::slice::slice_index_bounds::<std::mem::MaybeUninit<K>, I, Output>(
                key_storage(cursor.node.as_ptr()), node_capacity(), index, ?target, ?view);
    @*//*@
        ens *self |-> cursor &*&
            result == target &*&
            match view {
                slice_index_single(idx) =>
                    key_storage(cursor.node.as_ptr())[..idx] |-> take(idx, slots) &*&
                    *(key_storage(cursor.node.as_ptr()) + idx) |-> nth(idx, slots) &*&
                    (key_storage(cursor.node.as_ptr()) + idx + 1)[..(node_capacity() - idx - 1)] |-> drop(idx + 1, slots),
                slice_index_single_shared(idx, tag) =>
                    key_storage(cursor.node.as_ptr())[..idx] |-> take(idx, slots) &*&
                    [1/2](*(key_storage(cursor.node.as_ptr()) + idx) |-> nth(idx, slots)) &*&
                    [1/2](*(tag as *std::mem::MaybeUninit<K>) |-> nth(idx, slots)) &*&
                    ref_readonly_end_token(tag as *std::mem::MaybeUninit<K>, key_storage(cursor.node.as_ptr()) + idx, 1/2) &*&
                    ref_initialized(tag as *std::mem::MaybeUninit<K>) &*&
                    (key_storage(cursor.node.as_ptr()) + idx + 1)[..(node_capacity() - idx - 1)] |-> drop(idx + 1, slots),
                slice_index_subslice(start, end) =>
                    key_storage(cursor.node.as_ptr())[..start] |-> take(start, slots) &*&
                    (key_storage(cursor.node.as_ptr()) + start)[..(end - start)] |-> take(end - start, drop(start, slots)) &*&
                    (key_storage(cursor.node.as_ptr()) + end)[..(node_capacity() - end)] |-> drop(end, slots)
            };
    @*//*@ on_unwind_ens false; @*/{
        //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<K>>>(std::slice::raw_mut_array_storage(slots));
        // SAFETY: the caller will not be able to call further methods on self
        // until the key slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        unsafe { self.as_leaf_mut().keys.as_mut_slice().get_unchecked_mut(index) }
    }//~allow_dead_code

    /// Borrows exclusive access to an element or slice of the node's value storage area.
    ///
    /// # Safety
    /// `index` is in bounds of 0..CAPACITY
    unsafe fn val_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output//~allow_dead_code
    where
        I: SliceIndex<[MaybeUninit<V>], Output = Output>,
    /*@
        req *self |-> ?cursor &*&
            val_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?slots &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).vals) == true &*&
            std::slice::valid_span(val_storage(cursor.node.as_ptr()), node_capacity()) == true &*&
            std::slice::slice_index_bounds::<std::mem::MaybeUninit<V>, I, Output>(
                val_storage(cursor.node.as_ptr()), node_capacity(), index, ?target, ?view);
    @*//*@
        ens *self |-> cursor &*&
            result == target &*&
            match view {
                slice_index_single(idx) =>
                    val_storage(cursor.node.as_ptr())[..idx] |-> take(idx, slots) &*&
                    *(val_storage(cursor.node.as_ptr()) + idx) |-> nth(idx, slots) &*&
                    (val_storage(cursor.node.as_ptr()) + idx + 1)[..(node_capacity() - idx - 1)] |-> drop(idx + 1, slots),
                slice_index_single_shared(idx, tag) =>
                    val_storage(cursor.node.as_ptr())[..idx] |-> take(idx, slots) &*&
                    [1/2](*(val_storage(cursor.node.as_ptr()) + idx) |-> nth(idx, slots)) &*&
                    [1/2](*(tag as *std::mem::MaybeUninit<V>) |-> nth(idx, slots)) &*&
                    ref_readonly_end_token(tag as *std::mem::MaybeUninit<V>, val_storage(cursor.node.as_ptr()) + idx, 1/2) &*&
                    ref_initialized(tag as *std::mem::MaybeUninit<V>) &*&
                    (val_storage(cursor.node.as_ptr()) + idx + 1)[..(node_capacity() - idx - 1)] |-> drop(idx + 1, slots),
                slice_index_subslice(start, end) =>
                    val_storage(cursor.node.as_ptr())[..start] |-> take(start, slots) &*&
                    (val_storage(cursor.node.as_ptr()) + start)[..(end - start)] |-> take(end - start, drop(start, slots)) &*&
                    (val_storage(cursor.node.as_ptr()) + end)[..(node_capacity() - end)] |-> drop(end, slots)
            };
    @*//*@ on_unwind_ens false; @*/{
        //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<V>>>(std::slice::raw_mut_array_storage(slots));
        // SAFETY: the caller will not be able to call further methods on self
        // until the value slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        unsafe { self.as_leaf_mut().vals.as_mut_slice().get_unchecked_mut(index) }
    }//~allow_dead_code
}

impl<'a, K: 'a, V: 'a> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// Borrows exclusive access to an element or slice of the node's storage area for edge contents.
    ///
    /// # Safety
    /// `index` is in bounds of 0..CAPACITY + 1
    unsafe fn edge_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output//~allow_dead_code
    where
        I: SliceIndex<[MaybeUninit<BoxedNode<K, V>>], Output = Output>,
    /*@
        req *self |-> ?cursor &*&
            edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>)[..node_capacity() + 1] |-> ?slots &*&
            pointer_within_limits(&(*(cursor.node.as_ptr() as *InternalNode<K, V>)).edges) == true &*&
            std::slice::valid_span(edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>), node_capacity() + 1) == true &*&
            std::slice::slice_index_bounds::<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>, I, Output>(
                edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>), node_capacity() + 1, index, ?target, ?view);
    @*//*@
        ens *self |-> cursor &*&
            result == target &*&
            match view {
                slice_index_single(idx) =>
                    edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>)[..idx] |-> take(idx, slots) &*&
                    *(edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>) + idx) |-> nth(idx, slots) &*&
                    (edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>) + idx + 1)[..(node_capacity() - idx)] |-> drop(idx + 1, slots),
                slice_index_single_shared(idx, tag) =>
                    edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>)[..idx] |-> take(idx, slots) &*&
                    [1/2](*(edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>) + idx) |-> nth(idx, slots)) &*&
                    [1/2](*(tag as *std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>) |-> nth(idx, slots)) &*&
                    ref_readonly_end_token(tag as *std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>, edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>) + idx, 1/2) &*&
                    ref_initialized(tag as *std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>) &*&
                    (edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>) + idx + 1)[..(node_capacity() - idx)] |-> drop(idx + 1, slots),
                slice_index_subslice(start, end) =>
                    edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>)[..start] |-> take(start, slots) &*&
                    (edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>) + start)[..(end - start)] |-> take(end - start, drop(start, slots)) &*&
                    (edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>) + end)[..(node_capacity() + 1 - end)] |-> drop(end, slots)
            };
    @*//*@ on_unwind_ens false; @*/{
        //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>>(std::slice::raw_mut_array_storage(slots));
        // SAFETY: the caller will not be able to call further methods on self
        // until the edge slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        unsafe { self.as_internal_mut().edges.as_mut_slice().get_unchecked_mut(index) }
    }//~allow_dead_code
}

impl<'a, K, V, Type> NodeRef<marker::ValMut<'a>, K, V, Type> {
    /// # Safety
    /// - The node has more than `idx` initialized elements.
    unsafe fn into_key_val_mut_at(mut self, idx: usize) -> (&'a K, &'a mut V) /*@
        req thread_token(?t) &*& type_interp::<K>() &*& [?q]lifetime_token('a) &*& idx < node_capacity() &*&
            std::slice::valid_span(key_storage(self.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(val_storage(self.node.as_ptr()), node_capacity()) == true &*&
            ref_precreated_token(key_storage(self.node.as_ptr()) + idx, ?key_tag) &*&
            [?f]ref_initialized(key_tag) &*& [_]frac_borrow('a, ref_initialized_(key_tag)) &*&
            [_](<K>.share)('a, t, ref_origin(key_tag as *K)) &*&
            ref_precreated_token(ref_origin(key_tag as *K), ?key_ref) &*& ref_init_perm(key_ref, ref_origin(key_tag as *K)) &*&
            std::slice::valid_span(key_tag as *K, 1) == true &*&
            std::slice::valid_span((val_storage(self.node.as_ptr()) + idx) as *V, 1) == true &*&
            full_borrow('a, (<V>.full_borrow_content)(t, (val_storage(self.node.as_ptr()) + idx) as *V));
    @*//*@
        ens thread_token(t) &*& type_interp::<K>() &*& [q]lifetime_token('a) &*& [f]ref_initialized(key_tag) &*&
            result.0 == key_ref &*& [_](<K>.share)('a, t, result.0) &*& [_]frac_borrow('a, ref_initialized_(result.0)) &*&
            (result.1 as pointer).address == ((val_storage(self.node.as_ptr()) + idx) as pointer).address &*&
            full_borrow('a, (<V>.full_borrow_content)(t, result.1));
    @*//*@ on_unwind_ens false; @*/{
        // We only create a reference to the one element we are interested in,
        // to avoid aliasing with outstanding references to other elements,
        // in particular, those returned to the caller in earlier iterations.
        //@ let tag = precreate_ref(&self);
        //@ init_ref_readonly(tag, 1/2);
        let leaf = Self::as_leaf_ptr(&mut self);
        //@ end_ref_readonly(tag);
        //@ merge_fractions points_to(&self, _);
        // ignore-tidy-undocumented-unsafe
        let keys = unsafe { &raw const (*leaf).keys };
        // ignore-tidy-undocumented-unsafe
        let vals = unsafe { &raw mut (*leaf).vals };
        // We must coerce to unsized array pointers because of Rust issue #74679.
        let keys: *const [_] = keys;
        let vals: *mut [_] = vals;
        // ignore-tidy-undocumented-unsafe
        let key = unsafe { (&*keys.get_unchecked(idx)).assume_init_ref/*@::<K, 'a>@*/() };
        //@ close exists::<std::mem::assume_init_mut_mode<V>>(std::mem::assume_init_mut_borrowed(t, q, 'a));
        // ignore-tidy-undocumented-unsafe
        let val = unsafe { (&mut *vals.get_unchecked_mut(idx)).assume_init_mut/*@::<V, 'a>@*/() };
        (key, val)
    }
}

impl<'a, K: 'a, V: 'a, Type> NodeRef<marker::Mut<'a>, K, V, Type> {
    /// Borrows exclusive access to the length of the node.
    pub(super) fn len_mut(&mut self) -> &mut u16 /*@
        req *self |-> ?cursor &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).len) == true;
    @*//*@
        ens *self |-> cursor &*& result == &(*cursor.node.as_ptr()).len;
    @*//*@ on_unwind_ens false; @*/{
        &mut self.as_leaf_mut/*@::<'a, K, V, Type, 'a>@*/().len
    }
}

impl<'a, K, V> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// # Safety
    /// Every item returned by `range` is a valid edge index for the node.
    unsafe fn correct_childrens_parent_links<R: Iterator<Item = usize>>(&mut self, range: R) /*@ req thread_token(currentThread) &*& *self |-> ?cursor &*& cursor.node.as_ptr() as usize != 0 &*& cursor.height > 0 &*& [?gl]((*cursor.node.as_ptr()).len |-> ?len) &*& len <= node_capacity() &*& [?fe](*(&(*(cursor.node.as_ptr() as *InternalNode<K, V>)).edges) |-> ?edges) &*& std::iter::iter_remaining::<R, usize>(currentThread, range, ?indices) &*& children_parent_fields(0 as *InternalNode<K, V>, len, Array_elems(edges), indices, false); @*//*@ ens thread_token(currentThread) &*& *self |-> cursor &*& [gl]((*cursor.node.as_ptr()).len |-> len) &*& [fe](*(&(*(cursor.node.as_ptr() as *InternalNode<K, V>)).edges) |-> edges) &*& children_parent_fields(cursor.node.as_ptr() as *InternalNode<K, V>, len, Array_elems(edges), indices, true); @*//*@ on_unwind_ens std::mem::may_unwind_drop::<R>() == true &*& thread_token(currentThread) &*& *self |-> cursor &*& [gl]((*cursor.node.as_ptr()).len |-> len) &*& [fe](*(&(*(cursor.node.as_ptr() as *InternalNode<K, V>)).edges) |-> edges) &*& children_parent_fields(cursor.node.as_ptr() as *InternalNode<K, V>, len, Array_elems(edges), ?done, true) &*& append(done, nil) == indices &*& children_parent_fields(0 as *InternalNode<K, V>, len, Array_elems(edges), nil, false); @*/{//~allow_dead_code
        //@ let parent = cursor.node.as_ptr() as *InternalNode<K, V>;
        //@ let done = nil;
        //@ close children_parent_fields(parent, len, Array_elems(edges), nil, true);
        for i in range {
            /*@
            inv thread_token(currentThread) &*& *self |-> cursor &*&
                [gl]((*cursor.node.as_ptr()).len |-> len) &*&
                [fe](*(&(*parent).edges) |-> edges) &*&
                iter |-> ?iter_v &*&
                std::iter::iter_remaining::<R, usize>(currentThread, iter_v, ?rem_tail) &*&
                append(done, cons(i, rem_tail)) == indices &*&
                children_parent_fields(parent, len, Array_elems(edges), done, true) &*&
                children_parent_fields(0 as *InternalNode<K, V>, len, Array_elems(edges), cons(i, rem_tail), false);
            @*/
            //@ open children_parent_fields(0 as *InternalNode<K, V>, len, Array_elems(edges), cons(i, rem_tail), false);
            //@ assert nth(i, Array_elems(edges)).inner() == some(?child);
            //@ let dbg = begin_debug_cursor_len(self);
            debug_assert!(i <= self.len());//~allow_dead_code
            //@ end_debug_cursor_len(self, dbg);
            //@ open_points_to(self);
            //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
            // ignore-tidy-undocumented-unsafe
            unsafe { Handle::new_edge(self.reborrow_mut(), i) }.correct_parent_link();
            //@ close_points_to(self);
            //@ children_parent_fields_snoc(parent, len, Array_elems(edges), done, i, child);
            //@ append_assoc(done, cons(i, nil), rem_tail);
            //@ done = append(done, cons(i, nil));
        }//~allow_dead_code
        //@ open children_parent_fields(0 as *InternalNode<K, V>, len, Array_elems(edges), nil, false);
        //@ append_nil(done);
    }//~allow_dead_code

    fn correct_all_childrens_parent_links(&mut self) /*@ req thread_token(currentThread) &*& *self |-> ?cursor &*& cursor.node.as_ptr() as usize != 0 &*& cursor.height > 0 &*& [?gl]((*cursor.node.as_ptr()).len |-> ?n) &*& n <= node_capacity() &*& [?fe](*(&(*(cursor.node.as_ptr() as *InternalNode<K, V>)).edges) |-> ?edges) &*& children_parent_fields(0 as *InternalNode<K, V>, n, Array_elems(edges), std::iter::range_list(0, n + 1), false); @*//*@ ens thread_token(currentThread) &*& *self |-> cursor &*& [gl]((*cursor.node.as_ptr()).len |-> n) &*& [fe](*(&(*(cursor.node.as_ptr() as *InternalNode<K, V>)).edges) |-> edges) &*& children_parent_fields(cursor.node.as_ptr() as *InternalNode<K, V>, n, Array_elems(edges), std::iter::range_list(0, n + 1), true); @*//*@ on_unwind_ens false; @*/{
        //@ let p_len = begin_local_cursor_len(self);
        let len = self.len();
        //@ end_local_cursor_len(self, fst(p_len), snd(p_len));
        //@ std::ops::range_inclusive_no_drop_unwind();
        //@ std::iter::range_inclusive_to_iter_remaining(currentThread, std::ops::RangeInclusive::<usize> { start: 0, end: len, exhausted: false });
        // ignore-tidy-undocumented-unsafe
        unsafe { self.correct_childrens_parent_links(0..=len) };
    }
}

impl<'a, K: 'a, V: 'a> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> {
    /// Sets the node's link to its parent edge,
    /// without invalidating other references to the node.
    fn set_parent_link(&mut self, parent: NonNull<InternalNode<K, V>>, parent_idx: usize) /*@
        req *self |-> ?cursor &*& (*cursor.node.as_ptr()).parent |-> _ &*&
            (*cursor.node.as_ptr()).parent_idx |-> _ &*& parent_idx <= node_capacity();
    @*//*@
        ens *self |-> cursor &*& (*cursor.node.as_ptr()).parent |-> std::option::Option::Some(parent) &*&
            (*cursor.node.as_ptr()).parent_idx |-> std::mem::MaybeUninit::new(parent_idx as u16);
    @*//*@ on_unwind_ens false; @*/{
        //@ let tag = precreate_ref(self);
        //@ init_ref_readonly(tag, 1/2);
        let leaf = Self::as_leaf_ptr(self);
        //@ end_ref_readonly(tag);
        //@ merge_fractions points_to(self, _);
        // ignore-tidy-undocumented-unsafe
        unsafe { (*leaf).parent = Some(parent) };
        //@ std::mem::MaybeUninit__to_MaybeUninit(&(*leaf).parent_idx);
        //@ points_to_limits(&(*leaf).parent_idx);
        // ignore-tidy-undocumented-unsafe
        unsafe { (*leaf).parent_idx.write(parent_idx as u16) };
    }
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::LeafOrInternal> {
    /// Clears the root's link to its parent edge.
    fn clear_parent_link(&mut self) /*@
        req thread_token(currentThread) &*& *self |-> ?cursor &*& *cursor.node.as_ptr() |-> ?value;
    @*//*@
        ens thread_token(currentThread) &*& *self |-> cursor &*& *cursor.node.as_ptr() |-> leaf_without_parent(value);
    @*//*@ on_unwind_ens false; @*/{
        //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
        let mut root_node = self.borrow_mut();
        let leaf = root_node.as_leaf_mut();
        //@ open_points_to(leaf);
        leaf.parent = None;
        //@ close_points_to(leaf);
    }
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::LeafOrInternal> {
    /// Returns a new owned tree, with its own root node that is initially empty.
    pub(super) fn new<A: AllocatorClone>(alloc: A) -> Self /*@
        req thread_token(currentThread) &*& std::alloc::Allocator::<A>(currentThread, alloc, ?id);
    @*//*@
        ens thread_token(currentThread) &*& result.height == 0 &*&
            NodeRef_own::<marker::Owned, K, V, marker::LeafOrInternal>(currentThread, result) &*&
            std::alloc::node_allocation(id, result.node.as_ptr(), ?leaf) &*& empty_leaf(leaf) == true;
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            leaf_alloc_tag(?leaked) &*&
            if leaked {
                std::alloc::node_allocation::<LeafNode<K, V>>(id, _, _) &*&
                NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, _)
            } else {
                true
            };
    @*/{
        NodeRef::new_leaf(alloc).forget_type()
    }

    /// Adds a new internal node with a single edge pointing to the previous root node,
    /// make that new node the root node, and return it. This increases the height by 1
    /// and is the opposite of `pop_internal_level`.
    pub(super) fn push_internal_level<A: AllocatorClone>(//~allow_dead_code
        &mut self,
        alloc: A,
    ) -> NodeRef<marker::Mut<'_>, K, V, marker::Internal> /*@
        req thread_token(currentThread) &*& *self |-> ?old_root &*&
            0 <= old_root.height &*& old_root.height < usize::MAX &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            (*old_root.node.as_ptr()).parent |-> _ &*&
            (*old_root.node.as_ptr()).parent_idx |-> _;
    @*//*@
        ens thread_token(currentThread) &*& *self |-> ?new_root &*&
            result.node == new_root.node &*& result.height == new_root.height &*&
            new_root.height == old_root.height + 1 &*&
            NodeRef_own::<marker::Owned, K, V, marker::LeafOrInternal>(currentThread, new_root) &*&
            std::alloc::node_allocation(id, new_root.node.as_ptr() as *InternalNode<K, V>, ?internal) &*&
            empty_internal(internal) == true &*&
            nth(0, Array_elems(internal.edges)).inner() == some(old_root.node) &*&
            children_parent_fields(new_root.node.as_ptr() as *InternalNode<K, V>, 0, Array_elems(internal.edges), cons(0, nil), true);
    @*//*@
        on_unwind_ens false;
    @*/{//~allow_dead_code
        //@ let pinfo = pair(id, old_root);
        //@ close push_int_cap::<K, V, A>(currentThread, alloc, pinfo);
        //@ close push_int_pre::<K, V, A>(currentThread, pinfo)(std_tuple_1_::<Root<K, V>> { 0: old_root });
        //@ let tm_info = pair(pair(push_int_pre::<K, V, A>(currentThread, pinfo), push_int_post::<K, V, A>(currentThread, pinfo)), pair(push_int_unwind::<K, V, A>(currentThread, pinfo), push_int_drop::<K, V, A>(currentThread, pinfo)));
        super::mem::take_mut(self, |old_root| /*@ fn_once_contract push_int_cap, push_int_pre, push_int_post, push_int_unwind, push_int_drop, push_int_drop_lem; @*//*@ req thread_token(currentThread) &*& std::alloc::Allocator::<A>(currentThread, closure_env.0, ?id_c) &*& 0 <= old_root.height &*& old_root.height < usize::MAX &*& (*old_root.node.as_ptr()).parent |-> _ &*& (*old_root.node.as_ptr()).parent_idx |-> _; @*//*@ ens thread_token(currentThread) &*& result.height == old_root.height + 1 &*& NodeRef_own::<marker::Owned, K, V, marker::LeafOrInternal>(currentThread, result) &*& std::alloc::node_allocation(id_c, result.node.as_ptr() as *InternalNode<K, V>, ?internal_c) &*& empty_internal(internal_c) == true &*& nth(0, Array_elems(internal_c.edges)).inner() == some(old_root.node) &*& children_parent_fields(result.node.as_ptr() as *InternalNode<K, V>, 0, Array_elems(internal_c.edges), cons(0, nil), true); @*//*@ on_unwind_ens thread_token(currentThread) &*& children_parent_fields(?p_u, 0, ?edges_u, cons(0, nil), ?upd_u) &*& nth(0, edges_u).inner() == some(old_root.node) &*& (if upd_u { std::alloc::node_allocation::<InternalNode<K, V>>(id_c, p_u, ?contents_u) &*& NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, _) &*& Array_elems(contents_u.edges) == edges_u } else { true }); @*/NodeRef::new_internal(old_root, alloc).forget_type());
        //@ open take_mut_post::<Root<K, V>>(currentThread, tm_info)(_);
        //@ open std::ops::fn_once_outcome::<Root<K, V>>(_, _, some(_));
        //@ open push_int_post::<K, V, A>(currentThread, pinfo)(_);

        // `self.borrow_mut()`, except that we just forgot we're internal now:
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }//~allow_dead_code

    /// Removes the internal root node, using its first child as the new root node.
    /// As it is intended only to be called when the root node has only one child,
    /// no cleanup is done on any of the keys, values and other children.
    /// This decreases the height by 1 and is the opposite of `push_internal_level`.
    ///
    /// Does not invalidate any handles or references pointing into the subtree
    /// rooted at the first child of `self`.
    ///
    /// Panics if there is no internal level, i.e., if the root node is a leaf.
    pub(super) fn pop_internal_level<A: AllocatorClone>(&mut self, alloc: A) /*@
        req thread_token(currentThread) &*& *self |-> ?old_root &*&
            old_root.height > 0 &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            std::alloc::node_allocation(id, old_root.node.as_ptr() as *InternalNode<K, V>, ?internal) &*&
            nth(0, Array_elems(internal.edges)).inner() == some(?child_node) &*&
            *child_node.as_ptr() |-> ?child_leaf;
    @*//*@
        ens thread_token(currentThread) &*&
            *self |-> NodeRef::<marker::Owned, K, V, marker::LeafOrInternal> { height: old_root.height - 1, node: child_node } &*&
            *child_node.as_ptr() |-> leaf_without_parent(child_leaf);
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            *self |-> NodeRef::<marker::Owned, K, V, marker::LeafOrInternal> { height: old_root.height - 1, node: child_node } &*&
            *child_node.as_ptr() |-> leaf_without_parent(child_leaf);
    @*/{//~allow_dead_code
        assert!(self.height > 0);//~allow_dead_code

        let top = self.node;
        //@ std::alloc::Allocator_inv::<A>();
        //@ assert [?q_fn]lifetime_token(?k_fn);
        //@ lifetime_inclusion_trans(k_fn, lft_of_type::<A>(), id.lft);
        //@ let q_alloc = lifetime_token_trade(k_fn, q_fn, id.lft);

        // SAFETY: we asserted to be internal.
        //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
        let mut internal_self = unsafe { self.borrow_mut().cast_to_internal_unchecked() };
        let internal_node = internal_self.as_internal_mut();
        //@ open std::alloc::node_allocation::<InternalNode<K, V>>(id, internal_node, internal);
        //@ open_points_to_at_lft(internal_node, q_alloc);
        //@ open InternalNode_edges(internal_node, _);
        //@ Array_to_array(&(*internal_node).edges);
        //@ open array(edge_storage(internal_node), node_capacity() + 1, _);
        //@ let edge0_tag = precreate_ref(edge_storage(internal_node));
        //@ init_ref_readonly(edge0_tag, 1/2);
        //@ open_points_to(self);
        // SAFETY: the first edge is always initialized.
        self.node = unsafe { internal_node.edges[0].assume_init_read() };
        //@ end_ref_readonly(edge0_tag);
        //@ merge_fractions points_to(edge_storage(internal_node), _);
        //@ close array(edge_storage(internal_node), node_capacity() + 1, Array_elems(internal.edges));
        //@ array_to_Array(&(*internal_node).edges);
        //@ close InternalNode_edges(internal_node, _);
        //@ close_points_to_at_lft(internal_node);
        //@ open points_to_at_lft::<InternalNode<K, V>>(id.lft, internal_node, _);
        //@ to_u8s__at_lft(internal_node);
        //@ lifetime_token_trade_back(q_alloc, id.lft);
        self.height -= 1;
        //@ close_points_to(self);
        self.clear_parent_link();

        //@ let alloc_ref = precreate_ref(&alloc);
        //@ std::ptr::NonNull_Sized_as_ptr(top);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ std::alloc::init_ref_Allocator_for_deallocate::<A>(alloc_ref);
            //@ close exists::<std::alloc::deallocate_mode<A>>(std::alloc::deallocate_local_drop(&alloc, 1/2, id));
            alloc.deallocate(top.cast(), Layout::new::<InternalNode<K, V>>());
        }
        //@ std::alloc::Allocator_to_own(alloc);
    }//~allow_dead_code
}

impl<K, V, Type> NodeRef<marker::Owned, K, V, Type> {
    /// Mutably borrows the owned root node. Unlike `reborrow_mut`, this is safe
    /// because the return value cannot be used to destroy the root, and there
    /// cannot be other references to the tree.
    pub(super) fn borrow_mut(&mut self) -> NodeRef<marker::Mut<'_>, K, V, Type> /*@
        req thread_token(currentThread) &*& *self |-> ?cursor &*&
            exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(?loan) &*&
            match loan {
                none => true,
                some(info) => owned_node(snd(info), cursor.node.as_ptr(), cursor.height)
            };
    @*//*@
        ens thread_token(currentThread) &*& *self |-> cursor &*&
            result.node == cursor.node &*& result.height == cursor.height &*&
            match loan {
                none => true,
                some(info) => mut_node(fst(info), snd(info), result.node.as_ptr(), result.height) &*&
                    borrow_end_token(fst(info), tree_borrow_content(snd(info), cursor.node.as_ptr(), cursor.height))
            };
    @*//*@ on_unwind_ens false; @*//*@
        safety_proof {
            let content = NodeRef_full_borrow_content::<marker::Owned, K, V, Type>(currentThread, self);
            assert full_borrow(?k, content);
            assert [?q]lifetime_token(k);
            open_full_borrow(q, k, content);
            open_full_borrow_content(currentThread, self);
            assert *self |-> ?cursor;
            close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
            let outcome = call();
            match outcome {
                returning(r) => {
                    close_full_borrow_content(currentThread, self);
                    close_full_borrow(content);
                    leak full_borrow(k, content);
                    own_nonnull_cursor(currentThread, r);
                }
                unwinding => {}
            }
        }
    @*/{
        //@ open exists(loan);
        /*@ {
        match loan {
            none => {}
            some(info) => {
                open owned_node(snd(info), cursor.node.as_ptr(), cursor.height);
                close tree_borrow_content::<K, V>(snd(info), cursor.node.as_ptr(), cursor.height)();
                borrow(fst(info), tree_borrow_content(snd(info), cursor.node.as_ptr(), cursor.height));
                close mut_node(fst(info), snd(info), cursor.node.as_ptr(), cursor.height);
            }
        }
        } @*/
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Slightly mutably borrows the owned root node.
    pub(super) fn borrow_valmut(&mut self) -> NodeRef<marker::ValMut<'_>, K, V, Type> /*@
        req thread_token(currentThread) &*& *self |-> ?cursor;
    @*//*@
        ens thread_token(currentThread) &*& *self |-> cursor &*&
            result.node == cursor.node &*& result.height == cursor.height;
    @*//*@ on_unwind_ens false; @*//*@
        safety_proof {
            let content = NodeRef_full_borrow_content::<marker::Owned, K, V, Type>(currentThread, self);
            assert full_borrow(?k, content);
            assert [?q]lifetime_token(k);
            open_full_borrow(q, k, content);
            open_full_borrow_content(currentThread, self);
            let outcome = call();
            match outcome {
                returning(r) => {
                    close_full_borrow_content(currentThread, self);
                    close_full_borrow(content);
                    leak full_borrow(k, content);
                    own_nonnull_cursor(currentThread, r);
                }
                unwinding => {}
            }
        }
    @*/{
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Irreversibly transitions to a reference that permits traversal and offers
    /// destructive methods and little else.
    pub(super) fn into_dying(self) -> NodeRef<marker::Dying, K, V, Type> /*@
        req thread_token(currentThread) &*& NodeRef_own::<marker::Owned, K, V, Type>(currentThread, self);
    @*//*@
        ens thread_token(currentThread) &*& result.node == self.node &*& result.height == self.height &*&
            NodeRef_own::<marker::Dying, K, V, Type>(currentThread, result);
    @*//*@ on_unwind_ens false; @*/{
        //@ open NodeRef_own::<marker::Owned, K, V, Type>(currentThread, self);
        //@ close NodeRef_own::<marker::Dying, K, V, Type>(currentThread, NodeRef::<marker::Dying, K, V, Type> { height: self.height, node: self.node });
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

impl<'a, K: 'a, V: 'a> NodeRef<marker::Mut<'a>, K, V, marker::Leaf> {
    /// Adds a key-value pair to the end of the node, and returns
    /// a handle to the inserted value.
    ///
    /// # Safety
    ///
    /// The returned handle has an unbound lifetime.
    pub(super) unsafe fn push_with_handle<'b>(//~allow_dead_code
        &mut self,
        key: K,
        val: V,
    ) -> Handle<NodeRef<marker::Mut<'b>, K, V, marker::Leaf>, marker::KV> /*@
        req *self |-> ?cursor &*&
            (*cursor.node.as_ptr()).len |-> ?old_len &*& old_len < node_capacity() &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).len) == true &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).keys) == true &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).vals) == true &*&
            std::slice::valid_span(key_storage(cursor.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(val_storage(cursor.node.as_ptr()), node_capacity()) == true &*&
            key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
            val_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?vslots;
    @*//*@
        ens *self |-> cursor &*&
            (*cursor.node.as_ptr()).len |-> (old_len + 1) as u16 &*&
            key_storage(cursor.node.as_ptr())[..node_capacity()] |-> slot_update(old_len, std::mem::MaybeUninit::new(key), kslots) &*&
            val_storage(cursor.node.as_ptr())[..node_capacity()] |-> slot_update(old_len, std::mem::MaybeUninit::new(val), vslots) &*&
            result.node.node == cursor.node &*& result.node.height == cursor.height &*& result.idx == old_len;
    @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
        let len = self.len_mut();
        let idx = usize::from(*len);
        assert!(idx < CAPACITY);//~allow_dead_code
        *len += 1;
        //@ std::slice::slice_index_usize(key_storage(cursor.node.as_ptr()), node_capacity(), idx);
        //@ std::slice::slice_index_usize(val_storage(cursor.node.as_ptr()), node_capacity(), idx);
        //@ slice_elem_within_limits(key_storage(cursor.node.as_ptr()), node_capacity(), idx);
        //@ slice_elem_within_limits(val_storage(cursor.node.as_ptr()), node_capacity(), idx);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.key_area_mut(idx).write(key);
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ array_join_single(key_storage(cursor.node.as_ptr()), node_capacity(), idx, std::mem::MaybeUninit::new(key), kslots);
            self.val_area_mut(idx).write(val);
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            //@ array_join_single(val_storage(cursor.node.as_ptr()), node_capacity(), idx, std::mem::MaybeUninit::new(val), vslots);
            Handle::new_kv(
                NodeRef { height: self.height, node: self.node, _marker: PhantomData },
                idx,
            )
        }
    }//~allow_dead_code

    /// Adds a key-value pair to the end of the node, and returns
    /// the mutable reference of the inserted value.
    pub(super) fn push(&mut self, key: K, val: V) -> *mut V /*@ req *self |-> ?cursor &*& (*cursor.node.as_ptr()).len |-> ?len &*& len < node_capacity() &*& pointer_within_limits(&(*cursor.node.as_ptr()).len) == true &*& pointer_within_limits(&(*cursor.node.as_ptr()).keys) == true &*& pointer_within_limits(&(*cursor.node.as_ptr()).vals) == true &*& std::slice::valid_span(key_storage(cursor.node.as_ptr()), node_capacity()) == true &*& std::slice::valid_span(val_storage(cursor.node.as_ptr()), node_capacity()) == true &*& key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?kslots &*& val_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?vslots; @*//*@ ens *self |-> cursor &*& (*cursor.node.as_ptr()).len |-> (len + 1) as u16 &*& key_storage(cursor.node.as_ptr())[..node_capacity()] |-> slot_update(len, std::mem::MaybeUninit::new(key), kslots) &*& val_storage(cursor.node.as_ptr())[..len] |-> take(len, slot_update(len, std::mem::MaybeUninit::new(val), vslots)) &*& (val_storage(cursor.node.as_ptr()) + len + 1)[..(node_capacity() - len - 1)] |-> drop(len + 1, slot_update(len, std::mem::MaybeUninit::new(val), vslots)) &*& result == (val_storage(cursor.node.as_ptr()) + len) as *V &*& *result |-> val; @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
        //@ array_inv::<std::mem::MaybeUninit<V>>();
        //@ nth_slot_update(len, len, std::mem::MaybeUninit::new(val), vslots);
        // SAFETY: The unbound handle is no longer accessible.
        unsafe { self.push_with_handle(key, val).into_val_mut() }
    }//~allow_dead_code
}

impl<'a, K: 'a, V: 'a> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// Adds a key-value pair, and an edge to go to the right of that pair,
    /// to the end of the node.
    pub(super) fn push(&mut self, key: K, val: V, edge: Root<K, V>) /*@ req *self |-> ?cursor &*& cursor.node.as_ptr() as usize != 0 &*& 0 < cursor.height &*& cursor.height <= usize::MAX &*& edge.height == cursor.height - 1 &*& (*cursor.node.as_ptr()).len |-> ?old_len &*& old_len < node_capacity() &*& pointer_within_limits(&(*cursor.node.as_ptr()).len) == true &*& pointer_within_limits(&(*cursor.node.as_ptr()).keys) == true &*& pointer_within_limits(&(*cursor.node.as_ptr()).vals) == true &*& pointer_within_limits(&(*(cursor.node.as_ptr() as *InternalNode<K, V>)).edges) == true &*& std::slice::valid_span(key_storage(cursor.node.as_ptr()), node_capacity()) == true &*& std::slice::valid_span(val_storage(cursor.node.as_ptr()), node_capacity()) == true &*& std::slice::valid_span(edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>), node_capacity() + 1) == true &*& key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?kslots &*& val_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?vslots &*& edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>)[..node_capacity() + 1] |-> ?eslots &*& (*edge.node.as_ptr()).parent |-> _ &*& (*edge.node.as_ptr()).parent_idx |-> _; @*//*@ ens *self |-> cursor &*& (*cursor.node.as_ptr()).len |-> (old_len + 1) as u16 &*& key_storage(cursor.node.as_ptr())[..node_capacity()] |-> slot_update(old_len, std::mem::MaybeUninit::new(key), kslots) &*& val_storage(cursor.node.as_ptr())[..node_capacity()] |-> slot_update(old_len, std::mem::MaybeUninit::new(val), vslots) &*& edge_storage(cursor.node.as_ptr() as *InternalNode<K, V>)[..node_capacity() + 1] |-> slot_update(old_len + 1, std::mem::MaybeUninit::new(edge.node), eslots) &*& (*edge.node.as_ptr()).parent |-> std::option::Option::Some(std::ptr::NonNull::new(cursor.node.as_ptr() as *InternalNode<K, V>)) &*& (*edge.node.as_ptr()).parent_idx |-> std::mem::MaybeUninit::new((old_len + 1) as u16); @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
        assert!(edge.height == self.height - 1);//~allow_dead_code

        let len = self.len_mut();
        let idx = usize::from(*len);
        assert!(idx < CAPACITY);//~allow_dead_code
        *len += 1;
        //@ let ip = cursor.node.as_ptr() as *InternalNode<K, V>;
        //@ std::slice::slice_index_usize(key_storage(cursor.node.as_ptr()), node_capacity(), idx);
        //@ std::slice::slice_index_usize(val_storage(cursor.node.as_ptr()), node_capacity(), idx);
        //@ std::slice::slice_index_usize(edge_storage(ip), node_capacity() + 1, idx + 1);
        //@ slice_elem_within_limits(key_storage(cursor.node.as_ptr()), node_capacity(), idx);
        //@ slice_elem_within_limits(val_storage(cursor.node.as_ptr()), node_capacity(), idx);
        //@ slice_elem_within_limits(edge_storage(ip), node_capacity() + 1, idx + 1);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.key_area_mut(idx).write(key);
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ array_join_single(key_storage(cursor.node.as_ptr()), node_capacity(), idx, std::mem::MaybeUninit::new(key), kslots);
            self.val_area_mut(idx).write(val);
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            //@ array_join_single(val_storage(cursor.node.as_ptr()), node_capacity(), idx, std::mem::MaybeUninit::new(val), vslots);
            self.edge_area_mut(idx + 1).write(edge.node);
            //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>();
            //@ array_join_single(edge_storage(ip), node_capacity() + 1, idx + 1, std::mem::MaybeUninit::new(edge.node), eslots);
            //@ nth_slot_update(idx + 1, idx + 1, std::mem::MaybeUninit::new(edge.node), eslots);
            //@ array_to_Array(&(*ip).edges);
            //@ open_points_to(self);
            //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
            Handle::new_edge(self.reborrow_mut(), idx + 1).correct_parent_link();
            //@ close_points_to(self);
            //@ Array_to_array(&(*ip).edges);
        }
    }//~allow_dead_code
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Leaf> {
    /// Removes any static information asserting that this node is a `Leaf` node.
    pub(super) fn forget_type(self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal> /*@
        req thread_token(currentThread) &*& NodeRef_own::<BorrowType, K, V, marker::Leaf>(currentThread, self);
    @*//*@
        ens thread_token(currentThread) &*& result.node == self.node &*& result.height == self.height &*&
            NodeRef_own::<BorrowType, K, V, marker::LeafOrInternal>(currentThread, result);
    @*//*@ on_unwind_ens false; @*/{
        //@ open NodeRef_own::<BorrowType, K, V, marker::Leaf>(currentThread, self);
        //@ close NodeRef_own::<BorrowType, K, V, marker::LeafOrInternal>(currentThread, NodeRef::<BorrowType, K, V, marker::LeafOrInternal> { height: self.height, node: self.node });
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Removes any static information asserting that this node is an `Internal` node.
    pub(super) fn forget_type(self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal> /*@
        req thread_token(currentThread) &*& NodeRef_own::<BorrowType, K, V, marker::Internal>(currentThread, self);
    @*//*@
        ens thread_token(currentThread) &*& result.node == self.node &*& result.height == self.height &*&
            NodeRef_own::<BorrowType, K, V, marker::LeafOrInternal>(currentThread, result);
    @*//*@ on_unwind_ens false; @*/{
        //@ open NodeRef_own::<BorrowType, K, V, marker::Internal>(currentThread, self);
        //@ close NodeRef_own::<BorrowType, K, V, marker::LeafOrInternal>(currentThread, NodeRef::<BorrowType, K, V, marker::LeafOrInternal> { height: self.height, node: self.node });
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::LeafOrInternal> {
    /// Checks whether a node is an `Internal` node or a `Leaf` node.
    pub(super) fn force(
        self,
    ) -> ForceResult<
        NodeRef<BorrowType, K, V, marker::Leaf>,
        NodeRef<BorrowType, K, V, marker::Internal>,
    > /*@
        req thread_token(currentThread) &*& NodeRef_own::<BorrowType, K, V, marker::LeafOrInternal>(currentThread, self);
    @*//*@
        ens thread_token(currentThread) &*&
            match result {
                ForceResult::Leaf(r) => self.height == 0 &*& r.height == self.height &*& r.node == self.node &*&
                    NodeRef_own::<BorrowType, K, V, marker::Leaf>(currentThread, r),
                ForceResult::Internal(r) => self.height != 0 &*& r.height == self.height &*& r.node == self.node &*&
                    NodeRef_own::<BorrowType, K, V, marker::Internal>(currentThread, r)
            };
    @*//*@ on_unwind_ens false; @*//*@
        safety_proof {
            let outcome = call();
            match outcome {
                returning(r) => {
                    close ForceResult_own::<NodeRef<BorrowType, K, V, marker::Leaf>, NodeRef<BorrowType, K, V, marker::Internal>>(currentThread, r);
                }
                unwinding => {}
            }
        }
    @*/{
        //@ open NodeRef_own::<BorrowType, K, V, marker::LeafOrInternal>(currentThread, self);
        if self.height == 0 {
            //@ close NodeRef_own::<BorrowType, K, V, marker::Leaf>(currentThread, NodeRef::<BorrowType, K, V, marker::Leaf> { height: self.height, node: self.node });
            ForceResult::Leaf(NodeRef {
                height: self.height,
                node: self.node,
                _marker: PhantomData,
            })
        } else {
            //@ close NodeRef_own::<BorrowType, K, V, marker::Internal>(currentThread, NodeRef::<BorrowType, K, V, marker::Internal> { height: self.height, node: self.node });
            ForceResult::Internal(NodeRef {
                height: self.height,
                node: self.node,
                _marker: PhantomData,
            })
        }
    }
}

impl<'a, K, V> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> {
    /// Unsafely asserts to the compiler the static information that this node is a `Leaf`.
    pub(super) unsafe fn cast_to_leaf_unchecked(
        self,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::Leaf> /*@
        req self.height == 0;
    @*//*@
        ens result.height == self.height &*& result.node == self.node;
    @*//*@ on_unwind_ens false; @*/{
        debug_assert!(self.height == 0);//~allow_dead_code
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Unsafely asserts to the compiler the static information that this node is an `Internal`.
    unsafe fn cast_to_internal_unchecked(self) -> NodeRef<marker::Mut<'a>, K, V, marker::Internal> /*@
        req self.height > 0;
    @*//*@
        ens result.height == self.height &*& result.node == self.node;
    @*//*@ on_unwind_ens false; @*/{
        debug_assert!(self.height > 0);//~allow_dead_code
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

/// A reference to a specific key-value pair or edge within a node. The `Node` parameter
/// must be a `NodeRef`, while the `Type` can either be `KV` (signifying a handle on a key-value
/// pair) or `Edge` (signifying a handle on an edge).
///
/// Note that even `Leaf` nodes can have `Edge` handles. Instead of representing a pointer to
/// a child node, these represent the spaces where child pointers would go between the key-value
/// pairs. For example, in a node with length 2, there would be 3 possible edge locations - one
/// to the left of the node, one between the two pairs, and one at the right of the node.
pub(super) struct Handle<Node, Type> {
    node: Node,
    idx: usize,
    _marker: PhantomData<Type>,
}

impl<Node: Copy, Type> Copy for Handle<Node, Type> {}
// We don't need the full generality of `#[derive(Clone)]`, as the only time `Node` will be
// `Clone`able is when it is an immutable reference and therefore `Copy`.
impl<Node: Copy, Type> Clone for Handle<Node, Type> {
    fn clone(&self) -> Self /*@
        req [?f](*self |-> ?h);
    @*//*@
        ens [f](*self |-> h) &*& result == h;
    @*//*@ on_unwind_ens false; @*//*@
        safety_proof {
            assert [_]Handle_share::<Node, Type>(?k, currentThread, self);
            assert [?q]lifetime_token(k);
            produce_type_interp::<Node>();
            open Handle_share::<Node, Type>(k, currentThread, self);
            open exists::<usize>(?idx);
            open points_to_shared(k, &(*self).idx, idx);
            Copy_read_shared::<Node>(k, currentThread, &(*self).node, q / 2);
            assert [?f1]((*self).node |-> ?n);
            frac_borrow_sep(k, mk_points_to(&(*self).idx, idx), struct_Handle_padding_::<Node, Type>(self));
            let f2 = open_frac_borrow(k, sep_(mk_points_to(&(*self).idx, idx), struct_Handle_padding_::<Node, Type>(self)), q / 2);
            open [f2]sep_(mk_points_to(&(*self).idx, idx), struct_Handle_padding_::<Node, Type>(self))();
            open [f2]mk_points_to::<usize>(&(*self).idx, idx)();
            open [f2]struct_Handle_padding_::<Node, Type>(self)();
            points_to_frac_pos(&(*self).idx);
            let f = f1;
            if f2 < f1 {
                f = f2;
            } else if f1 < f2 {
                f = f1;
            } else {
                assert f1 == f2;
            }
            close [f]Handle_node(self, n);
            close [f]Handle_idx(self, idx);
            close_points_to(self, f);
            let outcome = call();
            match outcome {
                returning(r) => {
                    open_points_to(self);
                    open Handle_node(self, _);
                    open Handle_idx(self, _);
                    if f2 < f1 {
                        merge_fractions points_to(&(*self).node, _);
                    } else if f1 < f2 {
                        merge_fractions points_to(&(*self).idx, _);
                        merge_fractions struct_Handle_padding::<Node, Type>(self);
                    }
                    close [f2]struct_Handle_padding_::<Node, Type>(self)();
                    close [f2]mk_points_to::<usize>(&(*self).idx, idx)();
                    close [f2]sep_(mk_points_to(&(*self).idx, idx), struct_Handle_padding_::<Node, Type>(self))();
                    close_frac_borrow(f2, sep_(mk_points_to(&(*self).idx, idx), struct_Handle_padding_::<Node, Type>(self)));
                    end_Copy_read_shared::<Node>(&(*self).node);
                    close Handle_own::<Node, Type>(currentThread, r);
                    leak type_interp::<Node>();
                }
                unwinding => {}
            }
        }
    @*/{
        *self
    }
}

impl<Node, Type> Handle<Node, Type> {
    /// Retrieves the node that contains the edge or key-value pair this handle points to.
    pub(super) fn into_node(self) -> Node /*@ req thread_token(?t) &*& <btree::node::Handle<Node, Type>>.own(t, self); @*//*@
        ens thread_token(t) &*& <Node>.own(t, result) &*& result == self.node;
    @*//*@ on_unwind_ens false; @*/{
        //@ open <btree::node::Handle<Node, Type>>.own(t, self);
        self.node
    }

    /// Returns the position of this handle in the node.
    pub(super) fn idx(&self) -> usize /*@
        req [?f]((*self).idx |-> ?idx);
    @*//*@
        ens [f]((*self).idx |-> idx) &*& result == idx;
    @*//*@ on_unwind_ens false; @*/{
        self.idx
    }
}

impl<BorrowType, K, V, NodeType> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV> {
    /// Creates a new handle to a key-value pair in `node`.
    /// Unsafe because the caller must ensure that `idx < node.len()`.
    pub(super) unsafe fn new_kv(node: NodeRef<BorrowType, K, V, NodeType>, idx: usize) -> Self /*@
        req [?g]((*node.node.as_ptr()).len |-> ?len) &*& idx < len;
    @*//*@
        ens [g]((*node.node.as_ptr()).len |-> len) &*& result.node == node &*& result.idx == idx;
    @*//*@ on_unwind_ens false; @*/{
        //@ let dbg = begin_debug_cursor_len(&node);
        debug_assert!(idx < node.len());//~allow_dead_code
        //@ end_debug_cursor_len(&node, dbg);

        Handle { node, idx, _marker: PhantomData }
    }

    pub(super) fn left_edge(self) -> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::Edge> /*@
        req [?g]((*self.node.node.as_ptr()).len |-> ?len) &*& self.idx <= len;
    @*//*@
        ens [g]((*self.node.node.as_ptr()).len |-> len) &*& result.node == self.node &*& result.idx == self.idx;
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node, self.idx) }
    }

    pub(super) fn right_edge(self) -> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::Edge> /*@
        req [?g]((*self.node.node.as_ptr()).len |-> ?len) &*& self.idx < len;
    @*//*@
        ens [g]((*self.node.node.as_ptr()).len |-> len) &*& result.node == self.node &*& result.idx == self.idx + 1;
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node, self.idx + 1) }
    }
}

impl<BorrowType, K, V, NodeType, HandleType> PartialEq
    for Handle<NodeRef<BorrowType, K, V, NodeType>, HandleType>
{
    fn eq(&self, other: &Self) -> bool /*@
        req pointer_within_limits(&(*self).node) == true &*&
            pointer_within_limits(&(*self).idx) == true &*&
            pointer_within_limits(&(*other).node) == true &*&
            ref_precreated_token(&(*self).node, ?tag_sn) &*& [?f_sn]ref_initialized(tag_sn) &*&
            [_]frac_borrow(?k_sn, ref_initialized_(tag_sn)) &*& [?q_sn]lifetime_token(k_sn) &*&
            pointer_within_limits(&(*tag_sn).node) == true &*&
            pointer_within_limits(&(*tag_sn).height) == true &*&
            ref_precreated_token(&(*tag_sn).node, ?tag_snn) &*& [?f_snn]ref_initialized(tag_snn) &*&
            [?ft_snn](*tag_snn |-> ?sn) &*&
            [_]frac_borrow(?k_snn, ref_initialized_(tag_snn)) &*& [?q_snn]lifetime_token(k_snn) &*&
            ref_precreated_token(&(*tag_sn).height, ?tag_snh) &*& [?f_snh]ref_initialized(tag_snh) &*&
            [?ft_snh](*tag_snh |-> ?sh) &*&
            ref_precreated_token(&(*self).idx, ?tag_si) &*& [?f_si]ref_initialized(tag_si) &*&
            [?ft_si](*tag_si |-> ?si) &*&
            [?fp_on]((*other).node.height |-> ?oh) &*&
            pointer_within_limits(&(*other).node.node) == true &*&
            pointer_within_limits(&(*other).node.height) == true &*&
            ref_precreated_token(&(*other).node.node, ?tag_onn) &*& [?f_onn]ref_initialized(tag_onn) &*&
            [?ft_onn](*tag_onn |-> ?on) &*&
            [?g_oi]((*other).idx |-> ?oi);
    @*//*@
        ens [f_sn]ref_initialized(tag_sn) &*& [q_sn]lifetime_token(k_sn) &*&
            [f_snn]ref_initialized(tag_snn) &*& [ft_snn](*tag_snn |-> sn) &*& [q_snn]lifetime_token(k_snn) &*&
            [f_snh]ref_initialized(tag_snh) &*& [ft_snh](*tag_snh |-> sh) &*&
            [f_si]ref_initialized(tag_si) &*& [ft_si](*tag_si |-> si) &*&
            [fp_on]((*other).node.height |-> oh) &*&
            [f_onn]ref_initialized(tag_onn) &*& [ft_onn](*tag_onn |-> on) &*&
            [g_oi]((*other).idx |-> oi) &*&
            result == (sn == on && si == oi);
    @*//*@
        on_unwind_ens [f_sn]ref_initialized(tag_sn) &*& [q_sn]lifetime_token(k_sn) &*&
            [f_snn]ref_initialized(tag_snn) &*& [ft_snn](*tag_snn |-> sn) &*& [q_snn]lifetime_token(k_snn) &*&
            [f_snh]ref_initialized(tag_snh) &*& [ft_snh](*tag_snh |-> sh) &*&
            [f_si]ref_initialized(tag_si) &*& [ft_si](*tag_si |-> si) &*&
            [fp_on / 2]((*other).node.height |-> oh) &*&
            ref_readonly_end_token(?tag_oh, &(*other).node.height, fp_on / 2) &*&
            [fp_on / 2](*tag_oh |-> oh) &*& ref_initialized(tag_oh) &*&
            [f_onn]ref_initialized(tag_onn) &*& [ft_onn](*tag_onn |-> on) &*&
            [g_oi]((*other).idx |-> oi) &*&
            sn == on &*& sh != oh &*& rust_debug_assertions() == true;
    @*//*@
        safety_proof {
            assert [_]Handle_share::<NodeRef<BorrowType, K, V, NodeType>, HandleType>(?k1, currentThread, self);
            assert [?q1]lifetime_token(k1);
            assert [_]Handle_share::<NodeRef<BorrowType, K, V, NodeType>, HandleType>(?k2, currentThread, other);
            assert [?q2]lifetime_token(k2);
            open Handle_share::<NodeRef<BorrowType, K, V, NodeType>, HandleType>(k1, currentThread, self);
            open exists::<usize>(?si);
            open points_to_shared(k1, &(*self).idx, si);
            open Handle_share::<NodeRef<BorrowType, K, V, NodeType>, HandleType>(k2, currentThread, other);
            open exists::<usize>(?oi);
            open points_to_shared(k2, &(*other).idx, oi);
            let f_si0 = open_frac_borrow(k1, mk_points_to(&(*self).idx, si), q1 / 2);
            open [f_si0]mk_points_to::<usize>(&(*self).idx, si)();
            let f_oi0 = open_frac_borrow(k2, mk_points_to(&(*other).idx, oi), q2 / 2);
            open [f_oi0]mk_points_to::<usize>(&(*other).idx, oi)();
            open NodeRef_share::<BorrowType, K, V, NodeType>(k1, currentThread, &(*self).node);
            open exists(?sn_cur);
            open points_to_shared(k1, &(*self).node, sn_cur);
            let f_sn0 = open_frac_borrow(k1, mk_points_to(&(*self).node, sn_cur), q1 / 2);
            open [f_sn0]mk_points_to::<NodeRef<BorrowType, K, V, NodeType>>(&(*self).node, sn_cur)();
            open NodeRef_share::<BorrowType, K, V, NodeType>(k2, currentThread, &(*other).node);
            open exists(?on_cur);
            open points_to_shared(k2, &(*other).node, on_cur);
            let f_on0 = open_frac_borrow(k2, mk_points_to(&(*other).node, on_cur), q2 / 2);
            open [f_on0]mk_points_to::<NodeRef<BorrowType, K, V, NodeType>>(&(*other).node, on_cur)();
            let p_sn = begin_shared_field_ref(&(*self).node);
            let tag_sn = fst(p_sn);
            open_points_to(tag_sn);
            points_to_limits(&(*tag_sn).node);
            points_to_limits(&(*tag_sn).height);
            let p_snn = begin_shared_field_ref(&(*tag_sn).node);
            let p_snh = begin_shared_field_ref(&(*tag_sn).height);
            let p_si = begin_shared_field_ref(&(*self).idx);
            open_points_to(&(*other).node);
            points_to_limits(&(*other).node.node);
            points_to_limits(&(*other).node.height);
            let p_onn = begin_shared_field_ref(&(*other).node.node);
            let outcome = call();
            match outcome {
                returning(r) => {
                    end_shared_field_ref(&(*other).node.node, fst(p_onn), snd(p_onn));
                    close_points_to(&(*other).node, f_on0);
                    end_shared_field_ref(&(*self).idx, fst(p_si), snd(p_si));
                    end_shared_field_ref(&(*tag_sn).height, fst(p_snh), snd(p_snh));
                    end_shared_field_ref(&(*tag_sn).node, fst(p_snn), snd(p_snn));
                    close_points_to(tag_sn, f_sn0 / 2);
                    end_shared_field_ref(&(*self).node, tag_sn, snd(p_sn));
                    close [f_on0]mk_points_to::<NodeRef<BorrowType, K, V, NodeType>>(&(*other).node, on_cur)();
                    close_frac_borrow(f_on0, mk_points_to(&(*other).node, on_cur));
                    close [f_sn0]mk_points_to::<NodeRef<BorrowType, K, V, NodeType>>(&(*self).node, sn_cur)();
                    close_frac_borrow(f_sn0, mk_points_to(&(*self).node, sn_cur));
                    close [f_oi0]mk_points_to::<usize>(&(*other).idx, oi)();
                    close_frac_borrow(f_oi0, mk_points_to(&(*other).idx, oi));
                    close [f_si0]mk_points_to::<usize>(&(*self).idx, si)();
                    close_frac_borrow(f_si0, mk_points_to(&(*self).idx, si));
                    close bool_own(currentThread, r);
                }
                unwinding => {
                    assert ref_readonly_end_token(?tag_oh, &(*other).node.height, _);
                    end_ref_readonly(tag_oh);
                    merge_fractions points_to(&(*other).node.height, _);
                    end_shared_field_ref(&(*other).node.node, fst(p_onn), snd(p_onn));
                    close_points_to(&(*other).node, f_on0);
                    end_shared_field_ref(&(*self).idx, fst(p_si), snd(p_si));
                    end_shared_field_ref(&(*tag_sn).height, fst(p_snh), snd(p_snh));
                    end_shared_field_ref(&(*tag_sn).node, fst(p_snn), snd(p_snn));
                    close_points_to(tag_sn, f_sn0 / 2);
                    end_shared_field_ref(&(*self).node, tag_sn, snd(p_sn));
                    close [f_on0]mk_points_to::<NodeRef<BorrowType, K, V, NodeType>>(&(*other).node, on_cur)();
                    close_frac_borrow(f_on0, mk_points_to(&(*other).node, on_cur));
                    close [f_sn0]mk_points_to::<NodeRef<BorrowType, K, V, NodeType>>(&(*self).node, sn_cur)();
                    close_frac_borrow(f_sn0, mk_points_to(&(*self).node, sn_cur));
                    close [f_oi0]mk_points_to::<usize>(&(*other).idx, oi)();
                    close_frac_borrow(f_oi0, mk_points_to(&(*other).idx, oi));
                    close [f_si0]mk_points_to::<usize>(&(*self).idx, si)();
                    close_frac_borrow(f_si0, mk_points_to(&(*self).idx, si));
                }
            }
        }
    @*/{
        let Self { node, idx, _marker } = self;
        node.eq(&other.node) && *idx == other.idx
    }
}

impl<BorrowType, K, V, NodeType, HandleType>
    Handle<NodeRef<BorrowType, K, V, NodeType>, HandleType>
{
    /// Temporarily takes out another immutable handle on the same location.
    pub(super) fn reborrow(
        &self,
    ) -> Handle<NodeRef<marker::Immut<'_>, K, V, NodeType>, HandleType> /*@
        req thread_token(currentThread) &*&
            [?f]((*self).node.node |-> ?node) &*& [f]((*self).node.height |-> ?height) &*&
            [f]((*self).idx |-> ?idx) &*&
            pointer_within_limits(&(*self).node) == true &*&
            exists::<option<reborrow_scope>>(?view) &*&
            match view {
                none => true,
                some(scope) => reborrow_source::<K, V>(currentThread, node.as_ptr(), scope)
            };
    @*//*@
        ens thread_token(currentThread) &*&
            [f]((*self).node.node |-> node) &*& [f]((*self).node.height |-> height) &*&
            [f]((*self).idx |-> idx) &*&
            result.node.node == node &*& result.node.height == height &*& result.idx == idx &*&
            match view {
                none => true,
                some(scope) => reborrow_target::<K, V>(currentThread, result.node.node.as_ptr(), scope)
            };
    @*//*@ on_unwind_ens false; @*/{
        // We can't use Handle::new_kv or Handle::new_edge because we don't know our type
        Handle { node: self.node.reborrow(), idx: self.idx, _marker: PhantomData }
    }
}

impl<'a, K, V, NodeType, HandleType> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, HandleType> {
    /// Temporarily takes out another mutable handle on the same location. Beware, as
    /// this method is very dangerous, doubly so since it might not immediately appear
    /// dangerous.
    ///
    /// For details, see `NodeRef::reborrow_mut`.
    pub(super) unsafe fn reborrow_mut(
        &mut self,
    ) -> Handle<NodeRef<marker::Mut<'_>, K, V, NodeType>, HandleType> /*@
        req (*self).node.node |-> ?node &*& (*self).node.height |-> ?height &*& (*self).idx |-> ?idx &*&
            pointer_within_limits(&(*self).node) == true &*&
            exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(?loan) &*&
            match loan {
                none => true,
                some(info) => mut_node('a, snd(info), node.as_ptr(), height) &*&
                    lifetime_inclusion(fst(info), 'a) == true
            };
    @*//*@
        ens (*self).node.node |-> node &*& (*self).node.height |-> height &*& (*self).idx |-> idx &*&
            result.node.node == node &*& result.node.height == height &*& result.idx == idx &*&
            match loan {
                none => true,
                some(info) => mut_node(fst(info), snd(info), node.as_ptr(), height) &*&
                    dormant_node(fst(info), 'a, snd(info), node.as_ptr(), height)
            };
    @*//*@ on_unwind_ens false; @*/{
        //@ open exists(loan);
        //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(loan);
        // We can't use Handle::new_kv or Handle::new_edge because we don't know our type
        // ignore-tidy-undocumented-unsafe
        Handle { node: unsafe { self.node.reborrow_mut() }, idx: self.idx, _marker: PhantomData }
    }

    /// Returns a dormant copy of this handle which can be reawakened later.
    ///
    /// See `DormantMutRef` for more details.
    pub(super) fn dormant(
        &self,
    ) -> Handle<NodeRef<marker::DormantMut, K, V, NodeType>, HandleType> /*@
        req [?f]((*self).node.node |-> ?node) &*& [f]((*self).node.height |-> ?height) &*&
            [f]((*self).idx |-> ?idx) &*& node.as_ptr() as usize != 0 &*&
            pointer_within_limits(&(*self).node) == true;
    @*//*@
        ens [f]((*self).node.node |-> node) &*& [f]((*self).node.height |-> height) &*&
            [f]((*self).idx |-> idx) &*&
            result.node.node == node &*& result.node.height == height &*& result.idx == idx;
    @*//*@ on_unwind_ens false; @*/{
        Handle { node: self.node.dormant(), idx: self.idx, _marker: PhantomData }
    }
}

impl<K, V, NodeType, HandleType> Handle<NodeRef<marker::DormantMut, K, V, NodeType>, HandleType> {
    /// Revert to the unique borrow initially captured.
    ///
    /// # Safety
    ///
    /// The reborrow must have ended, i.e., the reference returned by `new` and
    /// all pointers and references derived from it, must not be used anymore.
    pub(super) unsafe fn awaken<'a>(
        self,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, HandleType> /*@
        req exists::<option<pair<lifetime_t, pair<lifetime_t, std::alloc::alloc_id_t>>>>(?loan) &*&
            match loan {
                none => true,
                some(info) =>
                    dormant_node(fst(info), fst(snd(info)), snd(snd(info)), self.node.node.as_ptr(), self.node.height) &*&
                    [_]lifetime_dead_token(fst(info))
            };
    @*//*@
        ens result.node.node == self.node.node &*& result.node.height == self.node.height &*&
            result.idx == self.idx &*&
            match loan {
                none => true,
                some(info) => mut_node(fst(snd(info)), snd(snd(info)), result.node.node.as_ptr(), result.node.height)
            };
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        // ignore-tidy-undocumented-unsafe
        Handle { node: unsafe { self.node.awaken() }, idx: self.idx, _marker: PhantomData }
    }
}

impl<BorrowType, K, V, NodeType> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::Edge> {
    /// Creates a new handle to an edge in `node`.
    /// Unsafe because the caller must ensure that `idx <= node.len()`.
    pub(super) unsafe fn new_edge(node: NodeRef<BorrowType, K, V, NodeType>, idx: usize) -> Self /*@
        req [?g]((*node.node.as_ptr()).len |-> ?len) &*& idx <= len;
    @*//*@
        ens [g]((*node.node.as_ptr()).len |-> len) &*& result.node == node &*& result.idx == idx;
    @*//*@ on_unwind_ens false; @*/{
        //@ let dbg = begin_debug_cursor_len(&node);
        debug_assert!(idx <= node.len());//~allow_dead_code
        //@ end_debug_cursor_len(&node, dbg);

        Handle { node, idx, _marker: PhantomData }
    }

    pub(super) fn left_kv(
        self,
    ) -> Result<Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV>, Self> /*@
        req [?g]((*self.node.node.as_ptr()).len |-> ?len) &*& self.idx <= len;
    @*//*@
        ens [g]((*self.node.node.as_ptr()).len |-> len) &*&
            if self.idx > 0 {
                result == std::result::Result::Ok(Handle::<NodeRef<BorrowType, K, V, NodeType>, marker::KV> { node: self.node, idx: self.idx - 1 })
            } else {
                result == std::result::Result::Err(self)
            };
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        if self.idx > 0 {
            // ignore-tidy-undocumented-unsafe
            Ok(unsafe { Handle::new_kv(self.node, self.idx - 1) })
        } else {
            Err(self)
        }
    }

    pub(super) fn right_kv(
        self,
    ) -> Result<Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV>, Self> /*@
        req [?g]((*self.node.node.as_ptr()).len |-> ?len) &*& self.idx <= len;
    @*//*@
        ens [g]((*self.node.node.as_ptr()).len |-> len) &*&
            if self.idx < len {
                result == std::result::Result::Ok(Handle::<NodeRef<BorrowType, K, V, NodeType>, marker::KV> { node: self.node, idx: self.idx })
            } else {
                result == std::result::Result::Err(self)
            };
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        //@ let p = begin_local_cursor_len(&self.node);
        if self.idx < self.node.len() {
            //@ end_local_cursor_len(&self.node, fst(p), snd(p));
            // ignore-tidy-undocumented-unsafe
            Ok(unsafe { Handle::new_kv(self.node, self.idx) })
        } else {
            //@ end_local_cursor_len(&self.node, fst(p), snd(p));
            Err(self)
        }
    }
}

pub(super) enum LeftOrRight<T> {
    Left(T),
    Right(T),
}

/// Given an edge index where we want to insert into a node filled to capacity,
/// computes a sensible KV index of a split point and where to perform the insertion.
/// The goal of the split point is for its key and value to end up in a parent node;
/// the keys, values and edges to the left of the split point become the left child;
/// the keys, values and edges to the right of the split point become the right child.
fn splitpoint(edge_idx: usize) -> (usize, LeftOrRight<usize>) /*@
    req 0 <= edge_idx &*& edge_idx <= node_capacity();
@*//*@
    ens 4 <= result.0 &*& result.0 <= 6 &*&
        match result.1 {
            LeftOrRight::Left(i) => edge_idx <= 5 &*& i == edge_idx &*& 0 <= i &*& i <= result.0,
            LeftOrRight::Right(i) => edge_idx > 5 &*& i + result.0 + 1 == edge_idx &*& 0 <= i &*& i <= node_capacity() - result.0 - 1
        };
@*//*@ on_unwind_ens false; @*/{
    debug_assert!(edge_idx <= CAPACITY);//~allow_dead_code
    //@ if edge_idx < 5 {} else if edge_idx < 6 {} else if edge_idx < 7 {} else { assert node_capacity() == 11; }
    // Rust issue #74834 tries to explain these symmetric rules.
    match edge_idx {
        0..EDGE_IDX_LEFT_OF_CENTER => (KV_IDX_CENTER - 1, LeftOrRight::Left(edge_idx)),
        EDGE_IDX_LEFT_OF_CENTER => (KV_IDX_CENTER, LeftOrRight::Left(edge_idx)),
        EDGE_IDX_RIGHT_OF_CENTER => (KV_IDX_CENTER, LeftOrRight::Right(0)),
        _ => (KV_IDX_CENTER + 1, LeftOrRight::Right(edge_idx - (KV_IDX_CENTER + 1 + 1))),
    }
}

impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::Edge> {
    /// Inserts a new key-value pair between the key-value pairs to the right and left of
    /// this edge. This method assumes that there is enough space in the node for the new
    /// pair to fit.
    unsafe fn insert_fit(//~allow_dead_code
        mut self,
        key: K,
        val: V,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::KV> /*@
        req (*self.node.node.as_ptr()).len |-> ?len0 &*&
            0 <= len0 &*& len0 < node_capacity() &*& self.idx <= len0 &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).len) == true &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).keys) == true &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).vals) == true &*&
            std::slice::valid_span(key_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(val_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            (key_storage(self.node.node.as_ptr()) as pointer).address != 0 &*&
            (val_storage(self.node.node.as_ptr()) as pointer).address != 0 &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?vslots;
    @*//*@
        ens (*self.node.node.as_ptr()).len |-> (len0 + 1) as u16 &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> slot_insert(self.idx, len0 + 1, std::mem::MaybeUninit::new(key), kslots) &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> slot_insert(self.idx, len0 + 1, std::mem::MaybeUninit::new(val), vslots) &*&
            result.node == self.node &*& result.idx == self.idx;
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        //@ let lp = self.node.node.as_ptr();
        //@ let dbg = begin_debug_cursor_len(&self.node);
        debug_assert!(self.node.len() < CAPACITY);//~allow_dead_code
        //@ end_debug_cursor_len(&self.node, dbg);
        //@ let p_len = begin_local_cursor_len(&self.node);
        let new_len = self.node.len() + 1;
        //@ end_local_cursor_len(&self.node, fst(p_len), snd(p_len));
        //@ array_inv::<std::mem::MaybeUninit<K>>();
        //@ array_inv::<std::mem::MaybeUninit<V>>();
        //@ valid_span_prefix(key_storage(lp), node_capacity(), new_len);
        //@ valid_span_prefix(val_storage(lp), node_capacity(), new_len);
        //@ std::slice::slice_index_range_to(key_storage(lp), node_capacity(), std::ops::RangeTo::<usize> { end: new_len });
        //@ std::slice::slice_index_range_to(val_storage(lp), node_capacity(), std::ops::RangeTo::<usize> { end: new_len });

        // ignore-tidy-undocumented-unsafe
        unsafe {
            slice_insert(self.node.key_area_mut(..new_len), self.idx, key);
            //@ array_join_subslice(key_storage(lp), node_capacity(), 0, new_len, append(take(self.idx, take(new_len, kslots)), cons(std::mem::MaybeUninit::new(key), take(new_len - self.idx - 1, drop(self.idx, take(new_len, kslots))))), kslots);
            slice_insert(self.node.val_area_mut(..new_len), self.idx, val);
            //@ array_join_subslice(val_storage(lp), node_capacity(), 0, new_len, append(take(self.idx, take(new_len, vslots)), cons(std::mem::MaybeUninit::new(val), take(new_len - self.idx - 1, drop(self.idx, take(new_len, vslots))))), vslots);
            *self.node.len_mut() = new_len as u16;

            Handle::new_kv(self.node, self.idx)//~allow_dead_code
        }//~allow_dead_code
    }//~allow_dead_code
}

impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::Edge> {
    /// Inserts a new key-value pair between the key-value pairs to the right and left of
    /// this edge. This method splits the node if there isn't enough room.
    ///
    /// Returns a dormant handle to the inserted node which can be reawakened
    /// once splitting is complete.
    fn insert<A: AllocatorClone>(
        self,
        key: K,
        val: V,
        alloc: A,
    ) -> (
        Option<SplitResult<'a, K, V, marker::Leaf>>,
        Handle<NodeRef<marker::DormantMut, K, V, marker::Leaf>, marker::KV>,
    ) /*@
        req thread_token(currentThread) &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            <K>.own(currentThread, key) &*& <V>.own(currentThread, val) &*&
            self.node.height == 0 &*&
            leaf_data_valid::<K, V>(currentThread, self.node.node.as_ptr(), ?len0, ?kslots, ?vslots) &*&
            0 <= self.idx &*& self.idx <= len0;
    @*//*@
        ens thread_token(currentThread) &*&
            exists::<bool>(false) &*&
            leaf_data_valid::<K, V>(currentThread, self.node.node.as_ptr(), ?llen, _, _) &*&
            result.1.node.height == 0 &*& result.1.node.node.as_ptr() as usize != 0 &*&
            0 <= result.1.idx &*& result.1.idx < node_capacity() &*&
            match result.0 {
                Option::None =>
                    len0 < node_capacity() &*& llen == len0 + 1 &*&
                    result.1.node.node == self.node.node &*& result.1.idx == self.idx,
                Option::Some(split) =>
                    split.left == self.node &*&
                    NodeRef_own::<marker::Mut<'a>, K, V, marker::Leaf>(currentThread, split.left) &*&
                    split.right.height == 0 &*&
                    NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, split.right) &*&
                    <K>.own(currentThread, split.kv.0) &*& <V>.own(currentThread, split.kv.1) &*&
                    owned_node_alloc::<K, V>(currentThread, id, split.right.node.as_ptr(), 0, ?rlen, std::option::Option::None, _) &*&
                    len0 == node_capacity() &*& llen <= node_capacity() &*& rlen <= node_capacity() &*&
                    (if self.idx <= 5 {
                        result.1.node.node == self.node.node &*& result.1.idx == self.idx &*& result.1.idx < llen
                    } else {
                        result.1.node.node == split.right.node &*& result.1.idx < rlen
                    })
            };
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            exists::<bool>(false) &*&
            if len0 < node_capacity() {
                leaf_data_valid::<K, V>(currentThread, self.node.node.as_ptr(), len0 + 1, _, _)
            } else {
                (*self.node.node.as_ptr()).len |-> ?u_len &*&
                key_storage(self.node.node.as_ptr())[..node_capacity()] |-> kslots &*&
                val_storage(self.node.node.as_ptr())[..node_capacity()] |-> vslots &*&
                exists::<usize>(?mid) &*& 0 <= mid &*& mid < len0 &*&
                foreach(take(mid, kslots), initialized_slot_own::<K>(currentThread)) &*&
                foreach(take(mid, vslots), initialized_slot_own::<V>(currentThread)) &*&
                foreach(take(len0 - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(currentThread)) &*&
                foreach(take(len0 - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(currentThread)) &*&
                if u_len == len0 {
                    nth(mid, kslots).inner() == some(?rk) &*&
                    nth(mid, vslots).inner() == some(?rv) &*&
                    <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv)
                } else {
                    u_len == mid as u16 &*&
                    std::alloc::node_allocation::<LeafNode<K, V>>(id, ?rp, ?rleaf) &*&
                    NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, _)
                }
            };
    @*/{
        //@ open_points_to(&self);
        //@ let lp = self.node.node.as_ptr();
        //@ std::alloc::Allocator_inv::<A>();
        //@ open leaf_data_valid::<K, V>(currentThread, lp, len0, kslots, vslots);
        //@ let p_len = begin_local_cursor_len(&self.node);
        if self.node.len() < CAPACITY {
            //@ end_local_cursor_len(&self.node, fst(p_len), snd(p_len));
            // SAFETY: There is enough space in the node for insertion.
            let handle = unsafe { self.insert_fit(key, val) };
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            //@ foreach_slot_insert_own(currentThread, self.idx, len0, key, kslots);
            //@ foreach_slot_insert_own(currentThread, self.idx, len0, val, vslots);
            //@ close leaf_data_valid::<K, V>(currentThread, lp, len0 + 1, _, _);
            //@ close exists::<bool>(false);
            (None, handle.dormant())//~allow_dead_code
        } else {
            //@ end_local_cursor_len(&self.node, fst(p_len), snd(p_len));
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            let (middle_kv_idx, insertion) = splitpoint(self.idx);
            //@ length_take(len0, kslots);
            //@ length_take(len0, vslots);
            //@ foreach_extract_at(take(len0, kslots), middle_kv_idx, initialized_slot_own::<K>(currentThread));
            //@ foreach_extract_at(take(len0, vslots), middle_kv_idx, initialized_slot_own::<V>(currentThread));
            //@ nth_take(middle_kv_idx, len0, kslots);
            //@ nth_take(middle_kv_idx, len0, vslots);
            //@ open initialized_slot_own::<K>(currentThread)(nth(middle_kv_idx, kslots));
            //@ open initialized_slot_own::<V>(currentThread)(nth(middle_kv_idx, vslots));
            // ignore-tidy-undocumented-unsafe
            let middle = unsafe { Handle::new_kv(self.node, middle_kv_idx) };
            //@ slice_take_drop(kslots, middle_kv_idx, len0);
            //@ slice_take_drop(vslots, middle_kv_idx, len0);
            //@ slice_take_drop(kslots, middle_kv_idx + 1, len0);
            //@ slice_take_drop(vslots, middle_kv_idx + 1, len0);
            //@ close exists::<usize>(middle_kv_idx);
            //@ close exists::<bool>(false);
            let mut result = middle.split(alloc);
            //@ open exists::<usize>(_);
            //@ let rp = result.right.node.as_ptr();
            //@ assert std::alloc::node_allocation::<LeafNode<K, V>>(id, rp, ?rleaf);
            let insertion_edge = match insertion {
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Left(insert_idx) => unsafe {
                    //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
                    Handle::new_edge(result.left.reborrow_mut(), insert_idx)
                },
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Right(insert_idx) => unsafe {
                    //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
                    //@ assert [?q_fn_m]lifetime_token(?k_fn_m);
                    //@ lifetime_inclusion_trans(k_fn_m, lft_of_type::<A>(), id.lft);
                    //@ let q_alloc_m = lifetime_token_trade(k_fn_m, q_fn_m, id.lft);
                    //@ open std::alloc::node_allocation::<LeafNode<K, V>>(id, rp, rleaf);
                    //@ open_points_to_at_lft(rp, q_alloc_m);
                    //@ open LeafNode_len(rp, _);
                    //@ open LeafNode_keys(rp, _);
                    //@ open LeafNode_vals(rp, _);
                    //@ points_to_limits(&(*rp).len);
                    //@ points_to_limits(&(*rp).keys);
                    //@ points_to_limits(&(*rp).vals);
                    //@ std::slice::points_to_array_valid_span(&(*rp).keys);
                    //@ std::slice::points_to_array_valid_span(&(*rp).vals);
                    //@ Array_to_array(&(*rp).keys);
                    //@ Array_to_array(&(*rp).vals);
                    Handle::new_edge(result.right.borrow_mut(), insert_idx)
                },
            };
            // SAFETY: We just split the node, so there is enough space for
            // insertion.
            let handle = unsafe { insertion_edge.insert_fit(key, val).dormant() };
            /*@ {
                match insertion {
                    LeftOrRight::Left(ins_idx) => {
                        foreach_slot_insert_own(currentThread, ins_idx, middle_kv_idx, key, kslots);
                        foreach_slot_insert_own(currentThread, ins_idx, middle_kv_idx, val, vslots);
                        close leaf_data_valid::<K, V>(currentThread, lp, middle_kv_idx + 1, _, _);
                        close owned_node_alloc::<K, V>(currentThread, id, rp, 0, len0 - middle_kv_idx - 1, std::option::Option::None, _);
                    }
                    LeftOrRight::Right(ins_idx) => {
                        foreach_slot_insert_own(currentThread, ins_idx, len0 - middle_kv_idx - 1, key, Array_elems(rleaf.keys));
                        foreach_slot_insert_own(currentThread, ins_idx, len0 - middle_kv_idx - 1, val, Array_elems(rleaf.vals));
                        array_to_Array(&(*rp).keys);
                        array_to_Array(&(*rp).vals);
                        close LeafNode_len(rp, _);
                        close LeafNode_keys(rp, _);
                        close LeafNode_vals(rp, _);
                        close_points_to_at_lft(rp);
                        assert close_lifetime_trade_token(?q_al, id.lft, _, _);
                        lifetime_token_trade_back(q_al, id.lft);
                        close std::alloc::node_allocation::<LeafNode<K, V>>(id, rp, _);
                        close owned_node_alloc::<K, V>(currentThread, id, rp, 0, len0 - middle_kv_idx, std::option::Option::None, _);
                        close leaf_data_valid::<K, V>(currentThread, lp, middle_kv_idx, _, _);
                    }
                }
                own_nonnull_cursor(currentThread, result.left);
            } @*/
            (Some(result), handle)
        }//~allow_dead_code
    }//~allow_dead_code
}

impl<'a, K, V> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::Edge> {
    /// Fixes the parent pointer and index in the child node that this edge
    /// links to. This is useful when the ordering of edges has been changed,
    #[requires(verify::can_relink(&self.node, self.idx))]
    #[ensures(|_| verify::has_parent_link(
        old(verify::relink_child(&self.node, self.idx)), old(self.node.node.cast()), old(self.idx),
    ))]
    #[cfg_attr(kani, kani::modifies(
        unsafe { &raw mut (*verify::relink_child(&self.node, self.idx)).parent },
        unsafe { &raw mut (*verify::relink_child(&self.node, self.idx)).parent_idx },
    ))]
    fn correct_parent_link(self) /*@
        req self.node.node.as_ptr() as usize != 0 &*& self.node.height > 0 &*& 0 <= self.idx &*& self.idx <= node_capacity() &*&
            [?fe](*(&(*(self.node.node.as_ptr() as *InternalNode<K, V>)).edges) |-> ?edges) &*&
            nth(self.idx, Array_elems(edges)).inner() == some(?child_ptr) &*&
            (*child_ptr.as_ptr()).parent |-> _ &*&
            (*child_ptr.as_ptr()).parent_idx |-> _;
    @*//*@
        ens [fe](*(&(*(self.node.node.as_ptr() as *InternalNode<K, V>)).edges) |-> edges) &*&
            (*child_ptr.as_ptr()).parent |-> std::option::Option::Some(std::ptr::NonNull::new(self.node.node.as_ptr() as *InternalNode<K, V>)) &*&
            (*child_ptr.as_ptr()).parent_idx |-> std::mem::MaybeUninit::new(self.idx as u16);
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        //@ let tag = precreate_ref(&self.node);
        //@ init_ref_readonly(tag, 1/2);
        // Create backpointer without invalidating other references to the node.
        // ignore-tidy-undocumented-unsafe
        let ptr = unsafe { NonNull::new_unchecked(NodeRef::as_internal_ptr(&self.node)) };
        //@ end_ref_readonly(tag);
        //@ merge_fractions points_to(&self.node, _);
        //@ std::ptr::NonNull_Sized_as_ptr(ptr);
        //@ std::ptr::NonNull_new_as_ptr(ptr);
        let idx = self.idx;
        let mut child = self.descend();
        child.set_parent_link(ptr, idx);
    }
}

impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::Edge> {
    /// Inserts a new key-value pair and an edge that will go to the right of that new pair
    /// between this edge and the key-value pair to the right of this edge. This method assumes
    /// that there is enough space in the node for the new pair to fit.
    fn insert_fit(&mut self, key: K, val: V, edge: Root<K, V>) /*@ req thread_token(currentThread) &*& *self |-> ?h &*& h.node.node.as_ptr() as usize != 0 &*& 0 < h.node.height &*& h.node.height <= usize::MAX &*& edge.height == h.node.height - 1 &*& (*h.node.node.as_ptr()).len |-> ?len0 &*& 0 <= len0 &*& len0 < node_capacity() &*& h.idx <= len0 &*& pointer_within_limits(&(*h.node.node.as_ptr()).len) == true &*& pointer_within_limits(&(*h.node.node.as_ptr()).keys) == true &*& pointer_within_limits(&(*h.node.node.as_ptr()).vals) == true &*& pointer_within_limits(&(*(h.node.node.as_ptr() as *InternalNode<K, V>)).edges) == true &*& std::slice::valid_span(key_storage(h.node.node.as_ptr()), node_capacity()) == true &*& std::slice::valid_span(val_storage(h.node.node.as_ptr()), node_capacity()) == true &*& std::slice::valid_span(edge_storage(h.node.node.as_ptr() as *InternalNode<K, V>), node_capacity() + 1) == true &*& (key_storage(h.node.node.as_ptr()) as pointer).address != 0 &*& (val_storage(h.node.node.as_ptr()) as pointer).address != 0 &*& (edge_storage(h.node.node.as_ptr() as *InternalNode<K, V>) as pointer).address != 0 &*& key_storage(h.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*& val_storage(h.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*& edge_storage(h.node.node.as_ptr() as *InternalNode<K, V>)[..node_capacity() + 1] |-> ?eslots &*& (*edge.node.as_ptr()).parent |-> _ &*& (*edge.node.as_ptr()).parent_idx |-> _ &*& children_parent_fields(0 as *InternalNode<K, V>, len0, eslots, std::iter::range_list(h.idx + 1, len0 + 1), false); @*//*@ ens thread_token(currentThread) &*& *self |-> h &*& (*h.node.node.as_ptr()).len |-> (len0 + 1) as u16 &*& key_storage(h.node.node.as_ptr())[..node_capacity()] |-> slot_insert(h.idx, len0 + 1, std::mem::MaybeUninit::new(key), kslots) &*& val_storage(h.node.node.as_ptr())[..node_capacity()] |-> slot_insert(h.idx, len0 + 1, std::mem::MaybeUninit::new(val), vslots) &*& edge_storage(h.node.node.as_ptr() as *InternalNode<K, V>)[..node_capacity() + 1] |-> slot_insert(h.idx + 1, len0 + 2, std::mem::MaybeUninit::new(edge.node), eslots) &*& children_parent_fields(h.node.node.as_ptr() as *InternalNode<K, V>, len0 + 1, slot_insert(h.idx + 1, len0 + 2, std::mem::MaybeUninit::new(edge.node), eslots), std::iter::range_list(h.idx + 1, len0 + 2), true); @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
        //@ open_points_to(self);
        //@ let lp = h.node.node.as_ptr();
        //@ let ip = lp as *InternalNode<K, V>;
        //@ let dbg = begin_debug_cursor_len(&(*self).node);
        debug_assert!(self.node.len() < CAPACITY);//~allow_dead_code
        //@ end_debug_cursor_len(&(*self).node, dbg);
        //@ open_points_to(&(*self).node);
        debug_assert!(edge.height == self.node.height - 1);//~allow_dead_code
        //@ close_points_to(&(*self).node);
        //@ let p_len = begin_local_cursor_len(&(*self).node);
        let new_len = self.node.len() + 1;
        //@ end_local_cursor_len(&(*self).node, fst(p_len), snd(p_len));
        //@ array_inv::<std::mem::MaybeUninit<K>>();
        //@ array_inv::<std::mem::MaybeUninit<V>>();
        //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>();
        //@ valid_span_prefix(key_storage(lp), node_capacity(), new_len);
        //@ valid_span_prefix(val_storage(lp), node_capacity(), new_len);
        //@ valid_span_prefix(edge_storage(ip), node_capacity() + 1, new_len + 1);
        //@ std::slice::slice_index_range_to(key_storage(lp), node_capacity(), std::ops::RangeTo::<usize> { end: new_len });
        //@ std::slice::slice_index_range_to(val_storage(lp), node_capacity(), std::ops::RangeTo::<usize> { end: new_len });
        //@ std::slice::slice_index_range_to(edge_storage(ip), node_capacity() + 1, std::ops::RangeTo::<usize> { end: new_len + 1 });

        // ignore-tidy-undocumented-unsafe
        unsafe {
            slice_insert(self.node.key_area_mut(..new_len), self.idx, key);
            //@ array_join_subslice(key_storage(lp), node_capacity(), 0, new_len, append(take(h.idx, take(new_len, kslots)), cons(std::mem::MaybeUninit::new(key), take(new_len - h.idx - 1, drop(h.idx, take(new_len, kslots))))), kslots);
            slice_insert(self.node.val_area_mut(..new_len), self.idx, val);
            //@ array_join_subslice(val_storage(lp), node_capacity(), 0, new_len, append(take(h.idx, take(new_len, vslots)), cons(std::mem::MaybeUninit::new(val), take(new_len - h.idx - 1, drop(h.idx, take(new_len, vslots))))), vslots);
            slice_insert(self.node.edge_area_mut(..new_len + 1), self.idx + 1, edge.node);
            //@ array_join_subslice(edge_storage(ip), node_capacity() + 1, 0, new_len + 1, append(take(h.idx + 1, take(new_len + 1, eslots)), cons(std::mem::MaybeUninit::new(edge.node), take(new_len - h.idx - 1, drop(h.idx + 1, take(new_len + 1, eslots))))), eslots);
            *self.node.len_mut() = new_len as u16;
            //@ let new_eslots = slot_insert(h.idx + 1, len0 + 2, std::mem::MaybeUninit::new(edge.node), eslots);
            //@ nth_slot_insert(h.idx + 1, h.idx + 1, len0 + 2, std::mem::MaybeUninit::new(edge.node), eslots);
            //@ children_parent_fields_after_insert(0 as *InternalNode<K, V>, len0, h.idx, edge.node, eslots, h.idx + 1, len0 + 1, false, true);
            //@ std::iter::range_list_cons(h.idx + 1, len0 + 2);
            //@ close children_parent_fields(0 as *InternalNode<K, V>, len0 + 1, new_eslots, std::iter::range_list(h.idx + 1, len0 + 2), false);
            //@ array_to_Array(&(*ip).edges);
            //@ std::ops::range_no_drop_unwind();
            //@ std::iter::range_to_iter_remaining(currentThread, std::ops::Range::<usize> { start: h.idx + 1, end: new_len + 1 });

            self.node.correct_childrens_parent_links(self.idx + 1..new_len + 1);
            //@ Array_to_array(&(*ip).edges);
            //@ close_points_to(self);
        }
    }//~allow_dead_code

    /// Inserts a new key-value pair and an edge that will go to the right of that new pair
    /// between this edge and the key-value pair to the right of this edge. This method splits
    /// the node if there isn't enough room.
    fn insert<A: AllocatorClone>(//~allow_dead_code
        mut self,
        key: K,
        val: V,
        edge: Root<K, V>,
        alloc: A,
    ) -> Option<SplitResult<'a, K, V, marker::Internal>> /*@
        req thread_token(currentThread) &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            <K>.own(currentThread, key) &*& <V>.own(currentThread, val) &*&
            0 < self.node.height &*& self.node.height <= usize::MAX &*&
            edge.height == self.node.height - 1 &*&
            NodeRef_own::<marker::Owned, K, V, marker::LeafOrInternal>(currentThread, edge) &*&
            [?budget]lifetime_token(id.lft) &*&
            (*edge.node.as_ptr()).parent |-> std::option::Option::None &*& (*edge.node.as_ptr()).parent_idx |-> _ &*&
            internal_node_valid::<K, V>(currentThread, self.node.node.as_ptr(), ?len0, ?kslots, ?vslots, ?eslots) &*&
            0 <= self.idx &*& self.idx <= len0 &*&
            nth(self.idx, eslots).inner() == some(?old_child) &*&
            children_parent_fields(self.node.node.as_ptr() as *InternalNode<K, V>, len0, eslots, std::iter::range_list(0, len0 + 1), true);
    @*//*@
        ens thread_token(currentThread) &*&
            exists::<bool>(false) &*&
            [?remaining]lifetime_token(id.lft) &*&
            match result {
                Option::None => joined_pair(currentThread, self.node.node.as_ptr(), old_child.as_ptr(), edge.node.as_ptr()),
                Option::Some(split) =>
                    split.left == self.node &*&
                    NodeRef_own::<marker::Mut<'a>, K, V, marker::Internal>(currentThread, split.left) &*&
                    split.right.height == self.node.height &*&
                    NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, split.right) &*&
                    <K>.own(currentThread, split.kv.0) &*& <V>.own(currentThread, split.kv.1) &*&
                    split.right.node.as_ptr() as usize != 0 &*&
                    (*split.right.node.as_ptr()).parent |-> std::option::Option::None &*& (*split.right.node.as_ptr()).parent_idx |-> _ &*&
                    split_branch(currentThread, id, self.node.node.as_ptr(), split.right.node.as_ptr(), old_child.as_ptr(), edge.node.as_ptr(), _)
            };
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            exists::<bool>(false) &*&
            [budget]lifetime_token(id.lft) &*&
            if len0 < node_capacity() {
                joined_pair(currentThread, self.node.node.as_ptr(), old_child.as_ptr(), edge.node.as_ptr())
            } else {
                (*self.node.node.as_ptr()).len |-> ?u_len &*&
                key_storage(self.node.node.as_ptr())[..node_capacity()] |-> kslots &*&
                val_storage(self.node.node.as_ptr())[..node_capacity()] |-> vslots &*&
                edge_storage(self.node.node.as_ptr() as *InternalNode<K, V>)[..node_capacity() + 1] |-> eslots &*&
                (*edge.node.as_ptr()).parent |-> std::option::Option::None &*& (*edge.node.as_ptr()).parent_idx |-> _ &*&
                exists::<usize>(?mid) &*& 0 <= mid &*& mid < len0 &*&
                foreach(take(mid, kslots), initialized_slot_own::<K>(currentThread)) &*&
                foreach(take(mid, vslots), initialized_slot_own::<V>(currentThread)) &*&
                foreach(take(len0 - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(currentThread)) &*&
                foreach(take(len0 - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(currentThread)) &*&
                children_parent_fields(self.node.node.as_ptr() as *InternalNode<K, V>, len0, eslots, std::iter::range_list(0, mid + 1), true) &*&
                if u_len == len0 {
                    nth(mid, kslots).inner() == some(?rk) &*&
                    nth(mid, vslots).inner() == some(?rv) &*&
                    <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv) &*&
                    children_parent_fields(0 as *InternalNode<K, V>, len0, eslots, std::iter::range_list(mid + 1, len0 + 1), false)
                } else {
                    u_len == mid as u16 &*&
                    std::alloc::node_allocation::<InternalNode<K, V>>(id, ?rp, ?rint) &*&
                    NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, _) &*&
                    children_parent_fields(rp, len0 - mid - 1, Array_elems(rint.edges), std::iter::range_list(0, len0 - mid), true)
                }
            };
    @*/{
        //@ std::alloc::Allocator_inv::<A>();
        //@ open_points_to(&self);
        //@ let lp = self.node.node.as_ptr();
        //@ let ip = lp as *InternalNode<K, V>;
        //@ let h_self = self.node.height;
        //@ let idx_self = self.idx;
        //@ open internal_node_valid::<K, V>(currentThread, lp, len0, kslots, vslots, eslots);
        //@ open leaf_data_valid::<K, V>(currentThread, lp, len0, kslots, vslots);
        //@ std::ptr::NonNull_new_as_ptr(edge.node);
        //@ std::ptr::NonNull_new_as_ptr(old_child);
        //@ open_points_to(&self.node);
        assert!(edge.height == self.node.height - 1);//~allow_dead_code
        //@ close_points_to(&self.node);

        //@ let p_len = begin_local_cursor_len(&self.node);
        if self.node.len() < CAPACITY {
            //@ end_local_cursor_len(&self.node, fst(p_len), snd(p_len));
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>();
            //@ children_parent_fields_split_range(ip, len0, eslots, 0, self.idx + 1, len0 + 1, true);
            //@ children_parent_fields_forget(ip, len0, eslots, std::iter::range_list(self.idx + 1, len0 + 1));
            //@ close_points_to(&self);
            self.insert_fit(key, val, edge);
            //@ let new_eslots = slot_insert(idx_self + 1, len0 + 2, std::mem::MaybeUninit::new(edge.node), eslots);
            //@ std::iter::range_list_cons(idx_self + 1, len0 + 2);
            //@ open children_parent_fields(ip, len0 + 1, new_eslots, cons(idx_self + 1, std::iter::range_list(idx_self + 2, len0 + 2)), true);
            //@ nth_slot_insert(idx_self + 1, idx_self + 1, len0 + 2, std::mem::MaybeUninit::new(edge.node), eslots);
            //@ children_parent_fields_after_insert(ip, len0, idx_self, edge.node, eslots, 0, idx_self + 1, true, false);
            //@ close children_parent_fields_except(ip, len0 + 1, new_eslots, idx_self + 1);
            //@ children_parent_fields_fill_hole(ip, len0 + 1, new_eslots, idx_self + 1, edge.node);
            //@ nth_slot_insert(idx_self, idx_self + 1, len0 + 2, std::mem::MaybeUninit::new(edge.node), eslots);
            //@ foreach_slot_insert_own(currentThread, idx_self, len0, key, kslots);
            //@ foreach_slot_insert_own(currentThread, idx_self, len0, val, vslots);
            //@ close leaf_data_valid::<K, V>(currentThread, lp, len0 + 1, _, _);
            //@ close internal_node_valid::<K, V>(currentThread, lp, len0 + 1, _, _, new_eslots);
            //@ close exists::<usize>(idx_self);
            //@ close joined_pair(currentThread, lp, old_child.as_ptr(), edge.node.as_ptr());
            //@ open NodeRef_own::<marker::Owned, K, V, marker::LeafOrInternal>(currentThread, edge);
            //@ close exists::<bool>(false);
            None
        } else {
            //@ end_local_cursor_len(&self.node, fst(p_len), snd(p_len));
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>();
            let (middle_kv_idx, insertion) = splitpoint(self.idx);
            //@ length_take(len0, kslots);
            //@ length_take(len0, vslots);
            //@ foreach_extract_at(take(len0, kslots), middle_kv_idx, initialized_slot_own::<K>(currentThread));
            //@ foreach_extract_at(take(len0, vslots), middle_kv_idx, initialized_slot_own::<V>(currentThread));
            //@ nth_take(middle_kv_idx, len0, kslots);
            //@ nth_take(middle_kv_idx, len0, vslots);
            //@ open initialized_slot_own::<K>(currentThread)(nth(middle_kv_idx, kslots));
            //@ open initialized_slot_own::<V>(currentThread)(nth(middle_kv_idx, vslots));
            //@ slice_take_drop(kslots, middle_kv_idx, len0);
            //@ slice_take_drop(vslots, middle_kv_idx, len0);
            //@ slice_take_drop(kslots, middle_kv_idx + 1, len0);
            //@ slice_take_drop(vslots, middle_kv_idx + 1, len0);
            //@ children_parent_fields_split_range(ip, len0, eslots, 0, middle_kv_idx + 1, len0 + 1, true);
            //@ children_parent_fields_forget(ip, len0, eslots, std::iter::range_list(middle_kv_idx + 1, len0 + 1));
            // ignore-tidy-undocumented-unsafe
            let middle = unsafe { Handle::new_kv(self.node, middle_kv_idx) };
            //@ open NodeRef_own::<marker::Owned, K, V, marker::LeafOrInternal>(currentThread, edge);
            //@ close exists::<usize>(middle_kv_idx);
            //@ close exists::<bool>(false);
            let mut result = middle.split(alloc);
            //@ open exists::<usize>(_);
            //@ let rp_leaf = result.right.node.as_ptr();
            //@ let rp = rp_leaf as *InternalNode<K, V>;
            //@ assert std::alloc::node_allocation::<InternalNode<K, V>>(id, rp, ?rint);
            //@ expose_internal(id, rp, budget / 2);
            //@ std::ptr::NonNull_Sized_as_ptr(result.right.node);
            let mut insertion_edge = match insertion {
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Left(insert_idx) => unsafe {
                    //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
                    //@ children_parent_fields_weaken_len(ip, len0, middle_kv_idx, eslots, 0, middle_kv_idx + 1, true);
                    //@ children_parent_fields_split_range(ip, middle_kv_idx, eslots, 0, insert_idx + 1, middle_kv_idx + 1, true);
                    //@ children_parent_fields_forget(ip, middle_kv_idx, eslots, std::iter::range_list(insert_idx + 1, middle_kv_idx + 1));
                    Handle::new_edge(result.left.reborrow_mut(), insert_idx)
                },
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Right(insert_idx) => unsafe {
                    //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
                    //@ match insertion { LeftOrRight::Left(l_unused) => {} LeftOrRight::Right(r_idx) => { children_parent_fields_split_range(rp, len0 - middle_kv_idx - 1, Array_elems(rint.edges), 0, r_idx + 1, len0 - middle_kv_idx, true); children_parent_fields_forget(rp, len0 - middle_kv_idx - 1, Array_elems(rint.edges), std::iter::range_list(r_idx + 1, len0 - middle_kv_idx)); } }
                    Handle::new_edge(result.right.borrow_mut(), insert_idx)
                },
            };
            //@ close_points_to(&insertion_edge.node);
            //@ close_points_to(&insertion_edge);
            insertion_edge.insert_fit(key, val, edge);
            //@ open_points_to(&insertion_edge);
            //@ open_points_to(&insertion_edge.node);
            /*@ {
                match insertion {
                    LeftOrRight::Left(ins_idx) => {
                        let new_les = slot_insert(ins_idx + 1, middle_kv_idx + 2, std::mem::MaybeUninit::new(edge.node), eslots);
                        std::iter::range_list_cons(ins_idx + 1, middle_kv_idx + 2);
                        open children_parent_fields(ip, middle_kv_idx + 1, new_les, cons(ins_idx + 1, std::iter::range_list(ins_idx + 2, middle_kv_idx + 2)), true);
                        nth_slot_insert(ins_idx + 1, ins_idx + 1, middle_kv_idx + 2, std::mem::MaybeUninit::new(edge.node), eslots);
                        children_parent_fields_after_insert(ip, middle_kv_idx, ins_idx, edge.node, eslots, 0, ins_idx + 1, true, false);
                        close children_parent_fields_except(ip, middle_kv_idx + 1, new_les, ins_idx + 1);
                        children_parent_fields_fill_hole(ip, middle_kv_idx + 1, new_les, ins_idx + 1, edge.node);
                        nth_slot_insert(ins_idx, ins_idx + 1, middle_kv_idx + 2, std::mem::MaybeUninit::new(edge.node), eslots);
                        foreach_slot_insert_own(currentThread, ins_idx, middle_kv_idx, key, kslots);
                        foreach_slot_insert_own(currentThread, ins_idx, middle_kv_idx, val, vslots);
                        close leaf_data_valid::<K, V>(currentThread, lp, middle_kv_idx + 1, _, _);
                        close internal_node_valid::<K, V>(currentThread, lp, middle_kv_idx + 1, _, _, new_les);
                        close exists::<usize>(ins_idx);
                        close joined_pair(currentThread, lp, old_child.as_ptr(), edge.node.as_ptr());
                        close leaf_data_valid(currentThread, rp_leaf, len0 - middle_kv_idx - 1, _, _);
                        close internal_node_valid(currentThread, rp_leaf, len0 - middle_kv_idx - 1, _, _, _);
                        close sibling_internal(currentThread, rp_leaf);
                        close split_branch(currentThread, id, lp, rp_leaf, old_child.as_ptr(), edge.node.as_ptr(), false);
                    }
                    LeftOrRight::Right(ins_idx) => {
                        let rlen0 = len0 - middle_kv_idx - 1;
                        let new_res = slot_insert(ins_idx + 1, rlen0 + 2, std::mem::MaybeUninit::new(edge.node), Array_elems(rint.edges));
                        std::iter::range_list_cons(ins_idx + 1, rlen0 + 2);
                        open children_parent_fields(rp, rlen0 + 1, new_res, cons(ins_idx + 1, std::iter::range_list(ins_idx + 2, rlen0 + 2)), true);
                        nth_slot_insert(ins_idx + 1, ins_idx + 1, rlen0 + 2, std::mem::MaybeUninit::new(edge.node), Array_elems(rint.edges));
                        children_parent_fields_after_insert(rp, rlen0, ins_idx, edge.node, Array_elems(rint.edges), 0, ins_idx + 1, true, false);
                        close children_parent_fields_except(rp, rlen0 + 1, new_res, ins_idx + 1);
                        children_parent_fields_fill_hole(rp, rlen0 + 1, new_res, ins_idx + 1, edge.node);
                        nth_slot_insert(ins_idx, ins_idx + 1, rlen0 + 2, std::mem::MaybeUninit::new(edge.node), Array_elems(rint.edges));
                        nth_take(ins_idx, rlen0 + 1, Array_elems(rint.edges));
                        nth_take(ins_idx, rlen0 + 1, drop(middle_kv_idx + 1, eslots));
                        nth_drop(ins_idx, middle_kv_idx + 1, eslots);
                        foreach_slot_insert_own(currentThread, ins_idx, rlen0, key, Array_elems(rint.data.keys));
                        foreach_slot_insert_own(currentThread, ins_idx, rlen0, val, Array_elems(rint.data.vals));
                        close leaf_data_valid(currentThread, rp_leaf, rlen0 + 1, _, _);
                        close internal_node_valid(currentThread, rp_leaf, rlen0 + 1, _, _, new_res);
                        close exists::<usize>(ins_idx);
                        close joined_pair(currentThread, rp_leaf, old_child.as_ptr(), edge.node.as_ptr());
                        children_parent_fields_weaken_len(ip, len0, middle_kv_idx, eslots, 0, middle_kv_idx + 1, true);
                        close leaf_data_valid::<K, V>(currentThread, lp, middle_kv_idx, _, _);
                        close internal_node_valid::<K, V>(currentThread, lp, middle_kv_idx, _, _, eslots);
                        close sibling_internal(currentThread, lp);
                        close split_branch(currentThread, id, lp, rp_leaf, old_child.as_ptr(), edge.node.as_ptr(), true);
                    }
                }
                own_nonnull_cursor(currentThread, result.left);
            } @*/
            Some(result)
        }//~allow_dead_code
    }//~allow_dead_code
}

impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::Edge> {
    /// Inserts a new key-value pair between the key-value pairs to the right and left of
    /// this edge. This method splits the node if there isn't enough room, and tries to
    /// insert the split off portion into the parent node recursively, until the root is reached.
    ///
    /// If the returned result is some `SplitResult`, the `left` field will be the root node.
    /// The returned pointer points to the inserted value, which in the case of `SplitResult`
    /// is in the `left` or `right` tree.
    pub(super) fn insert_recursing<A: AllocatorClone>(//~allow_dead_code
        self,
        key: K,
        value: V,
        alloc: A,
        split_root: impl FnOnce(SplitResult<'a, K, V, marker::LeafOrInternal>),
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::KV> /*@
        req thread_token(currentThread) &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            <K>.own(currentThread, key) &*& <V>.own(currentThread, value) &*&
            self.node.height == 0 &*&
            leaf_data_valid::<K, V>(currentThread, self.node.node.as_ptr(), ?len0, _, _) &*&
            0 <= self.idx &*& self.idx <= len0 &*&
            ancestor_chain::<K, V>(currentThread, self.node.node.as_ptr(), 0, ?root_node, ?root_height) &*&
            [?budget]lifetime_token(id.lft) &*& ghost_cell(?rid, self.node.node.as_ptr()) &*&
            exists::<pred()>(?ctx) &*& ctx() &*&
            exists::<pair<pred(), pred()>>(pair(?post_ctx, ?unwind_ctx)) &*&
            std::ops::fn_once_spec::<ImplFnOnce, (SplitResult<'a, K, V, marker::LeafOrInternal>,), ()>(
                currentThread, split_root,
                split_root_arg_valid::<K, V, 'a>(currentThread, split_root_info_ctor(id, root_node, root_height, rid, ctx, post_ctx, unwind_ctx)),
                ?post_sr, ?unwind_sr, ?drop_sr, ?recover_sr);
    @*//*@
        ens thread_token(currentThread) &*&
            [?remaining]lifetime_token(id.lft) &*&
            result.node.height == 0 &*& result.node.node.as_ptr() as usize != 0 &*&
            leaf_data_valid(currentThread, result.node.node.as_ptr(), ?target_len, _, _) &*&
            0 <= result.idx &*& result.idx < target_len &*& target_len <= node_capacity() &*&
            exists::<*LeafNode<K, V>>(?fresh) &*&
            result.node.node.as_ptr() == (if len0 < node_capacity() || self.idx <= 5 { self.node.node.as_ptr() } else { fresh }) &*&
            exists::<insert_unwind_phase>(?end_phase) &*&
            if end_phase == ins_u_after_split_root {
                len0 == node_capacity() &*& [1/2]ghost_cell::<*LeafNode<K,V>>(rid, ?right) &*&
                split_path(currentThread, id, self.node.node.as_ptr(), fresh, result.node.node.as_ptr(), root_height, root_node, right, _) &*&
                post_sr(std_tuple_0_ {})
            } else {
                end_phase == ins_u_clean &*&
                ghost_cell(rid, self.node.node.as_ptr()) &*&
                (if len0 < node_capacity() { true } else { split_storage::<K, V>(currentThread, id, _, fresh) }) &*&
                ancestor_chain(currentThread, result.node.node.as_ptr(), 0, root_node, root_height) &*&
                ctx() &*& drop_sr()
            };
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            [?q_end]lifetime_token(id.lft) &*&
            exists::<insert_unwind_phase>(?phase) &*&
            match phase {
                ins_u_clean =>
                    ghost_cell(rid, self.node.node.as_ptr()) &*& exists::<*LeafNode<K, V>>(?fresh) &*&
                    leaf_data_valid::<K, V>(currentThread, ?target, _, _, _) &*&
                    (if len0 < node_capacity() { true } else { split_storage::<K, V>(currentThread, id, _, fresh) }) &*&
                    ancestor_chain(currentThread, target, 0, root_node, root_height) &*&
                    ctx() &*& drop_sr(),
                ins_u_leaf_insert =>
                    ghost_cell(rid, self.node.node.as_ptr()) &*&
                    ancestor_chain::<K, V>(currentThread, self.node.node.as_ptr(), 0, root_node, root_height) &*&
                    ctx() &*& drop_sr() &*&
                    exists::<bool>(?clone_unwound) &*&
                    if clone_unwound {
                        leaf_data_valid::<K, V>(currentThread, self.node.node.as_ptr(), len0, _, _)
                    } else if len0 < node_capacity() {
                        leaf_data_valid::<K, V>(currentThread, self.node.node.as_ptr(), len0 + 1, _, _)
                    } else {
                        (*self.node.node.as_ptr()).len |-> ?u_len &*&
                        key_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
                        val_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*&
                        exists::<usize>(?mid) &*& 0 <= mid &*& mid < len0 &*&
                        foreach(take(mid, kslots), initialized_slot_own::<K>(currentThread)) &*&
                        foreach(take(mid, vslots), initialized_slot_own::<V>(currentThread)) &*&
                        foreach(take(len0 - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(currentThread)) &*&
                        foreach(take(len0 - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(currentThread)) &*&
                        if u_len == len0 {
                            nth(mid, kslots).inner() == some(?rk) &*&
                            nth(mid, vslots).inner() == some(?rv) &*&
                            <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv)
                        } else {
                            u_len == mid as u16 &*&
                            std::alloc::node_allocation::<LeafNode<K, V>>(id, ?rp, ?rleaf) &*&
                            NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, _)
                        }
                    },
                ins_u_int_insert(plen) =>
                    ghost_cell(rid, self.node.node.as_ptr()) &*& leaf_data_valid::<K, V>(currentThread, ?target, _, _, _) &*&
                    split_path(currentThread, id, self.node.node.as_ptr(), _, target, _, _, ?right, _) &*&
                    ancestor_chain::<K, V>(currentThread, ?plp, ?ph, root_node, root_height) &*&
                    0 < ph &*&
                    ctx() &*& drop_sr() &*&
                    exists::<bool>(?clone_unwound) &*&
                    if clone_unwound {
                        internal_node_valid::<K, V>(currentThread, plp, plen, _, _, ?pe) &*&
                        children_parent_fields(plp as *InternalNode<K, V>, plen, pe, std::iter::range_list(0, plen + 1), true) &*&
                        NodeRef_own::<marker::Owned, K, V, marker::LeafOrInternal>(currentThread, _) &*&
                        (*right).parent |-> std::option::Option::None &*& (*right).parent_idx |-> _
                    } else if plen < node_capacity() {
                        joined_pair(currentThread, plp, _, right)
                    } else {
                        (*plp).len |-> ?u_len &*&
                        key_storage(plp)[..node_capacity()] |-> ?kslots &*&
                        val_storage(plp)[..node_capacity()] |-> ?vslots &*&
                        edge_storage(plp as *InternalNode<K, V>)[..node_capacity() + 1] |-> ?eslots &*&
                        (*right).parent |-> std::option::Option::None &*& (*right).parent_idx |-> _ &*&
                        exists::<usize>(?mid) &*& 0 <= mid &*& mid < plen &*&
                        foreach(take(mid, kslots), initialized_slot_own::<K>(currentThread)) &*&
                        foreach(take(mid, vslots), initialized_slot_own::<V>(currentThread)) &*&
                        foreach(take(plen - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(currentThread)) &*&
                        foreach(take(plen - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(currentThread)) &*&
                        children_parent_fields(plp as *InternalNode<K, V>, plen, eslots, std::iter::range_list(0, mid + 1), true) &*&
                        if u_len == plen {
                            nth(mid, kslots).inner() == some(?rk) &*&
                            nth(mid, vslots).inner() == some(?rv) &*&
                            <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv) &*&
                            children_parent_fields(0 as *InternalNode<K, V>, plen, eslots, std::iter::range_list(mid + 1, plen + 1), false)
                        } else {
                            u_len == mid as u16 &*&
                            std::alloc::node_allocation::<InternalNode<K, V>>(id, ?rp, ?rint) &*&
                            NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, _) &*&
                            children_parent_fields(rp, plen - mid - 1, Array_elems(rint.edges), std::iter::range_list(0, plen - mid), true)
                        }
                    },
                ins_u_split_root =>
                    leaf_data_valid::<K, V>(currentThread, ?target, _, _, _) &*& [1/2]ghost_cell::<*LeafNode<K,V>>(rid, ?right) &*&
                    split_path(currentThread, id, self.node.node.as_ptr(), _, target, root_height, root_node, right, _) &*&
                    std::ops::fn_once_outcome::<()>(post_sr, unwind_sr, none),
                ins_u_after_split_root =>
                    exists::<*LeafNode<K, V>>(?fresh) &*& leaf_data_valid::<K, V>(currentThread, ?target, _, _, _) &*&
                    [1/2]ghost_cell::<*LeafNode<K,V>>(rid, ?right) &*&
                    split_path(currentThread, id, self.node.node.as_ptr(), fresh, target, root_height, root_node, right, _) &*&
                    post_sr(std_tuple_0_ {})
            };
    @*/{
        //@ open exists(pair(post_ctx, unwind_ctx));
        //@ let orig_lp = self.node.node.as_ptr();
        //@ close exists::<insert_unwind_phase>(ins_u_leaf_insert);
        //@ let a_ref0 = precreate_ref(&alloc);
        //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref0);
        //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&alloc, 1/2, id));
        let (mut split, handle) = match self.insert(key, value, alloc.clone()) {
            // SAFETY: we have finished splitting and can now re-awaken the
            // handle to the inserted element.
            (None, handle) => return unsafe { /*@ { open exists::<bool>(_); open exists::<insert_unwind_phase>(_); close exists::<*LeafNode<K, V>>(orig_lp); close exists::<insert_unwind_phase>(ins_u_clean); close exists::<option<pair<lifetime_t, pair<lifetime_t, std::alloc::alloc_id_t>>>>(none); } @*/handle.awaken() },
            (Some(split), handle) => (split.forget_node_type(), handle),
        };
        //@ open exists::<bool>(_);
        //@ open exists::<insert_unwind_phase>(_);
        //@ open NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, _);
        //@ close_points_to(&split.left);
        //@ close_points_to(&split.kv);
        //@ close_points_to(&split.right);
        //@ close_points_to(&split);
        //@ assert *(&split) |-> ?first;
        //@ let fresh = first.right.node.as_ptr();
        //@ open owned_node_alloc(currentThread, id, fresh, 0, ?rn, _, _);
        //@ expose_leaf(id, fresh, budget / 2);
        //@ close leaf_data_valid(currentThread, fresh, rn, _, _);
        //@ assert [1/2]((*(&handle)).node.node |-> ?at);
        /*@ if self.idx <= 5 {
            close split_path(currentThread, id, orig_lp, fresh, at.as_ptr(), 0, orig_lp, fresh, false);
        } else {
            close split_path(currentThread, id, orig_lp, fresh, at.as_ptr(), 0, orig_lp, fresh, true);
        } @*/

        loop {
            /*@
            inv thread_token(currentThread) &*&
                [1/2](*(&alloc) |-> ?cur_alloc) &*&
                std::alloc::Allocator::<A>(currentThread, cur_alloc, id) &*&
                len0 == node_capacity() &*& ghost_cell(rid, orig_lp) &*& [?q_nodes]lifetime_token(id.lft) &*&
                *(&split) |-> ?cur_split &*&
                [1/2]((*(&handle)).node.node |-> ?h_node) &*&
                [1/2]((*(&handle)).node.height |-> ?h_height) &*&
                [1/2]((*(&handle)).idx |-> ?h_idx) &*&
                [1/2]struct_NodeRef_padding(&(*(&handle)).node) &*&
                [1/2]struct_Handle_padding(&handle) &*&
                h_height == 0 &*& h_node.as_ptr() as usize != 0 &*&
                h_node.as_ptr() == (if self.idx <= 5 { orig_lp } else { fresh }) &*&
                leaf_data_valid(currentThread, h_node.as_ptr(), ?target_len, _, _) &*&
                0 <= h_idx &*& h_idx < target_len &*& target_len <= node_capacity() &*&
                split_path(currentThread, id, orig_lp, fresh, h_node.as_ptr(), cur_split.left.height, cur_split.left.node.as_ptr(), cur_split.right.node.as_ptr(), _) &*&
                [1/2](*(&split_root) |-> ?cur_split_root) &*&
                cur_split.left.node.as_ptr() as usize != 0 &*&
                cur_split.right.height == cur_split.left.height &*&
                NodeRef_own::<marker::Owned, K, V, marker::LeafOrInternal>(currentThread, cur_split.right) &*&
                <K>.own(currentThread, cur_split.kv.0) &*& <V>.own(currentThread, cur_split.kv.1) &*&
                (*cur_split.right.node.as_ptr()).parent |-> std::option::Option::None &*& (*cur_split.right.node.as_ptr()).parent_idx |-> _ &*&
                ancestor_chain::<K, V>(currentThread, cur_split.left.node.as_ptr(), cur_split.left.height, root_node, root_height) &*&
                ctx() &*&
                std::ops::fn_once_spec::<ImplFnOnce, (SplitResult<'a, K, V, marker::LeafOrInternal>,), ()>(
                    currentThread, cur_split_root,
                    split_root_arg_valid::<K, V, 'a>(currentThread, split_root_info_ctor(id, root_node, root_height, rid, ctx, post_ctx, unwind_ctx)),
                    post_sr, unwind_sr, drop_sr, recover_sr);
            @*/
            //@ open_points_to(&split);
            //@ open_points_to(&split.left);
            //@ open_points_to(&split.kv);
            //@ open_points_to(&split.right);
            //@ let cur_left_lp = cur_split.left.node.as_ptr();
            //@ open ancestor_chain::<K, V>(currentThread, cur_left_lp, cur_split.left.height, root_node, root_height);
            //@ assert (*cur_left_lp).parent |-> ?p_opt &*& (*cur_left_lp).parent_idx |-> ?p_idx;
            split = match split.left.ascend() {
                Ok(parent) => {
                    //@ assert p_opt == std::option::Option::Some(?p_nn);
                    //@ std::ptr::NonNull_new_as_ptr(p_nn);
                    //@ std::ptr::NonNull_Sized_as_ptr(p_nn);
                    //@ std::ptr::NonNull_new_as_ptr(cur_split.left.node);
                    //@ assert internal_node_valid::<K, V>(currentThread, p_nn.as_ptr() as *LeafNode<K, V>, ?plen, _, _, ?pe);
                    //@ children_parent_fields_fill_hole(p_nn.as_ptr(), plen, pe, parent.idx, cur_split.left.node);
                    //@ let parent_lp = p_nn.as_ptr() as *LeafNode<K, V>;
                    //@ close exists::<insert_unwind_phase>(ins_u_int_insert(plen));
                    //@ let a_ref_l = precreate_ref(&alloc);
                    //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref_l);
                    //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&alloc, 1/2, id));
                    match parent.insert(split.kv.0, split.kv.1, split.right, alloc.clone()) {
                        // SAFETY: we have finished splitting and can now re-awaken the
                        // handle to the inserted element.
                        None => return unsafe { /*@ { open exists::<bool>(_); open exists::<insert_unwind_phase>(_); connect_path(currentThread, id, cur_split.left.height, cur_left_lp, cur_split.right.node.as_ptr(), parent_lp); close exists::<*LeafNode<K, V>>(fresh); close exists::<insert_unwind_phase>(ins_u_clean); close exists::<option<pair<lifetime_t, pair<lifetime_t, std::alloc::alloc_id_t>>>>(none); } @*/handle.awaken() },
                        Some(split) => split.forget_node_type(),
                    }
                }
                Err(root) => {
                    //@ open NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, root);
                    //@ ghost_cell_mutate(rid, cur_split.right.node.as_ptr());
                    //@ close split_root_arg_valid::<K, V, 'a>(currentThread, split_root_info_ctor(id, root_node, root_height, rid, ctx, post_ctx, unwind_ctx))(std_tuple_1_::<SplitResult<'a, K, V, marker::LeafOrInternal>> { 0: SplitResult::<'a, K, V, marker::LeafOrInternal> { left: cur_split.left, kv: cur_split.kv, right: cur_split.right } });
                    //@ close exists::<insert_unwind_phase>(ins_u_split_root);
                    split_root(SplitResult { left: root, ..split });
                    //@ open std::ops::fn_once_outcome::<()>(post_sr, unwind_sr, some(_));
                    //@ open exists::<insert_unwind_phase>(_);
                    //@ close exists::<insert_unwind_phase>(ins_u_after_split_root);
                    //@ close exists::<*LeafNode<K, V>>(fresh);
                    //@ close exists::<option<pair<lifetime_t, pair<lifetime_t, std::alloc::alloc_id_t>>>>(none);
                    // SAFETY: we have finished splitting and can now re-awaken the
                    // handle to the inserted element.
                    return unsafe { handle.awaken() };
                }
            };
            //@ open exists::<bool>(_);
            //@ open exists::<insert_unwind_phase>(_);
            //@ open NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, _);
            //@ close_points_to(&split.left);
            //@ close_points_to(&split.kv);
            //@ close_points_to(&split.right);
            //@ close_points_to(&split);
            //@ assert *(&split) |-> ?next;
            //@ assert split_branch(currentThread, id, next.left.node.as_ptr(), next.right.node.as_ptr(), cur_left_lp, cur_split.right.node.as_ptr(), ?side);
            //@ open ancestor_chain(currentThread, next.left.node.as_ptr(), next.left.height, root_node, root_height);
            //@ close ancestor_chain(currentThread, next.left.node.as_ptr(), next.left.height, root_node, root_height);
            //@ close split_path(currentThread, id, orig_lp, fresh, h_node.as_ptr(), next.left.height, next.left.node.as_ptr(), next.right.node.as_ptr(), side);
        }
    }//~allow_dead_code
}

impl<BorrowType: marker::BorrowType, K, V>
    Handle<NodeRef<BorrowType, K, V, marker::Internal>, marker::Edge>
{
    /// Finds the node pointed to by this edge.
    ///
    /// The method name assumes you picture trees with the root node on top.
    ///
    /// `edge.descend().ascend().unwrap()` and `node.ascend().unwrap().descend()` should
    /// both, upon success, do nothing.
    pub(super) fn descend(self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal> /*@
        req self.node.height > 0 &*& 0 <= self.idx &*& self.idx <= node_capacity() &*&
            [?fe](*(&(*(self.node.node.as_ptr() as *InternalNode<K, V>)).edges) |-> ?edges) &*&
            nth(self.idx, Array_elems(edges)).inner() == some(?child);
    @*//*@
        ens [fe](*(&(*(self.node.node.as_ptr() as *InternalNode<K, V>)).edges) |-> edges) &*&
            result.node == child &*& result.height == self.node.height - 1;
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        const {
            assert!(BorrowType::TRAVERSAL_PERMIT);
        }

        // We need to use raw pointers to nodes because, if BorrowType is
        // marker::ValMut, there might be outstanding mutable references to
        // values that we must not invalidate. There's no worry accessing the
        // height field because that value is copied. Beware that, once the
        // node pointer is dereferenced, we access the edges array with a
        // reference (Rust issue #73987) and invalidate any other references
        // to or inside the array, should any be around.
        //@ let tag = precreate_ref(&self.node);
        //@ init_ref_readonly(tag, 1/2);
        let parent_ptr = NodeRef::as_internal_ptr(&self.node);
        //@ end_ref_readonly(tag);
        //@ merge_fractions points_to(&self.node, _);
        //@ points_to_limits(&(*parent_ptr).edges);
        //@ let tag_edges = precreate_ref(&(*parent_ptr).edges);
        //@ init_ref_readonly(tag_edges, 1/2);
        //@ std::slice::points_to_array_valid_span(tag_edges);
        //@ Array_to_array(tag_edges);
        //@ array_split(tag_edges as *std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>, self.idx);
        //@ open [fe / 2]array(tag_edges as *std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>> + self.idx, node_capacity() + 1 - self.idx, _);
        //@ drop_n_plus_one(self.idx, Array_elems(edges));
        //@ close exists::<std::slice::shared_array_access>(std::slice::shared_array_raw(1));
        //@ close exists::<std::slice::shared_elem_access<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>>(std::slice::shared_elem_raw(fe / 2, nth(self.idx, Array_elems(edges))));
        // ignore-tidy-undocumented-unsafe
        let node = unsafe { (*parent_ptr).edges.get_unchecked(self.idx).assume_init_read() };
        //@ close [fe / 2]array(tag_edges as *std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>> + self.idx, node_capacity() + 1 - self.idx, drop(self.idx, Array_elems(edges)));
        //@ array_join(tag_edges as *std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>);
        //@ array_to_Array(tag_edges);
        //@ end_ref_readonly(tag_edges);
        //@ merge_fractions points_to(&(*parent_ptr).edges, _);
        NodeRef { node, height: self.node.height - 1, _marker: PhantomData }
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Immut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn into_kv(self) -> (&'a K, &'a V) /*@
        req type_interp::<K>() &*& type_interp::<V>() &*& [?q]lifetime_token('a) &*&
            [?fl]((*self.node.node.as_ptr()).len |-> ?len) &*& len <= node_capacity() &*& self.idx < len &*&
            [_]frac_borrow('a, ref_initialized_(self.node.node.as_ptr())) &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).keys) == true &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).vals) == true &*&
            [?fk]ref_initialized(&(*self.node.node.as_ptr()).keys) &*&
            [?fv]ref_initialized(&(*self.node.node.as_ptr()).vals) &*&
            [_]frac_borrow('a, ref_initialized_(&(*self.node.node.as_ptr()).keys)) &*&
            [_]frac_borrow('a, ref_initialized_(&(*self.node.node.as_ptr()).vals)) &*&
            std::slice::valid_span(ref_origin(key_storage(self.node.node.as_ptr())), node_capacity()) == true &*&
            std::slice::valid_span(ref_origin(val_storage(self.node.node.as_ptr())), node_capacity()) == true &*&
            [_]frac_borrow('a, ref_initialized_(ref_origin(key_storage(self.node.node.as_ptr())) + self.idx)) &*&
            [_]frac_borrow('a, ref_initialized_(ref_origin(val_storage(self.node.node.as_ptr())) + self.idx)) &*&
            [_](<K>.share)('a, ?t, (ref_origin(key_storage(self.node.node.as_ptr())) + self.idx) as *K) &*&
            [_](<V>.share)('a, t, (ref_origin(val_storage(self.node.node.as_ptr())) + self.idx) as *V) &*&
            ref_precreated_token((ref_origin(key_storage(self.node.node.as_ptr())) + self.idx) as *K, ?key_tag) &*&
            ref_init_perm(key_tag, (ref_origin(key_storage(self.node.node.as_ptr())) + self.idx) as *K) &*&
            ref_precreated_token((ref_origin(val_storage(self.node.node.as_ptr())) + self.idx) as *V, ?val_tag) &*&
            ref_init_perm(val_tag, (ref_origin(val_storage(self.node.node.as_ptr())) + self.idx) as *V);
    @*//*@
        ens type_interp::<K>() &*& type_interp::<V>() &*& [q]lifetime_token('a) &*&
            [fl]((*self.node.node.as_ptr()).len |-> len) &*&
            [fk]ref_initialized(&(*self.node.node.as_ptr()).keys) &*&
            [fv]ref_initialized(&(*self.node.node.as_ptr()).vals) &*&
            result.0 == key_tag &*& [_](<K>.share)('a, t, result.0) &*& [_]frac_borrow('a, ref_initialized_(result.0)) &*&
            result.1 == val_tag &*& [_](<V>.share)('a, t, result.1) &*& [_]frac_borrow('a, ref_initialized_(result.1));
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        //@ let leaf_ptr = (*(&self.node)).node.as_ptr();
        //@ let dbg = begin_debug_cursor_len(&self.node);
        debug_assert!(self.idx < self.node.len());//~allow_dead_code
        //@ end_debug_cursor_len(&self.node, dbg);
        //@ let f_leaf = open_frac_borrow('a, ref_initialized_(leaf_ptr), q / 2);
        //@ open [f_leaf]ref_initialized_::<LeafNode<K, V>>(leaf_ptr)();
        //@ reborrow_ref_(leaf_ptr);
        let leaf = self.node.into_leaf();
        //@ close [f_leaf]ref_initialized_::<LeafNode<K, V>>(leaf_ptr)();
        //@ close_frac_borrow(f_leaf, ref_initialized_(leaf_ptr));
        //@ reborrow_ref_(&(*leaf).keys);
        //@ close exists::<std::slice::shared_array_access>(std::slice::shared_array_borrowed('a, q));
        //@ close exists::<std::slice::shared_elem_access<std::mem::MaybeUninit<K>>>(std::slice::shared_elem_uninit(q, 'a));
        // ignore-tidy-undocumented-unsafe
        let k = unsafe { leaf.keys.get_unchecked(self.idx).assume_init_ref() };
        //@ assert [?f_k]ref_initialized::<std::mem::MaybeUninit<K>>(?kp);
        //@ close [f_k]ref_initialized_::<std::mem::MaybeUninit<K>>(kp)();
        //@ close_frac_borrow(f_k, ref_initialized_(kp));
        //@ reborrow_ref_(&(*leaf).vals);
        //@ close exists::<std::slice::shared_array_access>(std::slice::shared_array_borrowed('a, q));
        //@ close exists::<std::slice::shared_elem_access<std::mem::MaybeUninit<V>>>(std::slice::shared_elem_uninit(q, 'a));
        // ignore-tidy-undocumented-unsafe
        let v = unsafe { leaf.vals.get_unchecked(self.idx).assume_init_ref() };
        //@ assert [?f_v]ref_initialized::<std::mem::MaybeUninit<V>>(?vp);
        //@ close [f_v]ref_initialized_::<std::mem::MaybeUninit<V>>(vp)();
        //@ close_frac_borrow(f_v, ref_initialized_(vp));
        (k, v)
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn key_mut(&mut self) -> &mut K /*@
        req (*self).node |-> ?cursor &*& (*self).idx |-> ?idx &*& idx < node_capacity() &*&
            pointer_within_limits(&(*self).node) == true &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).keys) == true &*&
            std::slice::valid_span(key_storage(cursor.node.as_ptr()), node_capacity()) == true &*&
            key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?slots &*&
            nth(idx, slots).inner() == some(?k);
    @*//*@
        ens (*self).node |-> cursor &*& (*self).idx |-> idx &*&
            key_storage(cursor.node.as_ptr())[..idx] |-> take(idx, slots) &*&
            (key_storage(cursor.node.as_ptr()) + idx + 1)[..(node_capacity() - idx - 1)] |-> drop(idx + 1, slots) &*&
            result == (key_storage(cursor.node.as_ptr()) + idx) as *K &*&
            *result |-> k;
    @*//*@ on_unwind_ens false; @*/{
        //@ std::slice::slice_index_usize(key_storage(cursor.node.as_ptr()), node_capacity(), idx);
        //@ slice_elem_within_limits(key_storage(cursor.node.as_ptr()), node_capacity(), idx);
        //@ close exists::<std::mem::assume_init_mut_mode<K>>(std::mem::assume_init_mut_raw(k));
        // ignore-tidy-undocumented-unsafe
        unsafe { self.node.key_area_mut(self.idx).assume_init_mut() }
    }

    pub(super) fn into_val_mut(self) -> &'a mut V /*@
        req [?fl]((*self.node.node.as_ptr()).len |-> ?len) &*& len <= node_capacity() &*& self.idx < len &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).vals) == true &*&
            std::slice::valid_span(val_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?slots &*&
            nth(self.idx, slots).inner() == some(?v);
    @*//*@
        ens [fl]((*self.node.node.as_ptr()).len |-> len) &*&
            val_storage(self.node.node.as_ptr())[..self.idx] |-> take(self.idx, slots) &*&
            (val_storage(self.node.node.as_ptr()) + self.idx + 1)[..(node_capacity() - self.idx - 1)] |-> drop(self.idx + 1, slots) &*&
            result == (val_storage(self.node.node.as_ptr()) + self.idx) as *V &*&
            *result |-> v;
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        //@ let dbg = begin_debug_cursor_len(&self.node);
        debug_assert!(self.idx < self.node.len());//~allow_dead_code
        //@ end_debug_cursor_len(&self.node, dbg);
        let leaf = self.node.into_leaf_mut();
        //@ slice_elem_within_limits(val_storage(leaf), node_capacity(), self.idx);
        //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<V>>>(std::slice::raw_mut_array_storage(slots));
        //@ close exists::<std::slice::mut_elem_access<std::mem::MaybeUninit<V>>>(std::slice::raw_mut_elem(slots));
        //@ close exists::<std::mem::assume_init_mut_mode<V>>(std::mem::assume_init_mut_raw(v));
        // ignore-tidy-undocumented-unsafe
        unsafe { leaf.vals.get_unchecked_mut(self.idx).assume_init_mut() }
    }

    pub(super) fn into_kv_mut(self) -> (&'a mut K, &'a mut V) /*@
        req [?fl]((*self.node.node.as_ptr()).len |-> ?len) &*& len <= node_capacity() &*& self.idx < len &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).keys) == true &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).vals) == true &*&
            std::slice::valid_span(key_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(val_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*&
            nth(self.idx, kslots).inner() == some(?kv_k) &*&
            nth(self.idx, vslots).inner() == some(?kv_v);
    @*//*@
        ens [fl]((*self.node.node.as_ptr()).len |-> len) &*&
            key_storage(self.node.node.as_ptr())[..self.idx] |-> take(self.idx, kslots) &*&
            (key_storage(self.node.node.as_ptr()) + self.idx + 1)[..(node_capacity() - self.idx - 1)] |-> drop(self.idx + 1, kslots) &*&
            val_storage(self.node.node.as_ptr())[..self.idx] |-> take(self.idx, vslots) &*&
            (val_storage(self.node.node.as_ptr()) + self.idx + 1)[..(node_capacity() - self.idx - 1)] |-> drop(self.idx + 1, vslots) &*&
            result.0 == (key_storage(self.node.node.as_ptr()) + self.idx) as *K &*& *result.0 |-> kv_k &*&
            result.1 == (val_storage(self.node.node.as_ptr()) + self.idx) as *V &*& *result.1 |-> kv_v;
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        //@ let dbg = begin_debug_cursor_len(&self.node);
        debug_assert!(self.idx < self.node.len());//~allow_dead_code
        //@ end_debug_cursor_len(&self.node, dbg);
        let leaf = self.node.into_leaf_mut();
        //@ slice_elem_within_limits(key_storage(leaf), node_capacity(), self.idx);
        //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<K>>>(std::slice::raw_mut_array_storage(kslots));
        //@ close exists::<std::slice::mut_elem_access<std::mem::MaybeUninit<K>>>(std::slice::raw_mut_elem(kslots));
        //@ close exists::<std::mem::assume_init_mut_mode<K>>(std::mem::assume_init_mut_raw(kv_k));
        // ignore-tidy-undocumented-unsafe
        let k = unsafe { leaf.keys.get_unchecked_mut(self.idx).assume_init_mut() };
        //@ slice_elem_within_limits(val_storage(leaf), node_capacity(), self.idx);
        //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<V>>>(std::slice::raw_mut_array_storage(vslots));
        //@ close exists::<std::slice::mut_elem_access<std::mem::MaybeUninit<V>>>(std::slice::raw_mut_elem(vslots));
        //@ close exists::<std::mem::assume_init_mut_mode<V>>(std::mem::assume_init_mut_raw(kv_v));
        // ignore-tidy-undocumented-unsafe
        let v = unsafe { leaf.vals.get_unchecked_mut(self.idx).assume_init_mut() };
        (k, v)
    }
}

impl<'a, K, V, NodeType> Handle<NodeRef<marker::ValMut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn into_kv_valmut(self) -> (&'a K, &'a mut V) /*@
        req thread_token(?t) &*& type_interp::<K>() &*& [?q]lifetime_token('a) &*& self.idx < node_capacity() &*&
            std::slice::valid_span(key_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(val_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            ref_precreated_token(key_storage(self.node.node.as_ptr()) + self.idx, ?key_tag) &*&
            [?f]ref_initialized(key_tag) &*& [_]frac_borrow('a, ref_initialized_(key_tag)) &*&
            [_](<K>.share)('a, t, ref_origin(key_tag as *K)) &*&
            ref_precreated_token(ref_origin(key_tag as *K), ?key_ref) &*& ref_init_perm(key_ref, ref_origin(key_tag as *K)) &*&
            std::slice::valid_span(key_tag as *K, 1) == true &*&
            std::slice::valid_span((val_storage(self.node.node.as_ptr()) + self.idx) as *V, 1) == true &*&
            full_borrow('a, (<V>.full_borrow_content)(t, (val_storage(self.node.node.as_ptr()) + self.idx) as *V));
    @*//*@
        ens thread_token(t) &*& type_interp::<K>() &*& [q]lifetime_token('a) &*& [f]ref_initialized(key_tag) &*&
            result.0 == key_ref &*& [_](<K>.share)('a, t, result.0) &*& [_]frac_borrow('a, ref_initialized_(result.0)) &*&
            (result.1 as pointer).address == ((val_storage(self.node.node.as_ptr()) + self.idx) as pointer).address &*&
            full_borrow('a, (<V>.full_borrow_content)(t, result.1));
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        // ignore-tidy-undocumented-unsafe
        unsafe { self.node.into_key_val_mut_at(self.idx) }
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn kv_mut(&mut self) -> (&mut K, &mut V) /*@
        req (*self).node |-> ?cursor &*& (*self).idx |-> ?idx &*&
            pointer_within_limits(&(*self).node) == true &*&
            [?fl]((*cursor.node.as_ptr()).len |-> ?len) &*& len <= node_capacity() &*& idx < len &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).keys) == true &*&
            pointer_within_limits(&(*cursor.node.as_ptr()).vals) == true &*&
            std::slice::valid_span(key_storage(cursor.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(val_storage(cursor.node.as_ptr()), node_capacity()) == true &*&
            key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
            val_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?vslots &*&
            nth(idx, kslots).inner() == some(?k) &*&
            nth(idx, vslots).inner() == some(?v);
    @*//*@
        ens (*self).node |-> cursor &*& (*self).idx |-> idx &*&
            [fl]((*cursor.node.as_ptr()).len |-> len) &*&
            key_storage(cursor.node.as_ptr())[..idx] |-> take(idx, kslots) &*&
            (key_storage(cursor.node.as_ptr()) + idx + 1)[..(node_capacity() - idx - 1)] |-> drop(idx + 1, kslots) &*&
            val_storage(cursor.node.as_ptr())[..idx] |-> take(idx, vslots) &*&
            (val_storage(cursor.node.as_ptr()) + idx + 1)[..(node_capacity() - idx - 1)] |-> drop(idx + 1, vslots) &*&
            result.0 == (key_storage(cursor.node.as_ptr()) + idx) as *K &*& *result.0 |-> k &*&
            result.1 == (val_storage(cursor.node.as_ptr()) + idx) as *V &*& *result.1 |-> v;
    @*//*@ on_unwind_ens false; @*/{
        //@ let dbg = begin_debug_cursor_len(&(*self).node);
        debug_assert!(self.idx < self.node.len());//~allow_dead_code
        //@ end_debug_cursor_len(&(*self).node, dbg);
        // We cannot call separate key and value methods, because calling the second one
        // invalidates the reference returned by the first.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let leaf = self.node.as_leaf_mut();
            //@ slice_elem_within_limits(key_storage(leaf), node_capacity(), idx);
            //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<K>>>(std::slice::raw_mut_array_storage(kslots));
            //@ close exists::<std::slice::mut_elem_access<std::mem::MaybeUninit<K>>>(std::slice::raw_mut_elem(kslots));
            //@ close exists::<std::mem::assume_init_mut_mode<K>>(std::mem::assume_init_mut_raw(k));
            let key = leaf.keys.get_unchecked_mut(self.idx).assume_init_mut();
            //@ slice_elem_within_limits(val_storage(leaf), node_capacity(), idx);
            //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<V>>>(std::slice::raw_mut_array_storage(vslots));
            //@ close exists::<std::slice::mut_elem_access<std::mem::MaybeUninit<V>>>(std::slice::raw_mut_elem(vslots));
            //@ close exists::<std::mem::assume_init_mut_mode<V>>(std::mem::assume_init_mut_raw(v));
            let val = leaf.vals.get_unchecked_mut(self.idx).assume_init_mut();
            (key, val)
        }
    }

    /// Replaces the key and value that the KV handle refers to.
    pub(super) fn replace_kv(&mut self, k: K, v: V) -> (K, V) /*@ req (*self).node |-> ?cursor &*& (*self).idx |-> ?idx &*& pointer_within_limits(&(*self).node) == true &*& [?fl]((*cursor.node.as_ptr()).len |-> ?len) &*& len <= node_capacity() &*& idx < len &*& pointer_within_limits(&(*cursor.node.as_ptr()).keys) == true &*& pointer_within_limits(&(*cursor.node.as_ptr()).vals) == true &*& std::slice::valid_span(key_storage(cursor.node.as_ptr()), node_capacity()) == true &*& std::slice::valid_span(val_storage(cursor.node.as_ptr()), node_capacity()) == true &*& key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?kslots &*& val_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?vslots &*& nth(idx, kslots).inner() == some(?old_k) &*& nth(idx, vslots).inner() == some(?old_v); @*//*@ ens (*self).node |-> cursor &*& (*self).idx |-> idx &*& [fl]((*cursor.node.as_ptr()).len |-> len) &*& key_storage(cursor.node.as_ptr())[..idx] |-> take(idx, kslots) &*& *((key_storage(cursor.node.as_ptr()) + idx) as *K) |-> k &*& (key_storage(cursor.node.as_ptr()) + idx + 1)[..(node_capacity() - idx - 1)] |-> drop(idx + 1, kslots) &*& val_storage(cursor.node.as_ptr())[..idx] |-> take(idx, vslots) &*& *((val_storage(cursor.node.as_ptr()) + idx) as *V) |-> v &*& (val_storage(cursor.node.as_ptr()) + idx + 1)[..(node_capacity() - idx - 1)] |-> drop(idx + 1, vslots) &*& result.0 == old_k &*& result.1 == old_v; @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
        let (key, val) = self.kv_mut();
        (mem::replace(key, k), mem::replace(val, v))//~allow_dead_code
    }//~allow_dead_code
}

impl<K, V, NodeType> Handle<NodeRef<marker::Dying, K, V, NodeType>, marker::KV> {
    /// Extracts the key and value that the KV handle refers to.
    /// # Safety
    /// The node that the handle refers to must not yet have been deallocated.
    pub(super) unsafe fn into_key_val(mut self) -> (K, V) /*@ req [?fl]((*self.node.node.as_ptr()).len |-> ?len) &*& len <= node_capacity() &*& self.idx < len &*& pointer_within_limits(&(*self.node.node.as_ptr()).keys) == true &*& pointer_within_limits(&(*self.node.node.as_ptr()).vals) == true &*& std::slice::valid_span(key_storage(self.node.node.as_ptr()), node_capacity()) == true &*& std::slice::valid_span(val_storage(self.node.node.as_ptr()), node_capacity()) == true &*& key_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*& val_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*& nth(self.idx, kslots).inner() == some(?k) &*& nth(self.idx, vslots).inner() == some(?v); @*//*@ ens [fl]((*self.node.node.as_ptr()).len |-> len) &*& key_storage(self.node.node.as_ptr())[..node_capacity()] |-> kslots &*& val_storage(self.node.node.as_ptr())[..node_capacity()] |-> vslots &*& result.0 == k &*& result.1 == v; @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
        //@ open_points_to(&self);
        //@ let dbg = begin_debug_cursor_len(&self.node);
        debug_assert!(self.idx < self.node.len());//~allow_dead_code
        //@ end_debug_cursor_len(&self.node, dbg);
        let leaf = self.node.as_leaf_dying();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ let ktag = precreate_ref(key_storage(leaf) + self.idx);
            //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<K>>>(std::slice::raw_mut_array_storage(kslots));
            //@ close exists::<std::slice::mut_elem_access<std::mem::MaybeUninit<K>>>(std::slice::raw_mut_elem_shared(kslots, ktag));
            let key = leaf.keys.get_unchecked_mut(self.idx).assume_init_read();
            //@ end_ref_readonly(ktag);
            //@ merge_fractions points_to(key_storage(leaf) + self.idx, _);
            //@ drop_n_plus_one(self.idx, kslots);
            //@ close array(key_storage(leaf) + self.idx, node_capacity() - self.idx, drop(self.idx, kslots));
            //@ array_join(key_storage(leaf));
            //@ append_take_drop_n(kslots, self.idx);
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            //@ let vtag = precreate_ref(val_storage(leaf) + self.idx);
            //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<V>>>(std::slice::raw_mut_array_storage(vslots));
            //@ close exists::<std::slice::mut_elem_access<std::mem::MaybeUninit<V>>>(std::slice::raw_mut_elem_shared(vslots, vtag));
            let val = leaf.vals.get_unchecked_mut(self.idx).assume_init_read();
            //@ end_ref_readonly(vtag);
            //@ merge_fractions points_to(val_storage(leaf) + self.idx, _);
            //@ drop_n_plus_one(self.idx, vslots);
            //@ close array(val_storage(leaf) + self.idx, node_capacity() - self.idx, drop(self.idx, vslots));
            //@ array_join(val_storage(leaf));
            //@ append_take_drop_n(vslots, self.idx);
            (key, val)//~allow_dead_code
        }//~allow_dead_code
    }//~allow_dead_code

    /// Drops the key and value that the KV handle refers to.
    /// # Safety
    /// The node that the handle refers to must not yet have been deallocated.
    #[inline]
    pub(super) unsafe fn drop_key_val(mut self) /*@
        req thread_token(currentThread) &*&
            [?fl]((*self.node.node.as_ptr()).len |-> ?len) &*&
            len <= node_capacity() &*& self.idx < len &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).keys) == true &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).vals) == true &*&
            std::slice::valid_span(key_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(val_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*&
            nth(self.idx, kslots).inner() == some(?k) &*& <K>.own(currentThread, k) &*&
            nth(self.idx, vslots).inner() == some(?v) &*& <V>.own(currentThread, v);
    @*//*@
        ens thread_token(currentThread) &*&
            [fl]((*self.node.node.as_ptr()).len |-> len) &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> slot_update(self.idx, std::mem::MaybeUninit::uninit(), kslots) &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> slot_update(self.idx, std::mem::MaybeUninit::uninit(), vslots);
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            [fl]((*self.node.node.as_ptr()).len |-> len) &*&
            key_storage(self.node.node.as_ptr())[..self.idx] |-> take(self.idx, kslots) &*&
            *(key_storage(self.node.node.as_ptr()) + self.idx) |-> std::mem::MaybeUninit::uninit() &*&
            (key_storage(self.node.node.as_ptr()) + self.idx + 1)[..(node_capacity() - self.idx - 1)] |-> drop(self.idx + 1, kslots) &*&
            val_storage(self.node.node.as_ptr())[..self.idx] |-> take(self.idx, vslots) &*&
            *(val_storage(self.node.node.as_ptr()) + self.idx) |-> std::mem::MaybeUninit::uninit() &*&
            (val_storage(self.node.node.as_ptr()) + self.idx + 1)[..(node_capacity() - self.idx - 1)] |-> drop(self.idx + 1, vslots);
    @*/{
        // Run the destructor of the value even if the destructor of the key panics.
        struct Dropper<'a, T>(&'a mut MaybeUninit<T>);
        impl<T> Drop for Dropper<'_, T> {
            #[inline]
            fn drop(&mut self) /*@
                req thread_token(currentThread) &*& (*self).0 |-> ?slot &*&
                    *slot |-> ?m &*& m.inner() == some(?val) &*& <T>.own(currentThread, val);
            @*//*@
                ens thread_token(currentThread) &*& (*self).0 |-> slot &*&
                    *slot |-> std::mem::MaybeUninit::uninit();
            @*//*@
                on_unwind_ens thread_token(currentThread) &*& (*self).0 |-> slot &*&
                    *slot |-> std::mem::MaybeUninit::uninit();
            @*/{
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.0.assume_init_drop();
                }
            }
        }

        //@ open_points_to(&self);
        //@ let dbg = begin_debug_cursor_len(&self.node);
        debug_assert!(self.idx < self.node.len());//~allow_dead_code
        //@ end_debug_cursor_len(&self.node, dbg);
        let leaf = self.node.as_leaf_dying();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<K>>>(std::slice::raw_mut_array_storage(kslots));
            //@ close exists::<std::slice::mut_elem_access<std::mem::MaybeUninit<K>>>(std::slice::raw_mut_elem(kslots));
            let key = leaf.keys.get_unchecked_mut(self.idx);
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<V>>>(std::slice::raw_mut_array_storage(vslots));
            //@ close exists::<std::slice::mut_elem_access<std::mem::MaybeUninit<V>>>(std::slice::raw_mut_elem(vslots));
            let val = leaf.vals.get_unchecked_mut(self.idx);
            let _guard = Dropper(val);
            key.assume_init_drop();
            // dropping the guard will drop the value
        }
        //@ array_join_single(key_storage(leaf), node_capacity(), self.idx, std::mem::MaybeUninit::uninit(), kslots);
        //@ array_join_single(val_storage(leaf), node_capacity(), self.idx, std::mem::MaybeUninit::uninit(), vslots);
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, marker::KV> {
    /// Helps implementations of `split` for a particular `NodeType`,
    /// by taking care of leaf data.
    #[requires(verify::can_split_leaf_data(&self.node, self.idx, new_node))]
    #[ensures(|_| {
        self.node.len() == old(self.idx)
            && usize::from(new_node.len) == old(self.node.len() - self.idx - 1)
    })]
    #[cfg_attr(kani, kani::modifies(
        unsafe { &raw mut (*NodeRef::as_leaf_ptr(&self.node)).len },
        &raw mut new_node.len,
        &raw mut new_node.keys,
        &raw mut new_node.vals,
    ))]
    fn split_leaf_data(&mut self, new_node: &mut LeafNode<K, V>) -> (K, V) /*@ req *self |-> ?h &*& (*h.node.node.as_ptr()).len |-> ?len0 &*& h.idx < len0 &*& len0 <= node_capacity() &*& pointer_within_limits(&(*h.node.node.as_ptr()).len) == true &*& pointer_within_limits(&(*h.node.node.as_ptr()).keys) == true &*& pointer_within_limits(&(*h.node.node.as_ptr()).vals) == true &*& std::slice::valid_span(key_storage(h.node.node.as_ptr()), node_capacity()) == true &*& std::slice::valid_span(val_storage(h.node.node.as_ptr()), node_capacity()) == true &*& (key_storage(h.node.node.as_ptr()) as pointer).address != 0 &*& (val_storage(h.node.node.as_ptr()) as pointer).address != 0 &*& key_storage(h.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*& val_storage(h.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*& nth(h.idx, kslots).inner() == some(?rk) &*& nth(h.idx, vslots).inner() == some(?rv) &*& *new_node |-> ?nleaf; @*//*@ ens *self |-> h &*& result.0 == rk &*& result.1 == rv &*& (*h.node.node.as_ptr()).len |-> h.idx as u16 &*& key_storage(h.node.node.as_ptr())[..node_capacity()] |-> kslots &*& val_storage(h.node.node.as_ptr())[..node_capacity()] |-> vslots &*& *new_node |-> ?nleaf1 &*& nleaf1.parent == nleaf.parent &*& nleaf1.parent_idx == nleaf.parent_idx &*& nleaf1.len == (len0 - h.idx - 1) as u16 &*& take(len0 - h.idx - 1, Array_elems(nleaf1.keys)) == take(len0 - h.idx - 1, drop(h.idx + 1, kslots)) &*& take(len0 - h.idx - 1, Array_elems(nleaf1.vals)) == take(len0 - h.idx - 1, drop(h.idx + 1, vslots)); @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
        //@ open_points_to(self);
        //@ open LeafNode_len(new_node, _);
        //@ open LeafNode_keys(new_node, _);
        //@ open LeafNode_vals(new_node, _);
        //@ assert (*new_node).keys |-> ?nk &*& (*new_node).vals |-> ?nv;
        //@ let lp = h.node.node.as_ptr();
        //@ std::slice::points_to_array_valid_span(&(*new_node).keys);
        //@ std::slice::points_to_array_valid_span(&(*new_node).vals);
        //@ let dbg = begin_debug_cursor_len(&(*self).node);
        debug_assert!(self.idx < self.node.len());//~allow_dead_code
        //@ end_debug_cursor_len(&(*self).node, dbg);
        //@ let p_len = begin_local_cursor_len(&(*self).node);
        let old_len = self.node.len();
        //@ end_local_cursor_len(&(*self).node, fst(p_len), snd(p_len));
        let new_len = old_len - self.idx - 1;
        new_node.len = new_len as u16;
        //@ array_inv::<std::mem::MaybeUninit<K>>();
        //@ array_inv::<std::mem::MaybeUninit<V>>();
        //@ let k_tag = precreate_ref(key_storage(lp) + h.idx);
        //@ let v_tag = precreate_ref(val_storage(lp) + h.idx);
        //@ std::slice::slice_index_usize_shared(key_storage(lp), node_capacity(), h.idx, k_tag);
        //@ std::slice::slice_index_usize_shared(val_storage(lp), node_capacity(), h.idx, v_tag);
        //@ slice_elem_within_limits(key_storage(lp), node_capacity(), h.idx);
        //@ slice_elem_within_limits(val_storage(lp), node_capacity(), h.idx);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let k = self.node.key_area_mut(self.idx).assume_init_read();
            //@ end_ref_readonly(k_tag);
            //@ merge_fractions points_to(key_storage(lp) + h.idx, _);
            //@ array_join_single(key_storage(lp), node_capacity(), h.idx, nth(h.idx, kslots), kslots);
            //@ slot_update_noop(h.idx, kslots);
            let v = self.node.val_area_mut(self.idx).assume_init_read();
            //@ end_ref_readonly(v_tag);
            //@ merge_fractions points_to(val_storage(lp) + h.idx, _);
            //@ array_join_single(val_storage(lp), node_capacity(), h.idx, nth(h.idx, vslots), vslots);
            //@ slot_update_noop(h.idx, vslots);

            //@ slice_subslice_span(key_storage(lp), node_capacity(), h.idx + 1, old_len);
            //@ valid_span_prefix(key_storage(new_node), node_capacity(), new_len);
            //@ prove_subslice_array_disjoint(key_storage(lp), node_capacity(), h.idx + 1, old_len, &(*new_node).keys);
            //@ std::slice::slice_index_range(key_storage(lp), node_capacity(), std::ops::Range::<usize> { start: h.idx + 1, end: old_len });
            //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<K>>>(std::slice::points_to_mut_array_storage(Array_elems(nk)));
            move_to_slice(
                self.node.key_area_mut(self.idx + 1..old_len),
                &mut new_node.keys[..new_len],
            );
            //@ array_join_subslice(key_storage(lp), node_capacity(), h.idx + 1, old_len, take(new_len, drop(h.idx + 1, kslots)), kslots);
            //@ append_take_drop_n(drop(h.idx + 1, kslots), new_len);
            //@ drop_shift(h.idx + 1, new_len, kslots);
            //@ append_take_drop_n(kslots, h.idx + 1);
            //@ array_join_exact(key_storage(new_node), new_len, node_capacity() - new_len);
            //@ array_to_Array(&(*new_node).keys);
            //@ length_take(new_len, drop(h.idx + 1, kslots));
            //@ length_drop(h.idx + 1, kslots);
            //@ take_append_l(new_len, take(new_len, drop(h.idx + 1, kslots)), drop(new_len, Array_elems(nk)));
            //@ take_length(take(new_len, drop(h.idx + 1, kslots)));
            //@ slice_subslice_span(val_storage(lp), node_capacity(), h.idx + 1, old_len);
            //@ valid_span_prefix(val_storage(new_node), node_capacity(), new_len);
            //@ prove_subslice_array_disjoint(val_storage(lp), node_capacity(), h.idx + 1, old_len, &(*new_node).vals);
            //@ std::slice::slice_index_range(val_storage(lp), node_capacity(), std::ops::Range::<usize> { start: h.idx + 1, end: old_len });
            //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<V>>>(std::slice::points_to_mut_array_storage(Array_elems(nv)));
            move_to_slice(
                self.node.val_area_mut(self.idx + 1..old_len),
                &mut new_node.vals[..new_len],
            );
            //@ array_join_subslice(val_storage(lp), node_capacity(), h.idx + 1, old_len, take(new_len, drop(h.idx + 1, vslots)), vslots);
            //@ append_take_drop_n(drop(h.idx + 1, vslots), new_len);
            //@ drop_shift(h.idx + 1, new_len, vslots);
            //@ append_take_drop_n(vslots, h.idx + 1);
            //@ array_join_exact(val_storage(new_node), new_len, node_capacity() - new_len);
            //@ array_to_Array(&(*new_node).vals);
            //@ length_take(new_len, drop(h.idx + 1, vslots));
            //@ length_drop(h.idx + 1, vslots);
            //@ take_append_l(new_len, take(new_len, drop(h.idx + 1, vslots)), drop(new_len, Array_elems(nv)));
            //@ take_length(take(new_len, drop(h.idx + 1, vslots)));

            *self.node.len_mut() = self.idx as u16;
            //@ close LeafNode_len(new_node, _);
            //@ close LeafNode_keys(new_node, _);
            //@ close LeafNode_vals(new_node, _);
            //@ close_points_to(self);
            (k, v)//~allow_dead_code
        }//~allow_dead_code
    }//~allow_dead_code
}

impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::KV> {
    /// Splits the underlying node into three parts:
    ///
    /// - The node is truncated to only contain the key-value pairs to the left of
    ///   this handle.
    /// - The key and value pointed to by this handle are extracted.
    /// - All the key-value pairs to the right of this handle are put into a newly
    ///   allocated node.
    pub(super) fn split<A: AllocatorClone>(//~allow_dead_code
        mut self,
        alloc: A,
    ) -> SplitResult<'a, K, V, marker::Leaf> /*@
        req thread_token(currentThread) &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            self.node.node.as_ptr() as usize != 0 &*&
            (*self.node.node.as_ptr()).len |-> ?len0 &*&
            self.idx < len0 &*& len0 <= node_capacity() &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).len) == true &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).keys) == true &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).vals) == true &*&
            std::slice::valid_span(key_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(val_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            (key_storage(self.node.node.as_ptr()) as pointer).address != 0 &*&
            (val_storage(self.node.node.as_ptr()) as pointer).address != 0 &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*&
            nth(self.idx, kslots).inner() == some(?rk) &*&
            nth(self.idx, vslots).inner() == some(?rv) &*&
            <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv);
    @*//*@
        ens thread_token(currentThread) &*&
            result.left == self.node &*&
            result.kv.0 == rk &*& result.kv.1 == rv &*&
            <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv) &*&
            (*self.node.node.as_ptr()).len |-> self.idx as u16 &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> kslots &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> vslots &*&
            result.right.height == 0 &*&
            NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, result.right) &*&
            std::alloc::node_allocation(id, result.right.node.as_ptr(), ?rleaf) &*&
            rleaf.parent == std::option::Option::None &*&
            rleaf.len == (len0 - self.idx - 1) as u16 &*&
            take(len0 - self.idx - 1, Array_elems(rleaf.keys)) == take(len0 - self.idx - 1, drop(self.idx + 1, kslots)) &*&
            take(len0 - self.idx - 1, Array_elems(rleaf.vals)) == take(len0 - self.idx - 1, drop(self.idx + 1, vslots));
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> kslots &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> vslots &*&
            (*self.node.node.as_ptr()).len |-> ?u_len &*&
            if u_len == len0 {
                <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv)
            } else {
                u_len == self.idx as u16 &*&
                leaf_alloc_tag(true) &*&
                std::alloc::node_allocation::<LeafNode<K, V>>(id, ?rp, ?rleaf) &*&
                NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, _)
            };
    @*/{
        //@ std::alloc::Allocator_inv::<A>();
        let mut new_node = LeafNode::new(alloc);
        //@ assert [?q_fn]lifetime_token(?k_fn);
        //@ lifetime_inclusion_trans(k_fn, lft_of_type::<A>(), id.lft);
        //@ let q_alloc = lifetime_token_trade(k_fn, q_fn, id.lft);
        //@ close exists::<std::boxed::box_as_mut_ptr_mode<LeafNode<K, V>, A>>(std::boxed::box_as_mut_ptr_deref(&new_node));

        let kv = self.split_leaf_data(&mut new_node);
        //@ assert std::boxed::Box_minus_contents_in(_, _, _, &new_node, id, ?np);
        //@ close_points_to_at_lft(np);
        //@ lifetime_token_trade_back(q_alloc, id.lft);
        //@ std::boxed::Box_unseparate_contents(&mut new_node);
        //@ close_tuple_2_own(currentThread, kv.0, kv.1);
        //@ close leaf_alloc_tag(false);

        let right = NodeRef::from_new_leaf(new_node);
        //@ open_tuple_2_own(currentThread, kv.0, kv.1);
        //@ open_points_to(&self);
        SplitResult { left: self.node, kv, right }//~allow_dead_code
    }//~allow_dead_code

    /// Removes the key-value pair pointed to by this handle and returns it, along with the edge
    /// that the key-value pair collapsed into.
    pub(super) fn remove(//~allow_dead_code
        mut self,
    ) -> ((K, V), Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::Edge>) /*@
        req (*self.node.node.as_ptr()).len |-> ?len0 &*&
            0 < len0 &*& len0 <= node_capacity() &*& self.idx < len0 &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).len) == true &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).keys) == true &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).vals) == true &*&
            std::slice::valid_span(key_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(val_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            (key_storage(self.node.node.as_ptr()) as pointer).address != 0 &*&
            (val_storage(self.node.node.as_ptr()) as pointer).address != 0 &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*&
            nth(self.idx, kslots).inner() == some(?rk) &*&
            nth(self.idx, vslots).inner() == some(?rv);
    @*//*@
        ens (*self.node.node.as_ptr()).len |-> (len0 - 1) as u16 &*&
            (result.0).0 == rk &*& (result.0).1 == rv &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> append(append(take(self.idx, take(len0, kslots)), append(drop(self.idx + 1, take(len0, kslots)), drop(len0 - 1, take(len0, kslots)))), drop(len0, kslots)) &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> append(append(take(self.idx, take(len0, vslots)), append(drop(self.idx + 1, take(len0, vslots)), drop(len0 - 1, take(len0, vslots)))), drop(len0, vslots)) &*&
            result.1.node == self.node &*& result.1.idx == self.idx;
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        //@ let lp = self.node.node.as_ptr();
        //@ let p_len = begin_local_cursor_len(&self.node);
        let old_len = self.node.len();
        //@ end_local_cursor_len(&self.node, fst(p_len), snd(p_len));
        //@ array_inv::<std::mem::MaybeUninit<K>>();
        //@ array_inv::<std::mem::MaybeUninit<V>>();
        //@ valid_span_prefix(key_storage(lp), node_capacity(), old_len);
        //@ valid_span_prefix(val_storage(lp), node_capacity(), old_len);
        //@ std::slice::slice_index_range_to(key_storage(lp), node_capacity(), std::ops::RangeTo::<usize> { end: old_len });
        //@ std::slice::slice_index_range_to(val_storage(lp), node_capacity(), std::ops::RangeTo::<usize> { end: old_len });
        //@ nth_take(self.idx, old_len, kslots);
        //@ nth_take(self.idx, old_len, vslots);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let k = slice_remove(self.node.key_area_mut(..old_len), self.idx);
            //@ array_join_subslice(key_storage(lp), node_capacity(), 0, old_len, append(take(self.idx, take(old_len, kslots)), append(drop(self.idx + 1, take(old_len, kslots)), drop(old_len - 1, take(old_len, kslots)))), kslots);
            let v = slice_remove(self.node.val_area_mut(..old_len), self.idx);
            //@ array_join_subslice(val_storage(lp), node_capacity(), 0, old_len, append(take(self.idx, take(old_len, vslots)), append(drop(self.idx + 1, take(old_len, vslots)), drop(old_len - 1, take(old_len, vslots)))), vslots);
            *self.node.len_mut() = (old_len - 1) as u16;
            ((k, v), self.left_edge())//~allow_dead_code
        }//~allow_dead_code
    }
}

impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::KV> {
    /// Splits the underlying node into three parts:
    ///
    /// - The node is truncated to only contain the edges and key-value pairs to the
    ///   left of this handle.
    /// - The key and value pointed to by this handle are extracted.
    /// - All the edges and key-value pairs to the right of this handle are put into
    ///   a newly allocated node.
    pub(super) fn split<A: AllocatorClone>(//~allow_dead_code
        mut self,
        alloc: A,
    ) -> SplitResult<'a, K, V, marker::Internal> /*@
        req thread_token(currentThread) &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            self.node.node.as_ptr() as usize != 0 &*&
            0 < self.node.height &*& self.node.height <= usize::MAX &*&
            (*self.node.node.as_ptr()).len |-> ?len0 &*&
            self.idx < len0 &*& len0 <= node_capacity() &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).len) == true &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).keys) == true &*&
            pointer_within_limits(&(*self.node.node.as_ptr()).vals) == true &*&
            pointer_within_limits(&(*(self.node.node.as_ptr() as *InternalNode<K, V>)).edges) == true &*&
            std::slice::valid_span(key_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(val_storage(self.node.node.as_ptr()), node_capacity()) == true &*&
            std::slice::valid_span(edge_storage(self.node.node.as_ptr() as *InternalNode<K, V>), node_capacity() + 1) == true &*&
            (key_storage(self.node.node.as_ptr()) as pointer).address != 0 &*&
            (val_storage(self.node.node.as_ptr()) as pointer).address != 0 &*&
            (edge_storage(self.node.node.as_ptr() as *InternalNode<K, V>) as pointer).address != 0 &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*&
            edge_storage(self.node.node.as_ptr() as *InternalNode<K, V>)[..node_capacity() + 1] |-> ?eslots &*&
            nth(self.idx, kslots).inner() == some(?rk) &*&
            nth(self.idx, vslots).inner() == some(?rv) &*&
            <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv) &*&
            children_parent_fields(0 as *InternalNode<K, V>, len0, eslots, std::iter::range_list(self.idx + 1, len0 + 1), false);
    @*//*@
        ens thread_token(currentThread) &*&
            result.left == self.node &*&
            result.kv.0 == rk &*& result.kv.1 == rv &*&
            <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv) &*&
            (*self.node.node.as_ptr()).len |-> self.idx as u16 &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> kslots &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> vslots &*&
            edge_storage(self.node.node.as_ptr() as *InternalNode<K, V>)[..node_capacity() + 1] |-> eslots &*&
            result.right.height == self.node.height &*&
            NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, result.right) &*&
            std::alloc::node_allocation(id, result.right.node.as_ptr() as *InternalNode<K, V>, ?rint) &*&
            rint.data.parent == std::option::Option::None &*&
            rint.data.len == (len0 - self.idx - 1) as u16 &*&
            take(len0 - self.idx - 1, Array_elems(rint.data.keys)) == take(len0 - self.idx - 1, drop(self.idx + 1, kslots)) &*&
            take(len0 - self.idx - 1, Array_elems(rint.data.vals)) == take(len0 - self.idx - 1, drop(self.idx + 1, vslots)) &*&
            take(len0 - self.idx, Array_elems(rint.edges)) == take(len0 - self.idx, drop(self.idx + 1, eslots)) &*&
            children_parent_fields(result.right.node.as_ptr() as *InternalNode<K, V>, len0 - self.idx - 1, Array_elems(rint.edges), std::iter::range_list(0, len0 - self.idx), true);
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            key_storage(self.node.node.as_ptr())[..node_capacity()] |-> kslots &*&
            val_storage(self.node.node.as_ptr())[..node_capacity()] |-> vslots &*&
            edge_storage(self.node.node.as_ptr() as *InternalNode<K, V>)[..node_capacity() + 1] |-> eslots &*&
            (*self.node.node.as_ptr()).len |-> ?u_len &*&
            if u_len == len0 {
                <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv) &*&
                children_parent_fields(0 as *InternalNode<K, V>, len0, eslots, std::iter::range_list(self.idx + 1, len0 + 1), false)
            } else {
                u_len == self.idx as u16 &*&
                std::alloc::node_allocation::<InternalNode<K, V>>(id, ?rp, ?rint) &*&
                NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, _) &*&
                children_parent_fields(rp, len0 - self.idx - 1, Array_elems(rint.edges), std::iter::range_list(0, len0 - self.idx), true)
            };
    @*/{
        //@ open_points_to(&self);
        //@ let lp = self.node.node.as_ptr();
        //@ let ip = lp as *InternalNode<K, V>;
        //@ let p_len = begin_local_cursor_len(&self.node);
        let old_len = self.node.len();
        //@ end_local_cursor_len(&self.node, fst(p_len), snd(p_len));
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ std::alloc::Allocator_inv::<A>();
            let mut new_node = InternalNode::new(alloc);
            //@ assert [?q_fn]lifetime_token(?k_fn);
            //@ lifetime_inclusion_trans(k_fn, lft_of_type::<A>(), id.lft);
            //@ let q_alloc = lifetime_token_trade(k_fn, q_fn, id.lft);
            //@ let np = std::boxed::Box_separate_contents(&mut new_node);
            //@ open_points_to_at_lft(np, q_alloc);
            //@ points_to_limits(np);
            //@ open InternalNode_data(np, _);
            //@ open InternalNode_edges(np, _);
            //@ points_to_limits(&(*np).data);
            //@ points_to_limits(&(*np).edges);
            //@ close_points_to(&self);
            //@ close exists::<std::boxed::box_as_mut_ptr_mode<InternalNode<K, V>, A>>(std::boxed::box_as_mut_ptr_separated);
            let kv = self.split_leaf_data(&mut new_node.data);
            //@ open_points_to(&self);
            //@ open LeafNode_len(&(*np).data, _);
            //@ close exists::<std::boxed::box_as_mut_ptr_mode<InternalNode<K, V>, A>>(std::boxed::box_as_mut_ptr_separated);
            let new_len = usize::from(new_node.data.len);
            //@ std::slice::points_to_array_valid_span(&(*np).edges);
            //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>();
            //@ slice_subslice_span(edge_storage(ip), node_capacity() + 1, self.idx + 1, old_len + 1);
            //@ valid_span_prefix(edge_storage(np), node_capacity() + 1, new_len + 1);
            //@ prove_subslice_array_disjoint(edge_storage(ip), node_capacity() + 1, self.idx + 1, old_len + 1, &(*np).edges);
            //@ std::slice::slice_index_range(edge_storage(ip), node_capacity() + 1, std::ops::Range::<usize> { start: self.idx + 1, end: old_len + 1 });
            //@ assert (*np).edges |-> ?ne;
            //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>>(std::slice::points_to_mut_array_storage(Array_elems(ne)));
            //@ close exists::<std::boxed::box_as_mut_ptr_mode<InternalNode<K, V>, A>>(std::boxed::box_as_mut_ptr_separated);
            move_to_slice(
                self.node.edge_area_mut(self.idx + 1..old_len + 1),
                &mut new_node.edges[..new_len + 1],
            );
            //@ array_join_subslice(edge_storage(ip), node_capacity() + 1, self.idx + 1, old_len + 1, take(new_len + 1, drop(self.idx + 1, eslots)), eslots);
            //@ append_take_drop_n(drop(self.idx + 1, eslots), new_len + 1);
            //@ drop_shift(self.idx + 1, new_len + 1, eslots);
            //@ append_take_drop_n(eslots, self.idx + 1);
            //@ array_join_exact(edge_storage(np), new_len + 1, node_capacity() - new_len);
            //@ array_to_Array(&(*np).edges);
            //@ assert (*np).edges |-> ?ne1;
            //@ length_take(new_len + 1, drop(self.idx + 1, eslots));
            //@ length_drop(self.idx + 1, eslots);
            //@ take_append_l(new_len + 1, take(new_len + 1, drop(self.idx + 1, eslots)), drop(new_len + 1, Array_elems(ne)));
            //@ take_length(take(new_len + 1, drop(self.idx + 1, eslots)));
            //@ children_parent_fields_move_prefix(old_len, new_len, self.idx + 1, eslots, Array_elems(ne1), 0, new_len + 1);
            //@ close LeafNode_len(&(*np).data, _);
            //@ close InternalNode_data(np, _);
            //@ close InternalNode_edges(np, _);
            //@ close_points_to_at_lft(np);
            //@ lifetime_token_trade_back(q_alloc, id.lft);
            //@ std::boxed::Box_unseparate_contents(&mut new_node);

            // SAFETY: self is `marker::Internal`, so `self.node.height` is positive
            //@ std::num::nonzero_usize_is_zero(self.node.height);
            let height = NonZero::new_unchecked(self.node.height);
            //@ close_tuple_2_own(currentThread, kv.0, kv.1);
            let right = NodeRef::from_new_internal(new_node, height);
            //@ open_tuple_2_own(currentThread, kv.0, kv.1);

            SplitResult { left: self.node, kv, right }//~allow_dead_code
        }//~allow_dead_code
    }//~allow_dead_code
}

/// Represents a session for evaluating and performing a balancing operation
/// around an internal key-value pair.
pub(super) struct BalancingContext<'a, K, V> {
    parent: Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::KV>,
    left_child: NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
    right_child: NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
}

impl<'a, K, V> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::KV> {
    pub(super) fn consider_for_balancing(self) -> BalancingContext<'a, K, V> /*@
        req self.node.height > 0 &*&
            [?gl]((*self.node.node.as_ptr()).len |-> ?len) &*& len <= node_capacity() &*&
            0 <= self.idx &*& self.idx < len &*&
            [?fe](*(&(*(self.node.node.as_ptr() as *InternalNode<K, V>)).edges) |-> ?edges) &*&
            nth(self.idx, Array_elems(edges)).inner() == some(?left_ptr) &*&
            nth(self.idx + 1, Array_elems(edges)).inner() == some(?right_ptr);
    @*//*@
        ens [gl]((*self.node.node.as_ptr()).len |-> len) &*&
            [fe](*(&(*(self.node.node.as_ptr() as *InternalNode<K, V>)).edges) |-> edges) &*&
            result.parent == self &*&
            result.left_child.node == left_ptr &*& result.left_child.height == self.node.height - 1 &*&
            result.right_child.node == right_ptr &*& result.right_child.height == self.node.height - 1;
    @*//*@ on_unwind_ens false; @*/{
        // ignore-tidy-undocumented-unsafe
        //@ close exists::<std::ptr::read_mode<Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::KV>>>(std::ptr::read_raw);
        let self1 = unsafe { ptr::read(&self) };
        // ignore-tidy-undocumented-unsafe
        //@ close exists::<std::ptr::read_mode<Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::KV>>>(std::ptr::read_raw);
        let self2 = unsafe { ptr::read(&self) };
        //@ open_points_to(&self);
        //@ open_points_to(&self.node);
        BalancingContext {
            parent: self,
            left_child: self1.left_edge().descend(),
            right_child: self2.right_edge().descend(),
        }
    }
}

impl<'a, K, V> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> {
    /// Chooses a balancing context involving the node as a child, thus between
    /// the KV immediately to the left or to the right in the parent node.
    /// Returns an `Err` if there is no parent.
    /// Panics if the parent is empty.
    ///
    /// Prefers the left side, to be optimal if the given node is somehow
    /// underfull, meaning here only that it has fewer elements than its left
    /// sibling and than its right sibling, if they exist. In that case,
    /// merging with the left sibling is faster, since we only need to move
    /// the node's N elements, instead of shifting them to the right and moving
    /// more than N elements in front. Stealing from the left sibling is also
    /// typically faster, since we only need to shift the node's N elements to
    /// the right, instead of shifting at least N of the sibling's elements to
    /// the left.
    pub(super) fn choose_parent_kv(self) -> Result<LeftOrRight<BalancingContext<'a, K, V>>, Self> /*@
        req thread_token(currentThread) &*&
            0 <= self.height &*& self.height < usize::MAX &*&
            [?fp]((*self.node.as_ptr()).parent |-> ?parent_opt) &*&
            [?fi]((*self.node.as_ptr()).parent_idx |-> ?pidx) &*&
            choose_parent_info::<K, V>(parent_opt, pidx, ?gl, ?plen, ?fe, ?edges);
    @*//*@
        ens thread_token(currentThread) &*&
            [fp]((*self.node.as_ptr()).parent |-> parent_opt) &*&
            [fi]((*self.node.as_ptr()).parent_idx |-> pidx) &*&
            match parent_opt {
                Option::None =>
                    result == std::result::Result::Err(self) &*&
                    NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, self),
                Option::Some(p_nn) =>
                    pidx.inner() == some(?idx_u16) &*&
                    [gl]((*(p_nn.as_ptr() as *LeafNode<K, V>)).len |-> plen) &*&
                    [fe](*(&(*p_nn.as_ptr()).edges) |-> edges) &*&
                    plen > 0 &*&
                    if idx_u16 > 0 {
                        match result {
                            Result::Ok(lr) => match lr {
                                LeftOrRight::Left(ctx) =>
                                    ctx.parent.node.node == std::ptr::NonNull::new(p_nn.as_ptr() as *LeafNode<K, V>) &*&
                                    ctx.parent.node.height == self.height + 1 &*&
                                    ctx.parent.idx == (idx_u16 as usize) - 1 &*&
                                    nth((idx_u16 as usize) - 1, Array_elems(edges)).inner() == some(ctx.left_child.node) &*&
                                    ctx.left_child.height == self.height &*&
                                    ctx.right_child == self,
                                LeftOrRight::Right(r_unused) => false
                            },
                            Result::Err(e_unused) => false
                        }
                    } else {
                        match result {
                            Result::Ok(lr) => match lr {
                                LeftOrRight::Right(ctx) =>
                                    ctx.parent.node.node == std::ptr::NonNull::new(p_nn.as_ptr() as *LeafNode<K, V>) &*&
                                    ctx.parent.node.height == self.height + 1 &*&
                                    ctx.parent.idx == 0 &*&
                                    ctx.left_child == self &*&
                                    nth(1, Array_elems(edges)).inner() == some(ctx.right_child.node) &*&
                                    ctx.right_child.height == self.height,
                                LeftOrRight::Left(l_unused) => false
                            },
                            Result::Err(e_unused2) => false
                        }
                    }
            };
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            [fp]((*self.node.as_ptr()).parent |-> parent_opt) &*&
            [fi]((*self.node.as_ptr()).parent_idx |-> pidx) &*&
            match parent_opt {
                Option::None => false,
                Option::Some(p_nn) =>
                    [gl]((*(p_nn.as_ptr() as *LeafNode<K, V>)).len |-> plen) &*&
                    [fe](*(&(*p_nn.as_ptr()).edges) |-> edges) &*&
                    plen == 0
            };
    @*/{
        //@ open choose_parent_info::<K, V>(parent_opt, pidx, gl, plen, fe, edges);
        //@ let s_tag = precreate_ref(&self);
        //@ init_ref_readonly(s_tag, 1/2);
        //@ close exists::<std::ptr::read_mode<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>>(std::ptr::read_temp_ref(&self));
        // ignore-tidy-undocumented-unsafe
        match unsafe { ptr::read(&self) }.ascend() {
            Ok(parent_edge) => match parent_edge.left_kv() {
                Ok(left_parent_kv) => Ok(LeftOrRight::Left(BalancingContext {
                    // ignore-tidy-undocumented-unsafe
                    parent: unsafe { /*@ { merge_fractions points_to(&self, _); open_points_to(&self); close [1/2]Handle_node(&left_parent_kv, _); close exists::<std::ptr::read_mode<Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::KV>>>(std::ptr::read_raw); } @*/ptr::read(&left_parent_kv) },
                    left_child: left_parent_kv.left_edge().descend(),
                    right_child: self,
                })),
                Err(parent_edge) => match parent_edge.right_kv() {
                    Ok(right_parent_kv) => Ok(LeftOrRight::Right(BalancingContext {
                        // ignore-tidy-undocumented-unsafe
                        parent: unsafe { /*@ { merge_fractions points_to(&self, _); open_points_to(&self); close [1/2]Handle_node(&right_parent_kv, _); close exists::<std::ptr::read_mode<Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::KV>>>(std::ptr::read_raw); } @*/ptr::read(&right_parent_kv) },
                        left_child: self,
                        right_child: right_parent_kv.right_edge().descend(),
                    })),
                    Err(_) => unreachable!("empty internal node"),
                },
            },
            Err(root) => Err(root),
        }
    }
}

impl<'a, K, V> BalancingContext<'a, K, V> {
    pub(super) fn left_child_len(&self) -> usize /*@
        req [?f]((*self).left_child |-> ?lc) &*&
            pointer_within_limits(&(*self).left_child) == true &*&
            [?g]((*lc.node.as_ptr()).len |-> ?llen) &*&
            [_]frac_borrow(?k, ref_initialized_(&(*self).left_child)) &*&
            [?q]lifetime_token(k);
    @*//*@
        ens [f]((*self).left_child |-> lc) &*&
            [g]((*lc.node.as_ptr()).len |-> llen) &*&
            [q]lifetime_token(k) &*& result == llen;
    @*//*@ on_unwind_ens false; @*/{
        self.left_child.len()
    }

    pub(super) fn right_child_len(&self) -> usize /*@
        req [?f]((*self).right_child |-> ?rc) &*&
            pointer_within_limits(&(*self).right_child) == true &*&
            [?g]((*rc.node.as_ptr()).len |-> ?rlen) &*&
            [_]frac_borrow(?k, ref_initialized_(&(*self).right_child)) &*&
            [?q]lifetime_token(k);
    @*//*@
        ens [f]((*self).right_child |-> rc) &*&
            [g]((*rc.node.as_ptr()).len |-> rlen) &*&
            [q]lifetime_token(k) &*& result == rlen;
    @*//*@ on_unwind_ens false; @*/{
        self.right_child.len()
    }

    pub(super) fn into_left_child(self) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> /*@
        req true;
    @*//*@
        ens result == self.left_child;
    @*//*@ on_unwind_ens false; @*/{
        self.left_child
    }

    pub(super) fn into_right_child(self) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> /*@
        req true;
    @*//*@
        ens result == self.right_child;
    @*//*@ on_unwind_ens false; @*/{
        self.right_child
    }

    /// Returns whether merging is possible, i.e., whether there is enough room
    /// in a node to combine the central KV with both adjacent child nodes.
    pub(super) fn can_merge(&self) -> bool /*@
        req [?fl]((*self).left_child |-> ?lc) &*&
            pointer_within_limits(&(*self).left_child) == true &*&
            [?gl]((*lc.node.as_ptr()).len |-> ?llen) &*&
            [_]frac_borrow(?kl, ref_initialized_(&(*self).left_child)) &*&
            [?ql]lifetime_token(kl) &*&
            [?fr]((*self).right_child |-> ?rc) &*&
            pointer_within_limits(&(*self).right_child) == true &*&
            [?gr]((*rc.node.as_ptr()).len |-> ?rlen) &*&
            [_]frac_borrow(?kr, ref_initialized_(&(*self).right_child)) &*&
            [?qr]lifetime_token(kr);
    @*//*@
        ens [fl]((*self).left_child |-> lc) &*&
            [gl]((*lc.node.as_ptr()).len |-> llen) &*&
            [ql]lifetime_token(kl) &*&
            [fr]((*self).right_child |-> rc) &*&
            [gr]((*rc.node.as_ptr()).len |-> rlen) &*&
            [qr]lifetime_token(kr) &*&
            result == ((llen as usize) + 1 + (rlen as usize) <= node_capacity());
    @*//*@ on_unwind_ens false; @*/{
        self.left_child.len() + 1 + self.right_child.len() <= CAPACITY
    }
}

impl<'a, K: 'a, V: 'a> BalancingContext<'a, K, V> {
    /// Performs a merge and lets a closure decide what to return.
    fn do_merge<
        F: FnOnce(
            NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
            NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
        ) -> R,
        R,
        A: Allocator,
    >(
        self,
        result: F,
        alloc: A,
    ) -> R /*@
        req thread_token(currentThread) &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            self.parent.node.height > 0 &*&
            self.left_child.height == self.parent.node.height - 1 &*&
            self.right_child.height == self.parent.node.height - 1 &*&
            internal_node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), ?old_plen, _, _, ?pe0) &*&
            0 <= self.parent.idx &*& self.parent.idx < old_plen &*&
            nth(self.parent.idx + 1, pe0).inner() == some(?r_edge_nn) &*&
            children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(0, self.parent.idx + 1), true) &*&
            children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(self.parent.idx + 2, old_plen + 1), true) &*&
            node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, ?old_llen) &*&
            merge_right_alloc::<K, V>(currentThread, id, self.right_child.node.as_ptr(), self.right_child.height, ?rlen) &*&
            std::ops::fn_once_spec::<F, (NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>), R>(
                currentThread, result, ?pre_f, ?post_f, ?unwind_f, ?drop_f, _) &*&
            pre_f(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> {
                0: self.parent.node, 1: self.left_child });
    @*//*@
        ens |ret| thread_token(currentThread) &*&
            old_llen + 1 + rlen <= node_capacity() &*&
            node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), self.parent.node.height, old_plen - 1) &*&
            node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen + 1 + rlen) &*&
            std::ops::fn_once_outcome::<R>(post_f, unwind_f, some(ret));
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            if old_llen + 1 + rlen > node_capacity() {
                internal_node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), old_plen, _, _, pe0) &*&
                children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(0, self.parent.idx + 1), true) &*&
                children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(self.parent.idx + 2, old_plen + 1), true) &*&
                node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen) &*&
                merge_right_alloc::<K, V>(currentThread, id, self.right_child.node.as_ptr(), self.right_child.height, rlen) &*&
                pre_f(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> {
                    0: self.parent.node, 1: self.left_child }) &*&
                drop_f()
            } else {
                node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), self.parent.node.height, old_plen - 1) &*&
                node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen + 1 + rlen) &*&
                exists::<bool>(?in_dealloc) &*&
                if in_dealloc {
                    pre_f(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> {
                        0: self.parent.node, 1: self.left_child }) &*&
                    drop_f()
                } else {
                    std::ops::fn_once_outcome::<R>(post_f, unwind_f, _)
                }
            };
    @*/{
        //@ let p_lp = self.parent.node.node.as_ptr();
        //@ let p_int = p_lp as *InternalNode<K, V>;
        //@ let l_lp = self.left_child.node.as_ptr();
        //@ let r_nn = self.right_child.node;
        //@ let r_lp = r_nn.as_ptr();
        //@ let p_height = self.parent.node.height;
        //@ let c_height = self.left_child.height;
        //@ open internal_node_valid::<K, V>(currentThread, p_lp, old_plen, _, _, pe0);
        //@ open leaf_data_valid::<K, V>(currentThread, p_lp, old_plen, ?pk0, ?pv0);
        //@ open_node_valid_leaf::<K, V>(currentThread, l_lp, c_height, old_llen);
        //@ open leaf_data_valid::<K, V>(currentThread, l_lp, old_llen, ?lk0, ?lv0);
        //@ std::alloc::Allocator_inv::<A>();
        //@ assert [?q_fn]lifetime_token(?k_fn);
        //@ lifetime_inclusion_trans(k_fn, lft_of_type::<A>(), id.lft);
        //@ let q_alloc = lifetime_token_trade(k_fn, q_fn, id.lft);
        //@ open merge_right_alloc::<K, V>(currentThread, id, r_lp, c_height, rlen);
        /*@ {
            if c_height == 0 {
                open std::alloc::node_allocation::<LeafNode<K, V>>(id, r_lp, _);
                open_points_to_at_lft(r_lp, q_alloc);
                open LeafNode_len(r_lp, _);
                open LeafNode_keys(r_lp, _);
                open LeafNode_vals(r_lp, _);
            } else {
                let r_int = r_lp as *InternalNode<K, V>;
                open std::alloc::node_allocation::<InternalNode<K, V>>(id, r_int, _);
                open_points_to_at_lft(r_int, q_alloc);
                open InternalNode_data(r_int, _);
                open InternalNode_edges(r_int, _);
                open LeafNode_len(&(*r_int).data, _);
                open LeafNode_keys(&(*r_int).data, _);
                open LeafNode_vals(&(*r_int).data, _);
            }
        } @*/
        let Handle { node: mut parent_node, idx: parent_idx, _marker } = self.parent;
        //@ let pp = begin_local_cursor_len(&parent_node);
        let old_parent_len = parent_node.len();
        //@ end_local_cursor_len(&parent_node, fst(pp), snd(pp));
        let mut left_node = self.left_child;
        //@ let pl = begin_local_cursor_len(&left_node);
        let old_left_len = left_node.len();
        //@ end_local_cursor_len(&left_node, fst(pl), snd(pl));
        let mut right_node = self.right_child;
        //@ let pr = begin_local_cursor_len(&right_node);
        let right_len = right_node.len();
        //@ end_local_cursor_len(&right_node, fst(pr), snd(pr));
        let new_left_len = old_left_len + 1 + right_len;

        /*@ {
            if new_left_len > node_capacity() {
                close leaf_data_valid::<K, V>(currentThread, p_lp, old_plen, pk0, pv0);
                close internal_node_valid::<K, V>(currentThread, p_lp, old_plen, pk0, pv0, pe0);
                close leaf_data_valid::<K, V>(currentThread, l_lp, old_llen, lk0, lv0);
                close_node_valid_leaf::<K, V>(currentThread, l_lp, c_height, old_llen);
                if c_height == 0 {
                    close LeafNode_len(r_lp, _);
                    close LeafNode_keys(r_lp, _);
                    close LeafNode_vals(r_lp, _);
                    close_points_to_at_lft(r_lp);
                    close std::alloc::node_allocation::<LeafNode<K, V>>(id, r_lp, _);
                } else {
                    let r_int = r_lp as *InternalNode<K, V>;
                    close LeafNode_len(&(*r_int).data, _);
                    close LeafNode_keys(&(*r_int).data, _);
                    close LeafNode_vals(&(*r_int).data, _);
                    close InternalNode_data(r_int, _);
                    close InternalNode_edges(r_int, _);
                    close_points_to_at_lft(r_int);
                    close std::alloc::node_allocation::<InternalNode<K, V>>(id, r_int, _);
                }
                close merge_right_alloc::<K, V>(currentThread, id, r_lp, c_height, rlen);
                lifetime_token_trade_back(q_alloc, id.lft);
            }
        } @*/
        assert!(new_left_len <= CAPACITY);

        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ std::ptr::NonNull_Sized_as_ptr(self.right_child.node);
            //@ points_to_limits(&(*r_lp).len);
            //@ points_to_limits(&(*r_lp).keys);
            //@ points_to_limits(&(*r_lp).vals);
            //@ std::slice::points_to_array_valid_span(&(*r_lp).keys);
            //@ std::slice::points_to_array_valid_span(&(*r_lp).vals);
            //@ Array_to_array(&(*r_lp).keys);
            //@ Array_to_array(&(*r_lp).vals);
            //@ assert key_storage(r_lp)[..node_capacity()] |-> ?rk0;
            //@ assert val_storage(r_lp)[..node_capacity()] |-> ?rv0;
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            *left_node.len_mut() = new_left_len as u16;

            //@ foreach_after_remove_own::<K>(currentThread, old_parent_len, parent_idx, pk0);
            //@ std::slice::slice_index_range_to(key_storage(p_lp), node_capacity(), std::ops::RangeTo::<usize> { end: old_parent_len });
            //@ slice_subslice_span(key_storage(p_lp), node_capacity(), 0, old_parent_len);
            let parent_key = slice_remove(parent_node.key_area_mut(..old_parent_len), parent_idx);
            //@ join_after_remove_own::<K>(currentThread, key_storage(p_lp), node_capacity(), old_parent_len, parent_idx, pk0);
            //@ assert key_storage(p_lp)[..node_capacity()] |-> ?pk1;
            //@ std::slice::slice_index_usize(key_storage(l_lp), node_capacity(), old_left_len);
            left_node.key_area_mut(old_left_len).write(parent_key);
            //@ join_after_write_end_own::<K>(currentThread, key_storage(l_lp), node_capacity(), old_left_len, parent_key, lk0);
            //@ assert key_storage(l_lp)[..node_capacity()] |-> ?lk1;
            //@ prove_subslice_subslice_disjoint(key_storage(r_lp), node_capacity(), 0, right_len, key_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len);
            //@ std::slice::slice_index_range_to(key_storage(r_lp), node_capacity(), std::ops::RangeTo::<usize> { end: right_len });
            //@ std::slice::slice_index_range(key_storage(l_lp), node_capacity(), std::ops::Range::<usize> { start: old_left_len + 1, end: new_left_len });
            //@ slice_subslice_span(key_storage(r_lp), node_capacity(), 0, right_len);
            //@ slice_subslice_span(key_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len);
            move_to_slice(
                right_node.key_area_mut(..right_len),
                left_node.key_area_mut(old_left_len + 1..new_left_len),
            );
            //@ join_after_src_move(key_storage(r_lp), node_capacity(), 0, right_len, rk0);
            //@ join_after_overwrite_append_own::<K>(currentThread, key_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len, take(right_len, rk0), lk1);
            //@ assert key_storage(l_lp)[..node_capacity()] |-> ?lk2;

            //@ foreach_after_remove_own::<V>(currentThread, old_parent_len, parent_idx, pv0);
            //@ std::slice::slice_index_range_to(val_storage(p_lp), node_capacity(), std::ops::RangeTo::<usize> { end: old_parent_len });
            //@ slice_subslice_span(val_storage(p_lp), node_capacity(), 0, old_parent_len);
            let parent_val = slice_remove(parent_node.val_area_mut(..old_parent_len), parent_idx);
            //@ join_after_remove_own::<V>(currentThread, val_storage(p_lp), node_capacity(), old_parent_len, parent_idx, pv0);
            //@ assert val_storage(p_lp)[..node_capacity()] |-> ?pv1;
            //@ std::slice::slice_index_usize(val_storage(l_lp), node_capacity(), old_left_len);
            left_node.val_area_mut(old_left_len).write(parent_val);
            //@ join_after_write_end_own::<V>(currentThread, val_storage(l_lp), node_capacity(), old_left_len, parent_val, lv0);
            //@ assert val_storage(l_lp)[..node_capacity()] |-> ?lv1;
            //@ prove_subslice_subslice_disjoint(val_storage(r_lp), node_capacity(), 0, right_len, val_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len);
            //@ std::slice::slice_index_range_to(val_storage(r_lp), node_capacity(), std::ops::RangeTo::<usize> { end: right_len });
            //@ std::slice::slice_index_range(val_storage(l_lp), node_capacity(), std::ops::Range::<usize> { start: old_left_len + 1, end: new_left_len });
            //@ slice_subslice_span(val_storage(r_lp), node_capacity(), 0, right_len);
            //@ slice_subslice_span(val_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len);
            move_to_slice(
                right_node.val_area_mut(..right_len),
                left_node.val_area_mut(old_left_len + 1..new_left_len),
            );
            //@ join_after_src_move(val_storage(r_lp), node_capacity(), 0, right_len, rv0);
            //@ join_after_overwrite_append_own::<V>(currentThread, val_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len, take(right_len, rv0), lv1);
            //@ assert val_storage(l_lp)[..node_capacity()] |-> ?lv2;

            //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>();
            //@ std::slice::slice_index_range_to(edge_storage(p_int), node_capacity() + 1, std::ops::RangeTo::<usize> { end: old_parent_len + 1 });
            //@ slice_subslice_span(edge_storage(p_int), node_capacity() + 1, 0, old_parent_len + 1);
            //@ nth_take(parent_idx + 1, old_parent_len + 1, pe0);
            slice_remove(parent_node.edge_area_mut(..old_parent_len + 1), parent_idx + 1);
            //@ join_after_remove_edges(edge_storage(p_int), node_capacity() + 1, old_parent_len + 1, parent_idx + 1, pe0);
            //@ assert edge_storage(p_int)[..node_capacity() + 1] |-> ?pe1;
            //@ children_parent_fields_forget(p_int, old_parent_len, pe0, std::iter::range_list(parent_idx + 2, old_parent_len + 1));
            //@ children_parent_fields_reindex(old_parent_len, old_parent_len, parent_idx + 2, parent_idx + 1, pe0, pe1, old_parent_len - parent_idx - 1);
            //@ array_to_Array(&(*p_int).edges);
            //@ std::ops::range_no_drop_unwind();
            //@ std::iter::range_to_iter_remaining(currentThread, std::ops::Range::<usize> { start: parent_idx + 1, end: old_parent_len });
            parent_node.correct_childrens_parent_links(parent_idx + 1..old_parent_len);
            //@ Array_to_array(&(*p_int).edges);
            //@ children_parent_fields_weaken_len(p_int, old_parent_len, old_parent_len - 1, pe1, parent_idx + 1, old_parent_len, true);
            //@ children_parent_fields_preserve(p_int, old_parent_len, old_parent_len - 1, pe0, pe1, 0, parent_idx + 1, true);
            //@ children_parent_fields_join_range(p_int, old_parent_len - 1, pe1, 0, parent_idx + 1, old_parent_len, true);
            *parent_node.len_mut() -= 1;
            //@ close leaf_data_valid::<K, V>(currentThread, p_lp, old_parent_len - 1, pk1, pv1);
            //@ close internal_node_valid::<K, V>(currentThread, p_lp, old_parent_len - 1, pk1, pv1, pe1);
            //@ close node_valid::<K, V>(currentThread, p_lp, p_height, old_parent_len - 1);

            if parent_node.height > 1 {
                //@ open node_internal_rest::<K, V>(currentThread, l_lp, c_height, old_llen);
                //@ let l_int = l_lp as *InternalNode<K, V>;
                //@ let r_int = r_lp as *InternalNode<K, V>;
                //@ points_to_limits(&(*r_int).edges);
                //@ std::slice::points_to_array_valid_span(&(*r_int).edges);
                //@ Array_to_array(&(*r_int).edges);
                //@ assert edge_storage(l_int)[..node_capacity() + 1] |-> ?le0;
                //@ assert edge_storage(r_int)[..node_capacity() + 1] |-> ?re0;
                //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>();
                //@ let outer_left_ptr = &left_node;
                //@ open_points_to(outer_left_ptr);
                //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
                // SAFETY: the height of the nodes being merged is one below the height
                // of the node of this edge, thus above zero, so they are internal.
                let mut left_node = left_node.reborrow_mut().cast_to_internal_unchecked();
                //@ close_points_to(outer_left_ptr);
                let mut right_node = right_node.cast_to_internal_unchecked();
                //@ prove_subslice_subslice_disjoint(edge_storage(r_int), node_capacity() + 1, 0, right_len + 1, edge_storage(l_int), node_capacity() + 1, old_left_len + 1, new_left_len + 1);
                //@ std::slice::slice_index_range_to(edge_storage(r_int), node_capacity() + 1, std::ops::RangeTo::<usize> { end: right_len + 1 });
                //@ std::slice::slice_index_range(edge_storage(l_int), node_capacity() + 1, std::ops::Range::<usize> { start: old_left_len + 1, end: new_left_len + 1 });
                //@ slice_subslice_span(edge_storage(r_int), node_capacity() + 1, 0, right_len + 1);
                //@ slice_subslice_span(edge_storage(l_int), node_capacity() + 1, old_left_len + 1, new_left_len + 1);
                move_to_slice(
                    right_node.edge_area_mut(..right_len + 1),
                    left_node.edge_area_mut(old_left_len + 1..new_left_len + 1),
                );
                //@ join_after_src_move(edge_storage(r_int), node_capacity() + 1, 0, right_len + 1, re0);
                //@ join_after_overwrite_edges(edge_storage(l_int), node_capacity() + 1, old_left_len + 1, new_left_len + 1, take(right_len + 1, re0), le0);
                //@ assert edge_storage(l_int)[..node_capacity() + 1] |-> ?le1;
                //@ children_parent_fields_forget(r_int, right_len, re0, std::iter::range_list(0, right_len + 1));
                //@ children_parent_fields_reindex(right_len, new_left_len, 0, old_left_len + 1, re0, le1, right_len + 1);
                //@ children_parent_fields_preserve(l_int, old_left_len, new_left_len, le0, le1, 0, old_left_len + 1, true);
                //@ array_to_Array(&(*l_int).edges);
                //@ std::ops::range_no_drop_unwind();
                //@ std::iter::range_to_iter_remaining(currentThread, std::ops::Range::<usize> { start: old_left_len + 1, end: new_left_len + 1 });

                left_node.correct_childrens_parent_links(old_left_len + 1..new_left_len + 1);
                //@ Array_to_array(&(*l_int).edges);
                //@ children_parent_fields_join_range(l_int, new_left_len, le1, 0, old_left_len + 1, new_left_len + 1, true);
                //@ close leaf_data_valid::<K, V>(currentThread, l_lp, new_left_len, lk2, lv2);
                //@ close internal_node_valid::<K, V>(currentThread, l_lp, new_left_len, lk2, lv2, le1);
                //@ close node_valid::<K, V>(currentThread, l_lp, c_height, new_left_len);

                //@ array_to_Array(&(*r_lp).keys);
                //@ array_to_Array(&(*r_lp).vals);
                //@ array_to_Array(&(*r_int).edges);
                //@ close LeafNode_len(&(*r_int).data, _);
                //@ close LeafNode_keys(&(*r_int).data, _);
                //@ close LeafNode_vals(&(*r_int).data, _);
                //@ close InternalNode_data(r_int, _);
                //@ close InternalNode_edges(r_int, _);
                //@ close_points_to_at_lft(r_int);
                //@ open points_to_at_lft::<InternalNode<K, V>>(id.lft, r_int, _);
                //@ to_u8s__at_lft(r_int);
                //@ lifetime_token_trade_back(q_alloc, id.lft);
                //@ let alloc_ref_i = precreate_ref(&alloc);
                //@ std::alloc::init_ref_Allocator_for_deallocate::<A>(alloc_ref_i);
                //@ close exists::<std::alloc::deallocate_mode<A>>(std::alloc::deallocate_local_drop(&alloc, 1/2, id));
                //@ close exists::<bool>(true);
                //@ assert points_to::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>(?n_int_a, _) &*& points_to::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>(?n_int_b, _);
                //@ open_points_to(n_int_a);
                //@ open_points_to(n_int_b);
                alloc.deallocate(right_node.node.cast(), Layout::new::<InternalNode<K, V>>());
                //@ open exists::<bool>(_);
            } else {
                //@ open node_internal_rest::<K, V>(currentThread, l_lp, 0, old_llen);
                //@ close leaf_data_valid::<K, V>(currentThread, l_lp, new_left_len, lk2, lv2);
                //@ close node_valid::<K, V>(currentThread, l_lp, 0, new_left_len);
                //@ array_to_Array(&(*r_lp).keys);
                //@ array_to_Array(&(*r_lp).vals);
                //@ close LeafNode_len(r_lp, _);
                //@ close LeafNode_keys(r_lp, _);
                //@ close LeafNode_vals(r_lp, _);
                //@ close_points_to_at_lft(r_lp);
                //@ open points_to_at_lft::<LeafNode<K, V>>(id.lft, r_lp, _);
                //@ to_u8s__at_lft(r_lp);
                //@ lifetime_token_trade_back(q_alloc, id.lft);
                //@ let alloc_ref_l = precreate_ref(&alloc);
                //@ std::ptr::NonNull_Sized_as_ptr(self.right_child.node);
                //@ std::alloc::init_ref_Allocator_for_deallocate::<A>(alloc_ref_l);
                //@ close exists::<std::alloc::deallocate_mode<A>>(std::alloc::deallocate_local_drop(&alloc, 1/2, id));
                //@ close exists::<bool>(true);
                //@ open_points_to(&right_node);
                alloc.deallocate(right_node.node.cast(), Layout::new::<LeafNode<K, V>>());
                //@ open exists::<bool>(_);
            }
        }//~allow_dead_code
        //@ std::alloc::Allocator_to_own(alloc);
        //@ close exists::<bool>(false);
        result(parent_node, left_node)
    }

    /// Merges the parent's key-value pair and both adjacent child nodes into
    /// the left child node and returns the shrunk parent node.
    ///
    /// Panics unless we `.can_merge()`.
    pub(super) fn merge_tracking_parent<A: AllocatorClone>(
        self,
        alloc: A,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::Internal> /*@
        req thread_token(currentThread) &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            self.parent.node.height > 0 &*&
            self.left_child.height == self.parent.node.height - 1 &*&
            self.right_child.height == self.parent.node.height - 1 &*&
            internal_node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), ?old_plen, _, _, ?pe0) &*&
            0 <= self.parent.idx &*& self.parent.idx < old_plen &*&
            nth(self.parent.idx + 1, pe0).inner() == some(?r_edge_nn) &*&
            children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(0, self.parent.idx + 1), true) &*&
            children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(self.parent.idx + 2, old_plen + 1), true) &*&
            node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, ?old_llen) &*&
            merge_right_alloc::<K, V>(currentThread, id, self.right_child.node.as_ptr(), self.right_child.height, ?rlen);
    @*//*@
        ens thread_token(currentThread) &*&
            old_llen + 1 + rlen <= node_capacity() &*&
            node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), self.parent.node.height, old_plen - 1) &*&
            node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen + 1 + rlen) &*&
            std::ops::fn_once_outcome::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>(
                merge_parent_post::<'a, K, V>(currentThread, self.parent.node),
                merge_parent_unwind::<'a, K, V>(currentThread, self.parent.node),
                some(result));
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            if old_llen + 1 + rlen > node_capacity() {
                internal_node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), old_plen, _, _, pe0) &*&
                children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(0, self.parent.idx + 1), true) &*&
                children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(self.parent.idx + 2, old_plen + 1), true) &*&
                node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen) &*&
                merge_right_alloc::<K, V>(currentThread, id, self.right_child.node.as_ptr(), self.right_child.height, rlen) &*&
                merge_parent_pre::<'a, K, V>(currentThread, self.parent.node)(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: self.parent.node, 1: self.left_child }) &*&
                merge_parent_drop::<'a, K, V>(currentThread, self.parent.node)()
            } else {
                node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), self.parent.node.height, old_plen - 1) &*&
                node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen + 1 + rlen) &*&
                exists::<bool>(?in_dealloc) &*&
                if in_dealloc {
                    merge_parent_pre::<'a, K, V>(currentThread, self.parent.node)(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: self.parent.node, 1: self.left_child }) &*&
                    merge_parent_drop::<'a, K, V>(currentThread, self.parent.node)()
                } else {
                    std::ops::fn_once_outcome::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>(
                        merge_parent_post::<'a, K, V>(currentThread, self.parent.node),
                        merge_parent_unwind::<'a, K, V>(currentThread, self.parent.node),
                        _)
                }
            };
    @*/{
        //@ let p_target = self.parent.node;
        //@ close merge_parent_cap::<'a, K, V>(currentThread, p_target);
        //@ close merge_parent_pre::<'a, K, V>(currentThread, p_target)(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: self.parent.node, 1: self.left_child });
        self.do_merge(|parent, _child| /*@ fn_once_contract merge_parent_cap<'a, K, V>, merge_parent_pre<'a, K, V>, merge_parent_post<'a, K, V>, merge_parent_unwind<'a, K, V>, merge_parent_drop<'a, K, V>, merge_parent_drop_lem<'a, K, V>; @*//*@ req thread_token(currentThread); @*//*@ ens thread_token(currentThread) &*& result == parent; @*//*@ on_unwind_ens false; @*/parent, alloc)
    }//~allow_dead_code

    /// Merges the parent's key-value pair and both adjacent child nodes into
    /// the left child node and returns that child node.
    ///
    /// Panics unless we `.can_merge()`.
    pub(super) fn merge_tracking_child<A: AllocatorClone>(
        self,
        alloc: A,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> /*@
        req thread_token(currentThread) &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            self.parent.node.height > 0 &*&
            self.left_child.height == self.parent.node.height - 1 &*&
            self.right_child.height == self.parent.node.height - 1 &*&
            internal_node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), ?old_plen, _, _, ?pe0) &*&
            0 <= self.parent.idx &*& self.parent.idx < old_plen &*&
            nth(self.parent.idx + 1, pe0).inner() == some(?r_edge_nn) &*&
            children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(0, self.parent.idx + 1), true) &*&
            children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(self.parent.idx + 2, old_plen + 1), true) &*&
            node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, ?old_llen) &*&
            merge_right_alloc::<K, V>(currentThread, id, self.right_child.node.as_ptr(), self.right_child.height, ?rlen);
    @*//*@
        ens thread_token(currentThread) &*&
            old_llen + 1 + rlen <= node_capacity() &*&
            node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), self.parent.node.height, old_plen - 1) &*&
            node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen + 1 + rlen) &*&
            std::ops::fn_once_outcome::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(
                merge_child_post::<'a, K, V>(currentThread, self.left_child),
                merge_child_unwind::<'a, K, V>(currentThread, self.left_child),
                some(result));
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            if old_llen + 1 + rlen > node_capacity() {
                internal_node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), old_plen, _, _, pe0) &*&
                children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(0, self.parent.idx + 1), true) &*&
                children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(self.parent.idx + 2, old_plen + 1), true) &*&
                node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen) &*&
                merge_right_alloc::<K, V>(currentThread, id, self.right_child.node.as_ptr(), self.right_child.height, rlen) &*&
                merge_child_pre::<'a, K, V>(currentThread, self.left_child)(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: self.parent.node, 1: self.left_child }) &*&
                merge_child_drop::<'a, K, V>(currentThread, self.left_child)()
            } else {
                node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), self.parent.node.height, old_plen - 1) &*&
                node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen + 1 + rlen) &*&
                exists::<bool>(?in_dealloc) &*&
                if in_dealloc {
                    merge_child_pre::<'a, K, V>(currentThread, self.left_child)(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: self.parent.node, 1: self.left_child }) &*&
                    merge_child_drop::<'a, K, V>(currentThread, self.left_child)()
                } else {
                    std::ops::fn_once_outcome::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(
                        merge_child_post::<'a, K, V>(currentThread, self.left_child),
                        merge_child_unwind::<'a, K, V>(currentThread, self.left_child),
                        _)
                }
            };
    @*/{
        //@ let l_target = self.left_child;
        //@ close merge_child_cap::<'a, K, V>(currentThread, l_target);
        //@ close merge_child_pre::<'a, K, V>(currentThread, l_target)(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: self.parent.node, 1: self.left_child });
        self.do_merge(|_parent, child| /*@ fn_once_contract merge_child_cap<'a, K, V>, merge_child_pre<'a, K, V>, merge_child_post<'a, K, V>, merge_child_unwind<'a, K, V>, merge_child_drop<'a, K, V>, merge_child_drop_lem<'a, K, V>; @*//*@ req thread_token(currentThread); @*//*@ ens thread_token(currentThread) &*& result == child; @*//*@ on_unwind_ens false; @*/child, alloc)
    }//~allow_dead_code

    /// Merges the parent's key-value pair and both adjacent child nodes into
    /// the left child node and returns the edge handle in that child node
    /// where the tracked child edge ended up,
    ///
    /// Panics unless we `.can_merge()`.
    pub(super) fn merge_tracking_child_edge<A: AllocatorClone>(
        self,
        track_edge_idx: LeftOrRight<usize>,
        alloc: A,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge> /*@
        req thread_token(currentThread) &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            self.parent.node.height > 0 &*&
            self.left_child.height == self.parent.node.height - 1 &*&
            self.right_child.height == self.parent.node.height - 1 &*&
            internal_node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), ?old_plen, _, _, ?pe0) &*&
            0 <= self.parent.idx &*& self.parent.idx < old_plen &*&
            nth(self.parent.idx + 1, pe0).inner() == some(?r_edge_nn) &*&
            children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(0, self.parent.idx + 1), true) &*&
            children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(self.parent.idx + 2, old_plen + 1), true) &*&
            node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, ?old_llen) &*&
            merge_right_alloc::<K, V>(currentThread, id, self.right_child.node.as_ptr(), self.right_child.height, ?rlen) &*&
            match track_edge_idx {
                LeftOrRight::Left(idx) => 0 <= idx,
                LeftOrRight::Right(idx) => 0 <= idx
            };
    @*//*@
        ens thread_token(currentThread) &*&
            old_llen + 1 + rlen <= node_capacity() &*&
            result.node == self.left_child &*&
            (match track_edge_idx {
                LeftOrRight::Left(idx) => idx <= old_llen &*& result.idx == idx,
                LeftOrRight::Right(idx) => idx <= rlen &*& result.idx == old_llen + 1 + idx
            }) &*&
            node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), self.parent.node.height, old_plen - 1) &*&
            (*self.left_child.node.as_ptr()).len |-> (old_llen + 1 + rlen) as u16 &*&
            node_valid_minus_len::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen + 1 + rlen);
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            match track_edge_idx {
                LeftOrRight::Left(idx) =>
                    if idx > old_llen {
                        internal_node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), old_plen, _, _, pe0) &*&
                        children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(0, self.parent.idx + 1), true) &*&
                        children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(self.parent.idx + 2, old_plen + 1), true) &*&
                        node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen) &*&
                        merge_right_alloc::<K, V>(currentThread, id, self.right_child.node.as_ptr(), self.right_child.height, rlen)
                    } else if old_llen + 1 + rlen > node_capacity() {
                        internal_node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), old_plen, _, _, pe0) &*&
                        children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(0, self.parent.idx + 1), true) &*&
                        children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(self.parent.idx + 2, old_plen + 1), true) &*&
                        node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen) &*&
                        merge_right_alloc::<K, V>(currentThread, id, self.right_child.node.as_ptr(), self.right_child.height, rlen) &*&
                        merge_child_pre::<'a, K, V>(currentThread, self.left_child)(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: self.parent.node, 1: self.left_child }) &*&
                        merge_child_drop::<'a, K, V>(currentThread, self.left_child)()
                    } else {
                        node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), self.parent.node.height, old_plen - 1) &*&
                        node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen + 1 + rlen) &*&
                        exists::<bool>(?in_dealloc) &*&
                        if in_dealloc {
                            merge_child_pre::<'a, K, V>(currentThread, self.left_child)(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: self.parent.node, 1: self.left_child }) &*&
                            merge_child_drop::<'a, K, V>(currentThread, self.left_child)()
                        } else {
                            std::ops::fn_once_outcome::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(
                                merge_child_post::<'a, K, V>(currentThread, self.left_child),
                                merge_child_unwind::<'a, K, V>(currentThread, self.left_child),
                                _)
                        }
                    },
                LeftOrRight::Right(idx) =>
                    if idx > rlen {
                        internal_node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), old_plen, _, _, pe0) &*&
                        children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(0, self.parent.idx + 1), true) &*&
                        children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(self.parent.idx + 2, old_plen + 1), true) &*&
                        node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen) &*&
                        merge_right_alloc::<K, V>(currentThread, id, self.right_child.node.as_ptr(), self.right_child.height, rlen)
                    } else if old_llen + 1 + rlen > node_capacity() {
                        internal_node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), old_plen, _, _, pe0) &*&
                        children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(0, self.parent.idx + 1), true) &*&
                        children_parent_fields(self.parent.node.node.as_ptr() as *InternalNode<K, V>, old_plen, pe0, std::iter::range_list(self.parent.idx + 2, old_plen + 1), true) &*&
                        node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen) &*&
                        merge_right_alloc::<K, V>(currentThread, id, self.right_child.node.as_ptr(), self.right_child.height, rlen) &*&
                        merge_child_pre::<'a, K, V>(currentThread, self.left_child)(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: self.parent.node, 1: self.left_child }) &*&
                        merge_child_drop::<'a, K, V>(currentThread, self.left_child)()
                    } else {
                        node_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), self.parent.node.height, old_plen - 1) &*&
                        node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen + 1 + rlen) &*&
                        exists::<bool>(?in_dealloc) &*&
                        if in_dealloc {
                            merge_child_pre::<'a, K, V>(currentThread, self.left_child)(std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: self.parent.node, 1: self.left_child }) &*&
                            merge_child_drop::<'a, K, V>(currentThread, self.left_child)()
                        } else {
                            std::ops::fn_once_outcome::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(
                                merge_child_post::<'a, K, V>(currentThread, self.left_child),
                                merge_child_unwind::<'a, K, V>(currentThread, self.left_child),
                                _)
                        }
                    }
            };
    @*/{
        //@ open_points_to(&self);
        //@ let l_target = self.left_child;
        //@ let l_lp = l_target.node.as_ptr();
        //@ let r_lp = self.right_child.node.as_ptr();
        //@ let c_height = l_target.height;
        //@ open node_valid::<K, V>(currentThread, l_lp, c_height, old_llen);
        //@ if c_height != 0 { open internal_node_valid::<K, V>(currentThread, l_lp, old_llen, _, _, _); }
        //@ open leaf_data_valid::<K, V>(currentThread, l_lp, old_llen, ?lk_m, ?lv_m);
        //@ let pl = begin_local_cursor_len(&self.left_child);
        let old_left_len = self.left_child.len();
        //@ end_local_cursor_len(&self.left_child, fst(pl), snd(pl));
        //@ close leaf_data_valid::<K, V>(currentThread, l_lp, old_llen, lk_m, lv_m);
        //@ if c_height != 0 { close internal_node_valid::<K, V>(currentThread, l_lp, old_llen, lk_m, lv_m, _); }
        //@ close node_valid::<K, V>(currentThread, l_lp, c_height, old_llen);
        //@ std::alloc::Allocator_inv::<A>();
        //@ assert [?q_fn]lifetime_token(?k_fn);
        //@ lifetime_inclusion_trans(k_fn, lft_of_type::<A>(), id.lft);
        //@ let q_alloc = lifetime_token_trade(k_fn, q_fn, id.lft);
        //@ open merge_right_alloc::<K, V>(currentThread, id, r_lp, c_height, rlen);
        /*@ {
            if c_height == 0 {
                open std::alloc::node_allocation::<LeafNode<K, V>>(id, r_lp, _);
                open_points_to_at_lft(r_lp, q_alloc);
                open LeafNode_len(r_lp, _);
            } else {
                let r_int = r_lp as *InternalNode<K, V>;
                open std::alloc::node_allocation::<InternalNode<K, V>>(id, r_int, _);
                open_points_to_at_lft(r_int, q_alloc);
                open InternalNode_data(r_int, _);
                open LeafNode_len(&(*r_int).data, _);
            }
        } @*/
        //@ let pr = begin_local_cursor_len(&self.right_child);
        let right_len = self.right_child.len();
        //@ end_local_cursor_len(&self.right_child, fst(pr), snd(pr));
        /*@ {
            if c_height == 0 {
                close LeafNode_len(r_lp, _);
                close_points_to_at_lft(r_lp);
                close std::alloc::node_allocation::<LeafNode<K, V>>(id, r_lp, _);
            } else {
                let r_int = r_lp as *InternalNode<K, V>;
                close LeafNode_len(&(*r_int).data, _);
                close InternalNode_data(r_int, _);
                close_points_to_at_lft(r_int);
                close std::alloc::node_allocation::<InternalNode<K, V>>(id, r_int, _);
            }
            close merge_right_alloc::<K, V>(currentThread, id, r_lp, c_height, rlen);
            lifetime_token_trade_back(q_alloc, id.lft);
        } @*/
        assert!(match track_edge_idx {
            LeftOrRight::Left(idx) => idx <= old_left_len,
            LeftOrRight::Right(idx) => idx <= right_len,
        });
        let child = self.merge_tracking_child(alloc);
        //@ open std::ops::fn_once_outcome::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(_, _, some(child));
        //@ open merge_child_post::<'a, K, V>(currentThread, l_target)(child);
        let new_idx = match track_edge_idx {
            LeftOrRight::Left(idx) => idx,
            LeftOrRight::Right(idx) => old_left_len + 1 + idx,
        };
        //@ open_node_valid_len::<K, V>(currentThread, l_lp, c_height, old_llen + 1 + rlen);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(child, new_idx) }
    }

    /// Removes a key-value pair from the left child and places it in the key-value storage
    /// of the parent, while pushing the old parent key-value pair into the right child.
    /// Returns a handle to the edge in the right child corresponding to where the original
    /// edge specified by `track_right_edge_idx` ended up.
    pub(super) fn steal_left(
        mut self,
        track_right_edge_idx: usize,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge> /*@
        req thread_token(currentThread) &*&
            self.left_child.height == self.right_child.height &*&
            leaf_data_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), ?plen, _, _) &*&
            0 <= self.parent.idx &*& self.parent.idx < plen &*&
            node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, ?old_llen) &*&
            node_valid::<K, V>(currentThread, self.right_child.node.as_ptr(), self.right_child.height, ?old_rlen) &*&
            1 <= old_llen &*& old_rlen + 1 <= node_capacity() &*&
            0 <= track_right_edge_idx &*& track_right_edge_idx <= old_rlen;
    @*//*@
        ens thread_token(currentThread) &*&
            result.node == self.right_child &*& result.idx == 1 + track_right_edge_idx &*&
            leaf_data_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), plen, _, _) &*&
            node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen - 1) &*&
            (*self.right_child.node.as_ptr()).len |-> (old_rlen + 1) as u16 &*&
            node_valid_minus_len::<K, V>(currentThread, self.right_child.node.as_ptr(), self.right_child.height, old_rlen + 1);
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        //@ close_points_to(&self.parent.node);
        //@ close_points_to(&self.left_child);
        //@ close_points_to(&self.right_child);
        self.bulk_steal_left(1);
        //@ open_points_to(&self.right_child);
        //@ open_node_valid_len::<K, V>(currentThread, self.right_child.node.as_ptr(), self.right_child.height, old_rlen + 1);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.right_child, 1 + track_right_edge_idx) }
    }

    /// Removes a key-value pair from the right child and places it in the key-value storage
    /// of the parent, while pushing the old parent key-value pair onto the left child.
    /// Returns a handle to the edge in the left child specified by `track_left_edge_idx`,
    /// which didn't move.
    pub(super) fn steal_right(
        mut self,
        track_left_edge_idx: usize,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge> /*@
        req thread_token(currentThread) &*&
            self.left_child.height == self.right_child.height &*&
            leaf_data_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), ?plen, _, _) &*&
            0 <= self.parent.idx &*& self.parent.idx < plen &*&
            node_valid::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, ?old_llen) &*&
            node_valid::<K, V>(currentThread, self.right_child.node.as_ptr(), self.right_child.height, ?old_rlen) &*&
            1 <= old_rlen &*& old_llen + 1 <= node_capacity() &*&
            0 <= track_left_edge_idx &*& track_left_edge_idx <= old_llen + 1;
    @*//*@
        ens thread_token(currentThread) &*&
            result.node == self.left_child &*& result.idx == track_left_edge_idx &*&
            leaf_data_valid::<K, V>(currentThread, self.parent.node.node.as_ptr(), plen, _, _) &*&
            (*self.left_child.node.as_ptr()).len |-> (old_llen + 1) as u16 &*&
            node_valid_minus_len::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen + 1) &*&
            node_valid::<K, V>(currentThread, self.right_child.node.as_ptr(), self.right_child.height, old_rlen - 1);
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        //@ close_points_to(&self.parent.node);
        //@ close_points_to(&self.left_child);
        //@ close_points_to(&self.right_child);
        self.bulk_steal_right(1);
        //@ open_points_to(&self.left_child);
        //@ open_node_valid_len::<K, V>(currentThread, self.left_child.node.as_ptr(), self.left_child.height, old_llen + 1);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.left_child, track_left_edge_idx) }
    }

    /// This does stealing similar to `steal_left` but steals multiple elements at once.
    pub(super) fn bulk_steal_left(&mut self, count: usize) /*@ req thread_token(currentThread) &*& (*self).parent.node |-> ?p_node &*& (*self).parent.idx |-> ?p_idx &*& pointer_within_limits(&(*self).parent) == true &*& pointer_within_limits(&(*self).parent.node) == true &*& (*self).left_child |-> ?l_node &*& pointer_within_limits(&(*self).left_child) == true &*& (*self).right_child |-> ?r_node &*& pointer_within_limits(&(*self).right_child) == true &*& l_node.height == r_node.height &*& leaf_data_valid::<K, V>(currentThread, p_node.node.as_ptr(), ?plen, _, _) &*& 0 <= p_idx &*& p_idx < plen &*& node_valid::<K, V>(currentThread, l_node.node.as_ptr(), l_node.height, ?old_llen) &*& node_valid::<K, V>(currentThread, r_node.node.as_ptr(), r_node.height, ?old_rlen); @*//*@ ens thread_token(currentThread) &*& (*self).parent.node |-> p_node &*& (*self).parent.idx |-> p_idx &*& (*self).left_child |-> l_node &*& (*self).right_child |-> r_node &*& 0 < count &*& count <= old_llen &*& old_rlen + count <= node_capacity() &*& leaf_data_valid::<K, V>(currentThread, p_node.node.as_ptr(), plen, _, _) &*& node_valid::<K, V>(currentThread, l_node.node.as_ptr(), l_node.height, old_llen - count) &*& node_valid::<K, V>(currentThread, r_node.node.as_ptr(), r_node.height, old_rlen + count); @*//*@ on_unwind_ens thread_token(currentThread) &*& (*self).parent.node |-> p_node &*& (*self).parent.idx |-> p_idx &*& (*self).left_child |-> l_node &*& (*self).right_child |-> r_node &*& (count == 0 || old_rlen + count > node_capacity() || old_llen < count) &*& leaf_data_valid::<K, V>(currentThread, p_node.node.as_ptr(), plen, _, _) &*& node_valid::<K, V>(currentThread, l_node.node.as_ptr(), l_node.height, old_llen) &*& node_valid::<K, V>(currentThread, r_node.node.as_ptr(), r_node.height, old_rlen); @*/{//~allow_dead_code
        assert!(count > 0);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ let p_lp = p_node.node.as_ptr();
            //@ let l_lp = l_node.node.as_ptr();
            //@ let r_lp = r_node.node.as_ptr();
            //@ let c_height = l_node.height;
            //@ open_node_valid_leaf::<K, V>(currentThread, l_lp, c_height, old_llen);
            //@ open leaf_data_valid::<K, V>(currentThread, l_lp, old_llen, ?lk0, ?lv0);
            //@ open_node_valid_leaf::<K, V>(currentThread, r_lp, c_height, old_rlen);
            //@ open leaf_data_valid::<K, V>(currentThread, r_lp, old_rlen, ?rk0, ?rv0);
            let left_node = &mut self.left_child;
            //@ let pl = begin_local_cursor_len(left_node);
            let old_left_len = left_node.len();
            //@ end_local_cursor_len(left_node, fst(pl), snd(pl));
            let right_node = &mut self.right_child;
            //@ let pr = begin_local_cursor_len(right_node);
            let old_right_len = right_node.len();
            //@ end_local_cursor_len(right_node, fst(pr), snd(pr));

            /*@ {
                if old_right_len + count > node_capacity() || old_left_len < count {
                    close leaf_data_valid::<K, V>(currentThread, l_lp, old_llen, lk0, lv0);
                    close_node_valid_leaf::<K, V>(currentThread, l_lp, c_height, old_llen);
                    close leaf_data_valid::<K, V>(currentThread, r_lp, old_rlen, rk0, rv0);
                    close_node_valid_leaf::<K, V>(currentThread, r_lp, c_height, old_rlen);
                }
            } @*/
            // Make sure that we may steal safely.
            assert!(old_right_len + count <= CAPACITY);
            assert!(old_left_len >= count);

            let new_left_len = old_left_len - count;
            let new_right_len = old_right_len + count;
            *left_node.len_mut() = new_left_len as u16;
            *right_node.len_mut() = new_right_len as u16;

            // Move leaf data.
            {
                //@ open leaf_data_valid::<K, V>(currentThread, p_lp, plen, ?pk0, ?pv0);
                //@ array_inv::<std::mem::MaybeUninit<K>>();
                //@ array_inv::<std::mem::MaybeUninit<V>>();
                // Make room for stolen elements in the right child.
                //@ std::slice::slice_index_range_to(key_storage(r_lp), node_capacity(), std::ops::RangeTo::<usize> { end: new_right_len });
                //@ slice_subslice_span(key_storage(r_lp), node_capacity(), 0, new_right_len);
                slice_shr(right_node.key_area_mut(..new_right_len), count);
                //@ join_after_shr(key_storage(r_lp), node_capacity(), new_right_len, count, rk0);
                //@ assert key_storage(r_lp)[..node_capacity()] |-> ?rk1;
                //@ std::slice::slice_index_range_to(val_storage(r_lp), node_capacity(), std::ops::RangeTo::<usize> { end: new_right_len });
                //@ slice_subslice_span(val_storage(r_lp), node_capacity(), 0, new_right_len);
                slice_shr(right_node.val_area_mut(..new_right_len), count);
                //@ join_after_shr(val_storage(r_lp), node_capacity(), new_right_len, count, rv0);
                //@ assert val_storage(r_lp)[..node_capacity()] |-> ?rv1;

                // Move elements from the left child to the right one.
                //@ prove_subslice_subslice_disjoint(key_storage(l_lp), node_capacity(), new_left_len + 1, old_left_len, key_storage(r_lp), node_capacity(), 0, count - 1);
                //@ std::slice::slice_index_range(key_storage(l_lp), node_capacity(), std::ops::Range::<usize> { start: new_left_len + 1, end: old_left_len });
                //@ std::slice::slice_index_range_to(key_storage(r_lp), node_capacity(), std::ops::RangeTo::<usize> { end: count - 1 });
                //@ slice_subslice_span(key_storage(l_lp), node_capacity(), new_left_len + 1, old_left_len);
                //@ slice_subslice_span(key_storage(r_lp), node_capacity(), 0, count - 1);
                move_to_slice(
                    left_node.key_area_mut(new_left_len + 1..old_left_len),
                    right_node.key_area_mut(..count - 1),
                );
                //@ join_after_src_move(key_storage(l_lp), node_capacity(), new_left_len + 1, old_left_len, lk0);
                //@ join_after_overwrite_prefix_with_tail(key_storage(r_lp), node_capacity(), count - 1, count, new_right_len, take(count - 1, drop(new_left_len + 1, lk0)), rk1);
                //@ assert key_storage(r_lp)[..node_capacity()] |-> ?rk2;
                //@ prove_subslice_subslice_disjoint(val_storage(l_lp), node_capacity(), new_left_len + 1, old_left_len, val_storage(r_lp), node_capacity(), 0, count - 1);
                //@ std::slice::slice_index_range(val_storage(l_lp), node_capacity(), std::ops::Range::<usize> { start: new_left_len + 1, end: old_left_len });
                //@ std::slice::slice_index_range_to(val_storage(r_lp), node_capacity(), std::ops::RangeTo::<usize> { end: count - 1 });
                //@ slice_subslice_span(val_storage(l_lp), node_capacity(), new_left_len + 1, old_left_len);
                //@ slice_subslice_span(val_storage(r_lp), node_capacity(), 0, count - 1);
                move_to_slice(
                    left_node.val_area_mut(new_left_len + 1..old_left_len),
                    right_node.val_area_mut(..count - 1),
                );
                //@ join_after_src_move(val_storage(l_lp), node_capacity(), new_left_len + 1, old_left_len, lv0);
                //@ join_after_overwrite_prefix_with_tail(val_storage(r_lp), node_capacity(), count - 1, count, new_right_len, take(count - 1, drop(new_left_len + 1, lv0)), rv1);
                //@ assert val_storage(r_lp)[..node_capacity()] |-> ?rv2;

                // Move the leftmost stolen pair to the parent.
                //@ foreach_extract_at(take(old_left_len, lk0), new_left_len, initialized_slot_own::<K>(currentThread));
                //@ nth_take(new_left_len, old_left_len, lk0);
                //@ open initialized_slot_own::<K>(currentThread)(nth(new_left_len, lk0));
                //@ assert nth(new_left_len, lk0).inner() == some(?k_stolen);
                //@ slice_take_drop(lk0, new_left_len, old_left_len);
                //@ slice_take_drop(lk0, new_left_len + 1, old_left_len);
                //@ let ktag = precreate_ref(key_storage(l_lp) + new_left_len);
                //@ std::slice::slice_index_usize_shared(key_storage(l_lp), node_capacity(), new_left_len, ktag);
                let k = left_node.key_area_mut(new_left_len).assume_init_read();
                //@ end_ref_readonly(ktag);
                //@ merge_fractions points_to(key_storage(l_lp) + new_left_len, _);
                //@ array_join_single(key_storage(l_lp), node_capacity(), new_left_len, nth(new_left_len, lk0), lk0);
                //@ slot_update_noop(new_left_len, lk0);
                //@ foreach_extract_at(take(old_left_len, lv0), new_left_len, initialized_slot_own::<V>(currentThread));
                //@ nth_take(new_left_len, old_left_len, lv0);
                //@ open initialized_slot_own::<V>(currentThread)(nth(new_left_len, lv0));
                //@ assert nth(new_left_len, lv0).inner() == some(?v_stolen);
                //@ slice_take_drop(lv0, new_left_len, old_left_len);
                //@ slice_take_drop(lv0, new_left_len + 1, old_left_len);
                //@ let vtag = precreate_ref(val_storage(l_lp) + new_left_len);
                //@ std::slice::slice_index_usize_shared(val_storage(l_lp), node_capacity(), new_left_len, vtag);
                let v = left_node.val_area_mut(new_left_len).assume_init_read();
                //@ end_ref_readonly(vtag);
                //@ merge_fractions points_to(val_storage(l_lp) + new_left_len, _);
                //@ array_join_single(val_storage(l_lp), node_capacity(), new_left_len, nth(new_left_len, lv0), lv0);
                //@ slot_update_noop(new_left_len, lv0);
                //@ foreach_slot_update_own::<K>(currentThread, plen, p_idx, k_stolen, pk0);
                //@ foreach_slot_update_own::<V>(currentThread, plen, p_idx, v_stolen, pv0);
                //@ assert nth(p_idx, pk0).inner() == some(?k_old);
                //@ assert nth(p_idx, pv0).inner() == some(?v_old);
                let (k, v) = self.parent.replace_kv(k, v);
                //@ std::mem::close_MaybeUninit(key_storage(p_lp) + p_idx);
                //@ array_join_single(key_storage(p_lp), node_capacity(), p_idx, std::mem::MaybeUninit::new(k_stolen), pk0);
                //@ std::mem::close_MaybeUninit(val_storage(p_lp) + p_idx);
                //@ array_join_single(val_storage(p_lp), node_capacity(), p_idx, std::mem::MaybeUninit::new(v_stolen), pv0);
                //@ close leaf_data_valid::<K, V>(currentThread, p_lp, plen, _, _);

                // Move parent's key-value pair to the right child.
                //@ std::slice::slice_index_usize(key_storage(r_lp), node_capacity(), count - 1);
                right_node.key_area_mut(count - 1).write(k);
                //@ join_after_write_mid_own::<K>(currentThread, key_storage(r_lp), node_capacity(), new_right_len, count - 1, k_old, rk2);
                //@ std::slice::slice_index_usize(val_storage(r_lp), node_capacity(), count - 1);
                right_node.val_area_mut(count - 1).write(v);
                //@ join_after_write_mid_own::<V>(currentThread, val_storage(r_lp), node_capacity(), new_right_len, count - 1, v_old, rv2);
            }//~allow_dead_code

            //@ open_points_to(left_node);
            //@ open_points_to(right_node);
            //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
            //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
            //@ close NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, l_node);
            //@ close NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, r_node);
            match (left_node.reborrow_mut().force(), right_node.reborrow_mut().force()) {
                (ForceResult::Internal(mut left), ForceResult::Internal(mut right)) => {
                    //@ close_points_to(left_node);
                    //@ close_points_to(right_node);
                    //@ open NodeRef_own::<marker::Mut<'a>, K, V, marker::Internal>(currentThread, _);
                    //@ open NodeRef_own::<marker::Mut<'a>, K, V, marker::Internal>(currentThread, _);
                    //@ open node_internal_rest::<K, V>(currentThread, l_lp, c_height, old_llen);
                    //@ open node_internal_rest::<K, V>(currentThread, r_lp, c_height, old_rlen);
                    //@ let l_int = l_lp as *InternalNode<K, V>;
                    //@ let r_int = r_lp as *InternalNode<K, V>;
                    //@ assert edge_storage(l_int)[..node_capacity() + 1] |-> ?le0;
                    //@ assert edge_storage(r_int)[..node_capacity() + 1] |-> ?re0;
                    //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>();
                    // Make room for stolen edges.
                    //@ std::slice::slice_index_range_to(edge_storage(r_int), node_capacity() + 1, std::ops::RangeTo::<usize> { end: new_right_len + 1 });
                    //@ slice_subslice_span(edge_storage(r_int), node_capacity() + 1, 0, new_right_len + 1);
                    slice_shr(right.edge_area_mut(..new_right_len + 1), count);
                    //@ join_after_shr(edge_storage(r_int), node_capacity() + 1, new_right_len + 1, count, re0);
                    //@ assert edge_storage(r_int)[..node_capacity() + 1] |-> ?re1;

                    // Steal edges.
                    //@ prove_subslice_subslice_disjoint(edge_storage(l_int), node_capacity() + 1, new_left_len + 1, old_left_len + 1, edge_storage(r_int), node_capacity() + 1, 0, count);
                    //@ std::slice::slice_index_range(edge_storage(l_int), node_capacity() + 1, std::ops::Range::<usize> { start: new_left_len + 1, end: old_left_len + 1 });
                    //@ std::slice::slice_index_range_to(edge_storage(r_int), node_capacity() + 1, std::ops::RangeTo::<usize> { end: count });
                    //@ slice_subslice_span(edge_storage(l_int), node_capacity() + 1, new_left_len + 1, old_left_len + 1);
                    //@ slice_subslice_span(edge_storage(r_int), node_capacity() + 1, 0, count);
                    move_to_slice(
                        left.edge_area_mut(new_left_len + 1..old_left_len + 1),
                        right.edge_area_mut(..count),
                    );
                    //@ join_after_src_move(edge_storage(l_int), node_capacity() + 1, new_left_len + 1, old_left_len + 1, le0);
                    //@ join_after_overwrite_prefix_with_tail(edge_storage(r_int), node_capacity() + 1, count, count, new_right_len + 1, take(count, drop(new_left_len + 1, le0)), re1);
                    //@ assert edge_storage(r_int)[..node_capacity() + 1] |-> ?re2;
                    //@ children_parent_fields_split_range(l_int, old_left_len, le0, 0, new_left_len + 1, old_left_len + 1, true);
                    //@ children_parent_fields_weaken_len(l_int, old_left_len, new_left_len, le0, 0, new_left_len + 1, true);
                    //@ children_parent_fields_forget(l_int, old_left_len, le0, std::iter::range_list(new_left_len + 1, old_left_len + 1));
                    //@ children_parent_fields_reindex(old_left_len, new_right_len, new_left_len + 1, 0, le0, re2, count);
                    //@ children_parent_fields_forget(r_int, old_right_len, re0, std::iter::range_list(0, old_right_len + 1));
                    //@ children_parent_fields_reindex(old_right_len, new_right_len, 0, count, re0, re1, old_right_len + 1);
                    //@ children_parent_fields_preserve(0 as *InternalNode<K, V>, new_right_len, new_right_len, re1, re2, count, new_right_len + 1, false);
                    //@ children_parent_fields_join_range(0 as *InternalNode<K, V>, new_right_len, re2, 0, count, new_right_len + 1, false);
                    //@ array_to_Array(&(*r_int).edges);
                    //@ std::ops::range_no_drop_unwind();
                    //@ std::iter::range_to_iter_remaining(currentThread, std::ops::Range::<usize> { start: 0, end: new_right_len + 1 });

                    right.correct_childrens_parent_links(0..new_right_len + 1);
                    //@ Array_to_array(&(*r_int).edges);
                    //@ close leaf_data_valid::<K, V>(currentThread, l_lp, new_left_len, lk0, lv0);
                    //@ close internal_node_valid::<K, V>(currentThread, l_lp, new_left_len, lk0, lv0, le0);
                    //@ close node_valid::<K, V>(currentThread, l_lp, c_height, new_left_len);
                    //@ close leaf_data_valid::<K, V>(currentThread, r_lp, new_right_len, _, _);
                    //@ close internal_node_valid::<K, V>(currentThread, r_lp, new_right_len, _, _, re2);
                    //@ close node_valid::<K, V>(currentThread, r_lp, c_height, new_right_len);
                }
                (ForceResult::Leaf(_), ForceResult::Leaf(_)) => {/*@ { close_points_to(left_node); close_points_to(right_node); open NodeRef_own::<marker::Mut<'a>, K, V, marker::Leaf>(currentThread, _); open NodeRef_own::<marker::Mut<'a>, K, V, marker::Leaf>(currentThread, _); open node_internal_rest::<K, V>(currentThread, l_lp, 0, old_llen); open node_internal_rest::<K, V>(currentThread, r_lp, 0, old_rlen); close leaf_data_valid::<K, V>(currentThread, l_lp, new_left_len, lk0, lv0); close node_valid::<K, V>(currentThread, l_lp, 0, new_left_len); close leaf_data_valid::<K, V>(currentThread, r_lp, new_right_len, _, _); close node_valid::<K, V>(currentThread, r_lp, 0, new_right_len); } @*/}
                _ => unreachable!(),//~allow_dead_code
            }
        }
    }//~allow_dead_code

    /// The symmetric clone of `bulk_steal_left`.
    pub(super) fn bulk_steal_right(&mut self, count: usize) /*@ req thread_token(currentThread) &*& (*self).parent.node |-> ?p_node &*& (*self).parent.idx |-> ?p_idx &*& pointer_within_limits(&(*self).parent) == true &*& pointer_within_limits(&(*self).parent.node) == true &*& (*self).left_child |-> ?l_node &*& pointer_within_limits(&(*self).left_child) == true &*& (*self).right_child |-> ?r_node &*& pointer_within_limits(&(*self).right_child) == true &*& l_node.height == r_node.height &*& leaf_data_valid::<K, V>(currentThread, p_node.node.as_ptr(), ?plen, _, _) &*& 0 <= p_idx &*& p_idx < plen &*& node_valid::<K, V>(currentThread, l_node.node.as_ptr(), l_node.height, ?old_llen) &*& node_valid::<K, V>(currentThread, r_node.node.as_ptr(), r_node.height, ?old_rlen); @*//*@ ens thread_token(currentThread) &*& (*self).parent.node |-> p_node &*& (*self).parent.idx |-> p_idx &*& (*self).left_child |-> l_node &*& (*self).right_child |-> r_node &*& 0 < count &*& count <= old_rlen &*& old_llen + count <= node_capacity() &*& leaf_data_valid::<K, V>(currentThread, p_node.node.as_ptr(), plen, _, _) &*& node_valid::<K, V>(currentThread, l_node.node.as_ptr(), l_node.height, old_llen + count) &*& node_valid::<K, V>(currentThread, r_node.node.as_ptr(), r_node.height, old_rlen - count); @*//*@ on_unwind_ens thread_token(currentThread) &*& (*self).parent.node |-> p_node &*& (*self).parent.idx |-> p_idx &*& (*self).left_child |-> l_node &*& (*self).right_child |-> r_node &*& (count == 0 || old_llen + count > node_capacity() || old_rlen < count) &*& leaf_data_valid::<K, V>(currentThread, p_node.node.as_ptr(), plen, _, _) &*& node_valid::<K, V>(currentThread, l_node.node.as_ptr(), l_node.height, old_llen) &*& node_valid::<K, V>(currentThread, r_node.node.as_ptr(), r_node.height, old_rlen); @*/{//~allow_dead_code
        assert!(count > 0);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ let p_lp = p_node.node.as_ptr();
            //@ let l_lp = l_node.node.as_ptr();
            //@ let r_lp = r_node.node.as_ptr();
            //@ let c_height = l_node.height;
            //@ open_node_valid_leaf::<K, V>(currentThread, l_lp, c_height, old_llen);
            //@ open leaf_data_valid::<K, V>(currentThread, l_lp, old_llen, ?lk0, ?lv0);
            //@ open_node_valid_leaf::<K, V>(currentThread, r_lp, c_height, old_rlen);
            //@ open leaf_data_valid::<K, V>(currentThread, r_lp, old_rlen, ?rk0, ?rv0);
            let left_node = &mut self.left_child;
            //@ let pl = begin_local_cursor_len(left_node);
            let old_left_len = left_node.len();
            //@ end_local_cursor_len(left_node, fst(pl), snd(pl));
            let right_node = &mut self.right_child;
            //@ let pr = begin_local_cursor_len(right_node);
            let old_right_len = right_node.len();
            //@ end_local_cursor_len(right_node, fst(pr), snd(pr));

            /*@ {
                if old_left_len + count > node_capacity() || old_right_len < count {
                    close leaf_data_valid::<K, V>(currentThread, l_lp, old_llen, lk0, lv0);
                    close_node_valid_leaf::<K, V>(currentThread, l_lp, c_height, old_llen);
                    close leaf_data_valid::<K, V>(currentThread, r_lp, old_rlen, rk0, rv0);
                    close_node_valid_leaf::<K, V>(currentThread, r_lp, c_height, old_rlen);
                }
            } @*/
            // Make sure that we may steal safely.
            assert!(old_left_len + count <= CAPACITY);
            assert!(old_right_len >= count);

            let new_left_len = old_left_len + count;
            let new_right_len = old_right_len - count;
            *left_node.len_mut() = new_left_len as u16;
            *right_node.len_mut() = new_right_len as u16;

            // Move leaf data.
            {
                //@ open leaf_data_valid::<K, V>(currentThread, p_lp, plen, ?pk0, ?pv0);
                //@ array_inv::<std::mem::MaybeUninit<K>>();
                //@ array_inv::<std::mem::MaybeUninit<V>>();
                // Move the rightmost stolen pair to the parent.
                //@ foreach_extract_at(take(old_right_len, rk0), count - 1, initialized_slot_own::<K>(currentThread));
                //@ nth_take(count - 1, old_right_len, rk0);
                //@ open initialized_slot_own::<K>(currentThread)(nth(count - 1, rk0));
                //@ assert nth(count - 1, rk0).inner() == some(?k_stolen);
                //@ slice_take_drop(rk0, count - 1, old_right_len);
                //@ slice_take_drop(rk0, count, old_right_len);
                //@ let ktag = precreate_ref(key_storage(r_lp) + (count - 1));
                //@ std::slice::slice_index_usize_shared(key_storage(r_lp), node_capacity(), count - 1, ktag);
                let k = right_node.key_area_mut(count - 1).assume_init_read();
                //@ end_ref_readonly(ktag);
                //@ merge_fractions points_to(key_storage(r_lp) + (count - 1), _);
                //@ array_join_single(key_storage(r_lp), node_capacity(), count - 1, nth(count - 1, rk0), rk0);
                //@ slot_update_noop(count - 1, rk0);
                //@ foreach_extract_at(take(old_right_len, rv0), count - 1, initialized_slot_own::<V>(currentThread));
                //@ nth_take(count - 1, old_right_len, rv0);
                //@ open initialized_slot_own::<V>(currentThread)(nth(count - 1, rv0));
                //@ assert nth(count - 1, rv0).inner() == some(?v_stolen);
                //@ slice_take_drop(rv0, count - 1, old_right_len);
                //@ slice_take_drop(rv0, count, old_right_len);
                //@ let vtag = precreate_ref(val_storage(r_lp) + (count - 1));
                //@ std::slice::slice_index_usize_shared(val_storage(r_lp), node_capacity(), count - 1, vtag);
                let v = right_node.val_area_mut(count - 1).assume_init_read();
                //@ end_ref_readonly(vtag);
                //@ merge_fractions points_to(val_storage(r_lp) + (count - 1), _);
                //@ array_join_single(val_storage(r_lp), node_capacity(), count - 1, nth(count - 1, rv0), rv0);
                //@ slot_update_noop(count - 1, rv0);
                //@ foreach_slot_update_own::<K>(currentThread, plen, p_idx, k_stolen, pk0);
                //@ foreach_slot_update_own::<V>(currentThread, plen, p_idx, v_stolen, pv0);
                //@ assert nth(p_idx, pk0).inner() == some(?k_old);
                //@ assert nth(p_idx, pv0).inner() == some(?v_old);
                let (k, v) = self.parent.replace_kv(k, v);
                //@ std::mem::close_MaybeUninit(key_storage(p_lp) + p_idx);
                //@ array_join_single(key_storage(p_lp), node_capacity(), p_idx, std::mem::MaybeUninit::new(k_stolen), pk0);
                //@ std::mem::close_MaybeUninit(val_storage(p_lp) + p_idx);
                //@ array_join_single(val_storage(p_lp), node_capacity(), p_idx, std::mem::MaybeUninit::new(v_stolen), pv0);
                //@ close leaf_data_valid::<K, V>(currentThread, p_lp, plen, _, _);

                // Move parent's key-value pair to the left child.
                //@ std::slice::slice_index_usize(key_storage(l_lp), node_capacity(), old_left_len);
                left_node.key_area_mut(old_left_len).write(k);
                //@ join_after_write_end_own::<K>(currentThread, key_storage(l_lp), node_capacity(), old_left_len, k_old, lk0);
                //@ assert key_storage(l_lp)[..node_capacity()] |-> ?lk1;
                //@ std::slice::slice_index_usize(val_storage(l_lp), node_capacity(), old_left_len);
                left_node.val_area_mut(old_left_len).write(v);
                //@ join_after_write_end_own::<V>(currentThread, val_storage(l_lp), node_capacity(), old_left_len, v_old, lv0);
                //@ assert val_storage(l_lp)[..node_capacity()] |-> ?lv1;

                // Move elements from the right child to the left one.
                //@ prove_subslice_subslice_disjoint(key_storage(r_lp), node_capacity(), 0, count - 1, key_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len);
                //@ std::slice::slice_index_range_to(key_storage(r_lp), node_capacity(), std::ops::RangeTo::<usize> { end: count - 1 });
                //@ std::slice::slice_index_range(key_storage(l_lp), node_capacity(), std::ops::Range::<usize> { start: old_left_len + 1, end: new_left_len });
                //@ slice_subslice_span(key_storage(r_lp), node_capacity(), 0, count - 1);
                //@ slice_subslice_span(key_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len);
                move_to_slice(
                    right_node.key_area_mut(..count - 1),
                    left_node.key_area_mut(old_left_len + 1..new_left_len),
                );
                //@ join_after_src_move(key_storage(r_lp), node_capacity(), 0, count - 1, rk0);
                //@ join_after_overwrite_append_own::<K>(currentThread, key_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len, take(count - 1, rk0), lk1);
                //@ prove_subslice_subslice_disjoint(val_storage(r_lp), node_capacity(), 0, count - 1, val_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len);
                //@ std::slice::slice_index_range_to(val_storage(r_lp), node_capacity(), std::ops::RangeTo::<usize> { end: count - 1 });
                //@ std::slice::slice_index_range(val_storage(l_lp), node_capacity(), std::ops::Range::<usize> { start: old_left_len + 1, end: new_left_len });
                //@ slice_subslice_span(val_storage(r_lp), node_capacity(), 0, count - 1);
                //@ slice_subslice_span(val_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len);
                move_to_slice(
                    right_node.val_area_mut(..count - 1),
                    left_node.val_area_mut(old_left_len + 1..new_left_len),
                );
                //@ join_after_src_move(val_storage(r_lp), node_capacity(), 0, count - 1, rv0);
                //@ join_after_overwrite_append_own::<V>(currentThread, val_storage(l_lp), node_capacity(), old_left_len + 1, new_left_len, take(count - 1, rv0), lv1);

                // Fill gap where stolen elements used to be.
                //@ std::slice::slice_index_range_to(key_storage(r_lp), node_capacity(), std::ops::RangeTo::<usize> { end: old_right_len });
                //@ slice_subslice_span(key_storage(r_lp), node_capacity(), 0, old_right_len);
                slice_shl(right_node.key_area_mut(..old_right_len), count);
                //@ join_after_shl(key_storage(r_lp), node_capacity(), old_right_len, count, rk0);
                //@ std::slice::slice_index_range_to(val_storage(r_lp), node_capacity(), std::ops::RangeTo::<usize> { end: old_right_len });
                //@ slice_subslice_span(val_storage(r_lp), node_capacity(), 0, old_right_len);
                slice_shl(right_node.val_area_mut(..old_right_len), count);
                //@ join_after_shl(val_storage(r_lp), node_capacity(), old_right_len, count, rv0);
            }//~allow_dead_code

            //@ open_points_to(left_node);
            //@ open_points_to(right_node);
            //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
            //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
            //@ close NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, l_node);
            //@ close NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, r_node);
            match (left_node.reborrow_mut().force(), right_node.reborrow_mut().force()) {
                (ForceResult::Internal(mut left), ForceResult::Internal(mut right)) => {
                    //@ close_points_to(left_node);
                    //@ close_points_to(right_node);
                    //@ open NodeRef_own::<marker::Mut<'a>, K, V, marker::Internal>(currentThread, _);
                    //@ open NodeRef_own::<marker::Mut<'a>, K, V, marker::Internal>(currentThread, _);
                    //@ open node_internal_rest::<K, V>(currentThread, l_lp, c_height, old_llen);
                    //@ open node_internal_rest::<K, V>(currentThread, r_lp, c_height, old_rlen);
                    //@ let l_int = l_lp as *InternalNode<K, V>;
                    //@ let r_int = r_lp as *InternalNode<K, V>;
                    //@ assert edge_storage(l_int)[..node_capacity() + 1] |-> ?le0;
                    //@ assert edge_storage(r_int)[..node_capacity() + 1] |-> ?re0;
                    //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>();
                    // Steal edges.
                    //@ prove_subslice_subslice_disjoint(edge_storage(r_int), node_capacity() + 1, 0, count, edge_storage(l_int), node_capacity() + 1, old_left_len + 1, new_left_len + 1);
                    //@ std::slice::slice_index_range_to(edge_storage(r_int), node_capacity() + 1, std::ops::RangeTo::<usize> { end: count });
                    //@ std::slice::slice_index_range(edge_storage(l_int), node_capacity() + 1, std::ops::Range::<usize> { start: old_left_len + 1, end: new_left_len + 1 });
                    //@ slice_subslice_span(edge_storage(r_int), node_capacity() + 1, 0, count);
                    //@ slice_subslice_span(edge_storage(l_int), node_capacity() + 1, old_left_len + 1, new_left_len + 1);
                    move_to_slice(
                        right.edge_area_mut(..count),
                        left.edge_area_mut(old_left_len + 1..new_left_len + 1),
                    );
                    //@ join_after_src_move(edge_storage(r_int), node_capacity() + 1, 0, count, re0);
                    //@ join_after_overwrite_edges(edge_storage(l_int), node_capacity() + 1, old_left_len + 1, new_left_len + 1, take(count, re0), le0);
                    //@ assert edge_storage(l_int)[..node_capacity() + 1] |-> ?le1;

                    // Fill gap where stolen edges used to be.
                    //@ std::slice::slice_index_range_to(edge_storage(r_int), node_capacity() + 1, std::ops::RangeTo::<usize> { end: old_right_len + 1 });
                    //@ slice_subslice_span(edge_storage(r_int), node_capacity() + 1, 0, old_right_len + 1);
                    slice_shl(right.edge_area_mut(..old_right_len + 1), count);
                    //@ join_after_shl(edge_storage(r_int), node_capacity() + 1, old_right_len + 1, count, re0);
                    //@ assert edge_storage(r_int)[..node_capacity() + 1] |-> ?re1;

                    //@ children_parent_fields_split_range(r_int, old_right_len, re0, 0, count, old_right_len + 1, true);
                    //@ children_parent_fields_forget(r_int, old_right_len, re0, std::iter::range_list(0, count));
                    //@ children_parent_fields_reindex(old_right_len, new_left_len, 0, old_left_len + 1, re0, le1, count);
                    //@ children_parent_fields_preserve(l_int, old_left_len, new_left_len, le0, le1, 0, old_left_len + 1, true);
                    //@ children_parent_fields_forget(r_int, old_right_len, re0, std::iter::range_list(count, old_right_len + 1));
                    //@ children_parent_fields_reindex(old_right_len, new_right_len, count, 0, re0, re1, new_right_len + 1);
                    //@ array_to_Array(&(*l_int).edges);
                    //@ std::ops::range_no_drop_unwind();
                    //@ std::iter::range_to_iter_remaining(currentThread, std::ops::Range::<usize> { start: old_left_len + 1, end: new_left_len + 1 });
                    left.correct_childrens_parent_links(old_left_len + 1..new_left_len + 1);
                    //@ Array_to_array(&(*l_int).edges);
                    //@ children_parent_fields_join_range(l_int, new_left_len, le1, 0, old_left_len + 1, new_left_len + 1, true);
                    //@ array_to_Array(&(*r_int).edges);
                    //@ std::iter::range_to_iter_remaining(currentThread, std::ops::Range::<usize> { start: 0, end: new_right_len + 1 });
                    right.correct_childrens_parent_links(0..new_right_len + 1);
                    //@ Array_to_array(&(*r_int).edges);
                    //@ close leaf_data_valid::<K, V>(currentThread, l_lp, new_left_len, _, _);
                    //@ close internal_node_valid::<K, V>(currentThread, l_lp, new_left_len, _, _, le1);
                    //@ close node_valid::<K, V>(currentThread, l_lp, c_height, new_left_len);
                    //@ close leaf_data_valid::<K, V>(currentThread, r_lp, new_right_len, _, _);
                    //@ close internal_node_valid::<K, V>(currentThread, r_lp, new_right_len, _, _, re1);
                    //@ close node_valid::<K, V>(currentThread, r_lp, c_height, new_right_len);
                }
                (ForceResult::Leaf(_), ForceResult::Leaf(_)) => {/*@ { close_points_to(left_node); close_points_to(right_node); open NodeRef_own::<marker::Mut<'a>, K, V, marker::Leaf>(currentThread, _); open NodeRef_own::<marker::Mut<'a>, K, V, marker::Leaf>(currentThread, _); open node_internal_rest::<K, V>(currentThread, l_lp, 0, old_llen); open node_internal_rest::<K, V>(currentThread, r_lp, 0, old_rlen); close leaf_data_valid::<K, V>(currentThread, l_lp, new_left_len, _, _); close node_valid::<K, V>(currentThread, l_lp, 0, new_left_len); close leaf_data_valid::<K, V>(currentThread, r_lp, new_right_len, _, _); close node_valid::<K, V>(currentThread, r_lp, 0, new_right_len); } @*/}
                _ => unreachable!(),//~allow_dead_code
            }
        }
    }//~allow_dead_code
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Leaf>, marker::Edge> {
    pub(super) fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::Edge> /*@
        req thread_token(currentThread) &*&
            NodeRef_own::<BorrowType, K, V, marker::Leaf>(currentThread, self.node) &*&
            [?g]((*self.node.node.as_ptr()).len |-> ?len) &*& self.idx <= len;
    @*//*@
        ens thread_token(currentThread) &*&
            NodeRef_own::<BorrowType, K, V, marker::LeafOrInternal>(currentThread, result.node) &*&
            [g]((*self.node.node.as_ptr()).len |-> len) &*&
            result.node.node == self.node.node &*& result.node.height == self.node.height &*& result.idx == self.idx;
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node.forget_type(), self.idx) }
    }
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Internal>, marker::Edge> {
    pub(super) fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::Edge> /*@
        req thread_token(currentThread) &*&
            NodeRef_own::<BorrowType, K, V, marker::Internal>(currentThread, self.node) &*&
            [?g]((*self.node.node.as_ptr()).len |-> ?len) &*& self.idx <= len;
    @*//*@
        ens thread_token(currentThread) &*&
            NodeRef_own::<BorrowType, K, V, marker::LeafOrInternal>(currentThread, result.node) &*&
            [g]((*self.node.node.as_ptr()).len |-> len) &*&
            result.node.node == self.node.node &*& result.node.height == self.node.height &*& result.idx == self.idx;
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node.forget_type(), self.idx) }
    }
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Leaf>, marker::KV> {
    pub(super) fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::KV> /*@
        req thread_token(currentThread) &*&
            NodeRef_own::<BorrowType, K, V, marker::Leaf>(currentThread, self.node) &*&
            [?g]((*self.node.node.as_ptr()).len |-> ?len) &*& self.idx < len;
    @*//*@
        ens thread_token(currentThread) &*&
            NodeRef_own::<BorrowType, K, V, marker::LeafOrInternal>(currentThread, result.node) &*&
            [g]((*self.node.node.as_ptr()).len |-> len) &*&
            result.node.node == self.node.node &*& result.node.height == self.node.height &*& result.idx == self.idx;
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_kv(self.node.forget_type(), self.idx) }
    }
}

impl<BorrowType, K, V, Type> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, Type> {
    /// Checks whether the underlying node is an `Internal` node or a `Leaf` node.
    pub(super) fn force(
        self,
    ) -> ForceResult<
        Handle<NodeRef<BorrowType, K, V, marker::Leaf>, Type>,
        Handle<NodeRef<BorrowType, K, V, marker::Internal>, Type>,
    > /*@
        req thread_token(currentThread) &*&
            NodeRef_own::<BorrowType, K, V, marker::LeafOrInternal>(currentThread, self.node);
    @*//*@
        ens thread_token(currentThread) &*&
            match result {
                ForceResult::Leaf(h) => self.node.height == 0 &*& h.node.node == self.node.node &*& h.node.height == 0 &*& h.idx == self.idx &*&
                    NodeRef_own::<BorrowType, K, V, marker::Leaf>(currentThread, h.node),
                ForceResult::Internal(h) => self.node.height != 0 &*& h.node.node == self.node.node &*& h.node.height == self.node.height &*& h.idx == self.idx &*&
                    NodeRef_own::<BorrowType, K, V, marker::Internal>(currentThread, h.node)
            };
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        match self.node.force() {
            ForceResult::Leaf(node) => {
                ForceResult::Leaf(Handle { node, idx: self.idx, _marker: PhantomData })
            }
            ForceResult::Internal(node) => {
                ForceResult::Internal(Handle { node, idx: self.idx, _marker: PhantomData })
            }
        }
    }
}

impl<'a, K, V, Type> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, Type> {
    /// Unsafely asserts to the compiler the static information that the handle's node is a `Leaf`.
    pub(super) unsafe fn cast_to_leaf_unchecked(
        self,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, Type> /*@
        req self.node.height == 0;
    @*//*@
        ens result.node.node == self.node.node &*& result.node.height == 0 &*& result.idx == self.idx;
    @*//*@ on_unwind_ens false; @*/{
        //@ open_points_to(&self);
        // ignore-tidy-undocumented-unsafe
        let node = unsafe { self.node.cast_to_leaf_unchecked() };
        Handle { node, idx: self.idx, _marker: PhantomData }
    }
}

impl<'a, K, V> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge> {
    /// Move the suffix after `self` from one node to another one. `right` must be empty.
    /// The first edge of `right` remains unchanged.
    pub(super) fn move_suffix(
        &mut self,
        right: &mut NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
    ) /*@
        req thread_token(currentThread) &*&
            (*self).node.node |-> ?lnode &*& (*self).node.height |-> ?lheight &*& (*self).idx |-> ?lidx &*&
            pointer_within_limits(&(*self).node) == true &*&
            (*right).node |-> ?rnode &*& (*right).height |-> ?rheight &*&
            node_valid::<K, V>(currentThread, lnode.as_ptr(), lheight, ?old_llen) &*&
            0 <= lidx &*& lidx <= old_llen &*&
            lheight == rheight &*&
            node_valid::<K, V>(currentThread, rnode.as_ptr(), rheight, 0);
    @*//*@
        ens thread_token(currentThread) &*&
            (*self).node.node |-> lnode &*& (*self).node.height |-> lheight &*& (*self).idx |-> lidx &*&
            (*right).node |-> rnode &*& (*right).height |-> rheight &*&
            node_valid::<K, V>(currentThread, lnode.as_ptr(), lheight, lidx) &*&
            node_valid::<K, V>(currentThread, rnode.as_ptr(), rheight, old_llen - lidx);
    @*//*@ on_unwind_ens false; @*/{
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ let lp = lnode.as_ptr();
            //@ let rp = rnode.as_ptr();
            //@ open node_valid::<K, V>(currentThread, lp, lheight, old_llen);
            //@ if lheight != 0 { open internal_node_valid::<K, V>(currentThread, lp, old_llen, _, _, _); }
            //@ open leaf_data_valid::<K, V>(currentThread, lp, old_llen, ?lk0, ?lv0);
            //@ open node_valid::<K, V>(currentThread, rp, rheight, 0);
            //@ if rheight != 0 { open internal_node_valid::<K, V>(currentThread, rp, 0, _, _, _); }
            //@ open leaf_data_valid::<K, V>(currentThread, rp, 0, ?rk0, ?rv0);
            let new_left_len = self.idx;
            //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
            //@ close NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, NodeRef::<marker::Mut<'a>, K, V, marker::LeafOrInternal> { height: lheight, node: lnode });
            //@ close Handle_own::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge>(currentThread, Handle::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge> { node: NodeRef::<marker::Mut<'a>, K, V, marker::LeafOrInternal> { height: lheight, node: lnode }, idx: lidx });
            let mut left_node = self.reborrow_mut().into_node();
            //@ let pl = begin_local_cursor_len(&left_node);
            let old_left_len = left_node.len();
            //@ end_local_cursor_len(&left_node, fst(pl), snd(pl));

            let new_right_len = old_left_len - new_left_len;
            //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
            let mut right_node = right.reborrow_mut();

            //@ let pr = begin_local_cursor_len(&right_node);
            assert!(right_node.len() == 0);//~allow_dead_code
            //@ end_local_cursor_len(&right_node, fst(pr), snd(pr));
            assert!(left_node.height == right_node.height);//~allow_dead_code

            if new_right_len > 0 {
                *left_node.len_mut() = new_left_len as u16;
                *right_node.len_mut() = new_right_len as u16;

                //@ array_inv::<std::mem::MaybeUninit<K>>();
                //@ array_inv::<std::mem::MaybeUninit<V>>();
                //@ prove_subslice_subslice_disjoint(key_storage(lp), node_capacity(), new_left_len, old_left_len, key_storage(rp), node_capacity(), 0, new_right_len);
                //@ std::slice::slice_index_range(key_storage(lp), node_capacity(), std::ops::Range::<usize> { start: new_left_len, end: old_left_len });
                //@ std::slice::slice_index_range_to(key_storage(rp), node_capacity(), std::ops::RangeTo::<usize> { end: new_right_len });
                //@ slice_subslice_span(key_storage(lp), node_capacity(), new_left_len, old_left_len);
                //@ slice_subslice_span(key_storage(rp), node_capacity(), 0, new_right_len);
                move_to_slice(
                    left_node.key_area_mut(new_left_len..old_left_len),
                    right_node.key_area_mut(..new_right_len),
                );
                //@ array_join_subslice(key_storage(lp), node_capacity(), new_left_len, old_left_len, take(new_right_len, drop(new_left_len, lk0)), lk0);
                //@ drop_shift(new_left_len, new_right_len, lk0);
                //@ append_take_drop_n(drop(new_left_len, lk0), new_right_len);
                //@ append_take_drop_n(lk0, new_left_len);
                //@ array_join_subslice(key_storage(rp), node_capacity(), 0, new_right_len, take(new_right_len, drop(new_left_len, lk0)), rk0);
                //@ let rk1 = slot_overwrite(0, new_right_len, take(new_right_len, drop(new_left_len, lk0)), rk0);
                //@ take_slot_overwrite_exact(0, new_right_len, take(new_right_len, drop(new_left_len, lk0)), rk0);
                //@ take_0(rk0);
                //@ slice_take_drop(lk0, new_left_len, old_left_len);
                //@ foreach_split_at(take(old_left_len, lk0), new_left_len, initialized_slot_own::<K>(currentThread));
                //@ open foreach(take(0, rk0), initialized_slot_own::<K>(currentThread));
                //@ prove_subslice_subslice_disjoint(val_storage(lp), node_capacity(), new_left_len, old_left_len, val_storage(rp), node_capacity(), 0, new_right_len);
                //@ std::slice::slice_index_range(val_storage(lp), node_capacity(), std::ops::Range::<usize> { start: new_left_len, end: old_left_len });
                //@ std::slice::slice_index_range_to(val_storage(rp), node_capacity(), std::ops::RangeTo::<usize> { end: new_right_len });
                //@ slice_subslice_span(val_storage(lp), node_capacity(), new_left_len, old_left_len);
                //@ slice_subslice_span(val_storage(rp), node_capacity(), 0, new_right_len);
                move_to_slice(
                    left_node.val_area_mut(new_left_len..old_left_len),
                    right_node.val_area_mut(..new_right_len),
                );
                //@ array_join_subslice(val_storage(lp), node_capacity(), new_left_len, old_left_len, take(new_right_len, drop(new_left_len, lv0)), lv0);
                //@ drop_shift(new_left_len, new_right_len, lv0);
                //@ append_take_drop_n(drop(new_left_len, lv0), new_right_len);
                //@ append_take_drop_n(lv0, new_left_len);
                //@ array_join_subslice(val_storage(rp), node_capacity(), 0, new_right_len, take(new_right_len, drop(new_left_len, lv0)), rv0);
                //@ let rv1 = slot_overwrite(0, new_right_len, take(new_right_len, drop(new_left_len, lv0)), rv0);
                //@ take_slot_overwrite_exact(0, new_right_len, take(new_right_len, drop(new_left_len, lv0)), rv0);
                //@ take_0(rv0);
                //@ slice_take_drop(lv0, new_left_len, old_left_len);
                //@ foreach_split_at(take(old_left_len, lv0), new_left_len, initialized_slot_own::<V>(currentThread));
                //@ open foreach(take(0, rv0), initialized_slot_own::<V>(currentThread));
                //@ close NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, right_node);
                match (left_node.force(), right_node.force()) {
                    (ForceResult::Internal(mut left), ForceResult::Internal(mut right)) => {
                        //@ open NodeRef_own::<marker::Mut<'a>, K, V, marker::Internal>(currentThread, _);
                        //@ open NodeRef_own::<marker::Mut<'a>, K, V, marker::Internal>(currentThread, _);
                        //@ let lp_int = lp as *InternalNode<K, V>;
                        //@ let rp_int = rp as *InternalNode<K, V>;
                        //@ assert edge_storage(lp_int)[..node_capacity() + 1] |-> ?le0;
                        //@ assert edge_storage(rp_int)[..node_capacity() + 1] |-> ?re0;
                        //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<LeafNode<K, V>>>>();
                        //@ prove_subslice_subslice_disjoint(edge_storage(lp_int), node_capacity() + 1, new_left_len + 1, old_left_len + 1, edge_storage(rp_int), node_capacity() + 1, 1, new_right_len + 1);
                        //@ std::slice::slice_index_range(edge_storage(lp_int), node_capacity() + 1, std::ops::Range::<usize> { start: new_left_len + 1, end: old_left_len + 1 });
                        //@ std::slice::slice_index_range(edge_storage(rp_int), node_capacity() + 1, std::ops::Range::<usize> { start: 1, end: new_right_len + 1 });
                        //@ slice_subslice_span(edge_storage(lp_int), node_capacity() + 1, new_left_len + 1, old_left_len + 1);
                        //@ slice_subslice_span(edge_storage(rp_int), node_capacity() + 1, 1, new_right_len + 1);
                        move_to_slice(
                            left.edge_area_mut(new_left_len + 1..old_left_len + 1),
                            right.edge_area_mut(1..new_right_len + 1),
                        );
                        //@ array_join_subslice(edge_storage(lp_int), node_capacity() + 1, new_left_len + 1, old_left_len + 1, take(new_right_len, drop(new_left_len + 1, le0)), le0);
                        //@ drop_shift(new_left_len + 1, new_right_len, le0);
                        //@ append_take_drop_n(drop(new_left_len + 1, le0), new_right_len);
                        //@ append_take_drop_n(le0, new_left_len + 1);
                        //@ array_join_subslice(edge_storage(rp_int), node_capacity() + 1, 1, new_right_len + 1, take(new_right_len, drop(new_left_len + 1, le0)), re0);
                        //@ let re1 = slot_overwrite(1, new_right_len + 1, take(new_right_len, drop(new_left_len + 1, le0)), re0);
                        //@ take_drop_slot_overwrite(1, new_right_len + 1, take(new_right_len, drop(new_left_len + 1, le0)), re0, 0, 1);
                        //@ take_drop_slot_overwrite(1, new_right_len + 1, take(new_right_len, drop(new_left_len + 1, le0)), re0, 1, new_right_len + 1);
                        //@ children_parent_fields_split_range(lp_int, old_left_len, le0, 0, new_left_len + 1, old_left_len + 1, true);
                        //@ children_parent_fields_weaken_len(lp_int, old_left_len, new_left_len, le0, 0, new_left_len + 1, true);
                        //@ children_parent_fields_forget(lp_int, old_left_len, le0, std::iter::range_list(new_left_len + 1, old_left_len + 1));
                        //@ children_parent_fields_reindex(old_left_len, new_right_len, new_left_len + 1, 1, le0, re1, new_right_len);
                        //@ children_parent_fields_preserve(rp_int, 0, new_right_len, re0, re1, 0, 1, true);
                        //@ array_to_Array(&(*rp_int).edges);
                        //@ std::ops::range_no_drop_unwind();
                        //@ std::iter::range_to_iter_remaining(currentThread, std::ops::Range::<usize> { start: 1, end: new_right_len + 1 });
                        right.correct_childrens_parent_links(1..new_right_len + 1);
                        //@ Array_to_array(&(*rp_int).edges);
                        //@ children_parent_fields_join_range(rp_int, new_right_len, re1, 0, 1, new_right_len + 1, true);
                        //@ close leaf_data_valid::<K, V>(currentThread, lp, new_left_len, lk0, lv0);
                        //@ close internal_node_valid::<K, V>(currentThread, lp, new_left_len, lk0, lv0, le0);
                        //@ close node_valid::<K, V>(currentThread, lp, lheight, new_left_len);
                        //@ close leaf_data_valid::<K, V>(currentThread, rp, new_right_len, rk1, rv1);
                        //@ close internal_node_valid::<K, V>(currentThread, rp, new_right_len, rk1, rv1, re1);
                        //@ close node_valid::<K, V>(currentThread, rp, rheight, new_right_len);
                    }
                    (ForceResult::Leaf(_), ForceResult::Leaf(_)) => {/*@ { open NodeRef_own::<marker::Mut<'a>, K, V, marker::Leaf>(currentThread, _); open NodeRef_own::<marker::Mut<'a>, K, V, marker::Leaf>(currentThread, _); close leaf_data_valid::<K, V>(currentThread, lp, new_left_len, lk0, lv0); close node_valid::<K, V>(currentThread, lp, 0, new_left_len); close leaf_data_valid::<K, V>(currentThread, rp, new_right_len, rk1, rv1); close node_valid::<K, V>(currentThread, rp, 0, new_right_len); } @*/}
                    _ => unreachable!(),//~allow_dead_code
                }
            }
            /*@ {
                if new_right_len == 0 {
                    open NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, left_node);
                    close leaf_data_valid::<K, V>(currentThread, lp, old_left_len, lk0, lv0);
                    if lheight != 0 { close internal_node_valid::<K, V>(currentThread, lp, old_left_len, lk0, lv0, _); }
                    close node_valid::<K, V>(currentThread, lp, lheight, old_left_len);
                    close leaf_data_valid::<K, V>(currentThread, rp, 0, rk0, rv0);
                    if rheight != 0 { close internal_node_valid::<K, V>(currentThread, rp, 0, rk0, rv0, _); }
                    close node_valid::<K, V>(currentThread, rp, rheight, 0);
                }
            } @*/
        }
    }
}

pub(super) enum ForceResult<Leaf, Internal> {
    Leaf(Leaf),
    Internal(Internal),
}

/// Result of insertion, when a node needed to expand beyond its capacity.
pub(super) struct SplitResult<'a, K, V, NodeType> {
    // Altered node in existing tree with elements and edges that belong to the left of `kv`.
    pub left: NodeRef<marker::Mut<'a>, K, V, NodeType>,
    // Some key and value that existed before and were split off, to be inserted elsewhere.
    pub kv: (K, V),
    // Owned, unattached, new node with elements and edges that belong to the right of `kv`.
    pub right: NodeRef<marker::Owned, K, V, NodeType>,
}

impl<'a, K, V> SplitResult<'a, K, V, marker::Leaf> {
    pub(super) fn forget_node_type(self) -> SplitResult<'a, K, V, marker::LeafOrInternal> /*@ req thread_token(currentThread) &*& NodeRef_own::<marker::Mut<'a>, K, V, marker::Leaf>(currentThread, self.left) &*& NodeRef_own::<marker::Owned, K, V, marker::Leaf>(currentThread, self.right); @*//*@ ens thread_token(currentThread) &*& result.left.node == self.left.node &*& result.left.height == self.left.height &*& result.kv == self.kv &*& result.right.node == self.right.node &*& result.right.height == self.right.height &*& NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, result.left) &*& NodeRef_own::<marker::Owned, K, V, marker::LeafOrInternal>(currentThread, result.right); @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
        //@ open_points_to(&self);
        SplitResult { left: self.left.forget_type(), kv: self.kv, right: self.right.forget_type() }//~allow_dead_code
    }//~allow_dead_code
}

impl<'a, K, V> SplitResult<'a, K, V, marker::Internal> {
    pub(super) fn forget_node_type(self) -> SplitResult<'a, K, V, marker::LeafOrInternal> /*@ req thread_token(currentThread) &*& NodeRef_own::<marker::Mut<'a>, K, V, marker::Internal>(currentThread, self.left) &*& NodeRef_own::<marker::Owned, K, V, marker::Internal>(currentThread, self.right); @*//*@ ens thread_token(currentThread) &*& result.left.node == self.left.node &*& result.left.height == self.left.height &*& result.kv == self.kv &*& result.right.node == self.right.node &*& result.right.height == self.right.height &*& NodeRef_own::<marker::Mut<'a>, K, V, marker::LeafOrInternal>(currentThread, result.left) &*& NodeRef_own::<marker::Owned, K, V, marker::LeafOrInternal>(currentThread, result.right); @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
        //@ open_points_to(&self);
        SplitResult { left: self.left.forget_type(), kv: self.kv, right: self.right.forget_type() }//~allow_dead_code
    }//~allow_dead_code
}

pub(super) mod marker {
    use core::marker::PhantomData;

    pub(crate) enum Leaf {}
    pub(crate) enum Internal {}
    pub(crate) enum LeafOrInternal {}

    pub(crate) enum Owned {}
    pub(crate) enum Dying {}
    pub(crate) enum DormantMut {}
    pub(crate) struct Immut<'a>(PhantomData<&'a ()>);
    pub(crate) struct Mut<'a>(PhantomData<&'a mut ()>);
    pub(crate) struct ValMut<'a>(PhantomData<&'a mut ()>);

    pub(crate) trait BorrowType {
        /// If node references of this borrow type allow traversing to other
        /// nodes in the tree, this constant is set to `true`. It can be used
        /// for a compile-time assertion.
        const TRAVERSAL_PERMIT: bool = true;
    }
    impl BorrowType for Owned {
        /// Reject traversal, because it isn't needed. Instead traversal
        /// happens using the result of `borrow_mut`.
        /// By disabling traversal, and only creating new references to roots,
        /// we know that every reference of the `Owned` type is to a root node.
        const TRAVERSAL_PERMIT: bool = false;
    }
    impl BorrowType for Dying {}
    impl<'a> BorrowType for Immut<'a> {}
    impl<'a> BorrowType for Mut<'a> {}
    impl<'a> BorrowType for ValMut<'a> {}
    impl BorrowType for DormantMut {}

    pub(crate) enum KV {}
    pub(crate) enum Edge {}
}

/// Inserts a value into a slice of initialized elements followed by one uninitialized element.
///
/// # Safety
/// The slice has more than `idx` elements.
#[requires(idx < slice.len())]
#[cfg_attr(kani, kani::modifies(ptr::slice_from_raw_parts_mut(
    unsafe { slice.as_mut_ptr().add(idx) },
    slice.len() - idx,
)))]
unsafe fn slice_insert<T>(slice: &mut [MaybeUninit<T>], idx: usize, val: T) /*@ req idx < slice.len() &*& std::slice::data(slice)[..slice.len()] |-> ?slots &*& std::slice::valid_span(std::slice::data(slice), slice.len()) == true &*& slice.len() <= usize::MAX &*& (std::slice::data(slice) as pointer).address != 0; @*//*@ ens std::slice::data(slice)[..slice.len()] |-> append(take(idx, slots), cons(std::mem::MaybeUninit::new(val), take(slice.len() - idx - 1, drop(idx, slots)))); @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
    let len = slice.len();
    debug_assert!(len > idx);//~allow_dead_code
    let slice_ptr = slice.as_mut_ptr();
    //@ array_inv::<std::mem::MaybeUninit<T>>();
    //@ slice_offset(slice_ptr, len, idx);
    //@ slice_offset(slice_ptr, len, idx + 1);
    //@ slice_suffix_span(slice_ptr, len, idx);
    //@ array_split(slice_ptr, idx);
    // ignore-tidy-undocumented-unsafe
    unsafe {
        if len > idx + 1 {
            //@ prepare_shift(slice_ptr + idx, len - idx, 1, true);
            //@ assert shift_window((slice_ptr + idx) as *u8, ?bytes, ?gap, ?count, true, false);
            //@ open shift_window((slice_ptr + idx) as *u8, bytes, gap, count, true, false);
            //@ if 0 < gap && gap < count { close exists::<i32>(gap); }
            ptr::copy(slice_ptr.add(idx), slice_ptr.add(idx + 1), len - idx - 1);
            //@ close shift_window((slice_ptr + idx) as *u8, bytes, gap, count, true, true);
            //@ join_shift_window((slice_ptr + idx) as *u8, bytes, gap, true);
            //@ btree_restore_shr(slice_ptr + idx, len - idx, 1, drop(idx, slots), bytes);
            //@ drop_append(1, take(1, drop(idx, slots)), take(len - idx - 1, drop(idx, slots)));
        }
        //@ if len == idx + 1 { take_0(drop(idx, slots)); drop_length(drop(idx, slots)); }
        //@ open array(slice_ptr + idx, len - idx, _);
        (*slice_ptr.add(idx)).write(val);
        //@ close array(slice_ptr + idx, len - idx, cons(std::mem::MaybeUninit::new(val), take(len - idx - 1, drop(idx, slots))));
    }
    //@ array_join(slice_ptr);
}//~allow_dead_code

/// Removes and returns a value from a slice of all initialized elements, leaving behind one
/// trailing uninitialized element.
///
/// # Safety
/// The slice has more than `idx` elements.
unsafe fn slice_remove<T>(slice: &mut [MaybeUninit<T>], idx: usize) -> T /*@ req idx < slice.len() &*& std::slice::data(slice)[..slice.len()] |-> ?slots &*& std::slice::valid_span(std::slice::data(slice), slice.len()) == true &*& slice.len() <= usize::MAX &*& (std::slice::data(slice) as pointer).address != 0 &*& nth(idx, slots).inner() == some(?val_out); @*//*@ ens result == val_out &*& std::slice::data(slice)[..slice.len()] |-> append(take(idx, slots), append(drop(idx + 1, slots), drop(slice.len() - 1, slots))); @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
    let len = slice.len();
    debug_assert!(idx < len);//~allow_dead_code
    let slice_ptr = slice.as_mut_ptr();
    //@ array_inv::<std::mem::MaybeUninit<T>>();
    //@ slice_offset(slice_ptr, len, idx);
    //@ slice_offset(slice_ptr, len, idx + 1);
    //@ slice_suffix_span(slice_ptr, len, idx);
    //@ array_split(slice_ptr, idx);
    //@ drop_n_plus_one(idx, slots);
    // ignore-tidy-undocumented-unsafe
    unsafe {
        //@ open array(slice_ptr + idx, len - idx, drop(idx, slots));
        //@ let tag = precreate_ref(slice_ptr + idx);
        //@ init_ref_readonly(tag, 1/2);
        let ret = (*slice_ptr.add(idx)).assume_init_read();
        //@ end_ref_readonly(tag);
        //@ merge_fractions points_to(slice_ptr + idx, _);
        //@ close array(slice_ptr + idx, len - idx, drop(idx, slots));
        //@ prepare_shift(slice_ptr + idx, len - idx, 1, false);
        //@ assert shift_window((slice_ptr + idx) as *u8, ?bytes, ?gap, ?count, false, false);
        //@ open shift_window((slice_ptr + idx) as *u8, bytes, gap, count, false, false);
        //@ if 0 < gap && gap < count { close exists::<i32>(gap); }
        ptr::copy(slice_ptr.add(idx + 1), slice_ptr.add(idx), len - idx - 1);
        //@ close shift_window((slice_ptr + idx) as *u8, bytes, gap, count, false, true);
        //@ join_shift_window((slice_ptr + idx) as *u8, bytes, gap, false);
        //@ btree_restore_shl(slice_ptr + idx, len - idx, 1, drop(idx, slots), bytes);
        //@ drop_shift(idx, 1, slots);
        //@ drop_shift(idx, len - idx - 1, slots);
        //@ array_join(slice_ptr);
        ret
    }//~allow_dead_code
}

/// Shifts the elements in a slice `distance` positions to the left.
///
/// # Safety
/// The slice has at least `distance` elements.
unsafe fn slice_shl<T>(slice: &mut [MaybeUninit<T>], distance: usize) /*@
    req std::slice::data(slice)[..slice.len()] |-> ?slots &*&
        std::slice::valid_span(std::slice::data(slice), slice.len()) == true &*&
        slice.len() <= usize::MAX &*&
        (std::slice::data(slice) as pointer).address != 0 &*&
        distance <= slice.len();
@*//*@
    ens std::slice::data(slice)[..slice.len()] |-> append(drop(distance, slots), drop(slice.len() - distance, slots));
@*//*@ on_unwind_ens false; @*/{
    let slice_ptr = slice.as_mut_ptr();
    //@ slice_offset(slice_ptr, slice.len(), distance);
    //@ prepare_shift(slice_ptr, slice.len(), distance, false);
    //@ assert shift_window(slice_ptr as *u8, ?bytes, ?gap, ?count, false, false);
    //@ open shift_window(slice_ptr as *u8, bytes, gap, count, false, false);
    //@ if 0 < gap && gap < count { close exists::<i32>(gap); }
    // ignore-tidy-undocumented-unsafe
    unsafe {
        ptr::copy(slice_ptr.add(distance), slice_ptr, slice.len() - distance);
    }
    //@ close shift_window(slice_ptr as *u8, bytes, gap, count, false, true);
    //@ join_shift_window(slice_ptr as *u8, bytes, gap, false);
    //@ btree_restore_shl(slice_ptr, slice.len(), distance, slots, bytes);
}

/// Shifts the elements in a slice `distance` positions to the right.
///
/// # Safety
/// The slice has at least `distance` elements.
unsafe fn slice_shr<T>(slice: &mut [MaybeUninit<T>], distance: usize) /*@
    req std::slice::data(slice)[..slice.len()] |-> ?slots &*&
        std::slice::valid_span(std::slice::data(slice), slice.len()) == true &*&
        slice.len() <= usize::MAX &*&
        (std::slice::data(slice) as pointer).address != 0 &*&
        distance <= slice.len();
@*//*@
    ens std::slice::data(slice)[..slice.len()] |-> append(take(distance, slots), take(slice.len() - distance, slots));
@*//*@ on_unwind_ens false; @*/{
    let slice_ptr = slice.as_mut_ptr();
    //@ slice_offset(slice_ptr, slice.len(), distance);
    //@ prepare_shift(slice_ptr, slice.len(), distance, true);
    //@ assert shift_window(slice_ptr as *u8, ?bytes, ?gap, ?count, true, false);
    //@ open shift_window(slice_ptr as *u8, bytes, gap, count, true, false);
    //@ if 0 < gap && gap < count { close exists::<i32>(gap); }
    // ignore-tidy-undocumented-unsafe
    unsafe {
        ptr::copy(slice_ptr, slice_ptr.add(distance), slice.len() - distance);
    }
    //@ close shift_window(slice_ptr as *u8, bytes, gap, count, true, true);
    //@ join_shift_window(slice_ptr as *u8, bytes, gap, true);
    //@ btree_restore_shr(slice_ptr, slice.len(), distance, slots, bytes);
}

/// Moves all values from a slice of initialized elements to a slice
/// of uninitialized elements, leaving behind `src` as all uninitialized.
/// Works like `dst.copy_from_slice(src)` but does not require `T` to be `Copy`.
#[requires(src.len() == dst.len())]
#[cfg_attr(kani, kani::modifies(dst))]
fn move_to_slice<T>(src: &mut [MaybeUninit<T>], dst: &mut [MaybeUninit<T>]) /*@
    req std::slice::data(src)[..src.len()] |-> ?from &*&
        std::slice::valid_span(std::slice::data(src), src.len()) == true &*&
        src.len() <= usize::MAX &*& (std::slice::data(src) as pointer).address != 0 &*&
        std::slice::data(dst)[..dst.len()] |-> ?to &*&
        std::slice::valid_span(std::slice::data(dst), dst.len()) == true &*&
        dst.len() <= usize::MAX &*& (std::slice::data(dst) as pointer).address != 0 &*&
        move_disjoint_ok::<T>(std::slice::data(src), std::slice::data(dst), src.len());
@*//*@
    ens src.len() == dst.len() &*&
        std::slice::data(src)[..src.len()] |-> from &*&
        std::slice::data(dst)[..dst.len()] |-> from;
@*//*@
    on_unwind_ens src.len() != dst.len() &*&
        std::slice::data(src)[..src.len()] |-> from &*&
        std::slice::data(dst)[..dst.len()] |-> to &*&
        move_disjoint_ok::<T>(std::slice::data(src), std::slice::data(dst), src.len());
@*/{
    assert!(src.len() == dst.len());
    //@ let sp = std::slice::data(src);
    //@ let dp = std::slice::data(dst);
    //@ open move_disjoint_ok::<T>(sp, dp, src.len());
    //@ btree_values_to_bytes(sp, src.len());
    //@ btree_values_to_bytes(dp, dst.len());
    //@ assert (sp as *u8)[..src.len() * std::mem::size_of::<T>()] |-?-> ?bytes;
    //@ assert (dp as *u8)[..dst.len() * std::mem::size_of::<T>()] |-?-> ?old;
    // ignore-tidy-undocumented-unsafe
    unsafe {
        ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), src.len());
    }
    //@ if src.len() * std::mem::size_of::<T>() == 0 { empty_slice_bytes_equal(bytes, old); }
    //@ btree_bytes_to_values(sp, from);
    //@ btree_bytes_to_values(dp, from);
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use core::cell::{Cell, UnsafeCell};

    use super::*;
    use crate::alloc::{AllocError, Global};

    type OwnedLeaf = NodeRef<marker::Owned, u8, u8, marker::Leaf>;
    type OwnedInternal = NodeRef<marker::Owned, u8, u8, marker::Internal>;

    const fn empty_leaf<K, V>() -> LeafNode<K, V> {
        LeafNode {
            parent: None,
            parent_idx: MaybeUninit::uninit(),
            len: 0,
            keys: [const { MaybeUninit::uninit() }; CAPACITY],
            vals: [const { MaybeUninit::uninit() }; CAPACITY],
        }
    }

    const fn empty_internal<K, V>() -> InternalNode<K, V> {
        InternalNode { data: empty_leaf(), edges: [const { MaybeUninit::uninit() }; CAPACITY + 1] }
    }

    fn borrow_leaf<K, V>(
        leaf: &mut LeafNode<K, V>,
    ) -> NodeRef<marker::Mut<'_>, K, V, marker::Leaf> {
        NodeRef { height: 0, node: NonNull::from_mut(leaf), _marker: PhantomData }
    }

    #[derive(Default)]
    struct TrackingAllocator {
        freed: Cell<Option<(NonNull<u8>, Layout)>>,
    }

    // SAFETY: Global handles allocation and deallocation. Bookkeeping does not affect live allocations.
    unsafe impl Allocator for TrackingAllocator {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            Global.allocate(layout)
        }

        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            // SAFETY: The caller provides a live allocation and its layout.
            unsafe { Global.deallocate(ptr, layout) };
            self.freed.set(Some((ptr, layout)));
        }
    }

    fn leaf_with_len(len: usize) -> OwnedLeaf {
        OwnedLeaf::from_new_leaf(Box::new(leaf_for_insertion(len)))
    }

    // Initialize exactly the live prefix in bulk, including when len is symbolic.
    fn leaf_for_insertion(len: usize) -> LeafNode<u8, u8> {
        assert!(len <= CAPACITY);
        let mut leaf = empty_leaf();
        let keys = kani::any::<[u8; CAPACITY]>();
        let vals = kani::any::<[u8; CAPACITY]>();
        // SAFETY: The arrays have the same capacity. The source bytes are initialized and the
        // destination prefixes are separate storage.
        unsafe {
            ptr::copy_nonoverlapping(keys.as_ptr(), leaf.keys.as_mut_ptr().cast(), len);
            ptr::copy_nonoverlapping(vals.as_ptr(), leaf.vals.as_mut_ptr().cast(), len);
        }
        leaf.len = len as u16;
        leaf
    }

    /// Constructs a leaf with a Kani-selected length in the complete legal range
    /// `0..=CAPACITY`. The owned node has a live allocation, a detached header,
    /// and exactly len initialized key/value slots.
    /// Key/value contents are symbolic; this helper is used for structural and memory-safety
    /// properties rather than position-sensitive content checks.
    fn verifier_leaf() -> (OwnedLeaf, usize) {
        let len = kani::any_where(|len: &usize| *len <= CAPACITY);
        (leaf_with_len(len), len)
    }

    /// Constructs a non-empty leaf with a Kani-selected length in `1..=CAPACITY`.
    /// A non-empty fixture is required by APIs such as `first_kv` and `last_kv`,
    /// whose precondition is that at least one key/value is initialized.
    fn verifier_nonempty_leaf() -> (OwnedLeaf, usize) {
        let len = kani::any_where(|len: &usize| *len > 0 && *len <= CAPACITY);
        (leaf_with_len(len), len)
    }

    fn internal_root_with_child<K, V, A: AllocatorClone>(
        child: Root<K, V>,
        alloc: A,
    ) -> NodeRef<marker::Owned, K, V, marker::Internal> {
        let height = child.height + 1;
        // SAFETY: The fixture initializes the first edge before using the internal node.
        let mut parent = unsafe { InternalNode::new(alloc) };
        parent.edges[0].write(child.node);
        let (parent, _alloc) = Box::into_non_null_with_allocator(parent);
        let mut parent = NodeRef::from_internal(parent, height);
        parent.borrow_mut().first_edge().correct_parent_link();
        parent
    }

    // Use disjoint leaf subobjects for proofs that only relink the existing children. They live
    // through the whole call. Operations that deallocate a child must first give that edge a
    // separately allocated node.
    fn internal_with_borrowed_children<'a, K: kani::Arbitrary + Copy, V: kani::Arbitrary + Copy>(
        parent: &'a mut InternalNode<K, V>,
        children: &'a mut [LeafNode<K, V>; CAPACITY + 1],
        len: usize,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
        assert!(len <= CAPACITY);
        const { assert!(CAPACITY == 11) };
        let keys = kani::any::<[K; CAPACITY]>();
        let vals = kani::any::<[V; CAPACITY]>();
        let parent = NonNull::from_mut(parent);
        let parent_ptr = parent.as_ptr();
        let child_ptr = children.as_mut_ptr();
        let link_child = move |i: usize| {
            // SAFETY: Each call initializes a distinct live child and a distinct edge in the
            // separately borrowed parent.
            unsafe {
                let child = &mut *child_ptr.add(i);
                child.parent = Some(parent);
                child.parent_idx.write(i as u16);
                (*parent_ptr).edges[i].write(NonNull::from_mut(child));
            }
        };
        link_child(0);
        macro_rules! initialize_entries {
            ($($i:literal),*) => {
                $(if $i < len {
                    // SAFETY: The parent is live and exclusively borrowed by the fixture.
                    let data = unsafe { &mut (*parent_ptr).data };
                    data.keys[$i].write(keys[$i]);
                    data.vals[$i].write(vals[$i]);
                    link_child($i + 1);
                })*
            };
        }
        initialize_entries!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10);
        // SAFETY: All live key, value, and edge slots of the owned parent storage are initialized.
        unsafe { (*parent_ptr).data.len = len as u16 };
        NodeRef::from_internal(parent, 1)
    }

    pub(super) fn ascend_link<BorrowType, K, V, Type>(
        node: &NodeRef<BorrowType, K, V, Type>,
    ) -> Option<(NonNull<InternalNode<K, V>>, usize)> {
        let child = NodeRef::as_leaf_ptr(node);
        // SAFETY: The precondition checks the child and, if attached, the backlink index.
        unsafe { (*child).parent.map(|parent| (parent, (*child).parent_idx.assume_init().into())) }
    }

    pub(super) fn can_ascend<BorrowType, K, V, Type>(
        node: &NodeRef<BorrowType, K, V, Type>,
    ) -> bool {
        let child = NodeRef::as_leaf_ptr(node);
        // SAFETY: `ascend` only reads `parent` (and `parent_idx` when attached); checking
        // raw field addresses avoids forming intermediate references or claiming whole-node
        // dereference under `ValMut`.
        unsafe {
            child.is_aligned()
                && core::ub_checks::can_dereference(&raw const (*child).parent)
                && ((*child).parent.is_none()
                    || (node.height < usize::MAX
                        && core::ub_checks::can_dereference(
                            (&raw const (*child).parent_idx).cast::<u16>(),
                        )))
        }
    }

    pub(super) fn can_split_leaf_data<K, V, Type>(
        node: &NodeRef<marker::Mut<'_>, K, V, Type>,
        pivot: usize,
        destination: &LeafNode<K, V>,
    ) -> bool {
        let source = NodeRef::as_leaf_ptr(node);
        // Both split callers allocate a fresh node for the destination.
        // SAFETY: Once the leaf prefix is accessible and the pivot is in range, its key and
        // value slot addresses can be checked as pointers to initialized K and V.
        unsafe {
            core::ub_checks::can_write(source)
                && core::ub_checks::can_dereference(source)
                && !core::ub_checks::same_allocation(source, ptr::from_ref(destination))
                && pivot < node.len()
                && node.len() <= CAPACITY
                && core::ub_checks::can_dereference((*source).keys[pivot].as_ptr())
                && core::ub_checks::can_dereference((*source).vals[pivot].as_ptr())
        }
    }

    // Relinking uses only the initialized edge and the child's LeafNode prefix. The child can
    // be a leaf or an internal node, and its old backlink is allowed to be stale.
    pub(super) fn can_relink<K, V>(
        node: &NodeRef<marker::Mut<'_>, K, V, marker::Internal>,
        idx: usize,
    ) -> bool {
        let ptr = NodeRef::as_internal_ptr(node);
        node.height() > 0
            && core::ub_checks::can_dereference(ptr)
            && idx <= node.len()
            && node.len() <= CAPACITY
            // SAFETY: The parent is accessible and idx is within its edge array.
            && core::ub_checks::can_dereference(unsafe { (*ptr).edges[idx].as_ptr() })
            && core::ub_checks::can_write(relink_child(node, idx))
    }

    pub(super) fn relink_child<K, V>(
        node: &NodeRef<marker::Mut<'_>, K, V, marker::Internal>,
        idx: usize,
    ) -> *mut LeafNode<K, V> {
        let ptr = NodeRef::as_internal_ptr(node);
        // SAFETY: The contract checks that the internal node and the selected edge are valid.
        unsafe { (*ptr).edges[idx].assume_init_read().as_ptr() }
    }

    pub(super) fn has_parent_link<K, V>(
        child: *const LeafNode<K, V>,
        parent: NonNull<InternalNode<K, V>>,
        idx: usize,
    ) -> bool {
        core::ub_checks::can_dereference(child)
            // SAFETY: The child is live, and a present backlink includes an initialized index.
            && unsafe {
                (*child).parent == Some(parent)
                    && usize::from((*child).parent_idx.assume_init()) == idx
            }
    }

    #[kani::proof_for_contract(
        Handle::<NodeRef<marker::Mut<'_>, u8, u8, marker::Internal>, marker::Edge>::correct_parent_link
    )]
    fn harness_correct_parent_link() {
        check_parent_link_contract::<u8, u8>();
    }

    #[kani::proof_for_contract(
        Handle::<NodeRef<marker::Mut<'_>, (), (), marker::Internal>, marker::Edge>::correct_parent_link
    )]
    fn harness_correct_parent_link_unit() {
        check_parent_link_contract::<(), ()>();
    }

    fn check_parent_link_contract<K, V>() {
        let len = kani::any_where(|len: &usize| *len <= CAPACITY);
        let idx = kani::any_where(|idx: &usize| *idx <= len);
        let height = kani::any_where(|h: &usize| *h > 0);
        let child = NodeRef::<marker::Owned, K, V, marker::Leaf>::new_leaf(Global);
        // SAFETY: Only the selected edge is required by the single-edge repair contract.
        let mut parent = unsafe { InternalNode::new(Global) };
        parent.data.len = len as u16;
        parent.edges[idx].write(child.node);
        let parent_ptr = NonNull::from_mut(&mut *parent);
        let parent = NodeRef::from_internal(parent_ptr, height);
        // SAFETY: The chosen index is in the initialized edge prefix.
        unsafe { Handle::new_edge(parent, idx) }.correct_parent_link();
        assert!(has_parent_link(child.node.as_ptr(), parent_ptr, idx));
        kani::cover(idx == CAPACITY && height > 1, "relink the last edge above the leaf level");
    }

    // Checks the usize instance of the conversions used by the VeriFast root proof.
    #[kani::proof]
    fn harness_new_internal_height_conversion() {
        let height: usize = kani::any();
        match NonZero::new(height) {
            None => {
                assert_eq!(height, 0);
                kani::cover(true, "zero has no NonZero representation");
            }
            Some(nonzero) => {
                assert_ne!(height, 0);
                let converted: usize = nonzero.into();
                assert_eq!(converted, height);
                // SAFETY: This branch establishes that height is nonzero.
                let unchecked = unsafe { NonZero::new_unchecked(height) };
                assert_eq!(usize::from(unchecked), height);
                kani::cover(height == usize::MAX, "round-trip the largest representable height");
            }
        }
    }

    // The shared loop proof also uses the production inclusive iterator. Its specification
    // covers ranges whose end is below usize::MAX, including the empty state after returning
    // the last item.
    #[kani::proof]
    fn harness_relink_inclusive_range_next() {
        let start = kani::any::<usize>();
        let end = kani::any_where(|end: &usize| *end < usize::MAX);
        let range = start..=end;
        let mut iter = IntoIterator::into_iter(range.clone());
        assert_eq!(iter, range);
        if start <= end {
            assert_eq!(iter.next(), Some(start));
            assert_eq!(iter, start + 1..=end);
        } else {
            assert_eq!(iter.next(), None);
            assert_eq!(iter, range);
        }
        kani::cover(start == end && end == CAPACITY, "yield the last valid child edge");
        kani::cover(start > end, "an empty range leaves the iterator unchanged");
    }

    fn assert_edge_child(
        parent: NodeRef<marker::Immut<'_>, u8, u8, marker::Internal>,
        idx: usize,
        expected: BoxedNode<u8, u8>,
    ) {
        assert!(idx <= parent.len());
        // SAFETY: The assertions in the caller establish the initialized edge prefix.
        let child = unsafe { Handle::new_edge(parent, idx) }.descend();
        assert_eq!(child.node, expected);
        assert_eq!(child.height(), parent.height() - 1);
        let backlink = child.ascend().ok().unwrap();
        assert_eq!(backlink.idx(), idx);
        assert_eq!(backlink.into_node().node, parent.node);
    }

    // Harness for `LeafNode::init`.
    #[kani::proof_for_contract(LeafNode::init)]
    fn harness_leaf_node_init() {
        let mut leaf = Box::<LeafNode<u8, u8>, _>::new_uninit_in(Global);
        unsafe {
            LeafNode::init(leaf.as_mut_ptr());
            kani::cover(true, "LeafNode::init was called");
        }
    }

    // Harness for `LeafNode::new`.
    #[kani::proof]
    fn harness_leaf_node_new() {
        let leaf = LeafNode::<u8, u8>::new(Global);
        assert!(leaf.parent.is_none());
        assert_eq!(leaf.len, 0);
        kani::cover(true, "LeafNode::new returned an initialized empty leaf");
    }

    // Harness for `InternalNode::new`.
    //
    // `InternalNode::new` initializes only the embedded `LeafNode` portion. The
    // edge array intentionally remains `MaybeUninit`; this harness therefore
    // checks the initialized metadata and does not read any edge slot.
    #[kani::proof]
    fn harness_internal_node_new() {
        let node = unsafe { InternalNode::<u8, u8>::new(Global) };

        assert!(node.data.parent.is_none());
        assert_eq!(node.data.len, 0);
        kani::cover(true, "InternalNode::new returned initialized metadata");
    }

    // Harness for `NodeRef::as_internal_mut`.
    #[kani::proof]
    fn harness_node_ref_as_internal_mut() {
        let len = kani::any_where(|n: &usize| *n <= CAPACITY);
        let mut parent = empty_internal::<u8, u8>();
        let mut children = [const { empty_leaf() }; CAPACITY + 1];
        let mut internal_view = internal_with_borrowed_children(&mut parent, &mut children, len);
        let node = internal_view.as_internal_mut();
        assert_eq!(node.data.len, len as u16);
        kani::cover(len == 0, "as_internal_mut checked an empty internal node");
        kani::cover(len == CAPACITY, "as_internal_mut checked a full internal node");
    }

    // Harness for `NodeRef::len`.
    #[kani::proof]
    fn harness_node_ref_len() {
        let (root, len) = verifier_leaf();
        assert_eq!(root.len(), len);
        kani::cover(len == 0, "len checked an empty leaf");
        kani::cover(len == CAPACITY, "len checked a full leaf");

        let mut parent = empty_internal::<u8, u8>();
        let mut children = [const { empty_leaf() }; CAPACITY + 1];
        let root = internal_with_borrowed_children(&mut parent, &mut children, len);
        assert_eq!(root.len(), len);
        kani::cover(len == 0, "len checked the prefix of an empty internal node");
        kani::cover(len == CAPACITY, "len checked the prefix of a full internal node");
    }

    // Harness for `NodeRef::first_edge`.
    #[kani::proof]
    fn harness_node_ref_first_edge() {
        let (root, len) = verifier_leaf();
        let edge = root.first_edge();
        assert_eq!(edge.idx(), 0);
        kani::cover(len == 0, "first_edge checked an empty leaf");
        kani::cover(len == CAPACITY, "first_edge checked a full leaf");
    }

    // Harness for `NodeRef::last_edge`.
    #[kani::proof]
    fn harness_node_ref_last_edge() {
        let (root, len) = verifier_leaf();
        let edge = root.last_edge();
        assert_eq!(edge.idx(), len);
        kani::cover(len == 0, "last_edge checked an empty leaf");
        kani::cover(len == CAPACITY, "last_edge checked a full leaf");
    }

    // Harness for `NodeRef::first_kv`.
    #[kani::proof]
    fn harness_node_ref_first_kv() {
        let (root, len) = verifier_nonempty_leaf();
        let kv = root.first_kv();
        assert_eq!(kv.idx(), 0);
        kani::cover(len == 1, "first_kv checked a one-element leaf");
        kani::cover(len == CAPACITY, "first_kv checked a full leaf");
    }

    // Harness for `NodeRef::last_kv`.
    #[kani::proof]
    fn harness_node_ref_last_kv() {
        let (root, len) = verifier_nonempty_leaf();
        let kv = root.last_kv();
        assert_eq!(kv.idx(), len - 1);
        kani::cover(len == 1, "last_kv checked a one-element leaf");
        kani::cover(len == CAPACITY, "last_kv checked a full leaf");
    }

    // The empty modifies set checks that following either kind of backlink leaves the tree alone.
    #[kani::proof_for_contract(NodeRef::<marker::Mut<'_>, u8, u8, marker::LeafOrInternal>::ascend)]
    fn harness_node_ref_ascend_contract() {
        let attached = kani::any::<bool>();
        let height = kani::any_where(|h: &usize| !attached || *h < usize::MAX);
        let len = kani::any_where(|n: &u16| usize::from(*n) <= CAPACITY);
        let idx = kani::any_where(|i: &u16| *i <= len);
        let mut leaf = empty_leaf();
        let mut internal = empty_internal();
        let data = if height == 0 { &mut leaf } else { &mut internal.data };
        let mut parent = empty_internal();
        let parent_ptr = NonNull::from_mut(&mut parent);
        if attached {
            parent.data.len = len;
            parent.edges[usize::from(idx)].write(NonNull::from_mut(data));
            data.parent = Some(parent_ptr);
            data.parent_idx.write(idx);
        }
        let mut child = borrow_leaf::<u8, u8>(data).forget_type();
        child.height = height;
        let result = child.ascend();
        kani::cover(!attached && result.is_err(), "ascend from a detached root");
        kani::cover(
            attached && height > 0 && usize::from(idx) == CAPACITY && result.is_ok(),
            "ascend from the last internal child of a full node",
        );
    }

    // Harness for `NodeRef::into_leaf`.
    #[kani::proof]
    fn harness_node_ref_into_leaf() {
        let (root, len) = verifier_leaf();
        let leaf = root.reborrow().into_leaf();
        assert_eq!(leaf.len as usize, len);
        kani::cover(len == 0, "into_leaf checked an empty leaf");
        kani::cover(len == CAPACITY, "into_leaf checked a full leaf");
    }

    // Harness for `NodeRef::keys`.
    #[kani::proof]
    fn harness_node_ref_keys() {
        let (root, len) = verifier_leaf();
        let view = root.reborrow();
        let keys = view.keys();
        assert_eq!(keys.len(), len);
        if len > 0 {
            let idx = kani::any_where(|i: &usize| *i < len);
            assert!(ptr::eq(&keys[idx], view.into_leaf().keys[idx].as_ptr()));
        }
        kani::cover(len == 0, "keys checked an empty leaf");
        kani::cover(len == CAPACITY, "keys checked a full leaf");
    }

    // Harness for `NodeRef::as_leaf_mut`.
    #[kani::proof]
    fn harness_node_ref_as_leaf_mut() {
        let (mut root, len) = verifier_leaf();
        let mut view = root.borrow_mut();
        let leaf = view.as_leaf_mut();
        assert_eq!(leaf.len as usize, len);
        kani::cover(len == 0, "as_leaf_mut checked an empty leaf");
        kani::cover(len == CAPACITY, "as_leaf_mut checked a full leaf");
    }

    // Harness for `NodeRef::into_leaf_mut`.
    #[kani::proof]
    fn harness_node_ref_into_leaf_mut() {
        let (mut root, len) = verifier_leaf();
        let view = root.borrow_mut();
        let leaf = view.into_leaf_mut();
        assert_eq!(leaf.len as usize, len);
        kani::cover(len == 0, "into_leaf_mut checked an empty leaf");
        kani::cover(len == CAPACITY, "into_leaf_mut checked a full leaf");
    }

    // Harness for `NodeRef::as_leaf_dying`.
    #[kani::proof]
    fn harness_node_ref_as_leaf_dying() {
        let (mut root, len) = verifier_leaf();
        let mut dying = root.into_dying();
        let leaf = dying.as_leaf_dying();
        assert_eq!(leaf.len as usize, len);
        kani::cover(len == 0, "as_leaf_dying checked an empty leaf");
        kani::cover(len == CAPACITY, "as_leaf_dying checked a full leaf");
    }

    // Harness for `NodeRef::pop_internal_level`.
    #[kani::proof]
    fn harness_node_ref_pop_internal_level() {
        let height = kani::any_where(|height: &usize| *height > 0);
        let (leaf, _) = verifier_leaf();
        let leaf = leaf.forget_type();
        let mut child =
            if height == 1 { leaf } else { internal_root_with_child(leaf, Global).forget_type() };
        // Pop reads the first edge and clears the retained child's backlink.
        child.height = height - 1;
        let child_ptr = child.node;
        let child_len = child.len();
        let mut root = internal_root_with_child(child, Global).forget_type();
        root.pop_internal_level(Global);
        assert_eq!(root.node, child_ptr);
        assert_eq!(root.height(), height - 1);
        assert_eq!(root.len(), child_len);
        assert!(root.reborrow().ascend().is_err());
        kani::cover(height == 1, "pop an internal root above a leaf");
        kani::cover(height == usize::MAX, "pop an internal root above an internal child");
    }

    // Harness for `NodeRef::push`.
    #[kani::proof]
    fn harness_node_ref_push() {
        let (mut root, _) = verifier_leaf();
        let before = root.len();
        if before < CAPACITY {
            let (key, val) = kani::any::<(u8, u8)>();
            let inserted = root.borrow_mut().push(key, val);
            assert_eq!(root.len(), before + 1);
            let (stored_key, stored_val) = root.reborrow().last_kv().into_kv();
            assert!(ptr::eq(inserted, stored_val));
            assert_eq!((*stored_key, *stored_val), (key, val));
            kani::cover(before == 0, "push checked insertion into an empty leaf");
            kani::cover(before == CAPACITY - 1, "push checked insertion into a nearly full leaf");
        }
    }

    #[kani::proof]
    fn harness_node_ref_push_internal() {
        let len = kani::any_where(|n: &usize| *n < CAPACITY);
        let height = kani::any_where(|h: &usize| *h > 0);
        let leaf = OwnedLeaf::new_leaf(Global).forget_type();
        let mut incoming =
            if height == 1 { leaf } else { internal_root_with_child(leaf, Global).forget_type() };
        // Push reads only the incoming root and writes its backlink.
        incoming.height = height - 1;
        let child = incoming.node;
        let mut storage = empty_internal();
        let mut children = [const { empty_leaf() }; CAPACITY + 1];
        let mut parent = internal_with_borrowed_children(&mut storage, &mut children, len);
        parent.height = height;
        let (key, val) = kani::any();
        parent.push(key, val, incoming);

        let parent = parent.reborrow();
        assert_eq!(parent.len(), len + 1);
        assert_eq!(parent.last_kv().into_kv(), (&key, &val));
        assert_edge_child(parent, len + 1, child);
        kani::cover(len + 1 == CAPACITY, "push into the last available internal slot");
        kani::cover(height > 1, "push a subtree into an internal node");
    }

    // Harness for `Handle::left_edge`.
    #[kani::proof]
    fn harness_handle_left_edge() {
        let (root, len) = verifier_nonempty_leaf();
        let idx = kani::any_where(|i: &usize| *i < len);
        // SAFETY: idx identifies an initialized KV.
        let edge = unsafe { Handle::new_kv(root.reborrow(), idx) }.left_edge();
        assert_eq!(edge.idx(), idx);
        assert_eq!(edge.into_node().node, root.node);
        kani::cover(idx + 1 == CAPACITY, "left_edge from the last KV of a full node");
    }

    // Harness for `Handle::right_edge`.
    #[kani::proof]
    fn harness_handle_right_edge() {
        let (root, len) = verifier_nonempty_leaf();
        let idx = kani::any_where(|i: &usize| *i < len);
        // SAFETY: idx identifies an initialized KV.
        let edge = unsafe { Handle::new_kv(root.reborrow(), idx) }.right_edge();
        assert_eq!(edge.idx(), idx + 1);
        assert_eq!(edge.into_node().node, root.node);
        kani::cover(idx + 1 == CAPACITY, "right_edge from the last KV of a full node");
    }

    // Harness for `Handle::left_kv`.
    #[kani::proof]
    fn harness_handle_left_kv() {
        let (root, len) = verifier_leaf();
        let idx = kani::any_where(|i: &usize| *i <= len);
        // SAFETY: Leaves have an edge at every position from 0 through len.
        match unsafe { Handle::new_edge(root.reborrow(), idx) }.left_kv() {
            Ok(kv) => {
                assert!(idx > 0);
                assert_eq!(kv.idx(), idx - 1);
                assert_eq!(kv.into_node().node, root.node);
                kani::cover(idx == len, "left_kv succeeds at the last edge");
            }
            Err(edge) => {
                assert_eq!(idx, 0);
                assert_eq!(edge.idx(), idx);
                assert_eq!(edge.into_node().node, root.node);
                kani::cover(len == 0, "left_kv returns the edge of an empty node");
            }
        }
    }

    // Harness for `Handle::right_kv`.
    #[kani::proof]
    fn harness_handle_right_kv() {
        let (root, len) = verifier_leaf();
        let idx = kani::any_where(|i: &usize| *i <= len);
        // SAFETY: Leaves have an edge at every position from 0 through len.
        match unsafe { Handle::new_edge(root.reborrow(), idx) }.right_kv() {
            Ok(kv) => {
                assert!(idx < len);
                assert_eq!(kv.idx(), idx);
                assert_eq!(kv.into_node().node, root.node);
                kani::cover(idx == 0, "right_kv succeeds at the first edge");
            }
            Err(edge) => {
                assert_eq!(idx, len);
                assert_eq!(edge.idx(), idx);
                assert_eq!(edge.into_node().node, root.node);
                kani::cover(len == CAPACITY, "right_kv returns the last edge of a full node");
            }
        }
    }

    // Harness for `Handle::descend`.
    #[kani::proof]
    fn harness_handle_descend() {
        let len = kani::any_where(|n: &usize| *n <= CAPACITY);
        let mut parent = empty_internal::<u8, u8>();
        let mut children = [const { empty_leaf() }; CAPACITY + 1];
        let internal = internal_with_borrowed_children(&mut parent, &mut children, len);
        let idx = kani::any_where(|i: &usize| *i <= len);
        let child_ptr = relink_child(&internal, idx);
        // SAFETY: The fixture initializes each edge up to and including len.
        let edge = unsafe { Handle::new_edge(internal.reborrow(), idx) }.forget_node_type();
        let ForceResult::Internal(edge) = edge.force() else {
            panic!("the edge belongs to an internal node");
        };
        assert_eq!(edge.idx(), idx);
        let descended = edge.descend();
        assert_eq!(descended.height(), 0);
        assert_eq!(descended.node.as_ptr(), child_ptr);
        kani::cover(idx == CAPACITY, "descend through the last edge of a full node");
    }

    #[kani::proof]
    fn harness_consider_for_balancing() {
        let len = kani::any_where(|n: &usize| 0 < *n && *n <= CAPACITY);
        let idx = kani::any_where(|i: &usize| *i < len);
        let mut storage = empty_internal::<u8, u8>();
        let mut children = [const { empty_leaf() }; CAPACITY + 1];
        let parent = internal_with_borrowed_children(&mut storage, &mut children, len);
        let parent_ptr = parent.node;
        let left = relink_child(&parent, idx);
        let right = relink_child(&parent, idx + 1);

        // SAFETY: The separator and both adjacent edges belong to the active prefix.
        let context = unsafe { Handle::new_kv(parent, idx) }.consider_for_balancing();
        assert_eq!((context.parent.node.node, context.parent.idx()), (parent_ptr, idx));
        assert_eq!(context.left_child.node.as_ptr(), left);
        assert_eq!(context.right_child.node.as_ptr(), right);
        kani::cover(idx == 0, "balance around the first separator");
        kani::cover(idx + 1 == CAPACITY, "balance around the last separator of a full node");
    }

    #[kani::proof]
    fn harness_choose_parent_kv() {
        let len = kani::any_where(|n: &usize| 0 < *n && *n <= CAPACITY);
        let idx = kani::any_where(|i: &usize| *i <= len);
        let attached = kani::any::<bool>();
        let mut detached = empty_leaf::<u8, u8>();
        let mut parent = empty_internal();
        let mut children = [const { empty_leaf() }; CAPACITY + 1];
        let parent = internal_with_borrowed_children(&mut parent, &mut children, len);
        let parent_ptr = parent.node;
        let separator = idx.saturating_sub(1);
        // SAFETY: The separator and both adjacent edges belong to the active prefix.
        let (left, right) = unsafe {
            let kv = Handle::new_kv(parent.reborrow(), separator);
            (kv.left_edge().descend().node, kv.right_edge().descend().node)
        };
        let child = if attached {
            // SAFETY: idx selects an initialized edge, and no shared view remains live.
            unsafe { Handle::new_edge(parent, idx) }.descend()
        } else {
            borrow_leaf(&mut detached).forget_type()
        };
        let original = child.node;

        let context = match child.choose_parent_kv() {
            Ok(LeftOrRight::Left(context)) => {
                assert!(attached && idx > 0);
                context
            }
            Ok(LeftOrRight::Right(context)) => {
                assert!(attached && idx == 0);
                context
            }
            Err(root) => {
                assert!(!attached && root.node == original);
                kani::cover(!attached, "a detached root has no parent separator");
                return;
            }
        };
        assert_eq!((context.parent.node.node, context.parent.idx()), (parent_ptr, separator));
        assert_eq!((context.left_child.node, context.right_child.node), (left, right));
        kani::cover(idx == 0, "choose the separator to the right of the first child");
        kani::cover(idx == CAPACITY, "choose the separator to the left of the last child");
    }

    // Harness for `Handle::into_kv`.
    #[kani::proof]
    fn harness_handle_into_kv() {
        let (root, len) = verifier_nonempty_leaf();
        let idx = kani::any_where(|i: &usize| *i < len);
        let leaf = root.reborrow().into_leaf();
        // SAFETY: idx is in the initialized prefix of both arrays.
        let (key, value) = unsafe { Handle::new_kv(root.reborrow(), idx) }.into_kv();
        assert!(ptr::eq(key, leaf.keys[idx].as_ptr()));
        assert!(ptr::eq(value, leaf.vals[idx].as_ptr()));
        kani::cover(idx + 1 == CAPACITY, "into_kv reads the last pair of a full node");
    }

    // Harness for `Handle::key_mut`.
    #[kani::proof]
    fn harness_handle_key_mut() {
        let (mut root, len) = verifier_nonempty_leaf();
        let idx = kani::any_where(|i: &usize| *i < len);
        let key = kani::any();
        // SAFETY: idx is in the initialized prefix.
        *unsafe { Handle::new_kv(root.borrow_mut(), idx) }.key_mut() = key;
        assert_eq!(root.reborrow().keys()[idx], key);
        kani::cover(idx + 1 == CAPACITY, "key_mut writes the last key of a full node");
    }

    // Harness for `Handle::into_val_mut`.
    #[kani::proof]
    fn harness_handle_into_val_mut() {
        let (mut root, len) = verifier_nonempty_leaf();
        let idx = kani::any_where(|i: &usize| *i < len);
        let val = kani::any();
        // SAFETY: idx is in the initialized prefix.
        *unsafe { Handle::new_kv(root.borrow_mut(), idx) }.into_val_mut() = val;
        // SAFETY: The same slot remains initialized after writing a value through it.
        assert_eq!(unsafe { root.reborrow().into_leaf().vals[idx].assume_init() }, val);
        kani::cover(idx + 1 == CAPACITY, "into_val_mut writes the last value of a full node");
    }

    // Harness for `Handle::into_kv_mut`.
    #[kani::proof]
    fn harness_handle_into_kv_mut() {
        let (mut root, len) = verifier_nonempty_leaf();
        let idx = kani::any_where(|i: &usize| *i < len);
        // SAFETY: Both slots at idx are initialized and uniquely borrowed.
        let (key, value) = unsafe { Handle::new_kv(root.borrow_mut(), idx) }.into_kv_mut();
        *key = 1;
        *value = 2;
        assert_eq!((*key, *value), (1, 2));
        kani::cover(idx + 1 == CAPACITY, "into_kv_mut writes both fields of the last pair");
    }

    // Harness for `Handle::into_kv_valmut`.
    #[kani::proof]
    fn harness_handle_into_kv_valmut() {
        let len = kani::any_where(|n: &usize| (2..=CAPACITY).contains(n));
        let mut root = leaf_with_len(len);
        let first = kani::any_where(|i: &usize| *i < len);
        let second = kani::any_where(|i: &usize| *i < len && *i != first);
        let first_key = root.reborrow().keys()[first];
        let second_key = root.reborrow().keys()[second];
        let view = root.borrow_valmut();
        // SAFETY: As in IterMut, duplicate the view only to visit two distinct initialized slots.
        let (key1, val1) = unsafe { Handle::new_kv(ptr::read(&view), first) }.into_kv_valmut();
        // SAFETY: second is initialized and distinct from the outstanding value reference.
        let (key2, val2) = unsafe { Handle::new_kv(view, second) }.into_kv_valmut();
        *val1 = 1;
        *val2 = 2;
        assert_eq!((*key1, *key2), (first_key, second_key));
        assert_eq!((*val1, *val2), (1, 2));
        kani::cover(first + 1 == CAPACITY && second == 0, "two value references coexist");
    }

    // Harness for `Handle::kv_mut`.
    #[kani::proof]
    fn harness_handle_kv_mut() {
        let (mut root, len) = verifier_nonempty_leaf();
        let idx = kani::any_where(|i: &usize| *i < len);
        // SAFETY: idx is in the initialized prefix.
        let mut handle = unsafe { Handle::new_kv(root.borrow_mut(), idx) };
        let (key, value) = handle.kv_mut();
        *key = 1;
        *value = 2;
        assert_eq!((*key, *value), (1, 2));
        let (key, value) = handle.reborrow().into_kv();
        assert_eq!((*key, *value), (1, 2));
        kani::cover(idx + 1 == CAPACITY, "kv_mut writes both fields of the last pair");
    }

    #[kani::proof]
    fn harness_handle_into_key_val() {
        let (leaf, len) = verifier_nonempty_leaf();
        let idx = kani::any_where(|i: &usize| *i < len);
        // SAFETY: idx selects an initialized pair in both views. The shared view ends before
        // moving the pair, and the dying node is never accessed again.
        let (key, value) = unsafe { Handle::new_kv(leaf.reborrow(), idx) }.into_kv();
        let expected = (*key, *value);
        let dying = leaf.into_dying();
        let actual = unsafe { Handle::new_kv(dying, idx).into_key_val() };
        assert_eq!(actual, expected);
        kani::cover(len == CAPACITY && idx == len - 1, "extract the final pair of a full node");
    }

    #[kani::proof]
    fn harness_handle_remove_leaf() {
        let (mut leaf, len) = verifier_nonempty_leaf();
        let idx = kani::any_where(|i: &usize| *i < len);
        // SAFETY: Both handles selected below refer to initialized pairs.
        let (expected, next) = unsafe {
            let view = leaf.reborrow();
            let (key, val) = Handle::new_kv(view, idx).forget_node_type().into_kv();
            let next = (idx + 1 < len).then(|| {
                let (key, val) = Handle::new_kv(view, idx + 1).into_kv();
                (*key, *val)
            });
            ((*key, *val), next)
        };

        let leaf_ptr = leaf.node;
        // SAFETY: The removed KV was initialized by the fixture.
        let (removed, edge) = unsafe { Handle::new_kv(leaf.borrow_mut(), idx) }.remove();
        let edge = edge.forget_node_type();
        // SAFETY: The edge returned by leaf removal still points into the leaf.
        let edge = unsafe { edge.cast_to_leaf_unchecked() };
        assert_eq!(removed, expected);
        assert_eq!(edge.idx(), idx);
        assert_eq!(edge.node.node, leaf_ptr);
        assert_eq!(edge.reborrow().into_node().len(), len - 1);
        if let Some(next) = next {
            let (key, val) = edge.reborrow().right_kv().ok().unwrap().into_kv();
            assert_eq!((*key, *val), next);
        }
        kani::cover(idx == 0 && len == CAPACITY, "remove shifts the longest leaf suffix");
        kani::cover(idx + 1 == len, "remove returns the last edge");
    }

    #[kani::proof]
    fn harness_deallocate_leaf_root() {
        let alloc = TrackingAllocator::default();
        let root = OwnedLeaf::new_leaf(&alloc).forget_type().into_dying();
        let ptr = root.node;
        // SAFETY: The empty node was allocated by alloc and has no live handles.
        let parent = unsafe { root.deallocate_and_ascend(&alloc) };
        assert!(parent.is_none());
        assert_eq!(alloc.freed.get(), Some((ptr.cast(), Layout::new::<LeafNode<u8, u8>>())));
        kani::cover(parent.is_none(), "deallocate a leaf root without a parent");
    }

    #[kani::proof]
    fn harness_deallocate_attached_child() {
        let internal = kani::any::<bool>();
        let alloc = TrackingAllocator::default();
        let leaf = OwnedLeaf::new_leaf(&alloc).forget_type();
        let child =
            if internal { internal_root_with_child(leaf, &alloc).forget_type() } else { leaf };
        let child_ptr = child.node;
        let parent = internal_root_with_child(child, &alloc).into_dying();
        let parent_ptr = parent.node;
        let child = parent.first_edge().descend();
        // SAFETY: The child came from alloc, and the proof uses only the parent after freeing it.
        let edge = unsafe { child.deallocate_and_ascend(&alloc) }.unwrap();
        assert_eq!((edge.node.node, edge.idx()), (parent_ptr, 0));
        let layout = if internal {
            Layout::new::<InternalNode<u8, u8>>()
        } else {
            Layout::new::<LeafNode<u8, u8>>()
        };
        assert_eq!(alloc.freed.get(), Some((child_ptr.cast(), layout)));
        kani::cover(internal, "deallocate an internal node and recover the parent edge");
        kani::cover(!internal, "deallocate a leaf and recover the parent edge");
    }

    #[kani::proof]
    fn harness_move_suffix_projections() {
        let len = kani::any_where(|n: &usize| *n <= CAPACITY);
        let cut = kani::any_where(|i: &usize| *i <= len);
        let height = kani::any_where(|h: &usize| *h > 0);
        let mut storage = empty_internal::<u8, u8>();
        let mut children = [const { empty_leaf() }; CAPACITY + 1];
        let mut source = internal_with_borrowed_children(&mut storage, &mut children, len);
        source.height = height;
        let base = NodeRef::as_internal_ptr(&source);
        // SAFETY: The internal allocation is live and all these addresses lie in its storage.
        let (key_base, val_base, edge_base, length) = unsafe {
            (
                (&raw const (*base).data.keys).cast::<MaybeUninit<u8>>(),
                (&raw const (*base).data.vals).cast::<MaybeUninit<u8>>(),
                (&raw const (*base).edges).cast::<MaybeUninit<BoxedNode<u8, u8>>>(),
                &raw const (*base).data.len,
            )
        };
        let moved = len - cut;

        // SAFETY: The handle selects an initialized edge and the borrowed node is used exclusively.
        let mut edge = unsafe { Handle::new_edge(source.forget_type(), cut) };
        // SAFETY: There is no other active borrow of this handle.
        let mut node = unsafe { edge.reborrow_mut() }.into_node();
        assert_eq!(node.height(), height);
        assert_eq!(node.len(), len);
        assert!(ptr::addr_eq(node.len_mut(), length));

        // SAFETY: All the ranges are within the respective node arrays, including when empty.
        let keys = unsafe { node.key_area_mut(cut..len) };
        assert_eq!(keys.len(), moved);
        assert!(ptr::addr_eq(keys.as_ptr(), key_base.wrapping_add(cut)));
        // SAFETY: The moved prefix is at most CAPACITY elements long.
        let vals = unsafe { node.val_area_mut(..moved) };
        assert_eq!(vals.len(), moved);
        assert!(ptr::addr_eq(vals.as_ptr(), val_base));
        let ForceResult::Internal(mut node) = node.force() else {
            panic!("positive height selects the internal layout");
        };
        // SAFETY: Both endpoints are in 0..=CAPACITY + 1 and cut <= len.
        let edges = unsafe { node.edge_area_mut(cut + 1..len + 1) };
        assert_eq!(edges.len(), moved);
        assert!(ptr::addr_eq(edges.as_ptr(), edge_base.wrapping_add(cut + 1)));
        kani::cover(
            cut == 0 && len == CAPACITY && height > 1,
            "project the full suffix at an internal level",
        );
        kani::cover(cut == CAPACITY && len == CAPACITY, "project the empty suffix at the end");
    }

    #[kani::proof]
    fn harness_insert_leaf_step_fit() {
        let len = kani::any_where(|n: &usize| *n < CAPACITY);
        let idx = kani::any_where(|i: &usize| *i <= len);
        let mut leaf = leaf_for_insertion(len);
        let (key, val) = kani::any::<(u8, u8)>();
        // SAFETY: idx is a valid insertion edge in this leaf.
        let edge = unsafe { Handle::new_edge(borrow_leaf(&mut leaf), idx) };
        let (split, dormant) = edge.insert(key, val, Global);
        assert!(split.is_none());
        // SAFETY: Insertion is complete and the leaf is exclusively borrowed by the handle.
        let handle = unsafe { dormant.awaken() };
        assert_eq!(handle.idx(), idx);
        let (stored_key, stored_val) = handle.reborrow().into_kv();
        assert_eq!((*stored_key, *stored_val), (key, val));
        assert_eq!(usize::from(leaf.len), len + 1);
        kani::cover(len == 0, "insert into an empty leaf");
        kani::cover(len + 1 == CAPACITY && idx < len, "insert by shifting an occupied leaf suffix");
    }

    #[kani::proof]
    fn harness_splitpoint_bounds() {
        let edge = kani::any_where(|i: &usize| *i <= CAPACITY);
        let (middle, insertion) = splitpoint(edge);
        assert!((KV_IDX_CENTER - 1..=KV_IDX_CENTER + 1).contains(&middle));
        assert!(middle < CAPACITY);
        let left_len = middle;
        let right_len = CAPACITY - middle - 1;
        assert!(left_len < CAPACITY && right_len < CAPACITY);
        assert!(right_len + 1 <= 7);
        match insertion {
            LeftOrRight::Left(idx) => {
                assert!(idx <= left_len);
                assert_eq!(idx, edge);
                assert!(left_len + 1 - idx <= 7);
            }
            LeftOrRight::Right(idx) => {
                assert!(idx <= right_len);
                assert_eq!(middle + 1 + idx, edge);
                assert!(right_len + 1 - idx <= 7);
            }
        }
        kani::cover(edge == 0, "a full node can split at the first insertion edge");
        kani::cover(edge == CAPACITY, "a full node can split at the last insertion edge");
    }

    #[kani::proof_for_contract(slice_insert::<u8>)]
    fn harness_slice_insert_frame() {
        // A node has at most CAPACITY KV slots and CAPACITY + 1 edge slots.
        let len = usize::from(kani::any_where(|n: &u8| *n > 0 && usize::from(*n) <= CAPACITY + 1));
        let idx = usize::from(kani::any_where(|i: &u8| usize::from(*i) < len));
        let observed = usize::from(kani::any_where(|i: &u8| usize::from(*i) < len));
        let mut slots = MaybeUninit::new(kani::any::<[u8; CAPACITY + 1]>()).transpose();
        let value = kani::any();
        // SAFETY: The observed prefix element is initialized. Elements after idx move right.
        let expected = if observed == idx {
            value
        } else {
            unsafe { slots[observed - usize::from(observed > idx)].assume_init() }
        };
        slots[len - 1] = MaybeUninit::uninit();
        // SAFETY: The prefix to be shifted is initialized, and idx is in bounds.
        unsafe { slice_insert(&mut slots[..len], idx, value) };
        // SAFETY: Insertion initializes the entire active prefix.
        assert_eq!(unsafe { slots[observed].assume_init() }, expected);
        kani::cover(idx == 0 && len == CAPACITY + 1, "shift a full edge array's live prefix");
    }

    #[kani::proof_for_contract(slice_insert::<NonNull<LeafNode<u8, u8>>>)]
    fn harness_slice_insert_edge_frame() {
        let len = usize::from(kani::any_where(|n: &u8| *n > 0 && usize::from(*n) <= CAPACITY + 1));
        let idx = usize::from(kani::any_where(|i: &u8| usize::from(*i) < len));
        let mut child = empty_leaf::<u8, u8>();
        let mut incoming = empty_leaf();
        let mut slots = [MaybeUninit::new(NonNull::from_mut(&mut child)); CAPACITY + 1];
        slots[len - 1] = MaybeUninit::uninit();
        // SAFETY: The active range has an initialized prefix with an open last slot, and idx
        // selects a position in the range.
        unsafe { slice_insert(&mut slots[..len], idx, NonNull::from_mut(&mut incoming)) };
        kani::cover(idx == 0 && len == CAPACITY + 1, "shift the largest pointer suffix");
    }

    #[kani::proof_for_contract(move_to_slice::<NonNull<LeafNode<u8, u8>>>)]
    fn harness_move_edge_slice_frame() {
        let len = usize::from(kani::any_where(|n: &u8| usize::from(*n) <= CAPACITY + 1));
        let from = usize::from(kani::any_where(|i: &u8| usize::from(*i) <= CAPACITY + 1 - len));
        let to = usize::from(kani::any_where(|i: &u8| usize::from(*i) <= CAPACITY + 1 - len));
        let mut child = empty_leaf::<u8, u8>();
        let mut src = [MaybeUninit::new(NonNull::from_mut(&mut child)); CAPACITY + 1];
        let mut dst = [MaybeUninit::uninit(); CAPACITY + 1];
        move_to_slice(&mut src[from..from + len], &mut dst[to..to + len]);
        kani::cover(from == 1 && to == 0 && len == CAPACITY, "copy an internal edge suffix");
    }

    // Check the payload movement separately from child-edge relinking. The write set preserves
    // both backlinks and any payload in a descendant.
    #[kani::proof_for_contract(
        Handle::<NodeRef<marker::Mut<'_>, u8, u8, marker::Internal>, marker::KV>::split_leaf_data
    )]
    #[kani::solver(minisat)]
    fn harness_split_leaf_data_frame() {
        let len = usize::from(kani::any_where(|n: &u8| *n > 0 && usize::from(*n) <= CAPACITY));
        let pivot = usize::from(kani::any_where(|i: &u8| usize::from(*i) < len));
        let observed = usize::from(kani::any_where(|i: &u8| usize::from(*i) < len));
        let height = kani::any_where(|h: &usize| *h > 0);
        let mut source = InternalNode { data: leaf_for_insertion(len), ..empty_internal() };
        let mut right = empty_internal();
        // SAFETY: observed lies in the initialized prefix of source.
        let expected = unsafe {
            (source.data.keys[observed].assume_init(), source.data.vals[observed].assume_init())
        };
        let node = NodeRef::from_internal(NonNull::from_mut(&mut source), height);
        // SAFETY: pivot identifies an initialized KV slot.
        let mut pivot_handle = unsafe { Handle::new_kv(node, pivot) };
        let promoted = pivot_handle.split_leaf_data(&mut right.data);

        let stored = if observed == pivot {
            promoted
        } else {
            let (data, slot) = if observed < pivot {
                (&source.data, observed)
            } else {
                (&right.data, observed - pivot - 1)
            };
            assert!(slot < usize::from(data.len));
            // SAFETY: The retained slot is in the live prefix of the corresponding half.
            unsafe { (data.keys[slot].assume_init(), data.vals[slot].assume_init()) }
        };
        assert_eq!(stored, expected);
        kani::cover(
            len == CAPACITY && pivot == 0 && observed == CAPACITY - 1,
            "move the last pair of the maximum length KV suffix",
        );
    }

    #[kani::proof]
    fn harness_insert_leaf_step_split() {
        let idx = usize::from(kani::any_where(|i: &u8| usize::from(*i) <= CAPACITY));
        let ancestor_idx = kani::any_where(|i: &u16| usize::from(*i) <= CAPACITY);
        let attached = kani::any::<bool>();
        let mut leaf = leaf_for_insertion(CAPACITY);
        let mut ancestor = empty_internal();
        let ancestor_ptr = NonNull::from_mut(&mut ancestor);
        if attached {
            leaf.parent = Some(ancestor_ptr);
            leaf.parent_idx.write(ancestor_idx);
            ancestor.data.len = ancestor_idx;
            ancestor.edges[usize::from(ancestor_idx)].write(NonNull::from_mut(&mut leaf));
        }
        let (pivot, insertion) = splitpoint(idx);
        // SAFETY: The full leaf initializes every pair, including the selected pivot.
        let promoted = unsafe { (leaf.keys[pivot].assume_init(), leaf.vals[pivot].assume_init()) };
        let leaf = borrow_leaf(&mut leaf);
        let original = leaf.node;
        let (key, val) = kani::any::<(u8, u8)>();
        // SAFETY: Every edge of the full leaf is available for insertion.
        let edge = unsafe { Handle::new_edge(leaf, idx) };
        let (split, dormant) = edge.insert(key, val, Global);
        let split = split.expect("a full leaf splits");
        assert_eq!(split.left.node, original);
        assert_ne!(split.right.node, original);
        assert_eq!(split.left.height(), 0);
        assert_eq!(split.right.height(), 0);
        assert_eq!(split.left.len() + split.right.len(), CAPACITY);
        assert_eq!(split.kv, promoted);
        match split.left.reborrow().ascend() {
            Ok(edge) => {
                assert!(attached);
                assert_eq!(edge.node.node, ancestor_ptr.cast());
                assert_eq!(edge.idx(), usize::from(ancestor_idx));
                assert_eq!(edge.descend().node, original);
            }
            Err(root) => {
                assert!(!attached);
                assert_eq!(root.node, original);
            }
        }
        assert!(split.right.reborrow().ascend().is_err());
        let (destination, slot) = match insertion {
            LeftOrRight::Left(slot) => (split.left.node, slot),
            LeftOrRight::Right(slot) => (split.right.node, slot),
        };
        assert_eq!((dormant.node.node, dormant.idx()), (destination, slot));
        drop(split);
        // SAFETY: No split handle or reference into either result node is used again.
        let inserted = unsafe { dormant.awaken() };
        let (stored_key, stored_val) = inserted.reborrow().into_kv();
        assert_eq!((*stored_key, *stored_val), (key, val));
        kani::cover(
            attached && idx == EDGE_IDX_LEFT_OF_CENTER,
            "split an attached leaf to the left",
        );
        kani::cover(
            !attached && idx == EDGE_IDX_RIGHT_OF_CENTER,
            "split the leaf root to the right",
        );
    }

    // The parent shifts in do_merge depend only on its occupancy and separator index.
    // Exercise every such pair on the actual slice_remove helper, independently of the
    // child-occupancy proofs and the relink-range proof.
    #[kani::proof]
    fn harness_merge_parent_shift_ranges() {
        let len = kani::any_where(|n: &usize| *n > 0 && *n <= CAPACITY);
        let idx = kani::any_where(|i: &usize| *i < len);
        let original_keys = kani::any::<[u8; CAPACITY]>();
        let mut keys = MaybeUninit::new(original_keys).transpose();
        // Use pointer-sized words to check the edge ranges. VeriFast checks the pointer moves
        // and repairs in the production merge.
        let original_edges = kani::any::<[usize; CAPACITY + 1]>();
        let mut edges = MaybeUninit::new(original_edges).transpose();

        // SAFETY: The source slices contain only initialized slots, and len and idx
        // specify an existing separator and its right edge.
        let (key, removed) = unsafe {
            (slice_remove(&mut keys[..len], idx), slice_remove(&mut edges[..=len], idx + 1))
        };
        assert!(key == original_keys[idx], "remove the parent separator");
        assert!(removed == original_edges[idx + 1], "remove the edge right of the separator");
        kani::cover(len == CAPACITY && idx == 0, "shift the longest parent suffix");
        kani::cover(idx + 1 == len, "remove the final separator with no trailing shift");
    }

    struct DropCounter<'a>(&'a Cell<usize>);

    impl Drop for DropCounter<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }

    #[repr(align(16))]
    #[derive(Copy, Clone, Debug, PartialEq, Eq)]
    struct Align16(u64);

    // Exercises niche-optimized `(NonZero<u8>, NonZero<u16>)` across allocation,
    // push, shared lookup, replacement, extraction, and deallocation.
    #[kani::proof]
    fn harness_niche_types_leaf_ops() {
        let alloc = TrackingAllocator::default();
        let len = kani::any_where(|n: &usize| (1..=3).contains(n));
        let mut leaf = NodeRef::<marker::Owned, NonZero<u8>, NonZero<u16>, marker::Leaf>::new_leaf(
            &alloc,
        );
        for i in 0..3 {
            if i < len {
                let k = NonZero::new(kani::any_where(|x: &u8| *x != 0)).unwrap();
                let v = NonZero::new(kani::any_where(|x: &u16| *x != 0)).unwrap();
                leaf.borrow_mut().push(k, v);
            }
        }
        let idx = kani::any_where(|p: &usize| *p < len);
        let new_k = NonZero::new(kani::any_where(|x: &u8| *x != 0)).unwrap();
        let new_v = NonZero::new(kani::any_where(|x: &u16| *x != 0)).unwrap();
        // SAFETY: `idx` lies within the initialized prefix `0..len`.
        let (orig_k, orig_v) = unsafe {
            let (k, v) = Handle::new_kv(leaf.reborrow(), idx).into_kv();
            (*k, *v)
        };
        // SAFETY: `idx` lies within `0..len` and the leaf is uniquely borrowed.
        let mut h = unsafe { Handle::new_kv(leaf.borrow_mut(), idx) };
        let replaced = h.replace_kv(new_k, new_v);
        assert_eq!(replaced, (orig_k, orig_v));
        let ptr = leaf.node;
        let dying = leaf.into_dying();
        // SAFETY: `idx` is initialized and `dying` is not read after extraction.
        let extracted = unsafe { Handle::new_kv(ptr::read(&dying), idx).into_key_val() };
        assert_eq!(extracted, (new_k, new_v));
        // SAFETY: The node was allocated with `&alloc` and has no live references.
        let parent = unsafe { dying.forget_type().deallocate_and_ascend(&alloc) };
        assert!(parent.is_none());
        assert_eq!(
            alloc.freed.get(),
            Some((ptr.cast(), Layout::new::<LeafNode<NonZero<u8>, NonZero<u16>>>())),
        );
        kani::cover(len == 1, "niche leaf ops with 1 element");
        kani::cover(len == 3 && idx == 2, "niche leaf ops at last slot of 3");
    }

    fn check_zst_leaf_and_valmut<const LEN: usize>() {
        let mut leaf_v = NodeRef::<marker::Owned, u8, (), marker::Leaf>::new_leaf(Global);
        let mut leaf_k = NodeRef::<marker::Owned, (), u8, marker::Leaf>::new_leaf(Global);
        let mut i = 0;
        while i < LEN {
            let k = kani::any::<u8>();
            let v = kani::any::<u8>();
            leaf_v.borrow_mut().push(k, ());
            leaf_k.borrow_mut().push((), v);
            i += 1;
        }
        let first = kani::any_where(|p: &usize| *p < LEN);
        let second = kani::any_where(|p: &usize| *p < LEN && *p != first);
        let expected_first = leaf_v.reborrow().keys()[first];
        let view_v = leaf_v.borrow_valmut();
        // SAFETY: `first` and `second` are distinct initialized slots.
        let (k1, v1) = unsafe { Handle::new_kv(ptr::read(&view_v), first) }.into_kv_valmut();
        // SAFETY: `second` is initialized and disjoint from `first`.
        let (_k2, v2) = unsafe { Handle::new_kv(view_v, second) }.into_kv_valmut();
        *v1 = ();
        *v2 = ();
        assert_eq!(*k1, expected_first);

        let view_k = leaf_k.borrow_valmut();
        // SAFETY: `first` and `second` are distinct initialized slots.
        let (_zk1, zv1) = unsafe { Handle::new_kv(ptr::read(&view_k), first) }.into_kv_valmut();
        // SAFETY: `second` is initialized and disjoint from `first`.
        let (_zk2, zv2) = unsafe { Handle::new_kv(view_k, second) }.into_kv_valmut();
        *zv1 = 11;
        *zv2 = 22;
        assert_eq!((*zv1, *zv2), (11, 22));

        // SAFETY: `first` is initialized in `leaf_v`.
        let ((removed_k, ()), edge) = unsafe { Handle::new_kv(leaf_v.borrow_mut(), first) }.remove();
        assert_eq!(removed_k, expected_first);
        assert_eq!(edge.into_node().len(), LEN - 1);

        let mut leaf_dying = empty_leaf::<(), u8>();
        for j in 0..LEN {
            leaf_dying.keys[j].write(());
            leaf_dying.vals[j].write(kani::any::<u8>());
        }
        leaf_dying.len = LEN as u16;
        let mut dying_k: NodeRef<marker::Dying, (), u8, marker::LeafOrInternal> =
            NodeRef { height: 0, node: NonNull::from_mut(&mut leaf_dying), _marker: PhantomData };
        // SAFETY: All `LEN` slots in `dying_k` are initialized and exclusively owned.
        unsafe { dying_k.drop_kvs() };
        kani::cover(first == 0 && second + 1 == LEN, "ZST ValMut handles span first and last slot");
    }

    // Exercises zero-sized value `(u8, ())` and zero-sized key `((), u8)` layouts,
    // including simultaneous `ValMut` handles and `drop_kvs`.
    #[kani::proof]
    fn harness_zst_leaf_and_valmut() {
        if kani::any::<bool>() {
            check_zst_leaf_and_valmut::<2>();
            kani::cover(true, "ZST ops at fixture size 2");
        } else {
            check_zst_leaf_and_valmut::<4>();
            kani::cover(true, "ZST ops at fixture size 4");
        }
    }

    // Exercises `!Freeze` keys (`Cell<u16>`) under shared key views and `ValMut`.
    #[kani::proof]
    fn harness_non_freeze_cell_ops() {
        let len = kani::any_where(|n: &usize| (2..=4).contains(n));
        let mut leaf = NodeRef::<marker::Owned, Cell<u16>, u8, marker::Leaf>::new_leaf(Global);
        for i in 0..4 {
            if i < len {
                leaf.borrow_mut().push(Cell::new(kani::any::<u16>()), kani::any::<u8>());
            }
        }
        let first = kani::any_where(|p: &usize| *p < len);
        let second = kani::any_where(|p: &usize| *p < len && *p != first);
        let new_cell_val = kani::any::<u16>();
        {
            let view = leaf.borrow_valmut();
            // SAFETY: `first` and `second` are distinct initialized slots.
            let (k1, v1) = unsafe { Handle::new_kv(ptr::read(&view), first) }.into_kv_valmut();
            // SAFETY: `second` is initialized and disjoint from `first`.
            let (k2, v2) = unsafe { Handle::new_kv(view, second) }.into_kv_valmut();
            k1.set(new_cell_val);
            *v1 = 7;
            *v2 = 9;
            assert_eq!(k1.get(), new_cell_val);
            let _ = k2.get();
            assert_eq!((*v1, *v2), (7, 9));
        }
        assert_eq!(leaf.reborrow().keys()[first].get(), new_cell_val);
        // SAFETY: `first` is initialized.
        let (removed_k, removed_v) = unsafe { Handle::new_kv(leaf.borrow_mut(), first) }.remove().0;
        assert_eq!((removed_k.get(), removed_v), (new_cell_val, 7));
        kani::cover(first == 0 && second == 1, "non-Freeze Cell<u16> mutation under ValMut");
        kani::cover(len == 4 && first == 3, "non-Freeze Cell<u16> removal from last slot");
    }

    // Exercises over-aligned `(Align16, u8)` across leaf and internal allocation,
    // push/remove, and deallocation layout verification.
    #[kani::proof]
    fn harness_overaligned_leaf_ops() {
        let alloc = TrackingAllocator::default();
        let internal = kani::any::<bool>();
        let mut leaf = NodeRef::<marker::Owned, Align16, u8, marker::Leaf>::new_leaf(&alloc);
        let a = Align16(kani::any());
        let b = Align16(kani::any());
        leaf.borrow_mut().push(a, 1);
        leaf.borrow_mut().push(b, 2);
        // SAFETY: slot 0 is initialized.
        let ((rk, rv), _) = unsafe { Handle::new_kv(leaf.borrow_mut(), 0) }.remove();
        assert_eq!((rk, rv), (a, 1));
        assert_eq!(leaf.reborrow().keys()[0], b);

        let root = if internal {
            internal_root_with_child(leaf.forget_type(), &alloc).forget_type()
        } else {
            leaf.forget_type()
        };
        let root_ptr = root.node;
        let expected_layout = if internal {
            Layout::new::<InternalNode<Align16, u8>>()
        } else {
            Layout::new::<LeafNode<Align16, u8>>()
        };
        assert_eq!(root_ptr.as_ptr().addr() % align_of::<Align16>(), 0);
        // SAFETY: `root` was allocated from `&alloc` and is exclusively owned.
        let parent = unsafe { root.into_dying().deallocate_and_ascend(&alloc) };
        assert!(parent.is_none());
        assert_eq!(alloc.freed.get(), Some((root_ptr.cast(), expected_layout)));
        kani::cover(!internal, "over-aligned Align16 leaf allocation and deallocation");
        kani::cover(internal, "over-aligned Align16 internal node allocation and deallocation");
    }

    // Harness for `Handle::replace_kv`.
    #[kani::proof]
    fn harness_handle_replace_kv() {
        let (mut leaf, len) = verifier_nonempty_leaf();
        let idx = kani::any_where(|i: &usize| *i < len);
        let new_k = kani::any::<u8>();
        let new_v = kani::any::<u8>();
        // SAFETY: `idx` selects an initialized pair.
        let orig = unsafe {
            let (k, v) = Handle::new_kv(leaf.reborrow(), idx).into_kv();
            (*k, *v)
        };
        // SAFETY: `idx` selects an initialized pair and `leaf` is mutably borrowed.
        let mut handle = unsafe { Handle::new_kv(leaf.borrow_mut(), idx) };
        let old = handle.replace_kv(new_k, new_v);
        assert_eq!(old, orig);
        let (stored_k, stored_v) = handle.reborrow().into_kv();
        assert_eq!((*stored_k, *stored_v), (new_k, new_v));
        kani::cover(idx == 0, "replace_kv at first slot");
        kani::cover(idx + 1 == CAPACITY, "replace_kv at last slot of a full node");
    }

    // Harness for `Handle::drop_key_val` verifying only the targeted slot's K and V
    // destructors run, each exactly once.
    #[kani::proof]
    fn harness_handle_drop_key_val() {
        let k_drops = [const { Cell::new(0usize) }; 4];
        let v_drops = [const { Cell::new(0usize) }; 4];
        let len = kani::any_where(|n: &usize| (1..=4).contains(n));
        let idx = kani::any_where(|i: &usize| *i < len);
        let mut leaf = empty_leaf::<DropCounter<'_>, DropCounter<'_>>();
        for i in 0..4 {
            if i < len {
                leaf.keys[i].write(DropCounter(&k_drops[i]));
                leaf.vals[i].write(DropCounter(&v_drops[i]));
            }
        }
        leaf.len = len as u16;
        let dying: NodeRef<marker::Dying, DropCounter<'_>, DropCounter<'_>, marker::Leaf> =
            NodeRef { height: 0, node: NonNull::from_mut(&mut leaf), _marker: PhantomData };
        // SAFETY: `idx` is initialized and the dying handle is consumed once.
        unsafe { Handle::new_kv(dying, idx).drop_key_val() };
        for i in 0..4 {
            let expected = usize::from(i == idx);
            assert_eq!(k_drops[i].get(), expected);
            assert_eq!(v_drops[i].get(), expected);
        }
        kani::cover(idx == 0, "drop_key_val drops slot 0 exactly once");
        kani::cover(len == 4 && idx == 3, "drop_key_val drops last slot of 4 exactly once");
    }

    fn check_dying_drop_kvs<const LEN: usize>() {
        let k_drops = [const { Cell::new(0usize) }; CAPACITY];
        let v_drops = [const { Cell::new(0usize) }; CAPACITY];
        let mut leaf = empty_leaf::<DropCounter<'_>, DropCounter<'_>>();
        let mut i = 0;
        while i < LEN {
            leaf.keys[i].write(DropCounter(&k_drops[i]));
            leaf.vals[i].write(DropCounter(&v_drops[i]));
            i += 1;
        }
        leaf.len = LEN as u16;
        let mut dying: NodeRef<
            marker::Dying,
            DropCounter<'_>,
            DropCounter<'_>,
            marker::LeafOrInternal,
        > = NodeRef { height: 0, node: NonNull::from_mut(&mut leaf), _marker: PhantomData };
        // SAFETY: Exactly `0..LEN` slots are initialized and not accessed afterward.
        unsafe { dying.drop_kvs() };
        for j in 0..CAPACITY {
            let expected = usize::from(j < LEN);
            assert_eq!(k_drops[j].get(), expected);
            assert_eq!(v_drops[j].get(), expected);
        }
    }

    // Harness for `NodeRef::drop_kvs` verifying every initialized slot drops exactly once
    // and every uninitialized tail slot is never dropped.
    #[kani::proof]
    fn harness_dying_drop_kvs() {
        let case = kani::any_where(|c: &u8| *c < 3);
        match case {
            0 => {
                check_dying_drop_kvs::<0>();
                kani::cover(true, "drop_kvs on an empty node runs zero drops");
            }
            1 => {
                check_dying_drop_kvs::<1>();
                kani::cover(true, "drop_kvs on a 1-element node runs 1 pair of drops");
            }
            _ => {
                check_dying_drop_kvs::<CAPACITY>();
                kani::cover(true, "drop_kvs on a full node drops all CAPACITY pairs");
            }
        }
    }

    // Exercises `NodeRef::<ValMut>::ascend` (and its `can_ascend` contract) while an active
    // `&mut V` reference returned by `into_kv_valmut` remains live, covering both detached
    // roots and attached children.
    #[kani::proof_for_contract(NodeRef::<marker::ValMut<'_>, u8, u8, marker::Leaf>::ascend)]
    fn harness_valmut_ascend_with_live_val_ref() {
        let attached = kani::any::<bool>();
        let mut child = leaf_for_insertion(2);
        let child_nn = NonNull::from_mut(&mut child);
        let mut parent = empty_internal::<u8, u8>();
        let parent_nn = NonNull::from_mut(&mut parent);
        // SAFETY: All accesses use the derived raw pointers without reborrowing the locals.
        unsafe {
            if attached {
                (*parent_nn.as_ptr()).data.len = 0;
                (*parent_nn.as_ptr()).edges[0].write(child_nn);
                (*child_nn.as_ptr()).parent = Some(parent_nn);
                (*child_nn.as_ptr()).parent_idx.write(0);
            }
        }
        let view: NodeRef<marker::ValMut<'_>, u8, u8, marker::Leaf> =
            NodeRef { height: 0, node: child_nn, _marker: PhantomData };
        // SAFETY: `view` is duplicated only to extract one `&mut V` at slot 0 while
        // traversing `parent`/`parent_idx` headers via `ascend`, mirroring `IterMut`.
        let (k0, v0) = unsafe { Handle::new_kv(ptr::read(&view), 0) }.into_kv_valmut();
        let orig_k0 = *k0;
        assert!(can_ascend(&view));
        let asc = view.ascend();
        *v0 = 42;
        assert_eq!(*k0, orig_k0);
        assert_eq!(*v0, 42);
        if attached {
            let edge = asc.ok().unwrap();
            assert_eq!(edge.node.node, parent_nn.cast());
            assert_eq!(edge.idx(), 0);
            kani::cover(true, "ValMut ascend succeeds on attached child with live &mut V");
        } else {
            let root = asc.err().unwrap();
            assert_eq!(root.node, child_nn);
            kani::cover(true, "ValMut ascend returns Err on detached root with live &mut V");
        }
    }

    // Single-slot arena allocator obeying the full `core::alloc::Allocator` contract
    // (real `allocate`, real `deallocate` verifying live ownership, pointer identity, and
    // exact `Layout`, plus double-free detection) backed by a caller-owned `UnsafeCell`.
    struct SingleSlotAllocator<'a, T> {
        slot: &'a UnsafeCell<MaybeUninit<T>>,
        allocated: Cell<bool>,
        freed: Cell<Option<(NonNull<u8>, Layout)>>,
    }

    impl<'a, T> SingleSlotAllocator<'a, T> {
        // Takes `&'a mut` so the borrow checker enforces slot exclusivity across instances.
        fn new(slot: &'a mut UnsafeCell<MaybeUninit<T>>) -> Self {
            Self { slot, allocated: Cell::new(false), freed: Cell::new(None) }
        }
    }

    // SAFETY: Hands out exclusive access to `self.slot` at most once at a time with exact
    // `Layout::new::<T>()` and validates every deallocation matches the live allocation.
    unsafe impl<T> Allocator for SingleSlotAllocator<'_, T> {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            if self.allocated.get() || layout != Layout::new::<T>() {
                return Err(AllocError);
            }
            self.allocated.set(true);
            // SAFETY: `UnsafeCell::get` returns a non-null, properly aligned pointer to `slot`.
            let ptr = unsafe { NonNull::new_unchecked(self.slot.get().cast::<u8>()) };
            Ok(NonNull::slice_from_raw_parts(ptr, layout.size()))
        }

        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            assert!(self.allocated.get(), "double free or dealloc of unallocated slot");
            assert_eq!(ptr.as_ptr(), self.slot.get().cast::<u8>());
            assert_eq!(layout, Layout::new::<T>());
            self.allocated.set(false);
            self.freed.set(Some((ptr, layout)));
        }
    }

    // Helper: link `LEN + 1` distinct leaf grandchildren into a height-1 internal node using
    // only raw pointers derived from `node_nn` and `gc_ptrs` so Stacked/Tree Borrows tags stay valid.
    unsafe fn populate_internal_level1<const LEN: usize>(
        node_nn: NonNull<InternalNode<u8, u8>>,
        gc_ptrs: &[BoxedNode<u8, u8>],
    ) {
        const { assert!(LEN <= CAPACITY) };
        assert!(gc_ptrs.len() > LEN);
        let node_ptr = node_nn.as_ptr();
        let mut i = 0;
        while i <= LEN {
            // SAFETY: Caller supplies live distinct leaf pointers and a live internal node.
            unsafe {
                let child_nn = gc_ptrs[i];
                let child_ptr = child_nn.as_ptr();
                (*child_ptr).parent = Some(node_nn);
                (*child_ptr).parent_idx.write(i as u16);
                (*node_ptr).edges[i].write(child_nn);
                if i < LEN {
                    (*node_ptr).data.keys[i].write(kani::any());
                    (*node_ptr).data.vals[i].write(kani::any());
                }
            }
            i += 1;
        }
        // SAFETY: `node_ptr` is exclusively owned by the caller.
        unsafe { (*node_ptr).data.len = LEN as u16 };
    }

    // Helper: wire two height-1 internal children into a height-2 root using raw pointers only.
    unsafe fn link_height2_pair(
        root_nn: NonNull<InternalNode<u8, u8>>,
        left_nn: NonNull<InternalNode<u8, u8>>,
        right_nn: NonNull<InternalNode<u8, u8>>,
        sep_k: u8,
        sep_v: u8,
    ) {
        // SAFETY: Caller owns all three nodes exclusively through the passed `NonNull`s.
        unsafe {
            let root_ptr = root_nn.as_ptr();
            (*root_ptr).data.keys[0].write(sep_k);
            (*root_ptr).data.vals[0].write(sep_v);
            (*root_ptr).data.len = 1;
            (*root_ptr).edges[0].write(left_nn.cast());
            (*root_ptr).edges[1].write(right_nn.cast());
            (*left_nn.as_ptr()).data.parent = Some(root_nn);
            (*left_nn.as_ptr()).data.parent_idx.write(0);
            (*right_nn.as_ptr()).data.parent = Some(root_nn);
            (*right_nn.as_ptr()).data.parent_idx.write(1);
        }
    }

    fn check_merge_tracking_parent_internal<const LEFT_LEN: usize, const RIGHT_LEN: usize>() {
        let mut right_slot = UnsafeCell::new(MaybeUninit::<InternalNode<u8, u8>>::uninit());
        let alloc = SingleSlotAllocator::new(&mut right_slot);
        let (mut lg0, mut lg1, mut lg2) =
            (empty_leaf::<u8, u8>(), empty_leaf::<u8, u8>(), empty_leaf::<u8, u8>());
        let (mut rg0, mut rg1, mut rg2) =
            (empty_leaf::<u8, u8>(), empty_leaf::<u8, u8>(), empty_leaf::<u8, u8>());
        let left_edges = [
            NonNull::from_mut(&mut lg0),
            NonNull::from_mut(&mut lg1),
            NonNull::from_mut(&mut lg2),
        ];
        let right_edges = [
            NonNull::from_mut(&mut rg0),
            NonNull::from_mut(&mut rg1),
            NonNull::from_mut(&mut rg2),
        ];
        let mut left_int = empty_internal::<u8, u8>();
        let left_nn = NonNull::from_mut(&mut left_int);

        // Allocate the right internal sibling through `&alloc` so `do_merge` performs a real
        // matching `deallocate` on the same allocator.
        let right_box = Box::new_in(empty_internal::<u8, u8>(), &alloc);
        let (right_nn, _alloc) = Box::into_non_null_with_allocator(right_box);

        let mut root_int = empty_internal::<u8, u8>();
        let root_nn = NonNull::from_mut(&mut root_int);
        let sep_k = kani::any::<u8>();
        let sep_v = kani::any::<u8>();
        // SAFETY: All nodes and grandchildren are distinct live objects initialized solely via these pointers.
        unsafe {
            populate_internal_level1::<LEFT_LEN>(left_nn, &left_edges);
            populate_internal_level1::<RIGHT_LEN>(right_nn, &right_edges);
            link_height2_pair(root_nn, left_nn, right_nn, sep_k, sep_v);
        }

        let parent_ref: NodeRef<marker::Mut<'_>, u8, u8, marker::Internal> =
            NodeRef::from_internal(root_nn, 2);
        // SAFETY: separator 0 and edges 0..=1 are initialized.
        let ctx = unsafe { Handle::new_kv(parent_ref, 0) }.consider_for_balancing();
        assert!(ctx.can_merge());
        let shrunk_parent = ctx.merge_tracking_parent(&alloc);
        assert_eq!(shrunk_parent.len(), 0);
        assert!(!alloc.allocated.get());
        assert_eq!(
            alloc.freed.get(),
            Some((right_nn.cast(), Layout::new::<InternalNode<u8, u8>>())),
        );

        let merged = shrunk_parent.reborrow().first_edge().descend();
        let expected_len = LEFT_LEN + 1 + RIGHT_LEN;
        assert_eq!(merged.len(), expected_len);
        let ForceResult::Internal(merged_int) = merged.force() else {
            panic!("merged child at height 1 must be internal");
        };
        // SAFETY: `LEFT_LEN` is the promoted separator slot in `merged_int`.
        let (sk, sv) = unsafe { Handle::new_kv(merged_int, LEFT_LEN) }.into_kv();
        assert_eq!((*sk, *sv), (sep_k, sep_v));
        // Verify exact subtree pointer identity, order, height, and repaired parent links.
        for check_idx in 0..=expected_len {
            let expected_child = if check_idx <= LEFT_LEN {
                left_edges[check_idx]
            } else {
                right_edges[check_idx - (LEFT_LEN + 1)]
            };
            assert_edge_child(merged_int, check_idx, expected_child);
        }
    }

    // Real 2-level internal `BalancingContext::merge_tracking_parent` verifying
    // `do_merge`, exact grandchild identity/order + parent-link repair, and matching
    // `InternalNode` allocation/deallocation layout via `SingleSlotAllocator`.
    #[kani::proof]
    fn harness_merge_tracking_parent_internal() {
        let case = kani::any_where(|c: &u8| *c < 3);
        match case {
            0 => {
                check_merge_tracking_parent_internal::<0, 2>();
                kani::cover(true, "merge empty left with 2-key right internal");
            }
            1 => {
                check_merge_tracking_parent_internal::<1, 1>();
                kani::cover(true, "merge 1-key left with 1-key right internal");
            }
            _ => {
                check_merge_tracking_parent_internal::<2, 0>();
                kani::cover(true, "merge 2-key left with empty right internal");
            }
        }
    }

    fn check_bulk_steal_left_internal<
        const LEFT_LEN: usize,
        const RIGHT_LEN: usize,
        const COUNT: usize,
    >() {
        let (mut lg0, mut lg1, mut lg2, mut lg3) = (
            empty_leaf::<u8, u8>(),
            empty_leaf::<u8, u8>(),
            empty_leaf::<u8, u8>(),
            empty_leaf::<u8, u8>(),
        );
        let (mut rg0, mut rg1, mut rg2) =
            (empty_leaf::<u8, u8>(), empty_leaf::<u8, u8>(), empty_leaf::<u8, u8>());
        let left_edges = [
            NonNull::from_mut(&mut lg0),
            NonNull::from_mut(&mut lg1),
            NonNull::from_mut(&mut lg2),
            NonNull::from_mut(&mut lg3),
        ];
        let right_edges = [
            NonNull::from_mut(&mut rg0),
            NonNull::from_mut(&mut rg1),
            NonNull::from_mut(&mut rg2),
        ];
        let mut left_int = empty_internal::<u8, u8>();
        let mut right_int = empty_internal::<u8, u8>();
        let left_nn = NonNull::from_mut(&mut left_int);
        let right_nn = NonNull::from_mut(&mut right_int);
        let mut root_int = empty_internal::<u8, u8>();
        let root_nn = NonNull::from_mut(&mut root_int);
        let sep_k = kani::any::<u8>();
        let sep_v = kani::any::<u8>();
        // SAFETY: All nodes and grandchildren are distinct live objects initialized solely via these pointers.
        let (promoted_kv, transferred_kvs) = unsafe {
            populate_internal_level1::<LEFT_LEN>(left_nn, &left_edges);
            populate_internal_level1::<RIGHT_LEN>(right_nn, &right_edges);
            link_height2_pair(root_nn, left_nn, right_nn, sep_k, sep_v);
            let p_idx = LEFT_LEN - COUNT;
            let promoted = (
                (*left_nn.as_ptr()).data.keys[p_idx].assume_init_read(),
                (*left_nn.as_ptr()).data.vals[p_idx].assume_init_read(),
            );
            let mut moved = [(0u8, 0u8); CAPACITY];
            let mut j = 0;
            while j + 1 < COUNT {
                moved[j] = (
                    (*left_nn.as_ptr()).data.keys[p_idx + 1 + j].assume_init_read(),
                    (*left_nn.as_ptr()).data.vals[p_idx + 1 + j].assume_init_read(),
                );
                j += 1;
            }
            (promoted, moved)
        };

        let parent_ref: NodeRef<marker::Mut<'_>, u8, u8, marker::Internal> =
            NodeRef::from_internal(root_nn, 2);
        // SAFETY: separator 0 and edges 0..=1 are initialized.
        let mut ctx = unsafe { Handle::new_kv(parent_ref, 0) }.consider_for_balancing();
        ctx.bulk_steal_left(COUNT);
        assert_eq!(ctx.left_child_len(), LEFT_LEN - COUNT);
        assert_eq!(ctx.right_child_len(), RIGHT_LEN + COUNT);
        let (pk, pv) = ctx.parent.reborrow().into_kv();
        assert_eq!((*pk, *pv), promoted_kv);

        let left_view = ctx.left_child.reborrow();
        let ForceResult::Internal(left_int_view) = left_view.force() else {
            panic!("left child at height 1 must be internal");
        };
        for i in 0..=(LEFT_LEN - COUNT) {
            assert_edge_child(left_int_view, i, left_edges[i]);
        }

        let right_mut = ctx.into_right_child();
        let ForceResult::Internal(right_view) = right_mut.reborrow().force() else {
            panic!("right child at height 1 must be internal");
        };
        for j in 0..(COUNT - 1) {
            // SAFETY: `j < COUNT - 1` holds the directly transferred left-sibling KVs.
            let (mk, mv) = unsafe { Handle::new_kv(right_view, j) }.into_kv();
            assert_eq!((*mk, *mv), transferred_kvs[j]);
        }
        // SAFETY: `COUNT - 1` holds the rotated parent separator.
        let (rk, rv) = unsafe { Handle::new_kv(right_view, COUNT - 1) }.into_kv();
        assert_eq!((*rk, *rv), (sep_k, sep_v));
        for check_idx in 0..=(RIGHT_LEN + COUNT) {
            let expected_child = if check_idx < COUNT {
                left_edges[(LEFT_LEN - COUNT) + 1 + check_idx]
            } else {
                right_edges[check_idx - COUNT]
            };
            assert_edge_child(right_view, check_idx, expected_child);
        }
    }

    // Real 2-level internal `BalancingContext::bulk_steal_left` verifying separator
    // rotation, exact edge identity/order transfer, and repaired grandchild parent links.
    #[kani::proof]
    fn harness_bulk_steal_left_internal() {
        if kani::any::<bool>() {
            check_bulk_steal_left_internal::<1, 0, 1>();
            kani::cover(true, "bulk_steal_left steals 1 internal entry");
        } else {
            check_bulk_steal_left_internal::<3, 1, 2>();
            kani::cover(true, "bulk_steal_left steals 2 entries into non-empty right");
        }
    }

    fn check_bulk_steal_right_internal<
        const LEFT_LEN: usize,
        const RIGHT_LEN: usize,
        const COUNT: usize,
    >() {
        let (mut lg0, mut lg1, mut lg2) =
            (empty_leaf::<u8, u8>(), empty_leaf::<u8, u8>(), empty_leaf::<u8, u8>());
        let (mut rg0, mut rg1, mut rg2, mut rg3) = (
            empty_leaf::<u8, u8>(),
            empty_leaf::<u8, u8>(),
            empty_leaf::<u8, u8>(),
            empty_leaf::<u8, u8>(),
        );
        let left_edges = [
            NonNull::from_mut(&mut lg0),
            NonNull::from_mut(&mut lg1),
            NonNull::from_mut(&mut lg2),
        ];
        let right_edges = [
            NonNull::from_mut(&mut rg0),
            NonNull::from_mut(&mut rg1),
            NonNull::from_mut(&mut rg2),
            NonNull::from_mut(&mut rg3),
        ];
        let mut left_int = empty_internal::<u8, u8>();
        let mut right_int = empty_internal::<u8, u8>();
        let left_nn = NonNull::from_mut(&mut left_int);
        let right_nn = NonNull::from_mut(&mut right_int);
        let mut root_int = empty_internal::<u8, u8>();
        let root_nn = NonNull::from_mut(&mut root_int);
        let sep_k = kani::any::<u8>();
        let sep_v = kani::any::<u8>();
        // SAFETY: All nodes and grandchildren are distinct live objects initialized solely via these pointers.
        let (promoted_kv, transferred_kvs) = unsafe {
            populate_internal_level1::<LEFT_LEN>(left_nn, &left_edges);
            populate_internal_level1::<RIGHT_LEN>(right_nn, &right_edges);
            link_height2_pair(root_nn, left_nn, right_nn, sep_k, sep_v);
            let promoted = (
                (*right_nn.as_ptr()).data.keys[COUNT - 1].assume_init_read(),
                (*right_nn.as_ptr()).data.vals[COUNT - 1].assume_init_read(),
            );
            let mut moved = [(0u8, 0u8); CAPACITY];
            let mut j = 0;
            while j + 1 < COUNT {
                moved[j] = (
                    (*right_nn.as_ptr()).data.keys[j].assume_init_read(),
                    (*right_nn.as_ptr()).data.vals[j].assume_init_read(),
                );
                j += 1;
            }
            (promoted, moved)
        };

        let parent_ref: NodeRef<marker::Mut<'_>, u8, u8, marker::Internal> =
            NodeRef::from_internal(root_nn, 2);
        // SAFETY: separator 0 and edges 0..=1 are initialized.
        let mut ctx = unsafe { Handle::new_kv(parent_ref, 0) }.consider_for_balancing();
        ctx.bulk_steal_right(COUNT);
        assert_eq!(ctx.left_child_len(), LEFT_LEN + COUNT);
        assert_eq!(ctx.right_child_len(), RIGHT_LEN - COUNT);
        let (pk, pv) = ctx.parent.reborrow().into_kv();
        assert_eq!((*pk, *pv), promoted_kv);

        let left_view = ctx.left_child.reborrow();
        let ForceResult::Internal(left_int_view) = left_view.force() else {
            panic!("left child at height 1 must be internal");
        };
        // SAFETY: `LEFT_LEN` holds the rotated parent separator.
        let (lk, lv) = unsafe { Handle::new_kv(left_int_view, LEFT_LEN) }.into_kv();
        assert_eq!((*lk, *lv), (sep_k, sep_v));
        for j in 0..(COUNT - 1) {
            // SAFETY: `LEFT_LEN + 1 + j` holds the directly transferred right-sibling KVs.
            let (mk, mv) = unsafe { Handle::new_kv(left_int_view, LEFT_LEN + 1 + j) }.into_kv();
            assert_eq!((*mk, *mv), transferred_kvs[j]);
        }
        for check_left in 0..=(LEFT_LEN + COUNT) {
            let expected_child = if check_left <= LEFT_LEN {
                left_edges[check_left]
            } else {
                right_edges[check_left - (LEFT_LEN + 1)]
            };
            assert_edge_child(left_int_view, check_left, expected_child);
        }

        let right_child = ctx.into_right_child();
        let ForceResult::Internal(right_int_view) = right_child.reborrow().force() else {
            panic!("right child at height 1 must be internal");
        };
        for check_right in 0..=(RIGHT_LEN - COUNT) {
            assert_edge_child(right_int_view, check_right, right_edges[COUNT + check_right]);
        }
    }

    // Real 2-level internal `BalancingContext::bulk_steal_right` verifying separator
    // rotation, exact edge identity/order transfer, and repaired grandchild parent links.
    #[kani::proof]
    fn harness_bulk_steal_right_internal() {
        if kani::any::<bool>() {
            check_bulk_steal_right_internal::<0, 1, 1>();
            kani::cover(true, "bulk_steal_right steals 1 internal entry");
        } else {
            check_bulk_steal_right_internal::<1, 3, 2>();
            kani::cover(true, "bulk_steal_right steals 2 entries into non-empty left");
        }
    }

    fn check_insert_recursing_root_split<const LEAF_EDGE_IDX: usize>() {
        let mut root_slot = UnsafeCell::new(MaybeUninit::<InternalNode<u8, u8>>::uninit());
        let root_alloc = SingleSlotAllocator::new(&mut root_slot);
        let root_leaf = OwnedLeaf::from_new_leaf(Box::new(leaf_for_insertion(CAPACITY)));
        let orig_leaf_ptr = root_leaf.node;
        let mut root_opt: Option<Root<u8, u8>> = Some(root_leaf.forget_type());
        let (root_init, mut dormant_root) =
            super::super::borrow::DormantMutRef::new(&mut root_opt);
        let ForceResult::Leaf(leaf_mut) = root_init.as_mut().unwrap().borrow_mut().force() else {
            panic!("initial root is a leaf");
        };
        // SAFETY: `LEAF_EDGE_IDX <= CAPACITY` in the full leaf.
        let edge = unsafe { Handle::new_edge(leaf_mut, LEAF_EDGE_IDX) };
        let (key, val) = kani::any::<(u8, u8)>();

        let handle = edge.insert_recursing(key, val, Global, move |ins| {
            drop(ins.left);
            // SAFETY: Recursive insert dropped all prior borrows into `root_opt`.
            let root = unsafe { dormant_root.reborrow() }.as_mut().unwrap();
            root.push_internal_level(&root_alloc).push(ins.kv.0, ins.kv.1, ins.right);
        });

        let (stored_k, stored_v) = handle.reborrow().into_kv();
        assert_eq!((*stored_k, *stored_v), (key, val));
        let inserted_node = handle.into_node();
        let root_edge = inserted_node.reborrow().ascend().ok().unwrap();
        let ascended_root_ptr = root_edge.node.node;
        assert_eq!(root_edge.node.height(), 1);
        assert!(root_edge.into_node().ascend().is_err());

        let final_root = root_opt.as_ref().unwrap();
        assert_eq!(ascended_root_ptr, final_root.node);
        assert_eq!(final_root.height(), 1);
        assert_eq!(final_root.len(), 1);
        let ForceResult::Internal(final_int) = final_root.reborrow().force() else {
            panic!("split root must be internal");
        };
        assert_edge_child(final_int, 0, orig_leaf_ptr);
        let right_leaf_ptr = final_int.last_edge().descend().node;
        assert_ne!(right_leaf_ptr, orig_leaf_ptr);
        assert_edge_child(final_int, 1, right_leaf_ptr);
    }

    fn check_insert_recursing_parent_fit<
        const PARENT_LEN: usize,
        const CHILD_IDX: usize,
        const LEAF_EDGE_IDX: usize,
    >() {
        let mut children = [const { empty_leaf::<u8, u8>() }; CAPACITY + 1];
        children[CHILD_IDX] = leaf_for_insertion(CAPACITY);
        let mut root_int = empty_internal::<u8, u8>();
        let root_ref = internal_with_borrowed_children(&mut root_int, &mut children, PARENT_LEN);
        let root_ptr = root_ref.node;
        let mut orig_edges = [NonNull::dangling(); CAPACITY + 1];
        for i in 0..=PARENT_LEN {
            // SAFETY: `i <= PARENT_LEN` selects an initialized child edge.
            orig_edges[i] = unsafe { Handle::new_edge(root_ref.reborrow(), i) }.descend().node;
        }
        // SAFETY: `CHILD_IDX <= PARENT_LEN` selects an initialized leaf child edge.
        let ForceResult::Leaf(target_leaf) =
            unsafe { Handle::new_edge(root_ref, CHILD_IDX) }.descend().force()
        else {
            panic!("child at height 0 must be a leaf");
        };
        // SAFETY: `LEAF_EDGE_IDX <= CAPACITY` in the full leaf.
        let edge = unsafe { Handle::new_edge(target_leaf, LEAF_EDGE_IDX) };
        let (key, val) = kani::any::<(u8, u8)>();

        let handle = edge.insert_recursing(key, val, Global, |_| {
            panic!("non-full internal parent must absorb the leaf split without splitting root");
        });
        let (stored_k, stored_v) = handle.reborrow().into_kv();
        assert_eq!((*stored_k, *stored_v), (key, val));
        let inserted_node = handle.into_node();
        let inserted_leaf_ptr = inserted_node.node;
        let parent_edge = inserted_node.reborrow().ascend().ok().unwrap();
        let parent_view = parent_edge.into_node();
        assert_eq!(parent_view.node, root_ptr.cast());
        assert_eq!(parent_view.len(), PARENT_LEN + 1);
        assert!(parent_view.ascend().is_err());

        // Verify ALL parent edges after split absorption: unchanged prefix, newly inserted right
        // leaf at `CHILD_IDX + 1`, and shifted trailing children with repaired parent links.
        for i in 0..=CHILD_IDX {
            assert_edge_child(parent_view, i, orig_edges[i]);
        }
        // SAFETY: `CHILD_IDX + 1 <= PARENT_LEN + 1` holds the newly allocated right sibling leaf.
        let new_right_ptr =
            unsafe { Handle::new_edge(parent_view, CHILD_IDX + 1) }.descend().node;
        assert_ne!(new_right_ptr, orig_edges[CHILD_IDX]);
        assert_edge_child(parent_view, CHILD_IDX + 1, new_right_ptr);
        for i in (CHILD_IDX + 2)..=(PARENT_LEN + 1) {
            assert_edge_child(parent_view, i, orig_edges[i - 1]);
        }
        if LEAF_EDGE_IDX <= EDGE_IDX_LEFT_OF_CENTER {
            assert_eq!(inserted_leaf_ptr, orig_edges[CHILD_IDX]);
        } else {
            assert_eq!(inserted_leaf_ptr, new_right_ptr);
        }
    }

    // Real `Handle::insert_recursing` covering (1) full leaf root -> `split_root` callback
    // calling `root.push_internal_level(...).push(...)` for both left/right split halves, and
    // (2) full leaf child -> `ascend()` -> internal parent `insert_fit` + full parent-link repair
    // for insertions landing in both the left and newly allocated right leaf.
    #[kani::proof]
    fn harness_insert_recursing_split_and_ascend() {
        let case = kani::any_where(|c: &u8| *c < 4);
        match case {
            0 => {
                check_insert_recursing_root_split::<EDGE_IDX_LEFT_OF_CENTER>();
                kani::cover(true, "insert_recursing splits leaf root left-of-center via push_internal_level");
            }
            1 => {
                check_insert_recursing_root_split::<EDGE_IDX_RIGHT_OF_CENTER>();
                kani::cover(true, "insert_recursing splits leaf root right-of-center via push_internal_level");
            }
            2 => {
                check_insert_recursing_parent_fit::<2, 1, EDGE_IDX_LEFT_OF_CENTER>();
                kani::cover(true, "insert_recursing parent fit landing in left leaf");
            }
            _ => {
                check_insert_recursing_parent_fit::<2, 1, EDGE_IDX_RIGHT_OF_CENTER>();
                kani::cover(true, "insert_recursing parent fit landing in new right leaf");
            }
        }
    }
}
