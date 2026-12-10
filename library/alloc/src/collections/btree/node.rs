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

use core::marker::PhantomData;
use core::mem::{self, MaybeUninit};
use core::num::NonZero;
use core::ptr::{self, NonNull};
use core::slice::SliceIndex;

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
    unsafe fn init(this: *mut Self) {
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
    fn new<A: AllocatorClone>(alloc: A) -> Box<Self, A> {
        let mut leaf = Box::new_uninit_in(alloc);

        // SAFETY: `leaf` points to a `LeafNode`.
        unsafe { LeafNode::init(leaf.as_mut_ptr()) };
        // SAFETY: `leaf` was just initialized.
        unsafe { leaf.assume_init() }
    }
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
    unsafe fn new<A: AllocatorClone>(alloc: A) -> Box<Self, A> {
        let mut node = Box::<Self, _>::new_uninit_in(alloc);

        // SAFETY: argument points to the `node.data` `LeafNode`.
        unsafe { LeafNode::init(&raw mut (*node.as_mut_ptr()).data) };
        // SAFETY: `node.data` was just initialized and `node.edges` is MaybeUninit.
        unsafe { node.assume_init() }
    }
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
    fn clone(&self) -> Self {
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
    pub(super) fn new_leaf<A: AllocatorClone>(alloc: A) -> Self {
        Self::from_new_leaf(LeafNode::new(alloc))
    }

    fn from_new_leaf<A: AllocatorClone>(leaf: Box<LeafNode<K, V>, A>) -> Self {
        // The allocator must be dropped, not leaked.  See also `BTreeMap::alloc`.
        let (node, _alloc) = Box::into_non_null_with_allocator(leaf);
        NodeRef { height: 0, node, _marker: PhantomData }
    }
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::Internal> {
    /// Creates a new internal (height > 0) `NodeRef`
    fn new_internal<A: AllocatorClone>(child: Root<K, V>, alloc: A) -> Self {
        // ignore-tidy-undocumented-unsafe
        let mut new_node = unsafe { InternalNode::new(alloc) };
        new_node.edges[0].write(child.node);
        NodeRef::from_new_internal(new_node, NonZero::new(child.height + 1).unwrap())
    }

    /// Creates a new internal (height > 0) `NodeRef` from an existing internal node
    fn from_new_internal<A: AllocatorClone>(
        internal: Box<InternalNode<K, V>, A>,
        height: NonZero<usize>,
    ) -> Self {
        // The allocator must be dropped, not leaked.  See also `BTreeMap::alloc`.
        let (node, _alloc) = Box::into_non_null_with_allocator(internal);
        let mut this = NodeRef { height: height.into(), node: node.cast(), _marker: PhantomData };
        this.borrow_mut().correct_all_childrens_parent_links();
        this
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Unpack a node reference that was packed as `NodeRef::parent`.
    fn from_internal(node: NonNull<InternalNode<K, V>>, height: usize) -> Self {
        debug_assert!(height > 0);
        NodeRef { height, node: node.cast(), _marker: PhantomData }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Exposes the data of an internal node.
    ///
    /// Returns a raw ptr to avoid invalidating other references to this node.
    fn as_internal_ptr(this: &Self) -> *mut InternalNode<K, V> {
        // SAFETY: the static node type is `Internal`.
        this.node.as_ptr() as *mut InternalNode<K, V>
    }
}

impl<'a, K, V> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// Borrows exclusive access to the data of an internal node.
    fn as_internal_mut(&mut self) -> &mut InternalNode<K, V> {
        let ptr = Self::as_internal_ptr(self);
        // ignore-tidy-undocumented-unsafe
        unsafe { &mut *ptr }
    }
}

impl<BorrowType, K, V, Type> NodeRef<BorrowType, K, V, Type> {
    /// Finds the length of the node. This is the number of keys or values.
    /// The number of edges is `len() + 1`.
    /// Note that, despite being safe, calling this function can have the side effect
    /// of invalidating mutable references that unsafe code has created.
    pub(super) fn len(&self) -> usize {
        // SAFETY: We only access the `len` field here. If BorrowType is marker::ValMut,
        // there might be outstanding mutable references to values that we must not invalidate.
        unsafe { usize::from((*Self::as_leaf_ptr(self)).len) }
    }

    /// Returns the number of levels that the node and leaves are apart. Zero
    /// height means the node is a leaf itself. If you picture trees with the
    /// root on top, the number says at which elevation the node appears.
    /// If you picture trees with leaves on top, the number says how high
    /// the tree extends above the node.
    pub(super) fn height(&self) -> usize {
        self.height
    }

    /// Temporarily takes out another, immutable reference to the same node.
    pub(super) fn reborrow(&self) -> NodeRef<marker::Immut<'_>, K, V, Type> {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Exposes the leaf portion of any leaf or internal node.
    ///
    /// Returns a raw ptr to avoid invalidating other references to this node.
    fn as_leaf_ptr(this: &Self) -> *mut LeafNode<K, V> {
        // The node must be valid for at least the LeafNode portion.
        // This is not a reference in the NodeRef type because we don't know if
        // it should be unique or shared.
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
    pub(super) fn ascend(
        self,
    ) -> Result<Handle<NodeRef<BorrowType, K, V, marker::Internal>, marker::Edge>, Self> {
        const {
            assert!(BorrowType::TRAVERSAL_PERMIT);
        }

        // We need to use raw pointers to nodes because, if BorrowType is marker::ValMut,
        // there might be outstanding mutable references to values that we must not invalidate.
        let leaf_ptr: *const _ = Self::as_leaf_ptr(&self);
        // ignore-tidy-undocumented-unsafe
        unsafe { (*leaf_ptr).parent }
            .as_ref()
            .map(|parent| Handle {
                node: NodeRef::from_internal(*parent, self.height + 1),
                // ignore-tidy-undocumented-unsafe
                idx: unsafe { usize::from((*leaf_ptr).parent_idx.assume_init()) },
                _marker: PhantomData,
            })
            .ok_or(self)
    }

    pub(super) fn first_edge(self) -> Handle<Self, marker::Edge> {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self, 0) }
    }

    pub(super) fn last_edge(self) -> Handle<Self, marker::Edge> {
        let len = self.len();
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self, len) }
    }

    /// Note that `self` must be nonempty.
    pub(super) fn first_kv(self) -> Handle<Self, marker::KV> {
        let len = self.len();
        assert!(len > 0);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_kv(self, 0) }
    }

    /// Note that `self` must be nonempty.
    pub(super) fn last_kv(self) -> Handle<Self, marker::KV> {
        let len = self.len();
        assert!(len > 0);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_kv(self, len - 1) }
    }
}

impl<BorrowType, K, V, Type> NodeRef<BorrowType, K, V, Type> {
    /// Could be a public implementation of PartialEq, but only used in this module.
    fn eq(&self, other: &Self) -> bool {
        let Self { node, height, _marker } = self;
        if node.eq(&other.node) {
            debug_assert_eq!(*height, other.height);
            true
        } else {
            false
        }
    }
}

impl<'a, K: 'a, V: 'a, Type> NodeRef<marker::Immut<'a>, K, V, Type> {
    /// Exposes the leaf portion of any leaf or internal node in an immutable tree.
    fn into_leaf(self) -> &'a LeafNode<K, V> {
        let ptr = Self::as_leaf_ptr(&self);
        // SAFETY: there can be no mutable references into this tree borrowed as `Immut`.
        unsafe { &*ptr }
    }

    /// Borrows a view into the keys stored in the node.
    pub(super) fn keys(&self) -> &[K] {
        let leaf = self.into_leaf();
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
    ) -> Option<Handle<NodeRef<marker::Dying, K, V, marker::Internal>, marker::Edge>> {
        let height = self.height;
        let node = self.node;
        let ret = self.ascend().ok();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            alloc.deallocate(
                node.cast(),
                if height > 0 {
                    Layout::new::<InternalNode<K, V>>()
                } else {
                    Layout::new::<LeafNode<K, V>>()
                },
            );
        }
        ret
    }
    /// Drops all kvs in this node without deallocating the node itself
    ///
    /// # Safety
    ///
    /// - kvs in the node must be initialized and must not be accessed after this call.
    /// - No kvs in the node can be accessed through any other path while this function is running.
    pub(super) unsafe fn drop_kvs(&mut self) {
        struct DropGuard<'a, K, V> {
            node: &'a NodeRef<marker::Dying, K, V, marker::LeafOrInternal>,
            idx: usize,
        }
        impl<'a, K, V> Drop for DropGuard<'a, K, V> {
            fn drop(&mut self) {
                let len = self.node.len();
                for i in self.idx..len {
                    // SAFETY: i < len and the kv has been initialized and
                    // it won't use the i-th kv more than once.
                    unsafe {
                        let kv = Handle::new_kv(ptr::read(self.node), i);
                        kv.drop_key_val();
                    }
                }
            }
        }
        let len = self.len();
        for idx in 0..len {
            // If `kv.drop_key_val()` panics, the guard would drop
            // the rest and skip the panicked kv.
            let guard = DropGuard { node: self, idx: idx + 1 };
            // SAFETY: idx < len and the kv has been initialized and
            // it won't touch the idx-th more than once
            unsafe {
                let kv = Handle::new_kv(ptr::read(self), idx);
                kv.drop_key_val();
            }

            core::mem::forget(guard);
        }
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
    unsafe fn reborrow_mut(&mut self) -> NodeRef<marker::Mut<'_>, K, V, Type> {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Borrows exclusive access to the leaf portion of a leaf or internal node.
    fn as_leaf_mut(&mut self) -> &mut LeafNode<K, V> {
        let ptr = Self::as_leaf_ptr(self);
        // SAFETY: we have exclusive access to the entire node.
        unsafe { &mut *ptr }
    }

    /// Offers exclusive access to the leaf portion of a leaf or internal node.
    fn into_leaf_mut(mut self) -> &'a mut LeafNode<K, V> {
        let ptr = Self::as_leaf_ptr(&mut self);
        // SAFETY: we have exclusive access to the entire node.
        unsafe { &mut *ptr }
    }

    /// Returns a dormant copy of this node with its lifetime erased which can
    /// be reawakened later.
    pub(super) fn dormant(&self) -> NodeRef<marker::DormantMut, K, V, Type> {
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
    pub(super) unsafe fn awaken<'a>(self) -> NodeRef<marker::Mut<'a>, K, V, Type> {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

impl<K, V, Type> NodeRef<marker::Dying, K, V, Type> {
    /// Borrows exclusive access to the leaf portion of a dying leaf or internal node.
    fn as_leaf_dying(&mut self) -> &mut LeafNode<K, V> {
        let ptr = Self::as_leaf_ptr(self);
        // SAFETY: we have exclusive access to the entire node.
        unsafe { &mut *ptr }
    }
}

impl<'a, K: 'a, V: 'a, Type> NodeRef<marker::Mut<'a>, K, V, Type> {
    /// Borrows exclusive access to an element of the key storage area.
    ///
    /// # Safety
    /// `index` is in bounds of 0..CAPACITY
    unsafe fn key_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output
    where
        I: SliceIndex<[MaybeUninit<K>], Output = Output>,
    {
        // SAFETY: the caller will not be able to call further methods on self
        // until the key slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        unsafe { self.as_leaf_mut().keys.as_mut_slice().get_unchecked_mut(index) }
    }

    /// Borrows exclusive access to an element or slice of the node's value storage area.
    ///
    /// # Safety
    /// `index` is in bounds of 0..CAPACITY
    unsafe fn val_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output
    where
        I: SliceIndex<[MaybeUninit<V>], Output = Output>,
    {
        // SAFETY: the caller will not be able to call further methods on self
        // until the value slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        unsafe { self.as_leaf_mut().vals.as_mut_slice().get_unchecked_mut(index) }
    }
}

impl<'a, K: 'a, V: 'a> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// Borrows exclusive access to an element or slice of the node's storage area for edge contents.
    ///
    /// # Safety
    /// `index` is in bounds of 0..CAPACITY + 1
    unsafe fn edge_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output
    where
        I: SliceIndex<[MaybeUninit<BoxedNode<K, V>>], Output = Output>,
    {
        // SAFETY: the caller will not be able to call further methods on self
        // until the edge slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        unsafe { self.as_internal_mut().edges.as_mut_slice().get_unchecked_mut(index) }
    }
}

impl<'a, K, V, Type> NodeRef<marker::ValMut<'a>, K, V, Type> {
    /// # Safety
    /// - The node has more than `idx` initialized elements.
    unsafe fn into_key_val_mut_at(mut self, idx: usize) -> (&'a K, &'a mut V) {
        // We only create a reference to the one element we are interested in,
        // to avoid aliasing with outstanding references to other elements,
        // in particular, those returned to the caller in earlier iterations.
        let leaf = Self::as_leaf_ptr(&mut self);
        // ignore-tidy-undocumented-unsafe
        let keys = unsafe { &raw const (*leaf).keys };
        // ignore-tidy-undocumented-unsafe
        let vals = unsafe { &raw mut (*leaf).vals };
        // We must coerce to unsized array pointers because of Rust issue #74679.
        let keys: *const [_] = keys;
        let vals: *mut [_] = vals;
        // ignore-tidy-undocumented-unsafe
        let key = unsafe { (&*keys.get_unchecked(idx)).assume_init_ref() };
        // ignore-tidy-undocumented-unsafe
        let val = unsafe { (&mut *vals.get_unchecked_mut(idx)).assume_init_mut() };
        (key, val)
    }
}

impl<'a, K: 'a, V: 'a, Type> NodeRef<marker::Mut<'a>, K, V, Type> {
    /// Borrows exclusive access to the length of the node.
    pub(super) fn len_mut(&mut self) -> &mut u16 {
        &mut self.as_leaf_mut().len
    }
}

impl<'a, K, V> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// # Safety
    /// Every item returned by `range` is a valid edge index for the node.
    unsafe fn correct_childrens_parent_links<R: Iterator<Item = usize>>(&mut self, range: R) {
        for i in range {
            debug_assert!(i <= self.len());
            // ignore-tidy-undocumented-unsafe
            unsafe { Handle::new_edge(self.reborrow_mut(), i) }.correct_parent_link();
        }
    }

    fn correct_all_childrens_parent_links(&mut self) {
        let len = self.len();
        // ignore-tidy-undocumented-unsafe
        unsafe { self.correct_childrens_parent_links(0..=len) };
    }
}

impl<'a, K: 'a, V: 'a> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> {
    /// Sets the node's link to its parent edge,
    /// without invalidating other references to the node.
    fn set_parent_link(&mut self, parent: NonNull<InternalNode<K, V>>, parent_idx: usize) {
        let leaf = Self::as_leaf_ptr(self);
        // ignore-tidy-undocumented-unsafe
        unsafe { (*leaf).parent = Some(parent) };
        // ignore-tidy-undocumented-unsafe
        unsafe { (*leaf).parent_idx.write(parent_idx as u16) };
    }
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::LeafOrInternal> {
    /// Clears the root's link to its parent edge.
    fn clear_parent_link(&mut self) {
        let mut root_node = self.borrow_mut();
        let leaf = root_node.as_leaf_mut();
        leaf.parent = None;
    }
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::LeafOrInternal> {
    /// Returns a new owned tree, with its own root node that is initially empty.
    pub(super) fn new<A: AllocatorClone>(alloc: A) -> Self {
        NodeRef::new_leaf(alloc).forget_type()
    }

    /// Adds a new internal node with a single edge pointing to the previous root node,
    /// make that new node the root node, and return it. This increases the height by 1
    /// and is the opposite of `pop_internal_level`.
    pub(super) fn push_internal_level<A: AllocatorClone>(
        &mut self,
        alloc: A,
    ) -> NodeRef<marker::Mut<'_>, K, V, marker::Internal> {
        super::mem::take_mut(self, |old_root| NodeRef::new_internal(old_root, alloc).forget_type());

        // `self.borrow_mut()`, except that we just forgot we're internal now:
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Removes the internal root node, using its first child as the new root node.
    /// As it is intended only to be called when the root node has only one child,
    /// no cleanup is done on any of the keys, values and other children.
    /// This decreases the height by 1 and is the opposite of `push_internal_level`.
    ///
    /// Does not invalidate any handles or references pointing into the subtree
    /// rooted at the first child of `self`.
    ///
    /// Panics if there is no internal level, i.e., if the root node is a leaf.
    pub(super) fn pop_internal_level<A: AllocatorClone>(&mut self, alloc: A) {
        assert!(self.height > 0);

        let top = self.node;

        // SAFETY: we asserted to be internal.
        let mut internal_self = unsafe { self.borrow_mut().cast_to_internal_unchecked() };
        let internal_node = internal_self.as_internal_mut();
        // SAFETY: the first edge is always initialized.
        self.node = unsafe { internal_node.edges[0].assume_init_read() };
        self.height -= 1;
        self.clear_parent_link();

        // ignore-tidy-undocumented-unsafe
        unsafe {
            alloc.deallocate(top.cast(), Layout::new::<InternalNode<K, V>>());
        }
    }
}

impl<K, V, Type> NodeRef<marker::Owned, K, V, Type> {
    /// Mutably borrows the owned root node. Unlike `reborrow_mut`, this is safe
    /// because the return value cannot be used to destroy the root, and there
    /// cannot be other references to the tree.
    pub(super) fn borrow_mut(&mut self) -> NodeRef<marker::Mut<'_>, K, V, Type> {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Slightly mutably borrows the owned root node.
    pub(super) fn borrow_valmut(&mut self) -> NodeRef<marker::ValMut<'_>, K, V, Type> {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Irreversibly transitions to a reference that permits traversal and offers
    /// destructive methods and little else.
    pub(super) fn into_dying(self) -> NodeRef<marker::Dying, K, V, Type> {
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
    pub(super) unsafe fn push_with_handle<'b>(
        &mut self,
        key: K,
        val: V,
    ) -> Handle<NodeRef<marker::Mut<'b>, K, V, marker::Leaf>, marker::KV> {
        let len = self.len_mut();
        let idx = usize::from(*len);
        assert!(idx < CAPACITY);
        *len += 1;
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.key_area_mut(idx).write(key);
            self.val_area_mut(idx).write(val);
            Handle::new_kv(
                NodeRef { height: self.height, node: self.node, _marker: PhantomData },
                idx,
            )
        }
    }

    /// Adds a key-value pair to the end of the node, and returns
    /// the mutable reference of the inserted value.
    pub(super) fn push(&mut self, key: K, val: V) -> *mut V {
        // SAFETY: The unbound handle is no longer accessible.
        unsafe { self.push_with_handle(key, val).into_val_mut() }
    }
}

impl<'a, K: 'a, V: 'a> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// Adds a key-value pair, and an edge to go to the right of that pair,
    /// to the end of the node.
    pub(super) fn push(&mut self, key: K, val: V, edge: Root<K, V>) {
        assert!(edge.height == self.height - 1);

        let len = self.len_mut();
        let idx = usize::from(*len);
        assert!(idx < CAPACITY);
        *len += 1;
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.key_area_mut(idx).write(key);
            self.val_area_mut(idx).write(val);
            self.edge_area_mut(idx + 1).write(edge.node);
            Handle::new_edge(self.reborrow_mut(), idx + 1).correct_parent_link();
        }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Leaf> {
    /// Removes any static information asserting that this node is a `Leaf` node.
    pub(super) fn forget_type(self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal> {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Removes any static information asserting that this node is an `Internal` node.
    pub(super) fn forget_type(self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal> {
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
    > {
        if self.height == 0 {
            ForceResult::Leaf(NodeRef {
                height: self.height,
                node: self.node,
                _marker: PhantomData,
            })
        } else {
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
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::Leaf> {
        debug_assert!(self.height == 0);
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Unsafely asserts to the compiler the static information that this node is an `Internal`.
    unsafe fn cast_to_internal_unchecked(self) -> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
        debug_assert!(self.height > 0);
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
    fn clone(&self) -> Self {
        *self
    }
}

impl<Node, Type> Handle<Node, Type> {
    /// Retrieves the node that contains the edge or key-value pair this handle points to.
    pub(super) fn into_node(self) -> Node {
        self.node
    }

    /// Returns the position of this handle in the node.
    pub(super) fn idx(&self) -> usize {
        self.idx
    }
}

impl<BorrowType, K, V, NodeType> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV> {
    /// Creates a new handle to a key-value pair in `node`.
    /// Unsafe because the caller must ensure that `idx < node.len()`.
    pub(super) unsafe fn new_kv(node: NodeRef<BorrowType, K, V, NodeType>, idx: usize) -> Self {
        debug_assert!(idx < node.len());

        Handle { node, idx, _marker: PhantomData }
    }

    pub(super) fn left_edge(self) -> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::Edge> {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node, self.idx) }
    }

    pub(super) fn right_edge(self) -> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::Edge> {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node, self.idx + 1) }
    }
}

impl<BorrowType, K, V, NodeType, HandleType> PartialEq
    for Handle<NodeRef<BorrowType, K, V, NodeType>, HandleType>
{
    fn eq(&self, other: &Self) -> bool {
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
    ) -> Handle<NodeRef<marker::Immut<'_>, K, V, NodeType>, HandleType> {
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
    ) -> Handle<NodeRef<marker::Mut<'_>, K, V, NodeType>, HandleType> {
        // We can't use Handle::new_kv or Handle::new_edge because we don't know our type
        // ignore-tidy-undocumented-unsafe
        Handle { node: unsafe { self.node.reborrow_mut() }, idx: self.idx, _marker: PhantomData }
    }

    /// Returns a dormant copy of this handle which can be reawakened later.
    ///
    /// See `DormantMutRef` for more details.
    pub(super) fn dormant(
        &self,
    ) -> Handle<NodeRef<marker::DormantMut, K, V, NodeType>, HandleType> {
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
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, HandleType> {
        // ignore-tidy-undocumented-unsafe
        Handle { node: unsafe { self.node.awaken() }, idx: self.idx, _marker: PhantomData }
    }
}

impl<BorrowType, K, V, NodeType> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::Edge> {
    /// Creates a new handle to an edge in `node`.
    /// Unsafe because the caller must ensure that `idx <= node.len()`.
    pub(super) unsafe fn new_edge(node: NodeRef<BorrowType, K, V, NodeType>, idx: usize) -> Self {
        debug_assert!(idx <= node.len());

        Handle { node, idx, _marker: PhantomData }
    }

    pub(super) fn left_kv(
        self,
    ) -> Result<Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV>, Self> {
        if self.idx > 0 {
            // ignore-tidy-undocumented-unsafe
            Ok(unsafe { Handle::new_kv(self.node, self.idx - 1) })
        } else {
            Err(self)
        }
    }

    pub(super) fn right_kv(
        self,
    ) -> Result<Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV>, Self> {
        if self.idx < self.node.len() {
            // ignore-tidy-undocumented-unsafe
            Ok(unsafe { Handle::new_kv(self.node, self.idx) })
        } else {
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
fn splitpoint(edge_idx: usize) -> (usize, LeftOrRight<usize>) {
    debug_assert!(edge_idx <= CAPACITY);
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
    unsafe fn insert_fit(
        mut self,
        key: K,
        val: V,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::KV> {
        debug_assert!(self.node.len() < CAPACITY);
        let new_len = self.node.len() + 1;

        // ignore-tidy-undocumented-unsafe
        unsafe {
            slice_insert(self.node.key_area_mut(..new_len), self.idx, key);
            slice_insert(self.node.val_area_mut(..new_len), self.idx, val);
            *self.node.len_mut() = new_len as u16;

            Handle::new_kv(self.node, self.idx)
        }
    }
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
    ) {
        if self.node.len() < CAPACITY {
            // SAFETY: There is enough space in the node for insertion.
            let handle = unsafe { self.insert_fit(key, val) };
            (None, handle.dormant())
        } else {
            let (middle_kv_idx, insertion) = splitpoint(self.idx);
            // ignore-tidy-undocumented-unsafe
            let middle = unsafe { Handle::new_kv(self.node, middle_kv_idx) };
            let mut result = middle.split(alloc);
            let insertion_edge = match insertion {
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Left(insert_idx) => unsafe {
                    Handle::new_edge(result.left.reborrow_mut(), insert_idx)
                },
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Right(insert_idx) => unsafe {
                    Handle::new_edge(result.right.borrow_mut(), insert_idx)
                },
            };
            // SAFETY: We just split the node, so there is enough space for
            // insertion.
            let handle = unsafe { insertion_edge.insert_fit(key, val).dormant() };
            (Some(result), handle)
        }
    }
}

impl<'a, K, V> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::Edge> {
    /// Fixes the parent pointer and index in the child node that this edge
    /// links to. This is useful when the ordering of edges has been changed,
    fn correct_parent_link(self) {
        // Create backpointer without invalidating other references to the node.
        // ignore-tidy-undocumented-unsafe
        let ptr = unsafe { NonNull::new_unchecked(NodeRef::as_internal_ptr(&self.node)) };
        let idx = self.idx;
        let mut child = self.descend();
        child.set_parent_link(ptr, idx);
    }
}

impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::Edge> {
    /// Inserts a new key-value pair and an edge that will go to the right of that new pair
    /// between this edge and the key-value pair to the right of this edge. This method assumes
    /// that there is enough space in the node for the new pair to fit.
    fn insert_fit(&mut self, key: K, val: V, edge: Root<K, V>) {
        debug_assert!(self.node.len() < CAPACITY);
        debug_assert!(edge.height == self.node.height - 1);
        let new_len = self.node.len() + 1;

        // ignore-tidy-undocumented-unsafe
        unsafe {
            slice_insert(self.node.key_area_mut(..new_len), self.idx, key);
            slice_insert(self.node.val_area_mut(..new_len), self.idx, val);
            slice_insert(self.node.edge_area_mut(..new_len + 1), self.idx + 1, edge.node);
            *self.node.len_mut() = new_len as u16;

            self.node.correct_childrens_parent_links(self.idx + 1..new_len + 1);
        }
    }

    /// Inserts a new key-value pair and an edge that will go to the right of that new pair
    /// between this edge and the key-value pair to the right of this edge. This method splits
    /// the node if there isn't enough room.
    fn insert<A: AllocatorClone>(
        mut self,
        key: K,
        val: V,
        edge: Root<K, V>,
        alloc: A,
    ) -> Option<SplitResult<'a, K, V, marker::Internal>> {
        assert!(edge.height == self.node.height - 1);

        if self.node.len() < CAPACITY {
            self.insert_fit(key, val, edge);
            None
        } else {
            let (middle_kv_idx, insertion) = splitpoint(self.idx);
            // ignore-tidy-undocumented-unsafe
            let middle = unsafe { Handle::new_kv(self.node, middle_kv_idx) };
            let mut result = middle.split(alloc);
            let mut insertion_edge = match insertion {
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Left(insert_idx) => unsafe {
                    Handle::new_edge(result.left.reborrow_mut(), insert_idx)
                },
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Right(insert_idx) => unsafe {
                    Handle::new_edge(result.right.borrow_mut(), insert_idx)
                },
            };
            insertion_edge.insert_fit(key, val, edge);
            Some(result)
        }
    }
}

impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::Edge> {
    /// Inserts a new key-value pair between the key-value pairs to the right and left of
    /// this edge. This method splits the node if there isn't enough room, and tries to
    /// insert the split off portion into the parent node recursively, until the root is reached.
    ///
    /// If the returned result is some `SplitResult`, the `left` field will be the root node.
    /// The returned pointer points to the inserted value, which in the case of `SplitResult`
    /// is in the `left` or `right` tree.
    pub(super) fn insert_recursing<A: AllocatorClone>(
        self,
        key: K,
        value: V,
        alloc: A,
        split_root: impl FnOnce(SplitResult<'a, K, V, marker::LeafOrInternal>),
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::KV> {
        let (mut split, handle) = match self.insert(key, value, alloc.clone()) {
            // SAFETY: we have finished splitting and can now re-awaken the
            // handle to the inserted element.
            (None, handle) => return unsafe { handle.awaken() },
            (Some(split), handle) => (split.forget_node_type(), handle),
        };

        loop {
            split = match split.left.ascend() {
                Ok(parent) => {
                    match parent.insert(split.kv.0, split.kv.1, split.right, alloc.clone()) {
                        // SAFETY: we have finished splitting and can now re-awaken the
                        // handle to the inserted element.
                        None => return unsafe { handle.awaken() },
                        Some(split) => split.forget_node_type(),
                    }
                }
                Err(root) => {
                    split_root(SplitResult { left: root, ..split });
                    // SAFETY: we have finished splitting and can now re-awaken the
                    // handle to the inserted element.
                    return unsafe { handle.awaken() };
                }
            };
        }
    }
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
    pub(super) fn descend(self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal> {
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
        let parent_ptr = NodeRef::as_internal_ptr(&self.node);
        // ignore-tidy-undocumented-unsafe
        let node = unsafe { (*parent_ptr).edges.get_unchecked(self.idx).assume_init_read() };
        NodeRef { node, height: self.node.height - 1, _marker: PhantomData }
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Immut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn into_kv(self) -> (&'a K, &'a V) {
        debug_assert!(self.idx < self.node.len());
        let leaf = self.node.into_leaf();
        // ignore-tidy-undocumented-unsafe
        let k = unsafe { leaf.keys.get_unchecked(self.idx).assume_init_ref() };
        // ignore-tidy-undocumented-unsafe
        let v = unsafe { leaf.vals.get_unchecked(self.idx).assume_init_ref() };
        (k, v)
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn key_mut(&mut self) -> &mut K {
        // ignore-tidy-undocumented-unsafe
        unsafe { self.node.key_area_mut(self.idx).assume_init_mut() }
    }

    pub(super) fn into_val_mut(self) -> &'a mut V {
        debug_assert!(self.idx < self.node.len());
        let leaf = self.node.into_leaf_mut();
        // ignore-tidy-undocumented-unsafe
        unsafe { leaf.vals.get_unchecked_mut(self.idx).assume_init_mut() }
    }

    pub(super) fn into_kv_mut(self) -> (&'a mut K, &'a mut V) {
        debug_assert!(self.idx < self.node.len());
        let leaf = self.node.into_leaf_mut();
        // ignore-tidy-undocumented-unsafe
        let k = unsafe { leaf.keys.get_unchecked_mut(self.idx).assume_init_mut() };
        // ignore-tidy-undocumented-unsafe
        let v = unsafe { leaf.vals.get_unchecked_mut(self.idx).assume_init_mut() };
        (k, v)
    }
}

impl<'a, K, V, NodeType> Handle<NodeRef<marker::ValMut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn into_kv_valmut(self) -> (&'a K, &'a mut V) {
        // ignore-tidy-undocumented-unsafe
        unsafe { self.node.into_key_val_mut_at(self.idx) }
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn kv_mut(&mut self) -> (&mut K, &mut V) {
        debug_assert!(self.idx < self.node.len());
        // We cannot call separate key and value methods, because calling the second one
        // invalidates the reference returned by the first.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let leaf = self.node.as_leaf_mut();
            let key = leaf.keys.get_unchecked_mut(self.idx).assume_init_mut();
            let val = leaf.vals.get_unchecked_mut(self.idx).assume_init_mut();
            (key, val)
        }
    }

    /// Replaces the key and value that the KV handle refers to.
    pub(super) fn replace_kv(&mut self, k: K, v: V) -> (K, V) {
        let (key, val) = self.kv_mut();
        (mem::replace(key, k), mem::replace(val, v))
    }
}

impl<K, V, NodeType> Handle<NodeRef<marker::Dying, K, V, NodeType>, marker::KV> {
    /// Extracts the key and value that the KV handle refers to.
    /// # Safety
    /// The node that the handle refers to must not yet have been deallocated.
    pub(super) unsafe fn into_key_val(mut self) -> (K, V) {
        debug_assert!(self.idx < self.node.len());
        let leaf = self.node.as_leaf_dying();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let key = leaf.keys.get_unchecked_mut(self.idx).assume_init_read();
            let val = leaf.vals.get_unchecked_mut(self.idx).assume_init_read();
            (key, val)
        }
    }

    /// Drops the key and value that the KV handle refers to.
    /// # Safety
    /// The node that the handle refers to must not yet have been deallocated.
    #[inline]
    pub(super) unsafe fn drop_key_val(mut self) {
        // Run the destructor of the value even if the destructor of the key panics.
        struct Dropper<'a, T>(&'a mut MaybeUninit<T>);
        impl<T> Drop for Dropper<'_, T> {
            #[inline]
            fn drop(&mut self) {
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.0.assume_init_drop();
                }
            }
        }

        debug_assert!(self.idx < self.node.len());
        let leaf = self.node.as_leaf_dying();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let key = leaf.keys.get_unchecked_mut(self.idx);
            let val = leaf.vals.get_unchecked_mut(self.idx);
            let _guard = Dropper(val);
            key.assume_init_drop();
            // dropping the guard will drop the value
        }
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, marker::KV> {
    /// Helps implementations of `split` for a particular `NodeType`,
    /// by taking care of leaf data.
    fn split_leaf_data(&mut self, new_node: &mut LeafNode<K, V>) -> (K, V) {
        debug_assert!(self.idx < self.node.len());
        let old_len = self.node.len();
        let new_len = old_len - self.idx - 1;
        new_node.len = new_len as u16;
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let k = self.node.key_area_mut(self.idx).assume_init_read();
            let v = self.node.val_area_mut(self.idx).assume_init_read();

            move_to_slice(
                self.node.key_area_mut(self.idx + 1..old_len),
                &mut new_node.keys[..new_len],
            );
            move_to_slice(
                self.node.val_area_mut(self.idx + 1..old_len),
                &mut new_node.vals[..new_len],
            );

            *self.node.len_mut() = self.idx as u16;
            (k, v)
        }
    }
}

impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::KV> {
    /// Splits the underlying node into three parts:
    ///
    /// - The node is truncated to only contain the key-value pairs to the left of
    ///   this handle.
    /// - The key and value pointed to by this handle are extracted.
    /// - All the key-value pairs to the right of this handle are put into a newly
    ///   allocated node.
    pub(super) fn split<A: AllocatorClone>(
        mut self,
        alloc: A,
    ) -> SplitResult<'a, K, V, marker::Leaf> {
        let mut new_node = LeafNode::new(alloc);

        let kv = self.split_leaf_data(&mut new_node);

        let right = NodeRef::from_new_leaf(new_node);
        SplitResult { left: self.node, kv, right }
    }

    /// Removes the key-value pair pointed to by this handle and returns it, along with the edge
    /// that the key-value pair collapsed into.
    pub(super) fn remove(
        mut self,
    ) -> ((K, V), Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::Edge>) {
        let old_len = self.node.len();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let k = slice_remove(self.node.key_area_mut(..old_len), self.idx);
            let v = slice_remove(self.node.val_area_mut(..old_len), self.idx);
            *self.node.len_mut() = (old_len - 1) as u16;
            ((k, v), self.left_edge())
        }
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
    pub(super) fn split<A: AllocatorClone>(
        mut self,
        alloc: A,
    ) -> SplitResult<'a, K, V, marker::Internal> {
        let old_len = self.node.len();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let mut new_node = InternalNode::new(alloc);
            let kv = self.split_leaf_data(&mut new_node.data);
            let new_len = usize::from(new_node.data.len);
            move_to_slice(
                self.node.edge_area_mut(self.idx + 1..old_len + 1),
                &mut new_node.edges[..new_len + 1],
            );

            // SAFETY: self is `marker::Internal`, so `self.node.height` is positive
            let height = NonZero::new_unchecked(self.node.height);
            let right = NodeRef::from_new_internal(new_node, height);

            SplitResult { left: self.node, kv, right }
        }
    }
}

/// Represents a session for evaluating and performing a balancing operation
/// around an internal key-value pair.
pub(super) struct BalancingContext<'a, K, V> {
    parent: Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::KV>,
    left_child: NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
    right_child: NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
}

impl<'a, K, V> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::KV> {
    pub(super) fn consider_for_balancing(self) -> BalancingContext<'a, K, V> {
        // ignore-tidy-undocumented-unsafe
        let self1 = unsafe { ptr::read(&self) };
        // ignore-tidy-undocumented-unsafe
        let self2 = unsafe { ptr::read(&self) };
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
    pub(super) fn choose_parent_kv(self) -> Result<LeftOrRight<BalancingContext<'a, K, V>>, Self> {
        // ignore-tidy-undocumented-unsafe
        match unsafe { ptr::read(&self) }.ascend() {
            Ok(parent_edge) => match parent_edge.left_kv() {
                Ok(left_parent_kv) => Ok(LeftOrRight::Left(BalancingContext {
                    // ignore-tidy-undocumented-unsafe
                    parent: unsafe { ptr::read(&left_parent_kv) },
                    left_child: left_parent_kv.left_edge().descend(),
                    right_child: self,
                })),
                Err(parent_edge) => match parent_edge.right_kv() {
                    Ok(right_parent_kv) => Ok(LeftOrRight::Right(BalancingContext {
                        // ignore-tidy-undocumented-unsafe
                        parent: unsafe { ptr::read(&right_parent_kv) },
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
    pub(super) fn left_child_len(&self) -> usize {
        self.left_child.len()
    }

    pub(super) fn right_child_len(&self) -> usize {
        self.right_child.len()
    }

    pub(super) fn into_left_child(self) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> {
        self.left_child
    }

    pub(super) fn into_right_child(self) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> {
        self.right_child
    }

    /// Returns whether merging is possible, i.e., whether there is enough room
    /// in a node to combine the central KV with both adjacent child nodes.
    pub(super) fn can_merge(&self) -> bool {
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
    ) -> R {
        let Handle { node: mut parent_node, idx: parent_idx, _marker } = self.parent;
        let old_parent_len = parent_node.len();
        let mut left_node = self.left_child;
        let old_left_len = left_node.len();
        let mut right_node = self.right_child;
        let right_len = right_node.len();
        let new_left_len = old_left_len + 1 + right_len;

        assert!(new_left_len <= CAPACITY);

        // ignore-tidy-undocumented-unsafe
        unsafe {
            *left_node.len_mut() = new_left_len as u16;

            let parent_key = slice_remove(parent_node.key_area_mut(..old_parent_len), parent_idx);
            left_node.key_area_mut(old_left_len).write(parent_key);
            move_to_slice(
                right_node.key_area_mut(..right_len),
                left_node.key_area_mut(old_left_len + 1..new_left_len),
            );

            let parent_val = slice_remove(parent_node.val_area_mut(..old_parent_len), parent_idx);
            left_node.val_area_mut(old_left_len).write(parent_val);
            move_to_slice(
                right_node.val_area_mut(..right_len),
                left_node.val_area_mut(old_left_len + 1..new_left_len),
            );

            slice_remove(parent_node.edge_area_mut(..old_parent_len + 1), parent_idx + 1);
            parent_node.correct_childrens_parent_links(parent_idx + 1..old_parent_len);
            *parent_node.len_mut() -= 1;

            if parent_node.height > 1 {
                // SAFETY: the height of the nodes being merged is one below the height
                // of the node of this edge, thus above zero, so they are internal.
                let mut left_node = left_node.reborrow_mut().cast_to_internal_unchecked();
                let mut right_node = right_node.cast_to_internal_unchecked();
                move_to_slice(
                    right_node.edge_area_mut(..right_len + 1),
                    left_node.edge_area_mut(old_left_len + 1..new_left_len + 1),
                );

                left_node.correct_childrens_parent_links(old_left_len + 1..new_left_len + 1);

                alloc.deallocate(right_node.node.cast(), Layout::new::<InternalNode<K, V>>());
            } else {
                alloc.deallocate(right_node.node.cast(), Layout::new::<LeafNode<K, V>>());
            }
        }
        result(parent_node, left_node)
    }

    /// Merges the parent's key-value pair and both adjacent child nodes into
    /// the left child node and returns the shrunk parent node.
    ///
    /// Panics unless we `.can_merge()`.
    pub(super) fn merge_tracking_parent<A: AllocatorClone>(
        self,
        alloc: A,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
        self.do_merge(|parent, _child| parent, alloc)
    }

    /// Merges the parent's key-value pair and both adjacent child nodes into
    /// the left child node and returns that child node.
    ///
    /// Panics unless we `.can_merge()`.
    pub(super) fn merge_tracking_child<A: AllocatorClone>(
        self,
        alloc: A,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> {
        self.do_merge(|_parent, child| child, alloc)
    }

    /// Merges the parent's key-value pair and both adjacent child nodes into
    /// the left child node and returns the edge handle in that child node
    /// where the tracked child edge ended up,
    ///
    /// Panics unless we `.can_merge()`.
    pub(super) fn merge_tracking_child_edge<A: AllocatorClone>(
        self,
        track_edge_idx: LeftOrRight<usize>,
        alloc: A,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge> {
        let old_left_len = self.left_child.len();
        let right_len = self.right_child.len();
        assert!(match track_edge_idx {
            LeftOrRight::Left(idx) => idx <= old_left_len,
            LeftOrRight::Right(idx) => idx <= right_len,
        });
        let child = self.merge_tracking_child(alloc);
        let new_idx = match track_edge_idx {
            LeftOrRight::Left(idx) => idx,
            LeftOrRight::Right(idx) => old_left_len + 1 + idx,
        };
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
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge> {
        self.bulk_steal_left(1);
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
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge> {
        self.bulk_steal_right(1);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.left_child, track_left_edge_idx) }
    }

    /// This does stealing similar to `steal_left` but steals multiple elements at once.
    pub(super) fn bulk_steal_left(&mut self, count: usize) {
        assert!(count > 0);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let left_node = &mut self.left_child;
            let old_left_len = left_node.len();
            let right_node = &mut self.right_child;
            let old_right_len = right_node.len();

            // Make sure that we may steal safely.
            assert!(old_right_len + count <= CAPACITY);
            assert!(old_left_len >= count);

            let new_left_len = old_left_len - count;
            let new_right_len = old_right_len + count;
            *left_node.len_mut() = new_left_len as u16;
            *right_node.len_mut() = new_right_len as u16;

            // Move leaf data.
            {
                // Make room for stolen elements in the right child.
                slice_shr(right_node.key_area_mut(..new_right_len), count);
                slice_shr(right_node.val_area_mut(..new_right_len), count);

                // Move elements from the left child to the right one.
                move_to_slice(
                    left_node.key_area_mut(new_left_len + 1..old_left_len),
                    right_node.key_area_mut(..count - 1),
                );
                move_to_slice(
                    left_node.val_area_mut(new_left_len + 1..old_left_len),
                    right_node.val_area_mut(..count - 1),
                );

                // Move the leftmost stolen pair to the parent.
                let k = left_node.key_area_mut(new_left_len).assume_init_read();
                let v = left_node.val_area_mut(new_left_len).assume_init_read();
                let (k, v) = self.parent.replace_kv(k, v);

                // Move parent's key-value pair to the right child.
                right_node.key_area_mut(count - 1).write(k);
                right_node.val_area_mut(count - 1).write(v);
            }

            match (left_node.reborrow_mut().force(), right_node.reborrow_mut().force()) {
                (ForceResult::Internal(mut left), ForceResult::Internal(mut right)) => {
                    // Make room for stolen edges.
                    slice_shr(right.edge_area_mut(..new_right_len + 1), count);

                    // Steal edges.
                    move_to_slice(
                        left.edge_area_mut(new_left_len + 1..old_left_len + 1),
                        right.edge_area_mut(..count),
                    );

                    right.correct_childrens_parent_links(0..new_right_len + 1);
                }
                (ForceResult::Leaf(_), ForceResult::Leaf(_)) => {}
                _ => unreachable!(),
            }
        }
    }

    /// The symmetric clone of `bulk_steal_left`.
    pub(super) fn bulk_steal_right(&mut self, count: usize) {
        assert!(count > 0);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let left_node = &mut self.left_child;
            let old_left_len = left_node.len();
            let right_node = &mut self.right_child;
            let old_right_len = right_node.len();

            // Make sure that we may steal safely.
            assert!(old_left_len + count <= CAPACITY);
            assert!(old_right_len >= count);

            let new_left_len = old_left_len + count;
            let new_right_len = old_right_len - count;
            *left_node.len_mut() = new_left_len as u16;
            *right_node.len_mut() = new_right_len as u16;

            // Move leaf data.
            {
                // Move the rightmost stolen pair to the parent.
                let k = right_node.key_area_mut(count - 1).assume_init_read();
                let v = right_node.val_area_mut(count - 1).assume_init_read();
                let (k, v) = self.parent.replace_kv(k, v);

                // Move parent's key-value pair to the left child.
                left_node.key_area_mut(old_left_len).write(k);
                left_node.val_area_mut(old_left_len).write(v);

                // Move elements from the right child to the left one.
                move_to_slice(
                    right_node.key_area_mut(..count - 1),
                    left_node.key_area_mut(old_left_len + 1..new_left_len),
                );
                move_to_slice(
                    right_node.val_area_mut(..count - 1),
                    left_node.val_area_mut(old_left_len + 1..new_left_len),
                );

                // Fill gap where stolen elements used to be.
                slice_shl(right_node.key_area_mut(..old_right_len), count);
                slice_shl(right_node.val_area_mut(..old_right_len), count);
            }

            match (left_node.reborrow_mut().force(), right_node.reborrow_mut().force()) {
                (ForceResult::Internal(mut left), ForceResult::Internal(mut right)) => {
                    // Steal edges.
                    move_to_slice(
                        right.edge_area_mut(..count),
                        left.edge_area_mut(old_left_len + 1..new_left_len + 1),
                    );

                    // Fill gap where stolen edges used to be.
                    slice_shl(right.edge_area_mut(..old_right_len + 1), count);

                    left.correct_childrens_parent_links(old_left_len + 1..new_left_len + 1);
                    right.correct_childrens_parent_links(0..new_right_len + 1);
                }
                (ForceResult::Leaf(_), ForceResult::Leaf(_)) => {}
                _ => unreachable!(),
            }
        }
    }
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Leaf>, marker::Edge> {
    pub(super) fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::Edge> {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node.forget_type(), self.idx) }
    }
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Internal>, marker::Edge> {
    pub(super) fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::Edge> {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node.forget_type(), self.idx) }
    }
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Leaf>, marker::KV> {
    pub(super) fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::KV> {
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
    > {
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
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, Type> {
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
    ) {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let new_left_len = self.idx;
            let mut left_node = self.reborrow_mut().into_node();
            let old_left_len = left_node.len();

            let new_right_len = old_left_len - new_left_len;
            let mut right_node = right.reborrow_mut();

            assert!(right_node.len() == 0);
            assert!(left_node.height == right_node.height);

            if new_right_len > 0 {
                *left_node.len_mut() = new_left_len as u16;
                *right_node.len_mut() = new_right_len as u16;

                move_to_slice(
                    left_node.key_area_mut(new_left_len..old_left_len),
                    right_node.key_area_mut(..new_right_len),
                );
                move_to_slice(
                    left_node.val_area_mut(new_left_len..old_left_len),
                    right_node.val_area_mut(..new_right_len),
                );
                match (left_node.force(), right_node.force()) {
                    (ForceResult::Internal(mut left), ForceResult::Internal(mut right)) => {
                        move_to_slice(
                            left.edge_area_mut(new_left_len + 1..old_left_len + 1),
                            right.edge_area_mut(1..new_right_len + 1),
                        );
                        right.correct_childrens_parent_links(1..new_right_len + 1);
                    }
                    (ForceResult::Leaf(_), ForceResult::Leaf(_)) => {}
                    _ => unreachable!(),
                }
            }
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
    pub(super) fn forget_node_type(self) -> SplitResult<'a, K, V, marker::LeafOrInternal> {
        SplitResult { left: self.left.forget_type(), kv: self.kv, right: self.right.forget_type() }
    }
}

impl<'a, K, V> SplitResult<'a, K, V, marker::Internal> {
    pub(super) fn forget_node_type(self) -> SplitResult<'a, K, V, marker::LeafOrInternal> {
        SplitResult { left: self.left.forget_type(), kv: self.kv, right: self.right.forget_type() }
    }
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
unsafe fn slice_insert<T>(slice: &mut [MaybeUninit<T>], idx: usize, val: T) {
    let len = slice.len();
    debug_assert!(len > idx);
    let slice_ptr = slice.as_mut_ptr();
    // ignore-tidy-undocumented-unsafe
    unsafe {
        if len > idx + 1 {
            ptr::copy(slice_ptr.add(idx), slice_ptr.add(idx + 1), len - idx - 1);
        }
        (*slice_ptr.add(idx)).write(val);
    }
}

/// Removes and returns a value from a slice of all initialized elements, leaving behind one
/// trailing uninitialized element.
///
/// # Safety
/// The slice has more than `idx` elements.
unsafe fn slice_remove<T>(slice: &mut [MaybeUninit<T>], idx: usize) -> T {
    let len = slice.len();
    debug_assert!(idx < len);
    let slice_ptr = slice.as_mut_ptr();
    // ignore-tidy-undocumented-unsafe
    unsafe {
        let ret = (*slice_ptr.add(idx)).assume_init_read();
        ptr::copy(slice_ptr.add(idx + 1), slice_ptr.add(idx), len - idx - 1);
        ret
    }
}

/// Shifts the elements in a slice `distance` positions to the left.
///
/// # Safety
/// The slice has at least `distance` elements.
unsafe fn slice_shl<T>(slice: &mut [MaybeUninit<T>], distance: usize) {
    let slice_ptr = slice.as_mut_ptr();
    // ignore-tidy-undocumented-unsafe
    unsafe {
        ptr::copy(slice_ptr.add(distance), slice_ptr, slice.len() - distance);
    }
}

/// Shifts the elements in a slice `distance` positions to the right.
///
/// # Safety
/// The slice has at least `distance` elements.
unsafe fn slice_shr<T>(slice: &mut [MaybeUninit<T>], distance: usize) {
    let slice_ptr = slice.as_mut_ptr();
    // ignore-tidy-undocumented-unsafe
    unsafe {
        ptr::copy(slice_ptr, slice_ptr.add(distance), slice.len() - distance);
    }
}

/// Moves all values from a slice of initialized elements to a slice
/// of uninitialized elements, leaving behind `src` as all uninitialized.
/// Works like `dst.copy_from_slice(src)` but does not require `T` to be `Copy`.
fn move_to_slice<T>(src: &mut [MaybeUninit<T>], dst: &mut [MaybeUninit<T>]) {
    assert!(src.len() == dst.len());
    // ignore-tidy-undocumented-unsafe
    unsafe {
        ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), src.len());
    }
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    #![allow(missing_docs)]

    use core::kani;

    use super::*;
    use crate::alloc::Global;

    /// Concrete key/value types used across verification harnesses:
    /// - Distinct sizes and alignments (1 byte vs 2 bytes).
    /// - Both `NonZero<u8>` and `NonZero<u16>` have invalid niche `0`, so any
    ///   out-of-bounds read of uninitialized `MaybeUninit<K>` / `MaybeUninit<V>`
    ///   storage or misaligned pointer immediately triggers Kani's invalid-value UB check.
    type K = NonZero<u8>;
    type V = NonZero<u16>;

    /// Initializes `keys[0..len]` and `vals[0..len]` without a loop so CBMC
    /// does not require global `#[kani::unwind]` bounds for harness setup.
    macro_rules! init_kv_slots {
        ($keys:expr, $vals:expr, $len:expr) => {{
            const {
                assert!(CAPACITY == 11);
            }
            macro_rules! init_one {
                ($idx:expr) => {
                    if $idx < $len {
                        $keys[$idx].write(kani::any());
                        $vals[$idx].write(kani::any());
                    }
                };
            }
            init_one!(0);
            init_one!(1);
            init_one!(2);
            init_one!(3);
            init_one!(4);
            init_one!(5);
            init_one!(6);
            init_one!(7);
            init_one!(8);
            init_one!(9);
            init_one!(10);
        }};
    }

    /// Allocates a valid `LeafNode<K, V>` with `len` initialized key/value pairs
    /// (`len <= CAPACITY`). Slots `len..CAPACITY` and `parent_idx` are left
    /// genuinely uninitialized so any out-of-bounds or invalid read is caught.
    fn make_leaf(len: usize) -> NodeRef<marker::Owned, K, V, marker::Leaf> {
        assert!(len <= CAPACITY);
        let mut leaf = LeafNode::<K, V>::new(Global);
        leaf.len = len as u16;
        init_kv_slots!(leaf.keys, leaf.vals, len);
        NodeRef::from_new_leaf(leaf)
    }

    /// Allocates an `InternalNode<K, V>` of arbitrary `height >= 1` with `len`
    /// initialized keys/values, leaving `edges` uninitialized. Only used when
    /// the edges of this node are not accessed (e.g., as a leaf-like child stub
    /// at height >= 1) or are immediately populated by the caller.
    fn make_internal_shallow(
        height: usize,
        len: usize,
    ) -> NodeRef<marker::Owned, K, V, marker::Internal> {
        assert!(height > 0);
        assert!(len <= CAPACITY);
        let mut node = unsafe { InternalNode::<K, V>::new(Global) };
        node.data.len = len as u16;
        init_kv_slots!(node.data.keys, node.data.vals, len);
        let (ptr, _alloc) = Box::into_non_null_with_allocator(node);
        NodeRef { height, node: ptr.cast(), _marker: PhantomData }
    }

    /// Allocates a shallow `Root<K, V>` of arbitrary `height` (`0` = Leaf, `> 0` = Internal)
    /// with `len` initialized keys/values. Uses a single shared initialization sequence so CBMC
    /// does not duplicate the symbolic `NonZero` writes across the Leaf/Internal branches.
    fn make_node_shallow(height: usize, len: usize) -> Root<K, V> {
        assert!(len <= CAPACITY);
        let ptr: NonNull<LeafNode<K, V>> = if height == 0 {
            let (p, _alloc) = Box::into_non_null_with_allocator(LeafNode::<K, V>::new(Global));
            p
        } else {
            let (p, _alloc) =
                Box::into_non_null_with_allocator(unsafe { InternalNode::<K, V>::new(Global) });
            p.cast()
        };
        unsafe {
            (*ptr.as_ptr()).len = len as u16;
            init_kv_slots!((*ptr.as_ptr()).keys, (*ptr.as_ptr()).vals, len);
        }
        NodeRef { height, node: ptr, _marker: PhantomData }
    }

    /// Allocates an `InternalNode<K, V>` at arbitrary `height >= 1` with `len`
    /// initialized keys/values and a single valid initialized child at `edges[target_idx]`
    /// (`target_idx <= len`), with properly set `parent` and `parent_idx` backlinks.
    /// Untouched edge slots remain genuinely uninitialized so any stray read is caught.
    fn make_internal_with_child_at(
        height: usize,
        len: usize,
        target_idx: usize,
    ) -> (NodeRef<marker::Owned, K, V, marker::Internal>, Root<K, V>) {
        assert!(height > 0);
        assert!(len <= CAPACITY);
        assert!(target_idx <= len);
        let mut node = unsafe { InternalNode::<K, V>::new(Global) };
        node.data.len = len as u16;
        init_kv_slots!(node.data.keys, node.data.vals, len);
        let (internal_ptr, _alloc) = Box::into_non_null_with_allocator(node);
        let child = make_node_shallow(height - 1, 0);
        let child_ptr = child.node;
        unsafe {
            (*child_ptr.as_ptr()).parent = Some(internal_ptr);
            (*child_ptr.as_ptr()).parent_idx.write(target_idx as u16);
            (*internal_ptr.as_ptr()).edges[target_idx].write(child_ptr);
        }
        (
            NodeRef { height, node: internal_ptr.cast(), _marker: PhantomData },
            NodeRef { height: height - 1, node: child_ptr, _marker: PhantomData },
        )
    }

    /// Deallocates a single shallow node (`LeafNode` if `height == 0`, `InternalNode` if `height > 0`).
    fn dealloc_node_shallow(node: Root<K, V>) {
        let height = node.height;
        let ptr = node.node;
        unsafe {
            Global.deallocate(
                ptr.cast(),
                if height > 0 {
                    Layout::new::<InternalNode<K, V>>()
                } else {
                    Layout::new::<LeafNode<K, V>>()
                },
            );
        }
    }

    // =========================================================================
    // Group A — Core Public/Unsafe Methods (Targets 1..=26)
    // =========================================================================

    // Target 1: LeafNode::new
    #[kani::proof]
    fn verify_btree_node_leaf_new() {
        let leaf: Box<LeafNode<K, V>, Global> = LeafNode::new(Global);
        assert!(leaf.parent.is_none());
        assert_eq!(leaf.len, 0);
        drop(leaf);

        let zst_leaf: Box<LeafNode<(), ()>, Global> = LeafNode::new(Global);
        assert!(zst_leaf.parent.is_none());
        assert_eq!(zst_leaf.len, 0);
        drop(zst_leaf);

        kani::cover(true, "LeafNode::new reachable and valid");
    }

    // Target 2: NodeRef::as_internal_mut
    #[kani::proof]
    fn verify_btree_node_as_internal_mut() {
        let height: usize = kani::any_where(|&h| h >= 1);
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let edge_idx: usize = kani::any_where(|&i| i <= len);
        let (mut root, child) = make_internal_with_child_at(height, len, edge_idx);
        {
            let mut m = root.borrow_mut();
            let internal_ref: &mut InternalNode<K, V> = m.as_internal_mut();
            assert_eq!(usize::from(internal_ref.data.len), len);
            let child_ptr = unsafe { internal_ref.edges[edge_idx].assume_init_read() };
            assert_eq!(child_ptr, child.node);
            if len > 0 {
                let kv_idx: usize = kani::any_where(|&i| i < len);
                let new_k: K = kani::any();
                let new_v: V = kani::any();
                unsafe {
                    *internal_ref.data.keys[kv_idx].assume_init_mut() = new_k;
                    *internal_ref.data.vals[kv_idx].assume_init_mut() = new_v;
                }
            }
        }
        assert_eq!(root.len(), len);
        kani::cover(len == 0, "as_internal_mut empty internal node");
        kani::cover(len == CAPACITY, "as_internal_mut full internal node");
        dealloc_node_shallow(child);
        dealloc_node_shallow(root.forget_type());
    }

    // Target 3: NodeRef::len
    #[kani::proof]
    fn verify_btree_node_len() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let mut root = make_node_shallow(height, len);

        assert_eq!(root.len(), len);
        assert_eq!(root.reborrow().len(), len);
        assert_eq!(root.borrow_mut().len(), len);
        assert_eq!(root.borrow_valmut().len(), len);

        kani::cover(height == 0 && len == 0, "len on empty leaf");
        kani::cover(height == 0 && len == CAPACITY, "len on full leaf");
        kani::cover(height > 0 && len > 0, "len on non-empty internal node");
        dealloc_node_shallow(root);
    }

    // Target 4: NodeRef::ascend
    #[kani::proof]
    fn verify_btree_node_ascend() {
        let is_root: bool = kani::any();
        if is_root {
            let height: usize = kani::any();
            let len: usize = kani::any_where(|&l| l <= CAPACITY);
            let root = make_node_shallow(height, len);
            let immut = root.reborrow();
            let res = immut.ascend();
            assert!(res.is_err());
            if let Err(returned) = res {
                assert!(returned.eq(&immut));
                assert_eq!(returned.height(), height);
            }
            kani::cover(height == 0, "ascend on root leaf returns Err");
            kani::cover(height > 0, "ascend on root internal returns Err");
            dealloc_node_shallow(root);
        } else {
            let parent_height: usize = kani::any_where(|&h| h >= 1);
            let parent_len: usize = kani::any_where(|&l| l <= CAPACITY);
            let child_idx: usize = kani::any_where(|&i| i <= parent_len);
            let (parent, child_owned) =
                make_internal_with_child_at(parent_height, parent_len, child_idx);

            let edge = unsafe { Handle::new_edge(parent.reborrow(), child_idx) };
            let child = edge.descend();
            let ascended = child.ascend();
            assert!(ascended.is_ok());
            if let Ok(parent_handle) = ascended {
                assert_eq!(parent_handle.idx(), child_idx);
                assert_eq!(parent_handle.into_node().height(), parent_height);
                assert!(parent_handle == edge);
            }
            kani::cover(parent_height == 1, "ascend from leaf child returns Ok");
            kani::cover(parent_height > 1, "ascend from internal child returns Ok");
            dealloc_node_shallow(child_owned);
            dealloc_node_shallow(parent.forget_type());
        }
    }

    // Target 5: NodeRef::first_edge
    #[kani::proof]
    fn verify_btree_node_first_edge() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let root = make_node_shallow(height, len);

        let edge = root.reborrow().first_edge();
        assert_eq!(edge.idx(), 0);
        assert!(edge.idx() <= edge.into_node().len());

        kani::cover(height == 0 && len == 0, "first_edge on empty leaf");
        kani::cover(height > 0 && len > 0, "first_edge on non-empty internal");
        dealloc_node_shallow(root);
    }

    // Target 6: NodeRef::last_edge
    #[kani::proof]
    fn verify_btree_node_last_edge() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let root = make_node_shallow(height, len);

        let edge = root.reborrow().last_edge();
        assert_eq!(edge.idx(), len);
        assert_eq!(edge.idx(), edge.into_node().len());

        kani::cover(height == 0 && len == CAPACITY, "last_edge on full leaf");
        kani::cover(height > 0 && len == 0, "last_edge on empty internal");
        dealloc_node_shallow(root);
    }

    // Target 7: NodeRef::first_kv
    #[kani::proof]
    fn verify_btree_node_first_kv() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let root = make_node_shallow(height, len);

        let expected_k = unsafe { (*root.node.as_ptr()).keys[0].assume_init_read() };
        let expected_v = unsafe { (*root.node.as_ptr()).vals[0].assume_init_read() };

        let kv = root.reborrow().first_kv();
        assert_eq!(kv.idx(), 0);
        let (k, v) = kv.into_kv();
        assert_eq!(*k, expected_k);
        assert_eq!(*v, expected_v);

        kani::cover(height == 0, "first_kv on leaf");
        kani::cover(height > 0, "first_kv on internal");
        dealloc_node_shallow(root);
    }

    // Target 8: NodeRef::last_kv
    #[kani::proof]
    fn verify_btree_node_last_kv() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let root = make_node_shallow(height, len);

        let expected_k = unsafe { (*root.node.as_ptr()).keys[len - 1].assume_init_read() };
        let expected_v = unsafe { (*root.node.as_ptr()).vals[len - 1].assume_init_read() };

        let kv = root.reborrow().last_kv();
        assert_eq!(kv.idx(), len - 1);
        let (k, v) = kv.into_kv();
        assert_eq!(*k, expected_k);
        assert_eq!(*v, expected_v);

        kani::cover(height == 0 && len == CAPACITY, "last_kv on full leaf");
        kani::cover(height > 0 && len == 1, "last_kv on 1-elem internal");
        dealloc_node_shallow(root);
    }

    // Target 9: NodeRef::into_leaf
    #[kani::proof]
    fn verify_btree_node_into_leaf() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let root = make_node_shallow(height, len);

        let leaf_ref: &LeafNode<K, V> = root.reborrow().into_leaf();
        assert_eq!(usize::from(leaf_ref.len), len);
        assert!(leaf_ref.parent.is_none());
        if len > 0 {
            let idx: usize = kani::any_where(|&i| i < len);
            let _k = unsafe { *leaf_ref.keys[idx].assume_init_ref() };
            let _v = unsafe { *leaf_ref.vals[idx].assume_init_ref() };
        }

        kani::cover(height == 0, "into_leaf on leaf");
        kani::cover(height > 0, "into_leaf on internal");
        dealloc_node_shallow(root);
    }

    // Target 10: NodeRef::keys
    #[kani::proof]
    fn verify_btree_node_keys() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let root = make_node_shallow(height, len);

        let immut = root.reborrow();
        let keys: &[K] = immut.keys();
        assert_eq!(keys.len(), len);
        if len > 0 {
            let idx: usize = kani::any_where(|&i| i < len);
            let expected_k = unsafe { (*root.node.as_ptr()).keys[idx].assume_init_read() };
            assert_eq!(keys[idx], expected_k);
        }

        kani::cover(height == 0 && len == 0, "keys on empty leaf");
        kani::cover(height == 0 && len == CAPACITY, "keys on full leaf");
        kani::cover(height > 0 && len > 0, "keys on non-empty internal");
        dealloc_node_shallow(root);
    }

    // Target 11: NodeRef::as_leaf_mut
    #[kani::proof]
    fn verify_btree_node_as_leaf_mut() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let mut root = make_node_shallow(height, len);

        if len > 0 {
            let idx: usize = kani::any_where(|&i| i < len);
            let new_k: K = kani::any();
            let new_v: V = kani::any();
            {
                let mut m = root.borrow_mut();
                let leaf_mut = m.as_leaf_mut();
                assert_eq!(usize::from(leaf_mut.len), len);
                unsafe {
                    *leaf_mut.keys[idx].assume_init_mut() = new_k;
                    *leaf_mut.vals[idx].assume_init_mut() = new_v;
                }
            }
            let kv = unsafe { Handle::new_kv(root.reborrow(), idx) }.into_kv();
            assert_eq!(*kv.0, new_k);
            assert_eq!(*kv.1, new_v);
        } else {
            let mut m = root.borrow_mut();
            let leaf_mut = m.as_leaf_mut();
            assert_eq!(leaf_mut.len, 0);
        }

        kani::cover(height == 0 && len > 0, "as_leaf_mut on non-empty leaf");
        kani::cover(height > 0 && len == 0, "as_leaf_mut on empty internal");
        dealloc_node_shallow(root);
    }

    // Target 12: NodeRef::into_leaf_mut
    #[kani::proof]
    fn verify_btree_node_into_leaf_mut() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let mut root = make_node_shallow(height, len);

        if len > 0 {
            let idx: usize = kani::any_where(|&i| i < len);
            let new_k: K = kani::any();
            let new_v: V = kani::any();
            {
                let leaf_mut = root.borrow_mut().into_leaf_mut();
                assert_eq!(usize::from(leaf_mut.len), len);
                unsafe {
                    *leaf_mut.keys[idx].assume_init_mut() = new_k;
                    *leaf_mut.vals[idx].assume_init_mut() = new_v;
                }
            }
            let kv = unsafe { Handle::new_kv(root.reborrow(), idx) }.into_kv();
            assert_eq!(*kv.0, new_k);
            assert_eq!(*kv.1, new_v);
        } else {
            let leaf_mut = root.borrow_mut().into_leaf_mut();
            assert_eq!(leaf_mut.len, 0);
        }

        kani::cover(height == 0, "into_leaf_mut on leaf");
        kani::cover(height > 0, "into_leaf_mut on internal");
        dealloc_node_shallow(root);
    }

    // Target 13: NodeRef::as_leaf_dying
    #[kani::proof]
    fn verify_btree_node_as_leaf_dying() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let root = make_node_shallow(height, len);

        let mut dying = root.into_dying();
        {
            let leaf_mut = dying.as_leaf_dying();
            assert_eq!(usize::from(leaf_mut.len), len);
            if len > 0 {
                let idx: usize = kani::any_where(|&i| i < len);
                let _k = unsafe { *leaf_mut.keys[idx].assume_init_ref() };
                let _v = unsafe { *leaf_mut.vals[idx].assume_init_ref() };
            }
        }
        let parent = unsafe { dying.deallocate_and_ascend(Global) };
        assert!(parent.is_none());

        kani::cover(height == 0, "as_leaf_dying on leaf");
        kani::cover(height > 0, "as_leaf_dying on internal");
    }

    // Target 14: NodeRef::pop_internal_level
    #[kani::proof]
    fn verify_btree_node_pop_internal_level() {
        let height: usize = kani::any_where(|&h| h >= 1);
        let (internal, child_owned) = make_internal_with_child_at(height, 0, 0);
        let expected_child = child_owned.node;
        let mut root = internal.forget_type();

        root.pop_internal_level(Global);

        assert_eq!(root.height(), height - 1);
        assert_eq!(root.node, expected_child);
        assert!(root.reborrow().ascend().is_err());

        kani::cover(height == 1, "pop_internal_level down to leaf root");
        kani::cover(height > 1, "pop_internal_level down to internal root");
        dealloc_node_shallow(root);
    }

    // Target 15a: NodeRef::push (Leaf)
    #[kani::proof]
    fn verify_btree_node_push_leaf() {
        let len: usize = kani::any_where(|&l| l < CAPACITY);
        let mut root = make_leaf(len);
        let key: K = kani::any();
        let val: V = kani::any();

        let val_ptr = root.borrow_mut().push(key, val);
        assert_eq!(root.len(), len + 1);
        assert_eq!(unsafe { *val_ptr }, val);

        let last = root.reborrow().last_kv().into_kv();
        assert_eq!(*last.0, key);
        assert_eq!(*last.1, val);

        kani::cover(len == 0, "push into empty leaf");
        kani::cover(len == CAPACITY - 1, "push filling leaf to capacity");
        dealloc_node_shallow(root.forget_type());
    }

    // Target 15b: NodeRef::push (Internal)
    #[kani::proof]
    fn verify_btree_node_push_internal() {
        let height: usize = kani::any_where(|&h| h >= 1);
        let len: usize = kani::any_where(|&l| l < CAPACITY);
        let mut root = make_internal_shallow(height, len);
        let key: K = kani::any();
        let val: V = kani::any();
        let edge = make_node_shallow(height - 1, 0);
        let edge_ptr = edge.node;

        root.borrow_mut().push(key, val, edge);
        assert_eq!(root.len(), len + 1);

        let last_kv = root.reborrow().last_kv().into_kv();
        assert_eq!(*last_kv.0, key);
        assert_eq!(*last_kv.1, val);

        let last_edge = root.reborrow().last_edge();
        let child = last_edge.descend();
        assert_eq!(child.node, edge_ptr);
        assert_eq!(child.height(), height - 1);
        assert!(child.ascend().ok() == Some(last_edge));

        kani::cover(height == 1 && len == 0, "push into empty height-1 internal");
        kani::cover(height > 1 && len == CAPACITY - 1, "push filling higher internal");
        dealloc_node_shallow(NodeRef { height: height - 1, node: edge_ptr, _marker: PhantomData });
        dealloc_node_shallow(root.forget_type());
    }

    // Target 16: Handle::left_edge
    #[kani::proof]
    fn verify_btree_node_handle_left_edge() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let idx: usize = kani::any_where(|&i| i < len);
        let root = make_node_shallow(height, len);

        let kv = unsafe { Handle::new_kv(root.reborrow(), idx) };
        let edge = kv.left_edge();
        assert_eq!(edge.idx(), idx);
        assert!(edge.idx() < edge.into_node().len());

        kani::cover(height == 0 && idx == 0, "left_edge at first kv of leaf");
        kani::cover(height > 0 && idx == len - 1, "left_edge at last kv of internal");
        dealloc_node_shallow(root);
    }

    // Target 17: Handle::right_edge
    #[kani::proof]
    fn verify_btree_node_handle_right_edge() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let idx: usize = kani::any_where(|&i| i < len);
        let root = make_node_shallow(height, len);

        let kv = unsafe { Handle::new_kv(root.reborrow(), idx) };
        let edge = kv.right_edge();
        assert_eq!(edge.idx(), idx + 1);
        assert!(edge.idx() <= edge.into_node().len());

        kani::cover(height == 0 && idx == len - 1, "right_edge at last kv of leaf");
        kani::cover(height > 0 && idx == 0, "right_edge at first kv of internal");
        dealloc_node_shallow(root);
    }

    // Target 18: Handle::left_kv
    #[kani::proof]
    fn verify_btree_node_handle_left_kv() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let idx: usize = kani::any_where(|&i| i <= len);
        let root = make_node_shallow(height, len);

        let edge = unsafe { Handle::new_edge(root.reborrow(), idx) };
        match edge.left_kv() {
            Ok(kv) => {
                assert!(idx > 0);
                assert_eq!(kv.idx(), idx - 1);
                let _ = kv.into_kv();
                kani::cover(true, "left_kv returns Ok");
            }
            Err(returned_edge) => {
                assert_eq!(idx, 0);
                assert_eq!(returned_edge.idx(), 0);
                kani::cover(true, "left_kv returns Err at idx 0");
            }
        }
        dealloc_node_shallow(root);
    }

    // Target 19: Handle::right_kv
    #[kani::proof]
    fn verify_btree_node_handle_right_kv() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let idx: usize = kani::any_where(|&i| i <= len);
        let root = make_node_shallow(height, len);

        let edge = unsafe { Handle::new_edge(root.reborrow(), idx) };
        match edge.right_kv() {
            Ok(kv) => {
                assert!(idx < len);
                assert_eq!(kv.idx(), idx);
                let _ = kv.into_kv();
                kani::cover(true, "right_kv returns Ok");
            }
            Err(returned_edge) => {
                assert_eq!(idx, len);
                assert_eq!(returned_edge.idx(), len);
                kani::cover(true, "right_kv returns Err at idx == len");
            }
        }
        dealloc_node_shallow(root);
    }

    // Target 20: Handle::descend
    #[kani::proof]
    fn verify_btree_node_handle_descend() {
        let height: usize = kani::any_where(|&h| h >= 1);
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let idx: usize = kani::any_where(|&i| i <= len);
        let (root, child_owned) = make_internal_with_child_at(height, len, idx);

        let edge = unsafe { Handle::new_edge(root.reborrow(), idx) };
        let child = edge.descend();
        assert_eq!(child.height(), height - 1);
        assert_eq!(child.node, child_owned.node);
        assert!(child.ascend().ok() == Some(edge));

        kani::cover(height == 1, "descend to leaf child");
        kani::cover(height > 1, "descend to internal child");
        dealloc_node_shallow(child_owned);
        dealloc_node_shallow(root.forget_type());
    }

    // Target 21: Handle::into_kv
    #[kani::proof]
    fn verify_btree_node_handle_into_kv() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let idx: usize = kani::any_where(|&i| i < len);
        let root = make_node_shallow(height, len);

        let expected_k = unsafe { (*root.node.as_ptr()).keys[idx].assume_init_read() };
        let expected_v = unsafe { (*root.node.as_ptr()).vals[idx].assume_init_read() };

        let kv = unsafe { Handle::new_kv(root.reborrow(), idx) };
        let (k, v) = kv.into_kv();
        assert_eq!(*k, expected_k);
        assert_eq!(*v, expected_v);

        kani::cover(height == 0, "into_kv on leaf");
        kani::cover(height > 0, "into_kv on internal");
        dealloc_node_shallow(root);
    }

    // Target 22: Handle::key_mut
    #[kani::proof]
    fn verify_btree_node_handle_key_mut() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let idx: usize = kani::any_where(|&i| i < len);
        let mut root = make_node_shallow(height, len);

        let orig_v = unsafe { (*root.node.as_ptr()).vals[idx].assume_init_read() };
        let new_k: K = kani::any();
        {
            let mut kv = unsafe { Handle::new_kv(root.borrow_mut(), idx) };
            let k_ref = kv.key_mut();
            let _old_k = *k_ref;
            *k_ref = new_k;
        }
        let (k, v) = unsafe { Handle::new_kv(root.reborrow(), idx) }.into_kv();
        assert_eq!(*k, new_k);
        assert_eq!(*v, orig_v);

        kani::cover(height == 0, "key_mut on leaf");
        kani::cover(height > 0, "key_mut on internal");
        dealloc_node_shallow(root);
    }

    // Target 23: Handle::into_val_mut
    #[kani::proof]
    fn verify_btree_node_handle_into_val_mut() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let idx: usize = kani::any_where(|&i| i < len);
        let mut root = make_node_shallow(height, len);

        let orig_k = unsafe { (*root.node.as_ptr()).keys[idx].assume_init_read() };
        let new_v: V = kani::any();
        {
            let kv = unsafe { Handle::new_kv(root.borrow_mut(), idx) };
            let v_ref = kv.into_val_mut();
            let _old_v = *v_ref;
            *v_ref = new_v;
        }
        let (k, v) = unsafe { Handle::new_kv(root.reborrow(), idx) }.into_kv();
        assert_eq!(*k, orig_k);
        assert_eq!(*v, new_v);

        kani::cover(height == 0, "into_val_mut on leaf");
        kani::cover(height > 0, "into_val_mut on internal");
        dealloc_node_shallow(root);
    }

    // Target 24: Handle::into_kv_mut
    #[kani::proof]
    fn verify_btree_node_handle_into_kv_mut() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let idx: usize = kani::any_where(|&i| i < len);
        let mut root = make_node_shallow(height, len);

        let new_k: K = kani::any();
        let new_v: V = kani::any();
        {
            let kv = unsafe { Handle::new_kv(root.borrow_mut(), idx) };
            let (k_ref, v_ref) = kv.into_kv_mut();
            let _old = (*k_ref, *v_ref);
            *k_ref = new_k;
            *v_ref = new_v;
        }
        let (k, v) = unsafe { Handle::new_kv(root.reborrow(), idx) }.into_kv();
        assert_eq!(*k, new_k);
        assert_eq!(*v, new_v);

        kani::cover(height == 0, "into_kv_mut on leaf");
        kani::cover(height > 0, "into_kv_mut on internal");
        dealloc_node_shallow(root);
    }

    // Target 25: Handle::into_kv_valmut
    #[kani::proof]
    fn verify_btree_node_handle_into_kv_valmut() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let idx: usize = kani::any_where(|&i| i < len);
        let mut root = make_node_shallow(height, len);

        let orig_k = unsafe { (*root.node.as_ptr()).keys[idx].assume_init_read() };
        let new_v: V = kani::any();
        {
            let kv = unsafe { Handle::new_kv(root.borrow_valmut(), idx) };
            let (k_ref, v_ref) = kv.into_kv_valmut();
            assert_eq!(*k_ref, orig_k);
            let _old_v = *v_ref;
            *v_ref = new_v;
        }
        let (k, v) = unsafe { Handle::new_kv(root.reborrow(), idx) }.into_kv();
        assert_eq!(*k, orig_k);
        assert_eq!(*v, new_v);

        kani::cover(height == 0, "into_kv_valmut on leaf");
        kani::cover(height > 0, "into_kv_valmut on internal");
        dealloc_node_shallow(root);
    }

    // Target 26: Handle::kv_mut
    #[kani::proof]
    fn verify_btree_node_handle_kv_mut() {
        let height: usize = kani::any();
        let len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let idx: usize = kani::any_where(|&i| i < len);
        let mut root = make_node_shallow(height, len);

        let new_k: K = kani::any();
        let new_v: V = kani::any();
        {
            let mut kv = unsafe { Handle::new_kv(root.borrow_mut(), idx) };
            let (k_ref, v_ref) = kv.kv_mut();
            let _old = (*k_ref, *v_ref);
            *k_ref = new_k;
            *v_ref = new_v;
        }
        let (k, v) = unsafe { Handle::new_kv(root.reborrow(), idx) }.into_kv();
        assert_eq!(*k, new_k);
        assert_eq!(*v, new_v);

        kani::cover(height == 0, "kv_mut on leaf");
        kani::cover(height > 0, "kv_mut on internal");
        dealloc_node_shallow(root);
    }

    // =========================================================================
    // Group B — Unbounded Verification (Loops / Recursion, Targets 27..=34)
    // =========================================================================
    //
    // Modular verification strategy:
    // - `correct_childrens_parent_links` and the five low-level unsafe slice
    //   primitives (`slice_insert`, `slice_remove`, `slice_shl`, `slice_shr`,
    //   `move_to_slice`) are verified **completely unstubbed** (real `ptr::copy`,
    //   real `ptr::copy_nonoverlapping`, real `set_parent_link`) in dedicated
    //   proof harnesses over all valid lengths up to `CAPACITY + 1` (`2 * B = 12`).
    // - In the complex higher-level `BalancingContext` and `insert_recursing`
    //   harnesses, Kani's `-Z stubbing` substitutes O(1) precondition-checking
    //   stubs for those already-verified leaf primitives, avoiding CBMC's
    //   quadratic `(sizeof(InternalNode))^2` bit-blasting of symbolic `memmove`
    //   while still asserting every safety precondition (bounds, length equality,
    //   non-overlap, initialized reads, and valid edge indices `i <= len`) and
    //   verifying all production logic, layout-matched deallocations, and
    //   postconditions across full symbolic lengths `0..=CAPACITY` and unbounded
    //   tree heights.

    /// Allocates an `InternalNode<K, V>` at `height >= 1` with `len <= CAPACITY`
    /// where only the targeted `kv_idx` slot (`kv_idx < len`) is initialized.
    /// Untouched key/value slots remain uninitialized, proving callers never read them.
    fn make_internal_kv_at(
        height: usize,
        len: usize,
        kv_idx: usize,
    ) -> NodeRef<marker::Owned, K, V, marker::Internal> {
        assert!(height > 0);
        assert!(len <= CAPACITY);
        assert!(kv_idx < len);
        let mut node = unsafe { InternalNode::<K, V>::new(Global) };
        node.data.len = len as u16;
        node.data.keys[kv_idx].write(kani::any());
        node.data.vals[kv_idx].write(kani::any());
        let (ptr, _alloc) = Box::into_non_null_with_allocator(node);
        NodeRef { height, node: ptr.cast(), _marker: PhantomData }
    }

    /// Links `child_ptr` into `parent_ptr.edges[edge_idx]` and initializes
    /// `child_ptr`'s `parent` and `parent_idx` backlinks.
    unsafe fn link_child(
        parent_ptr: NonNull<InternalNode<K, V>>,
        edge_idx: usize,
        child_ptr: NonNull<LeafNode<K, V>>,
    ) {
        unsafe {
            (*child_ptr.as_ptr()).parent = Some(parent_ptr);
            (*child_ptr.as_ptr()).parent_idx.write(edge_idx as u16);
            (*parent_ptr.as_ptr()).edges[edge_idx].write(child_ptr);
        }
    }

    impl<'a, K, V> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
        /// Modular precondition-checking stub for `correct_childrens_parent_links`:
        /// enforces the exact `# Safety` precondition (`i <= self.len()` for every
        /// `i in range`). The real unstubbed `correct_childrens_parent_links` is
        /// verified directly in `verify_btree_node_new_internal` and
        /// `verify_btree_node_correct_links`.
        unsafe fn stub_correct_childrens_parent_links<R: Iterator<Item = usize>>(
            &mut self,
            mut range: R,
        ) {
            const {
                assert!(2 * B == 12);
            }
            let len = self.len();
            macro_rules! check_step {
                () => {
                    if let Some(i) = range.next() {
                        assert!(i <= len);
                        assert!(i < 2 * B);
                    } else {
                        return;
                    }
                };
            }
            check_step!();
            check_step!();
            check_step!();
            check_step!();
            check_step!();
            check_step!();
            check_step!();
            check_step!();
            check_step!();
            check_step!();
            check_step!();
            check_step!();
            assert!(range.next().is_none());
        }
    }

    /// Modular O(1) precondition-checking stub for `move_to_slice`.
    /// Asserts equal lengths, strict non-overlap, readable `src[k]`, and writable
    /// `dst[k]` for an arbitrary symbolic `k < len`, without mutating the parent
    /// node at a symbolic byte offset. Real `move_to_slice` is verified unstubbed
    /// in `verify_btree_node_slice_primitives`.
    fn stub_move_to_slice<T>(src: &mut [MaybeUninit<T>], dst: &mut [MaybeUninit<T>]) {
        let len = src.len();
        assert_eq!(len, dst.len());
        if len > 0 {
            let size_in_bytes = len * size_of::<T>();
            assert!(src.as_ptr().addr().abs_diff(dst.as_ptr().addr()) >= size_in_bytes);
            let k: usize = kani::any_where(|&i| i < len);
            let _ = unsafe { ptr::read(&src[k]) };
            assert!(core::ub_checks::can_write(&raw mut dst[k]));
        }
    }

    /// Modular O(1) precondition-checking stub for `slice_remove`.
    /// Real `slice_remove` (`ptr::copy`) is verified unstubbed in
    /// `verify_btree_node_slice_primitives`.
    unsafe fn stub_slice_remove<T>(slice: &mut [MaybeUninit<T>], idx: usize) -> T {
        let len = slice.len();
        assert!(idx < len);
        let ret = unsafe { slice.get_unchecked(idx).assume_init_read() };
        if idx + 1 < len {
            let k: usize = kani::any_where(|&i| i >= idx && i < len - 1);
            let _ = unsafe { ptr::read(&slice[k + 1]) };
            assert!(core::ub_checks::can_write(&raw mut slice[k]));
        }
        ret
    }

    /// Modular O(1) precondition-checking stub for `slice_insert`.
    /// Real `slice_insert` (`ptr::copy`) is verified unstubbed in
    /// `verify_btree_node_slice_primitives`.
    unsafe fn stub_slice_insert<T>(slice: &mut [MaybeUninit<T>], idx: usize, val: T) {
        let len = slice.len();
        assert!(idx < len);
        if idx + 1 < len {
            let k: usize = kani::any_where(|&i| i >= idx && i < len - 1);
            let _ = unsafe { ptr::read(&slice[k]) };
            assert!(core::ub_checks::can_write(&raw mut slice[k + 1]));
        }
        slice[idx].write(val);
    }

    /// Modular O(1) precondition-checking stub for `slice_shl`.
    /// Real `slice_shl` (`ptr::copy`) is verified unstubbed in
    /// `verify_btree_node_slice_primitives`.
    unsafe fn stub_slice_shl<T>(slice: &mut [MaybeUninit<T>], distance: usize) {
        let len = slice.len();
        assert!(distance <= len);
        if distance < len {
            let k: usize = kani::any_where(|&i| i < len - distance);
            let _ = unsafe { ptr::read(&slice[k + distance]) };
            assert!(core::ub_checks::can_write(&raw mut slice[k]));
        }
    }

    /// Modular O(1) precondition-checking stub for `slice_shr`.
    /// Real `slice_shr` (`ptr::copy`) is verified unstubbed in
    /// `verify_btree_node_slice_primitives`.
    unsafe fn stub_slice_shr<T>(slice: &mut [MaybeUninit<T>], distance: usize) {
        let len = slice.len();
        assert!(distance <= len);
        if distance < len {
            let k: usize = kani::any_where(|&i| i < len - distance);
            let _ = unsafe { ptr::read(&slice[k]) };
            assert!(core::ub_checks::can_write(&raw mut slice[k + distance]));
        }
    }

    /// Allocates an `InternalNode` with `special_child` linked at `child_idx`.
    fn make_internal_with_spine_child(
        height: usize,
        len: usize,
        child_idx: usize,
        special_child: Root<K, V>,
    ) -> NodeRef<marker::Owned, K, V, marker::Internal> {
        let internal = make_internal_shallow(height, len);
        let internal_ptr = internal.node.cast::<InternalNode<K, V>>();
        unsafe {
            link_child(internal_ptr, child_idx, special_child.node);
        }
        internal
    }

    // Target 27: NodeRef::new_internal (100% unstubbed)
    // Exact bound: `correct_childrens_parent_links` loops at most `2 * B = 12` times
    // (`0..=0` here), so `unwind(14)` proves termination with passing unwinding assertions
    // for arbitrary unbounded `child_height < usize::MAX`.
    #[kani::proof]
    #[kani::unwind(14)]
    fn verify_btree_node_new_internal() {
        let child_height: usize = kani::any_where(|&h| h < usize::MAX);
        let child_len: usize = kani::any_where(|&l| l <= CAPACITY);
        let child = make_node_shallow(child_height, child_len);
        let child_ptr = child.node;

        let new_root = NodeRef::new_internal(child, Global);

        assert_eq!(new_root.height(), child_height + 1);
        assert_eq!(new_root.len(), 0);
        assert!(new_root.reborrow().ascend().is_err());

        let first_edge = new_root.reborrow().first_edge();
        let descended = first_edge.descend();
        assert_eq!(descended.node, child_ptr);
        assert_eq!(descended.height(), child_height);
        assert!(descended.ascend().ok() == Some(first_edge));

        kani::cover(child_height == 0, "new_internal wrapping leaf root");
        kani::cover(child_height > 0, "new_internal wrapping arbitrary-height internal root");

        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: child_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(new_root.forget_type());
    }

    impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::Edge> {
        /// Modular contract-checking stub for `Handle<Internal, Edge>::insert`.
        /// The real `Handle<Internal, Edge>::insert` is verified separately at
        /// arbitrary unbounded tree height `1 <= height < usize::MAX` in
        /// `verify_btree_node_insert_recursing_inductive_step`.
        fn stub_internal_insert<A: AllocatorClone>(
            mut self,
            key: K,
            val: V,
            edge: Root<K, V>,
            alloc: A,
        ) -> Option<SplitResult<'a, K, V, marker::Internal>> {
            assert_eq!(edge.height, self.node.height - 1);
            let old_len = self.node.len();
            assert!(old_len <= CAPACITY);
            assert!(self.idx <= old_len);
            if old_len < CAPACITY {
                *self.node.len_mut() = (old_len + 1) as u16;
                None
            } else {
                let new_node = unsafe { InternalNode::<K, V>::new(alloc) };
                let (ptr, _alloc) = Box::into_non_null_with_allocator(new_node);
                let right =
                    NodeRef { height: self.node.height, node: ptr.cast(), _marker: PhantomData };
                *self.node.len_mut() = (CAPACITY / 2) as u16;
                Some(SplitResult { left: self.node, kv: (key, val), right })
            }
        }
    }

    // Target 28: Handle::insert_recursing
    // Verifies all control-flow paths of `insert_recursing` (fit in leaf, root leaf split,
    // leaf split + fit in parent, leaf + parent root split, and 3-level cascading split through
    // grandparent root) end-to-end with real `Handle<Leaf, Edge>::insert`, real `ascend()`,
    // real loop back-edges, real `split_root`, and real `DormantMut::awaken`.
    // Paired with `verify_btree_node_insert_recursing_inductive_step` which verifies the real
    // `Handle<Internal, Edge>::insert` step at arbitrary unbounded tree height `1..=usize::MAX`.
    #[kani::proof]
    #[kani::unwind(4)]
    #[kani::stub(
        Handle::<collections::btree::node::NodeRef<collections::btree::node::marker::Mut<'a>, K, V, collections::btree::node::marker::Internal>, collections::btree::node::marker::Edge>::insert,
        Handle::stub_internal_insert
    )]
    #[kani::stub(move_to_slice, stub_move_to_slice)]
    #[kani::stub(slice_insert, stub_slice_insert)]
    fn verify_btree_node_insert_recursing() {
        let depth: usize = kani::any_where(|&d| d <= 2);
        let leaf_len: usize = kani::any_where(|&l| l <= CAPACITY);
        let leaf_idx: usize = kani::any_where(|&i| i <= leaf_len);
        let key: K = kani::any();
        let val: V = kani::any();

        let leaf = make_leaf(leaf_len);
        let leaf_ptr = leaf.node;
        let mut expected_root_split = leaf_len == CAPACITY;

        let mut _root_leaf_owner: Option<NodeRef<marker::Owned, K, V, marker::Leaf>> = None;
        let mut _parent_owner: Option<NodeRef<marker::Owned, K, V, marker::Internal>> = None;
        let mut _gp_owner: Option<NodeRef<marker::Owned, K, V, marker::Internal>> = None;

        if depth == 0 {
            _root_leaf_owner = Some(leaf);
        } else {
            let parent_len: usize = kani::any_where(|&l| l <= CAPACITY);
            let parent_idx: usize = kani::any_where(|&i| i <= parent_len);
            expected_root_split = expected_root_split && (parent_len == CAPACITY);
            let parent =
                make_internal_with_spine_child(1, parent_len, parent_idx, leaf.forget_type());
            if depth == 1 {
                _parent_owner = Some(parent);
            } else {
                let gp_len: usize = kani::any_where(|&l| l <= CAPACITY);
                let gp_idx: usize = kani::any_where(|&i| i <= gp_len);
                expected_root_split = expected_root_split && (gp_len == CAPACITY);
                let gp = make_internal_with_spine_child(2, gp_len, gp_idx, parent.forget_type());
                _gp_owner = Some(gp);
            }
        }

        let leaf_mut: NodeRef<marker::Mut<'_>, K, V, marker::Leaf> =
            NodeRef { height: 0, node: leaf_ptr, _marker: PhantomData };
        let edge = unsafe { Handle::new_edge(leaf_mut, leaf_idx) };
        let mut did_split_root = false;
        let kv = edge.insert_recursing(key, val, Global, |split| {
            did_split_root = true;
            assert_eq!(split.left.height(), depth);
            assert_eq!(split.right.height(), depth);
            assert!(split.left.reborrow().ascend().is_err());
            assert!(split.right.reborrow().ascend().is_err());
        });

        assert_eq!(did_split_root, expected_root_split);
        let (k_ref, v_ref) = kv.reborrow().into_kv();
        assert_eq!(*k_ref, key);
        assert_eq!(*v_ref, val);

        kani::cover(depth == 0 && !did_split_root, "insert_recursing: leaf fits without split");
        kani::cover(depth == 0 && did_split_root, "insert_recursing: root leaf splits");
        kani::cover(
            depth == 1 && leaf_len == CAPACITY && !did_split_root,
            "insert_recursing: leaf splits and fits into parent",
        );
        kani::cover(depth == 1 && did_split_root, "insert_recursing: leaf and root parent split");
        kani::cover(
            depth == 2 && did_split_root,
            "insert_recursing: 3-level cascading split through grandparent root",
        );
    }

    // Target 28b: Unbounded-height inductive step for `Handle::insert_recursing`
    // Proves that at ANY arbitrary unbounded tree height `1 <= height < usize::MAX`,
    // ascending from a split child and executing `Handle<Internal, Edge>::insert`
    // either safely absorbs the split (`None`) or produces a valid `SplitResult` at
    // `height` preserving all invariants for the next loop iteration (zero unwind bound).
    #[kani::proof]
    #[kani::stub(
        NodeRef::correct_childrens_parent_links,
        NodeRef::stub_correct_childrens_parent_links
    )]
    #[kani::stub(move_to_slice, stub_move_to_slice)]
    #[kani::stub(slice_insert, stub_slice_insert)]
    fn verify_btree_node_insert_recursing_inductive_step() {
        let child_height: usize = kani::any_where(|&h| h < usize::MAX);
        let parent_height = child_height + 1;
        let parent_len: usize = kani::any_where(|&l| l <= CAPACITY);
        let parent_idx: usize = kani::any_where(|&i| i <= parent_len);

        let child_left = make_node_shallow(child_height, 0);
        let child_right = make_node_shallow(child_height, 0);
        let child_left_ptr = child_left.node;
        let child_right_ptr = child_right.node;

        let parent =
            make_internal_with_spine_child(parent_height, parent_len, parent_idx, child_left);
        let parent_ptr = parent.node;

        // Ascend from arbitrary-height split left child to its internal parent edge.
        let child_mut: NodeRef<marker::Mut<'_>, K, V, marker::LeafOrInternal> =
            NodeRef { height: child_height, node: child_left_ptr, _marker: PhantomData };
        let Ok(parent_edge) = child_mut.ascend() else {
            unreachable!("child_left has parent linked")
        };
        assert_eq!(parent_edge.idx(), parent_idx);
        assert_eq!(parent_edge.reborrow().into_node().height(), parent_height);

        let key: K = kani::any();
        let val: V = kani::any();
        match parent_edge.insert(key, val, child_right, Global) {
            None => {
                assert!(parent_len < CAPACITY);
                assert_eq!(parent.len(), parent_len + 1);
                kani::cover(true, "inductive step: split absorbed at arbitrary height");
            }
            Some(next_split) => {
                assert_eq!(parent_len, CAPACITY);
                assert_eq!(next_split.left.height(), parent_height);
                assert_eq!(next_split.right.height(), parent_height);
                assert!(next_split.left.len() < CAPACITY);
                assert!(next_split.right.len() < CAPACITY);
                assert!(next_split.right.reborrow().ascend().is_err());
                kani::cover(true, "inductive step: split propagates at arbitrary height");
                dealloc_node_shallow(next_split.right.forget_type());
            }
        }

        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: child_left_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: child_right_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(NodeRef {
            height: parent_height,
            node: parent_ptr,
            _marker: PhantomData,
        });
    }

    // Target 29: BalancingContext::do_merge
    #[kani::proof]
    #[kani::unwind(14)]
    #[kani::stub(
        NodeRef::correct_childrens_parent_links,
        NodeRef::stub_correct_childrens_parent_links
    )]
    #[kani::stub(move_to_slice, stub_move_to_slice)]
    #[kani::stub(slice_remove, stub_slice_remove)]
    fn verify_btree_node_do_merge() {
        let is_leaf_children: bool = kani::any();
        let parent_height: usize = if is_leaf_children { 1 } else { kani::any_where(|&h| h >= 2) };
        let parent_len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let parent_idx: usize = kani::any_where(|&i| i < parent_len);
        let left_len: usize = kani::any_where(|&l| l < CAPACITY);
        let right_len: usize = kani::any_where(|&r| r <= CAPACITY - 1 - left_len);

        let mut parent = make_internal_kv_at(parent_height, parent_len, parent_idx);
        let parent_ptr = parent.node.cast::<InternalNode<K, V>>();
        let child_height = parent_height - 1;
        let left = make_node_shallow(child_height, left_len);
        let right = make_node_shallow(child_height, right_len);
        let left_ptr = left.node;
        let right_ptr = right.node;

        unsafe {
            link_child(parent_ptr, parent_idx, left_ptr);
            link_child(parent_ptr, parent_idx + 1, right_ptr);
        }

        let expected_parent_k =
            unsafe { (*parent.node.as_ptr()).keys[parent_idx].assume_init_read() };
        let expected_parent_v =
            unsafe { (*parent.node.as_ptr()).vals[parent_idx].assume_init_read() };

        {
            let parent_kv = unsafe { Handle::new_kv(parent.borrow_mut(), parent_idx) };
            let ctx = parent_kv.consider_for_balancing();
            assert!(ctx.can_merge());

            let (new_parent_len, new_left_len) = ctx.do_merge(|p, c| (p.len(), c.len()), Global);

            assert_eq!(new_parent_len, parent_len - 1);
            assert_eq!(new_left_len, left_len + 1 + right_len);
        }

        let new_left_len = left_len + 1 + right_len;
        let p_immut = parent.reborrow();
        let merged_edge = unsafe { Handle::new_edge(p_immut, parent_idx) };
        let merged_child = merged_edge.descend();
        assert_eq!(merged_child.node, left_ptr);
        assert_eq!(merged_child.len(), new_left_len);
        let (mid_k, mid_v) = unsafe { Handle::new_kv(merged_child, left_len) }.into_kv();
        assert_eq!(*mid_k, expected_parent_k);
        assert_eq!(*mid_v, expected_parent_v);

        kani::cover(is_leaf_children, "do_merge on leaf children");
        kani::cover(!is_leaf_children, "do_merge on internal children");
        kani::cover(new_left_len == CAPACITY, "do_merge filling merged node to CAPACITY");

        // `right_ptr` was deallocated by `do_merge`.
        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: left_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(parent.forget_type());
    }

    // Target 30: BalancingContext::merge_tracking_child_edge
    #[kani::proof]
    #[kani::unwind(14)]
    #[kani::stub(
        NodeRef::correct_childrens_parent_links,
        NodeRef::stub_correct_childrens_parent_links
    )]
    #[kani::stub(move_to_slice, stub_move_to_slice)]
    #[kani::stub(slice_remove, stub_slice_remove)]
    fn verify_btree_node_merge_tracking_child_edge() {
        let is_leaf_children: bool = kani::any();
        let parent_height: usize = if is_leaf_children { 1 } else { kani::any_where(|&h| h >= 2) };
        let parent_len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let parent_idx: usize = kani::any_where(|&i| i < parent_len);
        let left_len: usize = kani::any_where(|&l| l < CAPACITY);
        let right_len: usize = kani::any_where(|&r| r <= CAPACITY - 1 - left_len);

        let track_left: bool = kani::any();
        let (track_edge_idx, expected_new_idx) = if track_left {
            let idx: usize = kani::any_where(|&i| i <= left_len);
            (LeftOrRight::Left(idx), idx)
        } else {
            let idx: usize = kani::any_where(|&i| i <= right_len);
            (LeftOrRight::Right(idx), left_len + 1 + idx)
        };

        let mut parent = make_internal_kv_at(parent_height, parent_len, parent_idx);
        let parent_ptr = parent.node.cast::<InternalNode<K, V>>();
        let child_height = parent_height - 1;
        let left = make_node_shallow(child_height, left_len);
        let right = make_node_shallow(child_height, right_len);
        let left_ptr = left.node;
        let right_ptr = right.node;

        unsafe {
            link_child(parent_ptr, parent_idx, left_ptr);
            link_child(parent_ptr, parent_idx + 1, right_ptr);
        }

        {
            let parent_kv = unsafe { Handle::new_kv(parent.borrow_mut(), parent_idx) };
            let ctx = parent_kv.consider_for_balancing();
            let tracked = ctx.merge_tracking_child_edge(track_edge_idx, Global);
            assert_eq!(tracked.idx(), expected_new_idx);
            let child = tracked.into_node();
            assert_eq!(child.node, left_ptr);
            assert_eq!(child.len(), left_len + 1 + right_len);
        }

        assert_eq!(parent.len(), parent_len - 1);
        kani::cover(track_left && is_leaf_children, "merge_tracking_child_edge Left leaf");
        kani::cover(!track_left && is_leaf_children, "merge_tracking_child_edge Right leaf");
        kani::cover(track_left && !is_leaf_children, "merge_tracking_child_edge Left internal");
        kani::cover(!track_left && !is_leaf_children, "merge_tracking_child_edge Right internal");

        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: left_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(parent.forget_type());
    }

    // Target 31: BalancingContext::steal_left
    #[kani::proof]
    #[kani::unwind(14)]
    #[kani::stub(
        NodeRef::correct_childrens_parent_links,
        NodeRef::stub_correct_childrens_parent_links
    )]
    #[kani::stub(move_to_slice, stub_move_to_slice)]
    #[kani::stub(slice_shr, stub_slice_shr)]
    fn verify_btree_node_steal_left() {
        let is_leaf_children: bool = kani::any();
        let parent_height: usize = if is_leaf_children { 1 } else { kani::any_where(|&h| h >= 2) };
        let parent_len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let parent_idx: usize = kani::any_where(|&i| i < parent_len);
        let left_len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let right_len: usize = kani::any_where(|&r| r < CAPACITY);
        let track_right_edge_idx: usize = kani::any_where(|&i| i <= right_len);

        let mut parent = make_internal_kv_at(parent_height, parent_len, parent_idx);
        let parent_ptr = parent.node.cast::<InternalNode<K, V>>();
        let child_height = parent_height - 1;
        let left = make_node_shallow(child_height, left_len);
        let right = make_node_shallow(child_height, right_len);
        let left_ptr = left.node;
        let right_ptr = right.node;

        unsafe {
            link_child(parent_ptr, parent_idx, left_ptr);
            link_child(parent_ptr, parent_idx + 1, right_ptr);
        }

        let old_parent_k = unsafe { (*parent.node.as_ptr()).keys[parent_idx].assume_init_read() };
        let old_parent_v = unsafe { (*parent.node.as_ptr()).vals[parent_idx].assume_init_read() };
        let old_left_last_k = unsafe { (*left_ptr.as_ptr()).keys[left_len - 1].assume_init_read() };
        let old_left_last_v = unsafe { (*left_ptr.as_ptr()).vals[left_len - 1].assume_init_read() };

        {
            let parent_kv = unsafe { Handle::new_kv(parent.borrow_mut(), parent_idx) };
            let ctx = parent_kv.consider_for_balancing();
            let tracked = ctx.steal_left(track_right_edge_idx);
            assert_eq!(tracked.idx(), 1 + track_right_edge_idx);
            let right_node = tracked.into_node();
            assert_eq!(right_node.node, right_ptr);
            assert_eq!(right_node.len(), right_len + 1);

            let (r0_k, r0_v) = right_node.reborrow().first_kv().into_kv();
            assert_eq!(*r0_k, old_parent_k);
            assert_eq!(*r0_v, old_parent_v);
        }

        let (pk, pv) = unsafe { Handle::new_kv(parent.reborrow(), parent_idx) }.into_kv();
        assert_eq!(*pk, old_left_last_k);
        assert_eq!(*pv, old_left_last_v);
        assert_eq!(unsafe { usize::from((*left_ptr.as_ptr()).len) }, left_len - 1);

        kani::cover(is_leaf_children, "steal_left on leaf children");
        kani::cover(!is_leaf_children, "steal_left on internal children");

        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: left_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: right_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(parent.forget_type());
    }

    // Target 32: BalancingContext::steal_right
    #[kani::proof]
    #[kani::unwind(14)]
    #[kani::stub(
        NodeRef::correct_childrens_parent_links,
        NodeRef::stub_correct_childrens_parent_links
    )]
    #[kani::stub(move_to_slice, stub_move_to_slice)]
    #[kani::stub(slice_shl, stub_slice_shl)]
    fn verify_btree_node_steal_right() {
        let is_leaf_children: bool = kani::any();
        let parent_height: usize = if is_leaf_children { 1 } else { kani::any_where(|&h| h >= 2) };
        let parent_len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let parent_idx: usize = kani::any_where(|&i| i < parent_len);
        let left_len: usize = kani::any_where(|&l| l < CAPACITY);
        let right_len: usize = kani::any_where(|&r| r >= 1 && r <= CAPACITY);
        let track_left_edge_idx: usize = kani::any_where(|&i| i <= left_len);

        let mut parent = make_internal_kv_at(parent_height, parent_len, parent_idx);
        let parent_ptr = parent.node.cast::<InternalNode<K, V>>();
        let child_height = parent_height - 1;
        let left = make_node_shallow(child_height, left_len);
        let right = make_node_shallow(child_height, right_len);
        let left_ptr = left.node;
        let right_ptr = right.node;

        unsafe {
            link_child(parent_ptr, parent_idx, left_ptr);
            link_child(parent_ptr, parent_idx + 1, right_ptr);
        }

        let old_parent_k = unsafe { (*parent.node.as_ptr()).keys[parent_idx].assume_init_read() };
        let old_parent_v = unsafe { (*parent.node.as_ptr()).vals[parent_idx].assume_init_read() };
        let old_right_first_k = unsafe { (*right_ptr.as_ptr()).keys[0].assume_init_read() };
        let old_right_first_v = unsafe { (*right_ptr.as_ptr()).vals[0].assume_init_read() };

        {
            let parent_kv = unsafe { Handle::new_kv(parent.borrow_mut(), parent_idx) };
            let ctx = parent_kv.consider_for_balancing();
            let tracked = ctx.steal_right(track_left_edge_idx);
            assert_eq!(tracked.idx(), track_left_edge_idx);
            let left_node = tracked.into_node();
            assert_eq!(left_node.node, left_ptr);
            assert_eq!(left_node.len(), left_len + 1);

            let (ll_k, ll_v) = left_node.reborrow().last_kv().into_kv();
            assert_eq!(*ll_k, old_parent_k);
            assert_eq!(*ll_v, old_parent_v);
        }

        let (pk, pv) = unsafe { Handle::new_kv(parent.reborrow(), parent_idx) }.into_kv();
        assert_eq!(*pk, old_right_first_k);
        assert_eq!(*pv, old_right_first_v);
        assert_eq!(unsafe { usize::from((*right_ptr.as_ptr()).len) }, right_len - 1);

        kani::cover(is_leaf_children, "steal_right on leaf children");
        kani::cover(!is_leaf_children, "steal_right on internal children");

        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: left_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: right_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(parent.forget_type());
    }

    // Target 33: BalancingContext::bulk_steal_left
    #[kani::proof]
    #[kani::unwind(14)]
    #[kani::stub(
        NodeRef::correct_childrens_parent_links,
        NodeRef::stub_correct_childrens_parent_links
    )]
    #[kani::stub(move_to_slice, stub_move_to_slice)]
    #[kani::stub(slice_shr, stub_slice_shr)]
    fn verify_btree_node_bulk_steal_left() {
        let is_leaf_children: bool = kani::any();
        let parent_height: usize = if is_leaf_children { 1 } else { kani::any_where(|&h| h >= 2) };
        let parent_len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let parent_idx: usize = kani::any_where(|&i| i < parent_len);
        let left_len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let count: usize = kani::any_where(|&c| c >= 1 && c <= left_len);
        let right_len: usize = kani::any_where(|&r| r <= CAPACITY - count);

        let mut parent = make_internal_kv_at(parent_height, parent_len, parent_idx);
        let parent_ptr = parent.node.cast::<InternalNode<K, V>>();
        let child_height = parent_height - 1;
        let left = make_node_shallow(child_height, left_len);
        let right = make_node_shallow(child_height, right_len);
        let left_ptr = left.node;
        let right_ptr = right.node;

        unsafe {
            link_child(parent_ptr, parent_idx, left_ptr);
            link_child(parent_ptr, parent_idx + 1, right_ptr);
        }

        let old_parent_k = unsafe { (*parent.node.as_ptr()).keys[parent_idx].assume_init_read() };
        let old_parent_v = unsafe { (*parent.node.as_ptr()).vals[parent_idx].assume_init_read() };
        let promoted_k = unsafe { (*left_ptr.as_ptr()).keys[left_len - count].assume_init_read() };
        let promoted_v = unsafe { (*left_ptr.as_ptr()).vals[left_len - count].assume_init_read() };

        {
            let parent_kv = unsafe { Handle::new_kv(parent.borrow_mut(), parent_idx) };
            let mut ctx = parent_kv.consider_for_balancing();
            ctx.bulk_steal_left(count);
            assert_eq!(ctx.left_child_len(), left_len - count);
            assert_eq!(ctx.right_child_len(), right_len + count);

            let right_node = ctx.into_right_child();
            let (rk, rv) = unsafe { Handle::new_kv(right_node.reborrow(), count - 1) }.into_kv();
            assert_eq!(*rk, old_parent_k);
            assert_eq!(*rv, old_parent_v);
        }

        let (pk, pv) = unsafe { Handle::new_kv(parent.reborrow(), parent_idx) }.into_kv();
        assert_eq!(*pk, promoted_k);
        assert_eq!(*pv, promoted_v);

        kani::cover(is_leaf_children && count == 1, "bulk_steal_left leaf count=1");
        kani::cover(is_leaf_children && count > 1, "bulk_steal_left leaf count>1");
        kani::cover(!is_leaf_children && count == 1, "bulk_steal_left internal count=1");
        kani::cover(!is_leaf_children && count > 1, "bulk_steal_left internal count>1");

        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: left_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: right_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(parent.forget_type());
    }

    // Target 34: BalancingContext::bulk_steal_right
    #[kani::proof]
    #[kani::unwind(14)]
    #[kani::stub(
        NodeRef::correct_childrens_parent_links,
        NodeRef::stub_correct_childrens_parent_links
    )]
    #[kani::stub(move_to_slice, stub_move_to_slice)]
    #[kani::stub(slice_shl, stub_slice_shl)]
    fn verify_btree_node_bulk_steal_right() {
        let is_leaf_children: bool = kani::any();
        let parent_height: usize = if is_leaf_children { 1 } else { kani::any_where(|&h| h >= 2) };
        let parent_len: usize = kani::any_where(|&l| l >= 1 && l <= CAPACITY);
        let parent_idx: usize = kani::any_where(|&i| i < parent_len);
        let right_len: usize = kani::any_where(|&r| r >= 1 && r <= CAPACITY);
        let count: usize = kani::any_where(|&c| c >= 1 && c <= right_len);
        let left_len: usize = kani::any_where(|&l| l <= CAPACITY - count);

        let mut parent = make_internal_kv_at(parent_height, parent_len, parent_idx);
        let parent_ptr = parent.node.cast::<InternalNode<K, V>>();
        let child_height = parent_height - 1;
        let left = make_node_shallow(child_height, left_len);
        let right = make_node_shallow(child_height, right_len);
        let left_ptr = left.node;
        let right_ptr = right.node;

        unsafe {
            link_child(parent_ptr, parent_idx, left_ptr);
            link_child(parent_ptr, parent_idx + 1, right_ptr);
        }

        let old_parent_k = unsafe { (*parent.node.as_ptr()).keys[parent_idx].assume_init_read() };
        let old_parent_v = unsafe { (*parent.node.as_ptr()).vals[parent_idx].assume_init_read() };
        let promoted_k = unsafe { (*right_ptr.as_ptr()).keys[count - 1].assume_init_read() };
        let promoted_v = unsafe { (*right_ptr.as_ptr()).vals[count - 1].assume_init_read() };

        {
            let parent_kv = unsafe { Handle::new_kv(parent.borrow_mut(), parent_idx) };
            let mut ctx = parent_kv.consider_for_balancing();
            ctx.bulk_steal_right(count);
            assert_eq!(ctx.left_child_len(), left_len + count);
            assert_eq!(ctx.right_child_len(), right_len - count);

            let left_node = ctx.into_left_child();
            let (lk, lv) = unsafe { Handle::new_kv(left_node.reborrow(), left_len) }.into_kv();
            assert_eq!(*lk, old_parent_k);
            assert_eq!(*lv, old_parent_v);
        }

        let (pk, pv) = unsafe { Handle::new_kv(parent.reborrow(), parent_idx) }.into_kv();
        assert_eq!(*pk, promoted_k);
        assert_eq!(*pv, promoted_v);

        kani::cover(is_leaf_children && count == 1, "bulk_steal_right leaf count=1");
        kani::cover(is_leaf_children && count > 1, "bulk_steal_right leaf count>1");
        kani::cover(!is_leaf_children && count == 1, "bulk_steal_right internal count=1");
        kani::cover(!is_leaf_children && count > 1, "bulk_steal_right internal count>1");

        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: left_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(NodeRef {
            height: child_height,
            node: right_ptr,
            _marker: PhantomData,
        });
        dealloc_node_shallow(parent.forget_type());
    }

    // Supporting modular proof 1: Unstubbed verification of `slice_insert`, `slice_remove`,
    // `slice_shl`, `slice_shr`, and `move_to_slice` (real `ptr::copy` / `copy_nonoverlapping`)
    // over all valid BTree node slice lengths up to `2 * B = 12`.
    #[kani::proof]
    fn verify_btree_node_slice_primitives() {
        let op: u8 = kani::any_where(|&o| o < 5);
        if op == 0 {
            // slice_insert
            let mut buf = [MaybeUninit::<V>::uninit(); 2 * B];
            let len: usize = kani::any_where(|&l| l >= 1 && l <= 2 * B);
            let idx: usize = kani::any_where(|&i| i < len);
            for i in 0..2 * B {
                if i < len - 1 {
                    buf[i] = MaybeUninit::new(kani::any());
                }
            }
            let val: V = kani::any();
            unsafe { slice_insert(&mut buf[..len], idx, val) };
            assert_eq!(unsafe { buf[idx].assume_init_read() }, val);
            kani::cover(true, "slice_insert verified unstubbed");
        } else if op == 1 {
            // slice_remove
            let mut buf = [MaybeUninit::<V>::uninit(); 2 * B];
            let len: usize = kani::any_where(|&l| l >= 1 && l <= 2 * B);
            let idx: usize = kani::any_where(|&i| i < len);
            for i in 0..2 * B {
                if i < len {
                    buf[i] = MaybeUninit::new(kani::any());
                }
            }
            let expected = unsafe { buf[idx].assume_init_read() };
            let removed = unsafe { slice_remove(&mut buf[..len], idx) };
            assert_eq!(removed, expected);
            kani::cover(true, "slice_remove verified unstubbed");
        } else if op == 2 {
            // slice_shl
            let mut buf = [MaybeUninit::<V>::uninit(); 2 * B];
            let len: usize = kani::any_where(|&l| l <= 2 * B);
            let dist: usize = kani::any_where(|&d| d <= len);
            for i in 0..2 * B {
                if i < len {
                    buf[i] = MaybeUninit::new(kani::any());
                }
            }
            unsafe { slice_shl(&mut buf[..len], dist) };
            if dist < len {
                let k: usize = kani::any_where(|&i| i < len - dist);
                let _ = unsafe { buf[k].assume_init_read() };
            }
            kani::cover(true, "slice_shl verified unstubbed");
        } else if op == 3 {
            // slice_shr
            let mut buf = [MaybeUninit::<V>::uninit(); 2 * B];
            let len: usize = kani::any_where(|&l| l <= 2 * B);
            let dist: usize = kani::any_where(|&d| d <= len);
            for i in 0..2 * B {
                if i < len - dist {
                    buf[i] = MaybeUninit::new(kani::any());
                }
            }
            unsafe { slice_shr(&mut buf[..len], dist) };
            if dist < len {
                let k: usize = kani::any_where(|&i| i >= dist && i < len);
                let _ = unsafe { buf[k].assume_init_read() };
            }
            kani::cover(true, "slice_shr verified unstubbed");
        } else {
            // move_to_slice
            let mut src = [MaybeUninit::<V>::uninit(); 2 * B];
            let mut dst = [MaybeUninit::<V>::uninit(); 2 * B];
            let len: usize = kani::any_where(|&l| l <= 2 * B);
            for i in 0..2 * B {
                if i < len {
                    src[i] = MaybeUninit::new(kani::any());
                }
            }
            move_to_slice(&mut src[..len], &mut dst[..len]);
            if len > 0 {
                let k: usize = kani::any_where(|&i| i < len);
                let _ = unsafe { dst[k].assume_init_read() };
            }
            kani::cover(true, "move_to_slice verified unstubbed");
        }
    }

    // Supporting modular proof 2: Unstubbed verification of `correct_childrens_parent_links`
    // (real `Handle::correct_parent_link` + `descend` + `set_parent_link`) across arbitrary
    // ranges `start..end` within `0..=len` and full `0..=CAPACITY`.
    #[kani::proof]
    #[kani::unwind(14)]
    fn verify_btree_node_correct_links() {
        let height: usize = kani::any_where(|&h| h >= 1);
        let len: usize = kani::any_where(|&l| l <= CAPACITY);
        let start: usize = kani::any_where(|&s| s <= len + 1);
        let end: usize = kani::any_where(|&e| e >= start && e <= len + 1);

        let mut node = unsafe { InternalNode::<K, V>::new(Global) };
        node.data.len = len as u16;
        let (parent_ptr, _alloc) = Box::into_non_null_with_allocator(node);
        let mut parent: NodeRef<marker::Owned, K, V, marker::Internal> =
            NodeRef { height, node: parent_ptr.cast(), _marker: PhantomData };

        // 12 separate stack `LeafNode` objects wired at constant edge indices
        // so CBMC resolves `(*child).parent` and `(*child).parent_idx` without
        // symbolic-offset array updates.
        let mut n0 = MaybeUninit::<LeafNode<K, V>>::uninit();
        let mut n1 = MaybeUninit::<LeafNode<K, V>>::uninit();
        let mut n2 = MaybeUninit::<LeafNode<K, V>>::uninit();
        let mut n3 = MaybeUninit::<LeafNode<K, V>>::uninit();
        let mut n4 = MaybeUninit::<LeafNode<K, V>>::uninit();
        let mut n5 = MaybeUninit::<LeafNode<K, V>>::uninit();
        let mut n6 = MaybeUninit::<LeafNode<K, V>>::uninit();
        let mut n7 = MaybeUninit::<LeafNode<K, V>>::uninit();
        let mut n8 = MaybeUninit::<LeafNode<K, V>>::uninit();
        let mut n9 = MaybeUninit::<LeafNode<K, V>>::uninit();
        let mut n10 = MaybeUninit::<LeafNode<K, V>>::uninit();
        let mut n11 = MaybeUninit::<LeafNode<K, V>>::uninit();
        unsafe {
            macro_rules! wire_edge {
                ($idx:expr, $var:ident) => {
                    if $idx <= len {
                        LeafNode::init($var.as_mut_ptr());
                        (*parent_ptr.as_ptr()).edges[$idx]
                            .write(NonNull::new_unchecked($var.as_mut_ptr()));
                    }
                };
            }
            wire_edge!(0, n0);
            wire_edge!(1, n1);
            wire_edge!(2, n2);
            wire_edge!(3, n3);
            wire_edge!(4, n4);
            wire_edge!(5, n5);
            wire_edge!(6, n6);
            wire_edge!(7, n7);
            wire_edge!(8, n8);
            wire_edge!(9, n9);
            wire_edge!(10, n10);
            wire_edge!(11, n11);

            parent.borrow_mut().correct_childrens_parent_links(start..end);
        }

        if start < end {
            let check_idx: usize = kani::any_where(|&i| i >= start && i < end);
            let edge = unsafe { Handle::new_edge(parent.reborrow(), check_idx) };
            let child = edge.descend();
            assert!(child.ascend().ok() == Some(edge));
        }

        kani::cover(start == 0 && end == len + 1, "correct_childrens_parent_links full range");
        kani::cover(start == end, "correct_childrens_parent_links empty range");
        dealloc_node_shallow(parent.forget_type());
    }
}
