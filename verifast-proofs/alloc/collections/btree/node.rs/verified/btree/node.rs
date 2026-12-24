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

//@ use std::alloc::{alloc_id_t, alloc_block_in, Allocator, Layout};
//@ use std::boxed::Box_in;
//@ use std::mem::MaybeUninit;
//@ use std::option::{Option, Option::None, Option::Some};
//@ use std::ptr::NonNull;
//@ use std::result::Result;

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
    unsafe fn init(this: *mut Self)
    //@ req (*this).parent |-> _ &*& (*this).len |-> _;
    //@ ens (*this).parent |-> Option::None &*& (*this).len |-> 0;
    {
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
    /*VF*/unsafe fn new<A: AllocatorClone>(alloc: A) -> Box<Self, A>
    //@ req thread_token(?t) &*& Allocator(t, alloc, ?alloc_id) &*& [?q]lifetime_token(alloc_id.lft);
    //@ ens thread_token(t) &*& Box_in(t, result, alloc_id, ?node) &*& [q]lifetime_token(alloc_id.lft) &*& node.parent == Option::None &*& node.len == 0 &*& LeafNode_wf(node) == true;
    {
        let mut leaf = Box::new_uninit_in(alloc);
        //@ let contents_ptr = std::boxed::Box_separate_contents(&leaf);
        //@ open_points_to_at_lft(contents_ptr, q);
        let leaf_ptr = leaf.as_mut_ptr(); // VF: split, to open the place after this call
        //@ let new_ptr = leaf_ptr as *MaybeUninit<LeafNode<K, V>>;
        //@ std::mem::open_MaybeUninit(new_ptr);
        //@ let node_ptr = leaf_ptr as *LeafNode<K, V>;
        //@ open_points_to_(node_ptr);

        // SAFETY: `leaf` points to a `LeafNode`.
        unsafe { LeafNode::init(leaf_ptr) };
        //@ std::mem::MaybeUninit__to_MaybeUninit(&(*node_ptr).parent_idx);
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit(&(*node_ptr).keys as *MaybeUninit<K>);
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit(&(*node_ptr).vals as *MaybeUninit<V>);
        //@ close_points_to(node_ptr);
        //@ assert *node_ptr |-> ?n;
        //@ inited_0(Array_elems(n.keys));
        //@ inited_0(Array_elems(n.vals));
        //@ std::mem::close_MaybeUninit(new_ptr);
        //@ end_ref_mut(new_ptr);
        //@ close_points_to_at_lft(contents_ptr);
        //@ std::boxed::Box_unseparate_contents(&leaf);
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
    unsafe fn new<A: AllocatorClone>(alloc: A) -> Box<Self, A>
    //@ req thread_token(?t) &*& Allocator(t, alloc, ?alloc_id) &*& [?q]lifetime_token(alloc_id.lft);
    //@ ens thread_token(t) &*& Box_in(t, result, alloc_id, ?node) &*& [q]lifetime_token(alloc_id.lft) &*& node.data.parent == Option::None &*& node.data.len == 0 &*& LeafNode_wf(node.data) == true;
    {
        let mut node = Box::<Self, _>::new_uninit_in(alloc);
        //@ let contents_ptr = std::boxed::Box_separate_contents(&node);
        //@ open_points_to_at_lft(contents_ptr, q);
        let internal_ptr = node.as_mut_ptr(); // VF: split, to open the place after this call
        //@ let new_ptr = internal_ptr as *MaybeUninit<InternalNode<K, V>>;
        //@ std::mem::open_MaybeUninit(new_ptr);
        //@ let node_ptr = internal_ptr as *InternalNode<K, V>;
        //@ open_points_to_(node_ptr);

        // SAFETY: argument points to the `node.data` `LeafNode`.
        unsafe { LeafNode::init(&raw mut (*internal_ptr).data) };
        //@ std::mem::MaybeUninit__to_MaybeUninit(&(*node_ptr).data.parent_idx);
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit(&(*node_ptr).data.keys as *MaybeUninit<K>);
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit(&(*node_ptr).data.vals as *MaybeUninit<V>);
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit(&(*node_ptr).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>);
        //@ close_points_to(node_ptr);
        //@ assert *node_ptr |-> ?n;
        //@ inited_0(Array_elems(n.data.keys));
        //@ inited_0(Array_elems(n.data.vals));
        //@ std::mem::close_MaybeUninit(new_ptr);
        //@ end_ref_mut(new_ptr);
        //@ close_points_to_at_lft(contents_ptr);
        //@ std::boxed::Box_unseparate_contents(&node);
        // SAFETY: `node.data` was just initialized and `node.edges` is MaybeUninit.
        unsafe { node.assume_init() }
    }
}

/*@

// The first `n` elements of `xs` are initialized.
fix inited<T>(xs: list<MaybeUninit<T>>, n: i32) -> bool {
    match xs {
        nil => n <= 0,
        cons(x, xs0) => n <= 0 || x.inner() != none && inited(xs0, n - 1)
    }
}

lem inited_0<T>(xs: list<MaybeUninit<T>>)
    req true;
    ens inited(xs, 0) == true;
{
    match xs { nil => {} cons(x, xs0) => {} }
}

lem inited_nth<T>(xs: list<MaybeUninit<T>>, n: i32, i: i32)
    req inited(xs, n) == true &*& 0 <= i &*& i < n;
    ens nth(i, xs).inner() == some(?x) &*& n <= length(xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if i == 0 {
                match x.inner() { none => {} some(x_) => {} }
                if n > 1 { inited_nth(xs0, n - 1, 0); }
            } else {
                inited_nth(xs0, n - 1, i - 1);
            }
        }
    }
}

// The part of the node invariant that concerns the node's own memory: `len` keys and values are initialized.
fix LeafNode_wf<K, V>(n: LeafNode<K, V>) -> bool {
    0 <= n.len && n.len <= 11 && inited(Array_elems(n.keys), n.len) && inited(Array_elems(n.vals), n.len)
}

// The subtree whose root is the node at `p`, at height `h`, allocated by allocator `alloc_id`.
// `parent` and `parent_idx` are the root's link to its parent; every other node links back to its parent correctly.
// Not included: ownership of the keys and values (<K>.own, <V>.own), which moves separately from the node memory.
pred subtree<K, V>(alloc_id: alloc_id_t, p: *LeafNode<K, V>, h: i32; parent: Option<NonNull<InternalNode<K, V>>>, parent_idx: MaybeUninit<u16>) =
    0 <= h &*&
    if h == 0 {
        points_to_at_lft(alloc_id.lft, p, ?n) &*&
        alloc_block_in(alloc_id, p as *u8, Layout::new::<LeafNode<K, V>>()) &*&
        LeafNode_wf(n) == true &*& parent == n.parent &*& parent_idx == n.parent_idx
    } else {
        points_to_at_lft(alloc_id.lft, p as *InternalNode<K, V>, ?n) &*&
        alloc_block_in(alloc_id, p as *u8, Layout::new::<InternalNode<K, V>>()) &*&
        LeafNode_wf(n.data) == true &*& parent == n.data.parent &*& parent_idx == n.data.parent_idx &*&
        children(alloc_id, p as *InternalNode<K, V>, h - 1, 0, n.data.len + 1, Array_elems(n.edges))
    };

// The children `i..count` of `parent`; `edges` are the edges from index `i` on. Each child links back to its edge.
pred children<K, V>(alloc_id: alloc_id_t, parent: *InternalNode<K, V>, h: i32, i: i32, count: i32, edges: list<MaybeUninit<NonNull<LeafNode<K, V>>>>;) =
    if i >= count {
        true
    } else {
        edges == cons(?edge, ?edges0) &*& edge.inner() == some(?child) &*&
        subtree(alloc_id, child.as_ptr(), h, Option::Some(NonNull::new(parent)), MaybeUninit::new(i as u16)) &*&
        children(alloc_id, parent, h, i + 1, count, edges0)
    };

// Adds child `j` to the children `i..j`.
lem children_snoc<K, V>(parent: *InternalNode<K, V>, i: i32, j: i32, edges: list<MaybeUninit<NonNull<LeafNode<K, V>>>>)
    req children(?alloc_id, parent, ?h, i, j, drop(i, edges)) &*& 0 <= i &*& i <= j &*& j < length(edges) &*&
        nth(j, edges).inner() == some(?child) &*&
        subtree(alloc_id, child.as_ptr(), h, Option::Some(NonNull::new(parent)), MaybeUninit::new(j as u16));
    ens children(alloc_id, parent, h, i, j + 1, drop(i, edges));
{
    open children(alloc_id, parent, h, i, j, drop(i, edges));
    drop_n_plus_one(i, edges);
    if i < j {
        children_snoc(parent, i + 1, j, edges);
    } else {
        close children(alloc_id, parent, h, j + 1, j + 1, drop(j + 1, edges));
    }
    close children(alloc_id, parent, h, i, j + 1, drop(i, edges));
}

// The same, except that the children's links to their parent can be anything. (`i` is not used; it keeps the two predicates alike.)
pred orphans<K, V>(alloc_id: alloc_id_t, h: i32, i: i32, count: i32, edges: list<MaybeUninit<NonNull<LeafNode<K, V>>>>;) =
    if i >= count {
        true
    } else {
        edges == cons(?edge, ?edges0) &*& edge.inner() == some(?child) &*&
        subtree(alloc_id, child.as_ptr(), h, _, _) &*&
        orphans(alloc_id, h, i + 1, count, edges0)
    };

// Splits element `i` off an array, and puts it back (possibly with another value).
lem array_focus<T>(p: *T, i: usize)
    req [?f]p[..?n] |-> ?vs &*& 0 <= i &*& i < n;
    ens [f]p[..i] |-> take(i, vs) &*& [f](*(p + i) |-> nth(i, vs)) &*& [f]p[i + 1..n] |-> drop(i + 1, vs) &*&
        vs == append(take(i, vs), cons(nth(i, vs), drop(i + 1, vs)));
{
    array_split(p, i);
    drop_n_plus_one(i, vs);
    open [f]array(p + i, n - i, _);
}

lem array_focus_part<T>(p: *T, i: usize, g: real)
    req [g]p[..?n] |-> ?vs &*& 0 <= i &*& i < n;
    ens [g]p[..i] |-> take(i, vs) &*& [g](*(p + i) |-> nth(i, vs)) &*& [g]p[i + 1..n] |-> drop(i + 1, vs) &*&
        vs == append(take(i, vs), cons(nth(i, vs), drop(i + 1, vs)));
{
    array_focus(p, i);
}

// For `a.get_unchecked(i).assume_init_...()`: get_unchecked asks for the whole array, and the second call for the element.
lem array_focus_half<T>(p: *T, i: usize)
    req [?f]p[..?n] |-> ?vs &*& 0 <= i &*& i < n;
    ens [f/2]p[..n] |-> vs &*& [f/2]p[..i] |-> take(i, vs) &*& [f/2](*(p + i) |-> nth(i, vs)) &*& [f/2]p[i + 1..n] |-> drop(i + 1, vs) &*&
        vs == append(take(i, vs), cons(nth(i, vs), drop(i + 1, vs)));
{
    array_focus_part(p, i, f/2);
}

lem array_unfocus<T>(p: *T, i: usize)
    req [?f]p[..i] |-> ?vs1 &*& [f](*(p + i) |-> ?v) &*& [f]array(p + (i + 1), ?m, ?vs2) &*& 0 <= i;
    ens [f]p[..i + 1 + m] |-> append(vs1, cons(v, vs2));
{
    points_to_limits(p + i);
    close [f]array(p + i, 1 + m, cons(v, vs2));
    array_join(p);
}

// `xs` with element `i` replaced by `x`.
fix put<T>(xs: list<T>, i: i32, x: T) -> list<T> {
    match xs {
        nil => nil,
        cons(x0, xs0) => if i == 0 { cons(x, xs0) } else { cons(x0, put(xs0, i - 1, x)) }
    }
}

lem put_def<T>(xs: list<T>, i: i32, x: T)
    req 0 <= i &*& i < length(xs);
    ens put(xs, i, x) == append(take(i, xs), cons(x, drop(i + 1, xs))) &*& length(put(xs, i, x)) == length(xs);
{
    match xs {
        nil => {}
        cons(x0, xs0) => { if i != 0 { put_def(xs0, i - 1, x); } }
    }
}

lem nth_put<T>(xs: list<T>, i: i32, x: T, j: i32)
    req 0 <= i &*& i < length(xs) &*& 0 <= j &*& j < length(xs);
    ens nth(j, put(xs, i, x)) == if j == i { x } else { nth(j, xs) };
{
    match xs {
        nil => {}
        cons(x0, xs0) => { if i != 0 && j != 0 { nth_put(xs0, i - 1, x, j - 1); } }
    }
}

// Initializing element `n` extends the initialized prefix.
lem inited_put<T>(xs: list<MaybeUninit<T>>, n: i32, x: T)
    req inited(xs, n) == true &*& 0 <= n &*& n < length(xs);
    ens inited(put(xs, n, MaybeUninit::new(x)), n + 1) == true;
{
    match xs {
        nil => {}
        cons(x0, xs0) => {
            if n == 0 { inited_0(xs0); } else { inited_put(xs0, n - 1, x); }
        }
    }
}

lem array_put<T>(p: *T, i: usize, vs: list<T>)
    req p[..i] |-> take(i, vs) &*& *(p + i) |-> ?v &*& array(p + (i + 1), ?m, drop(i + 1, vs)) &*& 0 <= i &*& i < length(vs);
    ens p[..i + 1 + m] |-> put(vs, i, v);
{
    put_def(vs, i, v);
    array_unfocus(p, i);
}












// What is left of a subtree when the LeafNode part of its root is taken out.
pred subtree_rest<K, V>(alloc_id: alloc_id_t, p: *LeafNode<K, V>, h: i32, q: real, len: i32) =
    0 <= h &*&
    if h == 0 {
        close_points_to_at_lft_token(1, alloc_id.lft, p, q) &*&
        alloc_block_in(alloc_id, p as *u8, Layout::new::<LeafNode<K, V>>())
    } else {
        close_points_to_at_lft_token(1, alloc_id.lft, p as *InternalNode<K, V>, q) &*&
        alloc_block_in(alloc_id, p as *u8, Layout::new::<InternalNode<K, V>>()) &*&
        (&(*(p as *InternalNode<K, V>)).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>)[..12] |-> ?edges &*&
        struct_InternalNode_padding(p as *InternalNode<K, V>) &*&
        children(alloc_id, p as *InternalNode<K, V>, h - 1, 0, len + 1, edges)
    };

// `p` must have no metadata, which a ghost pointer can have. For a node's address, it follows from `NonNull_Sized_as_ptr`.
lem subtree_focus<K, V>(p: *LeafNode<K, V>, q: real)
    req subtree(?alloc_id, p, ?h, ?parent, ?parent_idx) &*& [q]lifetime_token(alloc_id.lft) &*& (p as pointer).metadata == pointer_metadata_none;
    ens *p |-> ?n &*& subtree_rest(alloc_id, p, h, q, n.len) &*&
        LeafNode_wf(n) == true &*& n.parent == parent &*& n.parent_idx == parent_idx;
{
    open subtree(alloc_id, p, h, parent, parent_idx);
    if h == 0 {
        open_points_to_at_lft(p, q);
    } else {
        open_points_to_at_lft(p as *InternalNode<K, V>, q);
        open_points_to(p as *InternalNode<K, V>);
        close_points_to(p);
    }
    assert *p |-> ?n;
    close subtree_rest(alloc_id, p, h, q, n.len);
}

lem subtree_unfocus<K, V>(p: *LeafNode<K, V>)
    req *p |-> ?n &*& subtree_rest(?alloc_id, p, ?h, ?q, n.len) &*& LeafNode_wf(n) == true &*& (p as pointer).metadata == pointer_metadata_none;
    ens subtree(alloc_id, p, h, n.parent, n.parent_idx) &*& [q]lifetime_token(alloc_id.lft);
{
    open subtree_rest(alloc_id, p, h, q, n.len);
    if h == 0 {
        close_points_to_at_lft(p);
    } else {
        open_points_to(p);
        close_points_to(p as *InternalNode<K, V>);
        close_points_to_at_lft(p as *InternalNode<K, V>);
    }
    close subtree(alloc_id, p, h, n.parent, n.parent_idx);
}

// What is left of the permission for the shared reference `a` to an array, while there is one to the contents of element `i`.
pred elem_ref<T>(a: *[MaybeUninit<T>; 11], i: usize) =
    [1/2]ref_initialized(a) &*& ref_Array_elem_token(a, i, 1/2) &*& std::mem::ref_MaybeUninit_token(a as *MaybeUninit<T> + i, 1/2);










// What is left of fraction `g` of the node behind `leaf` while there are shared references to key `i` and value `i` (see `into_kv`).
pred kv_refs<K, V>(leaf: *LeafNode<K, V>, keys_ref: *[MaybeUninit<K>; 11], vals_ref: *[MaybeUninit<V>; 11], i: usize, g: real, n: LeafNode<K, V>) =
    [g](*leaf).parent |-> n.parent &*& [g](*leaf).parent_idx |-> n.parent_idx &*& [g](*leaf).len |-> n.len &*& [g]struct_LeafNode_padding(leaf) &*&
    [g/2](*(&(*leaf).keys) |-> n.keys) &*& ref_readonly_end_token(keys_ref, &(*leaf).keys, g/2) &*& elem_ref::<K>(keys_ref, i) &*&
    [g/2](*(&(*leaf).vals) |-> n.vals) &*& ref_readonly_end_token(vals_ref, &(*leaf).vals, g/2) &*& elem_ref::<V>(vals_ref, i);

















// What is left of fraction `g` of the node behind `leaf` while there is a shared reference to its keys (see `keys`).
pred keys_ref<K, V>(leaf: *LeafNode<K, V>, keys: *[MaybeUninit<K>; 11], g: real, n: LeafNode<K, V>) =
    [g](*leaf).parent |-> n.parent &*& [g](*leaf).parent_idx |-> n.parent_idx &*& [g](*leaf).len |-> n.len &*& [g]struct_LeafNode_padding(leaf) &*&
    [g/2](*(&(*leaf).keys) |-> n.keys) &*& ref_readonly_end_token(keys, &(*leaf).keys, g/2) &*& ref_initialized(keys) &*&
    [g](&(*leaf).vals as *MaybeUninit<V>)[..11] |-> Array_elems(n.vals);












// What is left of the node at `p` while there is a shared reference to key `i` and a mutable one to value `i` (see `into_key_val_mut_at`).
// The values are not in it: their array stays with the caller.
pred key_ref<K, V>(p: *LeafNode<K, V>, key: *MaybeUninit<K>, i: usize, n: LeafNode<K, V>) =
    (*p).parent |-> n.parent &*& (*p).parent_idx |-> n.parent_idx &*& (*p).len |-> n.len &*& struct_LeafNode_padding(p) &*&
    (&(*p).keys as *MaybeUninit<K>)[..i] |-> take(i, Array_elems(n.keys)) &*&
    [1/2](*(&(*p).keys as *MaybeUninit<K> + i) |-> nth(i, Array_elems(n.keys))) &*&
    ref_readonly_end_token(key, &(*p).keys as *MaybeUninit<K> + i, 1/2) &*& std::mem::ref_MaybeUninit_token(key, 1) &*&
    array(&(*p).keys as *MaybeUninit<K> + (i + 1), 11 - (i + 1), drop(i + 1, Array_elems(n.keys))) &*&
    0 <= i &*& i < 11 &*&
    Array_elems(n.keys) == append(take(i, Array_elems(n.keys)), cons(nth(i, Array_elems(n.keys)), drop(i + 1, Array_elems(n.keys))));















// The elements of a slice that is initialized as a whole.
lem inited_forall<T>(xs: list<MaybeUninit<T>>, n: i32)
    req inited(xs, n) == true &*& 0 <= n;
    ens forall(take(n, xs), std::mem::MaybeUninit_is_init) == true &*& n <= length(xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if n > 0 { inited_forall(xs0, n - 1); } }
    }
}

// The fields of a node are within the limits of its allocation.
lem LeafNode_limits<K, V>(p: *LeafNode<K, V>)
    req [?f](*p |-> ?n);
    ens [f](*p |-> n) &*&
        pointer_within_limits(&(*p).parent) == true &*&
        pointer_within_limits(&(*p).parent_idx) == true &*&
        pointer_within_limits(&(*p).len) == true &*&
        pointer_within_limits(&(*p).keys) == true &*&
        pointer_within_limits(&(*p).vals) == true;
{
    open_points_to(p);
    points_to_limits(&(*p).parent);
    points_to_limits(&(*p).parent_idx);
    points_to_limits(&(*p).len);
    close_points_to(p, f);
}

lem InternalNode_limits<K, V>(p: *InternalNode<K, V>)
    req [?f](*p |-> ?n);
    ens [f](*p |-> n) &*& pointer_within_limits(&(*p).edges) == true;
{
    open_points_to(p);
    close_points_to(p, f);
}

// Shifting the elements of an array with `ptr::copy`, whose spec is about bytes.

// `bs` is the concatenation of the bytes of the values `vs`.
fix encodes<T>(vs: list<option<T>>, bs: list<option<u8>>) -> bool {
    match vs {
        nil => bs == nil,
        cons(v, vs0) => of_u8s_::<T>(take(std::mem::size_of::<T>(), bs)) == v && encodes::<T>(vs0, drop(std::mem::size_of::<T>(), bs))
    }
}

// An array as bytes, and back, without losing its values.
lem array__to_bytes<T>(p: *T)
    req [?f]array_::<T>(p, ?n, ?vs);
    ens [f]array_::<u8>(p as *u8, n * std::mem::size_of::<T>(), ?bs) &*& encodes::<T>(vs, bs) == true;
{
    open [f]array_::<T>(p, n, vs);
    if n == 0 {
        close [f]array_::<u8>(p as *u8, 0, nil);
    } else {
        to_u8s_(p);
        assert [f]array_::<u8>(p as *u8, std::mem::size_of::<T>(), ?bs1);
        array__to_bytes(p + 1);
        assert [f]array_::<u8>((p + 1) as *u8, _, ?bs2);
        array__join(p as *u8);
        take_append(std::mem::size_of::<T>(), bs1, bs2);
        drop_append(std::mem::size_of::<T>(), bs1, bs2);
    }
}

lem aligned_next<T>(p: *T)
    req p as usize % std::mem::align_of::<T>() == 0 &*& pointer_within_limits(p) == true &*& pointer_within_limits(p + 1) == true;
    ens (p + 1) as usize % std::mem::align_of::<T>() == 0;
{
    size_align::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    is_power_of_2_pos(std::mem::align_of::<T>());
    div_rem_nonneg(p as usize, std::mem::align_of::<T>());
    div_rem_nonneg(std::mem::size_of::<T>(), std::mem::align_of::<T>());
    div_rem_nonneg_unique((p + 1) as usize, std::mem::align_of::<T>(),
        p as usize / std::mem::align_of::<T>() + std::mem::size_of::<T>() / std::mem::align_of::<T>(), 0);
}

lem bytes_to_array_<T>(p: *T, n: i32, vs: list<option<T>>)
    req [?f]array_::<u8>(p as *u8, n * std::mem::size_of::<T>(), ?bs) &*& encodes::<T>(vs, bs) == true &*& n == length(vs) &*&
        n == 0 || p as usize != 0 && p as usize % std::mem::align_of::<T>() == 0;
    ens [f]array_::<T>(p, n, vs);
{
    match vs {
        nil => {
            open [f]array_::<u8>(_, _, _);
            close [f]array_::<T>(p, 0, nil);
        }
        cons(v, vs0) => {
            std::alloc::is_valid_layout_size_of_align_of::<T>();
            mul_mono_l(1, n, std::mem::size_of::<T>());
            array__split(p as *u8, std::mem::size_of::<T>());
            aligned_next(p);
            assert p as usize != 0; // VeriFast's lemma does not ask for this yet (G317)
            from_u8s_(p);
            bytes_to_array_(p + 1, n - 1, vs0);
            close [f]array_::<T>(p, n, vs);
        }
    }
}

// The elements of an array are aligned and not null, and so is its end. (An empty array says nothing about its address.)
lem array_aligned<T>(p: *T, i: i32)
    req [?f]array::<T>(p, ?n, ?vs) &*& 0 <= i &*& i <= n;
    ens [f]array::<T>(p, n, vs) &*& pointer_within_limits(p + i) == true &*&
        n == 0 || p as usize != 0 && p as usize % std::mem::align_of::<T>() == 0 &*&
        n == 0 || (p + i) as usize != 0 && (p + i) as usize % std::mem::align_of::<T>() == 0;
{
    open [f]array::<T>(p, n, vs);
    if n > 0 {
        points_to_limits(p);
        std::alloc::is_valid_layout_size_of_align_of::<T>();
        open [f]points_to::<T>(p, ?v);
        to_u8s_(p);
        assert p as usize != 0;
        from_u8s_(p);
        close [f]points_to::<T>(p, v);
        if i > 0 {
            array_aligned(p + 1, i - 1);
            aligned_next(p);
        }
    }
    close [f]array::<T>(p, n, vs);
}

// A slice that is not empty has a valid pointer.
lem array_valid<T>(p: *T)
    req [?f]array::<T>(p, ?n, ?vs) &*& n != 0 || slice_ptr_valid::<T>(p, 0) == true;
    ens [f]array::<T>(p, n, vs) &*& slice_ptr_valid::<T>(p, n) == true;
{
    if n != 0 {
        array_aligned(p, n);
        open [f]array::<T>(p, n, vs);
        points_to_limits(p);
        close [f]array::<T>(p, n, vs);
    }
}

// The pointer of a part with `n` elements is valid: this follows from the elements, unless there are none.
pred part_valid<T>(p: *T, n: i32) = n != 0 || slice_ptr_valid::<T>(p, 0) == true;








lem make_part_valid<T>(p: *T, i: i32, n: i32)
    req [?f]array::<T>(p, ?size, ?vs) &*& 0 <= i &*& i <= size &*& 0 < size;
    ens [f]array::<T>(p, size, vs) &*& part_valid::<T>(p + i, n);
{
    array_aligned(p, i);
    array_valid(p);
    open [f]array::<T>(p, size, vs);
    points_to_limits(p);
    close [f]array::<T>(p, size, vs);
    mul_mono_l(0, i, std::mem::size_of::<T>());
    close part_valid::<T>(p + i, n);
}

// A shared slice made from a mutable one, for reading only.
pred slice_ref_readonly_end_token<T>(p: *T, x: *T, n: i32, f: real) =
    ref_origin(p) == ref_origin(x) &*&
    if n <= 0 { true } else { ref_readonly_end_token::<T>(p, x, f) &*& slice_ref_readonly_end_token::<T>(p + 1, x + 1, n - 1, f) };

lem init_slice_ref_readonly<T>(p: *T)
    req slice_ref_init_perm::<T>(p, ?x, ?n) &*& [?f]array::<T>(x, n, ?vs) &*& 0 <= n;
    ens slice_ref_readonly_end_token::<T>(p, x, n, f/2) &*& [f/2]array::<T>(x, n, vs) &*& [f/2]array::<T>(p, n, vs) &*&
        slice_ref_initialized::<T>(p, n);
{
    open slice_ref_init_perm::<T>(p, x, n);
    open [f]array::<T>(x, n, vs);
    assert pointer_within_limits(ref_origin(p)) == pointer_within_limits(p);
    assert pointer_within_limits(ref_origin(x)) == pointer_within_limits(x);
    if n > 0 {
        init_ref_readonly::<T>(p, 1/2);
        init_slice_ref_readonly::<T>(p + 1);
    }
    close [f/2]array::<T>(x, n, vs);
    close [f/2]array::<T>(p, n, vs);
    close slice_ref_initialized::<T>(p, n);
    close slice_ref_readonly_end_token::<T>(p, x, n, f/2);
}

lem end_slice_ref_readonly<T>(p: *T)
    req slice_ref_readonly_end_token::<T>(p, ?x, ?n, ?f) &*& [f]array::<T>(p, n, ?vs) &*& slice_ref_initialized::<T>(p, n) &*& 0 <= n;
    ens [f]array::<T>(x, n, vs);
{
    open slice_ref_readonly_end_token::<T>(p, x, n, f);
    open slice_ref_initialized::<T>(p, n);
    open [f]array::<T>(p, n, vs);
    assert pointer_within_limits(ref_origin(p)) == pointer_within_limits(p);
    assert pointer_within_limits(ref_origin(x)) == pointer_within_limits(x);
    if n > 0 {
        end_ref_readonly::<T>(p);
        end_slice_ref_readonly::<T>(p + 1);
    }
    close [f]array::<T>(x, n, vs);
}

lem length_map_some<T>(xs: list<T>)
    req true;
    ens length(map(some, xs)) == length(xs);
{
    match xs { nil => {} cons(x, xs0) => { length_map_some(xs0); } }
}

// What `ptr::copy(p, p + d, c)` needs, for an array of `d + c` elements: the part that is copied, as bytes, and the rest.
lem shr_start<T>(p: *T, d: usize, c: usize)
    req array::<T>(p, d + c, ?vs) &*& 0 <= d &*& 0 <= c;
    ens array_::<u8>(p as *u8, c * std::mem::size_of::<T>(), ?bs) &*& encodes::<T>(map(some, take(c, vs)), bs) == true &*&
        d + c == 0 || p as usize != 0 && p as usize % std::mem::align_of::<T>() == 0 &*&
        d + c == 0 || (p + d) as usize != 0 && (p + d) as usize % std::mem::align_of::<T>() == 0 &*&
        pointer_within_limits(p) == true &*& pointer_within_limits(p + d) == true &*&
        if d == 0 {
            exists::<option<isize>>(some(0))
        } else if d <= c {
            exists::<option<isize>>(some(d)) &*& array_::<u8>((p + c) as *u8, d * std::mem::size_of::<T>(), _)
        } else {
            exists::<option<isize>>(none) &*& array_::<u8>((p + d) as *u8, c * std::mem::size_of::<T>(), _) &*& array_::<T>(p + c, d - c, _)
        };
{
    array_aligned(p, d);
    array_split(p, c);
    if d == 0 {
        open array::<T>(p + c, 0, _);
        array_to_array_(p);
        array__to_bytes(p);
        close exists::<option<isize>>(some(0));
    } else if d <= c {
        array_to_array_(p + c);
        array__to_bytes(p + c);
        array_to_array_(p);
        array__to_bytes(p);
        close exists::<option<isize>>(some(d));
    } else {
        array_to_array_(p + c);
        array__split(p + c, d - c);
        array__to_bytes(p + d);
        array_to_array_(p);
        array__to_bytes(p);
        close exists::<option<isize>>(none);
    }
}

// And what it leaves.
lem shr_end<T>(p: *T, d: usize, c: usize, ws: list<T>)
    req array_::<u8>((p + d) as *u8, c * std::mem::size_of::<T>(), ?bs) &*& encodes::<T>(map(some, ws), bs) == true &*& length(ws) == c &*&
        0 <= d &*& 0 <= c &*&
        d + c == 0 || p as usize != 0 && p as usize % std::mem::align_of::<T>() == 0 &*&
        c == 0 || (p + d) as usize != 0 && (p + d) as usize % std::mem::align_of::<T>() == 0 &*&
        pointer_within_limits(p) == true &*&
        if d == 0 {
            true
        } else if d <= c {
            array_::<u8>(p as *u8, d * std::mem::size_of::<T>(), _)
        } else {
            array_::<u8>(p as *u8, c * std::mem::size_of::<T>(), bs) &*& array_::<T>(p + c, d - c, _)
        };
    ens array_::<T>(p, d, _) &*& array::<T>(p + d, c, ws);
{
    length_map_some(ws);
    bytes_to_array_(p + d, c, map(some, ws));
    array__to_array(p + d, ws);
    if d == 0 {
        close array_::<T>(p, 0, nil);
    } else if d <= c {
        assert p as usize != 0;
        u8s__to_array_(p, d);
    } else {
        bytes_to_array_(p, c, map(some, ws));
        array__join(p);
    }
}

// What `ptr::copy(p + d, p, c)` needs, for an array of `d + c` elements: the part that is copied, as bytes, and the rest.
lem shl_start<T>(p: *T, d: usize, c: usize)
    req array::<T>(p, d + c, ?vs) &*& 0 <= d &*& 0 <= c;
    ens array_::<u8>((p + d) as *u8, c * std::mem::size_of::<T>(), ?bs) &*& encodes::<T>(map(some, drop(d, vs)), bs) == true &*&
        d + c == 0 || p as usize != 0 && p as usize % std::mem::align_of::<T>() == 0 &*&
        d + c == 0 || (p + d) as usize != 0 && (p + d) as usize % std::mem::align_of::<T>() == 0 &*&
        d == 0 || (p + c) as usize != 0 && (p + c) as usize % std::mem::align_of::<T>() == 0 &*&
        pointer_within_limits(p) == true &*& pointer_within_limits(p + c) == true &*&
        if d == 0 {
            exists::<option<isize>>(some(0))
        } else if d <= c {
            exists::<option<isize>>(some(-d)) &*& array_::<u8>(p as *u8, d * std::mem::size_of::<T>(), _)
        } else {
            exists::<option<isize>>(none) &*& array_::<u8>(p as *u8, c * std::mem::size_of::<T>(), _) &*& array_::<T>(p + c, d - c, _)
        };
{
    array_aligned(p, c);
    array_aligned(p, d);
    array_split(p, d);
    array_to_array_(p);
    array_to_array_(p + d);
    if d == 0 { open array_::<T>(p, 0, _); }
    array__to_bytes(p + d);
    if d == 0 {
        close exists::<option<isize>>(some(0));
    } else if d <= c {
        array__to_bytes(p);
        close exists::<option<isize>>(some(-d));
    } else {
        array__split(p, c);
        array__to_bytes(p);
        close exists::<option<isize>>(none);
    }
}

// And what it leaves.
lem shl_end<T>(p: *T, d: usize, c: usize, ws: list<T>)
    req array_::<u8>(p as *u8, c * std::mem::size_of::<T>(), ?bs) &*& encodes::<T>(map(some, ws), bs) == true &*& length(ws) == c &*&
        0 <= d &*& 0 <= c &*&
        c == 0 || p as usize != 0 && p as usize % std::mem::align_of::<T>() == 0 &*&
        c == 0 || (p + d) as usize != 0 && (p + d) as usize % std::mem::align_of::<T>() == 0 &*&
        d == 0 || (p + c) as usize != 0 && (p + c) as usize % std::mem::align_of::<T>() == 0 &*&
        pointer_within_limits(p + c) == true &*&
        if d == 0 {
            true
        } else if d <= c {
            array_::<u8>((p + c) as *u8, d * std::mem::size_of::<T>(), _)
        } else {
            array_::<u8>((p + d) as *u8, c * std::mem::size_of::<T>(), bs) &*& array_::<T>(p + c, d - c, _)
        };
    ens array::<T>(p, c, ws) &*& array_::<T>(p + c, d, _);
{
    length_map_some(ws);
    if d == 0 {
        close array_::<T>(p + c, 0, nil);
    } else if d <= c {
        assert (p + c) as usize != 0;
        u8s__to_array_(p + c, d);
    } else {
        bytes_to_array_(p + d, c, map(some, ws));
        array__join(p + c);
    }
    bytes_to_array_(p, c, map(some, ws));
    array__to_array(p, ws);
}











// Which elements are initialized after moving elements between arrays.

lem inited_weaken<T>(xs: list<MaybeUninit<T>>, n: i32, m: i32)
    req inited(xs, n) == true &*& m <= n;
    ens inited(xs, m) == true;
{
    match xs { nil => {} cons(x, xs0) => { if m > 0 { inited_weaken(xs0, n - 1, m - 1); } } }
}

lem inited_take<T>(xs: list<MaybeUninit<T>>, n: i32, m: i32)
    req inited(xs, n) == true &*& 0 <= n &*& n <= m &*& m <= length(xs);
    ens inited(take(m, xs), n) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if n > 0 { inited_take(xs0, n - 1, m - 1); } else { inited_0(take(m, xs)); }
        }
    }
}

lem inited_drop<T>(xs: list<MaybeUninit<T>>, n: i32, k: i32)
    req inited(xs, n) == true &*& 0 <= k &*& k <= n;
    ens inited(drop(k, xs), n - k) == true;
{
    match xs { nil => {} cons(x, xs0) => { if k > 0 { inited_drop(xs0, n - 1, k - 1); } } }
}

lem inited_append<T>(xs: list<MaybeUninit<T>>, ys: list<MaybeUninit<T>>, m: i32)
    req inited(xs, length(xs)) == true &*& inited(ys, m) == true &*& 0 <= m;
    ens inited(append(xs, ys), length(xs) + m) == true;
{
    match xs { nil => {} cons(x, xs0) => { inited_append(xs0, ys, m); } }
}

lem inited_replace<T>(xs: list<MaybeUninit<T>>, n: i32, i: i32, x: T)
    req inited(xs, n) == true &*& 0 <= i &*& i < n;
    ens inited(put(xs, i, MaybeUninit::new(x)), n) == true;
{
    match xs { nil => {} cons(x0, xs0) => { if i > 0 { inited_replace(xs0, n - 1, i - 1, x); } } }
}

// A read leaves the list as it was.
lem put_same<T>(xs: list<T>, i: i32)
    req 0 <= i &*& i < length(xs);
    ens put(xs, i, nth(i, xs)) == xs;
{
    match xs { nil => {} cons(x0, xs0) => { if i != 0 { put_same(xs0, i - 1); } } }
}

// A write into the one slot left in the gap.
lem inited_fill<T>(xs: list<MaybeUninit<T>>, i: i32, n: i32, x: T)
    req inited(xs, i) == true &*& inited(drop(i + 1, xs), n) == true &*& 0 <= i &*& i < length(xs) &*& 0 <= n;
    ens inited(put(xs, i, MaybeUninit::new(x)), i + 1 + n) == true;
{
    match xs { nil => {} cons(x0, xs0) => { if i != 0 { inited_fill(xs0, i - 1, n, x); } } }
}

// An array of which the first `n` elements are initialized. The steps below say no more about the contents, to keep the terms small.
pred area<T>(p: *MaybeUninit<T>, size: i32, n: i32;) =
    array::<MaybeUninit<T>>(p, size, ?xs) &*& inited(xs, n) == true &*& 0 <= n &*& n <= size;
















lem area_join<T>(p: *MaybeUninit<T>)
    req area::<T>(p, ?i, i) &*& area::<T>(p + i, ?size, ?n);
    ens area::<T>(p, i + size, i + n);
{
    open area(p, i, i);
    assert array(p, i, ?xs);
    open area(p + i, size, n);
    assert array(p + i, size, ?ys);
    inited_append(xs, ys, n);
    array_join(p);
    close area(p, i + size, i + n);
}

























lem inited_append_l<T>(xs: list<MaybeUninit<T>>, ys: list<MaybeUninit<T>>, a: i32)
    req inited(xs, a) == true &*& a <= length(xs);
    ens inited(append(xs, ys), a) == true;
{
    match xs {
        nil => { match ys { nil => {} cons(y, ys0) => {} } }
        cons(x, xs0) => { if a > 0 { inited_append_l(xs0, ys, a - 1); } }
    }
}

// An array with a gap: the first `a` elements are initialized, and `n` elements from index `g` on.
lem area_gap_join<T>(p: *MaybeUninit<T>)
    req area::<T>(p, ?g, ?a) &*& area::<T>(p + g, ?m, ?n);
    ens array::<MaybeUninit<T>>(p, g + m, ?xs) &*& inited(xs, a) == true &*& inited(drop(g, xs), n) == true;
{
    open area(p, g, a);
    assert array(p, g, ?xs);
    open area(p + g, m, n);
    assert array(p + g, m, ?ys);
    array_join(p);
    drop_append(g, xs, ys);
    inited_append_l(xs, ys, a);
}





















// After `slice_shr(area[..n + c], c)`: the `n` initialized elements are now at `c..n + c`.
lem shr_after<T>(p: *MaybeUninit<T>, n: i32, c: i32, ys: list<MaybeUninit<T>>)
    req array::<MaybeUninit<T>>(p, c, ?gap) &*& array::<MaybeUninit<T>>(p + c, n, take(n, ys)) &*& area::<T>(p + (n + c), ?m, 0) &*&
        inited(ys, n) == true &*& length(ys) == n + c &*& 0 <= n &*& 0 <= c;
    ens array::<MaybeUninit<T>>(p, n + c + m, ?xs) &*& inited(drop(c, xs), n) == true;
{
    inited_take(ys, n, n);
    close area(p + c, n, n);
    area_join(p + c);
    inited_0(gap);
    close area(p, c, 0);
    area_gap_join(p);
}




















































































































// Moving edges, with the children they point to.









lem children_split<K, V>(parent: *InternalNode<K, V>, i: i32, k: i32, j: i32, es: list<MaybeUninit<NonNull<LeafNode<K, V>>>>)
    req children::<K, V>(?alloc_id, parent, ?h, i, j, es) &*& i <= k &*& k <= j;
    ens children::<K, V>(alloc_id, parent, h, i, k, es) &*& children::<K, V>(alloc_id, parent, h, k, j, drop(k - i, es));
{
    if i < k {
        open children(alloc_id, parent, h, i, j, es);
        assert es == cons(?e, ?es0);
        children_split(parent, i + 1, k, j, es0);
        close children(alloc_id, parent, h, i, k, es);
    } else {
        close children(alloc_id, parent, h, i, k, es);
    }
}

// Gives up the links to the parent. The children get the indices from `o` on.
lem children_to_orphans<K, V>(parent: *InternalNode<K, V>, i: i32, j: i32, o: i32, es: list<MaybeUninit<NonNull<LeafNode<K, V>>>>)
    req children::<K, V>(?alloc_id, parent, ?h, i, j, es);
    ens orphans::<K, V>(alloc_id, h, o, o + (j - i), es);
{
    open children(alloc_id, parent, h, i, j, es);
    if i < j {
        assert es == cons(?e, ?es0);
        children_to_orphans(parent, i + 1, j, o + 1, es0);
    }
    close orphans(alloc_id, h, o, o + (j - i), es);
}

lem orphans_take<K, V>(o: i32, n: i32, m: i32, es: list<MaybeUninit<NonNull<LeafNode<K, V>>>>)
    req orphans::<K, V>(?alloc_id, ?h, o, o + n, es) &*& 0 <= n &*& n <= m;
    ens orphans::<K, V>(alloc_id, h, o, o + n, take(m, es));
{
    open orphans(alloc_id, h, o, o + n, es);
    if n > 0 {
        assert es == cons(?e, ?es0);
        orphans_take(o + 1, n - 1, m - 1, es0);
    }
    close orphans(alloc_id, h, o, o + n, take(m, es));
}

lem orphans_append<K, V>(o: i32, xs: list<MaybeUninit<NonNull<LeafNode<K, V>>>>, n: i32, ys: list<MaybeUninit<NonNull<LeafNode<K, V>>>>)
    req orphans::<K, V>(?alloc_id, ?h, o, o + length(xs), xs) &*& orphans::<K, V>(alloc_id, h, o + length(xs), o + length(xs) + n, ys) &*& 0 <= n;
    ens orphans::<K, V>(alloc_id, h, o, o + length(xs) + n, append(xs, ys));
{
    match xs {
        nil => { open orphans(alloc_id, h, o, o, nil); }
        cons(x, xs0) => {
            open orphans(alloc_id, h, o, o + length(xs), xs);
            orphans_append(o + 1, xs0, n, ys);
            close orphans(alloc_id, h, o, o + length(xs) + n, append(xs, ys));
        }
    }
}

lem children_join<K, V>(parent: *InternalNode<K, V>, i: i32, k: i32, j: i32, es: list<MaybeUninit<NonNull<LeafNode<K, V>>>>)
    req children::<K, V>(?alloc_id, parent, ?h, i, k, es) &*& children::<K, V>(alloc_id, parent, h, k, j, drop(k - i, es)) &*&
        i <= k &*& k <= j &*& k - i <= length(es);
    ens children::<K, V>(alloc_id, parent, h, i, j, es);
{
    open children(alloc_id, parent, h, i, k, es);
    if i < k {
        assert es == cons(?e, ?es0);
        children_join(parent, i + 1, k, j, es0);
        close children(alloc_id, parent, h, i, j, es);
    }
}

// The children only depend on their own edges.
lem children_frame<K, V>(parent: *InternalNode<K, V>, i: i32, j: i32, es: list<MaybeUninit<NonNull<LeafNode<K, V>>>>, ys: list<MaybeUninit<NonNull<LeafNode<K, V>>>>)
    req children::<K, V>(?alloc_id, parent, ?h, i, j, es) &*& i <= j;
    ens children::<K, V>(alloc_id, parent, h, i, j, append(take(j - i, es), ys));
{
    open children(alloc_id, parent, h, i, j, es);
    if i < j {
        assert es == cons(?e, ?es0);
        children_frame(parent, i + 1, j, es0, ys);
    }
    close children(alloc_id, parent, h, i, j, append(take(j - i, es), ys));
}

lem orphans_frame<K, V>(o: i32, xs: list<MaybeUninit<NonNull<LeafNode<K, V>>>>, ys: list<MaybeUninit<NonNull<LeafNode<K, V>>>>)
    req orphans::<K, V>(?alloc_id, ?h, o, o + length(xs), xs);
    ens orphans::<K, V>(alloc_id, h, o, o + length(xs), append(xs, ys));
{
    close orphans::<K, V>(alloc_id, h, o + length(xs), o + length(xs), ys);
    orphans_append(o, xs, 0, ys);
}

lem drop_take_comm<T>(c: i32, n: i32, xs: list<T>)
    req 0 <= c &*& c <= n &*& n <= length(xs);
    ens drop(c, take(n, xs)) == take(n - c, drop(c, xs));
{
    match xs { nil => {} cons(x, xs0) => { if c > 0 { drop_take_comm(c - 1, n - 1, xs0); } } }
}

// Before and after `slice_shr(edges[..m + c], c)`, for `m` edges.
lem edges_shr_before<K, V>(p: *MaybeUninit<NonNull<LeafNode<K, V>>>, m: i32, c: i32)
    req array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(p, ?size, ?es) &*& orphans::<K, V>(?alloc_id, ?h, c, c + m, es) &*&
        0 <= m &*& 0 <= c &*& m + c <= size;
    ens array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(p, m + c, ?ys) &*& orphans::<K, V>(alloc_id, h, c, c + m, take(m, ys)) &*&
        array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(p + (m + c), size - (m + c), _);
{
    array_split(p, m + c);
    orphans_take(c, m, m + c, es);
    orphans_take(c, m, m, take(m + c, es));
}

lem edges_shr_after<K, V>(p: *MaybeUninit<NonNull<LeafNode<K, V>>>, m: i32, c: i32)
    req array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(p, c, ?gap) &*& array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(p + c, m, ?ys) &*&
        orphans::<K, V>(?alloc_id, ?h, c, c + m, ys) &*& array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(p + (m + c), ?k, ?zs) &*& 0 <= m &*& 0 <= c;
    ens array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(p, m + c + k, ?es) &*& orphans::<K, V>(alloc_id, h, c, c + m, drop(c, es));
{
    close orphans::<K, V>(alloc_id, h, c + m, c + m, zs);
    orphans_append(c, ys, 0, zs);
    array_join(p + c);
    array_join(p);
    drop_append(c, gap, append(ys, zs));
}




















// After `slice_remove(area[..n], i)`. Before: `prefix_before(p, n, n)`.
lem remove_after<T>(p: *MaybeUninit<T>, n: i32, i: i32, ys: list<MaybeUninit<T>>)
    req array::<MaybeUninit<T>>(p, n - 1, append(take(i, ys), drop(i + 1, ys))) &*& *(p + (n - 1)) |-> ?x &*& area::<T>(p + n, ?m, 0) &*&
        inited(ys, n) == true &*& length(ys) == n &*& 0 <= i &*& i < n;
    ens array::<MaybeUninit<T>>(p, n + m, ?xs) &*& inited(xs, n - 1) == true;
{
    inited_weaken(ys, n, i);
    inited_take(ys, i, i);
    inited_drop(ys, n, i + 1);
    length_take(i, ys);
    inited_append(take(i, ys), drop(i + 1, ys), n - 1 - i);
    close area(p, n - 1, n - 1);
    open area(p + n, m, 0);
    assert array(p + n, m, ?zs);
    points_to_limits(p + (n - 1));
    close array(p + (n - 1), 1 + m, cons(x, zs));
    inited_0(cons(x, zs));
    close area(p + (n - 1), 1 + m, 0);
    area_join(p);
    open area(p, n + m, n - 1);
}

lem take_take_min<T>(i: i32, n: i32, xs: list<T>)
    req 0 <= i &*& i <= n &*& n <= length(xs);
    ens take(i, take(n, xs)) == take(i, xs);
{
    match xs { nil => {} cons(x, xs0) => { if i > 0 { take_take_min(i - 1, n - 1, xs0); } } }
}

// After `slice_remove(edges[..n + 1], i)`, where child `i` is gone and child `i - 1` is taken out.
lem edges_remove_after<K, V>(parent: *InternalNode<K, V>, p: *MaybeUninit<NonNull<LeafNode<K, V>>>, i: i32, n: i32, es: list<MaybeUninit<NonNull<LeafNode<K, V>>>>)
    req array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(p, n, append(take(i, take(n + 1, es)), drop(i + 1, take(n + 1, es)))) &*&
        *(p + n) |-> ?x &*& array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(p + (n + 1), ?m, drop(n + 1, es)) &*&
        children::<K, V>(?alloc_id, parent, ?h, 0, i - 1, es) &*& children::<K, V>(alloc_id, parent, h, i + 1, n + 1, drop(i + 1, es)) &*&
        1 <= i &*& i <= n &*& length(es) == n + 1 + m;
    ens array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(p, n + 1 + m, ?es1) &*&
        children::<K, V>(alloc_id, parent, h, 0, i - 1, es1) &*& orphans::<K, V>(alloc_id, h, i, n, drop(i, es1)) &*&
        nth(i - 1, es1) == nth(i - 1, es);
{
    let xs = take(i, es);
    let ys = take(n - i, drop(i + 1, es));
    let zs = cons(x, drop(n + 1, es));
    take_take_min(i, n + 1, es);
    drop_take_comm(i + 1, n + 1, es);
    points_to_limits(p + n);
    close array(p + n, 1 + m, zs);
    array_join(p);
    append_assoc(xs, ys, zs);
    drop_append(i, xs, append(ys, zs));
    children_to_orphans(parent, i + 1, n + 1, i, drop(i + 1, es));
    orphans_take(i, n - i, n - i, drop(i + 1, es));
    orphans_frame(i, ys, zs);
    nth_append(xs, append(ys, zs), i - 1);
    take_append_l(i - 1, xs, append(ys, zs));
    take_take_min(i - 1, i, es);
    let es1 = append(xs, append(ys, zs));
    children_frame(parent, 0, i - 1, es, drop(i - 1, es1));
    append_take_drop_n(es1, i - 1);
}

@*/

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

/*@

// A `NodeRef` is a pointer and a height. It owns nothing: the contracts below say separately which nodes a function can access.
// So a closure that gets a `NodeRef` (see `do_merge`) can't assume anything about the node.
pred<BorrowType, K, V, Type> <NodeRef<BorrowType, K, V, Type>>.own(t, r) = true;

lem NodeRef_own_mono<BorrowType0, BorrowType1, K0, K1, V0, V1, Type0, Type1>()
    req type_interp::<BorrowType0>() &*& type_interp::<BorrowType1>() &*& type_interp::<K0>() &*& type_interp::<K1>() &*&
        type_interp::<V0>() &*& type_interp::<V1>() &*& type_interp::<Type0>() &*& type_interp::<Type1>() &*&
        NodeRef_own::<BorrowType0, K0, V0, Type0>(?t, ?v) &*&
        is_subtype_of::<BorrowType0, BorrowType1>() == true &*& is_subtype_of::<K0, K1>() == true &*&
        is_subtype_of::<V0, V1>() == true &*& is_subtype_of::<Type0, Type1>() == true;
    ens type_interp::<BorrowType0>() &*& type_interp::<BorrowType1>() &*& type_interp::<K0>() &*& type_interp::<K1>() &*&
        type_interp::<V0>() &*& type_interp::<V1>() &*& type_interp::<Type0>() &*& type_interp::<Type1>() &*&
        NodeRef_own::<BorrowType1, K1, V1, Type1>(t, NodeRef::<BorrowType1, K1, V1, Type1> { height: upcast(v.height), node: upcast(v.node) });
{
    open NodeRef_own::<BorrowType0, K0, V0, Type0>(t, v);
    close NodeRef_own::<BorrowType1, K1, V1, Type1>(t, NodeRef::<BorrowType1, K1, V1, Type1> { height: upcast(v.height), node: upcast(v.node) });
}

// A shared `NodeRef` can be read, and nothing else. VeriFast asks for this because `NodeRef` can be Copy.
pred<BorrowType, K, V, Type> <NodeRef<BorrowType, K, V, Type>>.share(k, t, l) =
    [_]exists::<NodeRef<BorrowType, K, V, Type>>(?v) &*& [_]frac_borrow(k, mk_points_to(l, v));

lem NodeRef_share_mono<BorrowType, K, V, Type>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *NodeRef<BorrowType, K, V, Type>)
    req type_interp::<BorrowType>() &*& type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<Type>() &*&
        lifetime_inclusion(k1, k) == true &*& [_]NodeRef_share::<BorrowType, K, V, Type>(k, t, l);
    ens type_interp::<BorrowType>() &*& type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<Type>() &*&
        [_]NodeRef_share::<BorrowType, K, V, Type>(k1, t, l);
{
    open NodeRef_share::<BorrowType, K, V, Type>(k, t, l);
    assert [_]exists::<NodeRef<BorrowType, K, V, Type>>(?v);
    frac_borrow_mono(k, k1, mk_points_to(l, v));
    close NodeRef_share::<BorrowType, K, V, Type>(k1, t, l);
    leak NodeRef_share::<BorrowType, K, V, Type>(k1, t, l);
}

lem NodeRef_share_upcast<BorrowType0, BorrowType1, K0, K1, V0, V1, Type0, Type1>(k: lifetime_t, t: thread_id_t, l: *NodeRef<BorrowType0, K0, V0, Type0>)
    req type_interp::<BorrowType0>() &*& type_interp::<BorrowType1>() &*& type_interp::<K0>() &*& type_interp::<K1>() &*&
        type_interp::<V0>() &*& type_interp::<V1>() &*& type_interp::<Type0>() &*& type_interp::<Type1>() &*&
        [_]NodeRef_share::<BorrowType0, K0, V0, Type0>(k, t, l) &*&
        is_subtype_of::<BorrowType0, BorrowType1>() == true &*& is_subtype_of::<K0, K1>() == true &*&
        is_subtype_of::<V0, V1>() == true &*& is_subtype_of::<Type0, Type1>() == true &*&
        is_subtype_of::<NodeRef<BorrowType0, K0, V0, Type0>, NodeRef<BorrowType1, K1, V1, Type1>>() == true;
    ens type_interp::<BorrowType0>() &*& type_interp::<BorrowType1>() &*& type_interp::<K0>() &*& type_interp::<K1>() &*&
        type_interp::<V0>() &*& type_interp::<V1>() &*& type_interp::<Type0>() &*& type_interp::<Type1>() &*&
        [_]NodeRef_share::<BorrowType1, K1, V1, Type1>(k, t, l as *NodeRef<BorrowType1, K1, V1, Type1>);
{
    open NodeRef_share::<BorrowType0, K0, V0, Type0>(k, t, l);
    assert [_]exists::<NodeRef<BorrowType0, K0, V0, Type0>>(?v);
    let l1 = l as *NodeRef<BorrowType1, K1, V1, Type1>;
    let v1 = upcast::<NodeRef<BorrowType0, K0, V0, Type0>, NodeRef<BorrowType1, K1, V1, Type1>>(v);
    produce_lem_ptr_chunk implies_frac(mk_points_to(l, v), mk_points_to(l1, v1))() {
        open [?f]mk_points_to::<NodeRef<BorrowType0, K0, V0, Type0>>(l, v)();
        points_to_upcast::<NodeRef<BorrowType0, K0, V0, Type0>, NodeRef<BorrowType1, K1, V1, Type1>>(l);
        close [f]mk_points_to::<NodeRef<BorrowType1, K1, V1, Type1>>(l1, v1)();
    } {
        produce_lem_ptr_chunk implies_frac(mk_points_to(l1, v1), mk_points_to(l, v))() {
            open [?f]mk_points_to::<NodeRef<BorrowType1, K1, V1, Type1>>(l1, v1)();
            points_to_downcast::<NodeRef<BorrowType0, K0, V0, Type0>, NodeRef<BorrowType1, K1, V1, Type1>>(l, v);
            close [f]mk_points_to::<NodeRef<BorrowType0, K0, V0, Type0>>(l, v)();
        } {
            frac_borrow_implies(k, mk_points_to(l, v), mk_points_to(l1, v1));
        }
    }
    close exists::<NodeRef<BorrowType1, K1, V1, Type1>>(v1);
    leak exists::<NodeRef<BorrowType1, K1, V1, Type1>>(v1);
    close NodeRef_share::<BorrowType1, K1, V1, Type1>(k, t, l1);
    leak NodeRef_share::<BorrowType1, K1, V1, Type1>(k, t, l1);
}

lem NodeRef_share_full<BorrowType, K, V, Type>(k: lifetime_t, t: thread_id_t, l: *NodeRef<BorrowType, K, V, Type>)
    req type_interp::<BorrowType>() &*& type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<Type>() &*&
        atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, NodeRef_full_borrow_content::<BorrowType, K, V, Type>(t, l));
    ens type_interp::<BorrowType>() &*& type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<Type>() &*&
        atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]NodeRef_share::<BorrowType, K, V, Type>(k, t, l);
{
    open_full_borrow_strong_m_(k, NodeRef_full_borrow_content::<BorrowType, K, V, Type>(t, l));
    open NodeRef_full_borrow_content::<BorrowType, K, V, Type>(t, l)();
    assert *l |-> ?v;
    open NodeRef_own::<BorrowType, K, V, Type>(t, v);
    close mk_points_to::<NodeRef<BorrowType, K, V, Type>>(l, v)();
    produce_lem_ptr_chunk restore_full_borrow_(True, mk_points_to(l, v), NodeRef_full_borrow_content::<BorrowType, K, V, Type>(t, l))() {
        open mk_points_to::<NodeRef<BorrowType, K, V, Type>>(l, v)();
        close NodeRef_own::<BorrowType, K, V, Type>(t, v);
        open_points_to(l);
        close NodeRef_full_borrow_content::<BorrowType, K, V, Type>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_into_frac_m(k, mk_points_to(l, v));
    close exists::<NodeRef<BorrowType, K, V, Type>>(v);
    leak exists::<NodeRef<BorrowType, K, V, Type>>(v);
    close NodeRef_share::<BorrowType, K, V, Type>(k, t, l);
    leak NodeRef_share::<BorrowType, K, V, Type>(k, t, l);
}

lem init_ref_NodeRef<BorrowType, K, V, Type>(p: *NodeRef<BorrowType, K, V, Type>)
    req type_interp::<BorrowType>() &*& type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<Type>() &*&
        atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]NodeRef_share::<BorrowType, K, V, Type>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<BorrowType>() &*& type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<Type>() &*&
        atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]NodeRef_share::<BorrowType, K, V, Type>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open NodeRef_share::<BorrowType, K, V, Type>(k, t, x);
    assert [_]exists::<NodeRef<BorrowType, K, V, Type>>(?v);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, v), q);
    open [?fr]mk_points_to::<NodeRef<BorrowType, K, V, Type>>(x, v)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<NodeRef<BorrowType, K, V, Type>>(p, v)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> v);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<NodeRef<BorrowType, K, V, Type>>(Ctx, fr, mk_points_to(p, v), p, mk_points_to(x, v))() {
            open Ctx();
            open [fr/2]mk_points_to::<NodeRef<BorrowType, K, V, Type>>(p, v)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<NodeRef<BorrowType, K, V, Type>>(x, v)();
        } {
            close_frac_borrow_for_init_ref_lemma::<NodeRef<BorrowType, K, V, Type>>();
        }
    }
    close NodeRef_share::<BorrowType, K, V, Type>(k, t, p);
    leak NodeRef_share::<BorrowType, K, V, Type>(k, t, p);
}

lem NodeRef_copy<BorrowType, K, V, Type>(k: lifetime_t, t: thread_id_t, l: *NodeRef<BorrowType, K, V, Type>)
    nonghost_callers_only
    req type_interp::<BorrowType>() &*& type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<Type>() &*&
        [?q]lifetime_token(k) &*& [_]NodeRef_share::<BorrowType, K, V, Type>(k, t, l);
    ens type_interp::<BorrowType>() &*& type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<Type>() &*&
        [q]lifetime_token(k) &*& exists::<NodeRef<BorrowType, K, V, Type>>(?v) &*& [_]frac_borrow(k, mk_points_to::<NodeRef<BorrowType, K, V, Type>>(l, v)) &*& NodeRef_own::<BorrowType, K, V, Type>(t, v);
{
    open NodeRef_share::<BorrowType, K, V, Type>(k, t, l);
    assert [_]exists::<NodeRef<BorrowType, K, V, Type>>(?v);
    close NodeRef_own::<BorrowType, K, V, Type>(t, v);
    close exists::<NodeRef<BorrowType, K, V, Type>>(v);
}

@*/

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
    pub(super) /*VF*/unsafe fn new_leaf<A: AllocatorClone>(alloc: A) -> Self


    {
        Self::from_new_leaf(LeafNode::new(alloc))
    }

    /*VF*/unsafe fn from_new_leaf<A: AllocatorClone>(leaf: Box<LeafNode<K, V>, A>) -> Self


    {
        // The allocator must be dropped, not leaked.  See also `BTreeMap::alloc`.
        let (node, _alloc) = Box::into_non_null_with_allocator(leaf);
        //@ close subtree(alloc_id, node.as_ptr(), 0, _, _);
        //@ std::alloc::Allocator_to_own(_alloc);
        NodeRef { height: 0, node, _marker: PhantomData }
    }
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::Internal> {
    /// Creates a new internal (height > 0) `NodeRef`
    /*VF*/unsafe fn new_internal<A: AllocatorClone>(child: Root<K, V>, alloc: A) -> Self
    /*@
    req thread_token(?t) &*& Allocator(t, alloc, ?alloc_id) &*& [?q]lifetime_token(alloc_id.lft) &*&
        0 <= child.height &*& child.height < usize::MAX &*& subtree(alloc_id, child.node.as_ptr(), child.height, _, _);
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token(alloc_id.lft) &*& result.height == child.height + 1 &*&
        subtree(alloc_id, result.node.as_ptr(), result.height, Option::None, _);
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        let mut new_node = unsafe { InternalNode::new(alloc) };
        //@ let p = std::boxed::Box_separate_contents(&new_node);
        //@ open_points_to_at_lft(p, q);
        //@ open_points_to(p);
        //@ let edges = &(*p).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ assert edges[..12] |-> ?es;
        //@ array_focus(edges, 0);
        new_node.edges[0].write(child.node);
        //@ end_ref_mut_::<MaybeUninit<NonNull<LeafNode<K, V>>>>();
        //@ array_put(edges, 0, es);
        //@ nth_put(es, 0, MaybeUninit::new(child.node), 0);
        //@ close_points_to(p);
        //@ close_points_to_at_lft(p);
        //@ std::boxed::Box_unseparate_contents(&new_node);
        //@ let es1 = put(es, 0, MaybeUninit::new(child.node));
        //@ put_def(es, 0, MaybeUninit::new(child.node));
        //@ close orphans::<K, V>(alloc_id, child.height, 1, 1, tail(es1));
        //@ close orphans::<K, V>(alloc_id, child.height, 0, 1, es1);
        NodeRef::from_new_internal(new_node, NonZero::new(child.height + 1).unwrap())
    }

    /// Creates a new internal (height > 0) `NodeRef` from an existing internal node
    /*VF*/unsafe fn from_new_internal<A: AllocatorClone>(
        internal: Box<InternalNode<K, V>, A>,
        height: NonZero<usize>,
    ) -> Self
    /*@
    req thread_token(?t) &*& Box_in(t, internal, ?alloc_id, ?n) &*& LeafNode_wf(n.data) == true &*& [?q]lifetime_token(alloc_id.lft) &*&
        orphans::<K, V>(alloc_id, height.get() - 1, 0, n.data.len + 1, Array_elems(n.edges));
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token(alloc_id.lft) &*& result.height == height.get() &*&
        subtree(alloc_id, result.node.as_ptr(), result.height, n.data.parent, n.data.parent_idx);
    @*/
    {
        //@ std::num::NonZero_usize_limits(height);
        // The allocator must be dropped, not leaked.  See also `BTreeMap::alloc`.
        let (node, _alloc) = Box::into_non_null_with_allocator(internal);
        //@ let p = node.as_ptr();
        //@ std::ptr::NonNull_Sized_as_ptr(node);
        //@ open_points_to_at_lft(p, q/2);
        let mut this = NodeRef { height: height.into(), node: node.cast(), _marker: PhantomData };
        this.borrow_mut().correct_all_childrens_parent_links();
        //@ close_points_to_at_lft(p);
        //@ close subtree(alloc_id, p as *LeafNode<K, V>, height.get(), n.data.parent, n.data.parent_idx);
        //@ std::alloc::Allocator_to_own(_alloc);
        this
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Unpack a node reference that was packed as `NodeRef::parent`.
    /*VF*/unsafe fn from_internal(node: NonNull<InternalNode<K, V>>, height: usize) -> Self
    //@ req 0 < height;
    //@ ens result.height == height &*& result.node.as_ptr() == node.as_ptr() as *LeafNode<K, V>;
    {
        debug_assert!(height > 0);
        //@ std::ptr::NonNull_Sized_as_ptr(node);
        NodeRef { height, node: node.cast(), _marker: PhantomData }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Exposes the data of an internal node.
    ///
    /// Returns a raw ptr to avoid invalidating other references to this node.
    /*VF*/unsafe fn as_internal_ptr(this: &Self) -> *mut InternalNode<K, V>
    //@ req [?f](*this |-> ?r);
    //@ ens [f](*this |-> r) &*& result == r.node.as_ptr() as *InternalNode<K, V>;
    {
        // SAFETY: the static node type is `Internal`.
        //@ open_points_to(this);
        (this.node.as_ptr() as *mut InternalNode<K, V>)
        //@ close_points_to(this, f);
    }
}

impl<'a, K, V> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// Borrows exclusive access to the data of an internal node.
    /*VF*/unsafe fn as_internal_mut(&mut self) -> &mut InternalNode<K, V>
    //@ req *self |-> ?r &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> ?n;
    //@ ens *self |-> r &*& *result |-> n &*& ref_mut_end_token::<InternalNode<K, V>>(result, r.node.as_ptr() as *InternalNode<K, V>);
    {
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_readonly(self_ref, 1/2);
        let ptr = Self::as_internal_ptr(self);
        //@ end_ref_readonly(self_ref);
        // ignore-tidy-undocumented-unsafe
        unsafe { &mut *ptr }
    }
}

impl<BorrowType, K, V, Type> NodeRef<BorrowType, K, V, Type> {
    /// Finds the length of the node. This is the number of keys or values.
    /// The number of edges is `len() + 1`.
    /// Note that, despite being safe, calling this function can have the side effect
    /// of invalidating mutable references that unsafe code has created.
    pub(super) /*VF*/unsafe fn len(&self) -> usize
    //@ req [?fi]ref_initialized(self) &*& [?f](*self |-> ?r) &*& [?g](*r.node.as_ptr()).len |-> ?n;
    //@ ens [fi]ref_initialized(self) &*& [f](*self |-> r) &*& [g](*r.node.as_ptr()).len |-> n &*& result == n;
    {
        // SAFETY: We only access the `len` field here. If BorrowType is marker::ValMut,
        // there might be outstanding mutable references to values that we must not invalidate.
        unsafe { usize::from((*Self::as_leaf_ptr(/*VF*/&*self)).len) }
    }

    /// Returns the number of levels that the node and leaves are apart. Zero
    /// height means the node is a leaf itself. If you picture trees with the
    /// root on top, the number says at which elevation the node appears.
    /// If you picture trees with leaves on top, the number says how high
    /// the tree extends above the node.
    pub(super) /*VF*/unsafe fn height(&self) -> usize {
        self.height
    }

    /// Temporarily takes out another, immutable reference to the same node.
    pub(super) /*VF*/unsafe fn reborrow(&self) -> NodeRef<marker::Immut<'_>, K, V, Type> {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Exposes the leaf portion of any leaf or internal node.
    ///
    /// Returns a raw ptr to avoid invalidating other references to this node.
    /*VF*/unsafe fn as_leaf_ptr(this: &Self) -> *mut LeafNode<K, V>
    //@ req [?f](*this |-> ?r);
    //@ ens [f](*this |-> r) &*& result == r.node.as_ptr();
    {
        // The node must be valid for at least the LeafNode portion.
        // This is not a reference in the NodeRef type because we don't know if
        // it should be unique or shared.
        //@ open_points_to(this);
        this.node.as_ptr()
        //@ close_points_to(this, f);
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
    pub(super) /*VF*/unsafe fn ascend(
        /*@~mut@*/ self,
    ) -> Result<Handle<NodeRef<BorrowType, K, V, marker::Internal>, marker::Edge>, Self>
    /*@
    req [?f](*self.node.as_ptr()).parent |-> ?link &*& [?g](*self.node.as_ptr()).parent_idx |-> ?parent_idx &*&
        match link { Option::None => true, Option::Some(p) => parent_idx.inner() == some(?idx) &*& self.height < usize::MAX };
    @*/
    /*@
    ens [f](*self.node.as_ptr()).parent |-> link &*& [g](*self.node.as_ptr()).parent_idx |-> parent_idx &*&
        match link {
            Option::None => result == Result::Err(self),
            Option::Some(p) => result == Result::Ok(?edge) &*& edge.node.node.as_ptr() == p.as_ptr() as *LeafNode<K, V> &*&
                edge.node.height == self.height + 1 &*& parent_idx.inner() == some(edge.idx)
        };
    @*/
    {
        const {
            assert!(BorrowType::TRAVERSAL_PERMIT);
        }

        // We need to use raw pointers to nodes because, if BorrowType is marker::ValMut,
        // there might be outstanding mutable references to values that we must not invalidate.
        //@ let self_ref = precreate_ref(&self);
        //@ init_ref_readonly(self_ref, 1/2);
        let /*@~mut@*/ leaf_ptr: *const _ = Self::as_leaf_ptr(&self);
        //@ end_ref_readonly(self_ref);
        // ignore-tidy-undocumented-unsafe
        let parent_option = unsafe { (*leaf_ptr).parent };
        let parent_option_ref = parent_option.as_ref();
        //@ open_points_to(&self);
        //@ let height_ref = precreate_ref(&self.height);
        //@ init_ref_readonly(height_ref, 1/2);
        let height = &self.height;
        //@ let leaf_ref = precreate_ref(&leaf_ptr);
        //@ init_ref_readonly(leaf_ref, 1/2);
        let leaf = &leaf_ptr;
        let handle = match parent_option_ref {
            None => None,
            Some(parent) => {
                let handle = Self::ascend__VeriFast_closure(&*height, &*leaf, &*parent);
                //@ std::option::Option_as_ref_end(&parent_option);
                Some(handle)
            }
        };
        //@ end_ref_readonly(height_ref);
        //@ end_ref_readonly(leaf_ref);
        //@ close_points_to(&self);
        handle.ok_or(self)
        //@ close_points_to(&self);
    }

    // VF: the closure in `ascend`, as a function. It gets what the closure captures, then the closure's parameter.
    unsafe fn ascend__VeriFast_closure(
        height: &usize,
        leaf_ptr: &*const LeafNode<K, V>,
        parent: &NonNull<InternalNode<K, V>>,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::Internal>, marker::Edge>
    /*@
    req [?a](*height |-> ?h) &*& [?b](*leaf_ptr |-> ?leaf) &*& [?c](*parent |-> ?p) &*& h < usize::MAX &*&
        [?g](*leaf).parent_idx |-> ?parent_idx &*& parent_idx.inner() == some(?idx);
    @*/
    /*@
    ens [a](*height |-> h) &*& [b](*leaf_ptr |-> leaf) &*& [c](*parent |-> p) &*& [g](*leaf).parent_idx |-> parent_idx &*&
        result.node.node.as_ptr() == p.as_ptr() as *LeafNode<K, V> &*& result.node.height == h + 1 &*& result.idx == idx;
    @*/
    {
        Handle {
            node: NodeRef::from_internal(*parent, *height + 1),
            // ignore-tidy-undocumented-unsafe
            idx: unsafe { usize::from((**leaf_ptr).parent_idx.assume_init()) },
            _marker: PhantomData,
        }
    }

    pub(super) /*VF*/unsafe fn first_edge(self) -> Handle<Self, marker::Edge>
    //@ req [?g](*self.node.as_ptr()).len |-> ?n;
    //@ ens [g](*self.node.as_ptr()).len |-> n &*& result.node == self &*& result.idx == 0;
    {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self, 0) }
    }

    pub(super) /*VF*/unsafe fn last_edge(/*@~mut@*/ self) -> Handle<Self, marker::Edge>
    //@ req [?g](*self.node.as_ptr()).len |-> ?n;
    //@ ens [g](*self.node.as_ptr()).len |-> n &*& result.node == self &*& result.idx == n;
    {
        //@ let tracked_ref = precreate_ref(&self);
        //@ init_ref_readonly(tracked_ref, 1/2);
        let len = self.len();
        //@ end_ref_readonly(tracked_ref);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Handle::new_edge(self, len)
            //@ close_points_to(&self);
        }
    }

    /// Note that `self` must be nonempty.
    pub(super) /*VF*/unsafe fn first_kv(/*@~mut@*/ self) -> Handle<Self, marker::KV>
    //@ req [?g](*self.node.as_ptr()).len |-> ?n;
    //@ ens [g](*self.node.as_ptr()).len |-> n &*& result.node == self &*& result.idx == 0 &*& 0 < n;
    {
        //@ let tracked_ref = precreate_ref(&self);
        //@ init_ref_readonly(tracked_ref, 1/2);
        let len = self.len();
        //@ end_ref_readonly(tracked_ref);
        assert!(len > 0);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Handle::new_kv(self, 0)
            //@ close_points_to(&self);
        }
    }

    /// Note that `self` must be nonempty.
    pub(super) /*VF*/unsafe fn last_kv(/*@~mut@*/ self) -> Handle<Self, marker::KV>
    //@ req [?g](*self.node.as_ptr()).len |-> ?n;
    //@ ens [g](*self.node.as_ptr()).len |-> n &*& result.node == self &*& result.idx == n - 1 &*& 0 < n;
    {
        //@ let tracked_ref = precreate_ref(&self);
        //@ init_ref_readonly(tracked_ref, 1/2);
        let len = self.len();
        //@ end_ref_readonly(tracked_ref);
        assert!(len > 0);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Handle::new_kv(self, len - 1)
            //@ close_points_to(&self);
        }
    }
}

impl<BorrowType, K, V, Type> NodeRef<BorrowType, K, V, Type> {
    /// Could be a public implementation of PartialEq, but only used in this module.
    /*VF*/unsafe fn eq(&self, other: &Self) -> bool {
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
    /*VF*/unsafe fn into_leaf(/*@~mut@*/ self) -> &'a LeafNode<K, V>





    {
        //@ let tracked_ref = precreate_ref(&self);
        //@ init_ref_readonly(tracked_ref, 1/2);
        let ptr = Self::as_leaf_ptr(&self);
        //@ end_ref_readonly(tracked_ref);
        //@ let leaf_ref = precreate_ref(ptr);
        //@ init_ref_readonly(leaf_ref, 1/2);
        // SAFETY: there can be no mutable references into this tree borrowed as `Immut`.
        unsafe { &*ptr }
    }

    /// Borrows a view into the keys stored in the node.
    pub(super) /*VF*/unsafe fn keys(&self) -> &[K]






    {
        //@ points_to_limits(r.node.as_ptr());
        //@ open_points_to(self);
        let leaf = self.into_leaf();
        //@ close_points_to(self, q);
        //@ LeafNode_limits(leaf);
        //@ open_points_to(leaf);
        //@ array_to_Array(&(*leaf).keys);
        //@ let keys = precreate_ref(&(*leaf).keys);
        //@ init_ref_readonly(keys, 1/2);
        //@ Array_to_array(keys);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let inited = leaf.keys.get_unchecked(..usize::from(leaf.len)); // VF: split here
            //@ array_split(keys as *MaybeUninit<K>, n.len);
            //@ inited_forall(Array_elems(n.keys), n.len);
            inited.assume_init_ref()
            //@ array_join(keys as *MaybeUninit<K>);
            //@ array_to_Array(keys);
            //@ close keys_ref::<K, V>(leaf, keys, f/2, n);
        }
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
                let len = /*VF*/unsafe { self.node.len() };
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
    unsafe fn reborrow_mut(&mut self) -> NodeRef<marker::Mut<'_>, K, V, Type>
    //@ req *self |-> ?r;
    //@ ens *self |-> r &*& result.height == r.height &*& result.node == r.node;
    {
        //@ open_points_to(self);
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
        //@ close_points_to(self);
    }

    /// Borrows exclusive access to the leaf portion of a leaf or internal node.
    /*VF*/unsafe fn as_leaf_mut(&mut self) -> &mut LeafNode<K, V>
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?n;
    //@ ens *self |-> r &*& *result |-> n &*& ref_mut_end_token::<LeafNode<K, V>>(result, r.node.as_ptr());
    {
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_readonly(self_ref, 1/2);
        let ptr = Self::as_leaf_ptr(self);
        //@ end_ref_readonly(self_ref);
        // SAFETY: we have exclusive access to the entire node.
        unsafe { &mut *ptr }
    }

    /// Offers exclusive access to the leaf portion of a leaf or internal node.
    /*VF*/unsafe fn into_leaf_mut(mut self) -> &'a mut LeafNode<K, V>
    //@ req *self.node.as_ptr() |-> ?n;
    //@ ens *result |-> n &*& ref_mut_end_token::<LeafNode<K, V>>(result, self.node.as_ptr());
    {
        //@ let self_ref = precreate_ref(&self);
        //@ init_ref_readonly(self_ref, 1/2);
        let ptr = Self::as_leaf_ptr(&mut self);
        //@ end_ref_readonly(self_ref);
        // SAFETY: we have exclusive access to the entire node.
        unsafe { &mut *ptr }
    }

    /// Returns a dormant copy of this node with its lifetime erased which can
    /// be reawakened later.
    pub(super) /*VF*/unsafe fn dormant(&self) -> NodeRef<marker::DormantMut, K, V, Type> {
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
    /*VF*/unsafe fn as_leaf_dying(&mut self) -> &mut LeafNode<K, V>
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?n;
    //@ ens *self |-> r &*& *result |-> n &*& ref_mut_end_token::<LeafNode<K, V>>(result, r.node.as_ptr());
    {
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_readonly(self_ref, 1/2);
        let ptr = Self::as_leaf_ptr(self);
        //@ end_ref_readonly(self_ref);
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
        //@ LeafNode_limits(r.node.as_ptr());
        // SAFETY: the caller will not be able to call further methods on self
        // until the key slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        unsafe {
            let leaf = self.as_leaf_mut(); // VF: split, to open the node
            //@ let p = r.node.as_ptr();
            //@ open_points_to(p);
            //@ array_valid(&(*p).keys as *MaybeUninit<K>);
            leaf.keys.as_mut_slice().get_unchecked_mut(index)
            //@ close_points_to(p);
        }
    }

    /*@
    // As leaf_no_vals below, for the keys: the node without its keys, which are behind a second new reference, `ks`.
    pred leaf_no_keys<K, V>(lf: *LeafNode<K, V>, ks: *[MaybeUninit<K>; 11], node: *LeafNode<K, V>, n: LeafNode<K, V>) =
        ref_mut_end_token::<LeafNode<K, V>>(lf, node) &*& ref_mut_end_token::<[MaybeUninit<K>; 11]>(ks, &(*lf).keys) &*&
        (*lf).parent |-> n.parent &*& (*lf).parent_idx |-> n.parent_idx &*& (*lf).len |-> n.len &*& struct_LeafNode_padding(lf) &*&
        (&(*lf).vals as *MaybeUninit<V>)[..11] |-> Array_elems(n.vals);
    @*/

    // VF: a copy of `key_area_mut` with `I` = `usize`. The refinement checker checks it against the original.
    unsafe fn key_area_mut__VeriFast_specialized_usize(&mut self, index: usize) -> &mut MaybeUninit<K>
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?n &*& 0 <= index &*& index < 11;
    /*@
    ens *self |-> r &*& leaf_no_keys::<K, V>(_, ?ks, r.node.as_ptr(), n) &*&
        (ks as *MaybeUninit<K>)[..index] |-> take(index, Array_elems(n.keys)) &*& (ks as *MaybeUninit<K>)[index + 1..11] |-> drop(index + 1, Array_elems(n.keys)) &*&
        ref_mut_end_token::<MaybeUninit<K>>(result, ks as *MaybeUninit<K> + index) &*& *result |-> nth(index, Array_elems(n.keys));
    @*/
    {
        unsafe {
            let leaf = self.as_leaf_mut();
            //@ let lf = leaf as *LeafNode<K, V>;
            //@ LeafNode_limits(lf);
            //@ open_points_to(lf);
            //@ array_to_Array(&(*lf).keys);
            let slice: &mut [MaybeUninit<K>] = &mut leaf.keys;
            //@ assert ref_mut_end_token::<[MaybeUninit<K>; 11]>(?ks, &(*lf).keys);
            //@ Array_to_array(ks);
            //@ array_valid(ks as *MaybeUninit<K>);
            let res = slice.get_unchecked_mut(index);
            //@ array_focus(ks as *MaybeUninit<K>, index);
            //@ close leaf_no_keys::<K, V>(lf, ks, r.node.as_ptr(), n);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, Type>>();
            res
        }
    }

    // VF: a copy of `key_area_mut` with `I` = `RangeTo<usize>`. It lends the whole array; the result is the part of it that `index` names.
    unsafe fn key_area_mut__VeriFast_specialized_RangeTo(&mut self, index: std::ops::RangeTo<usize>) -> &mut [MaybeUninit<K>]
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?n &*& 0 <= index.end &*& index.end <= 11;
    /*@
    ens *self |-> r &*& leaf_no_keys::<K, V>(_, ?a, r.node.as_ptr(), n) &*&
        length(Array_elems(n.keys)) == 11 &*& result.len() == index.end &*&
        (a as *MaybeUninit<K>)[..0] |-> take(0, Array_elems(n.keys)) &*&
        (result as *MaybeUninit<K>)[..index.end] |-> take(index.end, drop(0, Array_elems(n.keys))) &*&
        (a as *MaybeUninit<K> + index.end)[..11 - index.end] |-> drop(index.end, Array_elems(n.keys)) &*&
        slice_mut_ends::<MaybeUninit<K>>(result as *MaybeUninit<K>, a as *MaybeUninit<K> + 0, index.end) &*&
        part_valid::<MaybeUninit<K>>(result as *MaybeUninit<K>, index.end);
    @*/
    {
        unsafe {
            let leaf = self.as_leaf_mut();
            //@ let lf = leaf as *LeafNode<K, V>;
            //@ LeafNode_limits(lf);
            //@ open_points_to(lf);
            //@ array_to_Array(&(*lf).keys);
            let slice: &mut [MaybeUninit<K>] = &mut leaf.keys;
            //@ assert ref_mut_end_token::<[MaybeUninit<K>; 11]>(?a, &(*lf).keys);
            //@ Array_to_array(a);
            //@ array_valid(a as *MaybeUninit<K>);
            //@ let start = 0;
            //@ let cnt = index.end;
            //@ make_part_valid(a as *MaybeUninit<K>, start, cnt);
            let res = slice.get_unchecked_mut(index);
            //@ open part_valid::<MaybeUninit<K>>(a as *MaybeUninit<K> + start, cnt);
            //@ close part_valid::<MaybeUninit<K>>(res as *MaybeUninit<K>, cnt);
            //@ close array::<MaybeUninit<K>>(a as *MaybeUninit<K>, 0, nil);
            //@ close leaf_no_keys::<K, V>(lf, a, r.node.as_ptr(), n);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, Type>>();
            res
        }
    }

    // VF: a copy of `key_area_mut` with `I` = `Range<usize>`. It lends the whole array; the result is the part of it that `index` names.
    unsafe fn key_area_mut__VeriFast_specialized_Range(&mut self, index: std::ops::Range<usize>) -> &mut [MaybeUninit<K>]
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?n &*& 0 <= index.start &*& index.start <= index.end &*& index.end <= 11;
    /*@
    ens *self |-> r &*& leaf_no_keys::<K, V>(_, ?a, r.node.as_ptr(), n) &*&
        length(Array_elems(n.keys)) == 11 &*& result.len() == index.end - index.start &*&
        (a as *MaybeUninit<K>)[..index.start] |-> take(index.start, Array_elems(n.keys)) &*&
        (result as *MaybeUninit<K>)[..index.end - index.start] |-> take(index.end - index.start, drop(index.start, Array_elems(n.keys))) &*&
        (a as *MaybeUninit<K> + index.end)[..11 - index.end] |-> drop(index.end, Array_elems(n.keys)) &*&
        slice_mut_ends::<MaybeUninit<K>>(result as *MaybeUninit<K>, a as *MaybeUninit<K> + index.start, index.end - index.start) &*&
        part_valid::<MaybeUninit<K>>(result as *MaybeUninit<K>, index.end - index.start);
    @*/
    {
        unsafe {
            let leaf = self.as_leaf_mut();
            //@ let lf = leaf as *LeafNode<K, V>;
            //@ LeafNode_limits(lf);
            //@ open_points_to(lf);
            //@ array_to_Array(&(*lf).keys);
            let slice: &mut [MaybeUninit<K>] = &mut leaf.keys;
            //@ assert ref_mut_end_token::<[MaybeUninit<K>; 11]>(?a, &(*lf).keys);
            //@ Array_to_array(a);
            //@ array_valid(a as *MaybeUninit<K>);
            //@ let start = index.start;
            //@ let cnt = index.end - index.start;
            //@ make_part_valid(a as *MaybeUninit<K>, start, cnt);
            let res = slice.get_unchecked_mut(index);
            //@ open part_valid::<MaybeUninit<K>>(a as *MaybeUninit<K> + start, cnt);
            //@ close part_valid::<MaybeUninit<K>>(res as *MaybeUninit<K>, cnt);
            //@ close leaf_no_keys::<K, V>(lf, a, r.node.as_ptr(), n);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, Type>>();
            res
        }
    }

    // VF: a copy of `val_area_mut` with `I` = `RangeTo<usize>`. It lends the whole array; the result is the part of it that `index` names.
    unsafe fn val_area_mut__VeriFast_specialized_RangeTo(&mut self, index: std::ops::RangeTo<usize>) -> &mut [MaybeUninit<V>]
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?n &*& 0 <= index.end &*& index.end <= 11;
    /*@
    ens *self |-> r &*& leaf_no_vals::<K, V>(_, ?a, r.node.as_ptr(), n) &*&
        length(Array_elems(n.vals)) == 11 &*& result.len() == index.end &*&
        (a as *MaybeUninit<V>)[..0] |-> take(0, Array_elems(n.vals)) &*&
        (result as *MaybeUninit<V>)[..index.end] |-> take(index.end, drop(0, Array_elems(n.vals))) &*&
        (a as *MaybeUninit<V> + index.end)[..11 - index.end] |-> drop(index.end, Array_elems(n.vals)) &*&
        slice_mut_ends::<MaybeUninit<V>>(result as *MaybeUninit<V>, a as *MaybeUninit<V> + 0, index.end) &*&
        part_valid::<MaybeUninit<V>>(result as *MaybeUninit<V>, index.end);
    @*/
    {
        unsafe {
            let leaf = self.as_leaf_mut();
            //@ let lf = leaf as *LeafNode<K, V>;
            //@ LeafNode_limits(lf);
            //@ open_points_to(lf);
            //@ array_to_Array(&(*lf).vals);
            let slice: &mut [MaybeUninit<V>] = &mut leaf.vals;
            //@ assert ref_mut_end_token::<[MaybeUninit<V>; 11]>(?a, &(*lf).vals);
            //@ Array_to_array(a);
            //@ array_valid(a as *MaybeUninit<V>);
            //@ let start = 0;
            //@ let cnt = index.end;
            //@ make_part_valid(a as *MaybeUninit<V>, start, cnt);
            let res = slice.get_unchecked_mut(index);
            //@ open part_valid::<MaybeUninit<V>>(a as *MaybeUninit<V> + start, cnt);
            //@ close part_valid::<MaybeUninit<V>>(res as *MaybeUninit<V>, cnt);
            //@ close array::<MaybeUninit<V>>(a as *MaybeUninit<V>, 0, nil);
            //@ close leaf_no_vals::<K, V>(lf, a, r.node.as_ptr(), n);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, Type>>();
            res
        }
    }

    // VF: a copy of `val_area_mut` with `I` = `Range<usize>`. It lends the whole array; the result is the part of it that `index` names.
    unsafe fn val_area_mut__VeriFast_specialized_Range(&mut self, index: std::ops::Range<usize>) -> &mut [MaybeUninit<V>]
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?n &*& 0 <= index.start &*& index.start <= index.end &*& index.end <= 11;
    /*@
    ens *self |-> r &*& leaf_no_vals::<K, V>(_, ?a, r.node.as_ptr(), n) &*&
        length(Array_elems(n.vals)) == 11 &*& result.len() == index.end - index.start &*&
        (a as *MaybeUninit<V>)[..index.start] |-> take(index.start, Array_elems(n.vals)) &*&
        (result as *MaybeUninit<V>)[..index.end - index.start] |-> take(index.end - index.start, drop(index.start, Array_elems(n.vals))) &*&
        (a as *MaybeUninit<V> + index.end)[..11 - index.end] |-> drop(index.end, Array_elems(n.vals)) &*&
        slice_mut_ends::<MaybeUninit<V>>(result as *MaybeUninit<V>, a as *MaybeUninit<V> + index.start, index.end - index.start) &*&
        part_valid::<MaybeUninit<V>>(result as *MaybeUninit<V>, index.end - index.start);
    @*/
    {
        unsafe {
            let leaf = self.as_leaf_mut();
            //@ let lf = leaf as *LeafNode<K, V>;
            //@ LeafNode_limits(lf);
            //@ open_points_to(lf);
            //@ array_to_Array(&(*lf).vals);
            let slice: &mut [MaybeUninit<V>] = &mut leaf.vals;
            //@ assert ref_mut_end_token::<[MaybeUninit<V>; 11]>(?a, &(*lf).vals);
            //@ Array_to_array(a);
            //@ array_valid(a as *MaybeUninit<V>);
            //@ let start = index.start;
            //@ let cnt = index.end - index.start;
            //@ make_part_valid(a as *MaybeUninit<V>, start, cnt);
            let res = slice.get_unchecked_mut(index);
            //@ open part_valid::<MaybeUninit<V>>(a as *MaybeUninit<V> + start, cnt);
            //@ close part_valid::<MaybeUninit<V>>(res as *MaybeUninit<V>, cnt);
            //@ close leaf_no_vals::<K, V>(lf, a, r.node.as_ptr(), n);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, Type>>();
            res
        }
    }

    /// Borrows exclusive access to an element or slice of the node's value storage area.
    ///
    /// # Safety
    /// `index` is in bounds of 0..CAPACITY
    unsafe fn val_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output
    where
        I: SliceIndex<[MaybeUninit<V>], Output = Output>,





    {
        //@ LeafNode_limits(r.node.as_ptr());
        // SAFETY: the caller will not be able to call further methods on self
        // until the value slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        unsafe {
            let leaf = self.as_leaf_mut(); // VF: split, to open the node
            //@ let p = r.node.as_ptr();
            //@ open_points_to(p);
            //@ array_valid(&(*p).vals as *MaybeUninit<V>);
            leaf.vals.as_mut_slice().get_unchecked_mut(index)
            //@ close_points_to(p);
        }
    }

    // VF: a copy of `val_area_mut` with `I` = `usize`. The refinement checker checks it against the original.
    unsafe fn val_area_mut__VeriFast_specialized_usize(&mut self, index: usize) -> &mut MaybeUninit<V>
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?n &*& 0 <= index &*& index < 11;
    /*@
    ens *self |-> r &*& leaf_no_vals::<K, V>(_, ?vs, r.node.as_ptr(), n) &*&
        (vs as *MaybeUninit<V>)[..index] |-> take(index, Array_elems(n.vals)) &*& (vs as *MaybeUninit<V>)[index + 1..11] |-> drop(index + 1, Array_elems(n.vals)) &*&
        ref_mut_end_token::<MaybeUninit<V>>(result, vs as *MaybeUninit<V> + index) &*& *result |-> nth(index, Array_elems(n.vals));
    @*/
    {
        unsafe {
            let leaf = self.as_leaf_mut();
            //@ let lf = leaf as *LeafNode<K, V>;
            //@ LeafNode_limits(lf);
            //@ open_points_to(lf);
            //@ array_to_Array(&(*lf).vals);
            let slice: &mut [MaybeUninit<V>] = &mut leaf.vals;
            //@ assert ref_mut_end_token::<[MaybeUninit<V>; 11]>(?vs, &(*lf).vals);
            //@ Array_to_array(vs);
            //@ array_valid(vs as *MaybeUninit<V>);
            let res = slice.get_unchecked_mut(index);
            //@ array_focus(vs as *MaybeUninit<V>, index);
            //@ close leaf_no_vals::<K, V>(lf, vs, r.node.as_ptr(), n);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, Type>>();
            res
        }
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
        //@ InternalNode_limits(r.node.as_ptr() as *InternalNode<K, V>);
        // SAFETY: the caller will not be able to call further methods on self
        // until the edge slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        unsafe {
            let node = self.as_internal_mut(); // VF: split, to open the node
            //@ let p = r.node.as_ptr() as *InternalNode<K, V>;
            //@ open_points_to(p);
            //@ array_valid(&(*p).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>);
            node.edges.as_mut_slice().get_unchecked_mut(index)
            //@ close_points_to(p);
        }
    }

    // VF: a copy of `edge_area_mut` with `I` = `usize`. The refinement checker checks it against the original.
    unsafe fn edge_area_mut__VeriFast_specialized_usize(&mut self, index: usize) -> &mut MaybeUninit<BoxedNode<K, V>>
    //@ req *self |-> ?r &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> ?n &*& 0 <= index &*& index < 12;
    /*@
    ens *self |-> r &*& internal_no_edges::<K, V>(_, ?es, r.node.as_ptr() as *InternalNode<K, V>, n) &*& length(Array_elems(n.edges)) == 12 &*&
        (es as *MaybeUninit<NonNull<LeafNode<K, V>>>)[..index] |-> take(index, Array_elems(n.edges)) &*&
        (es as *MaybeUninit<NonNull<LeafNode<K, V>>>)[index + 1..12] |-> drop(index + 1, Array_elems(n.edges)) &*&
        ref_mut_end_token::<MaybeUninit<NonNull<LeafNode<K, V>>>>(result, es as *MaybeUninit<NonNull<LeafNode<K, V>>> + index) &*&
        *result |-> nth(index, Array_elems(n.edges));
    @*/
    {
        unsafe {
            let node = self.as_internal_mut();
            //@ let inode = node as *InternalNode<K, V>;
            //@ InternalNode_limits(inode);
            //@ open_points_to(inode);
            //@ close_points_to(&(*inode).data);
            //@ array_to_Array(&(*inode).edges);
            let slice: &mut [MaybeUninit<BoxedNode<K, V>>] = &mut node.edges;
            //@ assert ref_mut_end_token::<[MaybeUninit<NonNull<LeafNode<K, V>>>; 12]>(?es, &(*inode).edges);
            //@ Array_to_array(es);
            //@ array_valid(es as *MaybeUninit<NonNull<LeafNode<K, V>>>);
            let res = slice.get_unchecked_mut(index);
            //@ array_focus(es as *MaybeUninit<NonNull<LeafNode<K, V>>>, index);
            //@ close internal_no_edges::<K, V>(inode, es, r.node.as_ptr() as *InternalNode<K, V>, n);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
            res
        }
    }

    // VF: a copy of `edge_area_mut` with `I` = `RangeTo<usize>`. It lends the whole array; the result is the part of it that `index` names.
    unsafe fn edge_area_mut__VeriFast_specialized_RangeTo(&mut self, index: std::ops::RangeTo<usize>) -> &mut [MaybeUninit<BoxedNode<K, V>>]
    //@ req *self |-> ?r &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> ?n &*& 0 <= index.end &*& index.end <= 12;
    /*@
    ens *self |-> r &*& internal_no_edges::<K, V>(_, ?a, r.node.as_ptr() as *InternalNode<K, V>, n) &*&
        length(Array_elems(n.edges)) == 12 &*& result.len() == index.end &*&
        (a as *MaybeUninit<NonNull<LeafNode<K, V>>>)[..0] |-> take(0, Array_elems(n.edges)) &*&
        (result as *MaybeUninit<NonNull<LeafNode<K, V>>>)[..index.end] |-> take(index.end, drop(0, Array_elems(n.edges))) &*&
        (a as *MaybeUninit<NonNull<LeafNode<K, V>>> + index.end)[..12 - index.end] |-> drop(index.end, Array_elems(n.edges)) &*&
        slice_mut_ends::<MaybeUninit<NonNull<LeafNode<K, V>>>>(result as *MaybeUninit<NonNull<LeafNode<K, V>>>, a as *MaybeUninit<NonNull<LeafNode<K, V>>> + 0, index.end) &*&
        part_valid::<MaybeUninit<NonNull<LeafNode<K, V>>>>(result as *MaybeUninit<NonNull<LeafNode<K, V>>>, index.end);
    @*/
    {
        unsafe {
            let node = self.as_internal_mut();
            //@ let inode = node as *InternalNode<K, V>;
            //@ InternalNode_limits(inode);
            //@ open_points_to(inode);
            //@ close_points_to(&(*inode).data);
            //@ array_to_Array(&(*inode).edges);
            let slice: &mut [MaybeUninit<BoxedNode<K, V>>] = &mut node.edges;
            //@ assert ref_mut_end_token::<[MaybeUninit<NonNull<LeafNode<K, V>>>; 12]>(?a, &(*inode).edges);
            //@ Array_to_array(a);
            //@ array_valid(a as *MaybeUninit<NonNull<LeafNode<K, V>>>);
            //@ let start = 0;
            //@ let cnt = index.end;
            //@ make_part_valid(a as *MaybeUninit<NonNull<LeafNode<K, V>>>, start, cnt);
            let res = slice.get_unchecked_mut(index);
            //@ open part_valid::<MaybeUninit<NonNull<LeafNode<K, V>>>>(a as *MaybeUninit<NonNull<LeafNode<K, V>>> + start, cnt);
            //@ close part_valid::<MaybeUninit<NonNull<LeafNode<K, V>>>>(res as *MaybeUninit<NonNull<LeafNode<K, V>>>, cnt);
            //@ close array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(a as *MaybeUninit<NonNull<LeafNode<K, V>>>, 0, nil);
            //@ close internal_no_edges::<K, V>(inode, a, r.node.as_ptr() as *InternalNode<K, V>, n);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
            res
        }
    }

    // VF: a copy of `edge_area_mut` with `I` = `Range<usize>`. It lends the whole array; the result is the part of it that `index` names.
    unsafe fn edge_area_mut__VeriFast_specialized_Range(&mut self, index: std::ops::Range<usize>) -> &mut [MaybeUninit<BoxedNode<K, V>>]
    //@ req *self |-> ?r &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> ?n &*& 0 <= index.start &*& index.start <= index.end &*& index.end <= 12;
    /*@
    ens *self |-> r &*& internal_no_edges::<K, V>(_, ?a, r.node.as_ptr() as *InternalNode<K, V>, n) &*&
        length(Array_elems(n.edges)) == 12 &*& result.len() == index.end - index.start &*&
        (a as *MaybeUninit<NonNull<LeafNode<K, V>>>)[..index.start] |-> take(index.start, Array_elems(n.edges)) &*&
        (result as *MaybeUninit<NonNull<LeafNode<K, V>>>)[..index.end - index.start] |-> take(index.end - index.start, drop(index.start, Array_elems(n.edges))) &*&
        (a as *MaybeUninit<NonNull<LeafNode<K, V>>> + index.end)[..12 - index.end] |-> drop(index.end, Array_elems(n.edges)) &*&
        slice_mut_ends::<MaybeUninit<NonNull<LeafNode<K, V>>>>(result as *MaybeUninit<NonNull<LeafNode<K, V>>>, a as *MaybeUninit<NonNull<LeafNode<K, V>>> + index.start, index.end - index.start) &*&
        part_valid::<MaybeUninit<NonNull<LeafNode<K, V>>>>(result as *MaybeUninit<NonNull<LeafNode<K, V>>>, index.end - index.start);
    @*/
    {
        unsafe {
            let node = self.as_internal_mut();
            //@ let inode = node as *InternalNode<K, V>;
            //@ InternalNode_limits(inode);
            //@ open_points_to(inode);
            //@ close_points_to(&(*inode).data);
            //@ array_to_Array(&(*inode).edges);
            let slice: &mut [MaybeUninit<BoxedNode<K, V>>] = &mut node.edges;
            //@ assert ref_mut_end_token::<[MaybeUninit<NonNull<LeafNode<K, V>>>; 12]>(?a, &(*inode).edges);
            //@ Array_to_array(a);
            //@ array_valid(a as *MaybeUninit<NonNull<LeafNode<K, V>>>);
            //@ let start = index.start;
            //@ let cnt = index.end - index.start;
            //@ make_part_valid(a as *MaybeUninit<NonNull<LeafNode<K, V>>>, start, cnt);
            let res = slice.get_unchecked_mut(index);
            //@ open part_valid::<MaybeUninit<NonNull<LeafNode<K, V>>>>(a as *MaybeUninit<NonNull<LeafNode<K, V>>> + start, cnt);
            //@ close part_valid::<MaybeUninit<NonNull<LeafNode<K, V>>>>(res as *MaybeUninit<NonNull<LeafNode<K, V>>>, cnt);
            //@ close internal_no_edges::<K, V>(inode, a, r.node.as_ptr() as *InternalNode<K, V>, n);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
            res
        }
    }
}

/*@
// A node `node`, seen through the new reference `lf`, without its values. The values are behind a second new reference, `vs`, to the array.
// To get the node back, the references have to be ended, the newest one first.
pred leaf_no_vals<K, V>(lf: *LeafNode<K, V>, vs: *[MaybeUninit<V>; 11], node: *LeafNode<K, V>, n: LeafNode<K, V>) =
    ref_mut_end_token::<LeafNode<K, V>>(lf, node) &*& ref_mut_end_token::<[MaybeUninit<V>; 11]>(vs, &(*lf).vals) &*&
    (*lf).parent |-> n.parent &*& (*lf).parent_idx |-> n.parent_idx &*& (*lf).len |-> n.len &*& struct_LeafNode_padding(lf) &*&
    (&(*lf).keys as *MaybeUninit<K>)[..11] |-> Array_elems(n.keys);

// The same without its keys and its values.
pred leaf_no_kv<K, V>(lf: *LeafNode<K, V>, ks: *[MaybeUninit<K>; 11], vs: *[MaybeUninit<V>; 11], node: *LeafNode<K, V>, n: LeafNode<K, V>) =
    ref_mut_end_token::<LeafNode<K, V>>(lf, node) &*&
    ref_mut_end_token::<[MaybeUninit<K>; 11]>(ks, &(*lf).keys) &*& ref_mut_end_token::<[MaybeUninit<V>; 11]>(vs, &(*lf).vals) &*&
    (*lf).parent |-> n.parent &*& (*lf).parent_idx |-> n.parent_idx &*& (*lf).len |-> n.len &*& struct_LeafNode_padding(lf);

// Element `i` of an array of 11 is lent out through `e`, a new reference to the element. The rest of the array is here.
pred elem_lent<T>(a: *MaybeUninit<T>, i: usize, vs: list<MaybeUninit<T>>, e: *MaybeUninit<T>) =
    a[..i] |-> take(i, vs) &*& a[i + 1..11] |-> drop(i + 1, vs) &*& ref_mut_end_token::<MaybeUninit<T>>(e, a + i);

// The token of a reference that stays in use, put aside so that `end_ref_mut_` finds the one of the newest reference.
pred ref_kept<T>(p: *T, x: *T) = ref_mut_end_token::<T>(p, x);

// The node without its length, which is behind a second new reference, `len`.
pred leaf_no_len<K, V>(lf: *LeafNode<K, V>, len: *u16, node: *LeafNode<K, V>, n: LeafNode<K, V>) =
    ref_mut_end_token::<LeafNode<K, V>>(lf, node) &*& ref_mut_end_token::<u16>(len, &(*lf).len) &*&
    (*lf).parent |-> n.parent &*& (*lf).parent_idx |-> n.parent_idx &*& struct_LeafNode_padding(lf) &*&
    (&(*lf).keys as *MaybeUninit<K>)[..11] |-> Array_elems(n.keys) &*& (&(*lf).vals as *MaybeUninit<V>)[..11] |-> Array_elems(n.vals);

// An internal node without its edges, which are behind a second new reference, `es`.
pred internal_no_edges<K, V>(inode: *InternalNode<K, V>, es: *[MaybeUninit<NonNull<LeafNode<K, V>>>; 12], node: *InternalNode<K, V>, n: InternalNode<K, V>) =
    ref_mut_end_token::<InternalNode<K, V>>(inode, node) &*& ref_mut_end_token::<[MaybeUninit<NonNull<LeafNode<K, V>>>; 12]>(es, &(*inode).edges) &*&
    (*inode).data |-> n.data &*& struct_InternalNode_padding(inode);

// As elem_lent, for the 12 edges.
pred edge_lent<K, V>(a: *MaybeUninit<NonNull<LeafNode<K, V>>>, i: usize, vs: list<MaybeUninit<NonNull<LeafNode<K, V>>>>, e: *MaybeUninit<NonNull<LeafNode<K, V>>>) =
    a[..i] |-> take(i, vs) &*& a[i + 1..12] |-> drop(i + 1, vs) &*& ref_mut_end_token::<MaybeUninit<NonNull<LeafNode<K, V>>>>(e, a + i);

// The references end, the newest one first, and the node is there again with what was written.
lem end_len_mut<K, V>(len: *u16)
    req leaf_no_len::<K, V>(?lf, ?l, ?node, ?n) &*& ref_mut_end_token::<u16>(len, l) &*& *len |-> ?x;
    ens *node |-> ?n1 &*& n1.len == x &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx &*&
        Array_elems(n1.keys) == Array_elems(n.keys) &*& Array_elems(n1.vals) == Array_elems(n.vals) &*&
        length(Array_elems(n.keys)) == 11 &*& length(Array_elems(n.vals)) == 11;
{
    end_ref_mut(len);
    open leaf_no_len::<K, V>(lf, l, node, n);
    end_ref_mut(l);
    close_points_to(lf);
    end_ref_mut(lf);
}

lem end_key_area_mut<K, V>(e: *MaybeUninit<K>, i: usize)
    req leaf_no_keys::<K, V>(?lf, ?ks, ?node, ?n) &*& elem_lent::<K>(ks as *MaybeUninit<K>, i, Array_elems(n.keys), e) &*& *e |-> ?v &*&
        0 <= i &*& i < 11 &*& length(Array_elems(n.keys)) == 11;
    ens *node |-> ?n1 &*& n1.len == n.len &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx &*&
        Array_elems(n1.keys) == put(Array_elems(n.keys), i, v) &*& Array_elems(n1.vals) == Array_elems(n.vals);
{
    open leaf_no_keys::<K, V>(lf, ks, node, n);
    open elem_lent::<K>(ks as *MaybeUninit<K>, i, Array_elems(n.keys), e);
    end_ref_mut(e);
    array_put(ks as *MaybeUninit<K>, i, Array_elems(n.keys));
    array_to_Array(ks);
    end_ref_mut(ks);
    Array_to_array(&(*lf).keys);
    close_points_to(lf);
    end_ref_mut(lf);
}

lem end_val_area_mut<K, V>(e: *MaybeUninit<V>, i: usize)
    req leaf_no_vals::<K, V>(?lf, ?vs, ?node, ?n) &*& elem_lent::<V>(vs as *MaybeUninit<V>, i, Array_elems(n.vals), e) &*& *e |-> ?v &*&
        0 <= i &*& i < 11 &*& length(Array_elems(n.vals)) == 11;
    ens *node |-> ?n1 &*& n1.len == n.len &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx &*&
        Array_elems(n1.vals) == put(Array_elems(n.vals), i, v) &*& Array_elems(n1.keys) == Array_elems(n.keys);
{
    open leaf_no_vals::<K, V>(lf, vs, node, n);
    open elem_lent::<V>(vs as *MaybeUninit<V>, i, Array_elems(n.vals), e);
    end_ref_mut(e);
    array_put(vs as *MaybeUninit<V>, i, Array_elems(n.vals));
    array_to_Array(vs);
    end_ref_mut(vs);
    Array_to_array(&(*lf).vals);
    close_points_to(lf);
    end_ref_mut(lf);
}

lem end_edge_area_mut<K, V>(e: *MaybeUninit<NonNull<LeafNode<K, V>>>, i: usize)
    req internal_no_edges::<K, V>(?inode, ?es, ?node, ?n) &*&
        edge_lent::<K, V>(es as *MaybeUninit<NonNull<LeafNode<K, V>>>, i, Array_elems(n.edges), e) &*& *e |-> ?v &*&
        0 <= i &*& i < 12 &*& length(Array_elems(n.edges)) == 12;
    ens *node |-> ?n1 &*& n1.data == n.data &*& Array_elems(n1.edges) == put(Array_elems(n.edges), i, v);
{
    open internal_no_edges::<K, V>(inode, es, node, n);
    open edge_lent::<K, V>(es as *MaybeUninit<NonNull<LeafNode<K, V>>>, i, Array_elems(n.edges), e);
    end_ref_mut(e);
    array_put(es as *MaybeUninit<NonNull<LeafNode<K, V>>>, i, Array_elems(n.edges));
    array_to_Array(es);
    end_ref_mut(es);
    Array_to_array(&(*inode).edges);
    open_points_to(&(*inode).data);
    close_points_to(inode);
    end_ref_mut(inode);
}

// The same for a whole array that was lent.
// Ends a part `r` of the array `a`, from index `i`, and puts the array together again.
lem unlend<T>(a: *T, i: i32, r: *T)
    req array::<T>(a, i, ?xs) &*& array::<T>(r, ?c, ?ys) &*& slice_mut_ends::<T>(r, a + i, c) &*& array::<T>(a + (i + c), ?m, ?zs) &*& 0 <= c &*& 0 <= i;
    ens array::<T>(a, i + c + m, append(xs, append(ys, zs)));
{
    end_slice_mut::<T>(r, a + i, c);
    array_join(a + i);
    array_join(a);
}

lem drop_after<T>(c: i32, d: i32, xs: list<T>)
    req 0 <= c &*& 0 <= d;
    ens drop(c, drop(d, xs)) == drop(d + c, xs);
{
    match xs { nil => {} cons(x, xs0) => { if d > 0 { drop_after(c, d - 1, xs0); } } }
}

lem end_keys_lent<K, V>(a: *[MaybeUninit<K>; 11])
    req leaf_no_keys::<K, V>(?lf, a, ?node, ?n) &*& (a as *MaybeUninit<K>)[..11] |-> ?xs;
    ens *node |-> ?n1 &*& Array_elems(n1.keys) == xs &*& n1.vals == n.vals &*& n1.len == n.len &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx;
{
    open leaf_no_keys::<K, V>(lf, a, node, n);
    array_to_Array(a);
    end_ref_mut(a);
    Array_to_array(&(*lf).keys);
    close_points_to(lf);
    end_ref_mut(lf);
}

lem end_vals_lent<K, V>(a: *[MaybeUninit<V>; 11])
    req leaf_no_vals::<K, V>(?lf, a, ?node, ?n) &*& (a as *MaybeUninit<V>)[..11] |-> ?xs;
    ens *node |-> ?n1 &*& Array_elems(n1.vals) == xs &*& n1.keys == n.keys &*& n1.len == n.len &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx;
{
    open leaf_no_vals::<K, V>(lf, a, node, n);
    array_to_Array(a);
    end_ref_mut(a);
    Array_to_array(&(*lf).vals);
    close_points_to(lf);
    end_ref_mut(lf);
}

lem end_edges_lent<K, V>(a: *[MaybeUninit<NonNull<LeafNode<K, V>>>; 12])
    req internal_no_edges::<K, V>(?inode, a, ?node, ?n) &*& (a as *MaybeUninit<NonNull<LeafNode<K, V>>>)[..12] |-> ?xs;
    ens *node |-> ?n1 &*& n1.data == n.data &*& Array_elems(n1.edges) == xs;
{
    open internal_no_edges::<K, V>(inode, a, node, n);
    array_to_Array(a);
    end_ref_mut(a);
    Array_to_array(&(*inode).edges);
    open_points_to(&(*inode).data);
    close_points_to(inode);
    end_ref_mut(inode);
}

@*/

impl<'a, K, V, Type> NodeRef<marker::ValMut<'a>, K, V, Type> {
    /// # Safety
    /// - The node has more than `idx` initialized elements.
    unsafe fn into_key_val_mut_at(mut self, idx: usize) -> (&'a K, &'a mut V)
    /*@
    req 0 <= idx &*& idx < 11 &*& kv_places::<K, V>(self.node.as_ptr()) == true &*&
        [?f](*(&(*self.node.as_ptr()).keys as *MaybeUninit<K> + idx) |-> ?mk) &*& mk.inner() == some(?key_) &*&
        *(&(*self.node.as_ptr()).vals as *MaybeUninit<V> + idx) |-> ?mv &*& mv.inner() == some(?val_);
    @*/
    /*@
    ens [f/2](*(&(*self.node.as_ptr()).keys as *MaybeUninit<K> + idx) |-> mk) &*& key_lent::<K>(&(*self.node.as_ptr()).keys as *MaybeUninit<K> + idx, ?kr, f/2, mk) &*&
        result.0 == kr as *K &*& ref_initialized::<K>(result.0) &*& ref_mut_end_token::<MaybeUninit<V>>(?ve, &(*self.node.as_ptr()).vals as *MaybeUninit<V> + idx) &*&
        ref_mut_end_token::<V>(result.1, ?v1) &*& ref_mut_end_token::<V>(v1, ve as *V) &*& *result.1 |-> val_;
    @*/
    {
        // We only create a reference to the one element we are interested in,
        // to avoid aliasing with outstanding references to other elements,
        // in particular, those returned to the caller in earlier iterations.
        //@ let self_ref = precreate_ref(&self);
        //@ init_ref_readonly(self_ref, 1/2);
        let leaf = Self::as_leaf_ptr(&mut self);
        //@ end_ref_readonly(self_ref);
        //@ let kp = &(*leaf).keys as *MaybeUninit<K> + idx;
        //@ let kr = precreate_ref(kp);
        // ignore-tidy-undocumented-unsafe
        let keys = unsafe { &raw const (*leaf).keys };
        // ignore-tidy-undocumented-unsafe
        let vals = unsafe { &raw mut (*leaf).vals };
        // We must coerce to unsized array pointers because of Rust issue #74679.
        let keys: *const [_] = keys;
        let vals: *mut [_] = vals;
        // ignore-tidy-undocumented-unsafe
        let key = unsafe {
            let key_ptr = keys.get_unchecked(idx); //~contract_get_unchecked__one
            // VF: the contract chosen above asks only for this one key (rule D)
            //@ assert key_ptr == kp;
            //@ init_ref_readonly(kr, 1/2);
            (&*key_ptr).assume_init_ref()
        };
        // ignore-tidy-undocumented-unsafe
        let val = unsafe {
            let val_ptr = vals.get_unchecked_mut(idx); //~contract_get_unchecked_mut__one
            // VF: and this one value
            let val = (&mut *val_ptr).assume_init_mut();
            //@ assert ref_mut_end_token::<MaybeUninit<V>>(?ve, &(*leaf).vals as *MaybeUninit<V> + idx);
            //@ std::mem::open_MaybeUninit(ve);
            //@ assert true;
            val
        };
        //@ close key_lent::<K>(kp, kr, 1/2 * f, mk);
        ((key), val) // VF: the parentheses are as in `into_kv`
    }
}

impl<'a, K: 'a, V: 'a, Type> NodeRef<marker::Mut<'a>, K, V, Type> {
    /// Borrows exclusive access to the length of the node.
    pub(super) /*VF*/unsafe fn len_mut(&mut self) -> &mut u16
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?n;
    //@ ens *self |-> r &*& leaf_no_len::<K, V>(_, ?l, r.node.as_ptr(), n) &*& ref_mut_end_token::<u16>(result, l) &*& *result |-> n.len;
    {
        let leaf = self.as_leaf_mut(); // VF: split, to open the node
        //@ let lf = leaf as *LeafNode<K, V>;
        //@ LeafNode_limits(lf);
        //@ open_points_to(lf);
        let res = &mut leaf.len;
        //@ close leaf_no_len::<K, V>(lf, res, r.node.as_ptr(), n);
        //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, Type>>();
        res
    }
}

// VF: the part of `bulk_steal_left` that moves the edges. The refinement checker inlines calls of this function.
unsafe fn steal_left_edges__VeriFast_wrapper<'a, 'b, K: 'a + 'b, V: 'a + 'b>(
    mut left: NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
    mut right: NodeRef<marker::Mut<'b>, K, V, marker::Internal>,
    old_left_len: usize,
    new_left_len: usize,
    new_right_len: usize,
    count: usize,
)
/*@
req 1 <= left.height &*& left.height == right.height &*&
    1 <= count &*& count <= new_right_len &*& old_left_len == new_left_len + count &*& old_left_len <= 11 &*&
    *left.node.as_ptr() |-> ?ln &*& LeafNode_wf(ln) == true &*& ln.len == new_left_len &*&
    subtree_rest::<K, V>(?alloc_id, left.node.as_ptr(), left.height, ?ql, old_left_len) &*&
    *right.node.as_ptr() |-> ?rn &*& LeafNode_wf(rn) == true &*& rn.len == new_right_len &*&
    subtree_rest::<K, V>(alloc_id, right.node.as_ptr(), right.height, ?qr, new_right_len - count) &*&
    [?q]lifetime_token(alloc_id.lft);
@*/
/*@
ens *left.node.as_ptr() |-> ln &*& subtree_rest::<K, V>(alloc_id, left.node.as_ptr(), left.height, ql, new_left_len) &*&
    *right.node.as_ptr() |-> rn &*& subtree_rest::<K, V>(alloc_id, right.node.as_ptr(), right.height, qr, new_right_len) &*&
    [q]lifetime_token(alloc_id.lft);
@*/
{
    //@ assert *(&left) |-> ?left_ &*& *(&right) |-> ?right_;
    //@ let h = left_.height;
    //@ let old_right_len = new_right_len - count;
    //@ let lp = left_.node.as_ptr();
    //@ let rp = right_.node.as_ptr();
    //@ std::ptr::NonNull_Sized_as_ptr(left_.node);
    //@ std::ptr::NonNull_Sized_as_ptr(right_.node);
    //@ let lpi = lp as *InternalNode<K, V>;
    //@ let rpi = rp as *InternalNode<K, V>;
    //@ let le = &(*lpi).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    //@ let re = &(*rpi).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    //@ open subtree_rest(alloc_id, lp, h, ql, old_left_len);
    //@ open subtree_rest(alloc_id, rp, h, qr, old_right_len);
    //@ assert array(le, 12, ?les) &*& array(re, 12, ?res);
    //@ children_to_orphans(rpi, 0, old_right_len + 1, count, res);
    //@ children_split(lpi, 0, new_left_len + 1, old_left_len + 1, les);
    //@ children_to_orphans(lpi, new_left_len + 1, old_left_len + 1, 0, drop(new_left_len + 1, les));
    //@ open_points_to(lp);
    //@ close_points_to(lpi);
    //@ open_points_to(rp);
    //@ close_points_to(rpi);

    // Make room for stolen edges.
    let right_edges = right.edge_area_mut__VeriFast_specialized_RangeTo(..new_right_len + 1);
    //@ assert internal_no_edges::<K, V>(_, ?a1, rpi, _);
    //@ let r1 = right_edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    //@ let e1 = a1 as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    //@ orphans_take(count, old_right_len + 1, new_right_len + 1, res);
    //@ edges_shr_before(r1, old_right_len + 1, count);
    slice_shr(right_edges, count);
    //@ edges_shr_after(r1, old_right_len + 1, count);
    //@ assert array(r1, new_right_len + 1, ?es1);
    //@ unlend(e1, 0, r1);
    //@ drop_append_l(count, es1, drop(new_right_len + 1, res));
    //@ orphans_frame(count, drop(count, es1), drop(new_right_len + 1, res));
    //@ end_edges_lent::<K, V>(a1);

    // Steal edges.
    move_to_slice(left.edge_area_mut__VeriFast_specialized_Range(new_left_len + 1..old_left_len + 1), {
        let dst_edges = right.edge_area_mut__VeriFast_specialized_RangeTo(..count);
        //@ assert internal_no_edges::<K, V>(_, ?a2, lpi, _);
        //@ let e2 = a2 as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ assert slice_mut_ends::<MaybeUninit<NonNull<LeafNode<K, V>>>>(?r2, e2 + (new_left_len + 1), count);
        //@ assert internal_no_edges::<K, V>(_, ?a3, rpi, ?n3);
        //@ let e3 = a3 as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ let r3 = dst_edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ let vs = take(count, drop(new_left_len + 1, les));
        //@ let z3 = drop(count, Array_elems(n3.edges));
        //@ orphans_take(0, count, count, drop(new_left_len + 1, les));
        //@ array_to_array_(r3);
        //@ children_frame(lpi, 0, new_left_len + 1, les, append(vs, drop(old_left_len + 1, les)));
        //@ length_take(count, drop(new_left_len + 1, les));
        dst_edges
    });
    //@ unlend(e3, 0, r3);
    //@ orphans_append(0, vs, old_right_len + 1, z3);
    //@ unlend(e2, new_left_len + 1, r2);
    //@ end_edges_lent::<K, V>(a2);
    //@ end_edges_lent::<K, V>(a3);

    right.correct_childrens_parent_links__VeriFast_specialized_Range(0..new_right_len + 1);
    //@ open_points_to(lpi);
    //@ close_points_to(lp);
    //@ close subtree_rest(alloc_id, lp, h, ql, new_left_len);
    //@ open_points_to(rpi);
    //@ close_points_to(rp);
    //@ close subtree_rest(alloc_id, rp, h, qr, new_right_len);
}

// VF: the same for `bulk_steal_right`.
unsafe fn steal_right_edges__VeriFast_wrapper<'a, 'b, K: 'a + 'b, V: 'a + 'b>(
    mut left: NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
    mut right: NodeRef<marker::Mut<'b>, K, V, marker::Internal>,
    old_left_len: usize,
    new_left_len: usize,
    old_right_len: usize,
    new_right_len: usize,
    count: usize,
)
/*@
req 1 <= left.height &*& left.height == right.height &*&
    1 <= count &*& new_left_len == old_left_len + count &*& old_right_len == new_right_len + count &*& old_right_len <= 11 &*&
    *left.node.as_ptr() |-> ?ln &*& LeafNode_wf(ln) == true &*& ln.len == new_left_len &*&
    subtree_rest::<K, V>(?alloc_id, left.node.as_ptr(), left.height, ?ql, old_left_len) &*&
    *right.node.as_ptr() |-> ?rn &*& LeafNode_wf(rn) == true &*& rn.len == new_right_len &*&
    subtree_rest::<K, V>(alloc_id, right.node.as_ptr(), right.height, ?qr, old_right_len) &*&
    [?q]lifetime_token(alloc_id.lft);
@*/
/*@
ens *left.node.as_ptr() |-> ln &*& subtree_rest::<K, V>(alloc_id, left.node.as_ptr(), left.height, ql, new_left_len) &*&
    *right.node.as_ptr() |-> rn &*& subtree_rest::<K, V>(alloc_id, right.node.as_ptr(), right.height, qr, new_right_len) &*&
    [q]lifetime_token(alloc_id.lft);
@*/
{
    //@ assert *(&left) |-> ?left_ &*& *(&right) |-> ?right_;
    //@ let h = left_.height;
    //@ let lp = left_.node.as_ptr();
    //@ let rp = right_.node.as_ptr();
    //@ std::ptr::NonNull_Sized_as_ptr(left_.node);
    //@ std::ptr::NonNull_Sized_as_ptr(right_.node);
    //@ let lpi = lp as *InternalNode<K, V>;
    //@ let rpi = rp as *InternalNode<K, V>;
    //@ let le = &(*lpi).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    //@ let re = &(*rpi).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    //@ open subtree_rest(alloc_id, lp, h, ql, old_left_len);
    //@ open subtree_rest(alloc_id, rp, h, qr, old_right_len);
    //@ assert array(le, 12, ?les) &*& array(re, 12, ?res);
    //@ children_split(rpi, 0, count, old_right_len + 1, res);
    //@ children_to_orphans(rpi, 0, count, old_left_len + 1, res);
    //@ children_to_orphans(rpi, count, old_right_len + 1, 0, drop(count, res));
    //@ orphans_take(old_left_len + 1, count, count, res);
    //@ length_take(count, res);
    //@ open_points_to(lp);
    //@ close_points_to(lpi);
    //@ open_points_to(rp);
    //@ close_points_to(rpi);

    // Steal edges.
    move_to_slice(right.edge_area_mut__VeriFast_specialized_RangeTo(..count), {
        let dst_edges = left.edge_area_mut__VeriFast_specialized_Range(old_left_len + 1..new_left_len + 1);
        //@ assert internal_no_edges::<K, V>(_, ?a4, rpi, _);
        //@ let e4 = a4 as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ assert slice_mut_ends::<MaybeUninit<NonNull<LeafNode<K, V>>>>(?r4, e4 + 0, count);
        //@ assert internal_no_edges::<K, V>(_, ?a5, lpi, _);
        //@ let e5 = a5 as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ let r5 = dst_edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ array_to_array_(r5);
        dst_edges
    });
    //@ let tail = drop(new_left_len + 1, les);
    //@ orphans_frame(old_left_len + 1, take(count, res), tail);
    //@ children_frame(lpi, 0, old_left_len + 1, les, append(take(count, res), tail));
    //@ length_take(old_left_len + 1, les);
    //@ drop_append(old_left_len + 1, take(old_left_len + 1, les), append(take(count, res), tail));
    //@ unlend(e4, 0, r4);
    //@ unlend(e5, old_left_len + 1, r5);
    //@ assert array(e5, 12, ?les1);
    //@ end_edges_lent::<K, V>(a5);
    //@ end_edges_lent::<K, V>(a4);

    // Fill gap where stolen edges used to be.
    let right_edges = right.edge_area_mut__VeriFast_specialized_RangeTo(..old_right_len + 1);
    //@ assert internal_no_edges::<K, V>(_, ?a6, rpi, _);
    //@ let r6 = right_edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    //@ let e6 = a6 as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    slice_shl(right_edges, count);
    //@ assert array(r6 + (new_right_len + 1), count, ?gap);
    //@ drop_take_comm(count, old_right_len + 1, res);
    //@ orphans_take(0, new_right_len + 1, new_right_len + 1, drop(count, res));
    //@ length_take(new_right_len + 1, drop(count, res));
    //@ orphans_frame(0, take(new_right_len + 1, drop(count, res)), append(gap, drop(old_right_len + 1, res)));
    //@ array_join(r6);
    //@ unlend(e6, 0, r6);
    //@ append_assoc(drop(count, take(old_right_len + 1, res)), gap, drop(old_right_len + 1, res));
    //@ end_edges_lent::<K, V>(a6);

    left.correct_childrens_parent_links__VeriFast_specialized_Range(old_left_len + 1..new_left_len + 1);
    //@ children_join(lpi, 0, old_left_len + 1, new_left_len + 1, les1);
    right.correct_childrens_parent_links__VeriFast_specialized_Range(0..new_right_len + 1);
    //@ open_points_to(lpi);
    //@ close_points_to(lp);
    //@ close subtree_rest(alloc_id, lp, h, ql, new_left_len);
    //@ open_points_to(rpi);
    //@ close_points_to(rp);
    //@ close subtree_rest(alloc_id, rp, h, qr, new_right_len);
}

// VF: the parts of `do_merge`. The refinement checker inlines calls of these functions.
// Each takes a `&mut` only where the original creates one: the checker compares their order.

// Removes a key from the parent. Its `len` is updated later.
unsafe fn take_key__VeriFast_wrapper<'a, K: 'a, V: 'a>(
    parent_node: &mut NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
    old_parent_len: usize,
    parent_idx: usize,
) -> K
/*@
req *parent_node |-> ?r &*& *r.node.as_ptr() |-> ?n &*&
    0 <= parent_idx &*& parent_idx < old_parent_len &*& old_parent_len <= 11 &*& inited(Array_elems(n.keys), old_parent_len) == true;
@*/
/*@
ens *parent_node |-> r &*& *r.node.as_ptr() |-> ?n1 &*& inited(Array_elems(n1.keys), old_parent_len - 1) == true &*&
    n1.vals == n.vals &*& n1.len == n.len &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx;
@*/
{
    let parent_keys = parent_node.key_area_mut__VeriFast_specialized_RangeTo(..old_parent_len);
    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
    //@ open leaf_no_keys::<K, V>(?lf, ?a, _, _);
    //@ let pr = parent_keys as *MaybeUninit<K>;
    //@ leak part_valid(pr, _);
    //@ inited_take(Array_elems(n.keys), old_parent_len, old_parent_len);
    //@ assert array::<MaybeUninit<K>>(pr, old_parent_len, ?ks);
    //@ inited_nth(ks, old_parent_len, parent_idx);
    let parent_key = slice_remove(parent_keys, parent_idx);
    //@ slice_mut_ends_split::<MaybeUninit<K>>(pr, a as *MaybeUninit<K>, old_parent_len, old_parent_len - 1);
    //@ end_slice_mut::<MaybeUninit<K>>(pr, a as *MaybeUninit<K>, old_parent_len - 1);
    //@ close array::<MaybeUninit<K>>(pr + (old_parent_len - 1), 1, _);
    //@ end_slice_mut::<MaybeUninit<K>>(pr + (old_parent_len - 1), a as *MaybeUninit<K> + (old_parent_len - 1), 1);
    //@ open array::<MaybeUninit<K>>(a as *MaybeUninit<K> + (old_parent_len - 1), 1, _);
    //@ inited_0(drop(old_parent_len, Array_elems(n.keys)));
    //@ close area(a as *MaybeUninit<K> + old_parent_len, 11 - old_parent_len, 0);
    //@ remove_after(a as *MaybeUninit<K>, old_parent_len, parent_idx, ks);
    //@ array_to_Array(a);
    //@ end_ref_mut(a);
    //@ Array_to_array(&(*lf).keys);
    //@ close_points_to(lf);
    //@ end_ref_mut(lf);
    parent_key
}

// Writes a key behind the left node's `old_left_len` keys.
unsafe fn push_key__VeriFast_wrapper<'a, K: 'a, V: 'a>(
    left_node: &mut NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
    old_left_len: usize,
    parent_key: K,
)
/*@
req *left_node |-> ?r &*& *r.node.as_ptr() |-> ?n &*&
    0 <= old_left_len &*& old_left_len < 11 &*& inited(Array_elems(n.keys), old_left_len) == true;
@*/
/*@
ens *left_node |-> r &*& *r.node.as_ptr() |-> ?n1 &*& inited(Array_elems(n1.keys), old_left_len + 1) == true &*&
    n1.vals == n.vals &*& n1.len == n.len &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx;
@*/
{
    //@ let p = r.node.as_ptr();
    //@ open_points_to(p); // for the length of the array
    //@ close_points_to(p);
    let left_key = left_node.key_area_mut__VeriFast_specialized_usize(old_left_len);
    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
    //@ assert leaf_no_keys::<K, V>(_, ?a, _, _);
    //@ close elem_lent::<K>(a as *MaybeUninit<K>, old_left_len, Array_elems(n.keys), left_key);
    left_key.write(parent_key);
    //@ end_ref_mut_::<MaybeUninit<K>>();
    //@ end_key_area_mut::<K, V>(left_key, old_left_len);
    //@ inited_put(Array_elems(n.keys), old_left_len, parent_key);
}

// Moves the right node's keys, `src`, behind them.
unsafe fn append_keys__VeriFast_wrapper<'a, K: 'a, V: 'a>(
    src: &mut [MaybeUninit<K>],
    left_node: &mut NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
    old_left_len: usize,
    new_left_len: usize,
)
/*@
req (src as *MaybeUninit<K>)[..src.len()] |-> ?ks &*& inited(ks, src.len()) == true &*& 0 <= src.len() &*&
    part_valid::<MaybeUninit<K>>(src as *MaybeUninit<K>, src.len()) &*&
    *left_node |-> ?r &*& *r.node.as_ptr() |-> ?n &*&
    0 <= old_left_len &*& new_left_len == old_left_len + 1 + src.len() &*& new_left_len <= 11 &*&
    inited(Array_elems(n.keys), old_left_len + 1) == true;
@*/
/*@
ens (src as *MaybeUninit<K>)[..src.len()] |-> ks &*&
    *left_node |-> r &*& *r.node.as_ptr() |-> ?n1 &*& inited(Array_elems(n1.keys), new_left_len) == true &*&
    n1.vals == n.vals &*& n1.len == n.len &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx;
@*/
{
    move_to_slice(src, {
        let dst_keys = left_node.key_area_mut__VeriFast_specialized_Range(old_left_len + 1..new_left_len);
        //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
        //@ assert leaf_no_keys::<K, V>(_, ?a, _, _);
        //@ let d = dst_keys as *MaybeUninit<K>;
        //@ array_to_array_(d);
        dst_keys
    });
    //@ unlend::<MaybeUninit<K>>(a as *MaybeUninit<K>, old_left_len + 1, d);
    //@ let xs = take(old_left_len + 1, Array_elems(n.keys));
    //@ inited_take(Array_elems(n.keys), old_left_len + 1, old_left_len + 1);
    //@ inited_append(xs, ks, src.len());
    //@ append_assoc(xs, ks, drop(new_left_len, Array_elems(n.keys)));
    //@ inited_append_l(append(xs, ks), drop(new_left_len, Array_elems(n.keys)), new_left_len);
    //@ end_keys_lent::<K, V>(a);
}

// The same three for the values.
unsafe fn take_val__VeriFast_wrapper<'a, K: 'a, V: 'a>(
    parent_node: &mut NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
    old_parent_len: usize,
    parent_idx: usize,
) -> V
/*@
req *parent_node |-> ?r &*& *r.node.as_ptr() |-> ?n &*&
    0 <= parent_idx &*& parent_idx < old_parent_len &*& old_parent_len <= 11 &*& inited(Array_elems(n.vals), old_parent_len) == true;
@*/
/*@
ens *parent_node |-> r &*& *r.node.as_ptr() |-> ?n1 &*& inited(Array_elems(n1.vals), old_parent_len - 1) == true &*&
    n1.keys == n.keys &*& n1.len == n.len &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx;
@*/
{
    let parent_vals = parent_node.val_area_mut__VeriFast_specialized_RangeTo(..old_parent_len);
    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
    //@ assert leaf_no_vals::<K, V>(_, ?a, _, _);
    //@ let pr = parent_vals as *MaybeUninit<V>;
    //@ leak part_valid(pr, _);
    //@ inited_take(Array_elems(n.vals), old_parent_len, old_parent_len);
    //@ assert array::<MaybeUninit<V>>(pr, old_parent_len, ?vs);
    //@ inited_nth(vs, old_parent_len, parent_idx);
    let parent_val = slice_remove(parent_vals, parent_idx);
    //@ slice_mut_ends_split::<MaybeUninit<V>>(pr, a as *MaybeUninit<V>, old_parent_len, old_parent_len - 1);
    //@ end_slice_mut::<MaybeUninit<V>>(pr, a as *MaybeUninit<V>, old_parent_len - 1);
    //@ close array::<MaybeUninit<V>>(pr + (old_parent_len - 1), 1, _);
    //@ end_slice_mut::<MaybeUninit<V>>(pr + (old_parent_len - 1), a as *MaybeUninit<V> + (old_parent_len - 1), 1);
    //@ open array::<MaybeUninit<V>>(a as *MaybeUninit<V> + (old_parent_len - 1), 1, _);
    //@ inited_0(drop(old_parent_len, Array_elems(n.vals)));
    //@ close area(a as *MaybeUninit<V> + old_parent_len, 11 - old_parent_len, 0);
    //@ remove_after(a as *MaybeUninit<V>, old_parent_len, parent_idx, vs);
    //@ end_vals_lent::<K, V>(a);
    parent_val
}

unsafe fn push_val__VeriFast_wrapper<'a, K: 'a, V: 'a>(
    left_node: &mut NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
    old_left_len: usize,
    parent_val: V,
)
/*@
req *left_node |-> ?r &*& *r.node.as_ptr() |-> ?n &*&
    0 <= old_left_len &*& old_left_len < 11 &*& inited(Array_elems(n.vals), old_left_len) == true;
@*/
/*@
ens *left_node |-> r &*& *r.node.as_ptr() |-> ?n1 &*& inited(Array_elems(n1.vals), old_left_len + 1) == true &*&
    n1.keys == n.keys &*& n1.len == n.len &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx;
@*/
{
    //@ let p = r.node.as_ptr();
    //@ open_points_to(p); // for the length of the array
    //@ close_points_to(p);
    let left_val = left_node.val_area_mut__VeriFast_specialized_usize(old_left_len);
    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
    //@ assert leaf_no_vals::<K, V>(_, ?a, _, _);
    //@ close elem_lent::<V>(a as *MaybeUninit<V>, old_left_len, Array_elems(n.vals), left_val);
    left_val.write(parent_val);
    //@ end_ref_mut_::<MaybeUninit<V>>();
    //@ end_val_area_mut::<K, V>(left_val, old_left_len);
    //@ inited_put(Array_elems(n.vals), old_left_len, parent_val);
}

unsafe fn append_vals__VeriFast_wrapper<'a, K: 'a, V: 'a>(
    src: &mut [MaybeUninit<V>],
    left_node: &mut NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
    old_left_len: usize,
    new_left_len: usize,
)
/*@
req (src as *MaybeUninit<V>)[..src.len()] |-> ?vs &*& inited(vs, src.len()) == true &*& 0 <= src.len() &*&
    part_valid::<MaybeUninit<V>>(src as *MaybeUninit<V>, src.len()) &*&
    *left_node |-> ?r &*& *r.node.as_ptr() |-> ?n &*&
    0 <= old_left_len &*& new_left_len == old_left_len + 1 + src.len() &*& new_left_len <= 11 &*&
    inited(Array_elems(n.vals), old_left_len + 1) == true;
@*/
/*@
ens (src as *MaybeUninit<V>)[..src.len()] |-> vs &*&
    *left_node |-> r &*& *r.node.as_ptr() |-> ?n1 &*& inited(Array_elems(n1.vals), new_left_len) == true &*&
    n1.keys == n.keys &*& n1.len == n.len &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx;
@*/
{
    move_to_slice(src, {
        let dst_vals = left_node.val_area_mut__VeriFast_specialized_Range(old_left_len + 1..new_left_len);
        //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
        //@ assert leaf_no_vals::<K, V>(_, ?a, _, _);
        //@ let d = dst_vals as *MaybeUninit<V>;
        //@ array_to_array_(d);
        dst_vals
    });
    //@ unlend::<MaybeUninit<V>>(a as *MaybeUninit<V>, old_left_len + 1, d);
    //@ let xs = take(old_left_len + 1, Array_elems(n.vals));
    //@ inited_take(Array_elems(n.vals), old_left_len + 1, old_left_len + 1);
    //@ inited_append(xs, vs, src.len());
    //@ append_assoc(xs, vs, drop(new_left_len, Array_elems(n.vals)));
    //@ inited_append_l(append(xs, vs), drop(new_left_len, Array_elems(n.vals)), new_left_len);
    //@ end_vals_lent::<K, V>(a);
}

// Removes the right child's edge from the parent, whose keys and values are already one shorter than its `len`.
// Child `parent_idx`, the left node, is not in the contract: `do_merge` has it taken out at this point.
unsafe fn remove_edge__VeriFast_wrapper<'a, K: 'a, V: 'a>(
    parent_node: &mut NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
    parent_idx: usize,
    old_parent_len: usize,
)
/*@
req *parent_node |-> ?p &*& *(p.node.as_ptr() as *InternalNode<K, V>) |-> ?pn &*&
    0 <= parent_idx &*& parent_idx < old_parent_len &*& old_parent_len <= 11 &*&
    nth(parent_idx + 1, Array_elems(pn.edges)).inner() != none &*&
    children(?alloc_id, p.node.as_ptr() as *InternalNode<K, V>, ?h, 0, parent_idx, Array_elems(pn.edges)) &*&
    children(alloc_id, p.node.as_ptr() as *InternalNode<K, V>, h, parent_idx + 2, old_parent_len + 1, drop(parent_idx + 2, Array_elems(pn.edges)));
@*/
/*@
ens *parent_node |-> p &*& *(p.node.as_ptr() as *InternalNode<K, V>) |-> ?pn1 &*& pn1.data == pn.data &*&
    nth(parent_idx, Array_elems(pn1.edges)) == nth(parent_idx, Array_elems(pn.edges)) &*& length(Array_elems(pn1.edges)) == 12 &*&
    children(alloc_id, p.node.as_ptr() as *InternalNode<K, V>, h, 0, parent_idx, Array_elems(pn1.edges)) &*&
    orphans(alloc_id, h, parent_idx + 1, old_parent_len, drop(parent_idx + 1, Array_elems(pn1.edges)));
@*/
{
    //@ let pp = p.node.as_ptr();
    //@ let ppi = pp as *InternalNode<K, V>;
    //@ let es = Array_elems(pn.edges);
    let parent_edges = parent_node.edge_area_mut__VeriFast_specialized_RangeTo(..old_parent_len + 1);
    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
    //@ assert internal_no_edges::<K, V>(_, ?a, _, _);
    //@ let pe = a as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    //@ let pr = parent_edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    //@ leak part_valid(pr, _);
    //@ nth_take(parent_idx + 1, old_parent_len + 1, es);
    //@ match nth(parent_idx + 1, es).inner() { none => {} some(right_child) => {} }
    slice_remove(parent_edges, parent_idx + 1);
    //@ slice_mut_ends_split::<MaybeUninit<NonNull<LeafNode<K, V>>>>(pr, pe, old_parent_len + 1, old_parent_len);
    //@ end_slice_mut::<MaybeUninit<NonNull<LeafNode<K, V>>>>(pr, pe, old_parent_len);
    //@ close array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(pr + old_parent_len, 1, _);
    //@ end_slice_mut::<MaybeUninit<NonNull<LeafNode<K, V>>>>(pr + old_parent_len, pe + old_parent_len, 1);
    //@ open array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(pe + old_parent_len, 1, _);
    //@ edges_remove_after(ppi, pe, parent_idx + 1, old_parent_len, es);
    //@ end_edges_lent::<K, V>(a);
}

// Last, the edges of the two nodes themselves. Returns the right node, for deallocation.
unsafe fn merge_edges__VeriFast_wrapper<'a, 'b, K: 'a + 'b, V: 'a + 'b>(
    mut left_node: NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
    mut right_node: NodeRef<marker::Mut<'b>, K, V, marker::Internal>,
    old_left_len: usize,
    new_left_len: usize,
    right_len: usize,
) -> NonNull<u8>
/*@
req 1 <= left_node.height &*& left_node.height == right_node.height &*& new_left_len == old_left_len + 1 + right_len &*&
    *left_node.node.as_ptr() |-> ?ln &*& LeafNode_wf(ln) == true &*& ln.len == new_left_len &*&
    subtree_rest::<K, V>(?alloc_id, left_node.node.as_ptr(), left_node.height, ?ql, old_left_len) &*&
    *right_node.node.as_ptr() |-> ?rn &*& LeafNode_wf(rn) == true &*& rn.len == right_len &*& 0 <= old_left_len &*&
    subtree_rest::<K, V>(alloc_id, right_node.node.as_ptr(), right_node.height, ?qr, right_len) &*&
    [?q]lifetime_token(alloc_id.lft);
@*/
/*@
ens *left_node.node.as_ptr() |-> ln &*& subtree_rest::<K, V>(alloc_id, left_node.node.as_ptr(), left_node.height, ql, new_left_len) &*&
    result.as_ptr() == right_node.node.as_ptr() as *u8 &*&
    points_to_at_lft(alloc_id.lft, right_node.node.as_ptr() as *InternalNode<K, V>, _) &*&
    alloc_block_in(alloc_id, right_node.node.as_ptr() as *u8, Layout::new::<InternalNode<K, V>>()) &*&
    [q + qr]lifetime_token(alloc_id.lft);
@*/
{
    //@ assert *(&left_node) |-> ?left_ &*& *(&right_node) |-> ?right_;
    //@ let h = left_.height;
    //@ let lp = left_.node.as_ptr();
    //@ let rp = right_.node.as_ptr();
    //@ std::ptr::NonNull_Sized_as_ptr(left_.node);
    //@ std::ptr::NonNull_Sized_as_ptr(right_.node);
    //@ let lpi = lp as *InternalNode<K, V>;
    //@ let rpi = rp as *InternalNode<K, V>;
    //@ let le = &(*lpi).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    //@ let re = &(*rpi).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
    //@ let count = right_len + 1;
    //@ open subtree_rest(alloc_id, lp, h, ql, old_left_len);
    //@ open subtree_rest(alloc_id, rp, h, qr, right_len);
    //@ assert array(le, 12, ?les) &*& array(re, 12, ?res);
    //@ children_to_orphans(rpi, 0, count, old_left_len + 1, res);
    //@ orphans_take(old_left_len + 1, count, count, res);
    //@ length_take(count, res);
    //@ open_points_to(lp);
    //@ close_points_to(lpi);
    //@ open_points_to(rp);
    //@ close_points_to(rpi);
    move_to_slice(right_node.edge_area_mut__VeriFast_specialized_RangeTo(..right_len + 1), {
        let dst_edges = left_node.edge_area_mut__VeriFast_specialized_Range(old_left_len + 1..new_left_len + 1);
        //@ assert internal_no_edges::<K, V>(_, ?ra, rpi, _);
        //@ assert internal_no_edges::<K, V>(_, ?la, lpi, _);
        //@ let rs = ra as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ let ls = la as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ let d = dst_edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ array_to_array_(d);
        dst_edges
    });
    //@ let tail = drop(count, drop(old_left_len + 1, les));
    //@ orphans_frame(old_left_len + 1, take(count, res), tail);
    //@ children_frame(lpi, 0, old_left_len + 1, les, append(take(count, res), tail));
    //@ length_take(old_left_len + 1, les);
    //@ drop_append(old_left_len + 1, take(old_left_len + 1, les), append(take(count, res), tail));
    //@ unlend::<MaybeUninit<NonNull<LeafNode<K, V>>>>(ls, old_left_len + 1, d);
    //@ assert array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(rs, 0, ?none_) &*& array::<MaybeUninit<NonNull<LeafNode<K, V>>>>(?s, count, _) &*& slice_mut_ends::<MaybeUninit<NonNull<LeafNode<K, V>>>>(s, _, count);
    //@ unlend::<MaybeUninit<NonNull<LeafNode<K, V>>>>(rs, 0, s);
    //@ drop_after(count, old_left_len + 1, les);
    //@ assert array(ls, 12, ?les1);
    //@ end_edges_lent::<K, V>(la);
    //@ end_edges_lent::<K, V>(ra);
    //@ close_points_to_at_lft(rpi);

    left_node.correct_childrens_parent_links__VeriFast_specialized_Range(old_left_len + 1..new_left_len + 1);
    //@ children_join(lpi, 0, old_left_len + 1, new_left_len + 1, les1);
    //@ open_points_to(lpi);
    //@ close_points_to(lp);
    //@ close subtree_rest(alloc_id, lp, h, ql, new_left_len);
    //@ open_points_to(&right_node);
    right_node.node.cast()
    //@ close_points_to(&right_node);
}

// VF: `Handle::new_edge`, with a contract about the whole node. The refinement checker inlines calls of this function.
unsafe fn new_internal_edge__VeriFast_wrapper<'a, K, V>(
    node: NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
    idx: usize,
) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::Edge>
//@ req *(node.node.as_ptr() as *InternalNode<K, V>) |-> ?n &*& idx <= n.data.len;
//@ ens *(node.node.as_ptr() as *InternalNode<K, V>) |-> n &*& result.node == node &*& result.idx == idx;
{
    //@ let p = node.node.as_ptr() as *InternalNode<K, V>;
    //@ std::ptr::NonNull_Sized_as_ptr(node.node);
    //@ open_points_to(p);
    Handle::new_edge(node, idx)
    //@ close_points_to(p);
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

    // VF: a copy of `correct_childrens_parent_links` with `R` = `Range<usize>`. The refinement checker checks it against the original.
    unsafe fn correct_childrens_parent_links__VeriFast_specialized_Range(&mut self, range: core::ops::Range<usize>)
    /*@
    req *self |-> ?r &*& 1 <= r.height &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> ?n &*& 0 <= n.data.len &*& n.data.len <= 11 &*&
        0 <= range.start &*&range.start <= range.end &*& range.end <= n.data.len + 1 &*&
        orphans::<K, V>(?alloc_id, ?h, range.start, range.end, drop(range.start, Array_elems(n.edges))) &*& [?q]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens *self |-> r &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> n &*&
        children(alloc_id, r.node.as_ptr() as *InternalNode<K, V>, h, range.start, range.end, drop(range.start, Array_elems(n.edges))) &*&
        [q]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ let p = r.node.as_ptr() as *InternalNode<K, V>;
        //@ let start = range.start;
        //@ let end = range.end;
        //@ close children(alloc_id, p, h, start, start, drop(start, Array_elems(n.edges)));
        for i in range {
            /*@
            req iter |-> ?it &*& it.end == end &*& start <= it.start &*& it.start <= end &*& *self |-> r &*& *p |-> n &*&
                children(alloc_id, p, h, start, it.start, drop(start, Array_elems(n.edges))) &*&
                orphans::<K, V>(alloc_id, h, it.start, end, drop(it.start, Array_elems(n.edges))) &*& [q]lifetime_token(alloc_id.lft);
            ens iter |-> ?it1 &*& *self |-> r &*& *p |-> n &*&
                children(alloc_id, p, h, start, end, drop(start, Array_elems(n.edges))) &*&
                orphans::<K, V>(alloc_id, h, end, end, drop(end, Array_elems(n.edges))) &*& [q]lifetime_token(alloc_id.lft);
            @*/
            //@ open orphans(_, _, _, _, _);
            //@ std::ptr::NonNull_Sized_as_ptr(r.node);
            //@ open_points_to(p);
            //@ drop_n_plus_one(i, Array_elems(n.edges));
            // VF: `debug_assert!(i <= self.len())`, written out so that the ghost code is only there when the reference is.
            if cfg!(debug_assertions) {
                //@ let self_ref = precreate_ref(self);
                //@ init_ref_readonly(self_ref, 1/2);
                assert!(i <= self.len());
                //@ end_ref_readonly(self_ref);
            }
            //@ close_points_to(p);
            // ignore-tidy-undocumented-unsafe
            unsafe { new_internal_edge__VeriFast_wrapper(self.reborrow_mut(), i) }.correct_parent_link();
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
            //@ children_snoc(p, start, i, Array_elems(n.edges));
        }
        //@ open orphans(_, _, _, _, _);
    }

    // VF: the same, with `R` = `RangeInclusive<usize>`.
    unsafe fn correct_childrens_parent_links__VeriFast_specialized_RangeInclusive(&mut self, range: core::ops::RangeInclusive<usize>)
    /*@
    req *self |-> ?r &*& 1 <= r.height &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> ?n &*& LeafNode_wf(n.data) == true &*&
        0 <= std::ops::RangeInclusive_first(range) &*& std::ops::RangeInclusive_first(range) <= std::ops::RangeInclusive_past(range) &*&
        std::ops::RangeInclusive_past(range) <= n.data.len + 1 &*&
        orphans::<K, V>(?alloc_id, ?h, std::ops::RangeInclusive_first(range), std::ops::RangeInclusive_past(range),
            drop(std::ops::RangeInclusive_first(range), Array_elems(n.edges))) &*&
        [?q]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens *self |-> r &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> n &*&
        children(alloc_id, r.node.as_ptr() as *InternalNode<K, V>, h, std::ops::RangeInclusive_first(range), std::ops::RangeInclusive_past(range),
            drop(std::ops::RangeInclusive_first(range), Array_elems(n.edges))) &*&
        [q]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ let p = r.node.as_ptr() as *InternalNode<K, V>;
        //@ let start = std::ops::RangeInclusive_first(range);
        //@ let end = std::ops::RangeInclusive_past(range);
        //@ close children(alloc_id, p, h, start, start, drop(start, Array_elems(n.edges)));
        for i in range {
            /*@
            req iter |-> ?it &*& std::ops::RangeInclusive_past(it) == end &*&
                start <= std::ops::RangeInclusive_first(it) &*& std::ops::RangeInclusive_first(it) <= end &*& *self |-> r &*& *p |-> n &*&
                children(alloc_id, p, h, start, std::ops::RangeInclusive_first(it), drop(start, Array_elems(n.edges))) &*&
                orphans::<K, V>(alloc_id, h, std::ops::RangeInclusive_first(it), end, drop(std::ops::RangeInclusive_first(it), Array_elems(n.edges))) &*&
                [q]lifetime_token(alloc_id.lft);
            ens iter |-> ?it1 &*& *self |-> r &*& *p |-> n &*&
                children(alloc_id, p, h, start, end, drop(start, Array_elems(n.edges))) &*&
                orphans::<K, V>(alloc_id, h, end, end, drop(end, Array_elems(n.edges))) &*& [q]lifetime_token(alloc_id.lft);
            @*/
            //@ open orphans(_, _, _, _, _);
            //@ std::ptr::NonNull_Sized_as_ptr(r.node);
            //@ open_points_to(p);
            //@ drop_n_plus_one(i, Array_elems(n.edges));
            // VF: `debug_assert!(i <= self.len())`, written out so that the ghost code is only there when the reference is.
            if cfg!(debug_assertions) {
                //@ let self_ref = precreate_ref(self);
                //@ init_ref_readonly(self_ref, 1/2);
                assert!(i <= self.len());
                //@ end_ref_readonly(self_ref);
            }
            //@ close_points_to(p);
            // ignore-tidy-undocumented-unsafe
            unsafe { new_internal_edge__VeriFast_wrapper(self.reborrow_mut(), i) }.correct_parent_link();
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
            //@ children_snoc(p, start, i, Array_elems(n.edges));
        }
        //@ open orphans(_, _, _, _, _);
    }

    /*VF*/unsafe fn correct_all_childrens_parent_links(&mut self)
    /*@
    req *self |-> ?r &*& 1 <= r.height &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> ?n &*& LeafNode_wf(n.data) == true &*&
        orphans::<K, V>(?alloc_id, ?h, 0, n.data.len + 1, Array_elems(n.edges)) &*& [?q]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens *self |-> r &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> n &*&
        children(alloc_id, r.node.as_ptr() as *InternalNode<K, V>, h, 0, n.data.len + 1, Array_elems(n.edges)) &*&
        [q]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ let p = r.node.as_ptr() as *InternalNode<K, V>;
        //@ std::ptr::NonNull_Sized_as_ptr(r.node);
        //@ open_points_to(p);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_readonly(self_ref, 1/2);
        let len = self.len();
        //@ end_ref_readonly(self_ref);
        //@ close_points_to(p);
        // ignore-tidy-undocumented-unsafe
        unsafe { self.correct_childrens_parent_links__VeriFast_specialized_RangeInclusive(0..=len) };
    }
}

impl<'a, K: 'a, V: 'a> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> {
    /// Sets the node's link to its parent edge,
    /// without invalidating other references to the node.
    /*VF*/unsafe fn set_parent_link(&mut self, parent: NonNull<InternalNode<K, V>>, parent_idx: usize)
    /*@
    req *self |-> ?r &*& subtree(?alloc_id, r.node.as_ptr(), ?h, _, _) &*& [?q]lifetime_token(alloc_id.lft) &*& parent_idx <= 11;
    @*/
    /*@
    ens *self |-> r &*& subtree(alloc_id, r.node.as_ptr(), h, Option::Some(parent), MaybeUninit::new(parent_idx as u16)) &*&
        [q]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ std::ptr::NonNull_Sized_as_ptr(r.node);
        //@ subtree_focus(r.node.as_ptr(), q);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_readonly(self_ref, 1/2);
        let leaf = Self::as_leaf_ptr(self);
        //@ end_ref_readonly(self_ref);
        //@ LeafNode_limits(leaf);
        //@ open_points_to(leaf);
        // ignore-tidy-undocumented-unsafe
        unsafe { (*leaf).parent = Some(parent) };
        // ignore-tidy-undocumented-unsafe
        unsafe { (*leaf).parent_idx.write(parent_idx as u16) };
        //@ end_ref_mut_::<MaybeUninit<u16>>();
        //@ close_points_to(leaf);
        //@ subtree_unfocus(leaf);
    }
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::LeafOrInternal> {
    /// Clears the root's link to its parent edge.
    /*VF*/unsafe fn clear_parent_link(&mut self)
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?c;
    //@ ens *self |-> r &*& *r.node.as_ptr() |-> ?c1 &*& c1.parent == Option::None &*& c1.parent_idx == c.parent_idx &*& c1.len == c.len &*& c1.keys == c.keys &*& c1.vals == c.vals;
    {
        //@ std::ptr::NonNull_Sized_as_ptr(r.node);

        let mut root_node = self.borrow_mut();
        //@ end_ref_mut_::<NodeRef<marker::Owned, K, V, marker::LeafOrInternal>>();
        let leaf = root_node.as_leaf_mut();
        //@ open_points_to(leaf);
        leaf.parent = None;
        //@ close_points_to(leaf);
        //@ end_ref_mut(leaf);

    }
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::LeafOrInternal> {
    /// Returns a new owned tree, with its own root node that is initially empty.
    pub(super) /*VF*/unsafe fn new<A: AllocatorClone>(alloc: A) -> Self {
        NodeRef::new_leaf(alloc).forget_type()
    }

    /// Adds a new internal node with a single edge pointing to the previous root node,
    /// make that new node the root node, and return it. This increases the height by 1
    /// and is the opposite of `pop_internal_level`.
    pub(super) /*VF*/unsafe fn push_internal_level<A: AllocatorClone>(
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
    pub(super) /*VF*/unsafe fn pop_internal_level<A: AllocatorClone>(&mut self, /*VF*/mut alloc: A)
    /*@
    req thread_token(?t) &*& Allocator(t, alloc, ?alloc_id) &*& [?q]lifetime_token(alloc_id.lft) &*&
        *self |-> ?r &*& root_to_pop(alloc_id, r.node.as_ptr(), r.height, ?child, ?c);
    @*/
    // The caller keeps everything else: what is below the first child, and the other children, if any ("no cleanup is done").
    /*@
    ens thread_token(t) &*& [q]lifetime_token(alloc_id.lft) &*&
        *self |-> ?r1 &*& 0 < r.height &*& r1.height == r.height - 1 &*& r1.node == child &*& *child.as_ptr() |-> ?c1 &*&
        c1.parent == Option::None &*& c1.parent_idx == c.parent_idx &*& c1.len == c.len &*& c1.keys == c.keys &*& c1.vals == c.vals;
    @*/

    {
        //@ open_points_to(self);
        assert!(self.height > 0);

        let top = self.node;
        //@ let p = top.as_ptr() as *InternalNode<K, V>;
        //@ close_points_to(self);

        // SAFETY: we asserted to be internal.
        let mut internal_self = unsafe { self.borrow_mut().cast_to_internal_unchecked() };
        //@ end_ref_mut_::<NodeRef<marker::Owned, K, V, marker::LeafOrInternal>>();
        //@ open root_to_pop(alloc_id, top.as_ptr(), r.height, child, c);
        //@ open_points_to_at_lft(p, q);
        let internal_node = internal_self.as_internal_mut();
        //@ let np = internal_node as *InternalNode<K, V>;
        //@ open_points_to(np);
        //@ let edges = &(*np).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;


        //@ array_focus(edges, 0);
        //@ let edge_ref = precreate_ref(edges);
        //@ init_ref_readonly(edge_ref, 1/2);
        //@ open_points_to(self);
        // SAFETY: the first edge is always initialized.
        self.node = unsafe { internal_node.edges[0].assume_init_read() };
        //@ end_ref_readonly(edge_ref);
        //@ array_unfocus(edges, 0);
        self.height -= 1;
        //@ close_points_to(self);
        //@ close_points_to(np);
        //@ end_ref_mut(np);
        //@ close_points_to_at_lft(p);
        self.clear_parent_link();

        //@ open points_to_at_lft(alloc_id.lft, p, _);
        //@ to_u8s__at_lft(p);
        //@ std::ptr::NonNull_Sized_as_ptr(top);
        //@ let alloc_ref = precreate_ref(&alloc);
        //@ let k1 = begin_lifetime();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ let_lft 'a = k1;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
            alloc.deallocate/*@::<A, 'a>@*/(top.cast(), Layout::new::<InternalNode<K, V>>());
            //@ leak Allocator(_, _, _);
        }
        //@ end_lifetime(k1);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        //@ std::alloc::Allocator_to_own(alloc);
    }
}

impl<K, V, Type> NodeRef<marker::Owned, K, V, Type> {
    /// Mutably borrows the owned root node. Unlike `reborrow_mut`, this is safe
    /// because the return value cannot be used to destroy the root, and there
    /// cannot be other references to the tree.
    pub(super) /*VF*/unsafe fn borrow_mut(&mut self) -> NodeRef<marker::Mut<'_>, K, V, Type>
    //@ req *self |-> ?r;
    //@ ens *self |-> r &*& result.height == r.height &*& result.node == r.node;
    {
        //@ open_points_to(self);
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
        //@ close_points_to(self);
    }

    /// Slightly mutably borrows the owned root node.
    pub(super) /*VF*/unsafe fn borrow_valmut(&mut self) -> NodeRef<marker::ValMut<'_>, K, V, Type> {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Irreversibly transitions to a reference that permits traversal and offers
    /// destructive methods and little else.
    pub(super) /*VF*/unsafe fn into_dying(self) -> NodeRef<marker::Dying, K, V, Type> {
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
    ) -> Handle<NodeRef<marker::Mut<'b>, K, V, marker::Leaf>, marker::KV>
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?n &*& LeafNode_wf(n) == true;
    /*@
    ens *self |-> r &*& *r.node.as_ptr() |-> ?n1 &*& LeafNode_wf(n1) == true &*& n.len < 11 &*& n1.len == n.len + 1 &*&
        n1.parent == n.parent &*& n1.parent_idx == n.parent_idx &*&
        Array_elems(n1.keys) == put(Array_elems(n.keys), n.len, MaybeUninit::new(key)) &*&
        Array_elems(n1.vals) == put(Array_elems(n.vals), n.len, MaybeUninit::new(val)) &*&
        result.node.node == r.node &*& result.node.height == r.height &*& result.idx == n.len;
    @*/
    {
        //@ let p = r.node.as_ptr();
        let len = self.len_mut();
        //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>>();
        let idx = usize::from(*len);
        assert!(idx < CAPACITY);
        *len += 1;
        //@ end_len_mut::<K, V>(len);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let key_area = self.key_area_mut__VeriFast_specialized_usize(idx); // VF: split, to put ghost commands between the two calls
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>>();
            //@ assert leaf_no_keys::<K, V>(_, ?ks, _, _);
            //@ close elem_lent::<K>(ks as *MaybeUninit<K>, idx, Array_elems(n.keys), key_area);
            key_area.write(key);
            //@ end_ref_mut_::<MaybeUninit<K>>();
            //@ end_key_area_mut::<K, V>(key_area, idx);
            let val_area = self.val_area_mut__VeriFast_specialized_usize(idx);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>>();
            //@ assert leaf_no_vals::<K, V>(_, ?vs, _, _);
            //@ close elem_lent::<V>(vs as *MaybeUninit<V>, idx, Array_elems(n.vals), val_area);
            val_area.write(val);
            //@ end_ref_mut_::<MaybeUninit<V>>();
            //@ end_val_area_mut::<K, V>(val_area, idx);
            //@ inited_put(Array_elems(n.keys), idx, key);
            //@ inited_put(Array_elems(n.vals), idx, val);
            //@ open_points_to(p);
            //@ open_points_to(self);
            Handle::new_kv(
                NodeRef { height: self.height, node: self.node, _marker: PhantomData },
                idx,
            )
            //@ close_points_to(p);
            //@ close_points_to(self);
        }
    }

    /// Adds a key-value pair to the end of the node, and returns
    /// the mutable reference of the inserted value.
    pub(super) /*VF*/unsafe fn push(&mut self, key: K, val: V) -> *mut V
    //@ req *self |-> ?r &*& *r.node.as_ptr() |-> ?n &*& LeafNode_wf(n) == true;
    /*@
    ens *self |-> r &*& leaf_no_vals::<K, V>(_, ?vs, r.node.as_ptr(), ?n1) &*& LeafNode_wf(n1) == true &*& n.len < 11 &*& n1.len == n.len + 1 &*&
        n1.parent == n.parent &*& n1.parent_idx == n.parent_idx &*&
        Array_elems(n1.keys) == put(Array_elems(n.keys), n.len, MaybeUninit::new(key)) &*&
        Array_elems(n1.vals) == put(Array_elems(n.vals), n.len, MaybeUninit::new(val)) &*&
        elem_lent::<V>(vs as *MaybeUninit<V>, n.len, Array_elems(n1.vals), ?e) &*& ref_mut_end_token::<V>(result, e as *V) &*& *result |-> val;
    @*/
    {
        // SAFETY: The unbound handle is no longer accessible.
        unsafe {
            //@ open_points_to(r.node.as_ptr()); // for the length of the array
            //@ close_points_to(r.node.as_ptr());
            let handle = self.push_with_handle(key, val); // VF: split, to put a ghost command between the two calls
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>>();
            //@ assert *r.node.as_ptr() |-> ?n1;
            //@ inited_nth(Array_elems(n1.vals), n1.len, n.len);
            //@ nth_put(Array_elems(n.vals), n.len, MaybeUninit::new(val), n.len);
            handle.into_val_mut()
        }
    }
}

impl<'a, K: 'a, V: 'a> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// Adds a key-value pair, and an edge to go to the right of that pair,
    /// to the end of the node.
    pub(super) /*VF*/unsafe fn push(&mut self, key: K, val: V, edge: Root<K, V>)
    /*@
    req *self |-> ?r &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> ?n &*& LeafNode_wf(n.data) == true &*& 1 <= r.height &*&
        subtree(?alloc_id, edge.node.as_ptr(), edge.height, _, _) &*& [?q]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens *self |-> r &*& *(r.node.as_ptr() as *InternalNode<K, V>) |-> ?n1 &*& LeafNode_wf(n1.data) == true &*&
        n.data.len < 11 &*& n1.data.len == n.data.len + 1 &*& edge.height == r.height - 1 &*&
        n1.data.parent == n.data.parent &*& n1.data.parent_idx == n.data.parent_idx &*&
        Array_elems(n1.data.keys) == put(Array_elems(n.data.keys), n.data.len, MaybeUninit::new(key)) &*&
        Array_elems(n1.data.vals) == put(Array_elems(n.data.vals), n.data.len, MaybeUninit::new(val)) &*&
        Array_elems(n1.edges) == put(Array_elems(n.edges), n.data.len + 1, MaybeUninit::new(edge.node)) &*&
        subtree(alloc_id, edge.node.as_ptr(), edge.height,
            Option::Some(NonNull::new(r.node.as_ptr() as *InternalNode<K, V>)), MaybeUninit::new((n.data.len + 1) as u16)) &*&
        [q]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ let p = r.node.as_ptr() as *InternalNode<K, V>;
        //@ let l = r.node.as_ptr();
        //@ std::ptr::NonNull_Sized_as_ptr(r.node);
        //@ open_points_to(self);
        assert!(edge.height == self.height - 1);
        //@ close_points_to(self);

        //@ open_points_to(p);
        //@ close_points_to(l);
        let len = self.len_mut();
        //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
        let idx = usize::from(*len);
        assert!(idx < CAPACITY);
        *len += 1;
        //@ end_len_mut::<K, V>(len);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let key_area = self.key_area_mut__VeriFast_specialized_usize(idx); // VF: split, to put ghost commands between the two calls
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
            //@ assert leaf_no_keys::<K, V>(_, ?ks, _, _);
            //@ close elem_lent::<K>(ks as *MaybeUninit<K>, idx, Array_elems(n.data.keys), key_area);
            key_area.write(key);
            //@ end_ref_mut_::<MaybeUninit<K>>();
            //@ end_key_area_mut::<K, V>(key_area, idx);
            let val_area = self.val_area_mut__VeriFast_specialized_usize(idx);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
            //@ assert leaf_no_vals::<K, V>(_, ?vs, _, _);
            //@ close elem_lent::<V>(vs as *MaybeUninit<V>, idx, Array_elems(n.data.vals), val_area);
            val_area.write(val);
            //@ end_ref_mut_::<MaybeUninit<V>>();
            //@ end_val_area_mut::<K, V>(val_area, idx);
            //@ inited_put(Array_elems(n.data.keys), idx, key);
            //@ inited_put(Array_elems(n.data.vals), idx, val);
            //@ open_points_to(l);
            //@ close_points_to(p);
            let edge_area = self.edge_area_mut__VeriFast_specialized_usize(idx + 1);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
            //@ assert internal_no_edges::<K, V>(_, ?es, _, _);
            //@ close edge_lent::<K, V>(es as *MaybeUninit<NonNull<LeafNode<K, V>>>, idx + 1, Array_elems(n.edges), edge_area);
            edge_area.write(edge.node);
            //@ end_ref_mut_::<MaybeUninit<NonNull<LeafNode<K, V>>>>();
            //@ end_edge_area_mut::<K, V>(edge_area, idx + 1);
            //@ nth_put(Array_elems(n.edges), idx + 1, MaybeUninit::new(edge.node), idx + 1);
            //@ open_points_to(p);
            let node = self.reborrow_mut(); // VF: split, to end the reference to `self`
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>>();
            let handle = Handle::new_edge(node, idx + 1);
            //@ close_points_to(p);
            handle.correct_parent_link();
        }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Leaf> {
    /// Removes any static information asserting that this node is a `Leaf` node.
    pub(super) /*VF*/unsafe fn forget_type(self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal> {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Removes any static information asserting that this node is an `Internal` node.
    pub(super) /*VF*/unsafe fn forget_type(self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal> {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::LeafOrInternal> {
    /// Checks whether a node is an `Internal` node or a `Leaf` node.
    pub(super) /*VF*/unsafe fn force(
        self,
    ) -> ForceResult<
        NodeRef<BorrowType, K, V, marker::Leaf>,
        NodeRef<BorrowType, K, V, marker::Internal>,
    >
    //@ req true;
    /*@
    ens match result {
            ForceResult::Leaf(leaf) => self.height == 0 &*& leaf.height == self.height &*& leaf.node == self.node,
            ForceResult::Internal(internal) => self.height != 0 &*& internal.height == self.height &*& internal.node == self.node
        };
    @*/
    {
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
    unsafe fn cast_to_internal_unchecked(self) -> NodeRef<marker::Mut<'a>, K, V, marker::Internal>
    //@ req 0 < self.height;
    //@ ens result.height == self.height &*& result.node == self.node;
    {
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
    pub(super) /*VF*/unsafe fn into_node(self) -> Node {
        self.node
    }

    /// Returns the position of this handle in the node.
    pub(super) /*VF*/unsafe fn idx(&self) -> usize {
        self.idx
    }
}

impl<BorrowType, K, V, NodeType> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV> {
    /// Creates a new handle to a key-value pair in `node`.
    /// Unsafe because the caller must ensure that `idx < node.len()`.
    pub(super) unsafe fn new_kv(/*@~mut@*/ node: NodeRef<BorrowType, K, V, NodeType>, idx: usize) -> Self
    //@ req [?g](*node.node.as_ptr()).len |-> ?n &*& idx < n;
    //@ ens [g](*node.node.as_ptr()).len |-> n &*& result.node == node &*& result.idx == idx;
    {
        if cfg!(debug_assertions) {
            //@ let tracked_ref = precreate_ref(&node);
            //@ init_ref_readonly(tracked_ref, 1/2);
            assert!(idx < node.len());
            //@ end_ref_readonly(tracked_ref);
        }

        Handle { node, idx, _marker: PhantomData }
        //@ close_points_to(&node);
    }

    pub(super) /*VF*/unsafe fn left_edge(self) -> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::Edge>
    //@ req [?g](*self.node.node.as_ptr()).len |-> ?n &*& self.idx < n;
    //@ ens [g](*self.node.node.as_ptr()).len |-> n &*& result.node == self.node &*& result.idx == self.idx;
    {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node, self.idx) }
    }

    pub(super) /*VF*/unsafe fn right_edge(self) -> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::Edge>
    //@ req [?g](*self.node.node.as_ptr()).len |-> ?n &*& 0 <= self.idx &*& self.idx < n;
    //@ ens [g](*self.node.node.as_ptr()).len |-> n &*& result.node == self.node &*& result.idx == self.idx + 1;
    {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node, self.idx + 1) }
    }
}

impl<BorrowType, K, V, NodeType, HandleType> PartialEq
    for Handle<NodeRef<BorrowType, K, V, NodeType>, HandleType>
{
    fn eq(&self, other: &Self) -> bool {
        let Self { node, idx, _marker } = self;
        (/*VF*/unsafe { node.eq(&other.node) }) && *idx == other.idx
    }
}

impl<BorrowType, K, V, NodeType, HandleType>
    Handle<NodeRef<BorrowType, K, V, NodeType>, HandleType>
{
    /// Temporarily takes out another immutable handle on the same location.
    pub(super) /*VF*/unsafe fn reborrow(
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
    pub(super) /*VF*/unsafe fn dormant(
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
    pub(super) unsafe fn new_edge(/*@~mut@*/ node: NodeRef<BorrowType, K, V, NodeType>, idx: usize) -> Self
    //@ req [?g](*node.node.as_ptr()).len |-> ?n &*& idx <= n;
    //@ ens [g](*node.node.as_ptr()).len |-> n &*& result.node == node &*& result.idx == idx;
    {
        if cfg!(debug_assertions) {
            //@ let tracked_ref = precreate_ref(&node);
            //@ init_ref_readonly(tracked_ref, 1/2);
            assert!(idx <= node.len());
            //@ end_ref_readonly(tracked_ref);
        }

        Handle { node, idx, _marker: PhantomData }
        //@ close_points_to(&node);
    }

    pub(super) /*VF*/unsafe fn left_kv(
        self,
    ) -> Result<Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV>, Self>
    //@ req [?g](*self.node.node.as_ptr()).len |-> ?n &*& 0 <= self.idx &*& self.idx <= n;
    /*@
    ens [g](*self.node.node.as_ptr()).len |-> n &*&
        match result {
            Result::Ok(kv) => 0 < self.idx &*& kv.node == self.node &*& kv.idx == self.idx - 1,
            Result::Err(e) => self.idx == 0 &*& e == self
        };
    @*/
    {
        if self.idx > 0 {
            // ignore-tidy-undocumented-unsafe
            Ok(unsafe { Handle::new_kv(self.node, self.idx - 1) })
        } else {
            Err(self)
        }
    }

    pub(super) /*VF*/unsafe fn right_kv(
        /*@~mut@*/ self,
    ) -> Result<Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV>, Self>
    //@ req [?g](*self.node.node.as_ptr()).len |-> ?n &*& 0 <= self.idx &*& self.idx <= n;
    /*@
    ens [g](*self.node.node.as_ptr()).len |-> n &*&
        match result {
            Result::Ok(kv) => self.idx < n &*& kv.node == self.node &*& kv.idx == self.idx,
            Result::Err(e) => self.idx == n &*& e == self
        };
    @*/
    {
        //@ open_points_to(&self);
        //@ close_points_to(&self.node);
        //@ points_to_limits(&self.node);
        //@ let tracked_ref = precreate_ref(&self.node);
        //@ init_ref_readonly(tracked_ref, 1/2);
        if self.idx < self.node.len() {
            //@ end_ref_readonly(tracked_ref);
            // ignore-tidy-undocumented-unsafe
            Ok(unsafe { Handle::new_kv(self.node, self.idx) })
            //@ close_points_to(&self);
        } else {
            //@ end_ref_readonly(tracked_ref);
            Err(self)
            //@ close_points_to(&self);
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
    /*VF*/unsafe fn insert<A: AllocatorClone>(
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
    /*VF*/unsafe fn correct_parent_link(/*@~mut@*/ self)
    /*@
    req *(self.node.node.as_ptr() as *InternalNode<K, V>) |-> ?n &*& 1 <= self.node.height &*&
        0 <= self.idx &*& self.idx <= n.data.len &*& n.data.len <= 11 &*&
        nth(self.idx, Array_elems(n.edges)).inner() == some(?child_) &*&
        subtree(?alloc_id, child_.as_ptr(), ?h, _, _) &*& [?q]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens *(self.node.node.as_ptr() as *InternalNode<K, V>) |-> n &*&
        subtree(alloc_id, child_.as_ptr(), h,
            Option::Some(NonNull::new(self.node.node.as_ptr() as *InternalNode<K, V>)), MaybeUninit::new(self.idx as u16)) &*&
        [q]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ open_points_to(&self);
        //@ close_points_to(&self.node);
        //@ points_to_limits(&self.node);
        // Create backpointer without invalidating other references to the node.
        // ignore-tidy-undocumented-unsafe
        //@ let tracked_ref = precreate_ref(&self.node);
        //@ init_ref_readonly(tracked_ref, 1/2);
        let ptr = unsafe { NonNull::new_unchecked(NodeRef::as_internal_ptr(&self.node)) };
        //@ end_ref_readonly(tracked_ref);
        //@ std::ptr::NonNull_new_as_ptr(ptr);
        let idx = self.idx;
        //@ open_points_to(&self.node);
        //@ let parent = ptr.as_ptr();
        //@ open_points_to(parent);
        let mut child = self.descend();
        //@ close_points_to(parent, 1);
        child.set_parent_link(ptr, idx);
        //@ close_points_to(&self);
    }
}

impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::Edge> {
    /// Inserts a new key-value pair and an edge that will go to the right of that new pair
    /// between this edge and the key-value pair to the right of this edge. This method assumes
    /// that there is enough space in the node for the new pair to fit.
    /*VF*/unsafe fn insert_fit(&mut self, key: K, val: V, edge: Root<K, V>) {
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
    /*VF*/unsafe fn insert<A: AllocatorClone>(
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
    pub(super) /*VF*/unsafe fn insert_recursing<A: AllocatorClone>(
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
    pub(super) /*VF*/unsafe fn descend(/*@~mut@*/ self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal>
    /*@
    req [?f](&(*(self.node.node.as_ptr() as *InternalNode<K, V>)).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>)[..12] |-> ?edges &*&
        1 <= self.node.height &*& 0 <= self.idx &*& self.idx < 12 &*& nth(self.idx, edges).inner() == some(?child);
    @*/
    /*@
    ens [f](&(*(self.node.node.as_ptr() as *InternalNode<K, V>)).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>)[..12] |-> edges &*&
        result.node == child &*& result.height == self.node.height - 1;
    @*/
    {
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
        //@ open_points_to(&self);
        //@ let i = self.idx;
        //@ close_points_to(&self.node);
        //@ points_to_limits(&self.node);
        //@ let tracked_ref = precreate_ref(&self.node);
        //@ init_ref_readonly(tracked_ref, 1/2);
        let parent_ptr = NodeRef::as_internal_ptr(&self.node);
        //@ end_ref_readonly(tracked_ref);
        //@ array_to_Array(&(*parent_ptr).edges);
        //@ points_to_limits(&(*parent_ptr).edges);
        //@ let edges_ref = precreate_ref(&(*parent_ptr).edges);
        //@ init_ref_readonly(edges_ref, 1/2);
        //@ open_ref_initialized_Array_elem(edges_ref, i, 1/2);
        //@ Array_to_array(edges_ref);
        //@ array_focus_half(edges_ref as *MaybeUninit<NonNull<LeafNode<K, V>>>, i);
        // ignore-tidy-undocumented-unsafe
        let node = unsafe { (*parent_ptr).edges.get_unchecked(self.idx).assume_init_read() };
        //@ array_unfocus(edges_ref as *MaybeUninit<NonNull<LeafNode<K, V>>>, i);
        //@ array_to_Array(edges_ref);
        //@ close_ref_initialized_Array_elem(edges_ref, i);
        //@ end_ref_readonly(edges_ref);
        //@ Array_to_array(&(*parent_ptr).edges);
        NodeRef { node, height: self.node.height - 1, _marker: PhantomData }
        //@ close_points_to(&self);
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Immut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) /*VF*/unsafe fn into_kv(/*@~mut@*/ self) -> (&'a K, &'a V)














    {
        //@ open_points_to(&self);
        //@ let p = self.node.node.as_ptr();
        //@ let i = self.idx;
        //@ close_points_to(&self.node);
        //@ points_to_limits(&self.node);
        //@ open_points_to(p);
        if cfg!(debug_assertions) {
            //@ let tracked_ref = precreate_ref(&self.node);
            //@ init_ref_readonly(tracked_ref, 1/2);
            assert!(self.idx < self.node.len());
            //@ end_ref_readonly(tracked_ref);
        }
        //@ close_points_to(p, f);
        let leaf = self.node.into_leaf();
        //@ LeafNode_limits(leaf);
        //@ open_points_to(leaf);
        // VF: a new reference for each of the two fields; nothing is derived from the reference to the whole node (G318)
        //@ array_to_Array(&(*leaf).keys);
        //@ let keys_ref = precreate_ref(&(*leaf).keys);
        //@ init_ref_readonly(keys_ref, 1/2);
        //@ open_ref_initialized_Array_elem(keys_ref, i, 1/2);
        //@ Array_to_array(keys_ref);
        //@ array_focus_half(keys_ref as *MaybeUninit<K>, i);
        // ignore-tidy-undocumented-unsafe
        let k = unsafe { leaf.keys.get_unchecked(self.idx).assume_init_ref() };
        //@ array_unfocus(keys_ref as *MaybeUninit<K>, i);
        //@ array_to_Array(keys_ref);
        //@ array_to_Array(&(*leaf).vals);
        //@ let vals_ref = precreate_ref(&(*leaf).vals);
        //@ init_ref_readonly(vals_ref, 1/2);
        //@ open_ref_initialized_Array_elem(vals_ref, i, 1/2);
        //@ Array_to_array(vals_ref);
        //@ array_focus_half(vals_ref as *MaybeUninit<V>, i);
        // ignore-tidy-undocumented-unsafe
        let v = unsafe { leaf.vals.get_unchecked(self.idx).assume_init_ref() };
        //@ array_unfocus(vals_ref as *MaybeUninit<V>, i);
        //@ array_to_Array(vals_ref);
        //@ close elem_ref::<K>(keys_ref, i);
        //@ close elem_ref::<V>(vals_ref, i);
        //@ close kv_refs::<K, V>(leaf, keys_ref, vals_ref, i, f/2, n);
        //@ close_points_to(&self);
        ((k), (v)) // VF: the parentheses make VeriFast use `reborrow_ref` instead of `reborrow_ref_implicit`
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) /*VF*/unsafe fn key_mut(&mut self) -> &mut K
    /*@
    req *self |-> ?h &*& *h.node.node.as_ptr() |-> ?n &*& 0 <= h.idx &*& h.idx < n.len &*& n.len <= 11 &*&
        nth(h.idx, Array_elems(n.keys)).inner() == some(?key);
    @*/
    /*@
    ens *self |-> h &*& leaf_no_keys::<K, V>(_, ?ks, h.node.node.as_ptr(), n) &*& elem_lent::<K>(ks as *MaybeUninit<K>, h.idx, Array_elems(n.keys), ?e) &*&
        ref_mut_end_token::<MaybeUninit<K>>(?e2, e) &*& ref_mut_end_token::<K>(result, e2 as *K) &*& *result |-> key;
    @*/
    {
        //@ open_points_to(self);
        //@ close_points_to(&(*self).node);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let area = self.node.key_area_mut__VeriFast_specialized_usize(self.idx);
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, NodeType>>();
            //@ assert leaf_no_keys::<K, V>(_, ?ks, _, _);
            //@ close elem_lent::<K>(ks as *MaybeUninit<K>, h.idx, Array_elems(n.keys), area);
            let res = area.assume_init_mut();
            //@ assert ref_mut_end_token::<MaybeUninit<K>>(?e2, area);
            //@ std::mem::open_MaybeUninit(e2);
            //@ close_points_to(self);
            res
        }
    }

    pub(super) /*VF*/unsafe fn into_val_mut(/*@~mut@*/ self) -> &'a mut V
    /*@
    req *self.node.node.as_ptr() |-> ?n &*& 0 <= self.idx &*& self.idx < n.len &*& n.len <= 11 &*&
        nth(self.idx, Array_elems(n.vals)).inner() == some(?v);
    @*/
    /*@
    ens leaf_no_vals::<K, V>(_, ?vs, self.node.node.as_ptr(), n) &*& elem_lent::<V>(vs as *MaybeUninit<V>, self.idx, Array_elems(n.vals), ?e) &*&
        ref_mut_end_token::<V>(result, e as *V) &*& *result |-> v;
    @*/
    {
        //@ open_points_to(&self);
        //@ let p = self.node.node.as_ptr();
        //@ let i = self.idx;
        //@ close_points_to(&self.node);
        //@ points_to_limits(&self.node);
        //@ open_points_to(p);
        if cfg!(debug_assertions) {
            //@ let tracked_ref = precreate_ref(&self.node);
            //@ init_ref_readonly(tracked_ref, 1/2);
            assert!(self.idx < self.node.len());
            //@ end_ref_readonly(tracked_ref);
        }
        //@ close_points_to(p);
        let leaf = self.node.into_leaf_mut();
        //@ let lf = leaf as *LeafNode<K, V>;
        //@ LeafNode_limits(lf);
        //@ open_points_to(lf);
        //@ array_to_Array(&(*lf).vals);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let vals: &mut [MaybeUninit<V>] = &mut leaf.vals; // VF: split here and below, for ghost commands between the new references
            //@ assert ref_mut_end_token::<[MaybeUninit<V>; 11]>(?vs, &(*lf).vals);
            //@ Array_to_array(vs);
            //@ array_valid(vs as *MaybeUninit<V>);
            let val = vals.get_unchecked_mut(self.idx);
            //@ array_focus(vs as *MaybeUninit<V>, i);
            let res = val.assume_init_mut();
            //@ assert ref_mut_end_token::<MaybeUninit<V>>(?e, vs as *MaybeUninit<V> + i);
            //@ std::mem::open_MaybeUninit(e);
            //@ close leaf_no_vals::<K, V>(lf, vs, p, n);
            //@ close elem_lent::<V>(vs as *MaybeUninit<V>, i, Array_elems(n.vals), e);
            //@ close_points_to(&self);
            res
        }
    }

    pub(super) /*VF*/unsafe fn into_kv_mut(/*@~mut@*/ self) -> (&'a mut K, &'a mut V)
    /*@
    req *self.node.node.as_ptr() |-> ?n &*& 0 <= self.idx &*& self.idx < n.len &*& n.len <= 11 &*&
        nth(self.idx, Array_elems(n.keys)).inner() == some(?key_) &*&
        nth(self.idx, Array_elems(n.vals)).inner() == some(?val_);
    @*/
    /*@
    ens leaf_no_kv::<K, V>(_, ?ks, ?vs, self.node.node.as_ptr(), n) &*&
        elem_lent::<K>(ks as *MaybeUninit<K>, self.idx, Array_elems(n.keys), ?ke) &*& ref_mut_end_token::<K>(result.0, ?k1) &*& ref_mut_end_token::<K>(k1, ke as *K) &*& *result.0 |-> key_ &*&
        elem_lent::<V>(vs as *MaybeUninit<V>, self.idx, Array_elems(n.vals), ?ve) &*& ref_mut_end_token::<V>(result.1, ?v1) &*& ref_mut_end_token::<V>(v1, ve as *V) &*& *result.1 |-> val_;
    @*/
    {
        //@ open_points_to(&self);
        //@ let p = self.node.node.as_ptr();
        //@ let i = self.idx;
        //@ close_points_to(&self.node);
        //@ points_to_limits(&self.node);
        //@ open_points_to(p);
        if cfg!(debug_assertions) {
            //@ let tracked_ref = precreate_ref(&self.node);
            //@ init_ref_readonly(tracked_ref, 1/2);
            assert!(self.idx < self.node.len());
            //@ end_ref_readonly(tracked_ref);
        }
        //@ close_points_to(p);
        let leaf = self.node.into_leaf_mut();
        //@ let lf = leaf as *LeafNode<K, V>;
        //@ LeafNode_limits(lf);
        //@ open_points_to(lf);
        //@ array_to_Array(&(*lf).keys);
        //@ array_to_Array(&(*lf).vals);
        // ignore-tidy-undocumented-unsafe
        let k = unsafe {
            let keys: &mut [MaybeUninit<K>] = &mut leaf.keys; // VF: split here and below, for ghost commands between the new references
            //@ assert ref_mut_end_token::<[MaybeUninit<K>; 11]>(?ks, &(*lf).keys);
            //@ Array_to_array(ks);
            //@ array_valid(ks as *MaybeUninit<K>);
            let key_area = keys.get_unchecked_mut(self.idx);
            //@ array_focus(ks as *MaybeUninit<K>, i);
            let key = key_area.assume_init_mut();
            //@ assert ref_mut_end_token::<MaybeUninit<K>>(?ke, ks as *MaybeUninit<K> + i);
            //@ std::mem::open_MaybeUninit(ke);
            //@ close elem_lent::<K>(ks as *MaybeUninit<K>, i, Array_elems(n.keys), ke);
            key
        };
        // ignore-tidy-undocumented-unsafe
        let v = unsafe {
            let vals: &mut [MaybeUninit<V>] = &mut leaf.vals;
            //@ assert ref_mut_end_token::<[MaybeUninit<V>; 11]>(?vs, &(*lf).vals);
            //@ Array_to_array(vs);
            //@ array_valid(vs as *MaybeUninit<V>);
            let val_area = vals.get_unchecked_mut(self.idx);
            //@ array_focus(vs as *MaybeUninit<V>, i);
            let val = val_area.assume_init_mut();
            //@ assert ref_mut_end_token::<MaybeUninit<V>>(?ve, vs as *MaybeUninit<V> + i);
            //@ std::mem::open_MaybeUninit(ve);
            //@ close elem_lent::<V>(vs as *MaybeUninit<V>, i, Array_elems(n.vals), ve);
            val
        };
        //@ close leaf_no_kv::<K, V>(lf, ks, vs, p, n);
        //@ close_points_to(&self);
        (k, v)
    }
}

impl<'a, K, V, NodeType> Handle<NodeRef<marker::ValMut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) /*VF*/unsafe fn into_kv_valmut(self) -> (&'a K, &'a mut V)
    /*@
    req 0 <= self.idx &*& self.idx < 11 &*& kv_places::<K, V>(self.node.node.as_ptr()) == true &*&
        [?f](*(&(*self.node.node.as_ptr()).keys as *MaybeUninit<K> + self.idx) |-> ?mk) &*& mk.inner() == some(?key_) &*&
        *(&(*self.node.node.as_ptr()).vals as *MaybeUninit<V> + self.idx) |-> ?mv &*& mv.inner() == some(?val_);
    @*/
    /*@
    ens [f/2](*(&(*self.node.node.as_ptr()).keys as *MaybeUninit<K> + self.idx) |-> mk) &*& key_lent::<K>(&(*self.node.node.as_ptr()).keys as *MaybeUninit<K> + self.idx, ?kr, f/2, mk) &*&
        result.0 == kr as *K &*& ref_initialized::<K>(result.0) &*& ref_mut_end_token::<MaybeUninit<V>>(?ve, &(*self.node.node.as_ptr()).vals as *MaybeUninit<V> + self.idx) &*&
        ref_mut_end_token::<V>(result.1, ?v1) &*& ref_mut_end_token::<V>(v1, ve as *V) &*& *result.1 |-> val_;
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        unsafe { self.node.into_key_val_mut_at(self.idx) }
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) /*VF*/unsafe fn kv_mut(&mut self) -> (&mut K, &mut V)
    /*@
    req *self |-> ?h &*& *h.node.node.as_ptr() |-> ?n &*& 0 <= h.idx &*& h.idx < n.len &*& n.len <= 11 &*&
        nth(h.idx, Array_elems(n.keys)).inner() == some(?key_) &*&
        nth(h.idx, Array_elems(n.vals)).inner() == some(?val_);
    @*/
    /*@
    ens *self |-> h &*& leaf_no_kv::<K, V>(_, ?ks, ?vs, h.node.node.as_ptr(), n) &*&
        elem_lent::<K>(ks as *MaybeUninit<K>, h.idx, Array_elems(n.keys), ?ke) &*& ref_mut_end_token::<K>(result.0, ke as *K) &*& *result.0 |-> key_ &*&
        elem_lent::<V>(vs as *MaybeUninit<V>, h.idx, Array_elems(n.vals), ?ve) &*& ref_mut_end_token::<V>(result.1, ve as *V) &*& *result.1 |-> val_;
    @*/
    {
        //@ let p = h.node.node.as_ptr();
        //@ let i = h.idx;
        //@ open_points_to(self);
        //@ close_points_to(&(*self).node);
        //@ points_to_limits(&(*self).node);
        //@ open_points_to(p);
        // VF: `debug_assert!(self.idx < self.node.len())`, written out so that the ghost code is only there when the reference is.
        if cfg!(debug_assertions) {
            //@ let node_ref = precreate_ref(&(*self).node);
            //@ init_ref_readonly(node_ref, 1/2);
            assert!(self.idx < self.node.len());
            //@ end_ref_readonly(node_ref);
        }
        //@ close_points_to(p);
        // We cannot call separate key and value methods, because calling the second one
        // invalidates the reference returned by the first.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let leaf = self.node.as_leaf_mut();
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, NodeType>>();
            //@ let lf = leaf as *LeafNode<K, V>;
            //@ LeafNode_limits(lf);
            //@ open_points_to(lf);
            //@ array_to_Array(&(*lf).keys);
            //@ array_to_Array(&(*lf).vals);
            // VF: a block in the argument, here and below, for ghost commands after the borrow of the array. The borrow is the original's.
            let key_area = leaf.keys.get_unchecked_mut({
                let idx = self.idx;
                //@ assert ref_mut_end_token::<[MaybeUninit<K>; 11]>(?ks, &(*lf).keys);
                //@ Array_to_array(ks);
                //@ array_valid(ks as *MaybeUninit<K>);
                idx
            });
            //@ array_focus(ks as *MaybeUninit<K>, i);
            let key = key_area.assume_init_mut();
            //@ assert ref_mut_end_token::<MaybeUninit<K>>(?ke, ks as *MaybeUninit<K> + i);
            //@ std::mem::open_MaybeUninit(ke);
            //@ close elem_lent::<K>(ks as *MaybeUninit<K>, i, Array_elems(n.keys), ke);
            let val_area = leaf.vals.get_unchecked_mut({
                let idx = self.idx;
                //@ assert ref_mut_end_token::<[MaybeUninit<V>; 11]>(?vs, &(*lf).vals);
                //@ Array_to_array(vs);
                //@ array_valid(vs as *MaybeUninit<V>);
                idx
            });
            //@ array_focus(vs as *MaybeUninit<V>, i);
            let val = val_area.assume_init_mut();
            //@ assert ref_mut_end_token::<MaybeUninit<V>>(?ve, vs as *MaybeUninit<V> + i);
            //@ std::mem::open_MaybeUninit(ve);
            //@ close elem_lent::<V>(vs as *MaybeUninit<V>, i, Array_elems(n.vals), ve);
            //@ close leaf_no_kv::<K, V>(lf, ks, vs, p, n);
            //@ close_points_to(self);
            (key, val)
        }
    }

    /// Replaces the key and value that the KV handle refers to.
    pub(super) /*VF*/unsafe fn replace_kv(&mut self, k: K, v: V) -> (K, V)
    /*@
    req *self |-> ?h &*& *h.node.node.as_ptr() |-> ?n &*& 0 <= h.idx &*& h.idx < n.len &*& n.len <= 11 &*&
        nth(h.idx, Array_elems(n.keys)).inner() == some(?key_) &*&
        nth(h.idx, Array_elems(n.vals)).inner() == some(?val_);
    @*/
    /*@
    ens *self |-> h &*& *h.node.node.as_ptr() |-> ?n1 &*& n1.len == n.len &*& n1.parent == n.parent &*& n1.parent_idx == n.parent_idx &*&
        Array_elems(n1.keys) == put(Array_elems(n.keys), h.idx, MaybeUninit::new(k)) &*&
        Array_elems(n1.vals) == put(Array_elems(n.vals), h.idx, MaybeUninit::new(v)) &*&
        result.0 == key_ &*& result.1 == val_;
    @*/
    {
        //@ let p = h.node.node.as_ptr();
        //@ let i = h.idx;
        //@ open_points_to(p);
        //@ array_inv::<MaybeUninit<K>>();
        //@ assert length(Array_elems(n.keys)) == 11;
        //@ close_points_to(p);
        let (key, val) = self.kv_mut();
        //@ end_ref_mut_::<Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, marker::KV>>();
        //@ open leaf_no_kv::<K, V>(?lf, ?ks, ?vs, p, n);
        //@ open elem_lent::<K>(ks as *MaybeUninit<K>, i, _, ?ke);
        //@ open elem_lent::<V>(vs as *MaybeUninit<V>, i, _, ?ve);
        let old_key = mem::replace(key, k); // VF: split, to end each new reference before the next one
        //@ end_ref_mut_::<K>();
        //@ end_ref_mut(key);
        let old_val = mem::replace(val, v);
        //@ end_ref_mut_::<V>();
        //@ end_ref_mut(val);
        (old_key, old_val)
        //@ std::mem::close_MaybeUninit(ke);
        //@ std::mem::close_MaybeUninit(ve);
        //@ end_ref_mut(ke);
        //@ end_ref_mut(ve);
        //@ array_put(ks as *MaybeUninit<K>, i, Array_elems(n.keys));
        //@ array_put(vs as *MaybeUninit<V>, i, Array_elems(n.vals));
        //@ array_to_Array(ks);
        //@ array_to_Array(vs);
        //@ end_ref_mut(ks);
        //@ end_ref_mut(vs);
        //@ Array_to_array(&(*lf).keys);
        //@ Array_to_array(&(*lf).vals);
        //@ close_points_to(lf);
        //@ end_ref_mut(lf);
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
    /*VF*/unsafe fn split_leaf_data(&mut self, new_node: &mut LeafNode<K, V>) -> (K, V) {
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
    pub(super) /*VF*/unsafe fn split<A: AllocatorClone>(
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
    pub(super) /*VF*/unsafe fn remove(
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
    pub(super) /*VF*/unsafe fn split<A: AllocatorClone>(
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
    pub(super) /*VF*/unsafe fn consider_for_balancing(self) -> BalancingContext<'a, K, V> {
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
    pub(super) /*VF*/unsafe fn choose_parent_kv(self) -> Result<LeftOrRight<BalancingContext<'a, K, V>>, Self> {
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
    pub(super) /*VF*/unsafe fn left_child_len(&self) -> usize {
        self.left_child.len()
    }

    pub(super) /*VF*/unsafe fn right_child_len(&self) -> usize {
        self.right_child.len()
    }

    pub(super) /*VF*/unsafe fn into_left_child(self) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> {
        self.left_child
    }

    pub(super) /*VF*/unsafe fn into_right_child(self) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> {
        self.right_child
    }

    /// Returns whether merging is possible, i.e., whether there is enough room
    /// in a node to combine the central KV with both adjacent child nodes.
    pub(super) /*VF*/unsafe fn can_merge(&self) -> bool {
        self.left_child.len() + 1 + self.right_child.len() <= CAPACITY
    }
}

/*@

// The arguments of the closure in `do_merge`.
lem close_merge_args<'a, K, V>(
    t: thread_id_t,
    parent: NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
    child: NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>)
    req true;
    ens <std_tuple_2_<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>>.own(t,
        std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: parent, 1: child });
{
    close <NodeRef<marker::Mut<'a>, K, V, marker::Internal>>.own(t, parent);
    close <NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>.own(t, child);
    close_tuple_2_own::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(t,
        std_tuple_2_::<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>> { 0: parent, 1: child });
}

// Where an edge of the left or right child ends up in the merged child.
fix merged_edge_idx(edge_idx: LeftOrRight<usize>, left_len: i32) -> i32 {
    match edge_idx {
        LeftOrRight::Left(idx) => idx,
        LeftOrRight::Right(idx) => left_len + 1 + idx
    }
}

@*/

impl<'a, K: 'a, V: 'a> BalancingContext<'a, K, V> {
    /// Performs a merge and lets a closure decide what to return.
    /*VF*/unsafe fn do_merge<
        F: FnOnce(
            NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
            NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
        ) -> R,
        R,
        A: Allocator,
    >(
        self,
        result: F,
        /*VF*/mut alloc: A,
    ) -> R
    /*@
    req thread_token(?t) &*& <F>.own(t, result) &*& Allocator(t, alloc, ?alloc_id) &*& [?q]lifetime_token(alloc_id.lft) &*&
        *(self.parent.node.node.as_ptr() as *InternalNode<K, V>) |-> ?pn &*& LeafNode_wf(pn.data) == true &*&
        0 <= self.parent.idx &*& self.parent.idx < pn.data.len &*&
        self.left_child.height == self.parent.node.height - 1 &*& self.right_child.height == self.parent.node.height - 1 &*&
        nth(self.parent.idx, Array_elems(pn.edges)).inner() == some(self.left_child.node) &*&
        nth(self.parent.idx + 1, Array_elems(pn.edges)).inner() == some(self.right_child.node) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, 0, pn.data.len + 1, Array_elems(pn.edges));
    @*/
    // The right child is gone; the left child is still at its edge. The closure gets the handles, and no access to the nodes.
    /*@
    ens thread_token(t) &*& <R>.own(t, result) &*& [q]lifetime_token(alloc_id.lft) &*&
        *(self.parent.node.node.as_ptr() as *InternalNode<K, V>) |-> ?pn1 &*& LeafNode_wf(pn1.data) == true &*&
        pn1.data.len == pn.data.len - 1 &*& pn1.data.parent == pn.data.parent &*& pn1.data.parent_idx == pn.data.parent_idx &*&
        nth(self.parent.idx, Array_elems(pn1.edges)).inner() == some(self.left_child.node) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, 0, pn1.data.len + 1, Array_elems(pn1.edges));
    @*/
    {
        //@ let h = self.left_child.height;
        //@ let i = self.parent.idx;
        //@ let pp = self.parent.node.node.as_ptr();
        //@ let ppi = pp as *InternalNode<K, V>;
        //@ let lp = self.left_child.node.as_ptr();
        //@ let rp = self.right_child.node.as_ptr();
        //@ let pe = &(*ppi).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ let es = Array_elems(pn.edges);
        //@ std::ptr::NonNull_Sized_as_ptr(self.parent.node.node);
        //@ std::ptr::NonNull_Sized_as_ptr(self.left_child.node);
        //@ std::ptr::NonNull_Sized_as_ptr(self.right_child.node);
        //@ open_points_to(ppi);
        //@ children_split(ppi, 0, i, pn.data.len + 1, es);
        //@ drop_n_plus_one(i, es);
        //@ drop_n_plus_one(i + 1, es);
        //@ open children(alloc_id, ppi, h, i, pn.data.len + 1, drop(i, es));
        //@ open children(alloc_id, ppi, h, i + 1, pn.data.len + 1, drop(i + 1, es));
        //@ subtree_focus(lp, q/2);
        //@ subtree_focus(rp, q/2/2);
        //@ assert *lp |-> ?ln &*& *rp |-> ?rn;
        //@ close_points_to(pp);
        let Handle { node: mut parent_node, idx: parent_idx, /*VF: _marker*/ .. } = self.parent;
        //@ open_points_to(pp);
        //@ let parent_ref = precreate_ref(&parent_node);
        //@ init_ref_readonly(parent_ref, 1/2);
        let old_parent_len = parent_node.len();
        //@ end_ref_readonly(parent_ref);
        //@ close_points_to(pp);
        let mut left_node = self.left_child;
        //@ open_points_to(lp);
        //@ let left_ref = precreate_ref(&left_node);
        //@ init_ref_readonly(left_ref, 1/2);
        let old_left_len = left_node.len();
        //@ end_ref_readonly(left_ref);
        //@ close_points_to(lp);
        let mut right_node = self.right_child;
        //@ open_points_to(rp);
        //@ let right_ref = precreate_ref(&right_node);
        //@ init_ref_readonly(right_ref, 1/2);
        let right_len = right_node.len();
        //@ end_ref_readonly(right_ref);
        //@ close_points_to(rp);
        let new_left_len = old_left_len + 1 + right_len;

        assert!(new_left_len <= CAPACITY);

        // ignore-tidy-undocumented-unsafe
        unsafe {
            let left_len = left_node.len_mut(); // VF: split here and below, as in `bulk_steal_left`
            *left_len = new_left_len as u16;
            //@ end_len_mut::<K, V>(left_len);

            let parent_key = take_key__VeriFast_wrapper(&mut parent_node, old_parent_len, parent_idx);
            push_key__VeriFast_wrapper(&mut left_node, old_left_len, parent_key);
            let right_keys = right_node.key_area_mut__VeriFast_specialized_RangeTo(..right_len);
            //@ assert leaf_no_keys::<K, V>(_, ?rkeys, rp, _);
            //@ let r_keys = right_keys as *MaybeUninit<K>;
            //@ inited_take(Array_elems(rn.keys), right_len, right_len);
            append_keys__VeriFast_wrapper(right_keys, &mut left_node, old_left_len, new_left_len);
            //@ unlend::<MaybeUninit<K>>(rkeys as *MaybeUninit<K>, 0, r_keys);
            //@ end_keys_lent::<K, V>(rkeys);

            let parent_val = take_val__VeriFast_wrapper(&mut parent_node, old_parent_len, parent_idx);
            push_val__VeriFast_wrapper(&mut left_node, old_left_len, parent_val);
            let right_vals = right_node.val_area_mut__VeriFast_specialized_RangeTo(..right_len);
            //@ assert leaf_no_vals::<K, V>(_, ?rvals, rp, _);
            //@ let r_vals = right_vals as *MaybeUninit<V>;
            //@ inited_take(Array_elems(rn.vals), right_len, right_len);
            append_vals__VeriFast_wrapper(right_vals, &mut left_node, old_left_len, new_left_len);
            //@ unlend::<MaybeUninit<V>>(rvals as *MaybeUninit<V>, 0, r_vals);
            //@ end_vals_lent::<K, V>(rvals);

            //@ open_points_to(pp);
            //@ close_points_to(ppi);
            remove_edge__VeriFast_wrapper(&mut parent_node, parent_idx, old_parent_len);
            //@ assert *ppi |-> ?pn1;
            //@ let es1 = Array_elems(pn1.edges);
            // Only the first `len - 1` keys and values are initialized now, until `len` is updated.
            parent_node.correct_childrens_parent_links__VeriFast_specialized_Range(parent_idx + 1..old_parent_len);
            //@ open_points_to(ppi);
            //@ close_points_to(pp);
            let parent_len = parent_node.len_mut();
            *parent_len -= 1;
            //@ end_len_mut::<K, V>(parent_len);
            //@ open_points_to(pp);
            //@ close_points_to(ppi);

            //@ let alloc_ref = precreate_ref(&alloc);
            //@ let k1 = begin_lifetime();
            if parent_node.height > 1 {
                //@ let_lft 'b = k1;
                // SAFETY: the height of the nodes being merged is one below the height
                // of the node of this edge, thus above zero, so they are internal.
                let mut left_node = left_node.reborrow_mut().cast_to_internal_unchecked();
                let mut right_node = right_node.cast_to_internal_unchecked();
                let right_ptr = merge_edges__VeriFast_wrapper(left_node, right_node, old_left_len, new_left_len, right_len);
                //@ open points_to_at_lft(alloc_id.lft, rp as *InternalNode<K, V>, _);
                //@ to_u8s__at_lft(rp as *InternalNode<K, V>);
                //@ std::alloc::init_ref_Allocator_at_lifetime::<'b, A>(alloc_ref);
                alloc.deallocate/*@::<A, 'b>@*/(right_ptr, Layout::new::<InternalNode<K, V>>());
                //@ leak Allocator(_, _, _);
            } else {
                //@ let_lft 'b2 = k1;
                //@ open subtree_rest(alloc_id, lp, 0, q/2, old_left_len);
                //@ close subtree_rest(alloc_id, lp, 0, q/2, new_left_len);
                //@ open subtree_rest(alloc_id, rp, 0, q/2/2, right_len);
                //@ close_points_to_at_lft(rp);
                //@ open points_to_at_lft(alloc_id.lft, rp, _);
                //@ to_u8s__at_lft(rp);
                //@ std::alloc::init_ref_Allocator_at_lifetime::<'b2, A>(alloc_ref);
                //@ open_points_to(&right_node);
                alloc.deallocate/*@::<A, 'b2>@*/(right_node.node.cast(), Layout::new::<LeafNode<K, V>>());
                //@ close_points_to(&right_node);
                //@ leak Allocator(_, _, _);
            }
            //@ end_lifetime(k1);
            //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
            //@ std::alloc::Allocator_to_own(alloc);
        }
        //@ subtree_unfocus(lp);
        //@ children_snoc(ppi, 0, i, es1);
        //@ children_join(ppi, 0, i + 1, old_parent_len, es1);
        //@ close_merge_args::<'a, K, V>(t, parent_node, left_node);
        result(parent_node, left_node)
    }

    // VF: `do_merge`, where `result` is the closure in `merge_tracking_child`.
    unsafe fn do_merge__VeriFast_specialized_child<A: Allocator>(
        self,
        mut alloc: A,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>
    // The caller has access to both children, as for `steal_left`. The right child is gone afterwards; the left child is still at its edge.
    /*@
    req thread_token(?t) &*& Allocator(t, alloc, ?alloc_id) &*& [?q]lifetime_token(alloc_id.lft) &*&
        *(self.parent.node.node.as_ptr() as *InternalNode<K, V>) |-> ?pn &*& LeafNode_wf(pn.data) == true &*&
        0 <= self.parent.idx &*& self.parent.idx < pn.data.len &*&
        self.left_child.height == self.parent.node.height - 1 &*& self.right_child.height == self.parent.node.height - 1 &*&
        nth(self.parent.idx, Array_elems(pn.edges)).inner() == some(self.left_child.node) &*&
        nth(self.parent.idx + 1, Array_elems(pn.edges)).inner() == some(self.right_child.node) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, 0, self.parent.idx, Array_elems(pn.edges)) &*&
        *self.left_child.node.as_ptr() |-> ?ln &*& LeafNode_wf(ln) == true &*&
        ln.parent == Option::Some(NonNull::new(self.parent.node.node.as_ptr() as *InternalNode<K, V>)) &*& ln.parent_idx == MaybeUninit::new(self.parent.idx as u16) &*&
        subtree_rest::<K, V>(alloc_id, self.left_child.node.as_ptr(), self.left_child.height, ?ql, ln.len) &*&
        *self.right_child.node.as_ptr() |-> ?rn &*& LeafNode_wf(rn) == true &*&
        subtree_rest::<K, V>(alloc_id, self.right_child.node.as_ptr(), self.right_child.height, ?qr, rn.len) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, self.parent.idx + 2, pn.data.len + 1, drop(self.parent.idx + 2, Array_elems(pn.edges)));
    @*/
    /*@
    ens result == self.left_child &*& thread_token(t) &*& [q + qr]lifetime_token(alloc_id.lft) &*&
        *(self.parent.node.node.as_ptr() as *InternalNode<K, V>) |-> ?pn1 &*& LeafNode_wf(pn1.data) == true &*&
        pn1.data.len == pn.data.len - 1 &*& pn1.data.parent == pn.data.parent &*& pn1.data.parent_idx == pn.data.parent_idx &*&
        nth(self.parent.idx, Array_elems(pn1.edges)).inner() == some(self.left_child.node) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, 0, self.parent.idx, Array_elems(pn1.edges)) &*&
        *self.left_child.node.as_ptr() |-> ?ln1 &*& LeafNode_wf(ln1) == true &*&
        ln1.len == ln.len + 1 + rn.len &*& ln1.parent == ln.parent &*& ln1.parent_idx == ln.parent_idx &*&
        subtree_rest::<K, V>(alloc_id, self.left_child.node.as_ptr(), self.left_child.height, ql, ln1.len) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, self.parent.idx + 1, pn1.data.len + 1, drop(self.parent.idx + 1, Array_elems(pn1.edges)));
    @*/
    {
        //@ let h = self.left_child.height;
        //@ let i = self.parent.idx;
        //@ let pp = self.parent.node.node.as_ptr();
        //@ let ppi = pp as *InternalNode<K, V>;
        //@ let lp = self.left_child.node.as_ptr();
        //@ let rp = self.right_child.node.as_ptr();
        //@ let pe = &(*ppi).edges as *MaybeUninit<NonNull<LeafNode<K, V>>>;
        //@ let es = Array_elems(pn.edges);
        //@ std::ptr::NonNull_Sized_as_ptr(self.parent.node.node);
        //@ std::ptr::NonNull_Sized_as_ptr(self.left_child.node);
        //@ std::ptr::NonNull_Sized_as_ptr(self.right_child.node);
        //@ open_points_to(ppi);
        //@ drop_n_plus_one(i, es);
        //@ drop_n_plus_one(i + 1, es);
        //@ close_points_to(pp);
        let Handle { node: mut parent_node, idx: parent_idx, /*VF: _marker*/ .. } = self.parent;
        //@ open_points_to(pp);
        //@ let parent_ref = precreate_ref(&parent_node);
        //@ init_ref_readonly(parent_ref, 1/2);
        let old_parent_len = parent_node.len();
        //@ end_ref_readonly(parent_ref);
        //@ close_points_to(pp);
        let mut left_node = self.left_child;
        //@ open_points_to(lp);
        //@ let left_ref = precreate_ref(&left_node);
        //@ init_ref_readonly(left_ref, 1/2);
        let old_left_len = left_node.len();
        //@ end_ref_readonly(left_ref);
        //@ close_points_to(lp);
        let mut right_node = self.right_child;
        //@ open_points_to(rp);
        //@ let right_ref = precreate_ref(&right_node);
        //@ init_ref_readonly(right_ref, 1/2);
        let right_len = right_node.len();
        //@ end_ref_readonly(right_ref);
        //@ close_points_to(rp);
        let new_left_len = old_left_len + 1 + right_len;

        assert!(new_left_len <= CAPACITY);

        // ignore-tidy-undocumented-unsafe
        unsafe {
            let left_len = left_node.len_mut(); // VF: split here and below, as in `bulk_steal_left`
            *left_len = new_left_len as u16;
            //@ end_len_mut::<K, V>(left_len);

            let parent_key = take_key__VeriFast_wrapper(&mut parent_node, old_parent_len, parent_idx);
            push_key__VeriFast_wrapper(&mut left_node, old_left_len, parent_key);
            let right_keys = right_node.key_area_mut__VeriFast_specialized_RangeTo(..right_len);
            //@ assert leaf_no_keys::<K, V>(_, ?rkeys, rp, _);
            //@ let r_keys = right_keys as *MaybeUninit<K>;
            //@ inited_take(Array_elems(rn.keys), right_len, right_len);
            append_keys__VeriFast_wrapper(right_keys, &mut left_node, old_left_len, new_left_len);
            //@ unlend::<MaybeUninit<K>>(rkeys as *MaybeUninit<K>, 0, r_keys);
            //@ end_keys_lent::<K, V>(rkeys);

            let parent_val = take_val__VeriFast_wrapper(&mut parent_node, old_parent_len, parent_idx);
            push_val__VeriFast_wrapper(&mut left_node, old_left_len, parent_val);
            let right_vals = right_node.val_area_mut__VeriFast_specialized_RangeTo(..right_len);
            //@ assert leaf_no_vals::<K, V>(_, ?rvals, rp, _);
            //@ let r_vals = right_vals as *MaybeUninit<V>;
            //@ inited_take(Array_elems(rn.vals), right_len, right_len);
            append_vals__VeriFast_wrapper(right_vals, &mut left_node, old_left_len, new_left_len);
            //@ unlend::<MaybeUninit<V>>(rvals as *MaybeUninit<V>, 0, r_vals);
            //@ end_vals_lent::<K, V>(rvals);

            //@ open_points_to(pp);
            //@ close_points_to(ppi);
            remove_edge__VeriFast_wrapper(&mut parent_node, parent_idx, old_parent_len);
            //@ assert *ppi |-> ?pn1;
            //@ let es1 = Array_elems(pn1.edges);
            // Only the first `len - 1` keys and values are initialized now, until `len` is updated.
            parent_node.correct_childrens_parent_links__VeriFast_specialized_Range(parent_idx + 1..old_parent_len);
            //@ open_points_to(ppi);
            //@ close_points_to(pp);
            let parent_len = parent_node.len_mut();
            *parent_len -= 1;
            //@ end_len_mut::<K, V>(parent_len);
            //@ open_points_to(pp);
            //@ close_points_to(ppi);

            //@ let alloc_ref = precreate_ref(&alloc);
            //@ let k1 = begin_lifetime();
            if parent_node.height > 1 {
                //@ let_lft 'b = k1;
                // SAFETY: the height of the nodes being merged is one below the height
                // of the node of this edge, thus above zero, so they are internal.
                let mut left_node = left_node.reborrow_mut().cast_to_internal_unchecked();
                let mut right_node = right_node.cast_to_internal_unchecked();
                let right_ptr = merge_edges__VeriFast_wrapper(left_node, right_node, old_left_len, new_left_len, right_len);
                //@ open points_to_at_lft(alloc_id.lft, rp as *InternalNode<K, V>, _);
                //@ to_u8s__at_lft(rp as *InternalNode<K, V>);
                //@ std::alloc::init_ref_Allocator_at_lifetime::<'b, A>(alloc_ref);
                alloc.deallocate/*@::<A, 'b>@*/(right_ptr, Layout::new::<InternalNode<K, V>>());
                //@ leak Allocator(_, _, _);
            } else {
                //@ let_lft 'b2 = k1;
                //@ open subtree_rest(alloc_id, lp, 0, ql, old_left_len);
                //@ close subtree_rest(alloc_id, lp, 0, ql, new_left_len);
                //@ open subtree_rest(alloc_id, rp, 0, qr, right_len);
                //@ close_points_to_at_lft(rp);
                //@ open points_to_at_lft(alloc_id.lft, rp, _);
                //@ to_u8s__at_lft(rp);
                //@ std::alloc::init_ref_Allocator_at_lifetime::<'b2, A>(alloc_ref);
                //@ open_points_to(&right_node);
                alloc.deallocate/*@::<A, 'b2>@*/(right_node.node.cast(), Layout::new::<LeafNode<K, V>>());
                //@ close_points_to(&right_node);
                //@ leak Allocator(_, _, _);
            }
            //@ end_lifetime(k1);
            //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
            //@ std::alloc::Allocator_to_own(alloc);
        }
        Self::merge_tracking_child__VeriFast_closure::<A>(parent_node, left_node)
    }

    // VF: the closure in `merge_tracking_child`.
    unsafe fn merge_tracking_child__VeriFast_closure<A: Allocator>(
        _parent: NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
        child: NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>
    //@ req true;
    //@ ens result == child;
    {
        child
    }

    /// Merges the parent's key-value pair and both adjacent child nodes into
    /// the left child node and returns the shrunk parent node.
    ///
    /// Panics unless we `.can_merge()`.
    pub(super) /*VF*/unsafe fn merge_tracking_parent<A: AllocatorClone>(
        self,
        alloc: A,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
        self.do_merge(|parent, _child| parent, alloc)
    }

    /// Merges the parent's key-value pair and both adjacent child nodes into
    /// the left child node and returns that child node.
    ///
    /// Panics unless we `.can_merge()`.
    pub(super) /*VF*/unsafe fn merge_tracking_child<A: AllocatorClone>(
        self,
        alloc: A,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>
    // The caller has access to both children, as for `steal_left`. The right child is gone afterwards; the left child is still at its edge.
    /*@
    req thread_token(?t) &*& Allocator(t, alloc, ?alloc_id) &*& [?q]lifetime_token(alloc_id.lft) &*&
        *(self.parent.node.node.as_ptr() as *InternalNode<K, V>) |-> ?pn &*& LeafNode_wf(pn.data) == true &*&
        0 <= self.parent.idx &*& self.parent.idx < pn.data.len &*&
        self.left_child.height == self.parent.node.height - 1 &*& self.right_child.height == self.parent.node.height - 1 &*&
        nth(self.parent.idx, Array_elems(pn.edges)).inner() == some(self.left_child.node) &*&
        nth(self.parent.idx + 1, Array_elems(pn.edges)).inner() == some(self.right_child.node) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, 0, self.parent.idx, Array_elems(pn.edges)) &*&
        *self.left_child.node.as_ptr() |-> ?ln &*& LeafNode_wf(ln) == true &*&
        ln.parent == Option::Some(NonNull::new(self.parent.node.node.as_ptr() as *InternalNode<K, V>)) &*& ln.parent_idx == MaybeUninit::new(self.parent.idx as u16) &*&
        subtree_rest::<K, V>(alloc_id, self.left_child.node.as_ptr(), self.left_child.height, ?ql, ln.len) &*&
        *self.right_child.node.as_ptr() |-> ?rn &*& LeafNode_wf(rn) == true &*&
        subtree_rest::<K, V>(alloc_id, self.right_child.node.as_ptr(), self.right_child.height, ?qr, rn.len) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, self.parent.idx + 2, pn.data.len + 1, drop(self.parent.idx + 2, Array_elems(pn.edges)));
    @*/
    /*@
    ens result == self.left_child &*& thread_token(t) &*& [q + qr]lifetime_token(alloc_id.lft) &*&
        *(self.parent.node.node.as_ptr() as *InternalNode<K, V>) |-> ?pn1 &*& LeafNode_wf(pn1.data) == true &*&
        pn1.data.len == pn.data.len - 1 &*& pn1.data.parent == pn.data.parent &*& pn1.data.parent_idx == pn.data.parent_idx &*&
        nth(self.parent.idx, Array_elems(pn1.edges)).inner() == some(self.left_child.node) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, 0, self.parent.idx, Array_elems(pn1.edges)) &*&
        *self.left_child.node.as_ptr() |-> ?ln1 &*& LeafNode_wf(ln1) == true &*&
        ln1.len == ln.len + 1 + rn.len &*& ln1.parent == ln.parent &*& ln1.parent_idx == ln.parent_idx &*&
        subtree_rest::<K, V>(alloc_id, self.left_child.node.as_ptr(), self.left_child.height, ql, ln1.len) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, self.parent.idx + 1, pn1.data.len + 1, drop(self.parent.idx + 1, Array_elems(pn1.edges)));
    @*/
    {
        self.do_merge__VeriFast_specialized_child(alloc)
    }

    /// Merges the parent's key-value pair and both adjacent child nodes into
    /// the left child node and returns the edge handle in that child node
    /// where the tracked child edge ended up,
    ///
    /// Panics unless we `.can_merge()`.
    pub(super) /*VF*/unsafe fn merge_tracking_child_edge<A: AllocatorClone>(
        /*@~mut@*/ self,
        track_edge_idx: LeftOrRight<usize>,
        alloc: A,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge>
    // The caller has access to both children, as for `steal_left`. The right child is gone afterwards; the left child is still at its edge.
    /*@
    req thread_token(?t) &*& Allocator(t, alloc, ?alloc_id) &*& [?q]lifetime_token(alloc_id.lft) &*&
        *(self.parent.node.node.as_ptr() as *InternalNode<K, V>) |-> ?pn &*& LeafNode_wf(pn.data) == true &*&
        0 <= self.parent.idx &*& self.parent.idx < pn.data.len &*&
        self.left_child.height == self.parent.node.height - 1 &*& self.right_child.height == self.parent.node.height - 1 &*&
        nth(self.parent.idx, Array_elems(pn.edges)).inner() == some(self.left_child.node) &*&
        nth(self.parent.idx + 1, Array_elems(pn.edges)).inner() == some(self.right_child.node) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, 0, self.parent.idx, Array_elems(pn.edges)) &*&
        *self.left_child.node.as_ptr() |-> ?ln &*& LeafNode_wf(ln) == true &*&
        ln.parent == Option::Some(NonNull::new(self.parent.node.node.as_ptr() as *InternalNode<K, V>)) &*& ln.parent_idx == MaybeUninit::new(self.parent.idx as u16) &*&
        subtree_rest::<K, V>(alloc_id, self.left_child.node.as_ptr(), self.left_child.height, ?ql, ln.len) &*&
        *self.right_child.node.as_ptr() |-> ?rn &*& LeafNode_wf(rn) == true &*&
        subtree_rest::<K, V>(alloc_id, self.right_child.node.as_ptr(), self.right_child.height, ?qr, rn.len) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, self.parent.idx + 2, pn.data.len + 1, drop(self.parent.idx + 2, Array_elems(pn.edges)));
    @*/
    /*@
    ens result.node == self.left_child &*& result.idx == merged_edge_idx(track_edge_idx, ln.len) &*& result.idx <= ln.len + 1 + rn.len &*& thread_token(t) &*& [q + qr]lifetime_token(alloc_id.lft) &*&
        *(self.parent.node.node.as_ptr() as *InternalNode<K, V>) |-> ?pn1 &*& LeafNode_wf(pn1.data) == true &*&
        pn1.data.len == pn.data.len - 1 &*& pn1.data.parent == pn.data.parent &*& pn1.data.parent_idx == pn.data.parent_idx &*&
        nth(self.parent.idx, Array_elems(pn1.edges)).inner() == some(self.left_child.node) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, 0, self.parent.idx, Array_elems(pn1.edges)) &*&
        *self.left_child.node.as_ptr() |-> ?ln1 &*& LeafNode_wf(ln1) == true &*&
        ln1.len == ln.len + 1 + rn.len &*& ln1.parent == ln.parent &*& ln1.parent_idx == ln.parent_idx &*&
        subtree_rest::<K, V>(alloc_id, self.left_child.node.as_ptr(), self.left_child.height, ql, ln1.len) &*&
        children(alloc_id, self.parent.node.node.as_ptr() as *InternalNode<K, V>, self.parent.node.height - 1, self.parent.idx + 1, pn1.data.len + 1, drop(self.parent.idx + 1, Array_elems(pn1.edges)));
    @*/
    {
        //@ assert *(&self) |-> ?ctx;
        //@ let lp = ctx.left_child.node.as_ptr();
        //@ let rp = ctx.right_child.node.as_ptr();
        //@ LeafNode_limits(lp);
        //@ LeafNode_limits(rp);
        //@ open_points_to(&self);
        //@ close_points_to(&self.left_child);
        //@ close_points_to(&self.right_child);
        //@ open_points_to(lp);
        //@ let left_ref = precreate_ref(&self.left_child);
        //@ init_ref_readonly(left_ref, 1/2);
        let old_left_len = self.left_child.len();
        //@ end_ref_readonly(left_ref);
        //@ close_points_to(lp);
        //@ open_points_to(rp);
        //@ let right_ref = precreate_ref(&self.right_child);
        //@ init_ref_readonly(right_ref, 1/2);
        let right_len = self.right_child.len();
        //@ end_ref_readonly(right_ref);
        //@ close_points_to(rp);
        //@ open_points_to(&self.left_child);
        //@ open_points_to(&self.right_child);
        assert!(match track_edge_idx {
            LeftOrRight::Left(idx) => idx <= old_left_len,
            LeftOrRight::Right(idx) => idx <= right_len,
        });
        let child = self.merge_tracking_child(alloc);
        //@ close_points_to(&self);
        let new_idx = match track_edge_idx {
            LeftOrRight::Left(idx) => idx,
            LeftOrRight::Right(idx) => {
                let right_idx = idx; // VF: ghost code can't name `idx`
                //@ produce_limits(right_idx);
                old_left_len + 1 + right_idx
            }
        };
        //@ open_points_to(lp);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(child, new_idx) }
        //@ close_points_to(lp);
    }

    /// Removes a key-value pair from the left child and places it in the key-value storage
    /// of the parent, while pushing the old parent key-value pair into the right child.
    /// Returns a handle to the edge in the right child corresponding to where the original
    /// edge specified by `track_right_edge_idx` ended up.
    pub(super) /*VF*/unsafe fn steal_left(
        mut self,
        track_right_edge_idx: usize,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge>
    /*@
    req self.left_child.height == self.right_child.height &*&
        *self.parent.node.node.as_ptr() |-> ?pn &*& LeafNode_wf(pn) == true &*& 0 <= self.parent.idx &*& self.parent.idx < pn.len &*&
        *self.left_child.node.as_ptr() |-> ?ln &*& LeafNode_wf(ln) == true &*&
        subtree_rest::<K, V>(?alloc_id, self.left_child.node.as_ptr(), self.left_child.height, ?ql, ln.len) &*&
        *self.right_child.node.as_ptr() |-> ?rn &*& LeafNode_wf(rn) == true &*& track_right_edge_idx <= rn.len &*&
        subtree_rest::<K, V>(alloc_id, self.right_child.node.as_ptr(), self.right_child.height, ?qr, rn.len) &*&
        [?q]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens result.node == self.right_child &*& result.idx == 1 + track_right_edge_idx &*&
        *self.parent.node.node.as_ptr() |-> ?pn1 &*& LeafNode_wf(pn1) == true &*&
        pn1.len == pn.len &*& pn1.parent == pn.parent &*& pn1.parent_idx == pn.parent_idx &*&
        *self.left_child.node.as_ptr() |-> ?ln1 &*& LeafNode_wf(ln1) == true &*&
        ln1.len == ln.len - 1 &*& ln1.parent == ln.parent &*& ln1.parent_idx == ln.parent_idx &*&
        subtree_rest::<K, V>(alloc_id, self.left_child.node.as_ptr(), self.left_child.height, ql, ln1.len) &*&
        *self.right_child.node.as_ptr() |-> ?rn1 &*& LeafNode_wf(rn1) == true &*&
        rn1.len == rn.len + 1 &*& rn1.parent == rn.parent &*& rn1.parent_idx == rn.parent_idx &*&
        subtree_rest::<K, V>(alloc_id, self.right_child.node.as_ptr(), self.right_child.height, qr, rn1.len) &*&
        [q]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ assert *(&self) |-> ?ctx;
        //@ let rp = ctx.right_child.node.as_ptr();
        self.bulk_steal_left(1);
        //@ open_points_to(&self);
        //@ open_points_to(rp);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.right_child, 1 + track_right_edge_idx) }
        //@ close_points_to(rp);
        //@ close_points_to(&self);
    }

    /// Removes a key-value pair from the right child and places it in the key-value storage
    /// of the parent, while pushing the old parent key-value pair onto the left child.
    /// Returns a handle to the edge in the left child specified by `track_left_edge_idx`,
    /// which didn't move.
    pub(super) /*VF*/unsafe fn steal_right(
        mut self,
        track_left_edge_idx: usize,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge>
    /*@
    req self.left_child.height == self.right_child.height &*&
        *self.parent.node.node.as_ptr() |-> ?pn &*& LeafNode_wf(pn) == true &*& 0 <= self.parent.idx &*& self.parent.idx < pn.len &*&
        *self.left_child.node.as_ptr() |-> ?ln &*& LeafNode_wf(ln) == true &*& track_left_edge_idx <= ln.len &*&
        subtree_rest::<K, V>(?alloc_id, self.left_child.node.as_ptr(), self.left_child.height, ?ql, ln.len) &*&
        *self.right_child.node.as_ptr() |-> ?rn &*& LeafNode_wf(rn) == true &*&
        subtree_rest::<K, V>(alloc_id, self.right_child.node.as_ptr(), self.right_child.height, ?qr, rn.len) &*&
        [?q]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens result.node == self.left_child &*& result.idx == track_left_edge_idx &*&
        *self.parent.node.node.as_ptr() |-> ?pn1 &*& LeafNode_wf(pn1) == true &*&
        pn1.len == pn.len &*& pn1.parent == pn.parent &*& pn1.parent_idx == pn.parent_idx &*&
        *self.left_child.node.as_ptr() |-> ?ln1 &*& LeafNode_wf(ln1) == true &*&
        ln1.len == ln.len + 1 &*& ln1.parent == ln.parent &*& ln1.parent_idx == ln.parent_idx &*&
        subtree_rest::<K, V>(alloc_id, self.left_child.node.as_ptr(), self.left_child.height, ql, ln1.len) &*&
        *self.right_child.node.as_ptr() |-> ?rn1 &*& LeafNode_wf(rn1) == true &*&
        rn1.len == rn.len - 1 &*& rn1.parent == rn.parent &*& rn1.parent_idx == rn.parent_idx &*&
        subtree_rest::<K, V>(alloc_id, self.right_child.node.as_ptr(), self.right_child.height, qr, rn1.len) &*&
        [q]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ assert *(&self) |-> ?ctx;
        //@ let lp = ctx.left_child.node.as_ptr();
        self.bulk_steal_right(1);
        //@ open_points_to(&self);
        //@ open_points_to(lp);
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.left_child, track_left_edge_idx) }
        //@ close_points_to(lp);
        //@ close_points_to(&self);
    }

    /// This does stealing similar to `steal_left` but steals multiple elements at once.
    pub(super) /*VF*/unsafe fn bulk_steal_left(&mut self, count: usize)
    /*@
    req *self |-> ?ctx &*& count <= usize::MAX - 11 &*& ctx.left_child.height == ctx.right_child.height &*&
        *ctx.parent.node.node.as_ptr() |-> ?pn &*& LeafNode_wf(pn) == true &*& 0 <= ctx.parent.idx &*& ctx.parent.idx < pn.len &*&
        *ctx.left_child.node.as_ptr() |-> ?ln &*& LeafNode_wf(ln) == true &*&
        subtree_rest::<K, V>(?alloc_id, ctx.left_child.node.as_ptr(), ctx.left_child.height, ?ql, ln.len) &*&
        *ctx.right_child.node.as_ptr() |-> ?rn &*& LeafNode_wf(rn) == true &*&
        subtree_rest::<K, V>(alloc_id, ctx.right_child.node.as_ptr(), ctx.right_child.height, ?qr, rn.len) &*&
        [?q]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens *self |-> ctx &*&
        *ctx.parent.node.node.as_ptr() |-> ?pn1 &*& LeafNode_wf(pn1) == true &*&
        pn1.len == pn.len &*& pn1.parent == pn.parent &*& pn1.parent_idx == pn.parent_idx &*&
        *ctx.left_child.node.as_ptr() |-> ?ln1 &*& LeafNode_wf(ln1) == true &*&
        ln1.len == ln.len - count &*& ln1.parent == ln.parent &*& ln1.parent_idx == ln.parent_idx &*&
        subtree_rest::<K, V>(alloc_id, ctx.left_child.node.as_ptr(), ctx.left_child.height, ql, ln1.len) &*&
        *ctx.right_child.node.as_ptr() |-> ?rn1 &*& LeafNode_wf(rn1) == true &*&
        rn1.len == rn.len + count &*& rn1.parent == rn.parent &*& rn1.parent_idx == rn.parent_idx &*&
        subtree_rest::<K, V>(alloc_id, ctx.right_child.node.as_ptr(), ctx.right_child.height, qr, rn1.len) &*&
        [q]lifetime_token(alloc_id.lft);
    @*/
    {
        assert!(count > 0);
        //@ let lp = ctx.left_child.node.as_ptr();
        //@ let rp = ctx.right_child.node.as_ptr();
        //@ LeafNode_limits(lp);
        //@ LeafNode_limits(rp);
        //@ points_to_limits(self);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).left_child);
        //@ close_points_to(&(*self).right_child);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let left_node = &mut self.left_child;
            //@ close ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(left_node, &(*self).left_child);
            //@ open_points_to(lp);
            //@ let left_ref = precreate_ref(left_node);
            //@ init_ref_readonly(left_ref, 1/2);
            let old_left_len = left_node.len();
            //@ end_ref_readonly(left_ref);
            //@ close_points_to(lp);
            let right_node = &mut self.right_child;
            //@ close ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(right_node, &(*self).right_child);
            //@ open_points_to(rp);
            //@ let right_ref = precreate_ref(right_node);
            //@ init_ref_readonly(right_ref, 1/2);
            let old_right_len = right_node.len();
            //@ end_ref_readonly(right_ref);
            //@ close_points_to(rp);

            // Make sure that we may steal safely.
            assert!(old_right_len + count <= CAPACITY);
            assert!(old_left_len >= count);

            let new_left_len = old_left_len - count;
            let new_right_len = old_right_len + count;
            //@ std::ptr::NonNull_Sized_as_ptr(ctx.left_child.node);
            //@ std::ptr::NonNull_Sized_as_ptr(ctx.right_child.node);
            let left_len = left_node.len_mut(); // VF: split here and below, to put ghost commands between the two calls
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
            *left_len = new_left_len as u16;
            //@ end_len_mut::<K, V>(left_len);
            let right_len = right_node.len_mut();
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
            *right_len = new_right_len as u16;
            //@ end_len_mut::<K, V>(right_len);

            // Move leaf data.
            {
                // Make room for stolen elements in the right child.
                let right_keys = right_node.key_area_mut__VeriFast_specialized_RangeTo(..new_right_len);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_keys::<K, V>(_, ?a11, rp, ?n11);
                //@ let e11 = a11 as *MaybeUninit<K>;
                slice_shr(right_keys, count);
                //@ shr_part_after(e11, right_keys as *MaybeUninit<K>, old_right_len, count, Array_elems(n11.keys));
                //@ end_keys_lent::<K, V>(a11);
                let right_vals = right_node.val_area_mut__VeriFast_specialized_RangeTo(..new_right_len);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_vals::<K, V>(_, ?a12, rp, ?n12);
                //@ let e12 = a12 as *MaybeUninit<V>;
                slice_shr(right_vals, count);
                //@ shr_part_after(e12, right_vals as *MaybeUninit<V>, old_right_len, count, Array_elems(n12.vals));
                //@ end_vals_lent::<K, V>(a12);

                // Move elements from the left child to the right one.
                // VF: a block in the second argument, to put ghost commands there without changing the order of the reborrows
                move_to_slice(left_node.key_area_mut__VeriFast_specialized_Range(new_left_len + 1..old_left_len), {
                    let dst_keys = right_node.key_area_mut__VeriFast_specialized_RangeTo(..count - 1);
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ assert leaf_no_keys::<K, V>(_, ?a13, lp, ?n13);
                    //@ let e13 = a13 as *MaybeUninit<K>;
                    //@ assert slice_mut_ends::<MaybeUninit<K>>(?r13, e13 + (new_left_len + 1), count - 1);
                    //@ assert leaf_no_keys::<K, V>(_, ?a14, rp, ?n14);
                    //@ let e14 = a14 as *MaybeUninit<K>;
                    //@ let r14 = dst_keys as *MaybeUninit<K>;
                    //@ let mk = take(count - 1, drop(new_left_len + 1, Array_elems(n13.keys)));
                    //@ inited_drop(Array_elems(n13.keys), old_left_len, new_left_len + 1);
                    //@ inited_take(drop(new_left_len + 1, Array_elems(n13.keys)), count - 1, count - 1);
                    //@ array_to_array_(r14);
                    dst_keys
                });
                //@ move_part_dst_after(e14, r14, count - 1, mk, Array_elems(n14.keys), old_right_len);
                //@ part_unchanged_after(e13, r13, new_left_len + 1, count - 1, Array_elems(n13.keys));
                //@ end_keys_lent::<K, V>(a13);
                //@ end_keys_lent::<K, V>(a14);
                move_to_slice(left_node.val_area_mut__VeriFast_specialized_Range(new_left_len + 1..old_left_len), {
                    let dst_vals = right_node.val_area_mut__VeriFast_specialized_RangeTo(..count - 1);
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ assert leaf_no_vals::<K, V>(_, ?a15, lp, ?n15);
                    //@ let e15 = a15 as *MaybeUninit<V>;
                    //@ assert slice_mut_ends::<MaybeUninit<V>>(?r15, e15 + (new_left_len + 1), count - 1);
                    //@ assert leaf_no_vals::<K, V>(_, ?a16, rp, ?n16);
                    //@ let e16 = a16 as *MaybeUninit<V>;
                    //@ let r16 = dst_vals as *MaybeUninit<V>;
                    //@ let mv = take(count - 1, drop(new_left_len + 1, Array_elems(n15.vals)));
                    //@ inited_drop(Array_elems(n15.vals), old_left_len, new_left_len + 1);
                    //@ inited_take(drop(new_left_len + 1, Array_elems(n15.vals)), count - 1, count - 1);
                    //@ array_to_array_(r16);
                    dst_vals
                });
                //@ move_part_dst_after(e16, r16, count - 1, mv, Array_elems(n16.vals), old_right_len);
                //@ part_unchanged_after(e15, r15, new_left_len + 1, count - 1, Array_elems(n15.vals));
                //@ end_vals_lent::<K, V>(a15);
                //@ end_vals_lent::<K, V>(a16);

                // Move the leftmost stolen pair to the parent.
                //@ open_points_to(lp); // for the length of the array
                //@ close_points_to(lp);
                let left_key = left_node.key_area_mut__VeriFast_specialized_usize(new_left_len);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_keys::<K, V>(_, ?a7, lp, ?n7);
                //@ close elem_lent::<K>(a7 as *MaybeUninit<K>, new_left_len, Array_elems(n7.keys), left_key);
                //@ inited_nth(Array_elems(n7.keys), old_left_len, new_left_len);
                //@ let key_ref = precreate_ref(left_key);
                //@ init_ref_readonly(key_ref, 1/2);
                let k = left_key.assume_init_read();
                //@ end_ref_readonly(key_ref);
                //@ put_same(Array_elems(n7.keys), new_left_len);
                //@ end_key_area_mut::<K, V>(left_key, new_left_len);
                //@ inited_weaken(Array_elems(n7.keys), old_left_len, new_left_len);
                //@ open_points_to(lp); // for the length of the array
                //@ close_points_to(lp);
                let left_val = left_node.val_area_mut__VeriFast_specialized_usize(new_left_len);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_vals::<K, V>(_, ?a8, lp, ?n8);
                //@ close elem_lent::<V>(a8 as *MaybeUninit<V>, new_left_len, Array_elems(n8.vals), left_val);
                //@ inited_nth(Array_elems(n8.vals), old_left_len, new_left_len);
                //@ let val_ref = precreate_ref(left_val);
                //@ init_ref_readonly(val_ref, 1/2);
                let v = left_val.assume_init_read();
                //@ end_ref_readonly(val_ref);
                //@ put_same(Array_elems(n8.vals), new_left_len);
                //@ end_val_area_mut::<K, V>(left_val, new_left_len);
                //@ inited_weaken(Array_elems(n8.vals), old_left_len, new_left_len);
                //@ inited_nth(Array_elems(pn.keys), pn.len, ctx.parent.idx);
                //@ inited_nth(Array_elems(pn.vals), pn.len, ctx.parent.idx);
                //@ inited_replace(Array_elems(pn.keys), pn.len, ctx.parent.idx, k);
                //@ inited_replace(Array_elems(pn.vals), pn.len, ctx.parent.idx, v);
                //@ close_points_to(&(*self).parent);
                //@ assert nth(ctx.parent.idx, Array_elems(pn.keys)).inner() == some(?parent_key);
                //@ assert nth(ctx.parent.idx, Array_elems(pn.vals)).inner() == some(?parent_val);
                let (k, v) = self.parent.replace_kv(k, v);
                //@ end_ref_mut_::<Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::KV>>();

                // Move parent's key-value pair to the right child.
                //@ open_points_to(rp); // for the length of the array
                //@ close_points_to(rp);
                let right_key = right_node.key_area_mut__VeriFast_specialized_usize(count - 1);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_keys::<K, V>(_, ?a9, rp, ?n9);
                //@ close elem_lent::<K>(a9 as *MaybeUninit<K>, count - 1, Array_elems(n9.keys), right_key);
                right_key.write(k);
                //@ end_ref_mut_::<MaybeUninit<K>>();
                //@ end_key_area_mut::<K, V>(right_key, count - 1);
                //@ inited_fill(Array_elems(n9.keys), count - 1, old_right_len, parent_key);
                //@ open_points_to(rp); // for the length of the array
                //@ close_points_to(rp);
                let right_val = right_node.val_area_mut__VeriFast_specialized_usize(count - 1);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_vals::<K, V>(_, ?a10, rp, ?n10);
                //@ close elem_lent::<V>(a10 as *MaybeUninit<V>, count - 1, Array_elems(n10.vals), right_val);
                right_val.write(v);
                //@ end_ref_mut_::<MaybeUninit<V>>();
                //@ end_val_area_mut::<K, V>(right_val, count - 1);
                //@ inited_fill(Array_elems(n10.vals), count - 1, old_right_len, parent_val);
            }

            match (left_node.reborrow_mut().force(), right_node.reborrow_mut().force()) {
                (ForceResult::Internal(mut left), ForceResult::Internal(mut right)) => {
                    steal_left_edges__VeriFast_wrapper(left, right, old_left_len, new_left_len, new_right_len, count);
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ open ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(right_node, _);
                    //@ end_ref_mut(right_node);
                    //@ open ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(left_node, _);
                    //@ end_ref_mut(left_node);
                }
                (ForceResult::Leaf(_), ForceResult::Leaf(_)) => {
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ open ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(right_node, _);
                    //@ end_ref_mut(right_node);
                    //@ open ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(left_node, _);
                    //@ end_ref_mut(left_node);
                    //@ open subtree_rest(alloc_id, lp, 0, ql, old_left_len);
                    //@ close subtree_rest(alloc_id, lp, 0, ql, new_left_len);
                    //@ open subtree_rest(alloc_id, rp, 0, qr, old_right_len);
                    //@ close subtree_rest(alloc_id, rp, 0, qr, new_right_len);
                }
                _ => unreachable!(),
            }
        }
    }

    /// The symmetric clone of `bulk_steal_left`.
    pub(super) /*VF*/unsafe fn bulk_steal_right(&mut self, count: usize)
    /*@
    req *self |-> ?ctx &*& count <= usize::MAX - 11 &*& ctx.left_child.height == ctx.right_child.height &*&
        *ctx.parent.node.node.as_ptr() |-> ?pn &*& LeafNode_wf(pn) == true &*& 0 <= ctx.parent.idx &*& ctx.parent.idx < pn.len &*&
        *ctx.left_child.node.as_ptr() |-> ?ln &*& LeafNode_wf(ln) == true &*&
        subtree_rest::<K, V>(?alloc_id, ctx.left_child.node.as_ptr(), ctx.left_child.height, ?ql, ln.len) &*&
        *ctx.right_child.node.as_ptr() |-> ?rn &*& LeafNode_wf(rn) == true &*&
        subtree_rest::<K, V>(alloc_id, ctx.right_child.node.as_ptr(), ctx.right_child.height, ?qr, rn.len) &*&
        [?q]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens *self |-> ctx &*&
        *ctx.parent.node.node.as_ptr() |-> ?pn1 &*& LeafNode_wf(pn1) == true &*&
        pn1.len == pn.len &*& pn1.parent == pn.parent &*& pn1.parent_idx == pn.parent_idx &*&
        *ctx.left_child.node.as_ptr() |-> ?ln1 &*& LeafNode_wf(ln1) == true &*&
        ln1.len == ln.len + count &*& ln1.parent == ln.parent &*& ln1.parent_idx == ln.parent_idx &*&
        subtree_rest::<K, V>(alloc_id, ctx.left_child.node.as_ptr(), ctx.left_child.height, ql, ln1.len) &*&
        *ctx.right_child.node.as_ptr() |-> ?rn1 &*& LeafNode_wf(rn1) == true &*&
        rn1.len == rn.len - count &*& rn1.parent == rn.parent &*& rn1.parent_idx == rn.parent_idx &*&
        subtree_rest::<K, V>(alloc_id, ctx.right_child.node.as_ptr(), ctx.right_child.height, qr, rn1.len) &*&
        [q]lifetime_token(alloc_id.lft);
    @*/
    {
        assert!(count > 0);
        //@ let lp = ctx.left_child.node.as_ptr();
        //@ let rp = ctx.right_child.node.as_ptr();
        //@ LeafNode_limits(lp);
        //@ LeafNode_limits(rp);
        //@ points_to_limits(self);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).left_child);
        //@ close_points_to(&(*self).right_child);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let left_node = &mut self.left_child;
            //@ close ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(left_node, &(*self).left_child);
            //@ open_points_to(lp);
            //@ let left_ref = precreate_ref(left_node);
            //@ init_ref_readonly(left_ref, 1/2);
            let old_left_len = left_node.len();
            //@ end_ref_readonly(left_ref);
            //@ close_points_to(lp);
            let right_node = &mut self.right_child;
            //@ close ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(right_node, &(*self).right_child);
            //@ open_points_to(rp);
            //@ let right_ref = precreate_ref(right_node);
            //@ init_ref_readonly(right_ref, 1/2);
            let old_right_len = right_node.len();
            //@ end_ref_readonly(right_ref);
            //@ close_points_to(rp);

            // Make sure that we may steal safely.
            assert!(old_left_len + count <= CAPACITY);
            assert!(old_right_len >= count);

            let new_left_len = old_left_len + count;
            let new_right_len = old_right_len - count;
            //@ std::ptr::NonNull_Sized_as_ptr(ctx.left_child.node);
            //@ std::ptr::NonNull_Sized_as_ptr(ctx.right_child.node);
            let left_len = left_node.len_mut(); // VF: split here and below, as in `bulk_steal_left`
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
            *left_len = new_left_len as u16;
            //@ end_len_mut::<K, V>(left_len);
            let right_len = right_node.len_mut();
            //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
            *right_len = new_right_len as u16;
            //@ end_len_mut::<K, V>(right_len);

            // Move leaf data.
            {
                // Move the rightmost stolen pair to the parent.
                //@ open_points_to(rp); // for the length of the array
                //@ close_points_to(rp);
                let right_key = right_node.key_area_mut__VeriFast_specialized_usize(count - 1);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_keys::<K, V>(_, ?a17, rp, ?n17);
                //@ close elem_lent::<K>(a17 as *MaybeUninit<K>, count - 1, Array_elems(n17.keys), right_key);
                //@ inited_nth(Array_elems(n17.keys), old_right_len, count - 1);
                //@ let key_ref = precreate_ref(right_key);
                //@ init_ref_readonly(key_ref, 1/2);
                let k = right_key.assume_init_read();
                //@ end_ref_readonly(key_ref);
                //@ put_same(Array_elems(n17.keys), count - 1);
                //@ end_key_area_mut::<K, V>(right_key, count - 1);
                //@ open_points_to(rp); // for the length of the array
                //@ close_points_to(rp);
                let right_val = right_node.val_area_mut__VeriFast_specialized_usize(count - 1);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_vals::<K, V>(_, ?a18, rp, ?n18);
                //@ close elem_lent::<V>(a18 as *MaybeUninit<V>, count - 1, Array_elems(n18.vals), right_val);
                //@ inited_nth(Array_elems(n18.vals), old_right_len, count - 1);
                //@ let val_ref = precreate_ref(right_val);
                //@ init_ref_readonly(val_ref, 1/2);
                let v = right_val.assume_init_read();
                //@ end_ref_readonly(val_ref);
                //@ put_same(Array_elems(n18.vals), count - 1);
                //@ end_val_area_mut::<K, V>(right_val, count - 1);
                //@ inited_nth(Array_elems(pn.keys), pn.len, ctx.parent.idx);
                //@ inited_nth(Array_elems(pn.vals), pn.len, ctx.parent.idx);
                //@ inited_replace(Array_elems(pn.keys), pn.len, ctx.parent.idx, k);
                //@ inited_replace(Array_elems(pn.vals), pn.len, ctx.parent.idx, v);
                //@ close_points_to(&(*self).parent);
                //@ assert nth(ctx.parent.idx, Array_elems(pn.keys)).inner() == some(?parent_key);
                //@ assert nth(ctx.parent.idx, Array_elems(pn.vals)).inner() == some(?parent_val);
                let (k, v) = self.parent.replace_kv(k, v);
                //@ end_ref_mut_::<Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::KV>>();

                // Move parent's key-value pair to the left child.
                //@ open_points_to(lp); // for the length of the array
                //@ close_points_to(lp);
                let left_key = left_node.key_area_mut__VeriFast_specialized_usize(old_left_len);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_keys::<K, V>(_, ?a19, lp, ?n19);
                //@ close elem_lent::<K>(a19 as *MaybeUninit<K>, old_left_len, Array_elems(n19.keys), left_key);
                left_key.write(k);
                //@ end_ref_mut_::<MaybeUninit<K>>();
                //@ end_key_area_mut::<K, V>(left_key, old_left_len);
                //@ inited_put(Array_elems(n19.keys), old_left_len, parent_key);
                //@ open_points_to(lp); // for the length of the array
                //@ close_points_to(lp);
                let left_val = left_node.val_area_mut__VeriFast_specialized_usize(old_left_len);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_vals::<K, V>(_, ?a20, lp, ?n20);
                //@ close elem_lent::<V>(a20 as *MaybeUninit<V>, old_left_len, Array_elems(n20.vals), left_val);
                left_val.write(v);
                //@ end_ref_mut_::<MaybeUninit<V>>();
                //@ end_val_area_mut::<K, V>(left_val, old_left_len);
                //@ inited_put(Array_elems(n20.vals), old_left_len, parent_val);

                // Move elements from the right child to the left one.
                move_to_slice(right_node.key_area_mut__VeriFast_specialized_RangeTo(..count - 1), {
                    let dst_keys = left_node.key_area_mut__VeriFast_specialized_Range(old_left_len + 1..new_left_len);
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ assert leaf_no_keys::<K, V>(_, ?a21, rp, ?n21);
                    //@ let e21 = a21 as *MaybeUninit<K>;
                    //@ assert slice_mut_ends::<MaybeUninit<K>>(?r21, e21 + 0, count - 1);
                    //@ assert leaf_no_keys::<K, V>(_, ?a22, lp, ?n22);
                    //@ let e22 = a22 as *MaybeUninit<K>;
                    //@ let r22 = dst_keys as *MaybeUninit<K>;
                    //@ let mk = take(count - 1, Array_elems(n21.keys));
                    //@ inited_weaken(Array_elems(n21.keys), old_right_len, count - 1);
                    //@ inited_take(Array_elems(n21.keys), count - 1, count - 1);
                    //@ array_to_array_(r22);
                    dst_keys
                });
                //@ move_part_mid_after(e22, r22, old_left_len + 1, count - 1, mk, Array_elems(n22.keys));
                //@ part_unchanged_after(e21, r21, 0, count - 1, Array_elems(n21.keys));
                //@ end_keys_lent::<K, V>(a22);
                //@ end_keys_lent::<K, V>(a21);
                move_to_slice(right_node.val_area_mut__VeriFast_specialized_RangeTo(..count - 1), {
                    let dst_vals = left_node.val_area_mut__VeriFast_specialized_Range(old_left_len + 1..new_left_len);
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ assert leaf_no_vals::<K, V>(_, ?a23, rp, ?n23);
                    //@ let e23 = a23 as *MaybeUninit<V>;
                    //@ assert slice_mut_ends::<MaybeUninit<V>>(?r23, e23 + 0, count - 1);
                    //@ assert leaf_no_vals::<K, V>(_, ?a24, lp, ?n24);
                    //@ let e24 = a24 as *MaybeUninit<V>;
                    //@ let r24 = dst_vals as *MaybeUninit<V>;
                    //@ let mv = take(count - 1, Array_elems(n23.vals));
                    //@ inited_weaken(Array_elems(n23.vals), old_right_len, count - 1);
                    //@ inited_take(Array_elems(n23.vals), count - 1, count - 1);
                    //@ array_to_array_(r24);
                    dst_vals
                });
                //@ move_part_mid_after(e24, r24, old_left_len + 1, count - 1, mv, Array_elems(n24.vals));
                //@ part_unchanged_after(e23, r23, 0, count - 1, Array_elems(n23.vals));
                //@ end_vals_lent::<K, V>(a24);
                //@ end_vals_lent::<K, V>(a23);

                // Fill gap where stolen elements used to be.
                let right_keys = right_node.key_area_mut__VeriFast_specialized_RangeTo(..old_right_len);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_keys::<K, V>(_, ?a25, rp, ?n25);
                //@ let e25 = a25 as *MaybeUninit<K>;
                slice_shl(right_keys, count);
                //@ shl_part_after(e25, right_keys as *MaybeUninit<K>, old_right_len, count, Array_elems(n25.keys));
                //@ end_keys_lent::<K, V>(a25);
                let right_vals = right_node.val_area_mut__VeriFast_specialized_RangeTo(..old_right_len);
                //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                //@ assert leaf_no_vals::<K, V>(_, ?a26, rp, ?n26);
                //@ let e26 = a26 as *MaybeUninit<V>;
                slice_shl(right_vals, count);
                //@ shl_part_after(e26, right_vals as *MaybeUninit<V>, old_right_len, count, Array_elems(n26.vals));
                //@ end_vals_lent::<K, V>(a26);
            }

            match (left_node.reborrow_mut().force(), right_node.reborrow_mut().force()) {
                (ForceResult::Internal(mut left), ForceResult::Internal(mut right)) => {
                    steal_right_edges__VeriFast_wrapper(left, right, old_left_len, new_left_len, old_right_len, new_right_len, count);
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ open ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(right_node, _);
                    //@ end_ref_mut(right_node);
                    //@ open ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(left_node, _);
                    //@ end_ref_mut(left_node);
                }
                (ForceResult::Leaf(_), ForceResult::Leaf(_)) => {
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ end_ref_mut_::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>();
                    //@ open ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(right_node, _);
                    //@ end_ref_mut(right_node);
                    //@ open ref_kept::<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>>(left_node, _);
                    //@ end_ref_mut(left_node);
                    //@ open subtree_rest(alloc_id, lp, 0, ql, old_left_len);
                    //@ close subtree_rest(alloc_id, lp, 0, ql, new_left_len);
                    //@ open subtree_rest(alloc_id, rp, 0, qr, old_right_len);
                    //@ close subtree_rest(alloc_id, rp, 0, qr, new_right_len);
                }
                _ => unreachable!(),
            }
        }
    }
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Leaf>, marker::Edge> {
    pub(super) /*VF*/unsafe fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::Edge> {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node.forget_type(), self.idx) }
    }
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Internal>, marker::Edge> {
    pub(super) /*VF*/unsafe fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::Edge> {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node.forget_type(), self.idx) }
    }
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Leaf>, marker::KV> {
    pub(super) /*VF*/unsafe fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::KV> {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_kv(self.node.forget_type(), self.idx) }
    }
}

impl<BorrowType, K, V, Type> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, Type> {
    /// Checks whether the underlying node is an `Internal` node or a `Leaf` node.
    pub(super) /*VF*/unsafe fn force(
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
    pub(super) /*VF*/unsafe fn move_suffix(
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
    pub(super) /*VF*/unsafe fn forget_node_type(self) -> SplitResult<'a, K, V, marker::LeafOrInternal> {
        SplitResult { left: self.left.forget_type(), kv: self.kv, right: self.right.forget_type() }
    }
}

impl<'a, K, V> SplitResult<'a, K, V, marker::Internal> {
    pub(super) /*VF*/unsafe fn forget_node_type(self) -> SplitResult<'a, K, V, marker::LeafOrInternal> {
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
unsafe fn slice_insert<T>(slice: &mut [MaybeUninit<T>], idx: usize, val: T)





{
    //@ array_valid(slice as *MaybeUninit<T>);
    let len = slice.len();
    debug_assert!(len > idx);
    let slice_ptr = slice.as_mut_ptr();
    //@ let c = len - idx - 1;
    //@ array_split(slice_ptr, idx);
    // ignore-tidy-undocumented-unsafe
    unsafe {
        if len > idx + 1 {
            //@ shr_start(slice_ptr + idx, 1, c);
            ptr::copy(slice_ptr.add(idx), slice_ptr.add(idx + 1), len - idx - 1);
            //@ shr_end(slice_ptr + idx, 1, c, take(c, drop(idx, vs)));
            //@ std::mem::array__MaybeUninit_to_array_MaybeUninit(slice_ptr + idx);
            //@ open array::<MaybeUninit<T>>(slice_ptr + idx, 1, _);
            //@ open array::<MaybeUninit<T>>(slice_ptr + idx + 1, 0, _);
        } else {
            //@ open array::<MaybeUninit<T>>(slice_ptr + idx, 1, _);
            //@ open array::<MaybeUninit<T>>(slice_ptr + idx + 1, 0, _);
            //@ close array::<MaybeUninit<T>>(slice_ptr + idx + 1, 0, nil);
        }
        (*slice_ptr.add(idx)).write(val);
        //@ close array::<MaybeUninit<T>>(slice_ptr + idx, c + 1, _);
        //@ array_join(slice_ptr);
    }
}

/// Removes and returns a value from a slice of all initialized elements, leaving behind one
/// trailing uninitialized element.
///
/// # Safety
/// The slice has more than `idx` elements.
unsafe fn slice_remove<T>(slice: &mut [MaybeUninit<T>], idx: usize) -> T
/*@
req (slice as *MaybeUninit<T>)[..slice.len()] |-> ?vs &*& idx < slice.len() &*& slice.len() <= usize::MAX &*&
    nth(idx, vs).inner() == some(?v);
@*/
/*@
ens result == v &*&
    (slice as *MaybeUninit<T>)[..slice.len() - 1] |-> append(take(idx, vs), drop(idx + 1, vs)) &*&
    *(slice as *MaybeUninit<T> + (slice.len() - 1)) |-> ?gap;
@*/
{
    //@ array_valid(slice as *MaybeUninit<T>);
    let len = slice.len();
    debug_assert!(idx < len);
    let slice_ptr = slice.as_mut_ptr();
    //@ let c = len - idx - 1;
    //@ array_split(slice_ptr, idx);
    //@ drop_n_plus_one(idx, vs);
    // ignore-tidy-undocumented-unsafe
    unsafe {
        //@ open array::<MaybeUninit<T>>(slice_ptr + idx, c + 1, _);
        //@ let r = precreate_ref(slice_ptr + idx);
        //@ init_ref_readonly(r, 1/2);
        let ret = (*slice_ptr.add(idx)).assume_init_read();
        //@ end_ref_readonly(r);
        //@ close array::<MaybeUninit<T>>(slice_ptr + idx, c + 1, _);
        //@ shl_start(slice_ptr + idx, 1, c);
        ptr::copy(slice_ptr.add(idx + 1), slice_ptr.add(idx), len - idx - 1);
        //@ shl_end(slice_ptr + idx, 1, c, drop(idx + 1, vs));
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit(slice_ptr + idx + c);
        //@ open array::<MaybeUninit<T>>(slice_ptr + idx + c, 1, _);
        //@ open array::<MaybeUninit<T>>(slice_ptr + idx + c + 1, 0, _);
        //@ array_join(slice_ptr);
        ret
    }
}

/// Shifts the elements in a slice `distance` positions to the left.
///
/// # Safety
/// The slice has at least `distance` elements.
unsafe fn slice_shl<T>(slice: &mut [MaybeUninit<T>], distance: usize)
/*@
req (slice as *MaybeUninit<T>)[..slice.len()] |-> ?vs &*& distance <= slice.len() &*& slice.len() <= usize::MAX &*&
    part_valid::<MaybeUninit<T>>(slice as *MaybeUninit<T>, slice.len());
@*/
/*@
ens (slice as *MaybeUninit<T>)[..slice.len() - distance] |-> drop(distance, vs) &*&
    array::<MaybeUninit<T>>(slice as *MaybeUninit<T> + (slice.len() - distance), distance, _);
@*/
{
    //@ open part_valid(slice as *MaybeUninit<T>, _);
    //@ array_valid(slice as *MaybeUninit<T>);
    let slice_ptr = slice.as_mut_ptr();
    //@ let c = slice.len() - distance;
    //@ array_aligned(slice_ptr, distance);
    // ignore-tidy-undocumented-unsafe
    unsafe {
        // VF: a block in the last argument, to put a ghost command after `slice.len()`
        ptr::copy(slice_ptr.add(distance), slice_ptr, {
            let count = slice.len() - distance;
            //@ shl_start(slice_ptr, distance, c);
            count
        });
    }
    //@ shl_end(slice_ptr, distance, c, drop(distance, vs));
    //@ std::mem::array__MaybeUninit_to_array_MaybeUninit(slice_ptr + c);
}

/// Shifts the elements in a slice `distance` positions to the right.
///
/// # Safety
/// The slice has at least `distance` elements.
unsafe fn slice_shr<T>(slice: &mut [MaybeUninit<T>], distance: usize)
/*@
req (slice as *MaybeUninit<T>)[..slice.len()] |-> ?vs &*& distance <= slice.len() &*& slice.len() <= usize::MAX &*&
    part_valid::<MaybeUninit<T>>(slice as *MaybeUninit<T>, slice.len());
@*/
/*@
ens array::<MaybeUninit<T>>(slice as *MaybeUninit<T>, distance, _) &*&
    array::<MaybeUninit<T>>(slice as *MaybeUninit<T> + distance, slice.len() - distance, take(slice.len() - distance, vs));
@*/
{
    //@ open part_valid(slice as *MaybeUninit<T>, _);
    //@ array_valid(slice as *MaybeUninit<T>);
    let slice_ptr = slice.as_mut_ptr();
    //@ let c = slice.len() - distance;
    //@ array_aligned(slice_ptr, distance);
    // ignore-tidy-undocumented-unsafe
    unsafe {
        // VF: a block in the last argument, to put a ghost command after `slice.len()`
        ptr::copy(slice_ptr, slice_ptr.add(distance), {
            let count = slice.len() - distance;
            //@ shr_start(slice_ptr, distance, c);
            count
        });
    }
    //@ shr_end(slice_ptr, distance, c, take(c, vs));
    //@ std::mem::array__MaybeUninit_to_array_MaybeUninit(slice_ptr);
}

/// Moves all values from a slice of initialized elements to a slice
/// of uninitialized elements, leaving behind `src` as all uninitialized.
/// Works like `dst.copy_from_slice(src)` but does not require `T` to be `Copy`.
/*VF*/unsafe fn move_to_slice<T>(src: &mut [MaybeUninit<T>], dst: &mut [MaybeUninit<T>])
/*@
req (src as *MaybeUninit<T>)[..src.len()] |-> ?vs &*& array_::<MaybeUninit<T>>(dst as *MaybeUninit<T>, dst.len(), _) &*&
    src.len() == dst.len() &*&
    part_valid::<MaybeUninit<T>>(src as *MaybeUninit<T>, src.len()) &*& part_valid::<MaybeUninit<T>>(dst as *MaybeUninit<T>, dst.len());
@*/
//@ ens (src as *MaybeUninit<T>)[..src.len()] |-> vs &*& (dst as *MaybeUninit<T>)[..dst.len()] |-> vs;
{
    //@ open part_valid(src as *MaybeUninit<T>, _);
    //@ open part_valid(dst as *MaybeUninit<T>, _);
    //@ std::mem::array__MaybeUninit_to_array_MaybeUninit(dst as *MaybeUninit<T>);
    //@ array_valid(src as *MaybeUninit<T>);
    //@ array_valid(dst as *MaybeUninit<T>);
    assert!(src.len() == dst.len());
    //@ let r = precreate_slice_ref(src as *MaybeUninit<T>, src.len());
    //@ init_slice_ref_readonly(r);
    // ignore-tidy-undocumented-unsafe
    unsafe {
        // VF: a block in the last argument, to put a ghost command after `dst.as_mut_ptr()`
        ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), {
            let count = src.len();
            //@ array_to_array_(dst as *MaybeUninit<T>);
            count
        });
    }
    //@ end_slice_ref_readonly(r);
}

/*@

// Lemmas for `steal_left`, `steal_right`, `bulk_steal_left` and `bulk_steal_right`. They are here, at the end, so that the
// lines above keep their numbers.

lem drop_append_l<T>(n: i32, xs: list<T>, ys: list<T>)
    req 0 <= n &*& n <= length(xs);
    ens drop(n, append(xs, ys)) == append(drop(n, xs), ys);
{
    match xs { nil => {} cons(x, xs0) => { if n > 0 { drop_append_l(n - 1, xs0, ys); } } }
}

// After `slice_shr(area[..n + c], c)`, where `area[..n + c]` was taken from the array `a` with `get_unchecked_mut`: ends the
// part and puts the array together. The first `n` elements were initialized; they are now at `c..n + c`.
lem shr_part_after<T>(a: *MaybeUninit<T>, r: *MaybeUninit<T>, n: i32, c: i32, xs: list<MaybeUninit<T>>)
    req array::<MaybeUninit<T>>(a, 0, nil) &*& array::<MaybeUninit<T>>(r, c, ?gap) &*&
        array::<MaybeUninit<T>>(r + c, n, take(n, take(n + c, xs))) &*& slice_mut_ends::<MaybeUninit<T>>(r, a + 0, n + c) &*&
        array::<MaybeUninit<T>>(a + (n + c), ?m, drop(n + c, xs)) &*& inited(xs, n) == true &*& 0 <= n &*& 0 <= c &*& n + c <= length(xs);
    ens array::<MaybeUninit<T>>(a, n + c + m, ?ys) &*& inited(drop(c, ys), n) == true;
{
    inited_take(xs, n, n + c);
    close array::<MaybeUninit<T>>(r + (n + c), 0, nil);
    close area::<T>(r + (n + c), 0, 0);
    shr_after(r, n, c, take(n + c, xs));
    assert array::<MaybeUninit<T>>(r, n + c, ?ys0);
    unlend(a, 0, r);
    drop_append_l(c, ys0, drop(n + c, xs));
    inited_append_l(drop(c, ys0), drop(n + c, xs), n);
}

// After a part `i..i + c` was taken from the array `a` with `get_unchecked_mut` and read only: ends it, and the array is as before.
lem part_unchanged_after<T>(a: *T, r: *T, i: i32, c: i32, xs: list<T>)
    req array::<T>(a, i, take(i, xs)) &*& array::<T>(r, c, take(c, drop(i, xs))) &*& slice_mut_ends::<T>(r, a + i, c) &*&
        array::<T>(a + (i + c), ?m, drop(i + c, xs)) &*& 0 <= i &*& 0 <= c &*& i + c <= length(xs);
    ens array::<T>(a, i + c + m, xs);
{
    unlend(a, i, r);
    drop_after(c, i, xs);
    append_take_drop_n(drop(i, xs), c);
    append_take_drop_n(xs, i);
}

// After `ys` was moved into the part `..c` taken from the array `a`: ends the part. The array had a gap at `c`, and `n`
// initialized elements after it.
lem move_part_dst_after<T>(a: *MaybeUninit<T>, r: *MaybeUninit<T>, c: i32, ys: list<MaybeUninit<T>>, xs: list<MaybeUninit<T>>, n: i32)
    req array::<MaybeUninit<T>>(a, 0, nil) &*& array::<MaybeUninit<T>>(r, c, ys) &*& slice_mut_ends::<MaybeUninit<T>>(r, a + 0, c) &*&
        array::<MaybeUninit<T>>(a + c, ?m, drop(c, xs)) &*& inited(ys, c) == true &*& inited(drop(c + 1, xs), n) == true &*&
        0 <= c &*& c < length(xs);
    ens array::<MaybeUninit<T>>(a, c + m, ?zs) &*& inited(zs, c) == true &*& inited(drop(c + 1, zs), n) == true;
{
    unlend(a, 0, r);
    inited_append_l(ys, drop(c, xs), c);
    drop_append(c + 1, ys, drop(c, xs));
    drop_after(1, c, xs);
}

// After `ys`, all initialized, was moved into the part `i..i + c` taken from the array `a`, right after its `i` initialized
// elements: ends the part. Now `i + c` elements are initialized.
lem move_part_mid_after<T>(a: *MaybeUninit<T>, r: *MaybeUninit<T>, i: i32, c: i32, ys: list<MaybeUninit<T>>, xs: list<MaybeUninit<T>>)
    req array::<MaybeUninit<T>>(a, i, take(i, xs)) &*& array::<MaybeUninit<T>>(r, c, ys) &*& slice_mut_ends::<MaybeUninit<T>>(r, a + i, c) &*&
        array::<MaybeUninit<T>>(a + (i + c), ?m, drop(i + c, xs)) &*& inited(xs, i) == true &*& inited(ys, c) == true &*&
        length(ys) == c &*& 0 <= i &*& 0 <= c &*& i + c <= length(xs);
    ens array::<MaybeUninit<T>>(a, i + c + m, ?zs) &*& inited(zs, i + c) == true;
{
    unlend(a, i, r);
    inited_take(xs, i, i);
    inited_append_l(ys, drop(i + c, xs), c);
    inited_append(take(i, xs), append(ys, drop(i + c, xs)), c);
}

// After `slice_shl(area[..n], c)`, where `area[..n]` was taken from the array `a` with `get_unchecked_mut` and had `n`
// initialized elements: ends the part. Now the first `n - c` elements are initialized.
lem shl_part_after<T>(a: *MaybeUninit<T>, r: *MaybeUninit<T>, n: i32, c: i32, xs: list<MaybeUninit<T>>)
    req array::<MaybeUninit<T>>(a, 0, nil) &*& array::<MaybeUninit<T>>(r, n - c, drop(c, take(n, xs))) &*&
        array::<MaybeUninit<T>>(r + (n - c), c, ?gap) &*& slice_mut_ends::<MaybeUninit<T>>(r, a + 0, n) &*&
        array::<MaybeUninit<T>>(a + n, ?m, drop(n, xs)) &*& inited(xs, n) == true &*& 0 <= c &*& c <= n &*& n <= length(xs);
    ens array::<MaybeUninit<T>>(a, n + m, ?ys) &*& inited(ys, n - c) == true;
{
    array_join(r);
    unlend(a, 0, r);
    inited_take(xs, n, n);
    inited_drop(take(n, xs), n, c);
    inited_append_l(drop(c, take(n, xs)), gap, n - c);
    inited_append_l(append(drop(c, take(n, xs)), gap), drop(n, xs), n - c);
}


// What `pop_internal_level` needs if the tree has an internal level: the old root with its allocation, and the first child's own node.
// Nothing below the first child, no other child, and not the edges of the first child. (If there is no internal level, it panics.)
pred root_to_pop<K, V>(alloc_id: alloc_id_t, p: *LeafNode<K, V>, height: usize, child: NonNull<LeafNode<K, V>>, c: LeafNode<K, V>) =
    if height == 0 {
        true
    } else {
        points_to_at_lft(alloc_id.lft, p as *InternalNode<K, V>, ?n) &*&
        alloc_block_in(alloc_id, p as *u8, Layout::new::<InternalNode<K, V>>()) &*&
        nth(0, Array_elems(n.edges)).inner() == some(child) &*&
        *child.as_ptr() |-> c
    };

// What `into_key_val_mut_at` needs of the node itself: plain facts about the addresses of its key and value arrays (they lie within
// the allocation, and are valid pointers to 11 elements). No permission for anything in the node.
fix kv_places<K, V>(p: *LeafNode<K, V>) -> bool {
    pointer_within_limits(&(*p).keys) && pointer_within_limits(&(*p).vals) &&
    slice_ptr_valid::<MaybeUninit<K>>(&(*p).keys as *MaybeUninit<K>, 11) &&
    slice_ptr_valid::<MaybeUninit<V>>(&(*p).vals as *MaybeUninit<V>, 11)
}

// What is left of the key's permission while the shared reference `kr` to it, made by `into_key_val_mut_at`, is in use.
pred key_lent<K>(kp: *MaybeUninit<K>, kr: *MaybeUninit<K>, f: real, mk: MaybeUninit<K>) =
    ref_readonly_end_token(kr, kp, f) &*& [f](*kr |-> mk) &*& std::mem::ref_MaybeUninit_token::<K>(kr, 1);

// Ends that reference: the key's permission is whole again.
lem end_key_lent<K>(kp: *MaybeUninit<K>)
    req key_lent::<K>(kp, ?kr, ?f, ?mk) &*& ref_initialized::<K>(kr as *K);
    ens [f](*kp |-> mk);
{
    open key_lent(kp, kr, f, mk);
    std::mem::close_ref_initialized_MaybeUninit(kr);
    end_ref_readonly(kr);
}

@*/

#[cfg(test)]
mod tests;
