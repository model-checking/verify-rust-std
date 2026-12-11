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
    unsafe fn init(this: *mut Self)
    /*@
    req (*this).parent |-?-> _ &*& (*this).len |-?-> _;
    @*/
    /*@
    ens (*this).parent |-> std::option::Option::None &*& (*this).len |-> 0;
    @*/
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
    fn new<A: AllocatorClone>(alloc: A) -> Box<Self, A>
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        [?q_a]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens thread_token(t) &*& [q_a]lifetime_token(alloc_id.lft) &*&
        std::boxed::Box_in::<btree::node::LeafNode<K, V>, A>(t, result, alloc_id, ?leaf) &*&
        leaf.parent == std::option::Option::None &*& leaf.len == 0;
    @*/
    {
        let mut leaf = Box::new_uninit_in(alloc);
        //@ let ptr = std::boxed::Box_separate_contents(&leaf);
        //@ open_points_to_at_lft(ptr, q_a);
        //@ std::mem::open_MaybeUninit(ptr);
        //@ let p = ptr as *btree::node::LeafNode<K, V>;
        //@ open_points_to_(p);

        // SAFETY: `leaf` points to a `LeafNode`.
        unsafe { LeafNode::init(leaf.as_mut_ptr()) };
        //@ std::mem::MaybeUninit__to_MaybeUninit::<u16>(&(*p).parent_idx);
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit::<K>(&(*p).keys as *std::mem::MaybeUninit<K>);
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit::<V>(&(*p).vals as *std::mem::MaybeUninit<V>);
        //@ close_points_to(p);
        //@ std::mem::close_MaybeUninit(ptr);
        //@ close_points_to_at_lft(ptr);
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
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        [?q_a]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens thread_token(t) &*& [q_a]lifetime_token(alloc_id.lft) &*&
        std::boxed::Box_in::<btree::node::InternalNode<K, V>, A>(t, result, alloc_id, ?inode) &*&
        inode.data.parent == std::option::Option::None &*& inode.data.len == 0;
    @*/
    {
        let mut node = Box::<Self, _>::new_uninit_in(alloc);
        //@ let ptr = std::boxed::Box_separate_contents(&node);
        //@ open_points_to_at_lft(ptr, q_a);
        //@ std::mem::open_MaybeUninit(ptr);
        //@ open_points_to_(ptr as *btree::node::InternalNode<K, V>);

        //@ let p = ptr as *btree::node::InternalNode<K, V>;
        // SAFETY: argument points to the `node.data` `LeafNode`.
        unsafe { LeafNode::init(&raw mut (*node.as_mut_ptr()).data) };
        //@ std::mem::MaybeUninit__to_MaybeUninit::<u16>(&(*p).data.parent_idx);
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit::<K>(&(*p).data.keys as *std::mem::MaybeUninit<K>);
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit::<V>(&(*p).data.vals as *std::mem::MaybeUninit<V>);
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit::<std::ptr::NonNull<btree::node::LeafNode<K, V>>>(&(*p).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>);
        //@ close_points_to(p);
        //@ std::mem::close_MaybeUninit(ptr);
        //@ close_points_to_at_lft(ptr);
        //@ std::boxed::Box_unseparate_contents(&node);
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

/*@

inductive btree_shape<K, V> =
    b_leaf(p: *btree::node::LeafNode<K, V>, len: usize)
  | b_internal(p: *btree::node::LeafNode<K, V>, len: usize, children: list<btree_shape<K, V>>);

fix btree_root<K, V>(s: btree_shape<K, V>) -> *btree::node::LeafNode<K, V> {
    match s {
        b_leaf(p, len) => p,
        b_internal(p, len, children) => p
    }
}

fix btree_len<K, V>(s: btree_shape<K, V>) -> usize {
    match s {
        b_leaf(p, len) => len,
        b_internal(p, len, children) => len
    }
}

inductive btree_ctx<K, V> =
    ctx_root
  | ctx_child(
        parent: std::ptr::NonNull<btree::node::InternalNode<K, V>>,
        parent_ctx: btree_ctx<K, V>,
        left: list<btree_shape<K, V>>,
        right: list<btree_shape<K, V>>
    );

fix ctx_parent_opt<K, V>(ctx: btree_ctx<K, V>) -> std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>> {
    match ctx {
        ctx_root => std::option::Option::None,
        ctx_child(parent, parent_ctx, left, right) => std::option::Option::Some(parent)
    }
}

fix ctx_parent_idx<K, V>(ctx: btree_ctx<K, V>) -> usize {
    match ctx {
        ctx_root => 0,
        ctx_child(parent, parent_ctx, left, right) => length(left)
    }
}

fix ctx_depth<K, V>(ctx: btree_ctx<K, V>) -> usize {
    match ctx {
        ctx_root => 0,
        ctx_child(parent, parent_ctx, left, right) => 1 + ctx_depth(parent_ctx)
    }
}

pred LeafFields<K, V>(
    p: *btree::node::LeafNode<K, V>,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx_mu: std::mem::MaybeUninit<u16>,
    len: u16,
    k_mu: list<std::mem::MaybeUninit<K>>,
    v_mu: list<std::mem::MaybeUninit<V>>
) =
    p as usize != 0 &*&
    (*p).parent |-> par &*&
    (*p).parent_idx |-> pidx_mu &*&
    (*p).len |-> len &*&
    array::<std::mem::MaybeUninit<K>>((&(*p).keys) as *std::mem::MaybeUninit<K>, 11, k_mu) &*&
    array::<std::mem::MaybeUninit<V>>((&(*p).vals) as *std::mem::MaybeUninit<V>, 11, v_mu) &*&
    btree::node::struct_LeafNode_padding(p);

pred InternalFields<K, V>(
    p: *btree::node::InternalNode<K, V>,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx_mu: std::mem::MaybeUninit<u16>,
    len: u16,
    k_mu: list<std::mem::MaybeUninit<K>>,
    v_mu: list<std::mem::MaybeUninit<V>>,
    e_mu: list<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>
) =
    LeafFields::<K, V>(p as *btree::node::LeafNode<K, V>, par, pidx_mu, len, k_mu, v_mu) &*&
    array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, e_mu) &*&
    btree::node::struct_InternalNode_padding(p);

pred NodeMem<K, V>(
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx: usize,
    len: usize,
    k_mu: list<std::mem::MaybeUninit<K>>,
    v_mu: list<std::mem::MaybeUninit<V>>,
    e_mu: list<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>
) =
    0 <= len &*& len <= 11 &*&
    all_init(take(len, k_mu)) == true &*&
    all_init(take(len, v_mu)) == true &*&
    foreach(mu_vals(take(len, k_mu)), own::<K>(t)) &*&
    foreach(mu_vals(take(len, v_mu)), own::<V>(t)) &*&
    if h == 0 {
        LeafFields::<K, V>(p, par, ?pidx_mu, ?len_u16, k_mu, v_mu) &*&
        len == len_u16 &*&
        if par == std::option::Option::None { pidx == 0 } else { pidx_mu.inner() == some(?pidx_u16) &*& pidx == pidx_u16 } &*&
        e_mu == [] &*&
        close_points_to_at_lft_token::<btree::node::LeafNode<K, V>>(1, alloc_id.lft, p, ?q_tok) &*&
        std::alloc::alloc_block_in(alloc_id, p as *u8, std::alloc::Layout::new::<btree::node::LeafNode<K, V>>())
    } else {
        1 <= h &*&
        InternalFields::<K, V>(p as *btree::node::InternalNode<K, V>, par, ?pidx_mu, ?len_u16, k_mu, v_mu, e_mu) &*&
        len == len_u16 &*&
        if par == std::option::Option::None { pidx == 0 } else { pidx_mu.inner() == some(?pidx_u16) &*& pidx == pidx_u16 } &*&
        all_init(take(len + 1, e_mu)) == true &*&
        close_points_to_at_lft_token::<btree::node::InternalNode<K, V>>(1, alloc_id.lft, p as *btree::node::InternalNode<K, V>, ?q_tok) &*&
        std::alloc::alloc_block_in(alloc_id, p as *u8, std::alloc::Layout::new::<btree::node::InternalNode<K, V>>())
    };

pred Subtree<K, V>(
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx: usize,
    s: btree_shape<K, V>
) =
    NodeMem::<K, V>(t, alloc_id, p, h, par, pidx, ?len, ?k_mu, ?v_mu, ?e_mu) &*&
    if h == 0 {
        s == b_leaf(p, len)
    } else {
        s == b_internal(p, len, ?children) &*&
        length(children) == len + 1 &*&
        Subtrees::<K, V>(t, alloc_id, mu_vals(take(len + 1, e_mu)), h - 1, std::option::Option::Some(std::ptr::NonNull::new(p as *btree::node::InternalNode<K, V>)), 0, children)
    };

pred Subtrees<K, V>(
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    ptrs: list<std::ptr::NonNull<btree::node::LeafNode<K, V>>>,
    h: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    start_idx: usize,
    shapes: list<btree_shape<K, V>>
) =
    match ptrs {
        nil => shapes == nil,
        cons(nn, ptrs0) =>
            match shapes {
                nil => false,
                cons(s0, shapes0) =>
                    Subtree::<K, V>(t, alloc_id, nn.as_ptr(), h, par, start_idx, s0) &*&
                    Subtrees::<K, V>(t, alloc_id, ptrs0, h, par, start_idx + 1, shapes0)
            }
    };

pred SubtreesUnlinked<K, V>(
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    ptrs: list<std::ptr::NonNull<btree::node::LeafNode<K, V>>>,
    h: usize,
    shapes: list<btree_shape<K, V>>
) =
    match ptrs {
        nil => shapes == nil,
        cons(nn, ptrs0) =>
            match shapes {
                nil => false,
                cons(s0, shapes0) =>
                    Subtree::<K, V>(t, alloc_id, nn.as_ptr(), h, _, _, s0) &*&
                    SubtreesUnlinked::<K, V>(t, alloc_id, ptrs0, h, shapes0)
            }
    };

pred TreeCtx<K, V>(
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    focus: *btree::node::LeafNode<K, V>,
    h: usize,
    ctx: btree_ctx<K, V>
) =
    match ctx {
        ctx_root => true,
        ctx_child(par, par_ctx, left, right) =>
            h < usize::MAX &*&
            NodeMem::<K, V>(t, alloc_id, par.as_ptr() as *btree::node::LeafNode<K, V>, h + 1, ctx_parent_opt(par_ctx), ctx_parent_idx(par_ctx), ?plen, ?pk_mu, ?pv_mu, ?pe_mu) &*&
            length(left) + 1 + length(right) == plen + 1 &*&
            nth(length(left), mu_vals(take(plen + 1, pe_mu))).as_ptr() == focus &*&
            Subtrees::<K, V>(t, alloc_id, take(length(left), mu_vals(take(plen + 1, pe_mu))), h, std::option::Option::Some(par), 0, left) &*&
            Subtrees::<K, V>(t, alloc_id, drop(length(left) + 1, mu_vals(take(plen + 1, pe_mu))), h, std::option::Option::Some(par), length(left) + 1, right) &*&
            TreeCtx::<K, V>(t, alloc_id, par.as_ptr() as *btree::node::LeafNode<K, V>, h + 1, par_ctx)
    };

pred TreeNode<K, V>(
    f: real,
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    s: btree_shape<K, V>,
    ctx: btree_ctx<K, V>
) =
    0 < f &*& f <= 1 &*&
    [f]Subtree::<K, V>(t, alloc_id, p, h, ctx_parent_opt(ctx), ctx_parent_idx(ctx), s) &*&
    [f]TreeCtx::<K, V>(t, alloc_id, p, h, ctx);

lem subtrees_length<K, V>(
    ptrs: list<std::ptr::NonNull<btree::node::LeafNode<K, V>>>,
    shapes: list<btree_shape<K, V>>
)
    req [?f]Subtrees::<K, V>(?t, ?alloc_id, ptrs, ?h, ?par, ?start_idx, shapes);
    ens [f]Subtrees::<K, V>(t, alloc_id, ptrs, h, par, start_idx, shapes) &*& length(ptrs) == length(shapes);
{
    open [f]Subtrees::<K, V>(t, alloc_id, ptrs, h, par, start_idx, shapes);
    match ptrs {
        nil => {}
        cons(nn, ptrs0) => {
            match shapes {
                nil => {}
                cons(s0, shapes0) => {
                    subtrees_length::<K, V>(ptrs0, shapes0);
                }
            }
        }
    }
    close [f]Subtrees::<K, V>(t, alloc_id, ptrs, h, par, start_idx, shapes);
}

lem subtrees_split<K, V>(
    ptrs: list<std::ptr::NonNull<btree::node::LeafNode<K, V>>>,
    shapes: list<btree_shape<K, V>>,
    n: usize
)
    req [?f]Subtrees::<K, V>(?t, ?alloc_id, ptrs, ?h, ?par, ?start_idx, shapes) &*& 0 <= n &*& n <= length(ptrs);
    ens [f]Subtrees::<K, V>(t, alloc_id, take(n, ptrs), h, par, start_idx, take(n, shapes)) &*&
        [f]Subtrees::<K, V>(t, alloc_id, drop(n, ptrs), h, par, start_idx + n, drop(n, shapes)) &*&
        length(ptrs) == length(shapes);
{
    if n == 0 {
        subtrees_length::<K, V>(ptrs, shapes);
        close [f]Subtrees::<K, V>(t, alloc_id, nil, h, par, start_idx, nil);
    } else {
        open [f]Subtrees::<K, V>(t, alloc_id, ptrs, h, par, start_idx, shapes);
        match ptrs {
            nil => {}
            cons(nn, ptrs0) => {
                match shapes {
                    nil => {}
                    cons(s0, shapes0) => {
                        subtrees_split::<K, V>(ptrs0, shapes0, n - 1);
                        close [f]Subtrees::<K, V>(t, alloc_id, cons(nn, take(n - 1, ptrs0)), h, par, start_idx, cons(s0, take(n - 1, shapes0)));
                    }
                }
            }
        }
    }
}

lem subtrees_join<K, V>(
    ptrs1: list<std::ptr::NonNull<btree::node::LeafNode<K, V>>>,
    shapes1: list<btree_shape<K, V>>,
    ptrs2: list<std::ptr::NonNull<btree::node::LeafNode<K, V>>>,
    shapes2: list<btree_shape<K, V>>
)
    req [?f]Subtrees::<K, V>(?t, ?alloc_id, ptrs1, ?h, ?par, ?start_idx, shapes1) &*&
        [f]Subtrees::<K, V>(t, alloc_id, ptrs2, h, par, start_idx + length(ptrs1), shapes2);
    ens [f]Subtrees::<K, V>(t, alloc_id, append(ptrs1, ptrs2), h, par, start_idx, append(shapes1, shapes2));
{
    open [f]Subtrees::<K, V>(t, alloc_id, ptrs1, h, par, start_idx, shapes1);
    match ptrs1 {
        nil => {}
        cons(nn, ptrs0) => {
            match shapes1 {
                nil => {}
                cons(s0, shapes0) => {
                    subtrees_join::<K, V>(ptrs0, shapes0, ptrs2, shapes2);
                    close [f]Subtrees::<K, V>(t, alloc_id, cons(nn, append(ptrs0, ptrs2)), h, par, start_idx, cons(s0, append(shapes0, shapes2)));
                }
            }
        }
    }
}

lem subtrees_to_unlinked<K, V>(
    ptrs: list<std::ptr::NonNull<btree::node::LeafNode<K, V>>>,
    shapes: list<btree_shape<K, V>>
)
    req Subtrees::<K, V>(?t, ?alloc_id, ptrs, ?h, ?par, ?start_idx, shapes);
    ens SubtreesUnlinked::<K, V>(t, alloc_id, ptrs, h, shapes);
{
    open Subtrees::<K, V>(t, alloc_id, ptrs, h, par, start_idx, shapes);
    match ptrs {
        nil => { close SubtreesUnlinked::<K, V>(t, alloc_id, nil, h, nil); }
        cons(nn, ptrs0) => {
            match shapes {
                nil => {}
                cons(s0, shapes0) => {
                    subtrees_to_unlinked::<K, V>(ptrs0, shapes0);
                    close SubtreesUnlinked::<K, V>(t, alloc_id, cons(nn, ptrs0), h, cons(s0, shapes0));
                }
            }
        }
    }
}

lem subtrees_unlinked_split<K, V>(
    ptrs: list<std::ptr::NonNull<btree::node::LeafNode<K, V>>>,
    shapes: list<btree_shape<K, V>>,
    n: usize
)
    req SubtreesUnlinked::<K, V>(?t, ?alloc_id, ptrs, ?h, shapes) &*& 0 <= n &*& n <= length(ptrs);
    ens SubtreesUnlinked::<K, V>(t, alloc_id, take(n, ptrs), h, take(n, shapes)) &*&
        SubtreesUnlinked::<K, V>(t, alloc_id, drop(n, ptrs), h, drop(n, shapes)) &*&
        length(ptrs) == length(shapes);
{
    if n == 0 {
        open SubtreesUnlinked::<K, V>(t, alloc_id, ptrs, h, shapes);
        match ptrs {
            nil => {
                close SubtreesUnlinked::<K, V>(t, alloc_id, nil, h, nil);
                close SubtreesUnlinked::<K, V>(t, alloc_id, nil, h, nil);
            }
            cons(nn, ptrs0) => {
                match shapes {
                    nil => {}
                    cons(s0, shapes0) => {
                        subtrees_unlinked_split::<K, V>(ptrs0, shapes0, 0);
                        open SubtreesUnlinked::<K, V>(t, alloc_id, nil, h, nil);
                        close SubtreesUnlinked::<K, V>(t, alloc_id, cons(nn, ptrs0), h, cons(s0, shapes0));
                        close SubtreesUnlinked::<K, V>(t, alloc_id, nil, h, nil);
                    }
                }
            }
        }
    } else {
        open SubtreesUnlinked::<K, V>(t, alloc_id, ptrs, h, shapes);
        match ptrs {
            nil => {}
            cons(nn, ptrs0) => {
                match shapes {
                    nil => {}
                    cons(s0, shapes0) => {
                        subtrees_unlinked_split::<K, V>(ptrs0, shapes0, n - 1);
                        close SubtreesUnlinked::<K, V>(t, alloc_id, cons(nn, take(n - 1, ptrs0)), h, cons(s0, take(n - 1, shapes0)));
                    }
                }
            }
        }
    }
}

lem subtrees_unlinked_join<K, V>(
    ptrs1: list<std::ptr::NonNull<btree::node::LeafNode<K, V>>>,
    shapes1: list<btree_shape<K, V>>,
    ptrs2: list<std::ptr::NonNull<btree::node::LeafNode<K, V>>>,
    shapes2: list<btree_shape<K, V>>
)
    req SubtreesUnlinked::<K, V>(?t, ?alloc_id, ptrs1, ?h, shapes1) &*&
        SubtreesUnlinked::<K, V>(t, alloc_id, ptrs2, h, shapes2);
    ens SubtreesUnlinked::<K, V>(t, alloc_id, append(ptrs1, ptrs2), h, append(shapes1, shapes2));
{
    open SubtreesUnlinked::<K, V>(t, alloc_id, ptrs1, h, shapes1);
    match ptrs1 {
        nil => {}
        cons(nn, ptrs0) => {
            match shapes1 {
                nil => {}
                cons(s0, shapes0) => {
                    subtrees_unlinked_join::<K, V>(ptrs0, shapes0, ptrs2, shapes2);
                    close SubtreesUnlinked::<K, V>(t, alloc_id, cons(nn, append(ptrs0, ptrs2)), h, cons(s0, append(shapes0, shapes2)));
                }
            }
        }
    }
}

pred SubtreeMinusParent<K, V>(
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    s: btree_shape<K, V>
) =
    p as usize != 0 &*&
    (*p).len |-> ?len_u16 &*& 0 <= len_u16 &*& len_u16 <= 11 &*&
    array::<std::mem::MaybeUninit<K>>((&(*p).keys) as *std::mem::MaybeUninit<K>, 11, ?k_mu) &*&
    array::<std::mem::MaybeUninit<V>>((&(*p).vals) as *std::mem::MaybeUninit<V>, 11, ?v_mu) &*&
    btree::node::struct_LeafNode_padding(p) &*&
    all_init(take(len_u16, k_mu)) == true &*&
    all_init(take(len_u16, v_mu)) == true &*&
    foreach(mu_vals(take(len_u16, k_mu)), own::<K>(t)) &*&
    foreach(mu_vals(take(len_u16, v_mu)), own::<V>(t)) &*&
    if h == 0 {
        s == b_leaf(p, len_u16) &*&
        close_points_to_at_lft_token::<btree::node::LeafNode<K, V>>(1, alloc_id.lft, p, ?q_tok) &*&
        std::alloc::alloc_block_in(alloc_id, p as *u8, std::alloc::Layout::new::<btree::node::LeafNode<K, V>>())
    } else {
        1 <= h &*&
        s == b_internal(p, len_u16, ?children) &*&
        length(children) == len_u16 + 1 &*&
        array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*(p as *btree::node::InternalNode<K, V>)).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, ?e_mu) &*&
        btree::node::struct_InternalNode_padding(p as *btree::node::InternalNode<K, V>) &*&
        all_init(take(len_u16 + 1, e_mu)) == true &*&
        close_points_to_at_lft_token::<btree::node::InternalNode<K, V>>(1, alloc_id.lft, p as *btree::node::InternalNode<K, V>, ?q_tok) &*&
        std::alloc::alloc_block_in(alloc_id, p as *u8, std::alloc::Layout::new::<btree::node::InternalNode<K, V>>()) &*&
        Subtrees::<K, V>(t, alloc_id, mu_vals(take(len_u16 + 1, e_mu)), h - 1, std::option::Option::Some(std::ptr::NonNull::new(p as *btree::node::InternalNode<K, V>)), 0, children)
    };

lem subtree_extract_parent<K, V>(p: *btree::node::LeafNode<K, V>)
    req Subtree::<K, V>(?t, ?alloc_id, p, ?h, ?par, ?pidx, ?s);
    ens SubtreeMinusParent::<K, V>(t, alloc_id, p, h, s) &*&
        (*p).parent |-> par &*&
        (*p).parent_idx |-> ?pidx_mu &*&
        if par == std::option::Option::None { pidx == 0 } else { pidx_mu.inner() == some(?u) &*& pidx == u };
{
    open Subtree::<K, V>(t, alloc_id, p, h, par, pidx, s);
    open NodeMem::<K, V>(t, alloc_id, p, h, par, pidx, ?len, ?k_mu, ?v_mu, ?e_mu);
    if h == 0 {
        open LeafFields::<K, V>(p, par, ?pidx_mu, ?len_u16, k_mu, v_mu);
    } else {
        open InternalFields::<K, V>(p as *btree::node::InternalNode<K, V>, par, ?pidx_mu, ?len_u16, k_mu, v_mu, e_mu);
        open LeafFields::<K, V>(p, par, pidx_mu, len_u16, k_mu, v_mu);
    }
    close SubtreeMinusParent::<K, V>(t, alloc_id, p, h, s);
}

lem subtree_restore_parent<K, V>(
    p: *btree::node::LeafNode<K, V>,
    new_par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    new_pidx: usize
)
    req SubtreeMinusParent::<K, V>(?t, ?alloc_id, p, ?h, ?s) &*&
        (*p).parent |-> new_par &*&
        (*p).parent_idx |-> ?pidx_mu &*&
        if new_par == std::option::Option::None { new_pidx == 0 } else { pidx_mu.inner() == some(?u) &*& new_pidx == u };
    ens Subtree::<K, V>(t, alloc_id, p, h, new_par, new_pidx, s);
{
    open SubtreeMinusParent::<K, V>(t, alloc_id, p, h, s);
    assert (*p).len |-> ?len_u16;
    assert array::<std::mem::MaybeUninit<K>>((&(*p).keys) as *std::mem::MaybeUninit<K>, 11, ?k_mu);
    assert array::<std::mem::MaybeUninit<V>>((&(*p).vals) as *std::mem::MaybeUninit<V>, 11, ?v_mu);
    close LeafFields::<K, V>(p, new_par, pidx_mu, len_u16, k_mu, v_mu);
    if h == 0 {
        close NodeMem::<K, V>(t, alloc_id, p, 0, new_par, new_pidx, len_u16, k_mu, v_mu, []);
        close Subtree::<K, V>(t, alloc_id, p, 0, new_par, new_pidx, s);
    } else {
        assert array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*(p as *btree::node::InternalNode<K, V>)).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, ?e_mu);
        close InternalFields::<K, V>(p as *btree::node::InternalNode<K, V>, new_par, pidx_mu, len_u16, k_mu, v_mu, e_mu);
        close NodeMem::<K, V>(t, alloc_id, p, h, new_par, new_pidx, len_u16, k_mu, v_mu, e_mu);
        close Subtree::<K, V>(t, alloc_id, p, h, new_par, new_pidx, s);
    }
}

lem zipper_ascend<K, V>(
    focus: *btree::node::LeafNode<K, V>,
    h: usize,
    focus_s: btree_shape<K, V>,
    par: std::ptr::NonNull<btree::node::InternalNode<K, V>>,
    par_ctx: btree_ctx<K, V>,
    left: list<btree_shape<K, V>>,
    right: list<btree_shape<K, V>>
)
    req 0 <= h &*&
        Subtree::<K, V>(?t, ?alloc_id, focus, h, std::option::Option::Some(par), length(left), focus_s) &*&
        TreeCtx::<K, V>(t, alloc_id, focus, h, ctx_child(par, par_ctx, left, right));
    ens Subtree::<K, V>(t, alloc_id, par.as_ptr() as *btree::node::LeafNode<K, V>, h + 1, ctx_parent_opt(par_ctx), ctx_parent_idx(par_ctx), b_internal(par.as_ptr() as *btree::node::LeafNode<K, V>, length(left) + length(right), append(left, cons(focus_s, right)))) &*&
        TreeCtx::<K, V>(t, alloc_id, par.as_ptr() as *btree::node::LeafNode<K, V>, h + 1, par_ctx) &*&
        h < usize::MAX &*& length(left) <= length(left) + length(right) &*& length(left) + length(right) <= 11;
{
    open TreeCtx::<K, V>(t, alloc_id, focus, h, ctx_child(par, par_ctx, left, right));
    let par_leaf = par.as_ptr() as *btree::node::LeafNode<K, V>;
    assert NodeMem::<K, V>(t, alloc_id, par_leaf, h + 1, ctx_parent_opt(par_ctx), ctx_parent_idx(par_ctx), ?plen, ?pk_mu, ?pv_mu, ?pe_mu);
    let edges = mu_vals(take(plen + 1, pe_mu));
    open NodeMem::<K, V>(t, alloc_id, par_leaf, h + 1, ctx_parent_opt(par_ctx), ctx_parent_idx(par_ctx), plen, pk_mu, pv_mu, pe_mu);
    open InternalFields::<K, V>(par_leaf as *btree::node::InternalNode<K, V>, ctx_parent_opt(par_ctx), ?ppidx_mu, ?plen_u16, pk_mu, pv_mu, pe_mu);
    close InternalFields::<K, V>(par_leaf as *btree::node::InternalNode<K, V>, ctx_parent_opt(par_ctx), ppidx_mu, plen_u16, pk_mu, pv_mu, pe_mu);
    close NodeMem::<K, V>(t, alloc_id, par_leaf, h + 1, ctx_parent_opt(par_ctx), ctx_parent_idx(par_ctx), plen, pk_mu, pv_mu, pe_mu);
    mu_vals_length(take(plen + 1, pe_mu));
    let focus_nn = nth(length(left), edges);
    close Subtrees::<K, V>(t, alloc_id, cons(focus_nn, drop(length(left) + 1, edges)), h, std::option::Option::Some(par), length(left), cons(focus_s, right));
    subtrees_join::<K, V>(take(length(left), edges), left, cons(focus_nn, drop(length(left) + 1, edges)), cons(focus_s, right));
    append_take_nth_drop(length(left), edges);
    std::ptr::NonNull_new_as_ptr(par);
    close Subtree::<K, V>(t, alloc_id, par_leaf, h + 1, ctx_parent_opt(par_ctx), ctx_parent_idx(par_ctx), b_internal(par_leaf, plen, append(left, cons(focus_s, right))));
}

pred InsertRecursingPost<K, V>(t: thread_id_t, alloc_id: std::alloc::alloc_id_t, split_root_called: bool) =
    if !split_root_called {
        TreeNode::<K, V>(1, t, alloc_id, ?p, ?h, ?s, ?ctx)
    } else {
        Subtree::<K, V>(t, alloc_id, ?p1, ?h, std::option::Option::None, 0, ?s1) &*&
        Subtree::<K, V>(t, alloc_id, ?p2, h, std::option::Option::None, 0, ?s2)
    };

pred BalancingState<K, V>(
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    parent_ptr: *btree::node::LeafNode<K, V>,
    ph: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    p_pidx: usize,
    plen: usize,
    pidx: usize,
    left_ptr: *btree::node::LeafNode<K, V>,
    llen: usize,
    right_ptr: *btree::node::LeafNode<K, V>,
    rlen: usize,
    children: list<btree_shape<K, V>>
) =
    ph > 0 &*& 0 <= pidx &*& pidx < plen &*& plen <= 11 &*&
    length(children) == plen + 1 &*&
    NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, ?pk_mu, ?pv_mu, ?pe_mu) &*&
    nth(pidx, mu_vals(take(plen + 1, pe_mu))).as_ptr() == left_ptr &*&
    nth(pidx + 1, mu_vals(take(plen + 1, pe_mu))).as_ptr() == right_ptr &*&
    Subtrees::<K, V>(t, alloc_id, take(pidx, mu_vals(take(plen + 1, pe_mu))), ph - 1, std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>)), 0, take(pidx, children)) &*&
    Subtree::<K, V>(t, alloc_id, left_ptr, ph - 1, std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>)), pidx, nth(pidx, children)) &*&
    btree_len(nth(pidx, children)) == llen &*&
    Subtree::<K, V>(t, alloc_id, right_ptr, ph - 1, std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>)), pidx + 1, nth(pidx + 1, children)) &*&
    btree_len(nth(pidx + 1, children)) == rlen &*&
    Subtrees::<K, V>(t, alloc_id, drop(pidx + 2, mu_vals(take(plen + 1, pe_mu))), ph - 1, std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>)), pidx + 2, drop(pidx + 2, children));

lem subtree_to_balancing<K, V>(
    parent_ptr: *btree::node::LeafNode<K, V>,
    ph: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    p_pidx: usize,
    plen: usize,
    pidx: usize,
    children: list<btree_shape<K, V>>
)
    req Subtree::<K, V>(?t, ?alloc_id, parent_ptr, ph, par, p_pidx, b_internal(parent_ptr, plen, children)) &*&
        ph > 0 &*& 0 <= pidx &*& pidx < plen;
    ens BalancingState::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pidx, ?left_ptr, btree_len(nth(pidx, children)), ?right_ptr, btree_len(nth(pidx + 1, children)), children);
{
    open Subtree::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, b_internal(parent_ptr, plen, children));
    assert NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, ?pk_mu, ?pv_mu, ?pe_mu);
    open NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pk_mu, pv_mu, pe_mu);
    open InternalFields::<K, V>(parent_ptr as *btree::node::InternalNode<K, V>, par, ?ppidx_mu, ?plen_u16, pk_mu, pv_mu, pe_mu);
    close InternalFields::<K, V>(parent_ptr as *btree::node::InternalNode<K, V>, par, ppidx_mu, plen_u16, pk_mu, pv_mu, pe_mu);
    close NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pk_mu, pv_mu, pe_mu);
    let edges = mu_vals(take(plen + 1, pe_mu));
    mu_vals_length(take(plen + 1, pe_mu));
    subtrees_split::<K, V>(edges, children, pidx);
    drop_cons_nth(pidx, edges);
    drop_cons_nth(pidx, children);
    open Subtrees::<K, V>(t, alloc_id, drop(pidx, edges), ph - 1, std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>)), pidx, drop(pidx, children));
    drop_cons_nth(pidx + 1, edges);
    drop_cons_nth(pidx + 1, children);
    open Subtrees::<K, V>(t, alloc_id, drop(pidx + 1, edges), ph - 1, std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>)), pidx + 1, drop(pidx + 1, children));
    close BalancingState::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pidx, nth(pidx, edges).as_ptr(), btree_len(nth(pidx, children)), nth(pidx + 1, edges).as_ptr(), btree_len(nth(pidx + 1, children)), children);
}

lem balancing_to_subtree<K, V>(
    parent_ptr: *btree::node::LeafNode<K, V>,
    ph: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    p_pidx: usize,
    plen: usize,
    pidx: usize,
    left_ptr: *btree::node::LeafNode<K, V>,
    llen: usize,
    right_ptr: *btree::node::LeafNode<K, V>,
    rlen: usize,
    children: list<btree_shape<K, V>>
)
    req BalancingState::<K, V>(?t, ?alloc_id, parent_ptr, ph, par, p_pidx, plen, pidx, left_ptr, llen, right_ptr, rlen, children);
    ens Subtree::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, b_internal(parent_ptr, plen, children));
{
    open BalancingState::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pidx, left_ptr, llen, right_ptr, rlen, children);
    assert NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, ?pk_mu, ?pv_mu, ?pe_mu);
    open NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pk_mu, pv_mu, pe_mu);
    open InternalFields::<K, V>(parent_ptr as *btree::node::InternalNode<K, V>, par, ?ppidx_mu, ?plen_u16, pk_mu, pv_mu, pe_mu);
    close InternalFields::<K, V>(parent_ptr as *btree::node::InternalNode<K, V>, par, ppidx_mu, plen_u16, pk_mu, pv_mu, pe_mu);
    close NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pk_mu, pv_mu, pe_mu);
    let edges = mu_vals(take(plen + 1, pe_mu));
    mu_vals_length(take(plen + 1, pe_mu));
    let par_opt = std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>));
    drop_cons_nth(pidx + 1, edges);
    drop_cons_nth(pidx + 1, children);
    close Subtrees::<K, V>(t, alloc_id, drop(pidx + 1, edges), ph - 1, par_opt, pidx + 1, drop(pidx + 1, children));
    drop_cons_nth(pidx, edges);
    drop_cons_nth(pidx, children);
    close Subtrees::<K, V>(t, alloc_id, drop(pidx, edges), ph - 1, par_opt, pidx, drop(pidx, children));
    subtrees_join::<K, V>(take(pidx, edges), take(pidx, children), drop(pidx, edges), drop(pidx, children));
    append_take_drop_n(edges, pidx);
    append_take_drop_n(children, pidx);
    close Subtree::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, b_internal(parent_ptr, plen, children));
}

pred NodeParentRest<K, V>(
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx_mu: std::mem::MaybeUninit<u16>,
    pidx: usize,
    s: btree_shape<K, V>
) =
    p as usize != 0 &*& 0 <= h &*&
    match s {
        b_leaf(sp, len) =>
            h == 0 &*& sp == p &*& 0 <= len &*& len <= 11 &*&
            (*p).len |-> ?len_u16 &*& len == len_u16 &*&
            (*p).keys[..11] |-> ?k_mu &*&
            (*p).vals[..11] |-> ?v_mu &*&
            btree::node::struct_LeafNode_padding::<K, V>(p) &*&
            if par == std::option::Option::None { pidx == 0 } else { pidx_mu.inner() == some(?pidx_u16) &*& pidx == pidx_u16 } &*&
            close_points_to_at_lft_token::<btree::node::LeafNode<K, V>>(1, alloc_id.lft, p, ?q_tok) &*&
            std::alloc::alloc_block_in(alloc_id, p as *u8, std::alloc::Layout::new::<btree::node::LeafNode<K, V>>()) &*&
            all_init(take(len, k_mu)) == true &*&
            foreach(mu_vals(take(len, k_mu)), own::<K>(t)) &*&
            all_init(take(len, v_mu)) == true &*&
            foreach(mu_vals(take(len, v_mu)), own::<V>(t)),
        b_internal(sp, len, children) =>
            1 <= h &*& sp == p &*& 0 <= len &*& len <= 11 &*& length(children) == len + 1 &*&
            (*p).len |-> ?len_u16 &*& len == len_u16 &*&
            (*p).keys[..11] |-> ?k_mu &*&
            (*p).vals[..11] |-> ?v_mu &*&
            btree::node::struct_LeafNode_padding::<K, V>(p) &*&
            (*(p as *btree::node::InternalNode<K, V>)).edges[..12] |-> ?e_mu &*&
            btree::node::struct_InternalNode_padding::<K, V>(p as *btree::node::InternalNode<K, V>) &*&
            if par == std::option::Option::None { pidx == 0 } else { pidx_mu.inner() == some(?pidx_u16) &*& pidx == pidx_u16 } &*&
            close_points_to_at_lft_token::<btree::node::InternalNode<K, V>>(1, alloc_id.lft, p as *btree::node::InternalNode<K, V>, ?q_tok) &*&
            std::alloc::alloc_block_in(alloc_id, p as *u8, std::alloc::Layout::new::<btree::node::InternalNode<K, V>>()) &*&
            all_init(take(len, k_mu)) == true &*&
            foreach(mu_vals(take(len, k_mu)), own::<K>(t)) &*&
            all_init(take(len, v_mu)) == true &*&
            foreach(mu_vals(take(len, v_mu)), own::<V>(t)) &*&
            all_init(take(len + 1, e_mu)) == true &*&
            Subtrees::<K, V>(t, alloc_id, mu_vals(take(len + 1, e_mu)), h - 1, std::option::Option::Some(std::ptr::NonNull::new(p as *btree::node::InternalNode<K, V>)), 0, children)
    };

lem open_subtree_parent_fields<K, V>(
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx: usize,
    s: btree_shape<K, V>
)
    req Subtree::<K, V>(?t, ?alloc_id, p, h, par, pidx, s);
    ens (*p).parent |-> par &*&
        (*p).parent_idx |-> ?pidx_mu &*&
        btree_root(s) == p &*&
        if par == std::option::Option::None { true } else { pidx_mu.inner() == some(?u) &*& pidx == u } &*&
        NodeParentRest::<K, V>(t, alloc_id, p, h, par, pidx_mu, pidx, s);
{
    open Subtree::<K, V>(t, alloc_id, p, h, par, pidx, s);
    open NodeMem::<K, V>(t, alloc_id, p, h, par, pidx, ?len, ?k_mu, ?v_mu, ?e_mu);
    if h == 0 {
        open LeafFields::<K, V>(p, par, ?pidx_mu, len, k_mu, v_mu);
        close NodeParentRest::<K, V>(t, alloc_id, p, h, par, pidx_mu, pidx, s);
    } else {
        open InternalFields::<K, V>(p as *btree::node::InternalNode<K, V>, par, ?pidx_mu, len, k_mu, v_mu, e_mu);
        open LeafFields::<K, V>(p, par, pidx_mu, len, k_mu, v_mu);
        close NodeParentRest::<K, V>(t, alloc_id, p, h, par, pidx_mu, pidx, s);
    }
}

lem close_subtree_parent_fields<K, V>(
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx_mu: std::mem::MaybeUninit<u16>,
    pidx: usize,
    s: btree_shape<K, V>
)
    req (*p).parent |-> par &*&
        (*p).parent_idx |-> pidx_mu &*&
        NodeParentRest::<K, V>(?t, ?alloc_id, p, h, par, pidx_mu, pidx, s);
    ens Subtree::<K, V>(t, alloc_id, p, h, par, pidx, s);
{
    open NodeParentRest::<K, V>(t, alloc_id, p, h, par, pidx_mu, pidx, s);
    match s {
        b_leaf(sp, len) => {
            assert (*p).keys[..11] |-> ?k_mu;
            assert (*p).vals[..11] |-> ?v_mu;
            close LeafFields::<K, V>(p, par, pidx_mu, len, k_mu, v_mu);
            close NodeMem::<K, V>(t, alloc_id, p, h, par, pidx, len, k_mu, v_mu, []);
            close Subtree::<K, V>(t, alloc_id, p, h, par, pidx, s);
        }
        b_internal(sp, len, children) => {
            assert (*p).keys[..11] |-> ?k_mu;
            assert (*p).vals[..11] |-> ?v_mu;
            assert (*(p as *btree::node::InternalNode<K, V>)).edges[..12] |-> ?e_mu;
            close LeafFields::<K, V>(p, par, pidx_mu, len, k_mu, v_mu);
            close InternalFields::<K, V>(p as *btree::node::InternalNode<K, V>, par, pidx_mu, len, k_mu, v_mu, e_mu);
            close NodeMem::<K, V>(t, alloc_id, p, h, par, pidx, len, k_mu, v_mu, e_mu);
            close Subtree::<K, V>(t, alloc_id, p, h, par, pidx, s);
        }
    }
}

pred NodeTail<K, V>(
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx_mu: std::mem::MaybeUninit<u16>,
    pidx: usize,
    len: usize,
    s: btree_shape<K, V>
) =
    0 <= h &*& 0 <= len &*& len <= 11 &*&
    if par == std::option::Option::None { pidx == 0 } else { pidx_mu.inner() == some(?pidx_u16) &*& pidx == pidx_u16 } &*&
    match s {
        b_leaf(sp, slen) =>
            h == 0 &*& sp == p &*& slen == len &*&
            close_points_to_at_lft_token::<btree::node::LeafNode<K, V>>(1, alloc_id.lft, p, ?q_tok) &*&
            std::alloc::alloc_block_in(alloc_id, p as *u8, std::alloc::Layout::new::<btree::node::LeafNode<K, V>>()),
        b_internal(sp, slen, children) =>
            1 <= h &*& sp == p &*& slen == len &*& length(children) == len + 1 &*&
            (*(p as *btree::node::InternalNode<K, V>)).edges[..12] |-> ?e_mu &*&
            btree::node::struct_InternalNode_padding::<K, V>(p as *btree::node::InternalNode<K, V>) &*&
            close_points_to_at_lft_token::<btree::node::InternalNode<K, V>>(1, alloc_id.lft, p as *btree::node::InternalNode<K, V>, ?q_tok) &*&
            std::alloc::alloc_block_in(alloc_id, p as *u8, std::alloc::Layout::new::<btree::node::InternalNode<K, V>>()) &*&
            all_init(take(len + 1, e_mu)) == true &*&
            Subtrees::<K, V>(t, alloc_id, mu_vals(take(len + 1, e_mu)), h - 1, std::option::Option::Some(std::ptr::NonNull::new(p as *btree::node::InternalNode<K, V>)), 0, children)
    };

lem open_node_leaf_part<K, V>(
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx: usize,
    s: btree_shape<K, V>
)
    req Subtree::<K, V>(?t, ?alloc_id, p, h, par, pidx, s);
    ens LeafFields::<K, V>(p, par, ?pidx_mu, btree_len(s) as u16, ?k_mu, ?v_mu) &*&
        0 <= btree_len(s) &*& btree_len(s) <= 11 &*&
        all_init(take(btree_len(s), k_mu)) == true &*&
        foreach(mu_vals(take(btree_len(s), k_mu)), own::<K>(t)) &*&
        all_init(take(btree_len(s), v_mu)) == true &*&
        foreach(mu_vals(take(btree_len(s), v_mu)), own::<V>(t)) &*&
        NodeTail::<K, V>(t, alloc_id, p, h, par, pidx_mu, pidx, btree_len(s), s);
{
    open Subtree::<K, V>(t, alloc_id, p, h, par, pidx, s);
    open NodeMem::<K, V>(t, alloc_id, p, h, par, pidx, ?len, ?k_mu, ?v_mu, ?e_mu);
    if h == 0 {
        open LeafFields::<K, V>(p, par, ?pidx_mu, ?len_u16, k_mu, v_mu);
        close LeafFields::<K, V>(p, par, pidx_mu, len_u16, k_mu, v_mu);
        close NodeTail::<K, V>(t, alloc_id, p, h, par, pidx_mu, pidx, len, s);
    } else {
        open InternalFields::<K, V>(p as *btree::node::InternalNode<K, V>, par, ?pidx_mu, ?len_u16, k_mu, v_mu, e_mu);
        close NodeTail::<K, V>(t, alloc_id, p, h, par, pidx_mu, pidx, len, s);
    }
}

lem close_node_leaf_part<K, V>(
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx_mu: std::mem::MaybeUninit<u16>,
    pidx: usize,
    len: usize,
    k_mu: list<std::mem::MaybeUninit<K>>,
    v_mu: list<std::mem::MaybeUninit<V>>,
    s: btree_shape<K, V>
)
    req LeafFields::<K, V>(p, par, pidx_mu, len as u16, k_mu, v_mu) &*&
        0 <= len &*& len <= 11 &*& len == btree_len(s) &*&
        all_init(take(len, k_mu)) == true &*&
        foreach(mu_vals(take(len, k_mu)), own::<K>(t)) &*&
        all_init(take(len, v_mu)) == true &*&
        foreach(mu_vals(take(len, v_mu)), own::<V>(t)) &*&
        NodeTail::<K, V>(t, alloc_id, p, h, par, pidx_mu, pidx, len, s);
    ens Subtree::<K, V>(t, alloc_id, p, h, par, pidx, s);
{
    open NodeTail::<K, V>(t, alloc_id, p, h, par, pidx_mu, pidx, len, s);
    if h == 0 {
        close NodeMem::<K, V>(t, alloc_id, p, 0, par, pidx, len, k_mu, v_mu, []);
        close Subtree::<K, V>(t, alloc_id, p, 0, par, pidx, s);
    } else {
        assert (*(p as *btree::node::InternalNode<K, V>)).edges[..12] |-> ?e_mu;
        close InternalFields::<K, V>(p as *btree::node::InternalNode<K, V>, par, pidx_mu, len as u16, k_mu, v_mu, e_mu);
        close NodeMem::<K, V>(t, alloc_id, p, h, par, pidx, len, k_mu, v_mu, e_mu);
        close Subtree::<K, V>(t, alloc_id, p, h, par, pidx, s);
    }
}

pred ParentIdxRel<K, V>(
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx_mu: std::mem::MaybeUninit<u16>,
    pidx: usize
) =
    if par == std::option::Option::None { pidx == 0 } else { pidx_mu.inner() == some(?pidx_u16) &*& pidx == pidx_u16 };

lem open_internal_node_mem<K, V>(
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx: usize,
    len: usize
)
    req NodeMem::<K, V>(?t, ?alloc_id, p, h, par, pidx, len, ?k_mu, ?v_mu, ?e_mu) &*& h > 0;
    ens 0 <= len &*& len <= 11 &*& 1 <= h &*&
        all_init(take(len, k_mu)) == true &*&
        all_init(take(len, v_mu)) == true &*&
        all_init(take(len + 1, e_mu)) == true &*&
        foreach(mu_vals(take(len, k_mu)), own::<K>(t)) &*&
        foreach(mu_vals(take(len, v_mu)), own::<V>(t)) &*&
        InternalFields::<K, V>(p as *btree::node::InternalNode<K, V>, par, ?pidx_mu, len as u16, k_mu, v_mu, e_mu) &*&
        ParentIdxRel::<K, V>(par, pidx_mu, pidx) &*&
        close_points_to_at_lft_token::<btree::node::InternalNode<K, V>>(1, alloc_id.lft, p as *btree::node::InternalNode<K, V>, ?q_tok) &*&
        std::alloc::alloc_block_in(alloc_id, p as *u8, std::alloc::Layout::new::<btree::node::InternalNode<K, V>>());
{
    open NodeMem::<K, V>(t, alloc_id, p, h, par, pidx, len, k_mu, v_mu, e_mu);
    open InternalFields::<K, V>(p as *btree::node::InternalNode<K, V>, par, ?pidx_mu, ?len_u16, k_mu, v_mu, e_mu);
    close InternalFields::<K, V>(p as *btree::node::InternalNode<K, V>, par, pidx_mu, len_u16, k_mu, v_mu, e_mu);
    close ParentIdxRel::<K, V>(par, pidx_mu, pidx);
}

lem close_internal_node_mem<K, V>(
    t: thread_id_t,
    p: *btree::node::LeafNode<K, V>,
    h: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    pidx_mu: std::mem::MaybeUninit<u16>,
    pidx: usize,
    len: usize,
    k_mu: list<std::mem::MaybeUninit<K>>,
    v_mu: list<std::mem::MaybeUninit<V>>,
    e_mu: list<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>
)
    req 0 <= len &*& len <= 11 &*& 1 <= h &*&
        all_init(take(len, k_mu)) == true &*&
        all_init(take(len, v_mu)) == true &*&
        all_init(take(len + 1, e_mu)) == true &*&
        foreach(mu_vals(take(len, k_mu)), own::<K>(t)) &*&
        foreach(mu_vals(take(len, v_mu)), own::<V>(t)) &*&
        InternalFields::<K, V>(p as *btree::node::InternalNode<K, V>, par, pidx_mu, len as u16, k_mu, v_mu, e_mu) &*&
        ParentIdxRel::<K, V>(par, pidx_mu, pidx) &*&
        std::alloc::alloc_block_in(?alloc_id, p as *u8, std::alloc::Layout::new::<btree::node::InternalNode<K, V>>()) &*&
        close_points_to_at_lft_token::<btree::node::InternalNode<K, V>>(1, alloc_id.lft, p as *btree::node::InternalNode<K, V>, ?q_tok);
    ens NodeMem::<K, V>(t, alloc_id, p, h, par, pidx, len, k_mu, v_mu, e_mu);
{
    open ParentIdxRel::<K, V>(par, pidx_mu, pidx);
    close NodeMem::<K, V>(t, alloc_id, p, h, par, pidx, len, k_mu, v_mu, e_mu);
}

pred ChildLenRest<K, V>(
    t: thread_id_t,
    alloc_id: std::alloc::alloc_id_t,
    parent_ptr: *btree::node::LeafNode<K, V>,
    ph: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    p_pidx: usize,
    plen: usize,
    children: list<btree_shape<K, V>>,
    cidx: i32,
    child_ptr: *btree::node::LeafNode<K, V>,
    clen: u16
) =
    ph > 0 &*& 0 <= cidx &*& cidx <= plen &*& plen <= 11 &*&
    length(children) == plen + 1 &*&
    NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, ?pk_mu, ?pv_mu, ?pe_mu) &*&
    nth(cidx, mu_vals(take(plen + 1, pe_mu))).as_ptr() == child_ptr &*&
    Subtrees::<K, V>(t, alloc_id, take(cidx, mu_vals(take(plen + 1, pe_mu))), ph - 1, std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>)), 0, take(cidx, children)) &*&
    Subtrees::<K, V>(t, alloc_id, drop(cidx + 1, mu_vals(take(plen + 1, pe_mu))), ph - 1, std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>)), cidx + 1, drop(cidx + 1, children)) &*&
    child_ptr as usize != 0 &*&
    (*child_ptr).parent |-> std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>)) &*&
    (*child_ptr).parent_idx |-> ?cpidx_mu &*&
    (*child_ptr).keys[..11] |-> ?ck_mu &*&
    (*child_ptr).vals[..11] |-> ?cv_mu &*&
    btree::node::struct_LeafNode_padding::<K, V>(child_ptr) &*&
    clen == btree_len(nth(cidx, children)) &*&
    all_init(take(clen, ck_mu)) == true &*&
    foreach(mu_vals(take(clen, ck_mu)), own::<K>(t)) &*&
    all_init(take(clen, cv_mu)) == true &*&
    foreach(mu_vals(take(clen, cv_mu)), own::<V>(t)) &*&
    NodeTail::<K, V>(t, alloc_id, child_ptr, ph - 1, std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>)), cpidx_mu, cidx, clen, nth(cidx, children));

lem open_child_len<K, V>(
    parent_ptr: *btree::node::LeafNode<K, V>,
    ph: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    p_pidx: usize,
    plen: usize,
    children: list<btree_shape<K, V>>,
    cidx: i32
)
    req Subtree::<K, V>(?t, ?alloc_id, parent_ptr, ph, par, p_pidx, b_internal(parent_ptr, plen, children)) &*&
        ph > 0 &*& 0 <= cidx &*& cidx <= plen;
    ens (*(btree_root(nth(cidx, children)))).len |-> ?clen_u16 &*&
        clen_u16 == btree_len(nth(cidx, children)) &*&
        ChildLenRest::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, children, cidx, btree_root(nth(cidx, children)), clen_u16);
{
    open Subtree::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, b_internal(parent_ptr, plen, children));
    assert NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, ?pk_mu, ?pv_mu, ?pe_mu);
    open NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pk_mu, pv_mu, pe_mu);
    open InternalFields::<K, V>(parent_ptr as *btree::node::InternalNode<K, V>, par, ?ppidx_mu, ?plen_u16, pk_mu, pv_mu, pe_mu);
    close InternalFields::<K, V>(parent_ptr as *btree::node::InternalNode<K, V>, par, ppidx_mu, plen_u16, pk_mu, pv_mu, pe_mu);
    close NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pk_mu, pv_mu, pe_mu);
    let edges = mu_vals(take(plen + 1, pe_mu));
    mu_vals_length(take(plen + 1, pe_mu));
    let par_opt = std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>));
    subtrees_split::<K, V>(edges, children, cidx);
    drop_cons_nth(cidx, edges);
    drop_cons_nth(cidx, children);
    open Subtrees::<K, V>(t, alloc_id, drop(cidx, edges), ph - 1, par_opt, cidx, drop(cidx, children));
    let cp = nth(cidx, edges).as_ptr();
    open_node_leaf_part::<K, V>(cp, ph - 1, par_opt, cidx, nth(cidx, children));
    open LeafFields::<K, V>(cp, par_opt, ?cpidx_mu, btree_len(nth(cidx, children)) as u16, ?ck_mu, ?cv_mu);
    open NodeTail::<K, V>(t, alloc_id, cp, ph - 1, par_opt, cpidx_mu, cidx, btree_len(nth(cidx, children)), nth(cidx, children));
    close NodeTail::<K, V>(t, alloc_id, cp, ph - 1, par_opt, cpidx_mu, cidx, btree_len(nth(cidx, children)), nth(cidx, children));
    close ChildLenRest::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, children, cidx, cp, btree_len(nth(cidx, children)) as u16);
}

lem close_child_len<K, V>(
    parent_ptr: *btree::node::LeafNode<K, V>,
    ph: usize,
    par: std::option::Option<std::ptr::NonNull<btree::node::InternalNode<K, V>>>,
    p_pidx: usize,
    plen: usize,
    children: list<btree_shape<K, V>>,
    cidx: i32,
    child_ptr: *btree::node::LeafNode<K, V>,
    clen: u16
)
    req (*child_ptr).len |-> clen &*&
        ChildLenRest::<K, V>(?t, ?alloc_id, parent_ptr, ph, par, p_pidx, plen, children, cidx, child_ptr, clen);
    ens Subtree::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, b_internal(parent_ptr, plen, children));
{
    open ChildLenRest::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, children, cidx, child_ptr, clen);
    assert NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, ?pk_mu, ?pv_mu, ?pe_mu);
    open NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pk_mu, pv_mu, pe_mu);
    open InternalFields::<K, V>(parent_ptr as *btree::node::InternalNode<K, V>, par, ?ppidx_mu, ?plen_u16, pk_mu, pv_mu, pe_mu);
    close InternalFields::<K, V>(parent_ptr as *btree::node::InternalNode<K, V>, par, ppidx_mu, plen_u16, pk_mu, pv_mu, pe_mu);
    close NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pk_mu, pv_mu, pe_mu);
    let par_opt = std::option::Option::Some(std::ptr::NonNull::new(parent_ptr as *btree::node::InternalNode<K, V>));
    assert (*child_ptr).parent_idx |-> ?cpidx_mu;
    assert (*child_ptr).keys[..11] |-> ?ck_mu;
    assert (*child_ptr).vals[..11] |-> ?cv_mu;
    open NodeTail::<K, V>(t, alloc_id, child_ptr, ph - 1, par_opt, cpidx_mu, cidx, clen, nth(cidx, children));
    close LeafFields::<K, V>(child_ptr, par_opt, cpidx_mu, clen, ck_mu, cv_mu);
    match nth(cidx, children) {
        b_leaf(sp, slen) => {
            close NodeMem::<K, V>(t, alloc_id, child_ptr, ph - 1, par_opt, cidx, slen, ck_mu, cv_mu, []);
            close Subtree::<K, V>(t, alloc_id, child_ptr, ph - 1, par_opt, cidx, nth(cidx, children));
        }
        b_internal(sp, slen, chs) => {
            assert (*(child_ptr as *btree::node::InternalNode<K, V>)).edges[..12] |-> ?ce_mu;
            close InternalFields::<K, V>(child_ptr as *btree::node::InternalNode<K, V>, par_opt, cpidx_mu, clen, ck_mu, cv_mu, ce_mu);
            close NodeMem::<K, V>(t, alloc_id, child_ptr, ph - 1, par_opt, cidx, slen, ck_mu, cv_mu, ce_mu);
            close Subtree::<K, V>(t, alloc_id, child_ptr, ph - 1, par_opt, cidx, nth(cidx, children));
        }
    }
    let edges = mu_vals(take(plen + 1, pe_mu));
    mu_vals_length(take(plen + 1, pe_mu));
    drop_cons_nth(cidx, edges);
    drop_cons_nth(cidx, children);
    close Subtrees::<K, V>(t, alloc_id, drop(cidx, edges), ph - 1, par_opt, cidx, drop(cidx, children));
    subtrees_join::<K, V>(take(cidx, edges), take(cidx, children), drop(cidx, edges), drop(cidx, children));
    append_take_drop_n(edges, cidx);
    append_take_drop_n(children, cidx);
    close Subtree::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, b_internal(parent_ptr, plen, children));
}

@*/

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
pred<BorrowType, K, V, Type> <btree::node::NodeRef<BorrowType, K, V, Type>>.own(t, v) = true;

lem btree::node::NodeRef_own_mono<BorrowType0, BorrowType1, K0, K1, V0, V1, Type0, Type1>()
    req type_interp::<BorrowType0>() &*& type_interp::<BorrowType1>() &*& type_interp::<K0>() &*& type_interp::<K1>() &*& type_interp::<V0>() &*& type_interp::<V1>() &*& type_interp::<Type0>() &*& type_interp::<Type1>() &*& btree::node::NodeRef_own::<BorrowType0, K0, V0, Type0>(?t, ?v) &*& is_subtype_of::<BorrowType0, BorrowType1>() == true &*& is_subtype_of::<K0, K1>() == true &*& is_subtype_of::<V0, V1>() == true &*& is_subtype_of::<Type0, Type1>() == true;
    ens type_interp::<BorrowType0>() &*& type_interp::<BorrowType1>() &*& type_interp::<K0>() &*& type_interp::<K1>() &*& type_interp::<V0>() &*& type_interp::<V1>() &*& type_interp::<Type0>() &*& type_interp::<Type1>() &*& btree::node::NodeRef_own::<BorrowType1, K1, V1, Type1>(t, btree::node::NodeRef::<BorrowType1, K1, V1, Type1> { height: upcast(v.height), node: upcast(v.node) });
{
    open btree::node::NodeRef_own::<BorrowType0, K0, V0, Type0>(t, v);
    close btree::node::NodeRef_own::<BorrowType1, K1, V1, Type1>(t, btree::node::NodeRef::<BorrowType1, K1, V1, Type1> { height: upcast(v.height), node: upcast(v.node) });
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
    pub(super) fn new_leaf<A: AllocatorClone>(alloc: A) -> Self
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        [?q_a]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens thread_token(t) &*& [q_a / 2]lifetime_token(alloc_id.lft) &*&
        result.height == 0 &*&
        TreeNode::<K, V>(1, t, alloc_id, result.node.as_ptr(), 0, b_leaf(result.node.as_ptr(), 0), ctx_root);
    @*/
    {
        let leaf = LeafNode::new(alloc);
        //@ close foreach(nil, own::<K>(t));
        //@ close foreach(nil, own::<V>(t));
        Self::from_new_leaf(leaf)
    }

    fn from_new_leaf<A: AllocatorClone>(leaf: Box<LeafNode<K, V>, A>) -> Self
    /*@
    req thread_token(?t) &*&
        std::boxed::Box_in::<btree::node::LeafNode<K, V>, A>(t, leaf, ?alloc_id, ?leaf_v) &*&
        leaf_v.parent == std::option::Option::None &*& leaf_v.len <= 11 &*&
        all_init(take(leaf_v.len, Array_elems(leaf_v.keys))) == true &*&
        all_init(take(leaf_v.len, Array_elems(leaf_v.vals))) == true &*&
        foreach(mu_vals(take(leaf_v.len, Array_elems(leaf_v.keys))), own::<K>(t)) &*&
        foreach(mu_vals(take(leaf_v.len, Array_elems(leaf_v.vals))), own::<V>(t)) &*&
        [?q_a]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens thread_token(t) &*& [q_a / 2]lifetime_token(alloc_id.lft) &*&
        result.height == 0 &*&
        TreeNode::<K, V>(1, t, alloc_id, result.node.as_ptr(), 0, b_leaf(result.node.as_ptr(), leaf_v.len), ctx_root);
    @*/
    {
        // The allocator must be dropped, not leaked.  See also `BTreeMap::alloc`.
        let (node, _alloc) = Box::into_non_null_with_allocator(leaf);
        //@ std::alloc::Allocator_to_own(_alloc);
        //@ let p = node.as_ptr();
        //@ open_points_to_at_lft(p, q_a / 2);
        //@ open_points_to(p);
        //@ let len_u16 = leaf_v.len;
        //@ assert (*p).parent_idx |-> ?pidx_mu;
        //@ assert array::<std::mem::MaybeUninit<K>>((&(*p).keys) as *std::mem::MaybeUninit<K>, 11, ?k_mu);
        //@ assert array::<std::mem::MaybeUninit<V>>((&(*p).vals) as *std::mem::MaybeUninit<V>, 11, ?v_mu);
        //@ close LeafFields::<K, V>(p, std::option::Option::None, pidx_mu, len_u16, k_mu, v_mu);
        //@ close NodeMem::<K, V>(t, alloc_id, p, 0, std::option::Option::None, 0, len_u16, k_mu, v_mu, []);
        //@ close Subtree::<K, V>(t, alloc_id, p, 0, std::option::Option::None, 0, b_leaf(p, len_u16));
        //@ close TreeCtx::<K, V>(t, alloc_id, p, 0, ctx_root);
        //@ close TreeNode::<K, V>(1, t, alloc_id, p, 0, b_leaf(p, len_u16), ctx_root);
        NodeRef { height: 0, node, _marker: PhantomData }
    }
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::Internal> {
    /// Creates a new internal (height > 0) `NodeRef`
    fn new_internal<A: AllocatorClone>(child: Root<K, V>, alloc: A) -> Self
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        [?q_a]lifetime_token(alloc_id.lft) &*&
        0 <= child.height &*& child.height < usize::MAX &*&
        TreeNode::<K, V>(1, t, alloc_id, child.node.as_ptr(), child.height, ?child_s, ctx_root);
    @*/
    /*@
    ens thread_token(t) &*& [q_a / 2]lifetime_token(alloc_id.lft) &*&
        result.height == child.height + 1 &*&
        TreeNode::<K, V>(1, t, alloc_id, result.node.as_ptr(), child.height + 1, b_internal(result.node.as_ptr(), 0, cons(child_s, nil)), ctx_root);
    @*/
    {
        //@ open TreeNode::<K, V>(1, t, alloc_id, child.node.as_ptr(), child.height, child_s, ctx_root);
        //@ open TreeCtx::<K, V>(t, alloc_id, child.node.as_ptr(), child.height, ctx_root);
        // ignore-tidy-undocumented-unsafe
        let mut new_node = unsafe { InternalNode::new(alloc) };
        //@ let p_node = std::boxed::Box_separate_contents(&new_node);
        //@ open_points_to_at_lft(p_node, q_a / 2);
        //@ open_points_to(p_node);
        //@ assert array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_node).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, ?e_mu0);
        //@ array_elem_get::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_node).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, 0);
        new_node.edges[0].write(child.node);
        //@ array_elem_put::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_node).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 0, nil, std::mem::MaybeUninit::new(child.node), drop(1, e_mu0));
        //@ array_elems_roundtrip::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12>(&(*p_node).edges);
        //@ close_points_to(p_node);
        //@ close_points_to_at_lft(p_node);
        //@ std::boxed::Box_unseparate_contents(&new_node);
        //@ close foreach(nil, own::<K>(t));
        //@ close foreach(nil, own::<V>(t));
        //@ close SubtreesUnlinked::<K, V>(t, alloc_id, nil, child.height, nil);
        //@ close SubtreesUnlinked::<K, V>(t, alloc_id, cons(child.node, nil), child.height, cons(child_s, nil));
        NodeRef::from_new_internal(new_node, NonZero::new(child.height + 1).unwrap())
    }

    /// Creates a new internal (height > 0) `NodeRef` from an existing internal node
    fn from_new_internal<A: AllocatorClone>(
        internal: Box<InternalNode<K, V>, A>,
        height: NonZero<usize>,
    ) -> Self
    /*@
    req thread_token(?t) &*&
        std::boxed::Box_in::<btree::node::InternalNode<K, V>, A>(t, internal, ?alloc_id, ?in_v) &*&
        in_v.data.parent == std::option::Option::None &*&
        in_v.data.len <= 11 &*&
        all_init(take(in_v.data.len, Array_elems(in_v.data.keys))) == true &*&
        all_init(take(in_v.data.len, Array_elems(in_v.data.vals))) == true &*&
        foreach(mu_vals(take(in_v.data.len, Array_elems(in_v.data.keys))), own::<K>(t)) &*&
        foreach(mu_vals(take(in_v.data.len, Array_elems(in_v.data.vals))), own::<V>(t)) &*&
        all_init(take(in_v.data.len + 1, Array_elems(in_v.edges))) == true &*&
        SubtreesUnlinked::<K, V>(t, alloc_id, mu_vals(take(in_v.data.len + 1, Array_elems(in_v.edges))), height.get() - 1, ?shapes) &*&
        [?q_a]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens thread_token(t) &*& [q_a / 2]lifetime_token(alloc_id.lft) &*&
        result.height == height.get() &*&
        TreeNode::<K, V>(1, t, alloc_id, result.node.as_ptr(), height.get(), b_internal(result.node.as_ptr(), in_v.data.len, shapes), ctx_root);
    @*/
    {
        // The allocator must be dropped, not leaked.  See also `BTreeMap::alloc`.
        let (node, _alloc) = Box::into_non_null_with_allocator(internal);
        //@ std::alloc::Allocator_to_own(_alloc);
        //@ let p_in = node.as_ptr();
        //@ let p = p_in as *btree::node::LeafNode<K, V>;
        //@ open_points_to_at_lft(p_in, q_a / 2);
        //@ open_points_to(p_in);
        //@ let len_u16 = in_v.data.len;
        //@ assert (*p_in).data.parent_idx |-> ?pidx_mu;
        //@ assert array::<std::mem::MaybeUninit<K>>((&(*p_in).data.keys) as *std::mem::MaybeUninit<K>, 11, ?k_mu);
        //@ assert array::<std::mem::MaybeUninit<V>>((&(*p_in).data.vals) as *std::mem::MaybeUninit<V>, 11, ?v_mu);
        //@ assert array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, ?e_mu);
        //@ std::ptr::NonNull_Sized_as_ptr(node);
        //@ std::num::NonZero_usize_limits(height);
        let mut this = NodeRef { height: height.into(), node: node.cast(), _marker: PhantomData };
        this.borrow_mut().correct_all_childrens_parent_links();
        //@ subtrees_length::<K, V>(mu_vals(take(len_u16 + 1, e_mu)), shapes);
        //@ mu_vals_length(take(len_u16 + 1, e_mu));
        //@ close LeafFields::<K, V>(p, std::option::Option::None, pidx_mu, len_u16, k_mu, v_mu);
        //@ close InternalFields::<K, V>(p_in, std::option::Option::None, pidx_mu, len_u16, k_mu, v_mu, e_mu);
        //@ close NodeMem::<K, V>(t, alloc_id, p, height.get(), std::option::Option::None, 0, len_u16, k_mu, v_mu, e_mu);
        //@ close Subtree::<K, V>(t, alloc_id, p, height.get(), std::option::Option::None, 0, b_internal(p, len_u16, shapes));
        //@ close TreeCtx::<K, V>(t, alloc_id, p, height.get(), ctx_root);
        //@ close TreeNode::<K, V>(1, t, alloc_id, p, height.get(), b_internal(p, len_u16, shapes), ctx_root);
        this
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Unpack a node reference that was packed as `NodeRef::parent`.
    fn from_internal(node: NonNull<InternalNode<K, V>>, height: usize) -> Self
    /*@
    req height > 0;
    @*/
    /*@
    ens result.height == height &*& result.node.as_ptr() == (node.as_ptr() as *btree::node::LeafNode<K, V>);
    @*/
    {
        if cfg!(debug_assertions) { //~allow_dead_code
            assert!(height > 0); //~allow_dead_code
        }
        //@ std::ptr::NonNull_Sized_as_ptr(node);
        NodeRef { height, node: node.cast(), _marker: PhantomData }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Exposes the data of an internal node.
    ///
    /// Returns a raw ptr to avoid invalidating other references to this node.
    fn as_internal_ptr(this: &Self) -> *mut InternalNode<K, V>
    /*@
    req [?f](*this |-> ?r);
    @*/
    /*@
    ens [f](*this |-> r) &*& result == (r.node.as_ptr() as *btree::node::InternalNode<K, V>);
    @*/
    {
        //@ open_points_to(this);
        // SAFETY: the static node type is `Internal`.
        let ptr = this.node.as_ptr() as *mut InternalNode<K, V>;
        //@ close_points_to(this, f);
        ptr
    }
}

impl<'a, K, V> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// Borrows exclusive access to the data of an internal node.
    fn as_internal_mut(&mut self) -> &mut InternalNode<K, V>
    /*@
    req *self |-> ?r &*&
        InternalFields::<K, V>(r.node.as_ptr() as *btree::node::InternalNode<K, V>, ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu, ?e_mu);
    @*/
    /*@
    ens *self |-> r &*&
        result == (r.node.as_ptr() as *btree::node::InternalNode<K, V>) &*&
        InternalFields::<K, V>(result, par, pidx_mu, len, k_mu, v_mu, e_mu);
    @*/
    {
        //@ let r_ref = precreate_ref(self);
        //@ init_ref_readonly(r_ref, 1/2);
        let ptr = Self::as_internal_ptr(self);
        //@ end_ref_readonly(r_ref);
        // ignore-tidy-undocumented-unsafe
        unsafe { &mut *ptr }
    }
}

impl<BorrowType, K, V, Type> NodeRef<BorrowType, K, V, Type> {
    /// Finds the length of the node. This is the number of keys or values.
    /// The number of edges is `len() + 1`.
    /// Note that, despite being safe, calling this function can have the side effect
    /// of invalidating mutable references that unsafe code has created.
    pub(super) fn len(&self) -> usize
    /*@
    req [?f](*self |-> ?r) &*& [?f2]((*(r.node.as_ptr())).len |-> ?n);
    @*/
    /*@
    ens [f](*self |-> r) &*& [f2]((*(r.node.as_ptr())).len |-> n) &*& result == n;
    @*/
    {
        //@ let r_ref = precreate_ref(self);
        //@ init_ref_readonly(r_ref, 1/2);
        // SAFETY: We only access the `len` field here. If BorrowType is marker::ValMut,
        // there might be outstanding mutable references to values that we must not invalidate.
        let res = unsafe { usize::from((*Self::as_leaf_ptr(&*(self as *const Self))).len) };
        //@ end_ref_readonly(r_ref);
        res
    }

    /// Returns the number of levels that the node and leaves are apart. Zero
    /// height means the node is a leaf itself. If you picture trees with the
    /// root on top, the number says at which elevation the node appears.
    /// If you picture trees with leaves on top, the number says how high
    /// the tree extends above the node.
    pub(super) fn height(&self) -> usize
    /*@
    req [?f](*self |-> ?r);
    @*/
    /*@
    ens [f](*self |-> r) &*& result == r.height;
    @*/
    {
        //@ open_points_to(self);
        let h = self.height;
        //@ close_points_to(self, f);
        h
    }

    /// Temporarily takes out another, immutable reference to the same node.
    pub(super) fn reborrow(&self) -> NodeRef<marker::Immut<'_>, K, V, Type>
    /*@
    req [?f](*self |-> ?r);
    @*/
    /*@
    ens [f](*self |-> r) &*& result.height == r.height &*& result.node == r.node;
    @*/
    {
        //@ open_points_to(self);
        let res = NodeRef { height: self.height, node: self.node, _marker: PhantomData };
        //@ close_points_to(self, f);
        res
    }

    /// Exposes the leaf portion of any leaf or internal node.
    ///
    /// Returns a raw ptr to avoid invalidating other references to this node.
    fn as_leaf_ptr(this: &Self) -> *mut LeafNode<K, V>
    /*@
    req [?f](*this |-> ?r);
    @*/
    /*@
    ens [f](*this |-> r) &*& result == r.node.as_ptr();
    @*/
    {
        //@ open_points_to(this);
        // The node must be valid for at least the LeafNode portion.
        // This is not a reference in the NodeRef type because we don't know if
        // it should be unique or shared.
        let p = this.node.as_ptr();
        //@ close_points_to(this, f);
        p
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
    ) -> Result<Handle<NodeRef<BorrowType, K, V, marker::Internal>, marker::Edge>, Self>
    /*@
    req [?f]((*(self.node.as_ptr())).parent |-> ?par) &*&
        [?f2]((*(self.node.as_ptr())).parent_idx |-> ?pidx_mu) &*&
        if par == std::option::Option::None {
            true
        } else {
            pidx_mu.inner() == some(?pidx_u16) &*& self.height < usize::MAX
        };
    @*/
    /*@
    ens [f]((*(self.node.as_ptr())).parent |-> par) &*&
        [f2]((*(self.node.as_ptr())).parent_idx |-> pidx_mu) &*&
        if par == std::option::Option::None {
            result == std::result::Result::Err(self)
        } else {
            par == std::option::Option::Some(?parent_nn) &*&
            result == std::result::Result::Ok(?h) &*&
            h.node.height == self.height + 1 &*&
            h.node.node.as_ptr() == (parent_nn.as_ptr() as *btree::node::LeafNode<K, V>) &*&
            pidx_mu.inner() == some(?pidx_u16) &*&
            h.idx == pidx_u16
        };
    @*/
    {
        const {
            assert!(BorrowType::TRAVERSAL_PERMIT);
        }

        // We need to use raw pointers to nodes because, if BorrowType is marker::ValMut,
        // there might be outstanding mutable references to values that we must not invalidate.
        let leaf_ptr: *const _ = Self::as_leaf_ptr(&self);
        // ignore-tidy-undocumented-unsafe
        let parent_opt = unsafe { (*leaf_ptr).parent };
        let parent_ref = parent_opt.as_ref();
        //@ open_points_to(&self);
        let self_height_ref = &self.height;
        let leaf_ptr_ref = &leaf_ptr;
        let mapped = match parent_ref {
            Some(parent) => {
                //@ std::option::open_points_to_Option_Some(&parent_opt);
                let p_val = *parent;
                //@ std::option::close_points_to_Option_Some(&parent_opt);
                let h = *self_height_ref + 1;
                Some(Handle {
                    node: NodeRef::from_internal(p_val, h),
                    // ignore-tidy-undocumented-unsafe
                    idx: unsafe { usize::from((**leaf_ptr_ref).parent_idx.assume_init()) },
                    _marker: PhantomData,
                })
            }
            None => None,
        };
        //@ close_points_to(&self, 1/2);
        let res = mapped.ok_or(self);
        //@ close_points_to(&self, 1/2);
        res
    }

    pub(super) fn first_edge(self) -> Handle<Self, marker::Edge>
    /*@
    req [?f]((*(self.node.as_ptr())).len |-> ?n);
    @*/
    /*@
    ens [f]((*(self.node.as_ptr())).len |-> n) &*& result.node == self &*& result.idx == 0;
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self, 0) }
    }

    pub(super) fn last_edge(self) -> Handle<Self, marker::Edge>
    /*@
    req [?f]((*(self.node.as_ptr())).len |-> ?n);
    @*/
    /*@
    ens [f]((*(self.node.as_ptr())).len |-> n) &*& result.node == self &*& result.idx == n;
    @*/
    {
        let len = self.len();
        // ignore-tidy-undocumented-unsafe
        let res = unsafe { Handle::new_edge(self, len) };
        //@ close_points_to(&self, 1/2);
        res
    }

    /// Note that `self` must be nonempty.
    pub(super) fn first_kv(self) -> Handle<Self, marker::KV>
    /*@
    req [?f]((*(self.node.as_ptr())).len |-> ?n);
    @*/
    /*@
    ens [f]((*(self.node.as_ptr())).len |-> n) &*& result.node == self &*& result.idx == 0;
    @*/
    {
        let len = self.len();
        assert!(len > 0);
        // ignore-tidy-undocumented-unsafe
        let res = unsafe { Handle::new_kv(self, 0) };
        //@ close_points_to(&self, 1/2);
        res
    }

    /// Note that `self` must be nonempty.
    pub(super) fn last_kv(self) -> Handle<Self, marker::KV>
    /*@
    req [?f]((*(self.node.as_ptr())).len |-> ?n);
    @*/
    /*@
    ens [f]((*(self.node.as_ptr())).len |-> n) &*& result.node == self &*& result.idx == n - 1;
    @*/
    {
        let len = self.len();
        assert!(len > 0);
        // ignore-tidy-undocumented-unsafe
        let res = unsafe { Handle::new_kv(self, len - 1) };
        //@ close_points_to(&self, 1/2);
        res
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
    fn into_leaf(self) -> &'a LeafNode<K, V>
    /*@
    req [?f]LeafFields::<K, V>(self.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu);
    @*/
    /*@
    ens ref_readonly_end_token(&(*result).parent, &(*(self.node.as_ptr())).parent, f / 2) &*&
        ref_readonly_end_token(&(*result).parent_idx, &(*(self.node.as_ptr())).parent_idx, f / 2) &*&
        ref_readonly_end_token(&(*result).len, &(*(self.node.as_ptr())).len, f / 2) &*&
        ref_readonly_end_token(&(*result).keys, &(*(self.node.as_ptr())).keys, f / 2) &*&
        ref_readonly_end_token(&(*result).vals, &(*(self.node.as_ptr())).vals, f / 2) &*&
        ref_padding_end_token(result, self.node.as_ptr(), f / 2) &*&
        ref_initialized(result) &*&
        [f / 2]LeafFields::<K, V>(self.node.as_ptr(), par, pidx_mu, len, k_mu, v_mu) &*&
        [f / 2]LeafFields::<K, V>(result, par, pidx_mu, len, k_mu, v_mu);
    @*/
    {
        let ptr = Self::as_leaf_ptr(&self);
        //@ open [f]LeafFields::<K, V>(ptr, par, pidx_mu, len, k_mu, v_mu);
        //@ let leaf_ref = precreate_ref(ptr);
        //@ btree::node::open_ref_init_perm_LeafNode(leaf_ref);
        //@ init_ref_readonly(&(*leaf_ref).parent, 1/2);
        //@ init_ref_readonly(&(*leaf_ref).parent_idx, 1/2);
        //@ init_ref_readonly(&(*leaf_ref).len, 1/2);
        //@ array_elems_roundtrip::<std::mem::MaybeUninit<K>, 11>(&(*ptr).keys);
        //@ array_to_Array::<std::mem::MaybeUninit<K>, 11>(&(*ptr).keys);
        //@ init_ref_readonly(&(*leaf_ref).keys, 1/2);
        //@ Array_to_array::<std::mem::MaybeUninit<K>, 11>(&(*ptr).keys);
        //@ Array_to_array::<std::mem::MaybeUninit<K>, 11>(&(*leaf_ref).keys);
        //@ array_elems_roundtrip::<std::mem::MaybeUninit<V>, 11>(&(*ptr).vals);
        //@ array_to_Array::<std::mem::MaybeUninit<V>, 11>(&(*ptr).vals);
        //@ init_ref_readonly(&(*leaf_ref).vals, 1/2);
        //@ Array_to_array::<std::mem::MaybeUninit<V>, 11>(&(*ptr).vals);
        //@ Array_to_array::<std::mem::MaybeUninit<V>, 11>(&(*leaf_ref).vals);
        //@ btree::node::init_ref_padding_LeafNode(leaf_ref, 1/2);
        //@ btree::node::close_ref_initialized_LeafNode(leaf_ref);
        //@ close [f / 2]LeafFields::<K, V>(ptr, par, pidx_mu, len, k_mu, v_mu);
        //@ close [f / 2]LeafFields::<K, V>(leaf_ref, par, pidx_mu, len, k_mu, v_mu);
        // SAFETY: there can be no mutable references into this tree borrowed as `Immut`.
        unsafe { &*ptr }
    }

    /// Borrows a view into the keys stored in the node.
    pub(super) fn keys(&self) -> &[K]
    /*@
    req [?f](*self |-> ?r) &*&
        [?f2]LeafFields::<K, V>(r.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu) &*&
        len <= 11 &*& all_init(take(len, k_mu)) == true;
    @*/
    /*@
    ens [f](*self |-> r) &*&
        [f2 / 2]LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len, k_mu, v_mu) &*&
        [f2 / 2]LeafFields::<K, V>(?leaf, par, pidx_mu, len, k_mu, v_mu) &*&
        ref_initialized(leaf) &*&
        ref_readonly_end_token(&(*leaf).parent, &(*(r.node.as_ptr())).parent, f2 / 2) &*&
        ref_readonly_end_token(&(*leaf).parent_idx, &(*(r.node.as_ptr())).parent_idx, f2 / 2) &*&
        ref_readonly_end_token(&(*leaf).len, &(*(r.node.as_ptr())).len, f2 / 2) &*&
        ref_readonly_end_token(&(*leaf).keys, &(*(r.node.as_ptr())).keys, f2 / 2) &*&
        ref_readonly_end_token(&(*leaf).vals, &(*(r.node.as_ptr())).vals, f2 / 2) &*&
        ref_padding_end_token(leaf, r.node.as_ptr(), f2 / 2) &*&
        (result as *K) == (&(*leaf).keys as *K) &*&
        result.len() == len;
    @*/
    {
        let leaf = self.into_leaf();
        //@ open [f2 / 2]LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        //@ btree::node::open_ref_initialized_LeafNode(leaf);
        //@ reborrow_ref_(&(*leaf).keys);
        // ignore-tidy-undocumented-unsafe
        let sub = unsafe { leaf.keys.get_unchecked(..usize::from(leaf.len)) };
        //@ btree::node::close_ref_initialized_LeafNode(leaf);
        //@ array_split((&(*leaf).keys) as *std::mem::MaybeUninit<K>, len);
        //@ all_init_to_mu_all_init(take(len, k_mu));
        // ignore-tidy-undocumented-unsafe
        let res = unsafe { sub.assume_init_ref() };
        //@ array_join((&(*leaf).keys) as *std::mem::MaybeUninit<K>);
        //@ close [f2 / 2]LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        res
    }
}

impl<K, V> NodeRef<marker::Dying, K, V, marker::LeafOrInternal> {
    /// Similar to `ascend`, gets a reference to a node's parent node, but also
    /// deallocates the current node in the process. This is unsafe because the
    /// current node will still be accessible despite being deallocated.
    pub(super) unsafe fn deallocate_and_ascend<A: AllocatorClone>(
        self,
        alloc: A,
    ) -> Option<Handle<NodeRef<marker::Dying, K, V, marker::Internal>, marker::Edge>>
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        0 <= self.height &*&
        if self.height == 0 {
            LeafFields::<K, V>(self.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu) &*&
            close_points_to_at_lft_token::<btree::node::LeafNode<K, V>>(1, alloc_id.lft, self.node.as_ptr(), ?q_tok) &*&
            std::alloc::alloc_block_in(alloc_id, self.node.as_ptr() as *u8, std::alloc::Layout::new::<btree::node::LeafNode<K, V>>()) &*&
            if par == std::option::Option::None { true } else { pidx_mu.inner() == some(?pidx_u16) &*& self.height < usize::MAX }
        } else {
            InternalFields::<K, V>(self.node.as_ptr() as *btree::node::InternalNode<K, V>, ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu, ?e_mu) &*&
            close_points_to_at_lft_token::<btree::node::InternalNode<K, V>>(1, alloc_id.lft, self.node.as_ptr() as *btree::node::InternalNode<K, V>, ?q_tok) &*&
            std::alloc::alloc_block_in(alloc_id, self.node.as_ptr() as *u8, std::alloc::Layout::new::<btree::node::InternalNode<K, V>>()) &*&
            if par == std::option::Option::None { true } else { pidx_mu.inner() == some(?pidx_u16) &*& self.height < usize::MAX }
        };
    @*/
    /*@
    ens thread_token(t) &*& [?q_tok]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ let p_leaf = self.node.as_ptr();
        //@ let p_in = p_leaf as *btree::node::InternalNode<K, V>;
        let height = self.height;
        let node = self.node;
        /*@ {
        if height == 0 {
            open LeafFields::<K, V>(p_leaf, ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu);
        } else {
            open InternalFields::<K, V>(p_in, ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu, ?e_mu);
            open LeafFields::<K, V>(p_leaf, par, pidx_mu, len, k_mu, v_mu);
        }
        } @*/
        let ret = self.ascend().ok();
        /*@ {
        std::ptr::NonNull_Sized_as_ptr(node);
        if height > 0 {
            close_points_to(p_in);
            close_points_to_at_lft::<btree::node::InternalNode<K, V>>(p_in);
            open points_to_at_lft::<btree::node::InternalNode<K, V>>(alloc_id.lft, p_in, _);
            to_u8s__at_lft::<btree::node::InternalNode<K, V>>(p_in);
        } else {
            close_points_to(p_leaf);
            close_points_to_at_lft::<btree::node::LeafNode<K, V>>(p_leaf);
            open points_to_at_lft::<btree::node::LeafNode<K, V>>(alloc_id.lft, p_leaf, _);
            to_u8s__at_lft::<btree::node::LeafNode<K, V>>(p_leaf);
        }
        } @*/
        //@ let a_lft = begin_lifetime();
        //@ let a_ref = precreate_ref(&alloc);
        {
            //@ let_lft 'a = a_lft;
            //@ std::alloc::init_ref_Allocator_at_lifetime_frac::<'a, A>(a_ref);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                alloc.deallocate/*@::<A, 'a>@*/(
                    node.cast(),
                    if height > 0 {
                        Layout::new::<InternalNode<K, V>>()
                    } else {
                        Layout::new::<LeafNode<K, V>>()
                    },
                );
            }
            //@ leak std::alloc::Allocator::<&'a A>(t, a_ref, alloc_id);
        }
        //@ end_lifetime(a_lft);
        //@ std::alloc::end_ref_Allocator_at_lifetime_frac::<A>();
        //@ std::alloc::Allocator_to_own(alloc);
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
    unsafe fn reborrow_mut(&mut self) -> NodeRef<marker::Mut<'_>, K, V, Type>
    /*@
    req *self |-> ?r;
    @*/
    /*@
    ens *self |-> r &*& result.height == r.height &*& result.node == r.node;
    @*/
    {
        //@ open_points_to(self);
        let res = NodeRef { height: self.height, node: self.node, _marker: PhantomData };
        //@ close_points_to(self);
        res
    }

    /// Borrows exclusive access to the leaf portion of a leaf or internal node.
    fn as_leaf_mut(&mut self) -> &mut LeafNode<K, V>
    /*@
    req *self |-> ?r &*&
        LeafFields::<K, V>(r.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu);
    @*/
    /*@
    ens *self |-> r &*& result == r.node.as_ptr() &*&
        LeafFields::<K, V>(result, par, pidx_mu, len, k_mu, v_mu);
    @*/
    {
        //@ let r_ref = precreate_ref(self);
        //@ init_ref_readonly(r_ref, 1/2);
        let ptr = Self::as_leaf_ptr(self);
        //@ end_ref_readonly(r_ref);
        // SAFETY: we have exclusive access to the entire node.
        unsafe { &mut *ptr }
    }

    /// Offers exclusive access to the leaf portion of a leaf or internal node.
    fn into_leaf_mut(mut self) -> &'a mut LeafNode<K, V>
    /*@
    req LeafFields::<K, V>(self.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu);
    @*/
    /*@
    ens result == self.node.as_ptr() &*&
        LeafFields::<K, V>(result, par, pidx_mu, len, k_mu, v_mu);
    @*/
    {
        //@ let r_ref = precreate_ref(&self);
        //@ init_ref_readonly(r_ref, 1/2);
        let ptr = Self::as_leaf_ptr(&mut self);
        //@ end_ref_readonly(r_ref);
        // SAFETY: we have exclusive access to the entire node.
        unsafe { &mut *ptr }
    }

    /// Returns a dormant copy of this node with its lifetime erased which can
    /// be reawakened later.
    pub(super) fn dormant(&self) -> NodeRef<marker::DormantMut, K, V, Type>
    /*@
    req [?f](*self |-> ?r);
    @*/
    /*@
    ens [f](*self |-> r) &*& result.height == r.height &*& result.node == r.node;
    @*/
    {
        //@ open_points_to(self);
        let res = NodeRef { height: self.height, node: self.node, _marker: PhantomData };
        //@ close_points_to(self, f);
        res
    }
}

impl<K, V, Type> NodeRef<marker::DormantMut, K, V, Type> {
    /// Revert to the unique borrow initially captured.
    ///
    /// # Safety
    ///
    /// The reborrow must have ended, i.e., the reference returned by `new` and
    /// all pointers and references derived from it, must not be used anymore.
    pub(super) unsafe fn awaken<'a>(self) -> NodeRef<marker::Mut<'a>, K, V, Type>
    /*@
    req true;
    @*/
    /*@
    ens result.height == self.height &*& result.node == self.node;
    @*/
    {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

impl<K, V, Type> NodeRef<marker::Dying, K, V, Type> {
    /// Borrows exclusive access to the leaf portion of a dying leaf or internal node.
    fn as_leaf_dying(&mut self) -> &mut LeafNode<K, V>
    /*@
    req *self |-> ?r &*&
        LeafFields::<K, V>(r.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu);
    @*/
    /*@
    ens *self |-> r &*& result == r.node.as_ptr() &*&
        LeafFields::<K, V>(result, par, pidx_mu, len, k_mu, v_mu);
    @*/
    {
        //@ let r_ref = precreate_ref(self);
        //@ init_ref_readonly(r_ref, 1/2);
        let ptr = Self::as_leaf_ptr(self);
        //@ end_ref_readonly(r_ref);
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
    /*@
    req *self |-> ?r &*&
        LeafFields::<K, V>(r.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu) &*&
        0 <= std::slice::slice_index_start(index, 11) &*&
        std::slice::slice_index_start(index, 11) <= std::slice::slice_index_end(index, 11) &*&
        std::slice::slice_index_end(index, 11) <= 11;
    @*/
    /*@
    ens *self |-> r &*&
        LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len, k_mu, v_mu) &*&
        (strip_pointer_metadata(result as pointer) as *std::mem::MaybeUninit<K>) == (&(*(r.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + std::slice::slice_index_start(index, 11) &*&
        if std::slice::slice_index_is_elem::<I>() {
            (result as pointer) == ((&(*(r.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + std::slice::slice_index_start(index, 11)) as pointer
        } else {
            pointer_metadata_as_usize((result as pointer).metadata) == std::slice::slice_index_end(index, 11) - std::slice::slice_index_start(index, 11)
        };
    @*/
    {
        // SAFETY: the caller will not be able to call further methods on self
        // until the key slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        let leaf = self.as_leaf_mut/*@::<'a, K, V, Type, 'a>@*/();
        //@ open LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        let res = unsafe { leaf.keys.as_mut_slice().get_unchecked_mut(index) };
        //@ close LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        res
    }

    /// Borrows exclusive access to an element or slice of the node's value storage area.
    ///
    /// # Safety
    /// `index` is in bounds of 0..CAPACITY
    unsafe fn val_area_mut<I, Output: ?Sized>(&mut self, index: I) -> &mut Output
    where
        I: SliceIndex<[MaybeUninit<V>], Output = Output>,
    /*@
    req *self |-> ?r &*&
        LeafFields::<K, V>(r.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu) &*&
        0 <= std::slice::slice_index_start(index, 11) &*&
        std::slice::slice_index_start(index, 11) <= std::slice::slice_index_end(index, 11) &*&
        std::slice::slice_index_end(index, 11) <= 11;
    @*/
    /*@
    ens *self |-> r &*&
        LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len, k_mu, v_mu) &*&
        (strip_pointer_metadata(result as pointer) as *std::mem::MaybeUninit<V>) == (&(*(r.node.as_ptr())).vals as *std::mem::MaybeUninit<V>) + std::slice::slice_index_start(index, 11) &*&
        if std::slice::slice_index_is_elem::<I>() {
            (result as pointer) == ((&(*(r.node.as_ptr())).vals as *std::mem::MaybeUninit<V>) + std::slice::slice_index_start(index, 11)) as pointer
        } else {
            pointer_metadata_as_usize((result as pointer).metadata) == std::slice::slice_index_end(index, 11) - std::slice::slice_index_start(index, 11)
        };
    @*/
    {
        // SAFETY: the caller will not be able to call further methods on self
        // until the value slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        let leaf = self.as_leaf_mut/*@::<'a, K, V, Type, 'a>@*/();
        //@ open LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        let res = unsafe { leaf.vals.as_mut_slice().get_unchecked_mut(index) };
        //@ close LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        res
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
    /*@
    req *self |-> ?r &*&
        InternalFields::<K, V>(r.node.as_ptr() as *btree::node::InternalNode<K, V>, ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu, ?e_mu) &*&
        0 <= std::slice::slice_index_start(index, 12) &*&
        std::slice::slice_index_start(index, 12) <= std::slice::slice_index_end(index, 12) &*&
        std::slice::slice_index_end(index, 12) <= 12;
    @*/
    /*@
    ens *self |-> r &*&
        InternalFields::<K, V>(r.node.as_ptr() as *btree::node::InternalNode<K, V>, par, pidx_mu, len, k_mu, v_mu, e_mu) &*&
        (strip_pointer_metadata(result as pointer) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>) == (&(*(r.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>) + std::slice::slice_index_start(index, 12) &*&
        if std::slice::slice_index_is_elem::<I>() {
            (result as pointer) == ((&(*(r.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>) + std::slice::slice_index_start(index, 12)) as pointer
        } else {
            pointer_metadata_as_usize((result as pointer).metadata) == std::slice::slice_index_end(index, 12) - std::slice::slice_index_start(index, 12)
        };
    @*/
    {
        // SAFETY: the caller will not be able to call further methods on self
        // until the edge slice reference is dropped, as we have unique access
        // for the lifetime of the borrow.
        let inode = self.as_internal_mut/*@::<'a, K, V, 'a>@*/();
        //@ open InternalFields::<K, V>(inode, par, pidx_mu, len, k_mu, v_mu, e_mu);
        let res = unsafe { inode.edges.as_mut_slice().get_unchecked_mut(index) };
        //@ close InternalFields::<K, V>(inode, par, pidx_mu, len, k_mu, v_mu, e_mu);
        res
    }
}

impl<'a, K, V, Type> NodeRef<marker::ValMut<'a>, K, V, Type> {
    /// # Safety
    /// - The node has more than `idx` initialized elements.
    unsafe fn into_key_val_mut_at(mut self, idx: usize) -> (&'a K, &'a mut V)
    /*@
    req [?fk]((&(*(self.node.as_ptr())).keys as *std::mem::MaybeUninit<K>)[..11] |-> ?k_mu) &*&
        (&(*(self.node.as_ptr())).vals as *std::mem::MaybeUninit<V>)[..11] |-> ?v_mu &*&
        0 <= idx &*& idx < 11 &*&
        nth(idx, k_mu).inner() == some(?k_val) &*&
        nth(idx, v_mu).inner() == some(?v_val);
    @*/
    /*@
    ens [fk]((&(*(self.node.as_ptr())).keys as *std::mem::MaybeUninit<K>)[..idx] |-> take(idx, k_mu)) &*&
        [fk](((&(*(self.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + (idx + 1))[..(11 - idx - 1)] |-> drop(idx + 1, k_mu)) &*&
        [fk / 2](*((&(*(self.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + idx) |-> nth(idx, k_mu)) &*&
        ref_readonly_end_token(?k_ref, (&(*(self.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + idx, fk / 2) &*&
        [fk / 2](*k_ref |-> nth(idx, k_mu)) &*&
        ref_initialized(result.0) &*&
        (&(*(self.node.as_ptr())).vals as *std::mem::MaybeUninit<V>)[..idx] |-> take(idx, v_mu) &*&
        ((&(*(self.node.as_ptr())).vals as *std::mem::MaybeUninit<V>) + (idx + 1))[..(11 - idx - 1)] |-> drop(idx + 1, v_mu) &*&
        *(result.1) |-> v_val &*&
        result.0 == k_ref as *K &*&
        result.1 == ((&(*(self.node.as_ptr())).vals as *std::mem::MaybeUninit<V>) + idx) as *V;
    @*/
    {
        //@ let r_ref = precreate_ref(&self);
        //@ init_ref_readonly(r_ref, 1/2);
        // We only create a reference to the one element we are interested in,
        // to avoid aliasing with outstanding references to other elements,
        // in particular, those returned to the caller in earlier iterations.
        let leaf = Self::as_leaf_ptr(&mut self);
        //@ end_ref_readonly(r_ref);
        //@ array_elem_get::<std::mem::MaybeUninit<K>>((&(*leaf).keys) as *std::mem::MaybeUninit<K>, 11, idx);
        //@ array_elem_get::<std::mem::MaybeUninit<V>>((&(*leaf).vals) as *std::mem::MaybeUninit<V>, 11, idx);
        // ignore-tidy-undocumented-unsafe
        let keys = unsafe { &raw const (*leaf).keys };
        // ignore-tidy-undocumented-unsafe
        let vals = unsafe { &raw mut (*leaf).vals };
        // We must coerce to unsized array pointers because of Rust issue #74679.
        let keys: *const [_] = keys;
        let vals: *mut [_] = vals;
        // ignore-tidy-undocumented-unsafe
        let key_ptr = unsafe { keys.get_unchecked(idx) };
        //@ let k_ref = precreate_ref(key_ptr);
        //@ init_ref_readonly(k_ref, 1/2);
        let key = unsafe { (&*key_ptr).assume_init_ref() };
        //@ std::ref_initialized_MaybeUninit_to_T::<K>(k_ref);
        // ignore-tidy-undocumented-unsafe
        let val = unsafe { (&mut *vals.get_unchecked_mut(idx)).assume_init_mut() };
        //@ let klft = begin_lifetime();
        //@ close ref_initialized_::<K>(key)();
        //@ borrow(klft, ref_initialized_::<K>(key));
        //@ full_borrow_into_frac(klft, ref_initialized_::<K>(key));
        let res: (&'a K, &'a mut V) = (key, val);
        //@ end_lifetime(klft);
        //@ borrow_end(klft, ref_initialized_::<K>(key));
        //@ open ref_initialized_::<K>(key)();
        res
    }
}

impl<'a, K: 'a, V: 'a, Type> NodeRef<marker::Mut<'a>, K, V, Type> {
    /// Borrows exclusive access to the length of the node.
    pub(super) fn len_mut(&mut self) -> &mut u16
    /*@
    req *self |-> ?r &*&
        LeafFields::<K, V>(r.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu);
    @*/
    /*@
    ens *self |-> r &*&
        result == &(*(r.node.as_ptr())).len &*&
        (*result |-> len) &*&
        r.node.as_ptr() as usize != 0 &*&
        (*(r.node.as_ptr())).parent |-> par &*&
        (*(r.node.as_ptr())).parent_idx |-> pidx_mu &*&
        array::<std::mem::MaybeUninit<K>>((&(*(r.node.as_ptr())).keys) as *std::mem::MaybeUninit<K>, 11, k_mu) &*&
        array::<std::mem::MaybeUninit<V>>((&(*(r.node.as_ptr())).vals) as *std::mem::MaybeUninit<V>, 11, v_mu) &*&
        btree::node::struct_LeafNode_padding(r.node.as_ptr());
    @*/
    {
        let leaf = self.as_leaf_mut/*@::<'a, K, V, Type, 'a>@*/();
        //@ open LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        &mut leaf.len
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

    /// Helper for single-edge parent-link repair inside loops (works around VeriFast #947).
    unsafe fn correct_edge_parent_link(&mut self, i: usize)
    /*@
    req *self |-> ?r &*& r.height > 0 &*&
        [?f]((*(r.node.as_ptr())).len |-> ?len_u16) &*&
        [?fe]((&(*(r.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> ?e_mu) &*&
        len_u16 <= 11 &*& i <= len_u16 &*&
        nth(i, e_mu).inner() == some(?child_nn) &*&
        (*(child_nn.as_ptr())).parent |-> ?old_par &*&
        (*(child_nn.as_ptr())).parent_idx |-> ?old_pidx;
    @*/
    /*@
    ens *self |-> r &*&
        [f]((*(r.node.as_ptr())).len |-> len_u16) &*&
        [fe]((&(*(r.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> e_mu) &*&
        (*(child_nn.as_ptr())).parent |-> std::option::Option::Some(std::ptr::NonNull::new(r.node.as_ptr() as *btree::node::InternalNode<K, V>)) &*&
        (*(child_nn.as_ptr())).parent_idx |-> ?new_pidx &*&
        new_pidx.inner() == some(?pidx_u16) &*& pidx_u16 == i;
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.reborrow_mut/*@::<'a, K, V, marker::Internal, 'static>@*/(), i) }.correct_parent_link();
    }

    /// Range-specialized verification of `correct_childrens_parent_links` for `core::ops::Range<usize>`.
    unsafe fn correct_childrens_parent_links_range(&mut self, range: core::ops::Range<usize>)
    /*@
    req *self |-> ?r &*& r.height > 0 &*&
        [?f]((*(r.node.as_ptr())).len |-> ?len_u16) &*&
        [?fe]((&(*(r.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> ?e_mu) &*&
        len_u16 <= 11 &*&
        0 <= range.start &*& range.start <= range.end &*& range.end <= len_u16 + 1 &*&
        all_init(take(range.end, e_mu)) == true &*&
        SubtreesUnlinked::<K, V>(?t, ?alloc_id, drop(range.start, mu_vals(take(range.end, e_mu))), r.height - 1, ?shapes);
    @*/
    /*@
    ens *self |-> r &*&
        [f]((*(r.node.as_ptr())).len |-> len_u16) &*&
        [fe]((&(*(r.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> e_mu) &*&
        Subtrees::<K, V>(t, alloc_id, drop(range.start, mu_vals(take(range.end, e_mu))), r.height - 1, std::option::Option::Some(std::ptr::NonNull::new(r.node.as_ptr() as *btree::node::InternalNode<K, V>)), range.start, shapes);
    @*/
    {
        //@ let p_leaf = r.node.as_ptr();
        //@ let p_in = p_leaf as *btree::node::InternalNode<K, V>;
        //@ let par_nn = std::ptr::NonNull::new(p_in);
        //@ let edge_ptrs = mu_vals(take(range.end, e_mu));
        //@ mu_vals_length(take(range.end, e_mu));
        //@ subtrees_unlinked_split::<K, V>(drop(range.start, edge_ptrs), shapes, 0);
        //@ open SubtreesUnlinked::<K, V>(t, alloc_id, nil, r.height - 1, nil);
        //@ close Subtrees::<K, V>(t, alloc_id, nil, r.height - 1, std::option::Option::Some(par_nn), range.start, nil);
        let mut iter = range.into_iter();
        loop {
            /*@
            inv *self |-> r &*&
                [f]((*p_leaf).len |-> len_u16) &*&
                [fe]((&(*p_in).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> e_mu) &*&
                iter |-> ?it &*&
                it.end == range.end &*&
                range.start <= it.start &*& it.start <= range.end &*&
                Subtrees::<K, V>(t, alloc_id, drop(range.start, take(it.start, edge_ptrs)), r.height - 1, std::option::Option::Some(par_nn), range.start, take(it.start - range.start, shapes)) &*&
                SubtreesUnlinked::<K, V>(t, alloc_id, drop(it.start, edge_ptrs), r.height - 1, drop(it.start - range.start, shapes));
            @*/
            let iter_ref = &mut iter;
            match iter_ref.next() {
                None => {
                    //@ open SubtreesUnlinked::<K, V>(t, alloc_id, drop(it.start, edge_ptrs), r.height - 1, drop(it.start - range.start, shapes));
                    break;
                }
                Some(i) => {
                    if cfg!(debug_assertions) { //~allow_dead_code
                        //@ let r_ref = precreate_ref(self); //~allow_dead_code
                        //@ init_ref_readonly(r_ref, 1/2); //~allow_dead_code
                        assert!(i <= self.len()); //~allow_dead_code
                        //@ end_ref_readonly(r_ref); //~allow_dead_code
                    }
                    //@ drop_cons_nth(i, edge_ptrs);
                    //@ drop_cons_nth(i - range.start, shapes);
                    //@ open SubtreesUnlinked::<K, V>(t, alloc_id, drop(i, edge_ptrs), r.height - 1, drop(i - range.start, shapes));
                    //@ let child_nn = nth(i, edge_ptrs);
                    //@ let child_s = nth(i - range.start, shapes);
                    //@ all_init_nth(i, take(range.end, e_mu));
                    //@ subtree_extract_parent::<K, V>(child_nn.as_ptr());
                    // ignore-tidy-undocumented-unsafe
                    unsafe { self.correct_edge_parent_link/*@::<'a, K, V, 'static>@*/(i); }
                    //@ subtree_restore_parent::<K, V>(child_nn.as_ptr(), std::option::Option::Some(par_nn), i);
                    //@ close Subtrees::<K, V>(t, alloc_id, nil, r.height - 1, std::option::Option::Some(par_nn), i + 1, nil);
                    //@ close Subtrees::<K, V>(t, alloc_id, cons(child_nn, nil), r.height - 1, std::option::Option::Some(par_nn), i, cons(child_s, nil));
                    //@ drop_take(range.start, i - range.start, edge_ptrs);
                    //@ drop_take(range.start, i + 1 - range.start, edge_ptrs);
                    //@ nth_drop(i - range.start, range.start, edge_ptrs);
                    //@ take_plus_one(i - range.start, drop(range.start, edge_ptrs));
                    //@ take_plus_one(i - range.start, shapes);
                    //@ subtrees_join::<K, V>(drop(range.start, take(i, edge_ptrs)), take(i - range.start, shapes), cons(child_nn, nil), cons(child_s, nil));
                }
            }
        }
    }

    unsafe fn correct_childrens_parent_links_inclusive(&mut self, range: core::ops::RangeInclusive<usize>)
    /*@
    req *self |-> ?r &*& r.height > 0 &*&
        [?f]((*(r.node.as_ptr())).len |-> ?len_u16) &*&
        [?fe]((&(*(r.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> ?e_mu) &*&
        len_u16 <= 11 &*&
        range == std::ops::RangeInclusive::<usize> { start: 0, end: len_u16, exhausted: false } &*&
        all_init(take(len_u16 + 1, e_mu)) == true &*&
        SubtreesUnlinked::<K, V>(?t, ?alloc_id, mu_vals(take(len_u16 + 1, e_mu)), r.height - 1, ?shapes);
    @*/
    /*@
    ens *self |-> r &*&
        [f]((*(r.node.as_ptr())).len |-> len_u16) &*&
        [fe]((&(*(r.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> e_mu) &*&
        Subtrees::<K, V>(t, alloc_id, mu_vals(take(len_u16 + 1, e_mu)), r.height - 1, std::option::Option::Some(std::ptr::NonNull::new(r.node.as_ptr() as *btree::node::InternalNode<K, V>)), 0, shapes);
    @*/
    {
        //@ let p_leaf = r.node.as_ptr();
        //@ let p_in = p_leaf as *btree::node::InternalNode<K, V>;
        //@ let par_nn = std::ptr::NonNull::new(p_in);
        //@ let len = len_u16 as usize;
        //@ let edge_ptrs = mu_vals(take(len + 1, e_mu));
        //@ mu_vals_length(take(len + 1, e_mu));
        //@ subtrees_unlinked_split::<K, V>(edge_ptrs, shapes, 0);
        //@ open SubtreesUnlinked::<K, V>(t, alloc_id, nil, r.height - 1, nil);
        //@ close Subtrees::<K, V>(t, alloc_id, nil, r.height - 1, std::option::Option::Some(par_nn), 0, nil);
        let mut iter = range.into_iter();
        loop {
            /*@
            inv *self |-> r &*&
                [f]((*p_leaf).len |-> len_u16) &*&
                [fe]((&(*p_in).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> e_mu) &*&
                iter |-> ?it &*&
                it.end == len &*&
                0 <= it.start &*& it.start <= len &*&
                (if it.exhausted { it.start == len } else { true }) &*&
                Subtrees::<K, V>(t, alloc_id, take(if it.exhausted { len + 1 } else { it.start }, edge_ptrs), r.height - 1, std::option::Option::Some(par_nn), 0, take(if it.exhausted { len + 1 } else { it.start }, shapes)) &*&
                SubtreesUnlinked::<K, V>(t, alloc_id, drop(if it.exhausted { len + 1 } else { it.start }, edge_ptrs), r.height - 1, drop(if it.exhausted { len + 1 } else { it.start }, shapes));
            @*/
            let iter_ref = &mut iter;
            match iter_ref.next() {
                None => {
                    //@ open SubtreesUnlinked::<K, V>(t, alloc_id, drop(len + 1, edge_ptrs), r.height - 1, drop(len + 1, shapes));
                    break;
                }
                Some(i) => {
                    if cfg!(debug_assertions) { //~allow_dead_code
                        //@ let r_ref = precreate_ref(self); //~allow_dead_code
                        //@ init_ref_readonly(r_ref, 1/2); //~allow_dead_code
                        assert!(i <= self.len()); //~allow_dead_code
                        //@ end_ref_readonly(r_ref); //~allow_dead_code
                    }
                    //@ drop_cons_nth(i, edge_ptrs);
                    //@ drop_cons_nth(i, shapes);
                    //@ open SubtreesUnlinked::<K, V>(t, alloc_id, drop(i, edge_ptrs), r.height - 1, drop(i, shapes));
                    //@ let child_nn = nth(i, edge_ptrs);
                    //@ let child_s = nth(i, shapes);
                    //@ all_init_nth(i, take(len + 1, e_mu));
                    //@ subtree_extract_parent::<K, V>(child_nn.as_ptr());
                    // ignore-tidy-undocumented-unsafe
                    unsafe { self.correct_edge_parent_link/*@::<'a, K, V, 'static>@*/(i); }
                    //@ subtree_restore_parent::<K, V>(child_nn.as_ptr(), std::option::Option::Some(par_nn), i);
                    //@ close Subtrees::<K, V>(t, alloc_id, nil, r.height - 1, std::option::Option::Some(par_nn), i + 1, nil);
                    //@ close Subtrees::<K, V>(t, alloc_id, cons(child_nn, nil), r.height - 1, std::option::Option::Some(par_nn), i, cons(child_s, nil));
                    //@ subtrees_join::<K, V>(take(i, edge_ptrs), take(i, shapes), cons(child_nn, nil), cons(child_s, nil));
                    //@ take_plus_one(i, edge_ptrs);
                    //@ take_plus_one(i, shapes);
                }
            }
        }
    }

    fn correct_all_childrens_parent_links(&mut self)
    /*@
    req *self |-> ?r &*& r.height > 0 &*&
        [?f]((*(r.node.as_ptr())).len |-> ?len_u16) &*&
        [?fe]((&(*(r.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> ?e_mu) &*&
        len_u16 <= 11 &*&
        all_init(take(len_u16 + 1, e_mu)) == true &*&
        SubtreesUnlinked::<K, V>(?t, ?alloc_id, mu_vals(take(len_u16 + 1, e_mu)), r.height - 1, ?shapes);
    @*/
    /*@
    ens *self |-> r &*&
        [f]((*(r.node.as_ptr())).len |-> len_u16) &*&
        [fe]((&(*(r.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> e_mu) &*&
        Subtrees::<K, V>(t, alloc_id, mu_vals(take(len_u16 + 1, e_mu)), r.height - 1, std::option::Option::Some(std::ptr::NonNull::new(r.node.as_ptr() as *btree::node::InternalNode<K, V>)), 0, shapes);
    @*/
    {
        //@ let r_ref0 = precreate_ref(self);
        //@ init_ref_readonly(r_ref0, 1/2);
        let len = self.len();
        //@ end_ref_readonly(r_ref0);
        // ignore-tidy-undocumented-unsafe
        unsafe { self.correct_childrens_parent_links_inclusive/*@::<'a, K, V, 'static>@*/(0..=len); }
    }
}

impl<'a, K: 'a, V: 'a> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal> {
    /// Sets the node's link to its parent edge,
    /// without invalidating other references to the node.
    fn set_parent_link(&mut self, parent: NonNull<InternalNode<K, V>>, parent_idx: usize)
    /*@
    req *self |-> ?r &*&
        (*(r.node.as_ptr())).parent |-> ?old_par &*&
        (*(r.node.as_ptr())).parent_idx |-> ?old_pidx &*&
        parent_idx <= u16::MAX;
    @*/
    /*@
    ens *self |-> r &*&
        (*(r.node.as_ptr())).parent |-> std::option::Option::Some(parent) &*&
        (*(r.node.as_ptr())).parent_idx |-> ?pidx_mu &*&
        pidx_mu.inner() == some(?pidx_u16) &*& pidx_u16 == parent_idx;
    @*/
    {
        //@ let r_ref = precreate_ref(self);
        //@ init_ref_readonly(r_ref, 1/2);
        let leaf = Self::as_leaf_ptr(self);
        //@ end_ref_readonly(r_ref);
        // ignore-tidy-undocumented-unsafe
        unsafe { (*leaf).parent = Some(parent) };
        //@ points_to_limits(&(*leaf).parent_idx);
        // ignore-tidy-undocumented-unsafe
        unsafe { (*leaf).parent_idx.write(parent_idx as u16) };
    }
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::LeafOrInternal> {
    /// Clears the root's link to its parent edge.
    fn clear_parent_link(&mut self)
    /*@
    req *self |-> ?r &*&
        LeafFields::<K, V>(r.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu);
    @*/
    /*@
    ens *self |-> r &*&
        LeafFields::<K, V>(r.node.as_ptr(), std::option::Option::None, pidx_mu, len, k_mu, v_mu);
    @*/
    {
        let mut root_node = self.borrow_mut();
        let leaf = root_node.as_leaf_mut();
        //@ open LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        leaf.parent = None;
        //@ close LeafFields::<K, V>(leaf, std::option::Option::None, pidx_mu, len, k_mu, v_mu);
    }
}

impl<K, V> NodeRef<marker::Owned, K, V, marker::LeafOrInternal> {
    /// Returns a new owned tree, with its own root node that is initially empty.
    pub(super) fn new<A: AllocatorClone>(alloc: A) -> Self
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        [?q_a]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens thread_token(t) &*& [q_a / 2]lifetime_token(alloc_id.lft) &*&
        result.height == 0 &*&
        TreeNode::<K, V>(1, t, alloc_id, result.node.as_ptr(), 0, b_leaf(result.node.as_ptr(), 0), ctx_root);
    @*/
    {
        NodeRef::new_leaf(alloc).forget_type()
    }

    /// Adds a new internal node with a single edge pointing to the previous root node,
    /// make that new node the root node, and return it. This increases the height by 1
    /// and is the opposite of `pop_internal_level`.
    pub(super) fn push_internal_level<A: AllocatorClone>(
        &mut self,
        alloc: A,
    ) -> NodeRef<marker::Mut<'_>, K, V, marker::Internal>
    /*@
    req thread_token(?t) &*& *self |-> ?r &*&
        std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        [?q_a]lifetime_token(alloc_id.lft) &*&
        0 <= r.height &*& r.height < usize::MAX &*&
        TreeNode::<K, V>(1, t, alloc_id, r.node.as_ptr(), r.height, ?old_s, ctx_root);
    @*/
    /*@
    ens thread_token(t) &*& *self |-> ?r_new &*&
        [q_a / 2]lifetime_token(alloc_id.lft) &*&
        r_new.height == r.height + 1 &*&
        result.height == r_new.height &*& result.node == r_new.node &*&
        TreeNode::<K, V>(1, t, alloc_id, r_new.node.as_ptr(), r_new.height, b_internal(r_new.node.as_ptr(), 0, cons(old_s, nil)), ctx_root);
    @*/
    {
        let this = &mut *self;
        let this = &mut *this;
        let guard = super::mem::PanicGuard;
        //@ close <btree::mem::PanicGuard>.own(t, guard);
        // ignore-tidy-undocumented-unsafe
        let old_root = unsafe { ptr::read(this) };
        let new_root = NodeRef::new_internal(old_root, alloc).forget_type();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            ptr::write(this, new_root);
        }
        core::mem::forget(guard);

        // `self.borrow_mut()`, except that we just forgot we're internal now:
        //@ open_points_to(self);
        let res = NodeRef { height: self.height, node: self.node, _marker: PhantomData };
        //@ close_points_to(self);
        res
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
    pub(super) fn pop_internal_level<A: AllocatorClone>(&mut self, alloc: A)
    /*@
    req thread_token(?t) &*& *self |-> ?r &*&
        std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        r.height > 0 &*&
        TreeNode::<K, V>(1, t, alloc_id, r.node.as_ptr(), r.height, b_internal(r.node.as_ptr(), 0, cons(?child_s, nil)), ctx_root);
    @*/
    /*@
    ens thread_token(t) &*& *self |-> ?r_new &*&
        [?q_tok]lifetime_token(alloc_id.lft) &*&
        r_new.height == r.height - 1 &*&
        TreeNode::<K, V>(1, t, alloc_id, r_new.node.as_ptr(), r_new.height, child_s, ctx_root);
    @*/
    {
        //@ open TreeNode::<K, V>(1, t, alloc_id, r.node.as_ptr(), r.height, b_internal(r.node.as_ptr(), 0, cons(child_s, nil)), ctx_root);
        //@ open TreeCtx::<K, V>(t, alloc_id, r.node.as_ptr(), r.height, ctx_root);
        //@ open Subtree::<K, V>(t, alloc_id, r.node.as_ptr(), r.height, std::option::Option::None, 0, b_internal(r.node.as_ptr(), 0, cons(child_s, nil)));
        //@ open NodeMem::<K, V>(t, alloc_id, r.node.as_ptr(), r.height, std::option::Option::None, 0, 0, ?k_mu, ?v_mu, ?e_mu);
        //@ open foreach(nil, own::<K>(t));
        //@ open foreach(nil, own::<V>(t));
        //@ open_points_to(self);
        assert!(self.height > 0); //~allow_dead_code

        let top = self.node;
        //@ close_points_to(self);

        // SAFETY: we asserted to be internal.
        let mut internal_self = unsafe { self.borrow_mut().cast_to_internal_unchecked() };
        let internal_node = internal_self.as_internal_mut();
        //@ open InternalFields::<K, V>(internal_node, std::option::Option::None, ?pidx_mu, 0, k_mu, v_mu, e_mu);
        //@ all_init_nth(0, take(1, e_mu));
        //@ take_plus_one(0, e_mu);
        //@ array_elem_get::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*internal_node).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, 0);
        //@ open Subtrees::<K, V>(t, alloc_id, mu_vals(take(1, e_mu)), r.height - 1, std::option::Option::Some(std::ptr::NonNull::new(internal_node)), 0, cons(child_s, nil));
        //@ open Subtrees::<K, V>(t, alloc_id, nil, r.height - 1, std::option::Option::Some(std::ptr::NonNull::new(internal_node)), 1, nil);
        //@ let child_nn = head(mu_vals(take(1, e_mu)));
        //@ open_points_to(self);
        //@ let e0_ref = precreate_ref((&(*internal_node).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>);
        //@ init_ref_readonly(e0_ref, 1/2);
        // SAFETY: the first edge is always initialized.
        self.node = unsafe { internal_node.edges[0].assume_init_read() };
        //@ end_ref_readonly(e0_ref);
        self.height -= 1;
        //@ close_points_to(self);
        //@ open Subtree::<K, V>(t, alloc_id, child_nn.as_ptr(), r.height - 1, std::option::Option::Some(std::ptr::NonNull::new(internal_node)), 0, child_s);
        //@ open NodeMem::<K, V>(t, alloc_id, child_nn.as_ptr(), r.height - 1, std::option::Option::Some(std::ptr::NonNull::new(internal_node)), 0, ?clen, ?ck_mu, ?cv_mu, ?ce_mu);
        //@ if r.height - 1 != 0 { open InternalFields::<K, V>(child_nn.as_ptr() as *btree::node::InternalNode<K, V>, std::option::Option::Some(std::ptr::NonNull::new(internal_node)), ?cpidx_mu, ?clen_u16, ck_mu, cv_mu, ce_mu); }
        self.clear_parent_link();
        //@ if r.height - 1 != 0 { assert LeafFields::<K, V>(child_nn.as_ptr(), std::option::Option::None, ?cpidx_mu2, ?clen_u162, ck_mu, cv_mu); close InternalFields::<K, V>(child_nn.as_ptr() as *btree::node::InternalNode<K, V>, std::option::Option::None, cpidx_mu2, clen_u162, ck_mu, cv_mu, ce_mu); }
        //@ close NodeMem::<K, V>(t, alloc_id, child_nn.as_ptr(), r.height - 1, std::option::Option::None, 0, clen, ck_mu, cv_mu, ce_mu);
        //@ close Subtree::<K, V>(t, alloc_id, child_nn.as_ptr(), r.height - 1, std::option::Option::None, 0, child_s);
        //@ close TreeCtx::<K, V>(t, alloc_id, child_nn.as_ptr(), r.height - 1, ctx_root);
        //@ close TreeNode::<K, V>(1, t, alloc_id, child_nn.as_ptr(), r.height - 1, child_s, ctx_root);

        //@ append_take_nth_drop(0, e_mu);
        //@ array_elem_put::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*internal_node).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 0, nil, nth(0, e_mu), drop(1, e_mu));
        //@ open LeafFields::<K, V>(internal_node as *btree::node::LeafNode<K, V>, std::option::Option::None, pidx_mu, 0, k_mu, v_mu);
        //@ close_points_to(internal_node);
        //@ close_points_to_at_lft::<btree::node::InternalNode<K, V>>(internal_node);
        //@ open points_to_at_lft::<btree::node::InternalNode<K, V>>(alloc_id.lft, internal_node, _);
        //@ to_u8s__at_lft::<btree::node::InternalNode<K, V>>(internal_node);
        //@ std::ptr::NonNull_Sized_as_ptr(top);
        //@ let a_lft = begin_lifetime();
        //@ let a_ref = precreate_ref(&alloc);
        {
            //@ let_lft 'a = a_lft;
            //@ std::alloc::init_ref_Allocator_at_lifetime_frac::<'a, A>(a_ref);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                alloc.deallocate/*@::<A, 'a>@*/(top.cast(), Layout::new::<InternalNode<K, V>>());
            }
            //@ leak std::alloc::Allocator::<&'a A>(t, a_ref, alloc_id);
        }
        //@ end_lifetime(a_lft);
        //@ std::alloc::end_ref_Allocator_at_lifetime_frac::<A>();
        //@ std::alloc::Allocator_to_own(alloc);
    }
}

impl<K, V, Type> NodeRef<marker::Owned, K, V, Type> {
    /// Mutably borrows the owned root node. Unlike `reborrow_mut`, this is safe
    /// because the return value cannot be used to destroy the root, and there
    /// cannot be other references to the tree.
    pub(super) fn borrow_mut(&mut self) -> NodeRef<marker::Mut<'_>, K, V, Type>
    /*@
    req *self |-> ?r;
    @*/
    /*@
    ens *self |-> r &*& result.height == r.height &*& result.node == r.node;
    @*/
    {
        //@ open_points_to(self);
        let res = NodeRef { height: self.height, node: self.node, _marker: PhantomData };
        //@ close_points_to(self);
        res
    }

    /// Slightly mutably borrows the owned root node.
    pub(super) fn borrow_valmut(&mut self) -> NodeRef<marker::ValMut<'_>, K, V, Type>
    /*@
    req *self |-> ?r;
    @*/
    /*@
    ens *self |-> r &*& result.height == r.height &*& result.node == r.node;
    @*/
    {
        //@ open_points_to(self);
        let res = NodeRef { height: self.height, node: self.node, _marker: PhantomData };
        //@ close_points_to(self);
        res
    }

    /// Irreversibly transitions to a reference that permits traversal and offers
    /// destructive methods and little else.
    pub(super) fn into_dying(self) -> NodeRef<marker::Dying, K, V, Type>
    /*@
    req true;
    @*/
    /*@
    ens result.height == self.height &*& result.node == self.node;
    @*/
    {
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
    /*@
    req *self |-> ?r &*&
        LeafFields::<K, V>(r.node.as_ptr(), ?par, ?pidx_mu, ?len_u16, ?k_mu, ?v_mu) &*&
        len_u16 < 11;
    @*/
    /*@
    ens *self |-> r &*&
        LeafFields::<K, V>(
            r.node.as_ptr(),
            par,
            pidx_mu,
            len_u16 + 1,
            append(take(len_u16, k_mu), cons(std::mem::MaybeUninit::new(key), drop(len_u16 + 1, k_mu))),
            append(take(len_u16, v_mu), cons(std::mem::MaybeUninit::new(val), drop(len_u16 + 1, v_mu)))) &*&
        result.node.height == r.height &*& result.node.node == r.node &*& result.idx == len_u16;
    @*/
    {
        let len = self.len_mut/*@::<'a, K, V, marker::Leaf, 'a>@*/();
        let idx = usize::from(*len);
        assert!(idx < CAPACITY); //~allow_dead_code
        *len += 1;
        //@ close LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu, v_mu);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let k_slot = self.key_area_mut/*@::<'a, K, V, marker::Leaf, usize, std::mem::MaybeUninit<K>, 'a>@*/(idx);
            //@ open LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu, v_mu);
            //@ array_elem_get::<std::mem::MaybeUninit<K>>((&(*(r.node.as_ptr())).keys) as *std::mem::MaybeUninit<K>, 11, idx);
            k_slot.write(key);
            //@ array_elem_put::<std::mem::MaybeUninit<K>>((&(*(r.node.as_ptr())).keys) as *std::mem::MaybeUninit<K>, idx, take(idx, k_mu), std::mem::MaybeUninit::new(key), drop(idx + 1, k_mu));
            //@ let k_mu1 = append(take(idx, k_mu), cons(std::mem::MaybeUninit::new(key), drop(idx + 1, k_mu)));
            //@ close LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu1, v_mu);
            let v_slot = self.val_area_mut/*@::<'a, K, V, marker::Leaf, usize, std::mem::MaybeUninit<V>, 'a>@*/(idx);
            //@ open LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu1, v_mu);
            //@ array_elem_get::<std::mem::MaybeUninit<V>>((&(*(r.node.as_ptr())).vals) as *std::mem::MaybeUninit<V>, 11, idx);
            v_slot.write(val);
            //@ array_elem_put::<std::mem::MaybeUninit<V>>((&(*(r.node.as_ptr())).vals) as *std::mem::MaybeUninit<V>, idx, take(idx, v_mu), std::mem::MaybeUninit::new(val), drop(idx + 1, v_mu));
            //@ let v_mu1 = append(take(idx, v_mu), cons(std::mem::MaybeUninit::new(val), drop(idx + 1, v_mu)));
            //@ open_points_to(self);
            let res = Handle::new_kv(
                NodeRef { height: self.height, node: self.node, _marker: PhantomData },
                idx,
            );
            //@ close_points_to(self);
            //@ close LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu1, v_mu1);
            res
        }
    }

    /// Adds a key-value pair to the end of the node, and returns
    /// the mutable reference of the inserted value.
    pub(super) fn push(&mut self, key: K, val: V) -> *mut V
    /*@
    req *self |-> ?r &*&
        LeafFields::<K, V>(r.node.as_ptr(), ?par, ?pidx_mu, ?len_u16, ?k_mu, ?v_mu) &*&
        len_u16 < 11;
    @*/
    /*@
    ens *self |-> r &*&
        r.node.as_ptr() as usize != 0 &*&
        (*(r.node.as_ptr())).parent |-> par &*&
        (*(r.node.as_ptr())).parent_idx |-> pidx_mu &*&
        (*(r.node.as_ptr())).len |-> len_u16 + 1 &*&
        array::<std::mem::MaybeUninit<K>>((&(*(r.node.as_ptr())).keys) as *std::mem::MaybeUninit<K>, 11, append(take(len_u16, k_mu), cons(std::mem::MaybeUninit::new(key), drop(len_u16 + 1, k_mu)))) &*&
        ((&(*(r.node.as_ptr())).vals as *std::mem::MaybeUninit<V>)[..len_u16] |-> take(len_u16, v_mu)) &*&
        (((&(*(r.node.as_ptr())).vals as *std::mem::MaybeUninit<V>) + (len_u16 + 1))[..(11 - len_u16 - 1)] |-> drop(len_u16 + 1, v_mu)) &*&
        btree::node::struct_LeafNode_padding(r.node.as_ptr()) &*&
        result == ((&(*(r.node.as_ptr())).vals as *std::mem::MaybeUninit<V>) + len_u16) as *V &*&
        *result |-> val;
    @*/
    {
        //@ open LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16, k_mu, v_mu);
        //@ close LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16, k_mu, v_mu);
        // SAFETY: The unbound handle is no longer accessible.
        let h = unsafe { self.push_with_handle/*@::<'a, K, V, 'a, 'a>@*/(key, val) };
        //@ let v_mu1 = append(take(len_u16, v_mu), cons(std::mem::MaybeUninit::new(val), drop(len_u16 + 1, v_mu)));
        //@ nth_append_r(take(len_u16, v_mu), cons(std::mem::MaybeUninit::new(val), drop(len_u16 + 1, v_mu)), 0);
        //@ take_append_l(len_u16, take(len_u16, v_mu), cons(std::mem::MaybeUninit::new(val), drop(len_u16 + 1, v_mu)));
        //@ drop_append_l(len_u16, take(len_u16, v_mu), cons(std::mem::MaybeUninit::new(val), drop(len_u16 + 1, v_mu)));
        //@ drop_drop(len_u16, 1, v_mu1);
        h.into_val_mut()
    }
}

impl<'a, K: 'a, V: 'a> NodeRef<marker::Mut<'a>, K, V, marker::Internal> {
    /// Adds a key-value pair, and an edge to go to the right of that pair,
    /// to the end of the node.
    pub(super) fn push(&mut self, key: K, val: V, edge: Root<K, V>)
    /*@
    req *self |-> ?r &*& r.height > 0 &*& edge.height == r.height - 1 &*&
        InternalFields::<K, V>(r.node.as_ptr() as *btree::node::InternalNode<K, V>, ?par, ?pidx_mu, ?len_u16, ?k_mu, ?v_mu, ?e_mu) &*&
        len_u16 < 11 &*&
        (*(edge.node.as_ptr())).parent |-> ?old_cpar &*&
        (*(edge.node.as_ptr())).parent_idx |-> ?old_cpidx;
    @*/
    /*@
    ens *self |-> r &*&
        InternalFields::<K, V>(
            r.node.as_ptr() as *btree::node::InternalNode<K, V>,
            par,
            pidx_mu,
            len_u16 + 1,
            append(take(len_u16, k_mu), cons(std::mem::MaybeUninit::new(key), drop(len_u16 + 1, k_mu))),
            append(take(len_u16, v_mu), cons(std::mem::MaybeUninit::new(val), drop(len_u16 + 1, v_mu))),
            append(take(len_u16 + 1, e_mu), cons(std::mem::MaybeUninit::new(edge.node), drop(len_u16 + 2, e_mu)))) &*&
        (*(edge.node.as_ptr())).parent |-> std::option::Option::Some(std::ptr::NonNull::new(r.node.as_ptr() as *btree::node::InternalNode<K, V>)) &*&
        (*(edge.node.as_ptr())).parent_idx |-> ?new_cpidx &*&
        new_cpidx.inner() == some(?cpidx_u16) &*& cpidx_u16 == len_u16 + 1;
    @*/
    {
        //@ open_points_to(self);
        assert!(edge.height == self.height - 1); //~allow_dead_code
        //@ close_points_to(self);
        //@ let p_in = r.node.as_ptr() as *btree::node::InternalNode<K, V>;
        //@ open InternalFields::<K, V>(p_in, par, pidx_mu, len_u16, k_mu, v_mu, e_mu);

        let len = self.len_mut/*@::<'a, K, V, marker::Internal, 'a>@*/();
        let idx = usize::from(*len);
        assert!(idx < CAPACITY); //~allow_dead_code
        *len += 1;
        //@ close LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu, v_mu);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let k_slot = self.key_area_mut/*@::<'a, K, V, marker::Internal, usize, std::mem::MaybeUninit<K>, 'a>@*/(idx);
            //@ open LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu, v_mu);
            //@ array_elem_get::<std::mem::MaybeUninit<K>>((&(*(r.node.as_ptr())).keys) as *std::mem::MaybeUninit<K>, 11, idx);
            k_slot.write(key);
            //@ array_elem_put::<std::mem::MaybeUninit<K>>((&(*(r.node.as_ptr())).keys) as *std::mem::MaybeUninit<K>, idx, take(idx, k_mu), std::mem::MaybeUninit::new(key), drop(idx + 1, k_mu));
            //@ let k_mu1 = append(take(idx, k_mu), cons(std::mem::MaybeUninit::new(key), drop(idx + 1, k_mu)));
            //@ close LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu1, v_mu);
            let v_slot = self.val_area_mut/*@::<'a, K, V, marker::Internal, usize, std::mem::MaybeUninit<V>, 'a>@*/(idx);
            //@ open LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu1, v_mu);
            //@ array_elem_get::<std::mem::MaybeUninit<V>>((&(*(r.node.as_ptr())).vals) as *std::mem::MaybeUninit<V>, 11, idx);
            v_slot.write(val);
            //@ array_elem_put::<std::mem::MaybeUninit<V>>((&(*(r.node.as_ptr())).vals) as *std::mem::MaybeUninit<V>, idx, take(idx, v_mu), std::mem::MaybeUninit::new(val), drop(idx + 1, v_mu));
            //@ let v_mu1 = append(take(idx, v_mu), cons(std::mem::MaybeUninit::new(val), drop(idx + 1, v_mu)));
            //@ close LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu1, v_mu1);
            //@ close InternalFields::<K, V>(p_in, par, pidx_mu, len_u16 + 1, k_mu1, v_mu1, e_mu);
            let e_slot = self.edge_area_mut/*@::<'a, K, V, usize, std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 'a>@*/(idx + 1);
            //@ open InternalFields::<K, V>(p_in, par, pidx_mu, len_u16 + 1, k_mu1, v_mu1, e_mu);
            //@ array_elem_get::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, idx + 1);
            e_slot.write(edge.node);
            //@ array_elem_put::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, idx + 1, take(idx + 1, e_mu), std::mem::MaybeUninit::new(edge.node), drop(idx + 2, e_mu));
            //@ let e_mu1 = append(take(idx + 1, e_mu), cons(std::mem::MaybeUninit::new(edge.node), drop(idx + 2, e_mu)));
            //@ nth_append_r(take(idx + 1, e_mu), cons(std::mem::MaybeUninit::new(edge.node), drop(idx + 2, e_mu)), 0);
            //@ open LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu1, v_mu1);
            Handle::new_edge(self.reborrow_mut/*@::<'a, K, V, marker::Internal, 'static>@*/(), idx + 1).correct_parent_link();
            //@ close LeafFields::<K, V>(r.node.as_ptr(), par, pidx_mu, len_u16 + 1, k_mu1, v_mu1);
            //@ close InternalFields::<K, V>(p_in, par, pidx_mu, len_u16 + 1, k_mu1, v_mu1, e_mu1);
        }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Leaf> {
    /// Removes any static information asserting that this node is a `Leaf` node.
    pub(super) fn forget_type(self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal>
    /*@
    req true;
    @*/
    /*@
    ens result.height == self.height &*& result.node == self.node;
    @*/
    {
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }
}

impl<BorrowType, K, V> NodeRef<BorrowType, K, V, marker::Internal> {
    /// Removes any static information asserting that this node is an `Internal` node.
    pub(super) fn forget_type(self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal>
    /*@
    req true;
    @*/
    /*@
    ens result.height == self.height &*& result.node == self.node;
    @*/
    {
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
    >
    /*@
    req true;
    @*/
    /*@
    ens if self.height == 0 {
            result == btree::node::ForceResult::Leaf(?r) &*& r.height == 0 &*& r.node == self.node
        } else {
            result == btree::node::ForceResult::Internal(?r) &*& r.height == self.height &*& r.node == self.node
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
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::Leaf>
    /*@
    req self.height == 0;
    @*/
    /*@
    ens result.height == 0 &*& result.node == self.node;
    @*/
    {
        if cfg!(debug_assertions) { //~allow_dead_code
            assert!(self.height == 0); //~allow_dead_code
        }
        NodeRef { height: self.height, node: self.node, _marker: PhantomData }
    }

    /// Unsafely asserts to the compiler the static information that this node is an `Internal`.
    unsafe fn cast_to_internal_unchecked(self) -> NodeRef<marker::Mut<'a>, K, V, marker::Internal>
    /*@
    req self.height > 0;
    @*/
    /*@
    ens result.height == self.height &*& result.node == self.node;
    @*/
    {
        if cfg!(debug_assertions) { //~allow_dead_code
            assert!(self.height > 0); //~allow_dead_code
        }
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
    pub(super) fn into_node(self) -> Node
    /*@
    req true;
    @*/
    /*@
    ens result == self.node;
    @*/
    {
        self.node
    }

    /// Returns the position of this handle in the node.
    pub(super) fn idx(&self) -> usize
    /*@
    req [?f](*self |-> ?h);
    @*/
    /*@
    ens [f](*self |-> h) &*& result == h.idx;
    @*/
    {
        //@ open_points_to(self);
        let i = self.idx;
        //@ close_points_to(self, f);
        i
    }
}

impl<BorrowType, K, V, NodeType> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV> {
    /// Creates a new handle to a key-value pair in `node`.
    /// Unsafe because the caller must ensure that `idx < node.len()`.
    pub(super) unsafe fn new_kv(node: NodeRef<BorrowType, K, V, NodeType>, idx: usize) -> Self
    /*@
    req [?f]((*(node.node.as_ptr())).len |-> ?n) &*& idx < n;
    @*/
    /*@
    ens [f]((*(node.node.as_ptr())).len |-> n) &*& result.node == node &*& result.idx == idx;
    @*/
    {
        if cfg!(debug_assertions) { //~allow_dead_code
            assert!(idx < node.len()); //~allow_dead_code
        }

        let res = Handle { node, idx, _marker: PhantomData };
        //@ close_points_to(&node, 1/2);
        res
    }

    pub(super) fn left_edge(self) -> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::Edge>
    /*@
    req [?f]((*(self.node.node.as_ptr())).len |-> ?n) &*& 0 <= self.idx &*& self.idx <= n;
    @*/
    /*@
    ens [f]((*(self.node.node.as_ptr())).len |-> n) &*& result.node == self.node &*& result.idx == self.idx;
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node, self.idx) }
    }

    pub(super) fn right_edge(self) -> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::Edge>
    /*@
    req [?f]((*(self.node.node.as_ptr())).len |-> ?n) &*& 0 <= self.idx &*& self.idx < n;
    @*/
    /*@
    ens [f]((*(self.node.node.as_ptr())).len |-> n) &*& result.node == self.node &*& result.idx == self.idx + 1;
    @*/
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
        node.eq(&other.node) && *idx == other.idx
    }
}

impl<BorrowType, K, V, NodeType, HandleType>
    Handle<NodeRef<BorrowType, K, V, NodeType>, HandleType>
{
    /// Temporarily takes out another immutable handle on the same location.
    pub(super) fn reborrow(
        &self,
    ) -> Handle<NodeRef<marker::Immut<'_>, K, V, NodeType>, HandleType>
    /*@
    req [?f](*self |-> ?h);
    @*/
    /*@
    ens [f](*self |-> h) &*&
        result.node.height == h.node.height &*&
        result.node.node == h.node.node &*&
        result.idx == h.idx;
    @*/
    {
        //@ open_points_to(self);
        //@ let n_ref = precreate_ref(&(*self).node);
        //@ init_ref_readonly(n_ref, 1/2);
        // We can't use Handle::new_kv or Handle::new_edge because we don't know our type
        let node = unsafe { &(*(self as *const Self)).node }.reborrow/*@::<BorrowType, K, V, NodeType, 'static>@*/();
        //@ end_ref_readonly(n_ref);
        let idx = self.idx;
        //@ close_points_to(self, f);
        Handle { node, idx, _marker: PhantomData }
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
    ) -> Handle<NodeRef<marker::Mut<'_>, K, V, NodeType>, HandleType>
    /*@
    req *self |-> ?h;
    @*/
    /*@
    ens *self |-> h &*&
        result.node.height == h.node.height &*&
        result.node.node == h.node.node &*&
        result.idx == h.idx;
    @*/
    {
        //@ open_points_to(self);
        // We can't use Handle::new_kv or Handle::new_edge because we don't know our type
        // ignore-tidy-undocumented-unsafe
        let node = unsafe { self.node.reborrow_mut/*@::<'a, K, V, NodeType, 'a>@*/() };
        let idx = self.idx;
        //@ close_points_to(self);
        Handle { node, idx, _marker: PhantomData }
    }

    /// Returns a dormant copy of this handle which can be reawakened later.
    ///
    /// See `DormantMutRef` for more details.
    pub(super) fn dormant(
        &self,
    ) -> Handle<NodeRef<marker::DormantMut, K, V, NodeType>, HandleType>
    /*@
    req [?f](*self |-> ?h);
    @*/
    /*@
    ens [f](*self |-> h) &*&
        result.node.height == h.node.height &*&
        result.node.node == h.node.node &*&
        result.idx == h.idx;
    @*/
    {
        //@ open_points_to(self);
        //@ let n_ref = precreate_ref(&(*self).node);
        //@ init_ref_readonly(n_ref, 1/2);
        let node = unsafe { &(*(self as *const Self)).node }.dormant/*@::<'a, K, V, NodeType, 'static>@*/();
        //@ end_ref_readonly(n_ref);
        let idx = self.idx;
        //@ close_points_to(self, f);
        Handle { node, idx, _marker: PhantomData }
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
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, HandleType>
    /*@
    req true;
    @*/
    /*@
    ens result.node.height == self.node.height &*&
        result.node.node == self.node.node &*&
        result.idx == self.idx;
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        Handle { node: unsafe { self.node.awaken/*@::<K, V, NodeType, 'a>@*/() }, idx: self.idx, _marker: PhantomData }
    }
}

impl<BorrowType, K, V, NodeType> Handle<NodeRef<BorrowType, K, V, NodeType>, marker::Edge> {
    /// Creates a new handle to an edge in `node`.
    /// Unsafe because the caller must ensure that `idx <= node.len()`.
    pub(super) unsafe fn new_edge(node: NodeRef<BorrowType, K, V, NodeType>, idx: usize) -> Self
    /*@
    req [?f]((*(node.node.as_ptr())).len |-> ?n) &*& idx <= n;
    @*/
    /*@
    ens [f]((*(node.node.as_ptr())).len |-> n) &*& result.node == node &*& result.idx == idx &*& 0 <= result.idx;
    @*/
    {
        if cfg!(debug_assertions) { //~allow_dead_code
            assert!(idx <= node.len()); //~allow_dead_code
        }

        let res = Handle { node, idx, _marker: PhantomData };
        //@ close_points_to(&node, 1/2);
        res
    }

    pub(super) fn left_kv(
        self,
    ) -> Result<Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV>, Self>
    /*@
    req [?f]((*(self.node.node.as_ptr())).len |-> ?n) &*& 0 <= self.idx &*& self.idx <= n;
    @*/
    /*@
    ens [f]((*(self.node.node.as_ptr())).len |-> n) &*&
        if self.idx > 0 {
            result == std::result::Result::Ok(?h) &*& h.node == self.node &*& h.idx == self.idx - 1
        } else {
            result == std::result::Result::Err(self)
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

    pub(super) fn right_kv(
        self,
    ) -> Result<Handle<NodeRef<BorrowType, K, V, NodeType>, marker::KV>, Self>
    /*@
    req [?f]((*(self.node.node.as_ptr())).len |-> ?n) &*& 0 <= self.idx &*& self.idx <= n;
    @*/
    /*@
    ens [f]((*(self.node.node.as_ptr())).len |-> n) &*&
        if self.idx < n {
            result == std::result::Result::Ok(?h) &*& h.node == self.node &*& h.idx == self.idx
        } else {
            result == std::result::Result::Err(self)
        };
    @*/
    {
        //@ open_points_to(&self);
        let res = if self.idx < self.node.len() {
            // ignore-tidy-undocumented-unsafe
            let kv = unsafe { Handle::new_kv(self.node, self.idx) };
            //@ close_points_to(&self.node, 1/2);
            //@ close_points_to(&self, 1/2);
            Ok(kv)
        } else {
            //@ open_points_to(&self.node);
            let e = Err(self);
            //@ close_points_to(&self.node, 1/2);
            //@ close_points_to(&self, 1/2);
            e
        };
        res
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
fn splitpoint(edge_idx: usize) -> (usize, LeftOrRight<usize>)
/*@
req edge_idx <= 11;
@*/
/*@
ens if edge_idx < 5 {
        result.0 == 4 && result.1 == btree::node::LeftOrRight::Left(edge_idx)
    } else if edge_idx == 5 {
        result.0 == 5 && result.1 == btree::node::LeftOrRight::Left(5)
    } else if edge_idx == 6 {
        result.0 == 5 && result.1 == btree::node::LeftOrRight::Right(0)
    } else {
        result.0 == 6 && result.1 == btree::node::LeftOrRight::Right(edge_idx - 7)
    };
@*/
{
    if cfg!(debug_assertions) { //~allow_dead_code
        assert!(edge_idx <= CAPACITY); //~allow_dead_code
    }
    // Rust issue #74834 tries to explain these symmetric rules.
    match edge_idx {
        0..EDGE_IDX_LEFT_OF_CENTER => (KV_IDX_CENTER - 1, LeftOrRight::Left(edge_idx)),
        EDGE_IDX_LEFT_OF_CENTER => (KV_IDX_CENTER, LeftOrRight::Left(edge_idx)),
        EDGE_IDX_RIGHT_OF_CENTER => (KV_IDX_CENTER, LeftOrRight::Right(0)),
        _ => {
            //@ if edge_idx < 6 {} else if edge_idx < 7 {}
            (KV_IDX_CENTER + 1, LeftOrRight::Right(edge_idx - (KV_IDX_CENTER + 1 + 1)))
        }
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
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::KV>
    /*@
    req NodeMem::<K, V>(?t, ?alloc_id, ?leaf_ptr, 0, ?par, ?pidx, ?old_len, ?k_mu, ?v_mu, ?e_mu) &*&
        leaf_ptr == self.node.node.as_ptr() &*&
        self.node.height == 0 &*& old_len < 11 &*& 0 <= self.idx &*& self.idx <= old_len &*&
        <K>.own(t, key) &*& <V>.own(t, val);
    @*/
    /*@
    ens NodeMem::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, old_len + 1, ?k_mu1, ?v_mu1, e_mu) &*&
        result.node == self.node &*& result.idx == self.idx &*&
        nth(self.idx, k_mu1).inner() == some(key) &*&
        nth(self.idx, v_mu1).inner() == some(val);
    @*/
    {
        //@ open_points_to(&self);
        //@ let hidx = self.idx;
        //@ open NodeMem::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, old_len, k_mu, v_mu, e_mu);
        //@ open LeafFields::<K, V>(leaf_ptr, par, ?pidx_mu, old_len, k_mu, v_mu);
        if cfg!(debug_assertions) { //~allow_dead_code
            //@ let n_ref0 = precreate_ref(&self.node); //~allow_dead_code
            //@ init_ref_readonly(n_ref0, 1/2); //~allow_dead_code
            assert!(self.node.len() < CAPACITY); //~allow_dead_code
            //@ end_ref_readonly(n_ref0); //~allow_dead_code
        }
        //@ let n_ref1 = precreate_ref(&self.node);
        //@ init_ref_readonly(n_ref1, 1/2);
        let new_len = self.node.len() + 1;
        //@ end_ref_readonly(n_ref1);
        //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu, v_mu);

        // ignore-tidy-undocumented-unsafe
        unsafe {
            let k_slice = self.node.key_area_mut/*@::<'a, K, V, marker::Leaf, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(..new_len);
            //@ open LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu, v_mu);
            //@ array_split::<std::mem::MaybeUninit<K>>((&(*leaf_ptr).keys) as *std::mem::MaybeUninit<K>, new_len);
            slice_insert(k_slice, self.idx, key);
            //@ array_join::<std::mem::MaybeUninit<K>>((&(*leaf_ptr).keys) as *std::mem::MaybeUninit<K>);
            //@ let k_pref = append(take(hidx, take(new_len, k_mu)), cons(std::mem::MaybeUninit::new(key), take(new_len - hidx - 1, drop(hidx, take(new_len, k_mu)))));
            //@ take_take(hidx, new_len, k_mu);
            //@ drop_take(hidx, new_len - hidx, k_mu);
            //@ take_take(old_len - hidx, new_len - hidx, drop(hidx, k_mu));
            //@ let k_mu1 = append(k_pref, drop(new_len, k_mu));
            //@ take_append_l(new_len, k_pref, drop(new_len, k_mu));
            //@ all_init_slice_insert::<K>(k_mu, old_len, hidx, key);
            //@ mu_vals_length(take(old_len, k_mu));
            //@ foreach_split_at::<K>(hidx, mu_vals(take(old_len, k_mu)), own::<K>(t));
            //@ close own::<K>(t)(key);
            //@ close foreach(cons(key, drop(hidx, mu_vals(take(old_len, k_mu)))), own::<K>(t));
            //@ foreach_join_lists::<K>(take(hidx, mu_vals(take(old_len, k_mu))), cons(key, drop(hidx, mu_vals(take(old_len, k_mu)))), own::<K>(t));
            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu1, v_mu);

            let v_slice = self.node.val_area_mut/*@::<'a, K, V, marker::Leaf, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(..new_len);
            //@ open LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu1, v_mu);
            //@ array_split::<std::mem::MaybeUninit<V>>((&(*leaf_ptr).vals) as *std::mem::MaybeUninit<V>, new_len);
            slice_insert(v_slice, self.idx, val);
            //@ array_join::<std::mem::MaybeUninit<V>>((&(*leaf_ptr).vals) as *std::mem::MaybeUninit<V>);
            //@ let v_pref = append(take(hidx, take(new_len, v_mu)), cons(std::mem::MaybeUninit::new(val), take(new_len - hidx - 1, drop(hidx, take(new_len, v_mu)))));
            //@ take_take(hidx, new_len, v_mu);
            //@ drop_take(hidx, new_len - hidx, v_mu);
            //@ take_take(old_len - hidx, new_len - hidx, drop(hidx, v_mu));
            //@ let v_mu1 = append(v_pref, drop(new_len, v_mu));
            //@ take_append_l(new_len, v_pref, drop(new_len, v_mu));
            //@ all_init_slice_insert::<V>(v_mu, old_len, hidx, val);
            //@ mu_vals_length(take(old_len, v_mu));
            //@ foreach_split_at::<V>(hidx, mu_vals(take(old_len, v_mu)), own::<V>(t));
            //@ close own::<V>(t)(val);
            //@ close foreach(cons(val, drop(hidx, mu_vals(take(old_len, v_mu)))), own::<V>(t));
            //@ foreach_join_lists::<V>(take(hidx, mu_vals(take(old_len, v_mu))), cons(val, drop(hidx, mu_vals(take(old_len, v_mu)))), own::<V>(t));
            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu1, v_mu1);

            *self.node.len_mut/*@::<'a, K, V, marker::Leaf, 'a>@*/() = new_len as u16;

            let res = Handle::new_kv(self.node, self.idx);
            //@ close_points_to(&self);
            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, new_len, k_mu1, v_mu1);
            //@ close NodeMem::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, new_len, k_mu1, v_mu1, e_mu);
            res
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
    )
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        [?q_a]lifetime_token(alloc_id.lft) &*&
        Subtree::<K, V>(t, alloc_id, ?leaf_ptr, 0, ?par, ?pidx, b_leaf(leaf_ptr, ?old_len)) &*&
        leaf_ptr == self.node.node.as_ptr() &*&
        self.node.height == 0 &*& 0 <= self.idx &*& self.idx <= old_len &*&
        <K>.own(t, key) &*& <V>.own(t, val);
    @*/
    /*@
    ens thread_token(t) &*&
        match result.0 {
            Option::None =>
                [q_a]lifetime_token(alloc_id.lft) &*&
                Subtree::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, b_leaf(leaf_ptr, old_len + 1)) &*&
                result.1.node.height == 0 &*& result.1.node.node == self.node.node &*& result.1.idx == self.idx,
            Option::Some(sp) =>
                [q_a / 2]lifetime_token(alloc_id.lft) &*&
                sp.left == self.node &*& sp.right.height == 0 &*&
                Subtree::<K, V>(t, alloc_id, sp.left.node.as_ptr(), 0, par, pidx, b_leaf(sp.left.node.as_ptr(), ?llen)) &*&
                <K>.own(t, sp.kv.0) &*& <V>.own(t, sp.kv.1) &*&
                Subtree::<K, V>(t, alloc_id, sp.right.node.as_ptr(), 0, std::option::Option::None, 0, b_leaf(sp.right.node.as_ptr(), ?rlen)) &*&
                result.1.node.height == 0 &*&
                ((result.1.node.node == sp.left.node && 0 <= result.1.idx && result.1.idx < llen) ||
                 (result.1.node.node == sp.right.node && 0 <= result.1.idx && result.1.idx < rlen))
        };
    @*/
    {
        //@ open_points_to(&self);
        //@ open Subtree::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, b_leaf(leaf_ptr, old_len));
        //@ open NodeMem::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, old_len, ?k_mu, ?v_mu, ?e_mu);
        //@ open LeafFields::<K, V>(leaf_ptr, par, ?pidx_mu, old_len, k_mu, v_mu);
        if self.node.len() < CAPACITY {
            //@ std::alloc::Allocator_to_own(alloc);
            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu, v_mu);
            //@ close NodeMem::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, old_len, k_mu, v_mu, e_mu);
            //@ open_points_to(&self.node);
            // SAFETY: There is enough space in the node for insertion.
            let h = unsafe { self.insert_fit/*@::<'a, K, V>@*/(key, val) };
            //@ close_points_to(&self.node, 1/2);
            //@ close_points_to(&self, 1/2);
            //@ assert NodeMem::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, old_len + 1, ?k_mu1, ?v_mu1, e_mu);
            //@ close Subtree::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, b_leaf(leaf_ptr, old_len + 1));
            //@ close_points_to(&h.node, 1/2);
            //@ close_points_to(&h, 1/2);
            let dorm = h.dormant/*@::<'a, K, V, marker::Leaf, marker::KV, 'a>@*/();
            //@ open_points_to(&h);
            //@ open_points_to(&h.node);
            (None, dorm)
        } else {
            let (middle_kv_idx, insertion) = splitpoint(self.idx);
            // ignore-tidy-undocumented-unsafe
            let middle = unsafe { Handle::new_kv(self.node, middle_kv_idx) };
            //@ close_points_to(&self, 1/2);
            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu, v_mu);
            //@ close NodeMem::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, old_len, k_mu, v_mu, e_mu);
            //@ close Subtree::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, b_leaf(leaf_ptr, old_len));
            let mut result = middle.split/*@::<'a, K, V, A>@*/(alloc);
            let insertion_edge = match insertion {
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Left(insert_idx) => unsafe {
                    //@ open Subtree::<K, V>(t, alloc_id, result.left.node.as_ptr(), 0, par, pidx, b_leaf(result.left.node.as_ptr(), middle_kv_idx));
                    //@ open NodeMem::<K, V>(t, alloc_id, result.left.node.as_ptr(), 0, par, pidx, middle_kv_idx, ?lk_mu, ?lv_mu, ?le_mu);
                    //@ open LeafFields::<K, V>(result.left.node.as_ptr(), par, ?lpidx_mu, middle_kv_idx, lk_mu, lv_mu);
                    //@ close_points_to(&result.left);
                    let e = Handle::new_edge(result.left.reborrow_mut/*@::<'a, K, V, marker::Leaf, 'a>@*/(), insert_idx);
                    //@ open_points_to(&result.left);
                    //@ close LeafFields::<K, V>(result.left.node.as_ptr(), par, lpidx_mu, middle_kv_idx, lk_mu, lv_mu);
                    //@ close NodeMem::<K, V>(t, alloc_id, result.left.node.as_ptr(), 0, par, pidx, middle_kv_idx, lk_mu, lv_mu, le_mu);
                    e
                },
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Right(insert_idx) => unsafe {
                    //@ open Subtree::<K, V>(t, alloc_id, result.right.node.as_ptr(), 0, std::option::Option::None, 0, b_leaf(result.right.node.as_ptr(), old_len - middle_kv_idx - 1));
                    //@ open NodeMem::<K, V>(t, alloc_id, result.right.node.as_ptr(), 0, std::option::Option::None, 0, old_len - middle_kv_idx - 1, ?rk_mu, ?rv_mu, ?re_mu);
                    //@ open LeafFields::<K, V>(result.right.node.as_ptr(), std::option::Option::None, ?rpidx_mu, old_len - middle_kv_idx - 1, rk_mu, rv_mu);
                    //@ close_points_to(&result.right);
                    let e = Handle::new_edge(result.right.borrow_mut/*@::<K, V, marker::Leaf, 'a>@*/(), insert_idx);
                    //@ open_points_to(&result.right);
                    //@ close LeafFields::<K, V>(result.right.node.as_ptr(), std::option::Option::None, rpidx_mu, old_len - middle_kv_idx - 1, rk_mu, rv_mu);
                    //@ close NodeMem::<K, V>(t, alloc_id, result.right.node.as_ptr(), 0, std::option::Option::None, 0, old_len - middle_kv_idx - 1, rk_mu, rv_mu, re_mu);
                    e
                },
            };
            // SAFETY: We just split the node, so there is enough space for
            // insertion.
            let inserted = unsafe { insertion_edge.insert_fit/*@::<'a, K, V>@*/(key, val) };
            //@ close_points_to(&inserted.node, 1/2);
            //@ close_points_to(&inserted, 1/2);
            let handle = inserted.dormant/*@::<'a, K, V, marker::Leaf, marker::KV, 'a>@*/();
            //@ open_points_to(&inserted);
            //@ open_points_to(&inserted.node);
            //@ match insertion { LeftOrRight::Left(ii) => { close Subtree::<K, V>(t, alloc_id, result.left.node.as_ptr(), 0, par, pidx, b_leaf(result.left.node.as_ptr(), middle_kv_idx + 1)); } LeftOrRight::Right(ii) => { close Subtree::<K, V>(t, alloc_id, result.right.node.as_ptr(), 0, std::option::Option::None, 0, b_leaf(result.right.node.as_ptr(), old_len - middle_kv_idx)); } }
            (Some(result), handle)
        }
    }
}

impl<'a, K, V> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::Edge> {
    /// Fixes the parent pointer and index in the child node that this edge
    /// links to. This is useful when the ordering of edges has been changed,
    fn correct_parent_link(self)
    /*@
    req [?f]((&(*(self.node.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> ?e_mu) &*&
        0 <= self.idx &*& self.idx < 12 &*& self.node.height > 0 &*&
        nth(self.idx, e_mu).inner() == some(?child_nn) &*&
        (*(child_nn.as_ptr())).parent |-> ?old_par &*&
        (*(child_nn.as_ptr())).parent_idx |-> ?old_pidx;
    @*/
    /*@
    ens [f]((&(*(self.node.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> e_mu) &*&
        (*(child_nn.as_ptr())).parent |-> std::option::Option::Some(std::ptr::NonNull::new(self.node.node.as_ptr() as *btree::node::InternalNode<K, V>)) &*&
        (*(child_nn.as_ptr())).parent_idx |-> ?new_pidx &*&
        new_pidx.inner() == some(?pidx_u16) &*& pidx_u16 == self.idx;
    @*/
    {
        //@ open_points_to(&self);
        // Create backpointer without invalidating other references to the node.
        // ignore-tidy-undocumented-unsafe
        let ptr = unsafe { NonNull::new_unchecked(NodeRef::as_internal_ptr(&self.node)) };
        //@ std::ptr::NonNull_new_as_ptr(ptr);
        let idx = self.idx;
        let mut child = self.descend();
        //@ close_points_to(&self, 1/2);
        child.set_parent_link/*@::<'a, K, V, 'a>@*/(ptr, idx);
    }
}

impl<'a, K: 'a, V: 'a> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Internal>, marker::Edge> {
    /// Inserts a new key-value pair and an edge that will go to the right of that new pair
    /// between this edge and the key-value pair to the right of this edge. This method assumes
    /// that there is enough space in the node for the new pair to fit.
    fn insert_fit(&mut self, key: K, val: V, edge: Root<K, V>)
    /*@
    req *self |-> ?h &*&
        Subtree::<K, V>(?t, ?alloc_id, h.node.node.as_ptr(), h.node.height, ?par, ?pidx, b_internal(h.node.node.as_ptr(), ?old_len, ?children)) &*&
        h.node.height > 0 &*& old_len < 11 &*& 0 <= h.idx &*& h.idx <= old_len &*&
        edge.height == h.node.height - 1 &*&
        Subtree::<K, V>(t, alloc_id, edge.node.as_ptr(), edge.height, _, _, ?edge_s) &*&
        <K>.own(t, key) &*& <V>.own(t, val);
    @*/
    /*@
    ens *self |-> h &*&
        Subtree::<K, V>(t, alloc_id, h.node.node.as_ptr(), h.node.height, par, pidx, b_internal(h.node.node.as_ptr(), old_len + 1, append(take(h.idx + 1, children), cons(edge_s, drop(h.idx + 1, children)))));
    @*/
    {
        //@ open_points_to(self);
        //@ let p_leaf = h.node.node.as_ptr();
        //@ let p_in = p_leaf as *btree::node::InternalNode<K, V>;
        //@ let par_nn = std::ptr::NonNull::new(p_in);
        //@ let hidx = h.idx;
        //@ open Subtree::<K, V>(t, alloc_id, p_leaf, h.node.height, par, pidx, b_internal(p_leaf, old_len, children));
        //@ open NodeMem::<K, V>(t, alloc_id, p_leaf, h.node.height, par, pidx, old_len, ?k_mu, ?v_mu, ?e_mu);
        //@ open InternalFields::<K, V>(p_in, par, ?pidx_mu, old_len, k_mu, v_mu, e_mu);
        //@ open LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);
        if cfg!(debug_assertions) { //~allow_dead_code
            //@ let n_ref0 = precreate_ref(&(*self).node); //~allow_dead_code
            //@ init_ref_readonly(n_ref0, 1/2); //~allow_dead_code
            assert!(self.node.len() < CAPACITY); //~allow_dead_code
            //@ end_ref_readonly(n_ref0); //~allow_dead_code
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            assert!(edge.height == self.node.height - 1); //~allow_dead_code
        }
        //@ let n_ref1 = precreate_ref(&(*self).node);
        //@ init_ref_readonly(n_ref1, 1/2);
        let new_len = self.node.len() + 1;
        //@ end_ref_readonly(n_ref1);
        //@ close LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);

        // ignore-tidy-undocumented-unsafe
        unsafe {
            let k_slice = self.node.key_area_mut/*@::<'a, K, V, marker::Internal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(..new_len);
            //@ open LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);
            //@ array_split::<std::mem::MaybeUninit<K>>((&(*p_leaf).keys) as *std::mem::MaybeUninit<K>, new_len);
            slice_insert(k_slice, self.idx, key);
            //@ array_join::<std::mem::MaybeUninit<K>>((&(*p_leaf).keys) as *std::mem::MaybeUninit<K>);
            //@ let k_pref = append(take(hidx, take(new_len, k_mu)), cons(std::mem::MaybeUninit::new(key), take(new_len - hidx - 1, drop(hidx, take(new_len, k_mu)))));
            //@ take_take(hidx, new_len, k_mu);
            //@ drop_take(hidx, new_len - hidx, k_mu);
            //@ take_take(old_len - hidx, new_len - hidx, drop(hidx, k_mu));
            //@ let k_mu1 = append(k_pref, drop(new_len, k_mu));
            //@ take_append_l(new_len, k_pref, drop(new_len, k_mu));
            //@ all_init_slice_insert::<K>(k_mu, old_len, hidx, key);
            //@ mu_vals_length(take(old_len, k_mu));
            //@ foreach_split_at::<K>(hidx, mu_vals(take(old_len, k_mu)), own::<K>(t));
            //@ close own::<K>(t)(key);
            //@ close foreach(cons(key, drop(hidx, mu_vals(take(old_len, k_mu)))), own::<K>(t));
            //@ foreach_join_lists::<K>(take(hidx, mu_vals(take(old_len, k_mu))), cons(key, drop(hidx, mu_vals(take(old_len, k_mu)))), own::<K>(t));
            //@ close LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu1, v_mu);

            let v_slice = self.node.val_area_mut/*@::<'a, K, V, marker::Internal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(..new_len);
            //@ open LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu1, v_mu);
            //@ array_split::<std::mem::MaybeUninit<V>>((&(*p_leaf).vals) as *std::mem::MaybeUninit<V>, new_len);
            slice_insert(v_slice, self.idx, val);
            //@ array_join::<std::mem::MaybeUninit<V>>((&(*p_leaf).vals) as *std::mem::MaybeUninit<V>);
            //@ let v_pref = append(take(hidx, take(new_len, v_mu)), cons(std::mem::MaybeUninit::new(val), take(new_len - hidx - 1, drop(hidx, take(new_len, v_mu)))));
            //@ take_take(hidx, new_len, v_mu);
            //@ drop_take(hidx, new_len - hidx, v_mu);
            //@ take_take(old_len - hidx, new_len - hidx, drop(hidx, v_mu));
            //@ let v_mu1 = append(v_pref, drop(new_len, v_mu));
            //@ take_append_l(new_len, v_pref, drop(new_len, v_mu));
            //@ all_init_slice_insert::<V>(v_mu, old_len, hidx, val);
            //@ mu_vals_length(take(old_len, v_mu));
            //@ foreach_split_at::<V>(hidx, mu_vals(take(old_len, v_mu)), own::<V>(t));
            //@ close own::<V>(t)(val);
            //@ close foreach(cons(val, drop(hidx, mu_vals(take(old_len, v_mu)))), own::<V>(t));
            //@ foreach_join_lists::<V>(take(hidx, mu_vals(take(old_len, v_mu))), cons(val, drop(hidx, mu_vals(take(old_len, v_mu)))), own::<V>(t));
            //@ close LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu1, v_mu1);
            //@ close InternalFields::<K, V>(p_in, par, pidx_mu, old_len, k_mu1, v_mu1, e_mu);

            let e_slice = self.node.edge_area_mut/*@::<'a, K, V, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(..new_len + 1);
            //@ open InternalFields::<K, V>(p_in, par, pidx_mu, old_len, k_mu1, v_mu1, e_mu);
            //@ array_split::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, new_len + 1);
            slice_insert(e_slice, self.idx + 1, edge.node);
            //@ array_join::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>);
            //@ let e_pref = append(take(hidx + 1, take(new_len + 1, e_mu)), cons(std::mem::MaybeUninit::new(edge.node), take(new_len - hidx - 1, drop(hidx + 1, take(new_len + 1, e_mu)))));
            //@ take_take(hidx + 1, new_len + 1, e_mu);
            //@ drop_take(hidx + 1, new_len - hidx, e_mu);
            //@ take_take(old_len - hidx, new_len - hidx, drop(hidx + 1, e_mu));
            //@ let e_mu1 = append(e_pref, drop(new_len + 1, e_mu));
            //@ take_append_l(new_len + 1, e_pref, drop(new_len + 1, e_mu));
            //@ all_init_slice_insert::<std::ptr::NonNull<btree::node::LeafNode<K, V>>>(e_mu, old_len + 1, hidx + 1, edge.node);
            //@ let old_edges = mu_vals(take(old_len + 1, e_mu));
            //@ let new_edges = mu_vals(take(new_len + 1, e_mu1));
            //@ mu_vals_length(take(old_len + 1, e_mu));
            //@ subtrees_split::<K, V>(old_edges, children, hidx + 1);
            //@ subtrees_to_unlinked::<K, V>(drop(hidx + 1, old_edges), drop(hidx + 1, children));
            //@ close SubtreesUnlinked::<K, V>(t, alloc_id, cons(edge.node, drop(hidx + 1, old_edges)), h.node.height - 1, cons(edge_s, drop(hidx + 1, children)));
            //@ drop_append(hidx + 1, take(hidx + 1, old_edges), cons(edge.node, drop(hidx + 1, old_edges)));

            *self.node.len_mut/*@::<'a, K, V, marker::Internal, 'a>@*/() = new_len as u16;

            self.node.correct_childrens_parent_links_range/*@::<'a, K, V, 'a>@*/(self.idx + 1..new_len + 1);
            //@ subtrees_join::<K, V>(take(hidx + 1, old_edges), take(hidx + 1, children), cons(edge.node, drop(hidx + 1, old_edges)), cons(edge_s, drop(hidx + 1, children)));
            //@ close LeafFields::<K, V>(p_leaf, par, pidx_mu, new_len, k_mu1, v_mu1);
            //@ close InternalFields::<K, V>(p_in, par, pidx_mu, new_len, k_mu1, v_mu1, e_mu1);
            //@ close NodeMem::<K, V>(t, alloc_id, p_leaf, h.node.height, par, pidx, new_len, k_mu1, v_mu1, e_mu1);
            //@ close Subtree::<K, V>(t, alloc_id, p_leaf, h.node.height, par, pidx, b_internal(p_leaf, new_len, append(take(hidx + 1, children), cons(edge_s, drop(hidx + 1, children)))));
            //@ close_points_to(self);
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
    ) -> Option<SplitResult<'a, K, V, marker::Internal>>
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        [?q_a]lifetime_token(alloc_id.lft) &*&
        Subtree::<K, V>(t, alloc_id, ?leaf_ptr, ?h_val, ?par, ?pidx, b_internal(leaf_ptr, ?old_len, ?children)) &*&
        leaf_ptr == self.node.node.as_ptr() &*& h_val == self.node.height &*&
        h_val > 0 &*& 0 <= self.idx &*& self.idx <= old_len &*&
        edge.height == h_val - 1 &*&
        Subtree::<K, V>(t, alloc_id, edge.node.as_ptr(), edge.height, _, _, ?edge_s) &*&
        <K>.own(t, key) &*& <V>.own(t, val);
    @*/
    /*@
    ens thread_token(t) &*&
        match result {
            Option::None =>
                [q_a]lifetime_token(alloc_id.lft) &*&
                Subtree::<K, V>(t, alloc_id, leaf_ptr, h_val, par, pidx, b_internal(leaf_ptr, old_len + 1, ?children1)),
            Option::Some(sp) =>
                [q_a / 2]lifetime_token(alloc_id.lft) &*&
                sp.left == self.node &*& sp.right.height == h_val &*&
                Subtree::<K, V>(t, alloc_id, sp.left.node.as_ptr(), h_val, par, pidx, b_internal(sp.left.node.as_ptr(), ?llen, ?lchildren)) &*&
                <K>.own(t, sp.kv.0) &*& <V>.own(t, sp.kv.1) &*&
                Subtree::<K, V>(t, alloc_id, sp.right.node.as_ptr(), h_val, std::option::Option::None, 0, b_internal(sp.right.node.as_ptr(), ?rlen, ?rchildren))
        };
    @*/
    {
        //@ open_points_to(&self);
        //@ let p_in = leaf_ptr as *btree::node::InternalNode<K, V>;
        assert!(edge.height == self.node.height - 1); //~allow_dead_code

        //@ open Subtree::<K, V>(t, alloc_id, leaf_ptr, h_val, par, pidx, b_internal(leaf_ptr, old_len, children));
        //@ open NodeMem::<K, V>(t, alloc_id, leaf_ptr, h_val, par, pidx, old_len, ?k_mu, ?v_mu, ?e_mu);
        //@ open InternalFields::<K, V>(p_in, par, ?pidx_mu, old_len, k_mu, v_mu, e_mu);
        //@ open LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu, v_mu);
        //@ let n_ref0 = precreate_ref(&self.node);
        //@ init_ref_readonly(n_ref0, 1/2);
        let fits = self.node.len() < CAPACITY;
        //@ end_ref_readonly(n_ref0);
        if fits {
            //@ std::alloc::Allocator_to_own(alloc);
            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu, v_mu);
            //@ close InternalFields::<K, V>(p_in, par, pidx_mu, old_len, k_mu, v_mu, e_mu);
            //@ close NodeMem::<K, V>(t, alloc_id, leaf_ptr, h_val, par, pidx, old_len, k_mu, v_mu, e_mu);
            //@ close Subtree::<K, V>(t, alloc_id, leaf_ptr, h_val, par, pidx, b_internal(leaf_ptr, old_len, children));
            //@ close_points_to(&self);
            self.insert_fit/*@::<'a, K, V, 'a>@*/(key, val, edge);
            None
        } else {
            let (middle_kv_idx, insertion) = splitpoint(self.idx);
            // ignore-tidy-undocumented-unsafe
            let middle = unsafe { Handle::new_kv(self.node, middle_kv_idx) };
            //@ close_points_to(&self);
            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu, v_mu);
            //@ close InternalFields::<K, V>(p_in, par, pidx_mu, old_len, k_mu, v_mu, e_mu);
            //@ close NodeMem::<K, V>(t, alloc_id, leaf_ptr, h_val, par, pidx, old_len, k_mu, v_mu, e_mu);
            //@ close Subtree::<K, V>(t, alloc_id, leaf_ptr, h_val, par, pidx, b_internal(leaf_ptr, old_len, children));
            let mut result = middle.split/*@::<'a, K, V, A>@*/(alloc);
            let mut insertion_edge = match insertion {
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Left(insert_idx) => unsafe {
                    //@ open Subtree::<K, V>(t, alloc_id, result.left.node.as_ptr(), h_val, par, pidx, b_internal(result.left.node.as_ptr(), middle_kv_idx, take(middle_kv_idx + 1, children)));
                    //@ open NodeMem::<K, V>(t, alloc_id, result.left.node.as_ptr(), h_val, par, pidx, middle_kv_idx, ?lk_mu, ?lv_mu, ?le_mu);
                    //@ open InternalFields::<K, V>(result.left.node.as_ptr() as *btree::node::InternalNode<K, V>, par, ?lpidx_mu, middle_kv_idx, lk_mu, lv_mu, le_mu);
                    //@ open LeafFields::<K, V>(result.left.node.as_ptr(), par, lpidx_mu, middle_kv_idx, lk_mu, lv_mu);
                    //@ close_points_to(&result.left);
                    let e = Handle::new_edge(result.left.reborrow_mut/*@::<'a, K, V, marker::Internal, 'a>@*/(), insert_idx);
                    //@ open_points_to(&result.left);
                    //@ close LeafFields::<K, V>(result.left.node.as_ptr(), par, lpidx_mu, middle_kv_idx, lk_mu, lv_mu);
                    //@ close InternalFields::<K, V>(result.left.node.as_ptr() as *btree::node::InternalNode<K, V>, par, lpidx_mu, middle_kv_idx, lk_mu, lv_mu, le_mu);
                    //@ close NodeMem::<K, V>(t, alloc_id, result.left.node.as_ptr(), h_val, par, pidx, middle_kv_idx, lk_mu, lv_mu, le_mu);
                    //@ close Subtree::<K, V>(t, alloc_id, result.left.node.as_ptr(), h_val, par, pidx, b_internal(result.left.node.as_ptr(), middle_kv_idx, take(middle_kv_idx + 1, children)));
                    e
                },
                // ignore-tidy-undocumented-unsafe
                LeftOrRight::Right(insert_idx) => unsafe {
                    //@ open Subtree::<K, V>(t, alloc_id, result.right.node.as_ptr(), h_val, std::option::Option::None, 0, b_internal(result.right.node.as_ptr(), old_len - middle_kv_idx - 1, drop(middle_kv_idx + 1, children)));
                    //@ open NodeMem::<K, V>(t, alloc_id, result.right.node.as_ptr(), h_val, std::option::Option::None, 0, old_len - middle_kv_idx - 1, ?rk_mu, ?rv_mu, ?re_mu);
                    //@ open InternalFields::<K, V>(result.right.node.as_ptr() as *btree::node::InternalNode<K, V>, std::option::Option::None, ?rpidx_mu, old_len - middle_kv_idx - 1, rk_mu, rv_mu, re_mu);
                    //@ open LeafFields::<K, V>(result.right.node.as_ptr(), std::option::Option::None, rpidx_mu, old_len - middle_kv_idx - 1, rk_mu, rv_mu);
                    //@ close_points_to(&result.right);
                    let e = Handle::new_edge(result.right.borrow_mut/*@::<K, V, marker::Internal, 'a>@*/(), insert_idx);
                    //@ open_points_to(&result.right);
                    //@ close LeafFields::<K, V>(result.right.node.as_ptr(), std::option::Option::None, rpidx_mu, old_len - middle_kv_idx - 1, rk_mu, rv_mu);
                    //@ close InternalFields::<K, V>(result.right.node.as_ptr() as *btree::node::InternalNode<K, V>, std::option::Option::None, rpidx_mu, old_len - middle_kv_idx - 1, rk_mu, rv_mu, re_mu);
                    //@ close NodeMem::<K, V>(t, alloc_id, result.right.node.as_ptr(), h_val, std::option::Option::None, 0, old_len - middle_kv_idx - 1, rk_mu, rv_mu, re_mu);
                    //@ close Subtree::<K, V>(t, alloc_id, result.right.node.as_ptr(), h_val, std::option::Option::None, 0, b_internal(result.right.node.as_ptr(), old_len - middle_kv_idx - 1, drop(middle_kv_idx + 1, children)));
                    e
                },
            };
            //@ close_points_to(&insertion_edge.node);
            //@ close_points_to(&insertion_edge);
            insertion_edge.insert_fit/*@::<'a, K, V, 'a>@*/(key, val, edge);
            //@ open_points_to(&insertion_edge);
            //@ open_points_to(&insertion_edge.node);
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
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::KV>
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        [?q_a]lifetime_token(alloc_id.lft) &*& 0 < q_a &*&
        TreeNode::<K, V>(1, t, alloc_id, ?leaf_ptr, 0, b_leaf(leaf_ptr, ?old_len), ?ctx) &*&
        leaf_ptr == self.node.node.as_ptr() &*&
        self.node.height == 0 &*& 0 <= self.idx &*& self.idx <= old_len &*&
        <K>.own(t, key) &*& <V>.own(t, value) &*&
        own_val(t, split_root);
    @*/
    /*@
    ens thread_token(t) &*& [?q_out]lifetime_token(alloc_id.lft) &*& 0 < q_out &*&
        InsertRecursingPost::<K, V>(t, alloc_id, ?split_root_called) &*&
        result.node.height == 0;
    @*/
    {
        //@ open TreeNode::<K, V>(1, t, alloc_id, leaf_ptr, 0, b_leaf(leaf_ptr, old_len), ctx);
        //@ let alloc_v = alloc;
        //@ let sr_v = split_root;
        //@ let alloc_p = &alloc;
        //@ let sr_p = &split_root;
        //@ let a_ref0 = precreate_ref(&alloc);
        //@ init_ref_readonly(a_ref0, 1/2);
        let (mut split, dorm_h) = match self.insert/*@::<'a, K, V, A>@*/(key, value, alloc.clone()) {
            // SAFETY: we have finished splitting and can now re-awaken the
            // handle to the inserted element.
            (None, dorm_h) => {
                //@ end_ref_readonly(a_ref0);
                //@ close TreeNode::<K, V>(1, t, alloc_id, leaf_ptr, 0, b_leaf(leaf_ptr, old_len + 1), ctx);
                //@ close InsertRecursingPost::<K, V>(t, alloc_id, false);
                //@ std::alloc::Allocator_to_own(alloc_v);
                //@ open own_val(t, sr_v);
                return unsafe { dorm_h.awaken/*@::<K, V, marker::Leaf, marker::KV, 'a>@*/() };
            }
            (Some(split), dorm_h) => {
                //@ end_ref_readonly(a_ref0);
                (split.forget_node_type/*@::<'a, K, V>@*/(), dorm_h)
            }
        };

        loop {
            /*@
            inv thread_token(t) &*&
                [1/2](*alloc_p |-> alloc_v) &*& std::alloc::Allocator(t, alloc_v, alloc_id) &*&
                [1/2](*sr_p |-> sr_v) &*& own_val(t, sr_v) &*&
                [?q_loop]lifetime_token(alloc_id.lft) &*& 0 < q_loop &*&
                TreeCtx::<K, V>(t, alloc_id, split.left.node.as_ptr(), ?cur_h, ?cur_ctx) &*&
                Subtree::<K, V>(t, alloc_id, split.left.node.as_ptr(), cur_h, ctx_parent_opt(cur_ctx), ctx_parent_idx(cur_ctx), ?cur_ls) &*&
                split.left.height == cur_h &*&
                split.right.height == cur_h &*&
                <K>.own(t, (split.kv).0) &*& <V>.own(t, (split.kv).1) &*&
                Subtree::<K, V>(t, alloc_id, split.right.node.as_ptr(), cur_h, std::option::Option::None, 0, ?cur_rs) &*&
                dorm_h.node.height == 0;
            @*/
            //@ let left_ptr = split.left.node.as_ptr();
            //@ open Subtree::<K, V>(t, alloc_id, left_ptr, cur_h, ctx_parent_opt(cur_ctx), ctx_parent_idx(cur_ctx), cur_ls);
            //@ open NodeMem::<K, V>(t, alloc_id, left_ptr, cur_h, ctx_parent_opt(cur_ctx), ctx_parent_idx(cur_ctx), ?clen, ?ck_mu, ?cv_mu, ?ce_mu);
            /*@ {
            if cur_h == 0 {
                open LeafFields::<K, V>(left_ptr, ctx_parent_opt(cur_ctx), ?cpidx_mu, clen, ck_mu, cv_mu);
            } else {
                open InternalFields::<K, V>(left_ptr as *btree::node::InternalNode<K, V>, ctx_parent_opt(cur_ctx), ?cpidx_mu, clen, ck_mu, cv_mu, ce_mu);
                open LeafFields::<K, V>(left_ptr, ctx_parent_opt(cur_ctx), cpidx_mu, clen, ck_mu, cv_mu);
            }
            match cur_ctx {
                ctx_root => {}
                ctx_child(par0, par_ctx0, l0, r0) => {
                    open TreeCtx::<K, V>(t, alloc_id, left_ptr, cur_h, ctx_child(par0, par_ctx0, l0, r0));
                    close TreeCtx::<K, V>(t, alloc_id, left_ptr, cur_h, ctx_child(par0, par_ctx0, l0, r0));
                }
            }
            } @*/
            split = match split.left.ascend() {
                Ok(parent) => {
                    /*@ {
                    if cur_h == 0 {
                        assert (*left_ptr).parent_idx |-> ?cpidx_mu1;
                        close LeafFields::<K, V>(left_ptr, ctx_parent_opt(cur_ctx), cpidx_mu1, clen, ck_mu, cv_mu);
                    } else {
                        assert (*left_ptr).parent_idx |-> ?cpidx_mu1;
                        close LeafFields::<K, V>(left_ptr, ctx_parent_opt(cur_ctx), cpidx_mu1, clen, ck_mu, cv_mu);
                        close InternalFields::<K, V>(left_ptr as *btree::node::InternalNode<K, V>, ctx_parent_opt(cur_ctx), cpidx_mu1, clen, ck_mu, cv_mu, ce_mu);
                    }
                    close NodeMem::<K, V>(t, alloc_id, left_ptr, cur_h, ctx_parent_opt(cur_ctx), ctx_parent_idx(cur_ctx), clen, ck_mu, cv_mu, ce_mu);
                    close Subtree::<K, V>(t, alloc_id, left_ptr, cur_h, ctx_parent_opt(cur_ctx), ctx_parent_idx(cur_ctx), cur_ls);
                    match cur_ctx {
                        ctx_root => { assert false; }
                        ctx_child(par, par_ctx, left_sibs, right_sibs) => {
                            zipper_ascend::<K, V>(left_ptr, cur_h, cur_ls, par, par_ctx, left_sibs, right_sibs);
                        }
                    }
                    } @*/
                    //@ let a_ref1 = precreate_ref(&alloc);
                    //@ init_ref_readonly(a_ref1, 1/2);
                    match parent.insert/*@::<'a, K, V, A>@*/(split.kv.0, split.kv.1, split.right, alloc.clone()) {
                        // SAFETY: we have finished splitting and can now re-awaken the
                        // handle to the inserted element.
                        None => {
                            //@ end_ref_readonly(a_ref1);
                            //@ assert Subtree::<K, V>(t, alloc_id, ?pptr, cur_h + 1, ?ppar, ?ppidx, ?ps);
                            //@ assert TreeCtx::<K, V>(t, alloc_id, pptr, cur_h + 1, ?pctx);
                            //@ close TreeNode::<K, V>(1, t, alloc_id, pptr, cur_h + 1, ps, pctx);
                            //@ close InsertRecursingPost::<K, V>(t, alloc_id, false);
                            //@ std::alloc::Allocator_to_own(alloc_v);
                            //@ open own_val(t, sr_v);
                            return unsafe { dorm_h.awaken/*@::<K, V, marker::Leaf, marker::KV, 'a>@*/() };
                        }
                        Some(split) => {
                            //@ end_ref_readonly(a_ref1);
                            split.forget_node_type/*@::<'a, K, V>@*/()
                        }
                    }
                }
                Err(root) => {
                    /*@ {
                    if cur_h == 0 {
                        assert (*left_ptr).parent_idx |-> ?cpidx_mu1;
                        close LeafFields::<K, V>(left_ptr, ctx_parent_opt(cur_ctx), cpidx_mu1, clen, ck_mu, cv_mu);
                    } else {
                        assert (*left_ptr).parent_idx |-> ?cpidx_mu1;
                        close LeafFields::<K, V>(left_ptr, ctx_parent_opt(cur_ctx), cpidx_mu1, clen, ck_mu, cv_mu);
                        close InternalFields::<K, V>(left_ptr as *btree::node::InternalNode<K, V>, ctx_parent_opt(cur_ctx), cpidx_mu1, clen, ck_mu, cv_mu, ce_mu);
                    }
                    close NodeMem::<K, V>(t, alloc_id, left_ptr, cur_h, ctx_parent_opt(cur_ctx), ctx_parent_idx(cur_ctx), clen, ck_mu, cv_mu, ce_mu);
                    close Subtree::<K, V>(t, alloc_id, left_ptr, cur_h, ctx_parent_opt(cur_ctx), ctx_parent_idx(cur_ctx), cur_ls);
                    match cur_ctx {
                        ctx_root => {
                            open TreeCtx::<K, V>(t, alloc_id, left_ptr, cur_h, ctx_root);
                        }
                        ctx_child(par0, par_ctx0, l0, r0) => { assert false; }
                    }
                    } @*/
                    let sr = SplitResult { left: root, ..split };
                    //@ close <btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::LeafOrInternal>>.own(t, sr.left);
                    //@ std::close_tuple_2_own::<K, V>(t, sr.kv);
                    //@ close <btree::node::NodeRef<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>>.own(t, sr.right);
                    //@ close <btree::node::SplitResult<'a, K, V, btree::node::marker::LeafOrInternal>>.own(t, sr);
                    //@ std::close_tuple_1_own::<btree::node::SplitResult<'a, K, V, btree::node::marker::LeafOrInternal>>(t, std_tuple_1_::<btree::node::SplitResult<'a, K, V, btree::node::marker::LeafOrInternal>> { 0: sr });
                    //@ open own_val(t, sr_v);
                    split_root(sr);
                    //@ open_tuple_0_own(t);
                    //@ close InsertRecursingPost::<K, V>(t, alloc_id, true);
                    //@ std::alloc::Allocator_to_own(alloc_v);
                    // SAFETY: we have finished splitting and can now re-awaken the
                    // handle to the inserted element.
                    return unsafe { dorm_h.awaken/*@::<K, V, marker::Leaf, marker::KV, 'a>@*/() };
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
    pub(super) fn descend(self) -> NodeRef<BorrowType, K, V, marker::LeafOrInternal>
    /*@
    req [?f]((&(*(self.node.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> ?e_mu) &*&
        0 <= self.idx &*& self.idx < 12 &*& self.node.height > 0 &*&
        nth(self.idx, e_mu).inner() == some(?child_ptr);
    @*/
    /*@
    ens [f]((&(*(self.node.node.as_ptr() as *btree::node::InternalNode<K, V>)).edges as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>)[..12] |-> e_mu) &*&
        result.node == child_ptr &*& result.height == self.node.height - 1;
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
        let parent_ptr = NodeRef::as_internal_ptr(&self.node);
        //@ array_elems_roundtrip::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12>(&(*parent_ptr).edges);
        //@ let e_ref = precreate_ref(&(*parent_ptr).edges);
        //@ array_to_Array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12>(&(*parent_ptr).edges);
        //@ init_ref_readonly(e_ref, 1/2);
        //@ Array_to_array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12>(&(*parent_ptr).edges);
        //@ Array_to_array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12>(e_ref);
        // ignore-tidy-undocumented-unsafe
        let edge_ref = unsafe { (*parent_ptr).edges.get_unchecked(self.idx) };
        //@ array_elem_get::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>(e_ref as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, self.idx);
        //@ std::open_ref_initialized_array_elem::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12>(e_ref, self.idx);
        //@ let klft = begin_lifetime();
        //@ close ref_initialized_::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>(edge_ref)();
        //@ borrow(klft, ref_initialized_::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>(edge_ref));
        //@ full_borrow_into_frac(klft, ref_initialized_::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>(edge_ref));
        let node = unsafe { edge_ref.assume_init_read() };
        //@ end_lifetime(klft);
        //@ borrow_end(klft, ref_initialized_::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>(edge_ref));
        //@ open ref_initialized_::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>(edge_ref)();
        //@ std::close_ref_initialized_array_elem::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12>(e_ref, self.idx);
        //@ array_elem_put::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>(e_ref as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, self.idx, take(self.idx, e_mu), nth(self.idx, e_mu), drop(self.idx + 1, e_mu));
        //@ array_to_Array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12>(&(*parent_ptr).edges);
        //@ array_to_Array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12>(e_ref);
        //@ end_ref_readonly(e_ref);
        //@ Array_to_array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12>(&(*parent_ptr).edges);
        let res = NodeRef { node, height: self.node.height - 1, _marker: PhantomData };
        //@ close_points_to(&self, 1/2);
        res
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Immut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn into_kv(self) -> (&'a K, &'a V)
    /*@
    req [?f]LeafFields::<K, V>(?leaf_ptr, ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu) &*&
        leaf_ptr == self.node.node.as_ptr() &*&
        0 <= self.idx &*& self.idx < len &*& len <= 11 &*&
        nth(self.idx, k_mu).inner() == some(?k_val) &*&
        nth(self.idx, v_mu).inner() == some(?v_val);
    @*/
    /*@
    ens [f / 2]LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu) &*&
        [f / 2]LeafFields::<K, V>(?leaf, par, pidx_mu, len, k_mu, v_mu) &*&
        ref_initialized(leaf) &*&
        ref_readonly_end_token(&(*leaf).parent, &(*leaf_ptr).parent, f / 2) &*&
        ref_readonly_end_token(&(*leaf).parent_idx, &(*leaf_ptr).parent_idx, f / 2) &*&
        ref_readonly_end_token(&(*leaf).len, &(*leaf_ptr).len, f / 2) &*&
        ref_readonly_end_token(&(*leaf).keys, &(*leaf_ptr).keys, f / 2) &*&
        ref_readonly_end_token(&(*leaf).vals, &(*leaf_ptr).vals, f / 2) &*&
        ref_padding_end_token(leaf, leaf_ptr, f / 2) &*&
        result.0 == ((&(*leaf).keys as *std::mem::MaybeUninit<K>) + self.idx) as *K &*&
        result.1 == ((&(*leaf).vals as *std::mem::MaybeUninit<V>) + self.idx) as *V;
    @*/
    {
        //@ open_points_to(&self);
        //@ let hidx = self.idx;
        //@ open [f]LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu);
        if cfg!(debug_assertions) { //~allow_dead_code
            assert!(self.idx < self.node.len()); //~allow_dead_code
        }
        //@ close [f]LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu);
        let leaf = self.node.into_leaf();
        //@ close_points_to(&self, 1/2);
        //@ open [f / 2]LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        //@ btree::node::open_ref_initialized_LeafNode(leaf);
        //@ reborrow_ref_(&(*leaf).keys);
        // ignore-tidy-undocumented-unsafe
        let k_mu_ref = unsafe { leaf.keys.get_unchecked(self.idx) };
        //@ array_elem_get::<std::mem::MaybeUninit<K>>((&(*leaf).keys) as *std::mem::MaybeUninit<K>, 11, hidx);
        //@ std::open_ref_initialized_array_elem::<std::mem::MaybeUninit<K>, 11>(&(*leaf).keys, hidx);
        //@ let kmulft = begin_lifetime();
        //@ close ref_initialized_::<std::mem::MaybeUninit<K>>(k_mu_ref)();
        //@ borrow(kmulft, ref_initialized_::<std::mem::MaybeUninit<K>>(k_mu_ref));
        //@ full_borrow_into_frac(kmulft, ref_initialized_::<std::mem::MaybeUninit<K>>(k_mu_ref));
        let k = unsafe { k_mu_ref.assume_init_ref() };
        //@ end_lifetime(kmulft);
        //@ borrow_end(kmulft, ref_initialized_::<std::mem::MaybeUninit<K>>(k_mu_ref));
        //@ open ref_initialized_::<std::mem::MaybeUninit<K>>(k_mu_ref)();
        //@ std::ref_initialized_MaybeUninit_to_T::<K>(k_mu_ref);
        //@ append_take_nth_drop(hidx, k_mu);
        //@ array_elem_put::<std::mem::MaybeUninit<K>>((&(*leaf).keys) as *std::mem::MaybeUninit<K>, hidx, take(hidx, k_mu), nth(hidx, k_mu), drop(hidx + 1, k_mu));
        //@ reborrow_ref_(&(*leaf).vals);
        // ignore-tidy-undocumented-unsafe
        let v_mu_ref = unsafe { leaf.vals.get_unchecked(self.idx) };
        //@ array_elem_get::<std::mem::MaybeUninit<V>>((&(*leaf).vals) as *std::mem::MaybeUninit<V>, 11, hidx);
        //@ std::open_ref_initialized_array_elem::<std::mem::MaybeUninit<V>, 11>(&(*leaf).vals, hidx);
        //@ let vmulft = begin_lifetime();
        //@ close ref_initialized_::<std::mem::MaybeUninit<V>>(v_mu_ref)();
        //@ borrow(vmulft, ref_initialized_::<std::mem::MaybeUninit<V>>(v_mu_ref));
        //@ full_borrow_into_frac(vmulft, ref_initialized_::<std::mem::MaybeUninit<V>>(v_mu_ref));
        let v = unsafe { v_mu_ref.assume_init_ref() };
        //@ end_lifetime(vmulft);
        //@ borrow_end(vmulft, ref_initialized_::<std::mem::MaybeUninit<V>>(v_mu_ref));
        //@ open ref_initialized_::<std::mem::MaybeUninit<V>>(v_mu_ref)();
        //@ std::ref_initialized_MaybeUninit_to_T::<V>(v_mu_ref);
        //@ append_take_nth_drop(hidx, v_mu);
        //@ array_elem_put::<std::mem::MaybeUninit<V>>((&(*leaf).vals) as *std::mem::MaybeUninit<V>, hidx, take(hidx, v_mu), nth(hidx, v_mu), drop(hidx + 1, v_mu));
        //@ close [f / 2]LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        //@ let klft = begin_lifetime();
        //@ close ref_initialized_::<K>(k)();
        //@ borrow(klft, ref_initialized_::<K>(k));
        //@ full_borrow_into_frac(klft, ref_initialized_::<K>(k));
        //@ close ref_initialized_::<V>(v)();
        //@ borrow(klft, ref_initialized_::<V>(v));
        //@ full_borrow_into_frac(klft, ref_initialized_::<V>(v));
        let res: (&'a K, &'a V) = (k, v);
        //@ end_lifetime(klft);
        //@ borrow_end(klft, ref_initialized_::<K>(k));
        //@ open ref_initialized_::<K>(k)();
        //@ std::ref_initialized_T_to_MaybeUninit::<K>(k);
        //@ std::close_ref_initialized_array_elem::<std::mem::MaybeUninit<K>, 11>(&(*leaf).keys, hidx);
        //@ borrow_end(klft, ref_initialized_::<V>(v));
        //@ open ref_initialized_::<V>(v)();
        //@ std::ref_initialized_T_to_MaybeUninit::<V>(v);
        //@ std::close_ref_initialized_array_elem::<std::mem::MaybeUninit<V>, 11>(&(*leaf).vals, hidx);
        //@ btree::node::close_ref_initialized_LeafNode(leaf);
        res
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn key_mut(&mut self) -> &mut K
    /*@
    req *self |-> ?h &*&
        LeafFields::<K, V>(h.node.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu) &*&
        0 <= h.idx &*& h.idx < 11 &*&
        nth(h.idx, k_mu).inner() == some(?k_val);
    @*/
    /*@
    ens *self |-> h &*&
        h.node.node.as_ptr() as usize != 0 &*&
        (*(h.node.node.as_ptr())).parent |-> par &*&
        (*(h.node.node.as_ptr())).parent_idx |-> pidx_mu &*&
        (*(h.node.node.as_ptr())).len |-> len &*&
        ((&(*(h.node.node.as_ptr())).keys as *std::mem::MaybeUninit<K>)[..h.idx] |-> take(h.idx, k_mu)) &*&
        (((&(*(h.node.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + (h.idx + 1))[..(11 - h.idx - 1)] |-> drop(h.idx + 1, k_mu)) &*&
        array::<std::mem::MaybeUninit<V>>((&(*(h.node.node.as_ptr())).vals) as *std::mem::MaybeUninit<V>, 11, v_mu) &*&
        btree::node::struct_LeafNode_padding(h.node.node.as_ptr()) &*&
        result == ((&(*(h.node.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + h.idx) as *K &*&
        *result |-> k_val;
    @*/
    {
        //@ open_points_to(self);
        // ignore-tidy-undocumented-unsafe
        let k_mu_ref = unsafe { self.node.key_area_mut/*@::<'a, K, V, NodeType, usize, std::mem::MaybeUninit<K>, 'a>@*/(self.idx) };
        //@ open LeafFields::<K, V>(h.node.node.as_ptr(), par, pidx_mu, len, k_mu, v_mu);
        //@ array_elem_get::<std::mem::MaybeUninit<K>>((&(*(h.node.node.as_ptr())).keys) as *std::mem::MaybeUninit<K>, 11, h.idx);
        let res = unsafe { k_mu_ref.assume_init_mut() };
        //@ close_points_to(self);
        res
    }

    pub(super) fn into_val_mut(self) -> &'a mut V
    /*@
    req LeafFields::<K, V>(?leaf_ptr, ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu) &*&
        leaf_ptr == self.node.node.as_ptr() &*&
        0 <= self.idx &*& self.idx < len &*& len <= 11 &*&
        nth(self.idx, v_mu).inner() == some(?v_val);
    @*/
    /*@
    ens leaf_ptr as usize != 0 &*&
        (*leaf_ptr).parent |-> par &*&
        (*leaf_ptr).parent_idx |-> pidx_mu &*&
        (*leaf_ptr).len |-> len &*&
        array::<std::mem::MaybeUninit<K>>((&(*leaf_ptr).keys) as *std::mem::MaybeUninit<K>, 11, k_mu) &*&
        ((&(*leaf_ptr).vals as *std::mem::MaybeUninit<V>)[..self.idx] |-> take(self.idx, v_mu)) &*&
        (((&(*leaf_ptr).vals as *std::mem::MaybeUninit<V>) + (self.idx + 1))[..(11 - self.idx - 1)] |-> drop(self.idx + 1, v_mu)) &*&
        btree::node::struct_LeafNode_padding(leaf_ptr) &*&
        result == ((&(*leaf_ptr).vals as *std::mem::MaybeUninit<V>) + self.idx) as *V &*&
        *result |-> v_val;
    @*/
    {
        //@ open_points_to(&self);
        //@ let hidx = self.idx;
        //@ open LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu);
        if cfg!(debug_assertions) { //~allow_dead_code
            assert!(self.idx < self.node.len()); //~allow_dead_code
        }
        //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu);
        let leaf = self.node.into_leaf_mut();
        //@ close_points_to(&self, 1/2);
        //@ open LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        // ignore-tidy-undocumented-unsafe
        let v_mu_ref = unsafe { leaf.vals.get_unchecked_mut(self.idx) };
        //@ array_elem_get::<std::mem::MaybeUninit<V>>((&(*leaf).vals) as *std::mem::MaybeUninit<V>, 11, hidx);
        unsafe { v_mu_ref.assume_init_mut() }
    }

    pub(super) fn into_kv_mut(self) -> (&'a mut K, &'a mut V)
    /*@
    req LeafFields::<K, V>(?leaf_ptr, ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu) &*&
        leaf_ptr == self.node.node.as_ptr() &*&
        0 <= self.idx &*& self.idx < len &*& len <= 11 &*&
        nth(self.idx, k_mu).inner() == some(?k_val) &*&
        nth(self.idx, v_mu).inner() == some(?v_val);
    @*/
    /*@
    ens leaf_ptr as usize != 0 &*&
        (*leaf_ptr).parent |-> par &*&
        (*leaf_ptr).parent_idx |-> pidx_mu &*&
        (*leaf_ptr).len |-> len &*&
        ((&(*leaf_ptr).keys as *std::mem::MaybeUninit<K>)[..self.idx] |-> take(self.idx, k_mu)) &*&
        (((&(*leaf_ptr).keys as *std::mem::MaybeUninit<K>) + (self.idx + 1))[..(11 - self.idx - 1)] |-> drop(self.idx + 1, k_mu)) &*&
        ((&(*leaf_ptr).vals as *std::mem::MaybeUninit<V>)[..self.idx] |-> take(self.idx, v_mu)) &*&
        (((&(*leaf_ptr).vals as *std::mem::MaybeUninit<V>) + (self.idx + 1))[..(11 - self.idx - 1)] |-> drop(self.idx + 1, v_mu)) &*&
        btree::node::struct_LeafNode_padding(leaf_ptr) &*&
        result.0 == ((&(*leaf_ptr).keys as *std::mem::MaybeUninit<K>) + self.idx) as *K &*&
        result.1 == ((&(*leaf_ptr).vals as *std::mem::MaybeUninit<V>) + self.idx) as *V &*&
        *(result.0) |-> k_val &*& *(result.1) |-> v_val;
    @*/
    {
        //@ open_points_to(&self);
        //@ let hidx = self.idx;
        //@ open LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu);
        if cfg!(debug_assertions) { //~allow_dead_code
            assert!(self.idx < self.node.len()); //~allow_dead_code
        }
        //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu);
        let leaf = self.node.into_leaf_mut();
        //@ close_points_to(&self, 1/2);
        //@ open LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
        // ignore-tidy-undocumented-unsafe
        let k_mu_ref = unsafe { leaf.keys.get_unchecked_mut(self.idx) };
        //@ array_elem_get::<std::mem::MaybeUninit<K>>((&(*leaf).keys) as *std::mem::MaybeUninit<K>, 11, hidx);
        let k = unsafe { k_mu_ref.assume_init_mut() };
        // ignore-tidy-undocumented-unsafe
        let v_mu_ref = unsafe { leaf.vals.get_unchecked_mut(self.idx) };
        //@ array_elem_get::<std::mem::MaybeUninit<V>>((&(*leaf).vals) as *std::mem::MaybeUninit<V>, 11, hidx);
        let v = unsafe { v_mu_ref.assume_init_mut() };
        (k, v)
    }
}

impl<'a, K, V, NodeType> Handle<NodeRef<marker::ValMut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn into_kv_valmut(self) -> (&'a K, &'a mut V)
    /*@
    req [?fk]((&(*(self.node.node.as_ptr())).keys as *std::mem::MaybeUninit<K>)[..11] |-> ?k_mu) &*&
        (&(*(self.node.node.as_ptr())).vals as *std::mem::MaybeUninit<V>)[..11] |-> ?v_mu &*&
        0 <= self.idx &*& self.idx < 11 &*&
        nth(self.idx, k_mu).inner() == some(?k_val) &*&
        nth(self.idx, v_mu).inner() == some(?v_val);
    @*/
    /*@
    ens [fk]((&(*(self.node.node.as_ptr())).keys as *std::mem::MaybeUninit<K>)[..self.idx] |-> take(self.idx, k_mu)) &*&
        [fk](((&(*(self.node.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + (self.idx + 1))[..(11 - self.idx - 1)] |-> drop(self.idx + 1, k_mu)) &*&
        [fk / 2](*((&(*(self.node.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + self.idx) |-> nth(self.idx, k_mu)) &*&
        ref_readonly_end_token(?k_ref, (&(*(self.node.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + self.idx, fk / 2) &*&
        [fk / 2](*k_ref |-> nth(self.idx, k_mu)) &*&
        ref_initialized(result.0) &*&
        (&(*(self.node.node.as_ptr())).vals as *std::mem::MaybeUninit<V>)[..self.idx] |-> take(self.idx, v_mu) &*&
        ((&(*(self.node.node.as_ptr())).vals as *std::mem::MaybeUninit<V>) + (self.idx + 1))[..(11 - self.idx - 1)] |-> drop(self.idx + 1, v_mu) &*&
        *(result.1) |-> v_val &*&
        result.0 == k_ref as *K &*&
        result.1 == ((&(*(self.node.node.as_ptr())).vals as *std::mem::MaybeUninit<V>) + self.idx) as *V;
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        unsafe { self.node.into_key_val_mut_at(self.idx) }
    }
}

impl<'a, K: 'a, V: 'a, NodeType> Handle<NodeRef<marker::Mut<'a>, K, V, NodeType>, marker::KV> {
    pub(super) fn kv_mut(&mut self) -> (&mut K, &mut V)
    /*@
    req *self |-> ?h &*&
        LeafFields::<K, V>(h.node.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu) &*&
        0 <= h.idx &*& h.idx < len &*& len <= 11 &*&
        nth(h.idx, k_mu).inner() == some(?k_val) &*&
        nth(h.idx, v_mu).inner() == some(?v_val);
    @*/
    /*@
    ens *self |-> h &*&
        h.node.node.as_ptr() as usize != 0 &*&
        (*(h.node.node.as_ptr())).parent |-> par &*&
        (*(h.node.node.as_ptr())).parent_idx |-> pidx_mu &*&
        (*(h.node.node.as_ptr())).len |-> len &*&
        ((&(*(h.node.node.as_ptr())).keys as *std::mem::MaybeUninit<K>)[..h.idx] |-> take(h.idx, k_mu)) &*&
        (((&(*(h.node.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + (h.idx + 1))[..(11 - h.idx - 1)] |-> drop(h.idx + 1, k_mu)) &*&
        ((&(*(h.node.node.as_ptr())).vals as *std::mem::MaybeUninit<V>)[..h.idx] |-> take(h.idx, v_mu)) &*&
        (((&(*(h.node.node.as_ptr())).vals as *std::mem::MaybeUninit<V>) + (h.idx + 1))[..(11 - h.idx - 1)] |-> drop(h.idx + 1, v_mu)) &*&
        btree::node::struct_LeafNode_padding(h.node.node.as_ptr()) &*&
        result.0 == ((&(*(h.node.node.as_ptr())).keys as *std::mem::MaybeUninit<K>) + h.idx) as *K &*&
        result.1 == ((&(*(h.node.node.as_ptr())).vals as *std::mem::MaybeUninit<V>) + h.idx) as *V &*&
        *(result.0) |-> k_val &*& *(result.1) |-> v_val;
    @*/
    {
        //@ open_points_to(self);
        //@ open LeafFields::<K, V>(h.node.node.as_ptr(), par, pidx_mu, len, k_mu, v_mu);
        if cfg!(debug_assertions) { //~allow_dead_code
            //@ let n_ref = precreate_ref(&(*self).node); //~allow_dead_code
            //@ init_ref_readonly(n_ref, 1/2); //~allow_dead_code
            assert!(self.idx < self.node.len()); //~allow_dead_code
            //@ end_ref_readonly(n_ref); //~allow_dead_code
        }
        //@ close LeafFields::<K, V>(h.node.node.as_ptr(), par, pidx_mu, len, k_mu, v_mu);
        // We cannot call separate key and value methods, because calling the second one
        // invalidates the reference returned by the first.
        // ignore-tidy-undocumented-unsafe
        let res: (&mut K, &mut V) = unsafe {
            let leaf = self.node.as_leaf_mut/*@::<'a, K, V, NodeType, 'a>@*/();
            //@ open LeafFields::<K, V>(leaf, par, pidx_mu, len, k_mu, v_mu);
            let k_mu_ref = leaf.keys.get_unchecked_mut(self.idx);
            //@ array_elem_get::<std::mem::MaybeUninit<K>>((&(*leaf).keys) as *std::mem::MaybeUninit<K>, 11, h.idx);
            let key = k_mu_ref.assume_init_mut();
            let v_mu_ref = leaf.vals.get_unchecked_mut(self.idx);
            //@ array_elem_get::<std::mem::MaybeUninit<V>>((&(*leaf).vals) as *std::mem::MaybeUninit<V>, 11, h.idx);
            let val = v_mu_ref.assume_init_mut();
            (key, val)
        };
        //@ close_points_to(self);
        res
    }

    /// Replaces the key and value that the KV handle refers to.
    pub(super) fn replace_kv(&mut self, k: K, v: V) -> (K, V)
    /*@
    req *self |-> ?h &*&
        LeafFields::<K, V>(h.node.node.as_ptr(), ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu) &*&
        0 <= h.idx &*& h.idx < len &*& len <= 11 &*&
        nth(h.idx, k_mu).inner() == some(?old_k) &*&
        nth(h.idx, v_mu).inner() == some(?old_v);
    @*/
    /*@
    ens *self |-> h &*&
        LeafFields::<K, V>(
            h.node.node.as_ptr(),
            par,
            pidx_mu,
            len,
            append(take(h.idx, k_mu), cons(std::mem::MaybeUninit::new(k), drop(h.idx + 1, k_mu))),
            append(take(h.idx, v_mu), cons(std::mem::MaybeUninit::new(v), drop(h.idx + 1, v_mu)))) &*&
        result.0 == old_k &*& result.1 == old_v;
    @*/
    {
        let (key, val) = self.kv_mut/*@::<'a, K, V, NodeType, 'a>@*/();
        let old_k_val = mem::replace(key, k);
        let old_v_val = mem::replace(val, v);
        //@ std::mem::close_MaybeUninit::<K>(key as *std::mem::MaybeUninit<K>);
        //@ std::mem::close_MaybeUninit::<V>(val as *std::mem::MaybeUninit<V>);
        //@ array_elem_put::<std::mem::MaybeUninit<K>>((&(*(h.node.node.as_ptr())).keys) as *std::mem::MaybeUninit<K>, h.idx, take(h.idx, k_mu), std::mem::MaybeUninit::new(k), drop(h.idx + 1, k_mu));
        //@ array_elem_put::<std::mem::MaybeUninit<V>>((&(*(h.node.node.as_ptr())).vals) as *std::mem::MaybeUninit<V>, h.idx, take(h.idx, v_mu), std::mem::MaybeUninit::new(v), drop(h.idx + 1, v_mu));
        //@ close LeafFields::<K, V>(h.node.node.as_ptr(), par, pidx_mu, len, append(take(h.idx, k_mu), cons(std::mem::MaybeUninit::new(k), drop(h.idx + 1, k_mu))), append(take(h.idx, v_mu), cons(std::mem::MaybeUninit::new(v), drop(h.idx + 1, v_mu))));
        (old_k_val, old_v_val)
    }
}

impl<K, V, NodeType> Handle<NodeRef<marker::Dying, K, V, NodeType>, marker::KV> {
    /// Extracts the key and value that the KV handle refers to.
    /// # Safety
    /// The node that the handle refers to must not yet have been deallocated.
    pub(super) unsafe fn into_key_val(mut self) -> (K, V)
    /*@
    req LeafFields::<K, V>(?leaf_ptr, ?par, ?pidx_mu, ?len, ?k_mu, ?v_mu) &*&
        leaf_ptr == self.node.node.as_ptr() &*&
        0 <= self.idx &*& self.idx < len &*& len <= 11 &*&
        nth(self.idx, k_mu).inner() == some(?k_val) &*&
        nth(self.idx, v_mu).inner() == some(?v_val);
    @*/
    /*@
    ens LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu) &*&
        result.0 == k_val &*& result.1 == v_val;
    @*/
    {
        //@ open_points_to(&self);
        //@ let hidx = self.idx;
        if cfg!(debug_assertions) { //~allow_dead_code
            //@ open LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu); //~allow_dead_code
            //@ let n_ref = precreate_ref(&self.node); //~allow_dead_code
            //@ init_ref_readonly(n_ref, 1/2); //~allow_dead_code
            assert!(self.idx < self.node.len()); //~allow_dead_code
            //@ end_ref_readonly(n_ref); //~allow_dead_code
            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu); //~allow_dead_code
        }
        let leaf = self.node.as_leaf_dying();
        //@ open LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let k_slot = leaf.keys.get_unchecked_mut(self.idx);
            //@ array_elem_get::<std::mem::MaybeUninit<K>>((&(*leaf).keys) as *std::mem::MaybeUninit<K>, 11, hidx);
            //@ let k_ref = precreate_ref(k_slot);
            //@ init_ref_readonly(k_ref, 1/2);
            let key = k_slot.assume_init_read();
            //@ end_ref_readonly(k_ref);
            //@ append_take_nth_drop(hidx, k_mu);
            //@ array_elem_put::<std::mem::MaybeUninit<K>>((&(*leaf).keys) as *std::mem::MaybeUninit<K>, hidx, take(hidx, k_mu), nth(hidx, k_mu), drop(hidx + 1, k_mu));

            let v_slot = leaf.vals.get_unchecked_mut(self.idx);
            //@ array_elem_get::<std::mem::MaybeUninit<V>>((&(*leaf).vals) as *std::mem::MaybeUninit<V>, 11, hidx);
            //@ let v_ref = precreate_ref(v_slot);
            //@ init_ref_readonly(v_ref, 1/2);
            let val = v_slot.assume_init_read();
            //@ end_ref_readonly(v_ref);
            //@ append_take_nth_drop(hidx, v_mu);
            //@ array_elem_put::<std::mem::MaybeUninit<V>>((&(*leaf).vals) as *std::mem::MaybeUninit<V>, hidx, take(hidx, v_mu), nth(hidx, v_mu), drop(hidx + 1, v_mu));

            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, len, k_mu, v_mu);
            //@ close_points_to(&self);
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
    fn split_leaf_data(&mut self, new_node: &mut LeafNode<K, V>) -> (K, V)
    /*@
    req *self |-> ?h &*&
        LeafFields::<K, V>(h.node.node.as_ptr(), ?par, ?pidx_mu, ?old_len_u16, ?k_mu, ?v_mu) &*&
        old_len_u16 <= 11 &*& 0 <= h.idx &*& h.idx < old_len_u16 &*&
        all_init(take(old_len_u16, k_mu)) == true &*&
        all_init(take(old_len_u16, v_mu)) == true &*&
        (*new_node).parent |-> ?npar &*&
        (*new_node).parent_idx |-> ?npidx &*&
        (*new_node).len |-> _ &*&
        array::<std::mem::MaybeUninit<K>>((&(*new_node).keys) as *std::mem::MaybeUninit<K>, 11, _) &*&
        array::<std::mem::MaybeUninit<V>>((&(*new_node).vals) as *std::mem::MaybeUninit<V>, 11, _);
    @*/
    /*@
    ens *self |-> h &*&
        LeafFields::<K, V>(h.node.node.as_ptr(), par, pidx_mu, h.idx, k_mu, v_mu) &*&
        (*new_node).parent |-> npar &*&
        (*new_node).parent_idx |-> npidx &*&
        (*new_node).len |-> (old_len_u16 - h.idx - 1) &*&
        array::<std::mem::MaybeUninit<K>>((&(*new_node).keys) as *std::mem::MaybeUninit<K>, 11, ?nk_mu) &*&
        array::<std::mem::MaybeUninit<V>>((&(*new_node).vals) as *std::mem::MaybeUninit<V>, 11, ?nv_mu) &*&
        take(old_len_u16 - h.idx - 1, nk_mu) == drop(h.idx + 1, take(old_len_u16, k_mu)) &*&
        take(old_len_u16 - h.idx - 1, nv_mu) == drop(h.idx + 1, take(old_len_u16, v_mu)) &*&
        result.0 == nth(h.idx, mu_vals(take(old_len_u16, k_mu))) &*&
        result.1 == nth(h.idx, mu_vals(take(old_len_u16, v_mu)));
    @*/
    {
        //@ open_points_to(self);
        //@ let p_leaf = h.node.node.as_ptr();
        //@ let hidx = h.idx;
        //@ open LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len_u16, k_mu, v_mu);
        if cfg!(debug_assertions) { //~allow_dead_code
            //@ let n_ref0 = precreate_ref(&(*self).node); //~allow_dead_code
            //@ init_ref_readonly(n_ref0, 1/2); //~allow_dead_code
            assert!(self.idx < self.node.len()); //~allow_dead_code
            //@ end_ref_readonly(n_ref0); //~allow_dead_code
        }
        //@ let n_ref1 = precreate_ref(&(*self).node);
        //@ init_ref_readonly(n_ref1, 1/2);
        let old_len = self.node.len();
        //@ end_ref_readonly(n_ref1);
        let new_len = old_len - self.idx - 1;
        new_node.len = new_len as u16;
        //@ close LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ all_init_nth(hidx, take(old_len, k_mu));
            //@ nth_take(hidx, old_len, k_mu);
            let k_slot = self.node.key_area_mut/*@::<'a, K, V, NodeType, usize, std::mem::MaybeUninit<K>, 'a>@*/(self.idx);
            //@ open LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);
            //@ array_elem_get::<std::mem::MaybeUninit<K>>((&(*p_leaf).keys) as *std::mem::MaybeUninit<K>, 11, hidx);
            //@ let k_ref = precreate_ref(k_slot);
            //@ init_ref_readonly(k_ref, 1/2);
            let k = k_slot.assume_init_read();
            //@ end_ref_readonly(k_ref);
            //@ append_take_nth_drop(hidx, k_mu);
            //@ array_elem_put::<std::mem::MaybeUninit<K>>((&(*p_leaf).keys) as *std::mem::MaybeUninit<K>, hidx, take(hidx, k_mu), nth(hidx, k_mu), drop(hidx + 1, k_mu));
            //@ close LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);

            //@ all_init_nth(hidx, take(old_len, v_mu));
            //@ nth_take(hidx, old_len, v_mu);
            let v_slot = self.node.val_area_mut/*@::<'a, K, V, NodeType, usize, std::mem::MaybeUninit<V>, 'a>@*/(self.idx);
            //@ open LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);
            //@ array_elem_get::<std::mem::MaybeUninit<V>>((&(*p_leaf).vals) as *std::mem::MaybeUninit<V>, 11, hidx);
            //@ let v_ref = precreate_ref(v_slot);
            //@ init_ref_readonly(v_ref, 1/2);
            let v = v_slot.assume_init_read();
            //@ end_ref_readonly(v_ref);
            //@ append_take_nth_drop(hidx, v_mu);
            //@ array_elem_put::<std::mem::MaybeUninit<V>>((&(*p_leaf).vals) as *std::mem::MaybeUninit<V>, hidx, take(hidx, v_mu), nth(hidx, v_mu), drop(hidx + 1, v_mu));
            //@ close LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);

            let src_k = &mut *self.node.key_area_mut/*@::<'a, K, V, NodeType, std::ops::Range<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(self.idx + 1..old_len);
            let dst_k = &mut *(&mut new_node.keys[..new_len]);
            //@ open LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);
            //@ array_split::<std::mem::MaybeUninit<K>>((&(*p_leaf).keys) as *std::mem::MaybeUninit<K>, old_len);
            //@ array_split::<std::mem::MaybeUninit<K>>((&(*p_leaf).keys) as *std::mem::MaybeUninit<K>, hidx + 1);
            //@ array_split::<std::mem::MaybeUninit<K>>((&(*new_node).keys) as *std::mem::MaybeUninit<K>, new_len);
            move_to_slice(src_k, dst_k);
            //@ array_join::<std::mem::MaybeUninit<K>>((&(*p_leaf).keys) as *std::mem::MaybeUninit<K>);
            //@ array_join::<std::mem::MaybeUninit<K>>((&(*p_leaf).keys) as *std::mem::MaybeUninit<K>);
            //@ append_take_drop_n(take(old_len, k_mu), hidx + 1);
            //@ append_take_drop_n(k_mu, old_len);
            //@ assert array::<std::mem::MaybeUninit<K>>((&(*new_node).keys) as *std::mem::MaybeUninit<K> + new_len, 11 - new_len, ?nk_suf);
            //@ array_join::<std::mem::MaybeUninit<K>>((&(*new_node).keys) as *std::mem::MaybeUninit<K>);
            //@ take_append_l(new_len, drop(hidx + 1, take(old_len, k_mu)), nk_suf);
            //@ close LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);

            let src_v = &mut *self.node.val_area_mut/*@::<'a, K, V, NodeType, std::ops::Range<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(self.idx + 1..old_len);
            let dst_v = &mut *(&mut new_node.vals[..new_len]);
            //@ open LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);
            //@ array_split::<std::mem::MaybeUninit<V>>((&(*p_leaf).vals) as *std::mem::MaybeUninit<V>, old_len);
            //@ array_split::<std::mem::MaybeUninit<V>>((&(*p_leaf).vals) as *std::mem::MaybeUninit<V>, hidx + 1);
            //@ array_split::<std::mem::MaybeUninit<V>>((&(*new_node).vals) as *std::mem::MaybeUninit<V>, new_len);
            move_to_slice(src_v, dst_v);
            //@ array_join::<std::mem::MaybeUninit<V>>((&(*p_leaf).vals) as *std::mem::MaybeUninit<V>);
            //@ array_join::<std::mem::MaybeUninit<V>>((&(*p_leaf).vals) as *std::mem::MaybeUninit<V>);
            //@ append_take_drop_n(take(old_len, v_mu), hidx + 1);
            //@ append_take_drop_n(v_mu, old_len);
            //@ assert array::<std::mem::MaybeUninit<V>>((&(*new_node).vals) as *std::mem::MaybeUninit<V> + new_len, 11 - new_len, ?nv_suf);
            //@ array_join::<std::mem::MaybeUninit<V>>((&(*new_node).vals) as *std::mem::MaybeUninit<V>);
            //@ take_append_l(new_len, drop(hidx + 1, take(old_len, v_mu)), nv_suf);
            //@ close LeafFields::<K, V>(p_leaf, par, pidx_mu, old_len, k_mu, v_mu);

            *self.node.len_mut/*@::<'a, K, V, NodeType, 'a>@*/() = self.idx as u16;
            //@ close LeafFields::<K, V>(p_leaf, par, pidx_mu, hidx, k_mu, v_mu);
            //@ close_points_to(self);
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
    ) -> SplitResult<'a, K, V, marker::Leaf>
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        [?q_a]lifetime_token(alloc_id.lft) &*&
        Subtree::<K, V>(t, alloc_id, ?leaf_ptr, 0, ?par, ?pidx, b_leaf(leaf_ptr, ?old_len)) &*&
        leaf_ptr == self.node.node.as_ptr() &*&
        self.node.height == 0 &*& 0 <= self.idx &*& self.idx < old_len;
    @*/
    /*@
    ens thread_token(t) &*& [q_a / 2]lifetime_token(alloc_id.lft) &*&
        result.left == self.node &*& result.right.height == 0 &*&
        Subtree::<K, V>(t, alloc_id, result.left.node.as_ptr(), 0, par, pidx, b_leaf(result.left.node.as_ptr(), self.idx)) &*&
        <K>.own(t, result.kv.0) &*& <V>.own(t, result.kv.1) &*&
        Subtree::<K, V>(t, alloc_id, result.right.node.as_ptr(), 0, std::option::Option::None, 0, b_leaf(result.right.node.as_ptr(), old_len - self.idx - 1));
    @*/
    {
        //@ let hidx = self.idx;
        //@ open Subtree::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, b_leaf(leaf_ptr, old_len));
        //@ open NodeMem::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, old_len, ?k_mu, ?v_mu, ?e_mu);
        //@ open LeafFields::<K, V>(leaf_ptr, par, ?pidx_mu, old_len, k_mu, v_mu);
        //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu, v_mu);
        let mut new_node = LeafNode::new(alloc);
        //@ let p_new = std::boxed::Box_separate_contents(&new_node);
        //@ open_points_to_at_lft(p_new, q_a / 2);
        //@ open_points_to(p_new);

        let kv = self.split_leaf_data/*@::<'a, K, V, marker::Leaf, 'a, 'a>@*/(&mut new_node);
        //@ array_elems_roundtrip::<std::mem::MaybeUninit<K>, 11>(&(*p_new).keys);
        //@ array_elems_roundtrip::<std::mem::MaybeUninit<V>, 11>(&(*p_new).vals);
        //@ close_points_to(p_new);
        //@ close_points_to_at_lft::<btree::node::LeafNode<K, V>>(p_new);
        //@ std::boxed::Box_unseparate_contents(&new_node);
        //@ open_points_to(&self);
        //@ let left_node = self.node;
        //@ close_points_to(&self);
        //@ all_init_take_drop(hidx, take(old_len, k_mu));
        //@ all_init_take_drop(hidx + 1, take(old_len, k_mu));
        //@ take_take(hidx, old_len, k_mu);
        //@ mu_vals_length(take(old_len, k_mu));
        //@ foreach_split_at::<K>(hidx, mu_vals(take(old_len, k_mu)), own::<K>(t));
        //@ drop_cons_nth(hidx, mu_vals(take(old_len, k_mu)));
        //@ open foreach(drop(hidx, mu_vals(take(old_len, k_mu))), own::<K>(t));
        //@ open own::<K>(t)(kv.0);
        //@ all_init_take_drop(hidx, take(old_len, v_mu));
        //@ all_init_take_drop(hidx + 1, take(old_len, v_mu));
        //@ take_take(hidx, old_len, v_mu);
        //@ mu_vals_length(take(old_len, v_mu));
        //@ foreach_split_at::<V>(hidx, mu_vals(take(old_len, v_mu)), own::<V>(t));
        //@ drop_cons_nth(hidx, mu_vals(take(old_len, v_mu)));
        //@ open foreach(drop(hidx, mu_vals(take(old_len, v_mu))), own::<V>(t));
        //@ open own::<V>(t)(kv.1);

        let right = NodeRef::from_new_leaf(new_node);
        //@ open TreeNode::<K, V>(1, t, alloc_id, right.node.as_ptr(), 0, b_leaf(right.node.as_ptr(), old_len - hidx - 1), ctx_root);
        //@ open TreeCtx::<K, V>(t, alloc_id, right.node.as_ptr(), 0, ctx_root);
        //@ close NodeMem::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, hidx, k_mu, v_mu, e_mu);
        //@ close Subtree::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, b_leaf(leaf_ptr, hidx));
        //@ open_points_to(&self);
        let res = SplitResult { left: self.node, kv, right };
        //@ close_points_to(&self);
        res
    }

    /// Removes the key-value pair pointed to by this handle and returns it, along with the edge
    /// that the key-value pair collapsed into.
    pub(super) fn remove(
        mut self,
    ) -> ((K, V), Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::Edge>)
    /*@
    req Subtree::<K, V>(?t, ?alloc_id, ?leaf_ptr, 0, ?par, ?pidx, b_leaf(leaf_ptr, ?old_len_u16)) &*&
        leaf_ptr == self.node.node.as_ptr() &*&
        self.node.height == 0 &*& 0 <= self.idx &*& self.idx < old_len_u16;
    @*/
    /*@
    ens Subtree::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, b_leaf(leaf_ptr, old_len_u16 - 1)) &*&
        <K>.own(t, (result.0).0) &*& <V>.own(t, (result.0).1) &*&
        result.1.node == self.node &*& result.1.idx == self.idx;
    @*/
    {
        //@ open_points_to(&self);
        //@ let hidx = self.idx;
        //@ open Subtree::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, b_leaf(leaf_ptr, old_len_u16));
        //@ open NodeMem::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, old_len_u16, ?k_mu, ?v_mu, ?e_mu);
        //@ open LeafFields::<K, V>(leaf_ptr, par, ?pidx_mu, old_len_u16, k_mu, v_mu);
        //@ let n_ref0 = precreate_ref(&self.node);
        //@ init_ref_readonly(n_ref0, 1/2);
        let old_len = self.node.len();
        //@ end_ref_readonly(n_ref0);
        //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu, v_mu);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let k_slice = self.node.key_area_mut/*@::<'a, K, V, marker::Leaf, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(..old_len);
            //@ open LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu, v_mu);
            //@ array_split::<std::mem::MaybeUninit<K>>((&(*leaf_ptr).keys) as *std::mem::MaybeUninit<K>, old_len);
            //@ all_init_nth(hidx, take(old_len, k_mu));
            let k = slice_remove(k_slice, self.idx);
            //@ assert array::<std::mem::MaybeUninit<K>>((&(*leaf_ptr).keys) as *std::mem::MaybeUninit<K>, old_len, ?k_pref);
            //@ array_join::<std::mem::MaybeUninit<K>>((&(*leaf_ptr).keys) as *std::mem::MaybeUninit<K>);
            //@ let k_mu1 = append(k_pref, drop(old_len, k_mu));
            //@ take_append_l(old_len - 1, k_pref, drop(old_len, k_mu));
            //@ all_init_slice_remove::<K>(k_mu, k_mu1, old_len, hidx);
            //@ mu_vals_length(take(old_len, k_mu));
            //@ foreach_split_at::<K>(hidx, mu_vals(take(old_len, k_mu)), own::<K>(t));
            //@ drop_cons_nth(hidx, mu_vals(take(old_len, k_mu)));
            //@ open foreach(drop(hidx, mu_vals(take(old_len, k_mu))), own::<K>(t));
            //@ open own::<K>(t)(k);
            //@ foreach_join_lists::<K>(take(hidx, mu_vals(take(old_len, k_mu))), drop(hidx + 1, mu_vals(take(old_len, k_mu))), own::<K>(t));
            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu1, v_mu);

            let v_slice = self.node.val_area_mut/*@::<'a, K, V, marker::Leaf, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(..old_len);
            //@ open LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu1, v_mu);
            //@ array_split::<std::mem::MaybeUninit<V>>((&(*leaf_ptr).vals) as *std::mem::MaybeUninit<V>, old_len);
            //@ all_init_nth(hidx, take(old_len, v_mu));
            let v = slice_remove(v_slice, self.idx);
            //@ assert array::<std::mem::MaybeUninit<V>>((&(*leaf_ptr).vals) as *std::mem::MaybeUninit<V>, old_len, ?v_pref);
            //@ array_join::<std::mem::MaybeUninit<V>>((&(*leaf_ptr).vals) as *std::mem::MaybeUninit<V>);
            //@ let v_mu1 = append(v_pref, drop(old_len, v_mu));
            //@ take_append_l(old_len - 1, v_pref, drop(old_len, v_mu));
            //@ all_init_slice_remove::<V>(v_mu, v_mu1, old_len, hidx);
            //@ mu_vals_length(take(old_len, v_mu));
            //@ foreach_split_at::<V>(hidx, mu_vals(take(old_len, v_mu)), own::<V>(t));
            //@ drop_cons_nth(hidx, mu_vals(take(old_len, v_mu)));
            //@ open foreach(drop(hidx, mu_vals(take(old_len, v_mu))), own::<V>(t));
            //@ open own::<V>(t)(v);
            //@ foreach_join_lists::<V>(take(hidx, mu_vals(take(old_len, v_mu))), drop(hidx + 1, mu_vals(take(old_len, v_mu))), own::<V>(t));
            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu1, v_mu1);

            *self.node.len_mut/*@::<'a, K, V, marker::Leaf, 'a>@*/() = (old_len - 1) as u16;
            //@ open_points_to(&self.node);
            let edge = self.left_edge();
            //@ close_points_to(&self.node);
            //@ close_points_to(&self);
            //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len - 1, k_mu1, v_mu1);
            //@ close NodeMem::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, old_len - 1, k_mu1, v_mu1, e_mu);
            //@ close Subtree::<K, V>(t, alloc_id, leaf_ptr, 0, par, pidx, b_leaf(leaf_ptr, old_len - 1));
            ((k, v), edge)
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
    ) -> SplitResult<'a, K, V, marker::Internal>
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        [?q_a]lifetime_token(alloc_id.lft) &*&
        Subtree::<K, V>(t, alloc_id, ?leaf_ptr, ?h_val, ?par, ?pidx, b_internal(leaf_ptr, ?old_len_u16, ?children)) &*&
        leaf_ptr == self.node.node.as_ptr() &*& h_val == self.node.height &*&
        h_val > 0 &*& 0 <= self.idx &*& self.idx < old_len_u16;
    @*/
    /*@
    ens thread_token(t) &*& [q_a / 2]lifetime_token(alloc_id.lft) &*&
        result.left == self.node &*& result.right.height == h_val &*&
        Subtree::<K, V>(t, alloc_id, result.left.node.as_ptr(), h_val, par, pidx, b_internal(result.left.node.as_ptr(), self.idx, take(self.idx + 1, children))) &*&
        <K>.own(t, result.kv.0) &*& <V>.own(t, result.kv.1) &*&
        Subtree::<K, V>(t, alloc_id, result.right.node.as_ptr(), h_val, std::option::Option::None, 0, b_internal(result.right.node.as_ptr(), old_len_u16 - self.idx - 1, drop(self.idx + 1, children)));
    @*/
    {
        //@ open_points_to(&self);
        //@ let hidx = self.idx;
        //@ let p_in = leaf_ptr as *btree::node::InternalNode<K, V>;
        //@ open Subtree::<K, V>(t, alloc_id, leaf_ptr, h_val, par, pidx, b_internal(leaf_ptr, old_len_u16, children));
        //@ open NodeMem::<K, V>(t, alloc_id, leaf_ptr, h_val, par, pidx, old_len_u16, ?k_mu, ?v_mu, ?e_mu);
        //@ open InternalFields::<K, V>(p_in, par, ?pidx_mu, old_len_u16, k_mu, v_mu, e_mu);
        //@ open LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len_u16, k_mu, v_mu);
        //@ let n_ref0 = precreate_ref(&self.node);
        //@ init_ref_readonly(n_ref0, 1/2);
        let old_len = self.node.len();
        //@ end_ref_readonly(n_ref0);
        //@ close LeafFields::<K, V>(leaf_ptr, par, pidx_mu, old_len, k_mu, v_mu);
        //@ close_points_to(&self);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let mut new_node = InternalNode::new(alloc);
            //@ let p_new = std::boxed::Box_separate_contents(&new_node);
            //@ open_points_to_at_lft(p_new, q_a / 2);
            //@ open_points_to(p_new);
            let kv = self.split_leaf_data/*@::<'a, K, V, marker::Internal, 'a, 'a>@*/(&mut new_node.data);
            let new_len = usize::from(new_node.data.len);
            //@ open_points_to(&self);
            //@ close InternalFields::<K, V>(p_in, par, pidx_mu, hidx, k_mu, v_mu, e_mu);
            let src_e = &mut *self.node.edge_area_mut/*@::<'a, K, V, std::ops::Range<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(self.idx + 1..old_len + 1);
            let dst_e = &mut *(&mut new_node.edges[..new_len + 1]);
            //@ open InternalFields::<K, V>(p_in, par, pidx_mu, hidx, k_mu, v_mu, e_mu);
            //@ array_split::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, old_len + 1);
            //@ array_split::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, hidx + 1);
            //@ array_split::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_new).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, new_len + 1);
            move_to_slice(src_e, dst_e);
            //@ array_join::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>);
            //@ array_join::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>);
            //@ append_take_drop_n(take(old_len + 1, e_mu), hidx + 1);
            //@ append_take_drop_n(e_mu, old_len + 1);
            //@ assert array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_new).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>> + (new_len + 1), 12 - (new_len + 1), ?ne_suf);
            //@ array_join::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*p_new).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>);
            //@ take_append_l(new_len + 1, drop(hidx + 1, take(old_len + 1, e_mu)), ne_suf);
            //@ array_elems_roundtrip::<std::mem::MaybeUninit<K>, 11>(&(*p_new).data.keys);
            //@ array_elems_roundtrip::<std::mem::MaybeUninit<V>, 11>(&(*p_new).data.vals);
            //@ array_elems_roundtrip::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12>(&(*p_new).edges);
            //@ close_points_to(p_new);
            //@ close_points_to_at_lft::<btree::node::InternalNode<K, V>>(p_new);
            //@ std::boxed::Box_unseparate_contents(&new_node);

            //@ all_init_take_drop(hidx, take(old_len, k_mu));
            //@ all_init_take_drop(hidx + 1, take(old_len, k_mu));
            //@ take_take(hidx, old_len, k_mu);
            //@ mu_vals_length(take(old_len, k_mu));
            //@ foreach_split_at::<K>(hidx, mu_vals(take(old_len, k_mu)), own::<K>(t));
            //@ drop_cons_nth(hidx, mu_vals(take(old_len, k_mu)));
            //@ open foreach(drop(hidx, mu_vals(take(old_len, k_mu))), own::<K>(t));
            //@ open own::<K>(t)(kv.0);

            //@ all_init_take_drop(hidx, take(old_len, v_mu));
            //@ all_init_take_drop(hidx + 1, take(old_len, v_mu));
            //@ take_take(hidx, old_len, v_mu);
            //@ mu_vals_length(take(old_len, v_mu));
            //@ foreach_split_at::<V>(hidx, mu_vals(take(old_len, v_mu)), own::<V>(t));
            //@ drop_cons_nth(hidx, mu_vals(take(old_len, v_mu)));
            //@ open foreach(drop(hidx, mu_vals(take(old_len, v_mu))), own::<V>(t));
            //@ open own::<V>(t)(kv.1);

            //@ all_init_take_drop(hidx + 1, take(old_len + 1, e_mu));
            //@ take_take(hidx + 1, old_len + 1, e_mu);
            //@ mu_vals_length(take(old_len + 1, e_mu));
            //@ subtrees_split::<K, V>(mu_vals(take(old_len + 1, e_mu)), children, hidx + 1);
            //@ subtrees_to_unlinked::<K, V>(drop(hidx + 1, mu_vals(take(old_len + 1, e_mu))), drop(hidx + 1, children));

            // SAFETY: self is `marker::Internal`, so `self.node.height` is positive
            let height = NonZero::new_unchecked(self.node.height);
            let right = NodeRef::from_new_internal(new_node, height);
            //@ open TreeNode::<K, V>(1, t, alloc_id, right.node.as_ptr(), h_val, b_internal(right.node.as_ptr(), new_len, drop(hidx + 1, children)), ctx_root);
            //@ open TreeCtx::<K, V>(t, alloc_id, right.node.as_ptr(), h_val, ctx_root);
            //@ close InternalFields::<K, V>(p_in, par, pidx_mu, hidx, k_mu, v_mu, e_mu);
            //@ close NodeMem::<K, V>(t, alloc_id, leaf_ptr, h_val, par, pidx, hidx, k_mu, v_mu, e_mu);
            //@ close Subtree::<K, V>(t, alloc_id, leaf_ptr, h_val, par, pidx, b_internal(leaf_ptr, hidx, take(hidx + 1, children)));
            let res = SplitResult { left: self.node, kv, right };
            //@ close_points_to(&self);
            res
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
    pub(super) fn consider_for_balancing(self) -> BalancingContext<'a, K, V>
    /*@
    req Subtree::<K, V>(?t, ?alloc_id, ?parent_ptr, ?ph, ?par, ?p_pidx, b_internal(parent_ptr, ?plen, ?children)) &*&
        parent_ptr == self.node.node.as_ptr() &*& ph == self.node.height &*&
        ph > 0 &*& 0 <= self.idx &*& self.idx < plen;
    @*/
    /*@
    ens result.parent == self &*&
        result.left_child.height == ph - 1 &*&
        result.right_child.height == ph - 1 &*&
        BalancingState::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, self.idx, result.left_child.node.as_ptr(), btree_len(nth(self.idx, children)), result.right_child.node.as_ptr(), btree_len(nth(self.idx + 1, children)), children);
    @*/
    {
        //@ let hidx = self.idx;
        //@ subtree_to_balancing::<K, V>(parent_ptr, ph, par, p_pidx, plen, hidx, children);
        //@ open BalancingState::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, hidx, ?left_ptr, btree_len(nth(hidx, children)), ?right_ptr, btree_len(nth(hidx + 1, children)), children);
        //@ open NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, ?pk_mu, ?pv_mu, ?pe_mu);
        //@ open InternalFields::<K, V>(parent_ptr as *btree::node::InternalNode<K, V>, par, ?ppidx_mu, plen, pk_mu, pv_mu, pe_mu);
        //@ open LeafFields::<K, V>(parent_ptr, par, ppidx_mu, plen, pk_mu, pv_mu);
        //@ all_init_nth(hidx, take(plen + 1, pe_mu));
        //@ nth_take(hidx, plen + 1, pe_mu);
        //@ all_init_nth(hidx + 1, take(plen + 1, pe_mu));
        //@ nth_take(hidx + 1, plen + 1, pe_mu);
        //@ mu_vals_length(take(plen + 1, pe_mu));
        //@ open_points_to(&self.node);
        // ignore-tidy-undocumented-unsafe
        let self1 = unsafe { ptr::read(&self) };
        // ignore-tidy-undocumented-unsafe
        let self2 = unsafe { ptr::read(&self) };
        let res = BalancingContext {
            parent: self,
            left_child: self1.left_edge().descend(),
            right_child: self2.right_edge().descend(),
        };
        //@ close_points_to(&self.node, 1/2);
        //@ close_points_to(&self, 1/2);
        //@ close LeafFields::<K, V>(parent_ptr, par, ppidx_mu, plen, pk_mu, pv_mu);
        //@ close InternalFields::<K, V>(parent_ptr as *btree::node::InternalNode<K, V>, par, ppidx_mu, plen, pk_mu, pv_mu, pe_mu);
        //@ close NodeMem::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, pk_mu, pv_mu, pe_mu);
        //@ close BalancingState::<K, V>(t, alloc_id, parent_ptr, ph, par, p_pidx, plen, hidx, left_ptr, btree_len(nth(hidx, children)), right_ptr, btree_len(nth(hidx + 1, children)), children);
        res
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
    pub(super) fn choose_parent_kv(self) -> Result<LeftOrRight<BalancingContext<'a, K, V>>, Self>
    /*@
    req TreeNode::<K, V>(1, ?t, ?alloc_id, self.node.as_ptr(), self.height, ?s, ?ctx) &*&
        0 <= self.height &*&
        match ctx {
            ctx_root => true,
            ctx_child(par, par_ctx, left, right) => length(left) + length(right) > 0
        };
    @*/
    /*@
    ens match ctx {
            ctx_root =>
                result == std::result::Result::Err(self) &*&
                TreeNode::<K, V>(1, t, alloc_id, self.node.as_ptr(), self.height, s, ctx_root),
            ctx_child(par, par_ctx, left, right) =>
                TreeCtx::<K, V>(t, alloc_id, par.as_ptr() as *btree::node::LeafNode<K, V>, self.height + 1, par_ctx) &*&
                if length(left) > 0 {
                    result == std::result::Result::Ok(btree::node::LeftOrRight::Left(?bc)) &*&
                    bc.parent.node.node.as_ptr() == par.as_ptr() as *btree::node::LeafNode<K, V> &*&
                    bc.parent.node.height == self.height + 1 &*&
                    bc.parent.idx == length(left) - 1 &*&
                    bc.left_child.height == self.height &*&
                    bc.right_child == self &*&
                    BalancingState::<K, V>(t, alloc_id, par.as_ptr() as *btree::node::LeafNode<K, V>, self.height + 1, ctx_parent_opt(par_ctx), ctx_parent_idx(par_ctx), length(left) + length(right), length(left) - 1, bc.left_child.node.as_ptr(), btree_len(nth(length(left) - 1, append(left, cons(s, right)))), self.node.as_ptr(), btree_len(s), append(left, cons(s, right)))
                } else {
                    result == std::result::Result::Ok(btree::node::LeftOrRight::Right(?bc)) &*&
                    bc.parent.node.node.as_ptr() == par.as_ptr() as *btree::node::LeafNode<K, V> &*&
                    bc.parent.node.height == self.height + 1 &*&
                    bc.parent.idx == 0 &*&
                    bc.left_child == self &*&
                    bc.right_child.height == self.height &*&
                    BalancingState::<K, V>(t, alloc_id, par.as_ptr() as *btree::node::LeafNode<K, V>, self.height + 1, ctx_parent_opt(par_ctx), ctx_parent_idx(par_ctx), length(left) + length(right), 0, self.node.as_ptr(), btree_len(s), bc.right_child.node.as_ptr(), btree_len(nth(1, append(left, cons(s, right)))), append(left, cons(s, right)))
                }
        };
    @*/
    {
        //@ let self_v = self;
        //@ let self_ptr = self_v.node.as_ptr();
        //@ let sh = self_v.height;
        //@ open TreeNode::<K, V>(1, t, alloc_id, self_ptr, sh, s, ctx);
        //@ open_subtree_parent_fields::<K, V>(self_ptr, sh, ctx_parent_opt(ctx), ctx_parent_idx(ctx), s);
        //@ assert (*self_ptr).parent_idx |-> ?spidx_mu;
        /*@ {
        match ctx {
            ctx_root => {}
            ctx_child(par0, par_ctx0, l0, r0) => {
                open TreeCtx::<K, V>(t, alloc_id, self_ptr, sh, ctx_child(par0, par_ctx0, l0, r0));
                close TreeCtx::<K, V>(t, alloc_id, self_ptr, sh, ctx_child(par0, par_ctx0, l0, r0));
            }
        }
        } @*/
        // ignore-tidy-undocumented-unsafe
        match unsafe { ptr::read(&self) }.ascend() {
            Ok(parent_edge) => {
                //@ open_points_to(&self);
                //@ close_subtree_parent_fields::<K, V>(self_ptr, sh, ctx_parent_opt(ctx), spidx_mu, ctx_parent_idx(ctx), s);
                /*@ {
                match ctx {
                    ctx_root => { assert false; }
                    ctx_child(par, par_ctx, left, right) => {
                        zipper_ascend::<K, V>(self_ptr, sh, s, par, par_ctx, left, right);
                    }
                }
                } @*/
                //@ assert Subtree::<K, V>(t, alloc_id, ?par_leaf, sh + 1, ?ppar, ?ppidx, b_internal(par_leaf, ?plen, ?children));
                //@ open Subtree::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, b_internal(par_leaf, plen, children));
                //@ open NodeMem::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, plen, ?pk_mu, ?pv_mu, ?pe_mu);
                //@ open InternalFields::<K, V>(par_leaf as *btree::node::InternalNode<K, V>, ppar, ?par_pidx_mu, plen, pk_mu, pv_mu, pe_mu);
                //@ open LeafFields::<K, V>(par_leaf, ppar, par_pidx_mu, plen, pk_mu, pv_mu);
                match parent_edge.left_kv() {
                    Ok(left_parent_kv) => {
                        //@ let kv_idx = left_parent_kv.idx;
                        //@ close LeafFields::<K, V>(par_leaf, ppar, par_pidx_mu, plen, pk_mu, pv_mu);
                        //@ close InternalFields::<K, V>(par_leaf as *btree::node::InternalNode<K, V>, ppar, par_pidx_mu, plen, pk_mu, pv_mu, pe_mu);
                        //@ close NodeMem::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, plen, pk_mu, pv_mu, pe_mu);
                        //@ close Subtree::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, b_internal(par_leaf, plen, children));
                        //@ subtree_to_balancing::<K, V>(par_leaf, sh + 1, ppar, ppidx, plen, kv_idx, children);
                        //@ open BalancingState::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, plen, kv_idx, ?b_lp, btree_len(nth(kv_idx, children)), ?b_rp, btree_len(nth(kv_idx + 1, children)), children);
                        //@ open NodeMem::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, plen, ?pk2, ?pv2, ?pe2);
                        //@ open InternalFields::<K, V>(par_leaf as *btree::node::InternalNode<K, V>, ppar, ?ppidx2, plen, pk2, pv2, pe2);
                        //@ open LeafFields::<K, V>(par_leaf, ppar, ppidx2, plen, pk2, pv2);
                        //@ all_init_nth(kv_idx, take(plen + 1, pe2));
                        //@ nth_take(kv_idx, plen + 1, pe2);
                        //@ mu_vals_length(take(plen + 1, pe2));
                        //@ open_points_to(&left_parent_kv.node);
                        let bc = BalancingContext {
                            // ignore-tidy-undocumented-unsafe
                            parent: unsafe { ptr::read(&left_parent_kv) },
                            left_child: left_parent_kv.left_edge().descend(),
                            right_child: self,
                        };
                        //@ close [1/2]btree::node::NodeRef_node::<btree::node::marker::Mut<'a>, K, V, btree::node::marker::LeafOrInternal>(&self, _);
                        /*@ {
                        close LeafFields::<K, V>(par_leaf, ppar, ppidx2, plen, pk2, pv2);
                        close InternalFields::<K, V>(par_leaf as *btree::node::InternalNode<K, V>, ppar, ppidx2, plen, pk2, pv2, pe2);
                        close NodeMem::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, plen, pk2, pv2, pe2);
                        match ctx {
                            ctx_root => { assert false; }
                            ctx_child(par, par_ctx, left, right) => {
                                nth_append_r(left, cons(s, right), 0);
                            }
                        }
                        open Subtree::<K, V>(t, alloc_id, b_rp, sh, std::option::Option::Some(std::ptr::NonNull::new(par_leaf as *btree::node::InternalNode<K, V>)), kv_idx + 1, s);
                        close Subtree::<K, V>(t, alloc_id, b_rp, sh, std::option::Option::Some(std::ptr::NonNull::new(par_leaf as *btree::node::InternalNode<K, V>)), kv_idx + 1, s);
                        close BalancingState::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, plen, kv_idx, b_lp, btree_len(nth(kv_idx, children)), b_rp, btree_len(s), children);
                        } @*/
                        Ok(LeftOrRight::Left(bc))
                    }
                    Err(parent_edge) => match parent_edge.right_kv() {
                        Ok(right_parent_kv) => {
                            //@ close LeafFields::<K, V>(par_leaf, ppar, par_pidx_mu, plen, pk_mu, pv_mu);
                            //@ close InternalFields::<K, V>(par_leaf as *btree::node::InternalNode<K, V>, ppar, par_pidx_mu, plen, pk_mu, pv_mu, pe_mu);
                            //@ close NodeMem::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, plen, pk_mu, pv_mu, pe_mu);
                            //@ close Subtree::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, b_internal(par_leaf, plen, children));
                            //@ subtree_to_balancing::<K, V>(par_leaf, sh + 1, ppar, ppidx, plen, 0, children);
                            //@ open BalancingState::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, plen, 0, ?b_lp, btree_len(nth(0, children)), ?b_rp, btree_len(nth(1, children)), children);
                            //@ open NodeMem::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, plen, ?pk2, ?pv2, ?pe2);
                            //@ open InternalFields::<K, V>(par_leaf as *btree::node::InternalNode<K, V>, ppar, ?ppidx2, plen, pk2, pv2, pe2);
                            //@ open LeafFields::<K, V>(par_leaf, ppar, ppidx2, plen, pk2, pv2);
                            //@ all_init_nth(1, take(plen + 1, pe2));
                            //@ nth_take(1, plen + 1, pe2);
                            //@ mu_vals_length(take(plen + 1, pe2));
                            //@ open_points_to(&right_parent_kv.node);
                            let bc = BalancingContext {
                                // ignore-tidy-undocumented-unsafe
                                parent: unsafe { ptr::read(&right_parent_kv) },
                                left_child: self,
                                right_child: right_parent_kv.right_edge().descend(),
                            };
                            //@ close [1/2]btree::node::NodeRef_node::<btree::node::marker::Mut<'a>, K, V, btree::node::marker::LeafOrInternal>(&self, _);
                            /*@ {
                            close LeafFields::<K, V>(par_leaf, ppar, ppidx2, plen, pk2, pv2);
                            close InternalFields::<K, V>(par_leaf as *btree::node::InternalNode<K, V>, ppar, ppidx2, plen, pk2, pv2, pe2);
                            close NodeMem::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, plen, pk2, pv2, pe2);
                            match ctx {
                                ctx_root => { assert false; }
                                ctx_child(par, par_ctx, left, right) => {
                                    nth_append_r(left, cons(s, right), 0);
                                }
                            }
                            open Subtree::<K, V>(t, alloc_id, b_lp, sh, std::option::Option::Some(std::ptr::NonNull::new(par_leaf as *btree::node::InternalNode<K, V>)), 0, s);
                            close Subtree::<K, V>(t, alloc_id, b_lp, sh, std::option::Option::Some(std::ptr::NonNull::new(par_leaf as *btree::node::InternalNode<K, V>)), 0, s);
                            close BalancingState::<K, V>(t, alloc_id, par_leaf, sh + 1, ppar, ppidx, plen, 0, b_lp, btree_len(s), b_rp, btree_len(nth(1, children)), children);
                            } @*/
                            Ok(LeftOrRight::Right(bc))
                        }
                        Err(_) => unreachable!("empty internal node"), //~allow_dead_code
                    },
                }
            }
            Err(root) => {
                //@ open_points_to(&self);
                //@ close [1/2]btree::node::NodeRef_node::<btree::node::marker::Mut<'a>, K, V, btree::node::marker::LeafOrInternal>(&self, _);
                //@ close_subtree_parent_fields::<K, V>(self_ptr, sh, ctx_parent_opt(ctx), spidx_mu, ctx_parent_idx(ctx), s);
                //@ close TreeNode::<K, V>(1, t, alloc_id, self_ptr, sh, s, ctx);
                Err(root)
            }
        }
    }
}

impl<'a, K, V> BalancingContext<'a, K, V> {
    pub(super) fn left_child_len(&self) -> usize
    /*@
    req [?f](*self |-> ?bc) &*&
        BalancingState::<K, V>(?t, ?alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, ?par, ?p_pidx, ?plen, bc.parent.idx, bc.left_child.node.as_ptr(), ?llen, bc.right_child.node.as_ptr(), ?rlen, ?children) &*&
        bc.left_child.height == bc.parent.node.height - 1;
    @*/
    /*@
    ens [f](*self |-> bc) &*&
        BalancingState::<K, V>(t, alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, par, p_pidx, plen, bc.parent.idx, bc.left_child.node.as_ptr(), llen, bc.right_child.node.as_ptr(), rlen, children) &*&
        result == llen;
    @*/
    {
        //@ open_points_to(self);
        //@ let lp = bc.left_child.node.as_ptr();
        //@ let ch = bc.left_child.height;
        //@ open BalancingState::<K, V>(t, alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, par, p_pidx, plen, bc.parent.idx, lp, llen, bc.right_child.node.as_ptr(), rlen, children);
        //@ open Subtree::<K, V>(t, alloc_id, lp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx, nth(bc.parent.idx, children));
        //@ open NodeMem::<K, V>(t, alloc_id, lp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx, llen, ?lk_mu, ?lv_mu, ?le_mu);
        /*@ {
        if ch == 0 {
            open LeafFields::<K, V>(lp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), ?lpidx_mu, llen, lk_mu, lv_mu);
        } else {
            open InternalFields::<K, V>(lp as *btree::node::InternalNode<K, V>, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), ?lpidx_mu, llen, lk_mu, lv_mu, le_mu);
            open LeafFields::<K, V>(lp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), lpidx_mu, llen, lk_mu, lv_mu);
        }
        } @*/
        //@ assert (*lp).parent_idx |-> ?lpidx_mu;
        //@ close_points_to(&(*self).left_child, f);
        //@ let l_ref = precreate_ref(&(*self).left_child);
        //@ init_ref_readonly(l_ref, 1/2);
        let res = self.left_child.len();
        //@ end_ref_readonly(l_ref);
        //@ open_points_to(&(*self).left_child);
        //@ open_points_to(&(*self).left_child);
        /*@ {
        if ch == 0 {
            close LeafFields::<K, V>(lp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), lpidx_mu, llen, lk_mu, lv_mu);
        } else {
            close LeafFields::<K, V>(lp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), lpidx_mu, llen, lk_mu, lv_mu);
            close InternalFields::<K, V>(lp as *btree::node::InternalNode<K, V>, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), lpidx_mu, llen, lk_mu, lv_mu, le_mu);
        }
        } @*/
        //@ close NodeMem::<K, V>(t, alloc_id, lp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx, llen, lk_mu, lv_mu, le_mu);
        //@ close Subtree::<K, V>(t, alloc_id, lp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx, nth(bc.parent.idx, children));
        //@ close BalancingState::<K, V>(t, alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, par, p_pidx, plen, bc.parent.idx, lp, llen, bc.right_child.node.as_ptr(), rlen, children);
        //@ close_points_to(self, f);
        res
    }

    pub(super) fn right_child_len(&self) -> usize
    /*@
    req [?f](*self |-> ?bc) &*&
        BalancingState::<K, V>(?t, ?alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, ?par, ?p_pidx, ?plen, bc.parent.idx, bc.left_child.node.as_ptr(), ?llen, bc.right_child.node.as_ptr(), ?rlen, ?children) &*&
        bc.right_child.height == bc.parent.node.height - 1;
    @*/
    /*@
    ens [f](*self |-> bc) &*&
        BalancingState::<K, V>(t, alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, par, p_pidx, plen, bc.parent.idx, bc.left_child.node.as_ptr(), llen, bc.right_child.node.as_ptr(), rlen, children) &*&
        result == rlen;
    @*/
    {
        //@ open_points_to(self);
        //@ let rp = bc.right_child.node.as_ptr();
        //@ let ch = bc.right_child.height;
        //@ open BalancingState::<K, V>(t, alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, par, p_pidx, plen, bc.parent.idx, bc.left_child.node.as_ptr(), llen, rp, rlen, children);
        //@ open Subtree::<K, V>(t, alloc_id, rp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx + 1, nth(bc.parent.idx + 1, children));
        //@ open NodeMem::<K, V>(t, alloc_id, rp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx + 1, rlen, ?rk_mu, ?rv_mu, ?re_mu);
        /*@ {
        if ch == 0 {
            open LeafFields::<K, V>(rp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), ?rpidx_mu, rlen, rk_mu, rv_mu);
        } else {
            open InternalFields::<K, V>(rp as *btree::node::InternalNode<K, V>, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), ?rpidx_mu, rlen, rk_mu, rv_mu, re_mu);
            open LeafFields::<K, V>(rp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), rpidx_mu, rlen, rk_mu, rv_mu);
        }
        } @*/
        //@ assert (*rp).parent_idx |-> ?rpidx_mu;
        //@ close_points_to(&(*self).right_child, f);
        //@ let r_ref = precreate_ref(&(*self).right_child);
        //@ init_ref_readonly(r_ref, 1/2);
        let res = self.right_child.len();
        //@ end_ref_readonly(r_ref);
        //@ open_points_to(&(*self).right_child);
        //@ open_points_to(&(*self).right_child);
        /*@ {
        if ch == 0 {
            close LeafFields::<K, V>(rp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), rpidx_mu, rlen, rk_mu, rv_mu);
        } else {
            close LeafFields::<K, V>(rp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), rpidx_mu, rlen, rk_mu, rv_mu);
            close InternalFields::<K, V>(rp as *btree::node::InternalNode<K, V>, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), rpidx_mu, rlen, rk_mu, rv_mu, re_mu);
        }
        } @*/
        //@ close NodeMem::<K, V>(t, alloc_id, rp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx + 1, rlen, rk_mu, rv_mu, re_mu);
        //@ close Subtree::<K, V>(t, alloc_id, rp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx + 1, nth(bc.parent.idx + 1, children));
        //@ close BalancingState::<K, V>(t, alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, par, p_pidx, plen, bc.parent.idx, bc.left_child.node.as_ptr(), llen, rp, rlen, children);
        //@ close_points_to(self, f);
        res
    }

    pub(super) fn into_left_child(self) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>
    /*@
    req true;
    @*/
    /*@
    ens result == self.left_child;
    @*/
    {
        self.left_child
    }

    pub(super) fn into_right_child(self) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>
    /*@
    req true;
    @*/
    /*@
    ens result == self.right_child;
    @*/
    {
        self.right_child
    }

    /// Returns whether merging is possible, i.e., whether there is enough room
    /// in a node to combine the central KV with both adjacent child nodes.
    pub(super) fn can_merge(&self) -> bool
    /*@
    req [?f](*self |-> ?bc) &*&
        BalancingState::<K, V>(?t, ?alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, ?par, ?p_pidx, ?plen, bc.parent.idx, bc.left_child.node.as_ptr(), ?llen, bc.right_child.node.as_ptr(), ?rlen, ?children) &*&
        bc.left_child.height == bc.parent.node.height - 1 &*&
        bc.right_child.height == bc.parent.node.height - 1;
    @*/
    /*@
    ens [f](*self |-> bc) &*&
        BalancingState::<K, V>(t, alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, par, p_pidx, plen, bc.parent.idx, bc.left_child.node.as_ptr(), llen, bc.right_child.node.as_ptr(), rlen, children) &*&
        result == (llen + 1 + rlen <= 11);
    @*/
    {
        //@ open_points_to(self);
        //@ let lp = bc.left_child.node.as_ptr();
        //@ let rp = bc.right_child.node.as_ptr();
        //@ let ch = bc.left_child.height;
        //@ open BalancingState::<K, V>(t, alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, par, p_pidx, plen, bc.parent.idx, lp, llen, rp, rlen, children);
        //@ open Subtree::<K, V>(t, alloc_id, lp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx, nth(bc.parent.idx, children));
        //@ open NodeMem::<K, V>(t, alloc_id, lp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx, llen, ?lk_mu, ?lv_mu, ?le_mu);
        //@ open Subtree::<K, V>(t, alloc_id, rp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx + 1, nth(bc.parent.idx + 1, children));
        //@ open NodeMem::<K, V>(t, alloc_id, rp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx + 1, rlen, ?rk_mu, ?rv_mu, ?re_mu);
        /*@ {
        if ch == 0 {
            open LeafFields::<K, V>(lp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), ?lpidx_mu, llen, lk_mu, lv_mu);
            open LeafFields::<K, V>(rp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), ?rpidx_mu, rlen, rk_mu, rv_mu);
        } else {
            open InternalFields::<K, V>(lp as *btree::node::InternalNode<K, V>, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), ?lpidx_mu, llen, lk_mu, lv_mu, le_mu);
            open LeafFields::<K, V>(lp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), lpidx_mu, llen, lk_mu, lv_mu);
            open InternalFields::<K, V>(rp as *btree::node::InternalNode<K, V>, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), ?rpidx_mu, rlen, rk_mu, rv_mu, re_mu);
            open LeafFields::<K, V>(rp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), rpidx_mu, rlen, rk_mu, rv_mu);
        }
        } @*/
        //@ assert (*lp).parent_idx |-> ?lpidx_mu;
        //@ assert (*rp).parent_idx |-> ?rpidx_mu;
        //@ let l_ref = precreate_ref(&(*self).left_child);
        //@ init_ref_readonly(l_ref, 1/2);
        let l1 = self.left_child.len() + 1;
        //@ end_ref_readonly(l_ref);
        //@ let r_ref = precreate_ref(&(*self).right_child);
        //@ init_ref_readonly(r_ref, 1/2);
        let r = self.right_child.len();
        //@ end_ref_readonly(r_ref);
        /*@ {
        if ch == 0 {
            close LeafFields::<K, V>(lp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), lpidx_mu, llen, lk_mu, lv_mu);
            close LeafFields::<K, V>(rp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), rpidx_mu, rlen, rk_mu, rv_mu);
        } else {
            close LeafFields::<K, V>(lp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), lpidx_mu, llen, lk_mu, lv_mu);
            close InternalFields::<K, V>(lp as *btree::node::InternalNode<K, V>, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), lpidx_mu, llen, lk_mu, lv_mu, le_mu);
            close LeafFields::<K, V>(rp, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), rpidx_mu, rlen, rk_mu, rv_mu);
            close InternalFields::<K, V>(rp as *btree::node::InternalNode<K, V>, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), rpidx_mu, rlen, rk_mu, rv_mu, re_mu);
        }
        } @*/
        //@ close NodeMem::<K, V>(t, alloc_id, lp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx, llen, lk_mu, lv_mu, le_mu);
        //@ close Subtree::<K, V>(t, alloc_id, lp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx, nth(bc.parent.idx, children));
        //@ close NodeMem::<K, V>(t, alloc_id, rp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx + 1, rlen, rk_mu, rv_mu, re_mu);
        //@ close Subtree::<K, V>(t, alloc_id, rp, ch, std::option::Option::Some(std::ptr::NonNull::new(bc.parent.node.node.as_ptr() as *btree::node::InternalNode<K, V>)), bc.parent.idx + 1, nth(bc.parent.idx + 1, children));
        //@ close BalancingState::<K, V>(t, alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, par, p_pidx, plen, bc.parent.idx, lp, llen, rp, rlen, children);
        //@ close_points_to(self, f);
        l1 + r <= CAPACITY
    }
}

impl<'a, K: 'a, V: 'a> BalancingContext<'a, K, V> {
    fn do_merge_nodes<'b, A: Allocator>(
        self,
        alloc: &'b A,
    ) -> (
        NodeRef<marker::Mut<'a>, K, V, marker::Internal>,
        NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
    )
    /*@
    req thread_token(?t) &*& std::alloc::Allocator::<&'b A>(t, alloc, ?alloc_id) &*&
        [?q_b]lifetime_token('b) &*& [_]frac_borrow('b, ref_initialized_::<A>(alloc)) &*&
        BalancingState::<K, V>(t, alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, ?par, ?p_pidx, ?plen, self.parent.idx, self.left_child.node.as_ptr(), ?llen, self.right_child.node.as_ptr(), ?rlen, ?children) &*&
        self.left_child.height == self.parent.node.height - 1 &*&
        self.right_child.height == self.parent.node.height - 1 &*&
        llen + 1 + rlen <= 11;
    @*/
    /*@
    ens thread_token(t) &*& std::alloc::Allocator::<&'b A>(t, alloc, alloc_id) &*&
        [q_b]lifetime_token('b) &*&
        [?q_tok]lifetime_token(alloc_id.lft) &*&
        result.0 == self.parent.node &*&
        result.1 == self.left_child &*&
        Subtree::<K, V>(t, alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, par, p_pidx, b_internal(self.parent.node.node.as_ptr(), plen - 1, ?new_children)) &*&
        length(new_children) == plen &*&
        btree_root(nth(self.parent.idx, new_children)) == self.left_child.node.as_ptr() &*&
        btree_len(nth(self.parent.idx, new_children)) == llen + 1 + rlen;
    @*/
    {
        //@ let pp = self.parent.node.node.as_ptr();
        //@ let pp_in = pp as *btree::node::InternalNode<K, V>;
        //@ let ph = self.parent.node.height;
        //@ let pidx = self.parent.idx;
        //@ let lp = self.left_child.node.as_ptr();
        //@ let rp = self.right_child.node.as_ptr();
        //@ let ch = ph - 1;
        //@ let par_nn = std::ptr::NonNull::new(pp_in);
        //@ let par_opt = std::option::Option::Some(par_nn);
        //@ open BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, llen, rp, rlen, children);
        //@ open_internal_node_mem::<K, V>(pp, ph, par, p_pidx, plen);
        //@ open InternalFields::<K, V>(pp_in, par, ?ppidx_mu, ?plen_u16, ?pk_mu, ?pv_mu, ?pe_mu);
        //@ open LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu, pv_mu);
        //@ open_node_leaf_part::<K, V>(lp, ch, par_opt, pidx, nth(pidx, children));
        //@ open LeafFields::<K, V>(lp, par_opt, ?lpidx_mu, llen as u16, ?lk_mu, ?lv_mu);
        //@ open_node_leaf_part::<K, V>(rp, ch, par_opt, pidx + 1, nth(pidx + 1, children));
        //@ open LeafFields::<K, V>(rp, par_opt, ?rpidx_mu, rlen as u16, ?rk_mu, ?rv_mu);

        let Handle { node: mut parent_node, idx: parent_idx, .. } = self.parent;
        //@ close_points_to(&parent_node);
        //@ let pn_ref = precreate_ref(&parent_node);
        //@ init_ref_readonly(pn_ref, 1/2);
        let old_parent_len = parent_node.len();
        //@ end_ref_readonly(pn_ref);
        let mut left_node = self.left_child;
        //@ close_points_to(&left_node);
        //@ let ln_ref = precreate_ref(&left_node);
        //@ init_ref_readonly(ln_ref, 1/2);
        let old_left_len = left_node.len();
        //@ end_ref_readonly(ln_ref);
        let mut right_node = self.right_child;
        //@ close_points_to(&right_node);
        //@ let rn_ref = precreate_ref(&right_node);
        //@ init_ref_readonly(rn_ref, 1/2);
        let right_len = right_node.len();
        //@ end_ref_readonly(rn_ref);
        let new_left_len = old_left_len + 1 + right_len;

        assert!(new_left_len <= CAPACITY); //~allow_dead_code

        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, old_left_len as u16, lk_mu, lv_mu);
            *left_node.len_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/() = new_left_len as u16;
            //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
            //@ close LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu, pv_mu);
            //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, rlen as u16, rk_mu, rv_mu);

            let p_keys = &mut *parent_node.key_area_mut/*@::<'a, K, V, marker::Internal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(..old_parent_len);
            //@ open LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu, pv_mu);
            //@ all_init_nth(pidx, take(plen, pk_mu));
            //@ nth_take(pidx, plen, pk_mu);
            let parent_key = unsafe { slice_remove_in_array({ p_keys }, parent_idx) };
            //@ assert array::<std::mem::MaybeUninit<K>>((&(*pp).keys) as *std::mem::MaybeUninit<K>, 11, ?pk_mu1);
            //@ own_after_slice_remove::<K>(t, pk_mu, pk_mu1, plen, pidx, parent_key);
            //@ close LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu1, pv_mu);

            let lk_slot = &mut *left_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, usize, std::mem::MaybeUninit<K>, 'a>@*/(old_left_len);
            //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
            //@ close exists::<pair<*std::mem::MaybeUninit<K>, usize>>(pair((&(*lp).keys) as *std::mem::MaybeUninit<K>, old_left_len));
            write_in_array({ lk_slot }, parent_key);
            //@ let lk_mu1 = append(take(old_left_len, lk_mu), cons(std::mem::MaybeUninit::new(parent_key), drop(old_left_len + 1, lk_mu)));
            //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu1, lv_mu);

            let src_k = &mut *right_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(..right_len);
            let dst_k = &mut *left_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::Range<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(old_left_len + 1..new_left_len);
            //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, rlen as u16, rk_mu, rv_mu);
            //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu1, lv_mu);
            //@ close exists::<pair<pair<*std::mem::MaybeUninit<K>, usize>, pair<*std::mem::MaybeUninit<K>, usize>>>(pair(pair((&(*rp).keys) as *std::mem::MaybeUninit<K>, 0), pair((&(*lp).keys) as *std::mem::MaybeUninit<K>, old_left_len + 1)));
            move_to_slice_in_arrays({ src_k }, { dst_k });
            //@ assert array::<std::mem::MaybeUninit<K>>((&(*lp).keys) as *std::mem::MaybeUninit<K>, 11, ?lk_mu2);
            //@ own_after_append_one_and_slice::<K>(t, lk_mu, rk_mu, lk_mu2, old_left_len, right_len, parent_key);
            //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, rlen as u16, rk_mu, rv_mu);
            //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu);

            let p_vals = &mut *parent_node.val_area_mut/*@::<'a, K, V, marker::Internal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(..old_parent_len);
            //@ open LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu1, pv_mu);
            //@ all_init_nth(pidx, take(plen, pv_mu));
            //@ nth_take(pidx, plen, pv_mu);
            let parent_val = unsafe { slice_remove_in_array({ p_vals }, parent_idx) };
            //@ assert array::<std::mem::MaybeUninit<V>>((&(*pp).vals) as *std::mem::MaybeUninit<V>, 11, ?pv_mu1);
            //@ own_after_slice_remove::<V>(t, pv_mu, pv_mu1, plen, pidx, parent_val);
            //@ close LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu1, pv_mu1);

            let lv_slot = &mut *left_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, usize, std::mem::MaybeUninit<V>, 'a>@*/(old_left_len);
            //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu);
            //@ close exists::<pair<*std::mem::MaybeUninit<V>, usize>>(pair((&(*lp).vals) as *std::mem::MaybeUninit<V>, old_left_len));
            write_in_array({ lv_slot }, parent_val);
            //@ let lv_mu1 = append(take(old_left_len, lv_mu), cons(std::mem::MaybeUninit::new(parent_val), drop(old_left_len + 1, lv_mu)));
            //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu1);

            let src_v = &mut *right_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(..right_len);
            let dst_v = &mut *left_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::Range<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(old_left_len + 1..new_left_len);
            //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, rlen as u16, rk_mu, rv_mu);
            //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu1);
            //@ close exists::<pair<pair<*std::mem::MaybeUninit<V>, usize>, pair<*std::mem::MaybeUninit<V>, usize>>>(pair(pair((&(*rp).vals) as *std::mem::MaybeUninit<V>, 0), pair((&(*lp).vals) as *std::mem::MaybeUninit<V>, old_left_len + 1)));
            move_to_slice_in_arrays({ src_v }, { dst_v });
            //@ assert array::<std::mem::MaybeUninit<V>>((&(*lp).vals) as *std::mem::MaybeUninit<V>, 11, ?lv_mu2);
            //@ own_after_append_one_and_slice::<V>(t, lv_mu, rv_mu, lv_mu2, old_left_len, right_len, parent_val);
            //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, rlen as u16, rk_mu, rv_mu);
            //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2);

            //@ close InternalFields::<K, V>(pp_in, par, ppidx_mu, plen_u16, pk_mu1, pv_mu1, pe_mu);
            let p_edges = &mut *parent_node.edge_area_mut/*@::<'a, K, V, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(..old_parent_len + 1);
            //@ open InternalFields::<K, V>(pp_in, par, ppidx_mu, plen_u16, pk_mu1, pv_mu1, pe_mu);
            //@ all_init_nth(pidx + 1, take(plen + 1, pe_mu));
            //@ nth_take(pidx + 1, plen + 1, pe_mu);
            slice_remove_in_array({ p_edges }, parent_idx + 1);
            //@ assert array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*pp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, ?pe_mu1);
            //@ all_init_slice_remove::<std::ptr::NonNull<btree::node::LeafNode<K, V>>>(pe_mu, pe_mu1, plen + 1, pidx + 1);
            //@ mu_vals_length(take(plen + 1, pe_mu));
            //@ drop_append(pidx + 1, take(pidx + 1, mu_vals(take(plen + 1, pe_mu))), drop(pidx + 2, mu_vals(take(plen + 1, pe_mu))));
            //@ subtrees_to_unlinked::<K, V>(drop(pidx + 2, mu_vals(take(plen + 1, pe_mu))), drop(pidx + 2, children));
            //@ open LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu1, pv_mu1);
            parent_node.correct_childrens_parent_links_range/*@::<'a, K, V, 'a>@*/(parent_idx + 1..old_parent_len);
            //@ close LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu1, pv_mu1);
            *parent_node.len_mut/*@::<'a, K, V, marker::Internal, 'a>@*/() -= 1;
            //@ close LeafFields::<K, V>(pp, par, ppidx_mu, (plen - 1) as u16, pk_mu1, pv_mu1);

            //@ open_points_to(&parent_node);
            if parent_node.height > 1 {
                //@ open NodeTail::<K, V>(t, alloc_id, lp, ch, par_opt, lpidx_mu, pidx, llen, nth(pidx, children));
                //@ open NodeTail::<K, V>(t, alloc_id, rp, ch, par_opt, rpidx_mu, pidx + 1, rlen, nth(pidx + 1, children));
                //@ let lp_in = lp as *btree::node::InternalNode<K, V>;
                //@ let rp_in = rp as *btree::node::InternalNode<K, V>;
                //@ assert (*(lp_in)).edges[..12] |-> ?le_mu;
                //@ assert (*(rp_in)).edges[..12] |-> ?re_mu;
                //@ assert Subtrees::<K, V>(t, alloc_id, mu_vals(take(llen + 1, le_mu)), ch - 1, std::option::Option::Some(std::ptr::NonNull::new(lp_in)), 0, ?lchildren);
                //@ assert Subtrees::<K, V>(t, alloc_id, mu_vals(take(rlen + 1, re_mu)), ch - 1, std::option::Option::Some(std::ptr::NonNull::new(rp_in)), 0, ?rchildren);
                // SAFETY: the height of the nodes being merged is one below the height
                // of the node of this edge, thus above zero, so they are internal.
                let mut left_node_in = left_node.reborrow_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/().cast_to_internal_unchecked/*@::<'a, K, V>@*/();
                //@ open_points_to(&right_node);
                let mut right_node_in = right_node.cast_to_internal_unchecked/*@::<'a, K, V>@*/();
                //@ close InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, rlen as u16, rk_mu, rv_mu, re_mu);
                //@ close_points_to(&right_node_in);
                let src_e = &mut *right_node_in.edge_area_mut/*@::<'a, K, V, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(..right_len + 1);
                //@ close InternalFields::<K, V>(lp_in, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2, le_mu);
                //@ close_points_to(&left_node_in);
                let dst_e = &mut *left_node_in.edge_area_mut/*@::<'a, K, V, std::ops::Range<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(old_left_len + 1..new_left_len + 1);
                //@ open InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, rlen as u16, rk_mu, rv_mu, re_mu);
                //@ open InternalFields::<K, V>(lp_in, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2, le_mu);
                //@ close exists::<pair<pair<*std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, usize>, pair<*std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, usize>>>(pair(pair((&(*rp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 0), pair((&(*lp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, llen + 1)));
                move_to_slice_in_arrays({ src_e }, { dst_e });
                //@ assert array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*lp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, ?le_mu1);
                //@ let le_pref = append(take(llen + 1, le_mu), take(rlen + 1, re_mu));
                //@ append_assoc(take(llen + 1, le_mu), take(rlen + 1, re_mu), drop(new_left_len + 1, le_mu));
                //@ take_append_l(new_left_len + 1, le_pref, drop(new_left_len + 1, le_mu));
                //@ all_init_append(take(llen + 1, le_mu), take(rlen + 1, re_mu));
                //@ mu_vals_length(take(llen + 1, le_mu));
                //@ drop_append(llen + 1, mu_vals(take(llen + 1, le_mu)), mu_vals(take(rlen + 1, re_mu)));
                //@ subtrees_to_unlinked::<K, V>(mu_vals(take(rlen + 1, re_mu)), rchildren);
                //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2);
                left_node_in.correct_childrens_parent_links_range/*@::<'a, K, V, 'a>@*/(old_left_len + 1..new_left_len + 1);
                //@ subtrees_join::<K, V>(mu_vals(take(llen + 1, le_mu)), lchildren, mu_vals(take(rlen + 1, re_mu)), rchildren);
                //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2);
                //@ close InternalFields::<K, V>(lp_in, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2, le_mu1);
                //@ close NodeMem::<K, V>(t, alloc_id, lp, ch, par_opt, pidx, new_left_len, lk_mu2, lv_mu2, le_mu1);
                //@ let new_ls = b_internal(lp, new_left_len, append(lchildren, rchildren));
                //@ close Subtree::<K, V>(t, alloc_id, lp, ch, par_opt, pidx, new_ls);
                //@ open_points_to(&left_node_in);
                //@ open_points_to(&right_node_in);

                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, rlen as u16, rk_mu, rv_mu);
                //@ std::ptr::NonNull_Sized_as_ptr(right_node_in.node);
                //@ close_points_to(rp_in);
                //@ close_points_to_at_lft::<btree::node::InternalNode<K, V>>(rp_in);
                //@ open points_to_at_lft::<btree::node::InternalNode<K, V>>(alloc_id.lft, rp_in, _);
                //@ to_u8s__at_lft::<btree::node::InternalNode<K, V>>(rp_in);
                A::deallocate/*@::<A, 'b>@*/(alloc, right_node_in.node.cast(), Layout::new::<InternalNode<K, V>>());

                //@ let old_edges = mu_vals(take(plen + 1, pe_mu));
                //@ let new_edges = mu_vals(take(plen, pe_mu1));
                //@ take_plus_one(pidx, old_edges);
                //@ take_append_l(pidx, take(pidx, old_edges), cons(nth(pidx, old_edges), nil));
                //@ take_append_l(pidx + 1, take(pidx + 1, old_edges), drop(pidx + 2, old_edges));
                //@ take_take(pidx, pidx + 1, new_edges);
                //@ drop_append_l(pidx, take(pidx, old_edges), cons(nth(pidx, old_edges), drop(pidx + 2, old_edges)));
                //@ append_assoc(take(pidx, old_edges), cons(nth(pidx, old_edges), nil), drop(pidx + 2, old_edges));
                //@ let new_children = append(take(pidx, children), cons(new_ls, drop(pidx + 2, children)));
                //@ take_append_l(pidx, take(pidx, children), cons(new_ls, drop(pidx + 2, children)));
                //@ drop_append(pidx, take(pidx, children), cons(new_ls, drop(pidx + 2, children)));
                //@ nth_append_r(take(pidx, children), cons(new_ls, drop(pidx + 2, children)), 0);
                //@ close Subtrees::<K, V>(t, alloc_id, cons(nth(pidx, old_edges), drop(pidx + 2, old_edges)), ch, par_opt, pidx, cons(new_ls, drop(pidx + 2, children)));
                //@ subtrees_join::<K, V>(take(pidx, old_edges), take(pidx, children), cons(nth(pidx, old_edges), drop(pidx + 2, old_edges)), cons(new_ls, drop(pidx + 2, children)));
                //@ close InternalFields::<K, V>(pp_in, par, ppidx_mu, (plen - 1) as u16, pk_mu1, pv_mu1, pe_mu1);
                //@ close_internal_node_mem::<K, V>(t, pp, ph, par, ppidx_mu, p_pidx, plen - 1, pk_mu1, pv_mu1, pe_mu1);
                //@ close Subtree::<K, V>(t, alloc_id, pp, ph, par, p_pidx, b_internal(pp, plen - 1, new_children));
            } else {
                //@ open NodeTail::<K, V>(t, alloc_id, lp, 0, par_opt, lpidx_mu, pidx, llen, nth(pidx, children));
                //@ open NodeTail::<K, V>(t, alloc_id, rp, 0, par_opt, rpidx_mu, pidx + 1, rlen, nth(pidx + 1, children));
                //@ close NodeMem::<K, V>(t, alloc_id, lp, 0, par_opt, pidx, new_left_len, lk_mu2, lv_mu2, []);
                //@ let new_ls = b_leaf(lp, new_left_len);
                //@ close Subtree::<K, V>(t, alloc_id, lp, 0, par_opt, pidx, new_ls);

                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, rlen as u16, rk_mu, rv_mu);
                //@ open_points_to(&right_node);
                //@ std::ptr::NonNull_Sized_as_ptr(right_node.node);
                //@ close_points_to(rp);
                //@ close_points_to_at_lft::<btree::node::LeafNode<K, V>>(rp);
                //@ open points_to_at_lft::<btree::node::LeafNode<K, V>>(alloc_id.lft, rp, _);
                //@ to_u8s__at_lft::<btree::node::LeafNode<K, V>>(rp);
                A::deallocate/*@::<A, 'b>@*/(alloc, right_node.node.cast(), Layout::new::<LeafNode<K, V>>());

                //@ let old_edges = mu_vals(take(plen + 1, pe_mu));
                //@ let new_edges = mu_vals(take(plen, pe_mu1));
                //@ take_plus_one(pidx, old_edges);
                //@ take_append_l(pidx, take(pidx, old_edges), cons(nth(pidx, old_edges), nil));
                //@ take_append_l(pidx + 1, take(pidx + 1, old_edges), drop(pidx + 2, old_edges));
                //@ take_take(pidx, pidx + 1, new_edges);
                //@ drop_append_l(pidx, take(pidx, old_edges), cons(nth(pidx, old_edges), drop(pidx + 2, old_edges)));
                //@ append_assoc(take(pidx, old_edges), cons(nth(pidx, old_edges), nil), drop(pidx + 2, old_edges));
                //@ let new_children = append(take(pidx, children), cons(new_ls, drop(pidx + 2, children)));
                //@ take_append_l(pidx, take(pidx, children), cons(new_ls, drop(pidx + 2, children)));
                //@ drop_append(pidx, take(pidx, children), cons(new_ls, drop(pidx + 2, children)));
                //@ nth_append_r(take(pidx, children), cons(new_ls, drop(pidx + 2, children)), 0);
                //@ close Subtrees::<K, V>(t, alloc_id, cons(nth(pidx, old_edges), drop(pidx + 2, old_edges)), 0, par_opt, pidx, cons(new_ls, drop(pidx + 2, children)));
                //@ subtrees_join::<K, V>(take(pidx, old_edges), take(pidx, children), cons(nth(pidx, old_edges), drop(pidx + 2, old_edges)), cons(new_ls, drop(pidx + 2, children)));
                //@ close InternalFields::<K, V>(pp_in, par, ppidx_mu, (plen - 1) as u16, pk_mu1, pv_mu1, pe_mu1);
                //@ close_internal_node_mem::<K, V>(t, pp, ph, par, ppidx_mu, p_pidx, plen - 1, pk_mu1, pv_mu1, pe_mu1);
                //@ close Subtree::<K, V>(t, alloc_id, pp, ph, par, p_pidx, b_internal(pp, plen - 1, new_children));
            }
        }
        //@ open_points_to(&left_node);
        let res = (parent_node, left_node);
        //@ close_points_to(&parent_node.node);
        //@ close_points_to(&left_node.node);
        res
    }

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
        f: F,
        alloc: A,
    ) -> R
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        BalancingState::<K, V>(t, alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, ?par, ?p_pidx, ?plen, self.parent.idx, self.left_child.node.as_ptr(), ?llen, self.right_child.node.as_ptr(), ?rlen, ?children) &*&
        self.left_child.height == self.parent.node.height - 1 &*&
        self.right_child.height == self.parent.node.height - 1 &*&
        llen + 1 + rlen <= 11 &*&
        <F>.own(t, f);
    @*/
    /*@
    ens thread_token(t) &*& [?q_tok]lifetime_token(alloc_id.lft) &*&
        Subtree::<K, V>(t, alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, par, p_pidx, b_internal(self.parent.node.node.as_ptr(), plen - 1, ?new_children)) &*&
        length(new_children) == plen &*&
        btree_root(nth(self.parent.idx, new_children)) == self.left_child.node.as_ptr() &*&
        btree_len(nth(self.parent.idx, new_children)) == llen + 1 + rlen &*&
        <R>.own(t, result);
    @*/
    {
        //@ let a_lft = begin_lifetime();
        //@ let a_ref = precreate_ref(&alloc);
        let parent_node;
        let left_node;
        {
            //@ let_lft 'b = a_lft;
            //@ std::alloc::init_ref_Allocator_at_lifetime_frac::<'b, A>(a_ref);
            let alloc_ref = &alloc;
            //@ close ref_initialized_::<A>(a_ref)();
            //@ borrow(a_lft, ref_initialized_::<A>(a_ref));
            //@ full_borrow_into_frac(a_lft, ref_initialized_::<A>(a_ref));
            let (p, l) = self.do_merge_nodes/*@::<'a, K, V, A, 'b>@*/(alloc_ref);
            parent_node = p;
            left_node = l;
            //@ leak std::alloc::Allocator::<&'b A>(t, a_ref, alloc_id);
        }
        //@ end_lifetime(a_lft);
        //@ borrow_end(a_lft, ref_initialized_::<A>(a_ref));
        //@ open ref_initialized_::<A>(a_ref)();
        //@ std::alloc::end_ref_Allocator_at_lifetime_frac::<A>();
        //@ std::alloc::Allocator_to_own(alloc);
        //@ close <btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>>.own(t, parent_node);
        //@ close <btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::LeafOrInternal>>.own(t, left_node);
        //@ std::close_tuple_2_own::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>, btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::LeafOrInternal>>(t, std_tuple_2_::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::Internal>, btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::LeafOrInternal>> { 0: parent_node, 1: left_node });
        f(parent_node, left_node)
    }

    /// Merges the parent's key-value pair and both adjacent child nodes into
    /// the left child node and returns the shrunk parent node.
    ///
    /// Panics unless we `.can_merge()`.
    pub(super) fn merge_tracking_parent<A: AllocatorClone>(
        self,
        alloc: A,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::Internal>
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        BalancingState::<K, V>(t, alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, ?par, ?p_pidx, ?plen, self.parent.idx, self.left_child.node.as_ptr(), ?llen, self.right_child.node.as_ptr(), ?rlen, ?children) &*&
        self.left_child.height == self.parent.node.height - 1 &*&
        self.right_child.height == self.parent.node.height - 1 &*&
        llen + 1 + rlen <= 11;
    @*/
    /*@
    ens thread_token(t) &*& [?q_tok]lifetime_token(alloc_id.lft) &*&
        result == self.parent.node &*&
        Subtree::<K, V>(t, alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, par, p_pidx, b_internal(self.parent.node.node.as_ptr(), plen - 1, ?new_children)) &*&
        length(new_children) == plen;
    @*/
    {
        //@ let a_lft = begin_lifetime();
        //@ let a_ref = precreate_ref(&alloc);
        let parent;
        {
            //@ let_lft 'b = a_lft;
            //@ std::alloc::init_ref_Allocator_at_lifetime_frac::<'b, A>(a_ref);
            let alloc_ref = &alloc;
            //@ close ref_initialized_::<A>(a_ref)();
            //@ borrow(a_lft, ref_initialized_::<A>(a_ref));
            //@ full_borrow_into_frac(a_lft, ref_initialized_::<A>(a_ref));
            let (p, _child) = self.do_merge_nodes/*@::<'a, K, V, A, 'b>@*/(alloc_ref);
            parent = p;
            //@ leak std::alloc::Allocator::<&'b A>(t, a_ref, alloc_id);
        }
        //@ end_lifetime(a_lft);
        //@ borrow_end(a_lft, ref_initialized_::<A>(a_ref));
        //@ open ref_initialized_::<A>(a_ref)();
        //@ std::alloc::end_ref_Allocator_at_lifetime_frac::<A>();
        //@ std::alloc::Allocator_to_own(alloc);
        parent
    }

    /// Merges the parent's key-value pair and both adjacent child nodes into
    /// the left child node and returns that child node.
    ///
    /// Panics unless we `.can_merge()`.
    pub(super) fn merge_tracking_child<A: AllocatorClone>(
        self,
        alloc: A,
    ) -> NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        BalancingState::<K, V>(t, alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, ?par, ?p_pidx, ?plen, self.parent.idx, self.left_child.node.as_ptr(), ?llen, self.right_child.node.as_ptr(), ?rlen, ?children) &*&
        self.left_child.height == self.parent.node.height - 1 &*&
        self.right_child.height == self.parent.node.height - 1 &*&
        llen + 1 + rlen <= 11;
    @*/
    /*@
    ens thread_token(t) &*& [?q_tok]lifetime_token(alloc_id.lft) &*&
        result == self.left_child &*&
        Subtree::<K, V>(t, alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, par, p_pidx, b_internal(self.parent.node.node.as_ptr(), plen - 1, ?new_children)) &*&
        length(new_children) == plen &*&
        btree_root(nth(self.parent.idx, new_children)) == self.left_child.node.as_ptr() &*&
        btree_len(nth(self.parent.idx, new_children)) == llen + 1 + rlen;
    @*/
    {
        //@ let a_lft = begin_lifetime();
        //@ let a_ref = precreate_ref(&alloc);
        let child;
        {
            //@ let_lft 'b = a_lft;
            //@ std::alloc::init_ref_Allocator_at_lifetime_frac::<'b, A>(a_ref);
            let alloc_ref = &alloc;
            //@ close ref_initialized_::<A>(a_ref)();
            //@ borrow(a_lft, ref_initialized_::<A>(a_ref));
            //@ full_borrow_into_frac(a_lft, ref_initialized_::<A>(a_ref));
            let (_parent, c) = self.do_merge_nodes/*@::<'a, K, V, A, 'b>@*/(alloc_ref);
            child = c;
            //@ leak std::alloc::Allocator::<&'b A>(t, a_ref, alloc_id);
        }
        //@ end_lifetime(a_lft);
        //@ borrow_end(a_lft, ref_initialized_::<A>(a_ref));
        //@ open ref_initialized_::<A>(a_ref)();
        //@ std::alloc::end_ref_Allocator_at_lifetime_frac::<A>();
        //@ std::alloc::Allocator_to_own(alloc);
        child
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
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge>
    /*@
    req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*&
        BalancingState::<K, V>(t, alloc_id, ?pp, ?ph, ?par, ?p_pidx, ?plen, ?pidx, ?lp, ?llen, ?rp, ?rlen, ?children) &*&
        pp == self.parent.node.node.as_ptr() &*& ph == self.parent.node.height &*& pidx == self.parent.idx &*&
        lp == self.left_child.node.as_ptr() &*& rp == self.right_child.node.as_ptr() &*&
        self.left_child.height == ph - 1 &*&
        self.right_child.height == ph - 1 &*&
        llen + 1 + rlen <= 11 &*&
        match track_edge_idx {
            LeftOrRight::Left(idx) => 0 <= idx &*& idx <= llen,
            LeftOrRight::Right(idx) => 0 <= idx &*& idx <= rlen
        };
    @*/
    /*@
    ens thread_token(t) &*& [?q_tok]lifetime_token(alloc_id.lft) &*&
        result.node == self.left_child &*&
        Subtree::<K, V>(t, alloc_id, pp, ph, par, p_pidx, b_internal(pp, plen - 1, ?new_children)) &*&
        length(new_children) == plen &*&
        match track_edge_idx {
            LeftOrRight::Left(idx) => result.idx == idx,
            LeftOrRight::Right(idx) => result.idx == llen + 1 + idx
        };
    @*/
    {
        //@ let ch = ph - 1;
        //@ let par_opt = std::option::Option::Some(std::ptr::NonNull::new(pp as *btree::node::InternalNode<K, V>));
        //@ open BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, llen, rp, rlen, children);
        //@ open_node_leaf_part::<K, V>(lp, ch, par_opt, pidx, nth(pidx, children));
        //@ open LeafFields::<K, V>(lp, par_opt, ?lpidx_mu, llen as u16, ?lk_mu, ?lv_mu);
        //@ open_node_leaf_part::<K, V>(rp, ch, par_opt, pidx + 1, nth(pidx + 1, children));
        //@ open LeafFields::<K, V>(rp, par_opt, ?rpidx_mu, rlen as u16, ?rk_mu, ?rv_mu);
        //@ open [1/2]btree::node::BalancingContext_left_child::<'a, K, V>(&self, _);
        //@ open_points_to(&self.left_child);
        //@ close_points_to(&self.left_child, 1/2);
        //@ points_to_limits::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::LeafOrInternal>>(&self.left_child);
        let old_left_len = self.left_child.len();
        //@ open_points_to(&self.left_child);
        //@ open [1/2]btree::node::BalancingContext_right_child::<'a, K, V>(&self, _);
        //@ open_points_to(&self.right_child);
        //@ close_points_to(&self.right_child, 1/2);
        //@ points_to_limits::<btree::node::NodeRef<btree::node::marker::Mut<'a>, K, V, btree::node::marker::LeafOrInternal>>(&self.right_child);
        let right_len = self.right_child.len();
        //@ open_points_to(&self.right_child);
        //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, llen as u16, lk_mu, lv_mu);
        //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, rlen as u16, rk_mu, rv_mu);
        //@ open NodeTail::<K, V>(t, alloc_id, lp, ch, par_opt, lpidx_mu, pidx, llen, nth(pidx, children));
        //@ open NodeTail::<K, V>(t, alloc_id, rp, ch, par_opt, rpidx_mu, pidx + 1, rlen, nth(pidx + 1, children));
        /*@ {
        if ch == 0 {
            close NodeMem::<K, V>(t, alloc_id, lp, 0, par_opt, pidx, llen, lk_mu, lv_mu, []);
            close Subtree::<K, V>(t, alloc_id, lp, 0, par_opt, pidx, nth(pidx, children));
            close NodeMem::<K, V>(t, alloc_id, rp, 0, par_opt, pidx + 1, rlen, rk_mu, rv_mu, []);
            close Subtree::<K, V>(t, alloc_id, rp, 0, par_opt, pidx + 1, nth(pidx + 1, children));
        } else {
            assert (*(lp as *btree::node::InternalNode<K, V>)).edges[..12] |-> ?le_mu;
            assert (*(rp as *btree::node::InternalNode<K, V>)).edges[..12] |-> ?re_mu;
            close InternalFields::<K, V>(lp as *btree::node::InternalNode<K, V>, par_opt, lpidx_mu, llen as u16, lk_mu, lv_mu, le_mu);
            close NodeMem::<K, V>(t, alloc_id, lp, ch, par_opt, pidx, llen, lk_mu, lv_mu, le_mu);
            close Subtree::<K, V>(t, alloc_id, lp, ch, par_opt, pidx, nth(pidx, children));
            close InternalFields::<K, V>(rp as *btree::node::InternalNode<K, V>, par_opt, rpidx_mu, rlen as u16, rk_mu, rv_mu, re_mu);
            close NodeMem::<K, V>(t, alloc_id, rp, ch, par_opt, pidx + 1, rlen, rk_mu, rv_mu, re_mu);
            close Subtree::<K, V>(t, alloc_id, rp, ch, par_opt, pidx + 1, nth(pidx + 1, children));
        }
        } @*/
        //@ close BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, llen, rp, rlen, children);
        assert!(match track_edge_idx { LeftOrRight::Left(idx) => idx <= old_left_len, LeftOrRight::Right(idx) => idx <= right_len }); //~allow_dead_code
        //@ open [1/2]btree::node::BalancingContext_parent::<'a, K, V>(&self, _);
        //@ open_points_to(&self.parent);
        //@ open_points_to(&self.parent.node);
        let child = self.merge_tracking_child/*@::<'a, K, V, A>@*/(alloc);
        //@ close_points_to(&self, 1/2);
        let new_idx = match track_edge_idx {
            LeftOrRight::Left(idx) => idx,
            LeftOrRight::Right(idx) => old_left_len + 1 + idx,
        };
        //@ assert Subtree::<K, V>(t, alloc_id, pp, ph, par, p_pidx, b_internal(pp, plen - 1, ?new_children));
        //@ open_child_len::<K, V>(pp, ph, par, p_pidx, plen - 1, new_children, pidx);
        // ignore-tidy-undocumented-unsafe
        let res = unsafe { Handle::new_edge(child, new_idx) };
        //@ close_child_len::<K, V>(pp, ph, par, p_pidx, plen - 1, new_children, pidx, lp, (llen + 1 + rlen) as u16);
        res
    }

    /// Removes a key-value pair from the left child and places it in the key-value storage
    /// of the parent, while pushing the old parent key-value pair into the right child.
    /// Returns a handle to the edge in the right child corresponding to where the original
    /// edge specified by `track_right_edge_idx` ended up.
    pub(super) fn steal_left(
        mut self,
        track_right_edge_idx: usize,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge>
    /*@
    req BalancingState::<K, V>(?t, ?alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, ?par, ?p_pidx, ?plen, self.parent.idx, self.left_child.node.as_ptr(), ?llen, self.right_child.node.as_ptr(), ?rlen, ?children) &*&
        self.left_child.height == self.parent.node.height - 1 &*&
        self.right_child.height == self.parent.node.height - 1 &*&
        1 <= llen &*& rlen + 1 <= 11 &*&
        0 <= track_right_edge_idx &*& track_right_edge_idx <= rlen;
    @*/
    /*@
    ens result.node == self.right_child &*&
        result.idx == 1 + track_right_edge_idx &*&
        BalancingState::<K, V>(t, alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, par, p_pidx, plen, self.parent.idx, self.left_child.node.as_ptr(), llen - 1, self.right_child.node.as_ptr(), rlen + 1, ?new_children);
    @*/
    {
        //@ assert BalancingState::<K, V>(t, alloc_id, ?pp, ?ph, par, p_pidx, plen, ?pidx, ?lp, llen, ?rp, rlen, children);
        //@ let ch = ph - 1;
        //@ let par_opt = std::option::Option::Some(std::ptr::NonNull::new(pp as *btree::node::InternalNode<K, V>));
        //@ open btree::node::BalancingContext_parent::<'a, K, V>(&self, _);
        //@ open_points_to(&self.parent);
        //@ open_points_to(&self.parent.node);
        //@ open btree::node::BalancingContext_left_child::<'a, K, V>(&self, _);
        //@ open_points_to(&self.left_child);
        //@ open btree::node::BalancingContext_right_child::<'a, K, V>(&self, _);
        //@ open_points_to(&self.right_child);
        //@ close_points_to(&self);
        self.bulk_steal_left/*@::<'a, K, V, 'a>@*/(1);
        //@ open_points_to(&self);
        //@ assert BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, llen - 1, rp, rlen + 1, ?new_children);
        //@ open BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, llen - 1, rp, rlen + 1, new_children);
        //@ open_node_leaf_part::<K, V>(rp, ch, par_opt, pidx + 1, nth(pidx + 1, new_children));
        //@ open LeafFields::<K, V>(rp, par_opt, ?rpidx_mu, (rlen + 1) as u16, ?rk_mu, ?rv_mu);
        // ignore-tidy-undocumented-unsafe
        let res = unsafe { Handle::new_edge(self.right_child, 1 + track_right_edge_idx) };
        //@ close_points_to(&self.parent.node);
        //@ close_points_to(&self.parent);
        //@ close_points_to(&self.left_child);
        //@ close_points_to(&self.right_child.node);
        //@ close_points_to(&self.right_child);
        //@ close btree::node::BalancingContext_parent::<'a, K, V>(&self, _);
        //@ close btree::node::BalancingContext_left_child::<'a, K, V>(&self, _);
        //@ close btree::node::BalancingContext_right_child::<'a, K, V>(&self, _);
        //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, (rlen + 1) as u16, rk_mu, rv_mu);
        //@ open NodeTail::<K, V>(t, alloc_id, rp, ch, par_opt, rpidx_mu, pidx + 1, rlen + 1, nth(pidx + 1, new_children));
        /*@ {
        if ch == 0 {
            close NodeMem::<K, V>(t, alloc_id, rp, 0, par_opt, pidx + 1, rlen + 1, rk_mu, rv_mu, []);
            close Subtree::<K, V>(t, alloc_id, rp, 0, par_opt, pidx + 1, nth(pidx + 1, new_children));
        } else {
            assert (*(rp as *btree::node::InternalNode<K, V>)).edges[..12] |-> ?re_mu;
            close InternalFields::<K, V>(rp as *btree::node::InternalNode<K, V>, par_opt, rpidx_mu, (rlen + 1) as u16, rk_mu, rv_mu, re_mu);
            close NodeMem::<K, V>(t, alloc_id, rp, ch, par_opt, pidx + 1, rlen + 1, rk_mu, rv_mu, re_mu);
            close Subtree::<K, V>(t, alloc_id, rp, ch, par_opt, pidx + 1, nth(pidx + 1, new_children));
        }
        } @*/
        //@ close BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, llen - 1, rp, rlen + 1, new_children);
        res
    }

    /// Removes a key-value pair from the right child and places it in the key-value storage
    /// of the parent, while pushing the old parent key-value pair onto the left child.
    /// Returns a handle to the edge in the left child specified by `track_left_edge_idx`,
    /// which didn't move.
    pub(super) fn steal_right(
        mut self,
        track_left_edge_idx: usize,
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge>
    /*@
    req BalancingState::<K, V>(?t, ?alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, ?par, ?p_pidx, ?plen, self.parent.idx, self.left_child.node.as_ptr(), ?llen, self.right_child.node.as_ptr(), ?rlen, ?children) &*&
        self.left_child.height == self.parent.node.height - 1 &*&
        self.right_child.height == self.parent.node.height - 1 &*&
        1 <= rlen &*& llen + 1 <= 11 &*&
        0 <= track_left_edge_idx &*& track_left_edge_idx <= llen;
    @*/
    /*@
    ens result.node == self.left_child &*&
        result.idx == track_left_edge_idx &*&
        BalancingState::<K, V>(t, alloc_id, self.parent.node.node.as_ptr(), self.parent.node.height, par, p_pidx, plen, self.parent.idx, self.left_child.node.as_ptr(), llen + 1, self.right_child.node.as_ptr(), rlen - 1, ?new_children);
    @*/
    {
        //@ assert BalancingState::<K, V>(t, alloc_id, ?pp, ?ph, par, p_pidx, plen, ?pidx, ?lp, llen, ?rp, rlen, children);
        //@ let ch = ph - 1;
        //@ let par_opt = std::option::Option::Some(std::ptr::NonNull::new(pp as *btree::node::InternalNode<K, V>));
        //@ open btree::node::BalancingContext_parent::<'a, K, V>(&self, _);
        //@ open_points_to(&self.parent);
        //@ open_points_to(&self.parent.node);
        //@ open btree::node::BalancingContext_left_child::<'a, K, V>(&self, _);
        //@ open_points_to(&self.left_child);
        //@ open btree::node::BalancingContext_right_child::<'a, K, V>(&self, _);
        //@ open_points_to(&self.right_child);
        //@ close_points_to(&self);
        self.bulk_steal_right/*@::<'a, K, V, 'a>@*/(1);
        //@ open_points_to(&self);
        //@ assert BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, llen + 1, rp, rlen - 1, ?new_children);
        //@ open BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, llen + 1, rp, rlen - 1, new_children);
        //@ open_node_leaf_part::<K, V>(lp, ch, par_opt, pidx, nth(pidx, new_children));
        //@ open LeafFields::<K, V>(lp, par_opt, ?lpidx_mu, (llen + 1) as u16, ?lk_mu, ?lv_mu);
        // ignore-tidy-undocumented-unsafe
        let res = unsafe { Handle::new_edge(self.left_child, track_left_edge_idx) };
        //@ close_points_to(&self.parent.node);
        //@ close_points_to(&self.parent);
        //@ close_points_to(&self.left_child.node);
        //@ close_points_to(&self.left_child);
        //@ close_points_to(&self.right_child);
        //@ close btree::node::BalancingContext_parent::<'a, K, V>(&self, _);
        //@ close btree::node::BalancingContext_left_child::<'a, K, V>(&self, _);
        //@ close btree::node::BalancingContext_right_child::<'a, K, V>(&self, _);
        //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, (llen + 1) as u16, lk_mu, lv_mu);
        //@ open NodeTail::<K, V>(t, alloc_id, lp, ch, par_opt, lpidx_mu, pidx, llen + 1, nth(pidx, new_children));
        /*@ {
        if ch == 0 {
            close NodeMem::<K, V>(t, alloc_id, lp, 0, par_opt, pidx, llen + 1, lk_mu, lv_mu, []);
            close Subtree::<K, V>(t, alloc_id, lp, 0, par_opt, pidx, nth(pidx, new_children));
        } else {
            assert (*(lp as *btree::node::InternalNode<K, V>)).edges[..12] |-> ?le_mu;
            close InternalFields::<K, V>(lp as *btree::node::InternalNode<K, V>, par_opt, lpidx_mu, (llen + 1) as u16, lk_mu, lv_mu, le_mu);
            close NodeMem::<K, V>(t, alloc_id, lp, ch, par_opt, pidx, llen + 1, lk_mu, lv_mu, le_mu);
            close Subtree::<K, V>(t, alloc_id, lp, ch, par_opt, pidx, nth(pidx, new_children));
        }
        } @*/
        //@ close BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, llen + 1, rp, rlen - 1, new_children);
        res
    }

    /// This does stealing similar to `steal_left` but steals multiple elements at once.
    pub(super) fn bulk_steal_left(&mut self, count: usize)
    /*@
    req *self |-> ?bc &*&
        BalancingState::<K, V>(?t, ?alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, ?par, ?p_pidx, ?plen, bc.parent.idx, bc.left_child.node.as_ptr(), ?llen, bc.right_child.node.as_ptr(), ?rlen, ?children) &*&
        bc.left_child.height == bc.parent.node.height - 1 &*&
        bc.right_child.height == bc.parent.node.height - 1 &*&
        0 < count &*& count <= llen &*& rlen + count <= 11;
    @*/
    /*@
    ens *self |-> bc &*&
        BalancingState::<K, V>(t, alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, par, p_pidx, plen, bc.parent.idx, bc.left_child.node.as_ptr(), llen - count, bc.right_child.node.as_ptr(), rlen + count, ?new_children);
    @*/
    {
        assert!(count > 0); //~allow_dead_code
        //@ let pp = bc.parent.node.node.as_ptr();
        //@ let pp_in = pp as *btree::node::InternalNode<K, V>;
        //@ let ph = bc.parent.node.height;
        //@ let pidx = bc.parent.idx;
        //@ let lp = bc.left_child.node.as_ptr();
        //@ let rp = bc.right_child.node.as_ptr();
        //@ let ch = ph - 1;
        //@ let par_opt = std::option::Option::Some(std::ptr::NonNull::new(pp_in));
        //@ open_points_to(self);
        //@ open BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, llen, rp, rlen, children);
        //@ open_internal_node_mem::<K, V>(pp, ph, par, p_pidx, plen);
        //@ open InternalFields::<K, V>(pp_in, par, ?ppidx_mu, ?plen_u16, ?pk_mu, ?pv_mu, ?pe_mu);
        //@ open LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu, pv_mu);
        //@ close LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu, pv_mu);
        //@ open_node_leaf_part::<K, V>(lp, ch, par_opt, pidx, nth(pidx, children));
        //@ open LeafFields::<K, V>(lp, par_opt, ?lpidx_mu, llen as u16, ?lk_mu, ?lv_mu);
        //@ open_node_leaf_part::<K, V>(rp, ch, par_opt, pidx + 1, nth(pidx + 1, children));
        //@ open LeafFields::<K, V>(rp, par_opt, ?rpidx_mu, rlen as u16, ?rk_mu, ?rv_mu);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let left_node = &mut self.left_child;
            //@ let l_ref = precreate_ref(left_node);
            //@ init_ref_readonly(l_ref, 1/2);
            let old_left_len = left_node.len();
            //@ end_ref_readonly(l_ref);
            let right_node = &mut self.right_child;
            //@ let r_ref = precreate_ref(right_node);
            //@ init_ref_readonly(r_ref, 1/2);
            let old_right_len = right_node.len();
            //@ end_ref_readonly(r_ref);

            // Make sure that we may steal safely.
            assert!(old_right_len + count <= CAPACITY); //~allow_dead_code
            assert!(old_left_len >= count); //~allow_dead_code

            let new_left_len = old_left_len - count;
            let new_right_len = old_right_len + count;
            //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, old_left_len as u16, lk_mu, lv_mu);
            *left_node.len_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/() = new_left_len as u16;
            //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
            //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, old_right_len as u16, rk_mu, rv_mu);
            *right_node.len_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/() = new_right_len as u16;
            //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);

            // Move leaf data.
            {
                // Make room for stolen elements in the right child.
                let rk_shr = &mut *right_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(..new_right_len);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);
                slice_shr_in_array({ rk_shr }, count);
                //@ assert array::<std::mem::MaybeUninit<K>>((&(*rp).keys) as *std::mem::MaybeUninit<K>, 11, ?rk_mu1);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu);

                let rv_shr = &mut *right_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(..new_right_len);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu);
                slice_shr_in_array({ rv_shr }, count);
                //@ assert array::<std::mem::MaybeUninit<V>>((&(*rp).vals) as *std::mem::MaybeUninit<V>, 11, ?rv_mu1);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1);

                // Move elements from the left child to the right one.
                let src_k = &mut *left_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::Range<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(new_left_len + 1..old_left_len);
                let dst_k = &mut *right_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(..count - 1);
                //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1);
                //@ close exists::<pair<pair<*std::mem::MaybeUninit<K>, usize>, pair<*std::mem::MaybeUninit<K>, usize>>>(pair(pair((&(*lp).keys) as *std::mem::MaybeUninit<K>, new_left_len + 1), pair((&(*rp).keys) as *std::mem::MaybeUninit<K>, 0)));
                move_to_slice_in_arrays({ src_k }, { dst_k });
                //@ assert array::<std::mem::MaybeUninit<K>>((&(*rp).keys) as *std::mem::MaybeUninit<K>, 11, ?rk_mu2);
                //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu2, rv_mu1);

                let src_v = &mut *left_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::Range<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(new_left_len + 1..old_left_len);
                let dst_v = &mut *right_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(..count - 1);
                //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu2, rv_mu1);
                //@ close exists::<pair<pair<*std::mem::MaybeUninit<V>, usize>, pair<*std::mem::MaybeUninit<V>, usize>>>(pair(pair((&(*lp).vals) as *std::mem::MaybeUninit<V>, new_left_len + 1), pair((&(*rp).vals) as *std::mem::MaybeUninit<V>, 0)));
                move_to_slice_in_arrays({ src_v }, { dst_v });
                //@ assert array::<std::mem::MaybeUninit<V>>((&(*rp).vals) as *std::mem::MaybeUninit<V>, 11, ?rv_mu2);
                //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu2, rv_mu2);

                // Move the leftmost stolen pair to the parent.
                let lk_slot = left_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, usize, std::mem::MaybeUninit<K>, 'a>@*/(new_left_len);
                //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                //@ all_init_nth(new_left_len, take(llen, lk_mu));
                //@ nth_take(new_left_len, llen, lk_mu);
                //@ array_elem_get::<std::mem::MaybeUninit<K>>((&(*lp).keys) as *std::mem::MaybeUninit<K>, 11, new_left_len);
                //@ let lk_ref = precreate_ref(lk_slot);
                //@ init_ref_readonly(lk_ref, 1/2);
                let k = lk_slot.assume_init_read();
                //@ end_ref_readonly(lk_ref);
                //@ array_elem_put::<std::mem::MaybeUninit<K>>((&(*lp).keys) as *std::mem::MaybeUninit<K>, new_left_len, take(new_left_len, lk_mu), nth(new_left_len, lk_mu), drop(new_left_len + 1, lk_mu));
                //@ drop_cons_nth(new_left_len, lk_mu);
                //@ append_take_drop_n(lk_mu, new_left_len);
                //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);

                let lv_slot = left_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, usize, std::mem::MaybeUninit<V>, 'a>@*/(new_left_len);
                //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                //@ all_init_nth(new_left_len, take(llen, lv_mu));
                //@ nth_take(new_left_len, llen, lv_mu);
                //@ array_elem_get::<std::mem::MaybeUninit<V>>((&(*lp).vals) as *std::mem::MaybeUninit<V>, 11, new_left_len);
                //@ let lv_ref = precreate_ref(lv_slot);
                //@ init_ref_readonly(lv_ref, 1/2);
                let v = lv_slot.assume_init_read();
                //@ end_ref_readonly(lv_ref);
                //@ array_elem_put::<std::mem::MaybeUninit<V>>((&(*lp).vals) as *std::mem::MaybeUninit<V>, new_left_len, take(new_left_len, lv_mu), nth(new_left_len, lv_mu), drop(new_left_len + 1, lv_mu));
                //@ drop_cons_nth(new_left_len, lv_mu);
                //@ append_take_drop_n(lv_mu, new_left_len);
                //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);

                //@ own_split_steal_left::<K>(t, lk_mu, llen, count, k);
                //@ own_split_steal_left::<V>(t, lv_mu, llen, count, v);
                //@ all_init_nth(pidx, take(plen, pk_mu));
                //@ nth_take(pidx, plen, pk_mu);
                //@ all_init_nth(pidx, take(plen, pv_mu));
                //@ nth_take(pidx, plen, pv_mu);
                //@ close_points_to(&(*self).parent);
                let (k2, v2) = self.parent.replace_kv/*@::<'a, K, V, marker::Internal, 'a>@*/(k, v);
                //@ open_points_to(&(*self).parent);
                //@ own_after_replace_at::<K>(t, pk_mu, plen, pidx, k, k2);
                //@ own_after_replace_at::<V>(t, pv_mu, plen, pidx, v, v2);

                // Move parent's key-value pair to the right child.
                let rk_slot = &mut *right_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, usize, std::mem::MaybeUninit<K>, 'a>@*/(count - 1);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu2, rv_mu2);
                //@ close exists::<pair<*std::mem::MaybeUninit<K>, usize>>(pair((&(*rp).keys) as *std::mem::MaybeUninit<K>, count - 1));
                write_in_array({ rk_slot }, k2);
                //@ assert array::<std::mem::MaybeUninit<K>>((&(*rp).keys) as *std::mem::MaybeUninit<K>, 11, ?rk_mu3);
                //@ own_join_steal_left::<K>(t, lk_mu, rk_mu, rk_mu1, rk_mu2, rk_mu3, llen, rlen, count, k2);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu3, rv_mu2);

                let rv_slot = &mut *right_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, usize, std::mem::MaybeUninit<V>, 'a>@*/(count - 1);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu3, rv_mu2);
                //@ close exists::<pair<*std::mem::MaybeUninit<V>, usize>>(pair((&(*rp).vals) as *std::mem::MaybeUninit<V>, count - 1));
                write_in_array({ rv_slot }, v2);
                //@ assert array::<std::mem::MaybeUninit<V>>((&(*rp).vals) as *std::mem::MaybeUninit<V>, 11, ?rv_mu3);
                //@ own_join_steal_left::<V>(t, lv_mu, rv_mu, rv_mu1, rv_mu2, rv_mu3, llen, rlen, count, v2);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu3, rv_mu3);
            }
            //@ assert LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, ?pk_mu1, ?pv_mu1);

            match (
                left_node.reborrow_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/().force/*@::<btree::node::marker::Mut<'a>, K, V>@*/(),
                right_node.reborrow_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/().force/*@::<btree::node::marker::Mut<'a>, K, V>@*/(),
            ) {
                (ForceResult::Internal(mut left), ForceResult::Internal(mut right)) => {
                    //@ open NodeTail::<K, V>(t, alloc_id, lp, ch, par_opt, lpidx_mu, pidx, llen, nth(pidx, children));
                    //@ open NodeTail::<K, V>(t, alloc_id, rp, ch, par_opt, rpidx_mu, pidx + 1, rlen, nth(pidx + 1, children));
                    //@ let lp_in = lp as *btree::node::InternalNode<K, V>;
                    //@ let rp_in = rp as *btree::node::InternalNode<K, V>;
                    //@ assert (*(lp_in)).edges[..12] |-> ?le_mu;
                    //@ assert (*(rp_in)).edges[..12] |-> ?re_mu;
                    //@ assert Subtrees::<K, V>(t, alloc_id, mu_vals(take(llen + 1, le_mu)), ch - 1, std::option::Option::Some(std::ptr::NonNull::new(lp_in)), 0, ?lchildren);
                    //@ assert Subtrees::<K, V>(t, alloc_id, mu_vals(take(rlen + 1, re_mu)), ch - 1, std::option::Option::Some(std::ptr::NonNull::new(rp_in)), 0, ?rchildren);
                    //@ close_points_to(&left);
                    //@ close_points_to(&right);
                    // Make room for stolen edges.
                    //@ close InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, new_right_len as u16, rk_mu3, rv_mu3, re_mu);
                    let re_shr = &mut *right.edge_area_mut/*@::<'a, K, V, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(..new_right_len + 1);
                    //@ open InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, new_right_len as u16, rk_mu3, rv_mu3, re_mu);
                    slice_shr_in_array({ re_shr }, count);
                    //@ assert array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*rp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, ?re_mu1);

                    // Steal edges.
                    //@ close InternalFields::<K, V>(lp_in, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu, le_mu);
                    let src_e = &mut *left.edge_area_mut/*@::<'a, K, V, std::ops::Range<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(new_left_len + 1..old_left_len + 1);
                    //@ close InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, new_right_len as u16, rk_mu3, rv_mu3, re_mu1);
                    let dst_e = &mut *right.edge_area_mut/*@::<'a, K, V, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(..count);
                    //@ open InternalFields::<K, V>(lp_in, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu, le_mu);
                    //@ open InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, new_right_len as u16, rk_mu3, rv_mu3, re_mu1);
                    //@ close exists::<pair<pair<*std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, usize>, pair<*std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, usize>>>(pair(pair((&(*lp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, new_left_len + 1), pair((&(*rp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 0)));
                    move_to_slice_in_arrays({ src_e }, { dst_e });
                    //@ assert array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*rp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, ?re_mu2);

                    //@ edges_after_steal_left::<std::ptr::NonNull<btree::node::LeafNode<K, V>>>(le_mu, re_mu, re_mu1, re_mu2, llen, rlen, count);
                    //@ mu_vals_length(take(llen + 1, le_mu));
                    //@ subtrees_split::<K, V>(mu_vals(take(llen + 1, le_mu)), lchildren, new_left_len + 1);
                    //@ subtrees_to_unlinked::<K, V>(drop(new_left_len + 1, mu_vals(take(llen + 1, le_mu))), drop(new_left_len + 1, lchildren));
                    //@ subtrees_to_unlinked::<K, V>(mu_vals(take(rlen + 1, re_mu)), rchildren);
                    //@ subtrees_unlinked_join::<K, V>(drop(new_left_len + 1, mu_vals(take(llen + 1, le_mu))), drop(new_left_len + 1, lchildren), mu_vals(take(rlen + 1, re_mu)), rchildren);
                    //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu3, rv_mu3);
                    right.correct_childrens_parent_links_range/*@::<'a, K, V, 'a>@*/(0..new_right_len + 1);
                    //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu3, rv_mu3);
                    //@ open_points_to(&left);
                    //@ open_points_to(&right);

                    //@ close InternalFields::<K, V>(lp_in, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu, le_mu);
                    //@ close NodeMem::<K, V>(t, alloc_id, lp, ch, par_opt, pidx, new_left_len, lk_mu, lv_mu, le_mu);
                    //@ let new_ls = b_internal(lp, new_left_len, take(new_left_len + 1, lchildren));
                    //@ close Subtree::<K, V>(t, alloc_id, lp, ch, par_opt, pidx, new_ls);

                    //@ close InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, new_right_len as u16, rk_mu3, rv_mu3, re_mu2);
                    //@ close NodeMem::<K, V>(t, alloc_id, rp, ch, par_opt, pidx + 1, new_right_len, rk_mu3, rv_mu3, re_mu2);
                    //@ let new_rs = b_internal(rp, new_right_len, append(drop(new_left_len + 1, lchildren), rchildren));
                    //@ close Subtree::<K, V>(t, alloc_id, rp, ch, par_opt, pidx + 1, new_rs);

                    //@ let new_children = append(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ take_append_l(pidx, take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ drop_append(pidx + 2, take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ nth_append_r(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))), 0);
                    //@ nth_append_r(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))), 1);
                    //@ close InternalFields::<K, V>(pp_in, par, ppidx_mu, plen_u16, pk_mu1, pv_mu1, pe_mu);
                    //@ close_internal_node_mem::<K, V>(t, pp, ph, par, ppidx_mu, p_pidx, plen, pk_mu1, pv_mu1, pe_mu);
                    //@ close BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, new_left_len, rp, new_right_len, new_children);
                }
                (ForceResult::Leaf(_), ForceResult::Leaf(_)) => {
                    //@ open NodeTail::<K, V>(t, alloc_id, lp, 0, par_opt, lpidx_mu, pidx, llen, nth(pidx, children));
                    //@ open NodeTail::<K, V>(t, alloc_id, rp, 0, par_opt, rpidx_mu, pidx + 1, rlen, nth(pidx + 1, children));
                    //@ close NodeMem::<K, V>(t, alloc_id, lp, 0, par_opt, pidx, new_left_len, lk_mu, lv_mu, []);
                    //@ let new_ls = b_leaf(lp, new_left_len);
                    //@ close Subtree::<K, V>(t, alloc_id, lp, 0, par_opt, pidx, new_ls);
                    //@ close NodeMem::<K, V>(t, alloc_id, rp, 0, par_opt, pidx + 1, new_right_len, rk_mu3, rv_mu3, []);
                    //@ let new_rs = b_leaf(rp, new_right_len);
                    //@ close Subtree::<K, V>(t, alloc_id, rp, 0, par_opt, pidx + 1, new_rs);
                    //@ let new_children = append(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ take_append_l(pidx, take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ drop_append(pidx + 2, take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ nth_append_r(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))), 0);
                    //@ nth_append_r(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))), 1);
                    //@ close InternalFields::<K, V>(pp_in, par, ppidx_mu, plen_u16, pk_mu1, pv_mu1, pe_mu);
                    //@ close_internal_node_mem::<K, V>(t, pp, ph, par, ppidx_mu, p_pidx, plen, pk_mu1, pv_mu1, pe_mu);
                    //@ close BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, new_left_len, rp, new_right_len, new_children);
                }
                _ => unreachable!(), //~allow_dead_code
            }
        }
        //@ close_points_to(self);
    }

    /// The symmetric clone of `bulk_steal_left`.
    pub(super) fn bulk_steal_right(&mut self, count: usize)
    /*@
    req *self |-> ?bc &*&
        BalancingState::<K, V>(?t, ?alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, ?par, ?p_pidx, ?plen, bc.parent.idx, bc.left_child.node.as_ptr(), ?llen, bc.right_child.node.as_ptr(), ?rlen, ?children) &*&
        bc.left_child.height == bc.parent.node.height - 1 &*&
        bc.right_child.height == bc.parent.node.height - 1 &*&
        0 < count &*& count <= rlen &*& llen + count <= 11;
    @*/
    /*@
    ens *self |-> bc &*&
        BalancingState::<K, V>(t, alloc_id, bc.parent.node.node.as_ptr(), bc.parent.node.height, par, p_pidx, plen, bc.parent.idx, bc.left_child.node.as_ptr(), llen + count, bc.right_child.node.as_ptr(), rlen - count, ?new_children);
    @*/
    {
        assert!(count > 0); //~allow_dead_code
        //@ let pp = bc.parent.node.node.as_ptr();
        //@ let pp_in = pp as *btree::node::InternalNode<K, V>;
        //@ let ph = bc.parent.node.height;
        //@ let pidx = bc.parent.idx;
        //@ let lp = bc.left_child.node.as_ptr();
        //@ let rp = bc.right_child.node.as_ptr();
        //@ let ch = ph - 1;
        //@ let par_opt = std::option::Option::Some(std::ptr::NonNull::new(pp_in));
        //@ open_points_to(self);
        //@ open BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, llen, rp, rlen, children);
        //@ open_internal_node_mem::<K, V>(pp, ph, par, p_pidx, plen);
        //@ open InternalFields::<K, V>(pp_in, par, ?ppidx_mu, ?plen_u16, ?pk_mu, ?pv_mu, ?pe_mu);
        //@ open LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu, pv_mu);
        //@ close LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, pk_mu, pv_mu);
        //@ open_node_leaf_part::<K, V>(lp, ch, par_opt, pidx, nth(pidx, children));
        //@ open LeafFields::<K, V>(lp, par_opt, ?lpidx_mu, llen as u16, ?lk_mu, ?lv_mu);
        //@ open_node_leaf_part::<K, V>(rp, ch, par_opt, pidx + 1, nth(pidx + 1, children));
        //@ open LeafFields::<K, V>(rp, par_opt, ?rpidx_mu, rlen as u16, ?rk_mu, ?rv_mu);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let left_node = &mut self.left_child;
            //@ let l_ref = precreate_ref(left_node);
            //@ init_ref_readonly(l_ref, 1/2);
            let old_left_len = left_node.len();
            //@ end_ref_readonly(l_ref);
            let right_node = &mut self.right_child;
            //@ let r_ref = precreate_ref(right_node);
            //@ init_ref_readonly(r_ref, 1/2);
            let old_right_len = right_node.len();
            //@ end_ref_readonly(r_ref);

            // Make sure that we may steal safely.
            assert!(old_left_len + count <= CAPACITY); //~allow_dead_code
            assert!(old_right_len >= count); //~allow_dead_code

            let new_left_len = old_left_len + count;
            let new_right_len = old_right_len - count;
            //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, old_left_len as u16, lk_mu, lv_mu);
            *left_node.len_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/() = new_left_len as u16;
            //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
            //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, old_right_len as u16, rk_mu, rv_mu);
            *right_node.len_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/() = new_right_len as u16;
            //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);

            // Move leaf data.
            {
                // Move the rightmost stolen pair to the parent.
                let rk_slot = right_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, usize, std::mem::MaybeUninit<K>, 'a>@*/(count - 1);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);
                //@ all_init_nth(count - 1, take(rlen, rk_mu));
                //@ nth_take(count - 1, rlen, rk_mu);
                //@ array_elem_get::<std::mem::MaybeUninit<K>>((&(*rp).keys) as *std::mem::MaybeUninit<K>, 11, count - 1);
                //@ let rk_ref = precreate_ref(rk_slot);
                //@ init_ref_readonly(rk_ref, 1/2);
                let k = rk_slot.assume_init_read();
                //@ end_ref_readonly(rk_ref);
                //@ array_elem_put::<std::mem::MaybeUninit<K>>((&(*rp).keys) as *std::mem::MaybeUninit<K>, count - 1, take(count - 1, rk_mu), nth(count - 1, rk_mu), drop(count, rk_mu));
                //@ drop_cons_nth(count - 1, rk_mu);
                //@ append_take_drop_n(rk_mu, count - 1);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);

                let rv_slot = right_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, usize, std::mem::MaybeUninit<V>, 'a>@*/(count - 1);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);
                //@ all_init_nth(count - 1, take(rlen, rv_mu));
                //@ nth_take(count - 1, rlen, rv_mu);
                //@ array_elem_get::<std::mem::MaybeUninit<V>>((&(*rp).vals) as *std::mem::MaybeUninit<V>, 11, count - 1);
                //@ let rv_ref = precreate_ref(rv_slot);
                //@ init_ref_readonly(rv_ref, 1/2);
                let v = rv_slot.assume_init_read();
                //@ end_ref_readonly(rv_ref);
                //@ array_elem_put::<std::mem::MaybeUninit<V>>((&(*rp).vals) as *std::mem::MaybeUninit<V>, count - 1, take(count - 1, rv_mu), nth(count - 1, rv_mu), drop(count, rv_mu));
                //@ drop_cons_nth(count - 1, rv_mu);
                //@ append_take_drop_n(rv_mu, count - 1);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);

                //@ own_split_steal_right::<K>(t, rk_mu, rlen, count, k);
                //@ own_split_steal_right::<V>(t, rv_mu, rlen, count, v);
                //@ all_init_nth(pidx, take(plen, pk_mu));
                //@ nth_take(pidx, plen, pk_mu);
                //@ all_init_nth(pidx, take(plen, pv_mu));
                //@ nth_take(pidx, plen, pv_mu);
                //@ close_points_to(&(*self).parent);
                let (k2, v2) = self.parent.replace_kv/*@::<'a, K, V, marker::Internal, 'a>@*/(k, v);
                //@ open_points_to(&(*self).parent);
                //@ own_after_replace_at::<K>(t, pk_mu, plen, pidx, k, k2);
                //@ own_after_replace_at::<V>(t, pv_mu, plen, pidx, v, v2);

                // Move parent's key-value pair to the left child.
                let lk_slot = &mut *left_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, usize, std::mem::MaybeUninit<K>, 'a>@*/(old_left_len);
                //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                //@ close exists::<pair<*std::mem::MaybeUninit<K>, usize>>(pair((&(*lp).keys) as *std::mem::MaybeUninit<K>, old_left_len));
                write_in_array({ lk_slot }, k2);
                //@ let lk_mu1 = append(take(old_left_len, lk_mu), cons(std::mem::MaybeUninit::new(k2), drop(old_left_len + 1, lk_mu)));
                //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu1, lv_mu);

                let lv_slot = &mut *left_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, usize, std::mem::MaybeUninit<V>, 'a>@*/(old_left_len);
                //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu1, lv_mu);
                //@ close exists::<pair<*std::mem::MaybeUninit<V>, usize>>(pair((&(*lp).vals) as *std::mem::MaybeUninit<V>, old_left_len));
                write_in_array({ lv_slot }, v2);
                //@ let lv_mu1 = append(take(old_left_len, lv_mu), cons(std::mem::MaybeUninit::new(v2), drop(old_left_len + 1, lv_mu)));
                //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu1, lv_mu1);

                // Move elements from the right child to the left one.
                let src_k = &mut *right_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(..count - 1);
                let dst_k = &mut *left_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::Range<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(old_left_len + 1..new_left_len);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);
                //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu1, lv_mu1);
                //@ close exists::<pair<pair<*std::mem::MaybeUninit<K>, usize>, pair<*std::mem::MaybeUninit<K>, usize>>>(pair(pair((&(*rp).keys) as *std::mem::MaybeUninit<K>, 0), pair((&(*lp).keys) as *std::mem::MaybeUninit<K>, old_left_len + 1)));
                move_to_slice_in_arrays({ src_k }, { dst_k });
                //@ assert array::<std::mem::MaybeUninit<K>>((&(*lp).keys) as *std::mem::MaybeUninit<K>, 11, ?lk_mu2);
                //@ own_after_append_one_and_slice::<K>(t, lk_mu, rk_mu, lk_mu2, old_left_len, count - 1, k2);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);
                //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu1);

                let src_v = &mut *right_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(..count - 1);
                let dst_v = &mut *left_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::Range<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(old_left_len + 1..new_left_len);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);
                //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu1);
                //@ close exists::<pair<pair<*std::mem::MaybeUninit<V>, usize>, pair<*std::mem::MaybeUninit<V>, usize>>>(pair(pair((&(*rp).vals) as *std::mem::MaybeUninit<V>, 0), pair((&(*lp).vals) as *std::mem::MaybeUninit<V>, old_left_len + 1)));
                move_to_slice_in_arrays({ src_v }, { dst_v });
                //@ assert array::<std::mem::MaybeUninit<V>>((&(*lp).vals) as *std::mem::MaybeUninit<V>, 11, ?lv_mu2);
                //@ own_after_append_one_and_slice::<V>(t, lv_mu, rv_mu, lv_mu2, old_left_len, count - 1, v2);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);
                //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2);

                // Fill gap where stolen elements used to be.
                let rk_shl = &mut *right_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(..old_right_len);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);
                slice_shl_in_array({ rk_shl }, count);
                //@ assert array::<std::mem::MaybeUninit<K>>((&(*rp).keys) as *std::mem::MaybeUninit<K>, 11, ?rk_mu1);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu);

                let rv_shl = &mut *right_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(..old_right_len);
                //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu);
                slice_shl_in_array({ rv_shl }, count);
                //@ assert array::<std::mem::MaybeUninit<V>>((&(*rp).vals) as *std::mem::MaybeUninit<V>, 11, ?rv_mu1);
                //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1);
            }
            //@ assert LeafFields::<K, V>(pp, par, ppidx_mu, plen_u16, ?pk_mu1, ?pv_mu1);

            match (
                left_node.reborrow_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/().force/*@::<btree::node::marker::Mut<'a>, K, V>@*/(),
                right_node.reborrow_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/().force/*@::<btree::node::marker::Mut<'a>, K, V>@*/(),
            ) {
                (ForceResult::Internal(mut left), ForceResult::Internal(mut right)) => {
                    //@ open NodeTail::<K, V>(t, alloc_id, lp, ch, par_opt, lpidx_mu, pidx, llen, nth(pidx, children));
                    //@ open NodeTail::<K, V>(t, alloc_id, rp, ch, par_opt, rpidx_mu, pidx + 1, rlen, nth(pidx + 1, children));
                    //@ let lp_in = lp as *btree::node::InternalNode<K, V>;
                    //@ let rp_in = rp as *btree::node::InternalNode<K, V>;
                    //@ assert (*(lp_in)).edges[..12] |-> ?le_mu;
                    //@ assert (*(rp_in)).edges[..12] |-> ?re_mu;
                    //@ assert Subtrees::<K, V>(t, alloc_id, mu_vals(take(llen + 1, le_mu)), ch - 1, std::option::Option::Some(std::ptr::NonNull::new(lp_in)), 0, ?lchildren);
                    //@ assert Subtrees::<K, V>(t, alloc_id, mu_vals(take(rlen + 1, re_mu)), ch - 1, std::option::Option::Some(std::ptr::NonNull::new(rp_in)), 0, ?rchildren);
                    //@ close_points_to(&left);
                    //@ close_points_to(&right);
                    // Steal edges.
                    //@ close InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1, re_mu);
                    let src_e = &mut *right.edge_area_mut/*@::<'a, K, V, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(..count);
                    //@ close InternalFields::<K, V>(lp_in, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2, le_mu);
                    let dst_e = &mut *left.edge_area_mut/*@::<'a, K, V, std::ops::Range<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(old_left_len + 1..new_left_len + 1);
                    //@ open InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1, re_mu);
                    //@ open InternalFields::<K, V>(lp_in, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2, le_mu);
                    //@ close exists::<pair<pair<*std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, usize>, pair<*std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, usize>>>(pair(pair((&(*rp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 0), pair((&(*lp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, llen + 1)));
                    move_to_slice_in_arrays({ src_e }, { dst_e });
                    //@ assert array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*lp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, ?le_mu1);

                    // Fill gap where stolen edges used to be.
                    //@ close InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1, re_mu);
                    let re_shl = &mut *right.edge_area_mut/*@::<'a, K, V, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(..old_right_len + 1);
                    //@ open InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1, re_mu);
                    slice_shl_in_array({ re_shl }, count);
                    //@ assert array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*rp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, ?re_mu1);

                    //@ edges_after_steal_right::<std::ptr::NonNull<btree::node::LeafNode<K, V>>>(le_mu, le_mu1, re_mu, re_mu1, llen, rlen, count);
                    //@ mu_vals_length(take(rlen + 1, re_mu));
                    //@ subtrees_split::<K, V>(mu_vals(take(rlen + 1, re_mu)), rchildren, count);
                    //@ subtrees_to_unlinked::<K, V>(take(count, mu_vals(take(rlen + 1, re_mu))), take(count, rchildren));
                    //@ subtrees_to_unlinked::<K, V>(drop(count, mu_vals(take(rlen + 1, re_mu))), drop(count, rchildren));
                    //@ mu_vals_length(take(llen + 1, le_mu));
                    //@ drop_append(llen + 1, mu_vals(take(llen + 1, le_mu)), take(count, mu_vals(take(rlen + 1, re_mu))));
                    //@ open LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2);
                    left.correct_childrens_parent_links_range/*@::<'a, K, V, 'a>@*/(old_left_len + 1..new_left_len + 1);
                    //@ subtrees_join::<K, V>(mu_vals(take(llen + 1, le_mu)), lchildren, take(count, mu_vals(take(rlen + 1, re_mu))), take(count, rchildren));
                    //@ close LeafFields::<K, V>(lp, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2);
                    //@ open LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1);
                    right.correct_childrens_parent_links_range/*@::<'a, K, V, 'a>@*/(0..new_right_len + 1);
                    //@ close LeafFields::<K, V>(rp, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1);
                    //@ open_points_to(&left);
                    //@ open_points_to(&right);

                    //@ close InternalFields::<K, V>(lp_in, par_opt, lpidx_mu, new_left_len as u16, lk_mu2, lv_mu2, le_mu1);
                    //@ close NodeMem::<K, V>(t, alloc_id, lp, ch, par_opt, pidx, new_left_len, lk_mu2, lv_mu2, le_mu1);
                    //@ let new_ls = b_internal(lp, new_left_len, append(lchildren, take(count, rchildren)));
                    //@ close Subtree::<K, V>(t, alloc_id, lp, ch, par_opt, pidx, new_ls);

                    //@ close InternalFields::<K, V>(rp_in, par_opt, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1, re_mu1);
                    //@ close NodeMem::<K, V>(t, alloc_id, rp, ch, par_opt, pidx + 1, new_right_len, rk_mu1, rv_mu1, re_mu1);
                    //@ let new_rs = b_internal(rp, new_right_len, drop(count, rchildren));
                    //@ close Subtree::<K, V>(t, alloc_id, rp, ch, par_opt, pidx + 1, new_rs);

                    //@ let new_children = append(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ take_append_l(pidx, take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ drop_append(pidx + 2, take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ nth_append_r(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))), 0);
                    //@ nth_append_r(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))), 1);
                    //@ close InternalFields::<K, V>(pp_in, par, ppidx_mu, plen_u16, pk_mu1, pv_mu1, pe_mu);
                    //@ close_internal_node_mem::<K, V>(t, pp, ph, par, ppidx_mu, p_pidx, plen, pk_mu1, pv_mu1, pe_mu);
                    //@ close BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, new_left_len, rp, new_right_len, new_children);
                }
                (ForceResult::Leaf(_), ForceResult::Leaf(_)) => {
                    //@ open NodeTail::<K, V>(t, alloc_id, lp, 0, par_opt, lpidx_mu, pidx, llen, nth(pidx, children));
                    //@ open NodeTail::<K, V>(t, alloc_id, rp, 0, par_opt, rpidx_mu, pidx + 1, rlen, nth(pidx + 1, children));
                    //@ close NodeMem::<K, V>(t, alloc_id, lp, 0, par_opt, pidx, new_left_len, lk_mu2, lv_mu2, []);
                    //@ let new_ls = b_leaf(lp, new_left_len);
                    //@ close Subtree::<K, V>(t, alloc_id, lp, 0, par_opt, pidx, new_ls);
                    //@ close NodeMem::<K, V>(t, alloc_id, rp, 0, par_opt, pidx + 1, new_right_len, rk_mu1, rv_mu1, []);
                    //@ let new_rs = b_leaf(rp, new_right_len);
                    //@ close Subtree::<K, V>(t, alloc_id, rp, 0, par_opt, pidx + 1, new_rs);
                    //@ let new_children = append(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ take_append_l(pidx, take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ drop_append(pidx + 2, take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))));
                    //@ nth_append_r(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))), 0);
                    //@ nth_append_r(take(pidx, children), cons(new_ls, cons(new_rs, drop(pidx + 2, children))), 1);
                    //@ close InternalFields::<K, V>(pp_in, par, ppidx_mu, plen_u16, pk_mu1, pv_mu1, pe_mu);
                    //@ close_internal_node_mem::<K, V>(t, pp, ph, par, ppidx_mu, p_pidx, plen, pk_mu1, pv_mu1, pe_mu);
                    //@ close BalancingState::<K, V>(t, alloc_id, pp, ph, par, p_pidx, plen, pidx, lp, new_left_len, rp, new_right_len, new_children);
                }
                _ => unreachable!(), //~allow_dead_code
            }
        }
        //@ close_points_to(self);
    }
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Leaf>, marker::Edge> {
    pub(super) fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::Edge>
    /*@
    req [?f]((*(self.node.node.as_ptr())).len |-> ?n) &*& self.idx <= n;
    @*/
    /*@
    ens [f]((*(self.node.node.as_ptr())).len |-> n) &*&
        result.node.height == self.node.height &*&
        result.node.node == self.node.node &*&
        result.idx == self.idx;
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node.forget_type(), self.idx) }
    }
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Internal>, marker::Edge> {
    pub(super) fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::Edge>
    /*@
    req [?f]((*(self.node.node.as_ptr())).len |-> ?n) &*& self.idx <= n;
    @*/
    /*@
    ens [f]((*(self.node.node.as_ptr())).len |-> n) &*&
        result.node.height == self.node.height &*&
        result.node.node == self.node.node &*&
        result.idx == self.idx;
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        unsafe { Handle::new_edge(self.node.forget_type(), self.idx) }
    }
}

impl<BorrowType, K, V> Handle<NodeRef<BorrowType, K, V, marker::Leaf>, marker::KV> {
    pub(super) fn forget_node_type(
        self,
    ) -> Handle<NodeRef<BorrowType, K, V, marker::LeafOrInternal>, marker::KV>
    /*@
    req [?f]((*(self.node.node.as_ptr())).len |-> ?n) &*& self.idx < n;
    @*/
    /*@
    ens [f]((*(self.node.node.as_ptr())).len |-> n) &*&
        result.node.height == self.node.height &*&
        result.node.node == self.node.node &*&
        result.idx == self.idx;
    @*/
    {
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
    >
    /*@
    req true;
    @*/
    /*@
    ens if self.node.height == 0 {
            result == btree::node::ForceResult::Leaf(?h) &*&
            h.node.height == 0 &*& h.node.node == self.node.node &*& h.idx == self.idx
        } else {
            result == btree::node::ForceResult::Internal(?h) &*&
            h.node.height == self.node.height &*& h.node.node == self.node.node &*& h.idx == self.idx
        };
    @*/
    {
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
    ) -> Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, Type>
    /*@
    req self.node.height == 0;
    @*/
    /*@
    ens result.node.height == 0 &*& result.node.node == self.node.node &*& result.idx == self.idx;
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        let node = unsafe { self.node.cast_to_leaf_unchecked/*@::<'a, K, V>@*/() };
        Handle { node, idx: self.idx, _marker: PhantomData }
    }
}

impl<'a, K, V> Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::Edge> {
    /// Move the suffix after `self` from one node to another one. `right` must be empty.
    /// The first edge of `right` remains unchanged.
    pub(super) fn move_suffix(
        &mut self,
        right: &mut NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>,
    )
    /*@
    req *self |-> ?h &*& *right |-> ?r &*&
        h.node.height == r.height &*&
        Subtree::<K, V>(?t, ?alloc_id, h.node.node.as_ptr(), h.node.height, ?lpar, ?lpidx, ?ls) &*&
        Subtree::<K, V>(t, alloc_id, r.node.as_ptr(), r.height, ?rpar, ?rpidx, ?rs) &*&
        btree_len(rs) == 0 &*&
        0 <= h.idx &*& h.idx <= btree_len(ls);
    @*/
    /*@
    ens *self |-> h &*& *right |-> r &*&
        Subtree::<K, V>(t, alloc_id, h.node.node.as_ptr(), h.node.height, lpar, lpidx, ?ls1) &*&
        Subtree::<K, V>(t, alloc_id, r.node.as_ptr(), r.height, rpar, rpidx, ?rs1) &*&
        btree_len(ls1) == h.idx &*& btree_len(rs1) == btree_len(ls) - h.idx;
    @*/
    {
        //@ let lp = h.node.node.as_ptr();
        //@ let rp = r.node.as_ptr();
        //@ let h_val = h.node.height;
        //@ let hidx = h.idx;
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ open_points_to(self);
            let new_left_len = self.idx;
            //@ close_points_to(self);
            let mut left_node = self.reborrow_mut/*@::<'a, K, V, marker::LeafOrInternal, marker::Edge, 'a>@*/().into_node();
            //@ open_node_leaf_part::<K, V>(lp, h_val, lpar, lpidx, ls);
            //@ open LeafFields::<K, V>(lp, lpar, ?lpidx_mu, btree_len(ls) as u16, ?lk_mu, ?lv_mu);
            //@ close_points_to(&left_node);
            //@ let ln_ref = precreate_ref(&left_node);
            //@ init_ref_readonly(ln_ref, 1/2);
            let old_left_len = left_node.len();
            //@ end_ref_readonly(ln_ref);
            //@ open_points_to(&left_node);

            let new_right_len = old_left_len - new_left_len;
            let mut right_node = right.reborrow_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/();

            //@ open_node_leaf_part::<K, V>(rp, h_val, rpar, rpidx, rs);
            //@ open LeafFields::<K, V>(rp, rpar, ?rpidx_mu, 0, ?rk_mu, ?rv_mu);
            //@ close_points_to(&right_node);
            //@ let rn_ref = precreate_ref(&right_node);
            //@ init_ref_readonly(rn_ref, 1/2);
            assert!(right_node.len() == 0); //~allow_dead_code
            //@ end_ref_readonly(rn_ref);
            //@ open_points_to(&right_node);
            assert!(left_node.height == right_node.height); //~allow_dead_code

            if new_right_len > 0 {
                //@ close LeafFields::<K, V>(lp, lpar, lpidx_mu, old_left_len as u16, lk_mu, lv_mu);
                //@ close_points_to(&left_node);
                *left_node.len_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/() = new_left_len as u16;
                //@ close LeafFields::<K, V>(rp, rpar, rpidx_mu, 0, rk_mu, rv_mu);
                //@ close_points_to(&right_node);
                *right_node.len_mut/*@::<'a, K, V, marker::LeafOrInternal, 'a>@*/() = new_right_len as u16;

                //@ close LeafFields::<K, V>(lp, lpar, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                let src_k = &mut *left_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::Range<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(new_left_len..old_left_len);
                //@ close LeafFields::<K, V>(rp, rpar, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);
                let dst_k = &mut *right_node.key_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<K>], 'a>@*/(..new_right_len);
                //@ open LeafFields::<K, V>(lp, lpar, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                //@ open LeafFields::<K, V>(rp, rpar, rpidx_mu, new_right_len as u16, rk_mu, rv_mu);
                //@ close exists::<pair<pair<*std::mem::MaybeUninit<K>, usize>, pair<*std::mem::MaybeUninit<K>, usize>>>(pair(pair((&(*lp).keys) as *std::mem::MaybeUninit<K>, new_left_len), pair((&(*rp).keys) as *std::mem::MaybeUninit<K>, 0)));
                move_to_slice_in_arrays({ src_k }, { dst_k });
                //@ assert array::<std::mem::MaybeUninit<K>>((&(*rp).keys) as *std::mem::MaybeUninit<K>, 11, ?rk_mu1);
                //@ drop_take(new_left_len, new_right_len, lk_mu);
                //@ length_drop(new_left_len, lk_mu);
                //@ length_take(new_right_len, drop(new_left_len, lk_mu));
                //@ take_append_l(new_right_len, take(new_right_len, drop(new_left_len, lk_mu)), drop(new_right_len, rk_mu));
                //@ all_init_take_drop(new_left_len, take(old_left_len, lk_mu));
                //@ take_take(new_left_len, old_left_len, lk_mu);
                //@ mu_vals_length(take(old_left_len, lk_mu));
                //@ foreach_split_at::<K>(new_left_len, mu_vals(take(old_left_len, lk_mu)), own::<K>(t));
                //@ open foreach(nil, own::<K>(t));

                //@ close LeafFields::<K, V>(lp, lpar, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                let src_v = &mut *left_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::Range<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(new_left_len..old_left_len);
                //@ close LeafFields::<K, V>(rp, rpar, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu);
                let dst_v = &mut *right_node.val_area_mut/*@::<'a, K, V, marker::LeafOrInternal, std::ops::RangeTo<usize>, [std::mem::MaybeUninit<V>], 'a>@*/(..new_right_len);
                //@ open LeafFields::<K, V>(lp, lpar, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                //@ open LeafFields::<K, V>(rp, rpar, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu);
                //@ close exists::<pair<pair<*std::mem::MaybeUninit<V>, usize>, pair<*std::mem::MaybeUninit<V>, usize>>>(pair(pair((&(*lp).vals) as *std::mem::MaybeUninit<V>, new_left_len), pair((&(*rp).vals) as *std::mem::MaybeUninit<V>, 0)));
                move_to_slice_in_arrays({ src_v }, { dst_v });
                //@ assert array::<std::mem::MaybeUninit<V>>((&(*rp).vals) as *std::mem::MaybeUninit<V>, 11, ?rv_mu1);
                //@ drop_take(new_left_len, new_right_len, lv_mu);
                //@ length_drop(new_left_len, lv_mu);
                //@ length_take(new_right_len, drop(new_left_len, lv_mu));
                //@ take_append_l(new_right_len, take(new_right_len, drop(new_left_len, lv_mu)), drop(new_right_len, rv_mu));
                //@ all_init_take_drop(new_left_len, take(old_left_len, lv_mu));
                //@ take_take(new_left_len, old_left_len, lv_mu);
                //@ mu_vals_length(take(old_left_len, lv_mu));
                //@ foreach_split_at::<V>(new_left_len, mu_vals(take(old_left_len, lv_mu)), own::<V>(t));
                //@ open foreach(nil, own::<V>(t));

                //@ open_points_to(&left_node);
                //@ open_points_to(&right_node);
                match (left_node.force(), right_node.force()) {
                    (ForceResult::Internal(mut left_in), ForceResult::Internal(mut right_in)) => {
                        //@ open NodeTail::<K, V>(t, alloc_id, lp, h_val, lpar, lpidx_mu, lpidx, old_left_len, ls);
                        //@ open NodeTail::<K, V>(t, alloc_id, rp, h_val, rpar, rpidx_mu, rpidx, 0, rs);
                        //@ let lp_in = lp as *btree::node::InternalNode<K, V>;
                        //@ let rp_in = rp as *btree::node::InternalNode<K, V>;
                        //@ assert (*(lp_in)).edges[..12] |-> ?le_mu;
                        //@ assert (*(rp_in)).edges[..12] |-> ?re_mu;
                        //@ assert Subtrees::<K, V>(t, alloc_id, mu_vals(take(old_left_len + 1, le_mu)), h_val - 1, std::option::Option::Some(std::ptr::NonNull::new(lp_in)), 0, ?lchildren);
                        //@ assert Subtrees::<K, V>(t, alloc_id, mu_vals(take(1, re_mu)), h_val - 1, std::option::Option::Some(std::ptr::NonNull::new(rp_in)), 0, ?rchildren);
                        //@ close LeafFields::<K, V>(lp, lpar, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                        //@ close InternalFields::<K, V>(lp_in, lpar, lpidx_mu, new_left_len as u16, lk_mu, lv_mu, le_mu);
                        //@ close_points_to(&left_in);
                        let src_e = &mut *left_in.edge_area_mut/*@::<'a, K, V, std::ops::Range<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(new_left_len + 1..old_left_len + 1);
                        //@ close LeafFields::<K, V>(rp, rpar, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1);
                        //@ close InternalFields::<K, V>(rp_in, rpar, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1, re_mu);
                        //@ close_points_to(&right_in);
                        let dst_e = &mut *right_in.edge_area_mut/*@::<'a, K, V, std::ops::Range<usize>, [std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>], 'a>@*/(1..new_right_len + 1);
                        //@ open InternalFields::<K, V>(lp_in, lpar, lpidx_mu, new_left_len as u16, lk_mu, lv_mu, le_mu);
                        //@ open InternalFields::<K, V>(rp_in, rpar, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1, re_mu);
                        //@ close exists::<pair<pair<*std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, usize>, pair<*std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, usize>>>(pair(pair((&(*lp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, new_left_len + 1), pair((&(*rp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 1)));
                        move_to_slice_in_arrays({ src_e }, { dst_e });
                        //@ assert array::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>((&(*rp_in).edges) as *std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>, 12, ?re_mu1);
                        //@ drop_take(new_left_len + 1, new_right_len, le_mu);
                        //@ length_drop(new_left_len + 1, le_mu);
                        //@ length_take(new_right_len, drop(new_left_len + 1, le_mu));
                        //@ let re_pref = append(take(1, re_mu), take(new_right_len, drop(new_left_len + 1, le_mu)));
                        //@ append_assoc(take(1, re_mu), take(new_right_len, drop(new_left_len + 1, le_mu)), drop(new_right_len + 1, re_mu));
                        //@ take_append_l(new_right_len + 1, re_pref, drop(new_right_len + 1, re_mu));
                        //@ all_init_take_drop(new_left_len + 1, take(old_left_len + 1, le_mu));
                        //@ take_take(new_left_len + 1, old_left_len + 1, le_mu);
                        //@ all_init_append(take(1, re_mu), take(new_right_len, drop(new_left_len + 1, le_mu)));
                        //@ mu_vals_length(take(old_left_len + 1, le_mu));
                        //@ mu_vals_length(take(1, re_mu));
                        //@ drop_append(1, mu_vals(take(1, re_mu)), mu_vals(take(new_right_len, drop(new_left_len + 1, le_mu))));
                        //@ subtrees_split::<K, V>(mu_vals(take(old_left_len + 1, le_mu)), lchildren, new_left_len + 1);
                        //@ subtrees_to_unlinked::<K, V>(drop(new_left_len + 1, mu_vals(take(old_left_len + 1, le_mu))), drop(new_left_len + 1, lchildren));
                        //@ open LeafFields::<K, V>(rp, rpar, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1);
                        right_in.correct_childrens_parent_links_range/*@::<'a, K, V, 'a>@*/(1..new_right_len + 1);
                        //@ subtrees_join::<K, V>(mu_vals(take(1, re_mu)), rchildren, mu_vals(take(new_right_len, drop(new_left_len + 1, le_mu))), drop(new_left_len + 1, lchildren));
                        //@ close LeafFields::<K, V>(rp, rpar, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1);
                        //@ close InternalFields::<K, V>(rp_in, rpar, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1, re_mu1);
                        //@ close NodeMem::<K, V>(t, alloc_id, rp, h_val, rpar, rpidx, new_right_len, rk_mu1, rv_mu1, re_mu1);
                        //@ close Subtree::<K, V>(t, alloc_id, rp, h_val, rpar, rpidx, b_internal(rp, new_right_len, append(rchildren, drop(new_left_len + 1, lchildren))));
                        //@ close InternalFields::<K, V>(lp_in, lpar, lpidx_mu, new_left_len as u16, lk_mu, lv_mu, le_mu);
                        //@ close NodeMem::<K, V>(t, alloc_id, lp, h_val, lpar, lpidx, new_left_len, lk_mu, lv_mu, le_mu);
                        //@ close Subtree::<K, V>(t, alloc_id, lp, h_val, lpar, lpidx, b_internal(lp, new_left_len, take(new_left_len + 1, lchildren)));
                        //@ open_points_to(&left_in);
                        //@ open_points_to(&right_in);
                    }
                    (ForceResult::Leaf(_), ForceResult::Leaf(_)) => {
                        //@ open NodeTail::<K, V>(t, alloc_id, lp, 0, lpar, lpidx_mu, lpidx, old_left_len, ls);
                        //@ open NodeTail::<K, V>(t, alloc_id, rp, 0, rpar, rpidx_mu, rpidx, 0, rs);
                        //@ close LeafFields::<K, V>(lp, lpar, lpidx_mu, new_left_len as u16, lk_mu, lv_mu);
                        //@ close NodeMem::<K, V>(t, alloc_id, lp, 0, lpar, lpidx, new_left_len, lk_mu, lv_mu, []);
                        //@ close Subtree::<K, V>(t, alloc_id, lp, 0, lpar, lpidx, b_leaf(lp, new_left_len));
                        //@ close LeafFields::<K, V>(rp, rpar, rpidx_mu, new_right_len as u16, rk_mu1, rv_mu1);
                        //@ close NodeMem::<K, V>(t, alloc_id, rp, 0, rpar, rpidx, new_right_len, rk_mu1, rv_mu1, []);
                        //@ close Subtree::<K, V>(t, alloc_id, rp, 0, rpar, rpidx, b_leaf(rp, new_right_len));
                    }
                    _ => unreachable!(), //~allow_dead_code
                }
            } else {
                //@ close LeafFields::<K, V>(lp, lpar, lpidx_mu, old_left_len as u16, lk_mu, lv_mu);
                //@ close_node_leaf_part::<K, V>(t, alloc_id, lp, h_val, lpar, lpidx_mu, lpidx, old_left_len, lk_mu, lv_mu, ls);
                //@ close LeafFields::<K, V>(rp, rpar, rpidx_mu, 0, rk_mu, rv_mu);
                //@ close_node_leaf_part::<K, V>(t, alloc_id, rp, h_val, rpar, rpidx_mu, rpidx, 0, rk_mu, rv_mu, rs);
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
    pub(super) fn forget_node_type(self) -> SplitResult<'a, K, V, marker::LeafOrInternal>
    /*@
    req true;
    @*/
    /*@
    ens result.left.height == self.left.height &*& result.left.node == self.left.node &*&
        result.kv == self.kv &*&
        result.right.height == self.right.height &*& result.right.node == self.right.node;
    @*/
    {
        SplitResult { left: self.left.forget_type(), kv: self.kv, right: self.right.forget_type() }
    }
}

impl<'a, K, V> SplitResult<'a, K, V, marker::Internal> {
    pub(super) fn forget_node_type(self) -> SplitResult<'a, K, V, marker::LeafOrInternal>
    /*@
    req true;
    @*/
    /*@
    ens result.left.height == self.left.height &*& result.left.node == self.left.node &*&
        result.kv == self.kv &*&
        result.right.height == self.right.height &*& result.right.node == self.right.node;
    @*/
    {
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
/*@
req array::<std::mem::MaybeUninit<T>>((slice as *std::mem::MaybeUninit<T>), slice.len(), ?ms) &*&
    idx < slice.len() &*& slice.len() <= isize::MAX;
@*/
/*@
ens array::<std::mem::MaybeUninit<T>>(
        (slice as *std::mem::MaybeUninit<T>),
        slice.len(),
        append(take(idx, ms), cons(std::mem::MaybeUninit::new(val), take(slice.len() - idx - 1, drop(idx, ms)))));
@*/
{
    let len = slice.len();
    if cfg!(debug_assertions) { //~allow_dead_code
        assert!(len > idx); //~allow_dead_code
    }
    let slice_ptr = slice.as_mut_ptr();
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    //@ std::type_size_align_multiple::<T>();
    //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, idx);
    // ignore-tidy-undocumented-unsafe
    unsafe {
        if len > idx + 1 {
            //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, idx + 1);
    //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, len - 1);
            //@ array_split::<std::mem::MaybeUninit<T>>(slice_ptr, idx);
            //@ let tail = drop(idx, ms);
            //@ array_split::<std::mem::MaybeUninit<T>>(slice_ptr + idx, len - idx - 1);
            //@ let moved = take(len - idx - 1, tail);
            //@ let bs = array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr + idx, len - idx - 1);
            //@ array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr + (len - 1), 1);
            //@ close exists::<option<isize>>(some(1));
            ptr::copy(slice_ptr.add(idx), slice_ptr.add(idx + 1), len - idx - 1);
            //@ u8s_to_array_enc::<std::mem::MaybeUninit<T>>(moved, slice_ptr + idx + 1);
            //@ u8s__to_array_::<std::mem::MaybeUninit<T>>(slice_ptr + idx, 1);
            //@ open array_::<std::mem::MaybeUninit<T>>(slice_ptr + idx, 1, _);
            //@ open array_::<std::mem::MaybeUninit<T>>(slice_ptr + idx + 1, 0, _);
            //@ std::mem::MaybeUninit__to_MaybeUninit::<T>(slice_ptr + idx);
        }
        //@ if len <= idx + 1 { array_elem_get::<std::mem::MaybeUninit<T>>(slice_ptr, len, idx); }
        (*slice_ptr.add(idx)).write(val);
        //@ array_elem_put::<std::mem::MaybeUninit<T>>(slice_ptr, idx, take(idx, ms), std::mem::MaybeUninit::new(val), take(len - idx - 1, drop(idx, ms)));
    }
}

/// Removes and returns a value from a slice of all initialized elements, leaving behind one
/// trailing uninitialized element.
///
/// # Safety
/// The slice has more than `idx` elements.
unsafe fn slice_remove<T>(slice: &mut [MaybeUninit<T>], idx: usize) -> T
/*@
req array::<std::mem::MaybeUninit<T>>((slice as *std::mem::MaybeUninit<T>), slice.len(), ?ms) &*&
    idx < slice.len() &*& slice.len() <= isize::MAX &*& nth(idx, ms).inner() == some(?val_ret);
@*/
/*@
ens result == val_ret &*&
    array::<std::mem::MaybeUninit<T>>((slice as *std::mem::MaybeUninit<T>), slice.len(), ?ms1) &*&
    take(slice.len() - 1, ms1) == append(take(idx, ms), drop(idx + 1, ms));
@*/
{
    let len = slice.len();
    if cfg!(debug_assertions) { //~allow_dead_code
        assert!(idx < len); //~allow_dead_code
    }
    let slice_ptr = slice.as_mut_ptr();
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    //@ std::type_size_align_multiple::<T>();
    //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, idx);
    //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, idx + 1);
    //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, len - 1);
    //@ array_elem_get::<std::mem::MaybeUninit<T>>(slice_ptr, len, idx);
    // ignore-tidy-undocumented-unsafe
    unsafe {
        //@ let elem_ref = precreate_ref(slice_ptr + idx);
        //@ init_ref_readonly(elem_ref, 1/2);
        let ret = (*slice_ptr.add(idx)).assume_init_read();
        //@ end_ref_readonly(elem_ref);
        //@ let moved = drop(idx + 1, ms);
        //@ let bs = array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr + idx + 1, len - idx - 1);
        //@ close array::<std::mem::MaybeUninit<T>>(slice_ptr + idx + 1, 0, nil);
        //@ close array::<std::mem::MaybeUninit<T>>(slice_ptr + idx, 1, cons(nth(idx, ms), nil));
        //@ array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr + idx, 1);
        //@ close exists::<option<isize>>(some(-1));
        ptr::copy(slice_ptr.add(idx + 1), slice_ptr.add(idx), len - idx - 1);
        //@ u8s_to_array_enc::<std::mem::MaybeUninit<T>>(moved, slice_ptr + idx);
        //@ u8s__to_array_::<std::mem::MaybeUninit<T>>(slice_ptr + (len - 1), 1);
        //@ std::mem::array__MaybeUninit_to_array_MaybeUninit::<T>(slice_ptr + (len - 1));
        //@ array_join::<std::mem::MaybeUninit<T>>(slice_ptr);
        //@ assert array::<std::mem::MaybeUninit<T>>(slice_ptr, len - 1, ?pref);
        //@ assert array::<std::mem::MaybeUninit<T>>(slice_ptr + (len - 1), 1, ?suf);
        //@ array_join::<std::mem::MaybeUninit<T>>(slice_ptr);
        //@ take_append_l(len - 1, pref, suf);
        ret
    }
}

/// Shifts the elements in a slice `distance` positions to the left.
///
/// # Safety
/// The slice has at least `distance` elements.
unsafe fn slice_shl<T>(slice: &mut [MaybeUninit<T>], distance: usize)
/*@
req array::<std::mem::MaybeUninit<T>>((slice as *std::mem::MaybeUninit<T>), slice.len(), ?ms) &*&
    distance <= slice.len() &*& slice.len() <= isize::MAX;
@*/
/*@
ens array::<std::mem::MaybeUninit<T>>((slice as *std::mem::MaybeUninit<T>), slice.len(), ?ms1) &*&
    take(slice.len() - distance, ms1) == drop(distance, ms);
@*/
{
    let slice_ptr = slice.as_mut_ptr();
    //@ let len = slice.len();
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    //@ std::type_size_align_multiple::<T>();
    //@ let count = len - distance;
    //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, 0);
    //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, distance);
    //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, count);
    //@ let moved = drop(distance, ms);
    /*@
    if distance == 0 {
        array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr, len);
        close exists::<option<isize>>(some(0));
    } else if distance >= count {
        array_split::<std::mem::MaybeUninit<T>>(slice_ptr, distance);
        array_split::<std::mem::MaybeUninit<T>>(slice_ptr, count);
        array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr + distance, count);
        array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr, count);
        close exists::<option<isize>>(none);
    } else {
        array_split::<std::mem::MaybeUninit<T>>(slice_ptr, distance);
        array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr + distance, count);
        array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr, distance);
        close exists::<option<isize>>(some(-distance));
    }
    @*/
    // ignore-tidy-undocumented-unsafe
    unsafe {
        ptr::copy(slice_ptr.add(distance), slice_ptr, slice.len() - distance);
    }
    /*@
    if distance == 0 {
        u8s_to_array_enc::<std::mem::MaybeUninit<T>>(ms, slice_ptr);
    } else if distance >= count {
        u8s_to_array_enc::<std::mem::MaybeUninit<T>>(moved, slice_ptr);
        u8s_to_array_enc::<std::mem::MaybeUninit<T>>(moved, slice_ptr + distance);
        array_join::<std::mem::MaybeUninit<T>>(slice_ptr + count);
        assert array::<std::mem::MaybeUninit<T>>(slice_ptr + count, distance, ?suf);
        array_join::<std::mem::MaybeUninit<T>>(slice_ptr);
        take_append_l(count, moved, suf);
    } else {
        u8s_to_array_enc::<std::mem::MaybeUninit<T>>(moved, slice_ptr);
        u8s__to_array_::<std::mem::MaybeUninit<T>>(slice_ptr + count, distance);
        std::mem::array__MaybeUninit_to_array_MaybeUninit::<T>(slice_ptr + count);
        assert array::<std::mem::MaybeUninit<T>>(slice_ptr + count, distance, ?suf);
        array_join::<std::mem::MaybeUninit<T>>(slice_ptr);
        take_append_l(count, moved, suf);
    }
    @*/
}

/// Shifts the elements in a slice `distance` positions to the right.
///
/// # Safety
/// The slice has at least `distance` elements.
unsafe fn slice_shr<T>(slice: &mut [MaybeUninit<T>], distance: usize)
/*@
req array::<std::mem::MaybeUninit<T>>((slice as *std::mem::MaybeUninit<T>), slice.len(), ?ms) &*&
    distance <= slice.len() &*& slice.len() <= isize::MAX;
@*/
/*@
ens array::<std::mem::MaybeUninit<T>>((slice as *std::mem::MaybeUninit<T>), slice.len(), ?ms1) &*&
    drop(distance, ms1) == take(slice.len() - distance, ms);
@*/
{
    let slice_ptr = slice.as_mut_ptr();
    //@ let len = slice.len();
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    //@ std::type_size_align_multiple::<T>();
    //@ let count = len - distance;
    //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, 0);
    //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, distance);
    //@ ptr_within_limits_array_subrange::<std::mem::MaybeUninit<T>>(slice_ptr, len, count);
    //@ let moved = take(count, ms);
    /*@
    if distance == 0 {
        array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr, len);
        close exists::<option<isize>>(some(0));
    } else if distance >= count {
        array_split::<std::mem::MaybeUninit<T>>(slice_ptr, distance);
        array_split::<std::mem::MaybeUninit<T>>(slice_ptr, count);
        take_take(count, distance, ms);
        array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr, count);
        array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr + distance, count);
        close exists::<option<isize>>(none);
    } else {
        array_split::<std::mem::MaybeUninit<T>>(slice_ptr, count);
        array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr, count);
        array_to_u8s_enc::<std::mem::MaybeUninit<T>>(slice_ptr + count, distance);
        close exists::<option<isize>>(some(distance));
    }
    @*/
    // ignore-tidy-undocumented-unsafe
    unsafe {
        ptr::copy(slice_ptr, slice_ptr.add(distance), slice.len() - distance);
    }
    /*@
    if distance == 0 {
        u8s_to_array_enc::<std::mem::MaybeUninit<T>>(ms, slice_ptr);
    } else if distance >= count {
        u8s_to_array_enc::<std::mem::MaybeUninit<T>>(moved, slice_ptr);
        u8s_to_array_enc::<std::mem::MaybeUninit<T>>(moved, slice_ptr + distance);
        array_join::<std::mem::MaybeUninit<T>>(slice_ptr);
        assert array::<std::mem::MaybeUninit<T>>(slice_ptr, distance, ?pref);
        array_join::<std::mem::MaybeUninit<T>>(slice_ptr);
        drop_append(distance, pref, moved);
    } else {
        u8s_to_array_enc::<std::mem::MaybeUninit<T>>(moved, slice_ptr + distance);
        u8s__to_array_::<std::mem::MaybeUninit<T>>(slice_ptr, distance);
        std::mem::array__MaybeUninit_to_array_MaybeUninit::<T>(slice_ptr);
        assert array::<std::mem::MaybeUninit<T>>(slice_ptr, distance, ?pref);
        array_join::<std::mem::MaybeUninit<T>>(slice_ptr);
        drop_append(distance, pref, moved);
    }
    @*/
}

/// Moves all values from a slice of initialized elements to a slice
/// of uninitialized elements, leaving behind `src` as all uninitialized.
/// Works like `dst.copy_from_slice(src)` but does not require `T` to be `Copy`.
fn move_to_slice<T>(src: &mut [MaybeUninit<T>], dst: &mut [MaybeUninit<T>])
/*@
req array::<std::mem::MaybeUninit<T>>((src as *std::mem::MaybeUninit<T>), src.len(), ?ms) &*&
    array::<std::mem::MaybeUninit<T>>((dst as *std::mem::MaybeUninit<T>), dst.len(), _);
@*/
/*@
ens src.len() == dst.len() &*&
    array::<std::mem::MaybeUninit<T>>((src as *std::mem::MaybeUninit<T>), src.len(), ms) &*&
    array::<std::mem::MaybeUninit<T>>((dst as *std::mem::MaybeUninit<T>), dst.len(), ms);
@*/
/*@
safety_proof {
    assert array::<std::mem::MaybeUninit<T>>((src as *std::mem::MaybeUninit<T>), src.len(), ?src_ms);
    assert array::<std::mem::MaybeUninit<T>>((dst as *std::mem::MaybeUninit<T>), dst.len(), ?dst_ms);
    call();
    foreach_MaybeUninit_own_drop::<T>(_t, dst_ms);
    foreach_MaybeUninit_own_intro::<T>(_t, src_ms);
}
@*/
{
    assert!(src.len() == dst.len());
    // ignore-tidy-undocumented-unsafe
    unsafe {
        //@ array_to_array_::<std::mem::MaybeUninit<T>>(dst as *std::mem::MaybeUninit<T>);
        ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr(), src.len());
    }
}

unsafe fn slice_remove_in_array<T>(slice: &mut [MaybeUninit<T>], idx: usize) -> T
/*@
req array::<std::mem::MaybeUninit<T>>(slice as *std::mem::MaybeUninit<T>, ?cap, ?arr) &*&
    0 <= idx &*& idx < slice.len() &*& slice.len() <= cap &*& cap <= isize::MAX &*&
    nth(idx, arr).inner() == some(?val_ret);
@*/
/*@
ens result == val_ret &*&
    array::<std::mem::MaybeUninit<T>>(slice as *std::mem::MaybeUninit<T>, cap, ?arr1) &*&
    take(slice.len() - 1, arr1) == append(take(idx, take(slice.len(), arr)), drop(idx + 1, take(slice.len(), arr)));
@*/
{
    //@ let p = slice as *std::mem::MaybeUninit<T>;
    //@ let len = slice.len();
    //@ array_split::<std::mem::MaybeUninit<T>>(p, len);
    //@ nth_take(idx, len, arr);
    let ret = unsafe { slice_remove({ slice }, idx) };
    //@ assert array::<std::mem::MaybeUninit<T>>(p, len, ?pref);
    //@ assert array::<std::mem::MaybeUninit<T>>(p + len, cap - len, ?suf);
    //@ array_join::<std::mem::MaybeUninit<T>>(p);
    //@ take_append_l(len - 1, pref, suf);
    ret
}

fn write_in_array<T>(slot: &mut MaybeUninit<T>, val: T)
/*@
req exists::<pair<*std::mem::MaybeUninit<T>, usize>>(pair(?base, ?idx)) &*&
    array::<std::mem::MaybeUninit<T>>(base, ?cap, ?arr) &*&
    0 <= idx &*& idx < cap &*& cap <= isize::MAX &*&
    slot == base + idx;
@*/
/*@
ens array::<std::mem::MaybeUninit<T>>(base, cap, append(take(idx, arr), cons(std::mem::MaybeUninit::new(val), drop(idx + 1, arr))));
@*/
{
    //@ open exists::<pair<*std::mem::MaybeUninit<T>, usize>>(_);
    //@ array_elem_get::<std::mem::MaybeUninit<T>>(base, cap, idx);
    slot.write(val);
    //@ array_elem_put::<std::mem::MaybeUninit<T>>(base, idx, take(idx, arr), std::mem::MaybeUninit::new(val), drop(idx + 1, arr));
}

fn move_to_slice_in_arrays<T>(src: &mut [MaybeUninit<T>], dst: &mut [MaybeUninit<T>])
/*@
req exists::<pair<pair<*std::mem::MaybeUninit<T>, usize>, pair<*std::mem::MaybeUninit<T>, usize>>>(pair(pair(?src_base, ?src_off), pair(?dst_base, ?dst_off))) &*&
    array::<std::mem::MaybeUninit<T>>(src_base, ?src_cap, ?src_arr) &*&
    array::<std::mem::MaybeUninit<T>>(dst_base, ?dst_cap, ?dst_arr) &*&
    0 <= src.len() &*& src.len() == dst.len() &*&
    0 <= src_off &*& src_off + src.len() <= src_cap &*& src_cap <= isize::MAX &*&
    0 <= dst_off &*& dst_off + dst.len() <= dst_cap &*& dst_cap <= isize::MAX &*&
    (src as *std::mem::MaybeUninit<T>) == src_base + src_off &*&
    (dst as *std::mem::MaybeUninit<T>) == dst_base + dst_off;
@*/
/*@
ens array::<std::mem::MaybeUninit<T>>(src_base, src_cap, src_arr) &*&
    array::<std::mem::MaybeUninit<T>>(dst_base, dst_cap, append(take(dst_off, dst_arr), append(take(src.len(), drop(src_off, src_arr)), drop(dst_off + dst.len(), dst_arr))));
@*/
{
    //@ open exists::<pair<pair<*std::mem::MaybeUninit<T>, usize>, pair<*std::mem::MaybeUninit<T>, usize>>>(_);
    //@ let n = src.len();
    //@ array_split::<std::mem::MaybeUninit<T>>(src_base, src_off + n);
    //@ array_split::<std::mem::MaybeUninit<T>>(src_base, src_off);
    //@ array_split::<std::mem::MaybeUninit<T>>(dst_base, dst_off + n);
    //@ array_split::<std::mem::MaybeUninit<T>>(dst_base, dst_off);
    //@ drop_take(src_off, n, src_arr);
    //@ take_take(src_off, src_off + n, src_arr);
    //@ take_take(dst_off, dst_off + n, dst_arr);
    move_to_slice({ src }, { dst });
    //@ array_join::<std::mem::MaybeUninit<T>>(src_base);
    //@ array_join::<std::mem::MaybeUninit<T>>(src_base);
    //@ append_take_drop_n(take(src_off + n, src_arr), src_off);
    //@ append_take_drop_n(src_arr, src_off + n);
    //@ array_join::<std::mem::MaybeUninit<T>>(dst_base);
    //@ array_join::<std::mem::MaybeUninit<T>>(dst_base);
    //@ append_assoc(take(dst_off, dst_arr), take(n, drop(src_off, src_arr)), drop(dst_off + n, dst_arr));
}

unsafe fn slice_shr_in_array<T>(slice: &mut [MaybeUninit<T>], distance: usize)
/*@
req array::<std::mem::MaybeUninit<T>>(slice as *std::mem::MaybeUninit<T>, ?cap, ?arr) &*&
    0 <= distance &*& distance <= slice.len() &*& slice.len() <= cap &*& cap <= isize::MAX;
@*/
/*@
ens array::<std::mem::MaybeUninit<T>>(slice as *std::mem::MaybeUninit<T>, cap, ?arr1) &*&
    drop(distance, take(slice.len(), arr1)) == take(slice.len() - distance, arr);
@*/
{
    //@ let p = slice as *std::mem::MaybeUninit<T>;
    //@ let len = slice.len();
    //@ array_split::<std::mem::MaybeUninit<T>>(p, len);
    unsafe { slice_shr({ slice }, distance); }
    //@ assert array::<std::mem::MaybeUninit<T>>(p, len, ?pref);
    //@ assert array::<std::mem::MaybeUninit<T>>(p + len, cap - len, ?suf);
    //@ array_join::<std::mem::MaybeUninit<T>>(p);
    //@ take_append_l(len, pref, suf);
    //@ take_take(len - distance, len, arr);
}

unsafe fn slice_shl_in_array<T>(slice: &mut [MaybeUninit<T>], distance: usize)
/*@
req array::<std::mem::MaybeUninit<T>>(slice as *std::mem::MaybeUninit<T>, ?cap, ?arr) &*&
    0 <= distance &*& distance <= slice.len() &*& slice.len() <= cap &*& cap <= isize::MAX;
@*/
/*@
ens array::<std::mem::MaybeUninit<T>>(slice as *std::mem::MaybeUninit<T>, cap, ?arr1) &*&
    take(slice.len() - distance, arr1) == take(slice.len() - distance, drop(distance, arr));
@*/
{
    //@ let p = slice as *std::mem::MaybeUninit<T>;
    //@ let len = slice.len();
    //@ array_split::<std::mem::MaybeUninit<T>>(p, len);
    unsafe { slice_shl({ slice }, distance); }
    //@ assert array::<std::mem::MaybeUninit<T>>(p, len, ?pref);
    //@ assert array::<std::mem::MaybeUninit<T>>(p + len, cap - len, ?suf);
    //@ array_join::<std::mem::MaybeUninit<T>>(p);
    //@ take_append_l(len - distance, pref, suf);
    //@ drop_take(distance, len - distance, arr);
}

#[cfg(test)]
mod tests;
