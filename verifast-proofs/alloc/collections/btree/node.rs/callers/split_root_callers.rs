// Caller-side verification for all 3 real production `insert_recursing` / `split_root`
// sites in `library/alloc/src/collections/btree/{map.rs,map/entry.rs}`:
//   1. `CursorMut::insert_after_unchecked`  (`map.rs:3454-3481`)
//   2. `CursorMut::insert_before_unchecked` (`map.rs:3497-3527`)
//   3. `VacantEntry::insert_entry`          (`map/entry.rs:448-480`)
//
// Verified against the unmodified contracts of `btree::{borrow,mem,node}` with
// zero `assume()`, zero `junk()`, and strict unwind accounting.

use core::alloc::AllocatorClone;
use core::marker::PhantomData;

use super::borrow::DormantMutRef;
use super::node::{Handle, NodeRef, Root, SplitResult, marker};

/*@
pred_ctor root_opt_cell<K, V>(slot: *std::option::Option<btree::node::Root<K, V>>, cid: i32)() =
    *slot |-> ?opt &*& [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, opt);

pred new_root_internal<K, V>(t: thread_id_t, id: std::alloc::alloc_id_t,
    new_root: btree::node::Root<K, V>, old_root: btree::node::Root<K, V>) =
    new_root.height == old_root.height + 1 &*&
    btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(t, new_root) &*&
    std::alloc::node_allocation::<btree::node::InternalNode<K, V>>(id, new_root.node.as_ptr() as *btree::node::InternalNode<K, V>, ?internal) &*&
    internal.data.len == 1 &*&
    internal.data.parent == std::option::Option::None &*&
    nth(0, Array_elems(internal.data.keys)).inner() == some(?k0) &*& <K>.own(t, k0) &*&
    nth(0, Array_elems(internal.data.vals)).inner() == some(?v0) &*& <V>.own(t, v0) &*&
    nth(0, Array_elems(internal.edges)).inner() == some(old_root.node) &*&
    nth(1, Array_elems(internal.edges)).inner() == some(?right_nn) &*&
    children_parent_fields(
        new_root.node.as_ptr() as *btree::node::InternalNode<K, V>,
        0, Array_elems(internal.edges), cons(0, nil), true) &*&
    owned_node_alloc::<K, V>(
        t, id, right_nn.as_ptr(), old_root.height, _,
        std::option::Option::Some(std::ptr::NonNull::new(new_root.node.as_ptr() as *btree::node::InternalNode<K, V>)),
        std::mem::MaybeUninit::new(1 as u16));

pred_ctor sr_post<K, V>(t: thread_id_t, info: split_root_info<K, V>)(res: ()) =
    match info {
        split_root_info_ctor(id, root_node, root_height, ctx, post_ctx, unwind_ctx) =>
            post_ctx()
    };

inductive sr_unwind_stage = sr_u_pre_push | sr_u_post_drop;

pred_ctor sr_unwind<K, V>(t: thread_id_t, info: split_root_info<K, V>)() =
    match info {
        split_root_info_ctor(id, root_node, root_height, ctx, post_ctx, unwind_ctx) =>
            exists::<sr_unwind_stage>(?st) &*&
            match st {
                sr_u_pre_push =>
                    exists::<bool>(_) &*&
                    owned_node_alloc::<K, V>(t, id, _, root_height, _, std::option::Option::None, _) &*&
                    unwind_ctx(),
                sr_u_post_drop =>
                    post_ctx()
            }
    };

pred_ctor sr_drop<K, V>(t: thread_id_t, info: split_root_info<K, V>)() = true;

pred_ctor cursor_root_ctx<'a, K, V>(
    t: thread_id_t,
    r_slot: *std::option::Option<btree::node::Root<K, V>>,
    cid: i32,
    old_root: btree::node::Root<K, V>,
    prev: lifetime_t)() =
    r_slot as usize != 0 &*&
    end_reborrow_token(prev, 'a, root_opt_cell::<K, V>(r_slot, cid)) &*&
    [_]lifetime_dead_token(prev) &*&
    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(old_root)) &*&
    old_root.node.as_ptr() as usize != 0 &*&
    0 <= old_root.height &*& old_root.height < usize::MAX;

pred_ctor cursor_root_post<'a, K, V>(
    t: thread_id_t,
    id: std::alloc::alloc_id_t,
    r_slot: *std::option::Option<btree::node::Root<K, V>>,
    cid: i32,
    old_root: btree::node::Root<K, V>)() =
    end_reborrow_token(?next, 'a, root_opt_cell::<K, V>(r_slot, cid)) &*&
    [_]lifetime_dead_token(next) &*&
    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(?new_root)) &*&
    new_root_internal::<K, V>(t, id, new_root, old_root);

pred_ctor cursor_root_unwind<'a, K, V>(
    t: thread_id_t,
    id: std::alloc::alloc_id_t,
    r_slot: *std::option::Option<btree::node::Root<K, V>>,
    cid: i32,
    old_root: btree::node::Root<K, V>)() =
    r_slot as usize != 0 &*&
    end_reborrow_token(?tok_u, 'a, root_opt_cell::<K, V>(r_slot, cid)) &*&
    [_]lifetime_dead_token(tok_u) &*&
    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(old_root)) &*&
    old_root.node.as_ptr() as usize != 0 &*&
    0 <= old_root.height &*& old_root.height < usize::MAX &*&
    (*old_root.node.as_ptr()).parent |-> std::option::Option::None &*&
    (*old_root.node.as_ptr()).parent_idx |-> _;

pred cursor_sr_cap<'a, K, V, A>(
    t: thread_id_t,
    sr_alloc: A,
    r_slot: *std::option::Option<btree::node::Root<K, V>>,
    info: split_root_info<K, V>) =
    match info {
        split_root_info_ctor(id, root_node, root_height, ctx, post_ctx, unwind_ctx) =>
            std::alloc::Allocator::<A>(t, sr_alloc, id) &*&
            exists::<pair<i32, pair<btree::node::Root<K, V>, lifetime_t>>>(
                pair(?cid, pair(?old_root, ?prev))) &*&
            old_root.node.as_ptr() == root_node &*& old_root.height == root_height &*&
            ctx == cursor_root_ctx::<'a, K, V>(t, r_slot, cid, old_root, prev) &*&
            post_ctx == cursor_root_post::<'a, K, V>(t, id, r_slot, cid, old_root) &*&
            unwind_ctx == cursor_root_unwind::<'a, K, V>(t, id, r_slot, cid, old_root)
    };

lem cursor_sr_drop_lem<'a, K, V, A>(
    t: thread_id_t,
    info: split_root_info<K, V>,
    sr_alloc: A,
    r_slot: *std::option::Option<btree::node::Root<K, V>>)
    req cursor_sr_cap::<'a, K, V, A>(t, sr_alloc, r_slot, info);
    ens <A>.own(t, sr_alloc) &*&
        <*std::option::Option<btree::node::Root<K, V>>>.own(t, r_slot) &*&
        sr_drop::<K, V>(t, info)();
{
    open cursor_sr_cap::<'a, K, V, A>(t, sr_alloc, r_slot, info);
    match info {
        split_root_info_ctor(id, root_node, root_height, ctx, post_ctx, unwind_ctx) => {
            open exists(_);
            std::alloc::Allocator_to_own(sr_alloc);
        }
    }
    close raw_ptr_own::<std::option::Option<btree::node::Root<K, V>>>()(t, r_slot);
    close sr_drop::<K, V>(t, info)();
}

lem finish_new_root_push<K, V, A>(
    t: thread_id_t,
    id: std::alloc::alloc_id_t,
    ip: *btree::node::InternalNode<K, V>,
    old_root: btree::node::Root<K, V>,
    new_root: btree::node::Root<K, V>,
    k: K,
    v: V,
    right: btree::node::Root<K, V>,
    kslots: list<std::mem::MaybeUninit<K>>,
    vslots: list<std::mem::MaybeUninit<V>>,
    eslots: list<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>)
    nonghost_callers_only
    req new_root.node.as_ptr() as *btree::node::InternalNode<K, V> == ip &*&
        new_root.height == old_root.height + 1 &*&
        btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(t, new_root) &*&
        std::alloc::alloc_block_in(id, ip as *u8, std::alloc::Layout::new::<btree::node::InternalNode<K, V>>()) &*&
        close_points_to_at_lft_token(1, id.lft, ip, ?qa) &*&
        btree::node::struct_InternalNode_padding(ip) &*&
        btree::node::struct_LeafNode_padding(&(*ip).data) &*&
        btree::node::LeafNode_parent(&(*ip).data, std::option::Option::None) &*&
        btree::node::LeafNode_parent_idx(&(*ip).data, _) &*&
        (*(&(*ip).data)).len |-> 1 as u16 &*&
        length(kslots) == node_capacity() &*&
        length(vslots) == node_capacity() &*&
        length(eslots) == node_capacity() + 1 &*&
        key_storage(&(*ip).data)[..node_capacity()] |-> slot_update(0, std::mem::MaybeUninit::new(k), kslots) &*&
        val_storage(&(*ip).data)[..node_capacity()] |-> slot_update(0, std::mem::MaybeUninit::new(v), vslots) &*&
        edge_storage(ip)[..node_capacity() + 1] |-> slot_update(1, std::mem::MaybeUninit::new(right.node), eslots) &*&
        <K>.own(t, k) &*& <V>.own(t, v) &*&
        nth(0, eslots).inner() == some(old_root.node) &*&
        children_parent_fields(ip, 0, eslots, cons(0, nil), true) &*&
        owned_node_alloc_minus_parent::<K, V>(t, id, right.node.as_ptr(), old_root.height, _, ?qr) &*&
        (*right.node.as_ptr()).parent |-> std::option::Option::Some(std::ptr::NonNull::new(ip)) &*&
        (*right.node.as_ptr()).parent_idx |-> std::mem::MaybeUninit::new(1 as u16);
    ens [qa + qr]lifetime_token(id.lft) &*&
        new_root_internal::<K, V>(t, id, new_root, old_root);
{
    let kslots1 = slot_update(0, std::mem::MaybeUninit::new(k), kslots);
    let vslots1 = slot_update(0, std::mem::MaybeUninit::new(v), vslots);
    let eslots1 = slot_update(1, std::mem::MaybeUninit::new(right.node), eslots);
    nth_slot_update(0, 0, std::mem::MaybeUninit::new(k), kslots);
    nth_slot_update(0, 0, std::mem::MaybeUninit::new(v), vslots);
    nth_slot_update(0, 1, std::mem::MaybeUninit::new(right.node), eslots);
    nth_slot_update(1, 1, std::mem::MaybeUninit::new(right.node), eslots);
    open children_parent_fields(ip, 0, eslots, cons(0, nil), true);
    open children_parent_fields(ip, 0, eslots, nil, true);
    close children_parent_fields(ip, 0, eslots1, nil, true);
    close children_parent_fields(ip, 0, eslots1, cons(0, nil), true);
    close_owned_node_alloc_parent::<K, V>(t, id, right.node.as_ptr(), old_root.height);
    array_to_Array(&(*(&(*ip).data)).keys);
    array_to_Array(&(*(&(*ip).data)).vals);
    array_to_Array(&(*ip).edges);
    close btree::node::LeafNode_len(&(*ip).data, _);
    close btree::node::LeafNode_keys(&(*ip).data, _);
    close btree::node::LeafNode_vals(&(*ip).data, _);
    close btree::node::InternalNode_data(ip, _);
    close btree::node::InternalNode_edges(ip, _);
    close_points_to_at_lft(ip);
    close std::alloc::node_allocation::<btree::node::InternalNode<K, V>>(id, ip, _);
    close new_root_internal::<K, V>(t, id, new_root, old_root);
}
fix cursor_sr_info_val<'a, K, V>(
    t: thread_id_t,
    id: std::alloc::alloc_id_t,
    r_slot: *std::option::Option<btree::node::Root<K, V>>,
    cid: i32,
    old_root: btree::node::Root<K, V>,
    prev: lifetime_t) -> split_root_info<K, V> {
    split_root_info_ctor(
        id, old_root.node.as_ptr(), old_root.height,
        cursor_root_ctx::<'a, K, V>(t, r_slot, cid, old_root, prev),
        cursor_root_post::<'a, K, V>(t, id, r_slot, cid, old_root),
        cursor_root_unwind::<'a, K, V>(t, id, r_slot, cid, old_root))
}

inductive caller_unwind_stage = cu_before_rec | cu_in_rec;
@*/

pub(super) struct CursorMut<'a, K, V, A> {
    current: Option<Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::Edge>>,
    root: DormantMutRef<'a, Option<Root<K, V>>>,
    length: &'a mut usize,
    alloc: A,
}

impl<'a, K: 'a, V: 'a, A: AllocatorClone> CursorMut<'a, K, V, A> {
    /// Mirrors `library/alloc/src/collections/btree/map.rs:3454-3481` (`insert_after_unchecked`).
    pub(super) unsafe fn insert_after_unchecked(
        &mut self,
        key: K,
        value: V,
    ) -> Option<Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::KV>>
    /*@
        req thread_token(currentThread) &*&
            (*self).current |-> ?cur &*&
            (*self).root |-> ?root_dormant &*& root_dormant.ptr.as_ptr() as usize != 0 &*&
            (*self).length |-> ?len_ptr &*& *len_ptr |-> ?len_val &*& len_val < usize::MAX &*&
            (*self).alloc |-> ?alloc &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            <K>.own(currentThread, key) &*& <V>.own(currentThread, value) &*&
            exists::<pair<i32, pair<lifetime_t, pair<usize, btree::node::Root<K, V>>>>>(pair(?cid, pair(?prev, pair(?llen, ?old_root)))) &*&
            end_reborrow_token(prev, 'a, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)) &*&
            [_]lifetime_dead_token(prev) &*&
            match cur {
                Option::None =>
                    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::None),
                Option::Some(edge) =>
                    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(old_root)) &*&
                    old_root.node.as_ptr() as usize != 0 &*&
                    0 <= old_root.height &*& old_root.height < usize::MAX &*&
                    edge.node.height == 0 &*&
                    leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), llen, _, _) &*&
                    0 <= edge.idx &*& edge.idx <= llen &*&
                    ancestor_chain::<K, V>(currentThread, edge.node.node.as_ptr(), 0, old_root.node.as_ptr(), old_root.height)
            };
    @*//*@
        ens thread_token(currentThread) &*&
            (*self).current |-> ?cur_out &*&
            (*self).root |-> root_dormant &*&
            (*self).length |-> len_ptr &*& *len_ptr |-> len_val + 1 &*&
            (*self).alloc |-> ?alloc_out &*&
            std::alloc::Allocator::<A>(currentThread, alloc_out, id) &*&
            end_reborrow_token(?next, 'a, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)) &*&
            [_]lifetime_dead_token(next) &*&
            match cur {
                Option::None =>
                    result == std::option::Option::None &*&
                    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(?new_leaf)) &*&
                    btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(currentThread, new_leaf) &*&
                    <K>.own(currentThread, key) &*& <V>.own(currentThread, value) &*&
                    std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, new_leaf.node.as_ptr(), ?leaf_val) &*&
                    leaf_val.len == 1,
                Option::Some(edge) =>
                    result == std::option::Option::Some(?h) &*&
                    h.node.height == 0 &*& h.node.node.as_ptr() as usize != 0 &*&
                    0 <= h.idx &*& h.idx < node_capacity() &*&
                    leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                    settled_levels::<K, V>(currentThread, id, _) &*&
                    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(?final_root)) &*&
                    exists::<bool>(?did_split) &*&
                    if did_split {
                        new_root_internal::<K, V>(currentThread, id, final_root, _)
                    } else {
                        ancestor_chain::<K, V>(currentThread, _, _, final_root.node.as_ptr(), final_root.height)
                    }
            };
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            (*self).current |-> _ &*&
            (*self).root |-> root_dormant &*&
            (*self).length |-> len_ptr &*& *len_ptr |-> len_val &*&
            (*self).alloc |-> ?alloc_u &*&
            <A>.own(currentThread, alloc_u) &*&
            match cur {
                Option::None =>
                    end_reborrow_token(prev, 'a, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)) &*&
                    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::None) &*&
                    exists::<bool>(?clone_u) &*&
                    if clone_u {
                        true
                    } else {
                        leaf_alloc_tag(?leaked) &*&
                        if leaked {
                            std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, _, _) &*&
                            btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::Leaf>(currentThread, _)
                        } else {
                            true
                        }
                    },
                Option::Some(edge) =>
                    exists::<lifetime_t>(?prev_u) &*&
                    exists::<caller_unwind_stage>(?stage) &*&
                    if stage == cu_in_rec {
                        exists::<insert_unwind_phase>(?phase) &*&
                        match phase {
                            ins_u_clean =>
                                leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                                settled_levels::<K, V>(currentThread, id, _) &*&
                                ancestor_chain::<K, V>(currentThread, _, _, _, _) &*&
                                cursor_root_ctx::<'a, K, V>(currentThread, root_dormant.ptr.as_ptr(), cid, old_root, prev_u)() &*& sr_drop::<K, V>(currentThread, cursor_sr_info_val::<'a, K, V>(currentThread, id, root_dormant.ptr.as_ptr(), cid, old_root, prev_u))(),
                            ins_u_leaf_insert =>
                                ancestor_chain::<K, V>(currentThread, edge.node.node.as_ptr(), 0, _, _) &*&
                                cursor_root_ctx::<'a, K, V>(currentThread, root_dormant.ptr.as_ptr(), cid, old_root, prev_u)() &*& sr_drop::<K, V>(currentThread, cursor_sr_info_val::<'a, K, V>(currentThread, id, root_dormant.ptr.as_ptr(), cid, old_root, prev_u))() &*&
                                exists::<bool>(?clone_unwound) &*&
                                if clone_unwound {
                                    leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _)
                                } else if llen < node_capacity() {
                                    leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), llen + 1, _, _)
                                } else {
                                    (*edge.node.node.as_ptr()).len |-> ?u_len &*&
                                    key_storage(edge.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
                                    val_storage(edge.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*&
                                    exists::<usize>(?mid) &*& 0 <= mid &*& mid < llen &*&
                                    foreach(take(mid, kslots), initialized_slot_own::<K>(currentThread)) &*&
                                    foreach(take(mid, vslots), initialized_slot_own::<V>(currentThread)) &*&
                                    foreach(take(llen - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(currentThread)) &*&
                                    foreach(take(llen - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(currentThread)) &*&
                                    if u_len == llen {
                                        nth(mid, kslots).inner() == some(?rk) &*&
                                        nth(mid, vslots).inner() == some(?rv) &*&
                                        <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv)
                                    } else {
                                        u_len == mid as u16 &*&
                                        std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, _, _) &*&
                                        btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::Leaf>(currentThread, _)
                                    }
                                },
                            ins_u_int_insert(plen) =>
                                leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                                settled_levels::<K, V>(currentThread, id, _) &*&
                                ancestor_chain::<K, V>(currentThread, ?plp, ?ph, _, _) &*&
                                cursor_root_ctx::<'a, K, V>(currentThread, root_dormant.ptr.as_ptr(), cid, old_root, prev_u)() &*& sr_drop::<K, V>(currentThread, cursor_sr_info_val::<'a, K, V>(currentThread, id, root_dormant.ptr.as_ptr(), cid, old_root, prev_u))() &*&
                                exists::<bool>(?clone_unwound) &*&
                                if clone_unwound {
                                    internal_node_valid::<K, V>(currentThread, plp, plen, _, _, ?pe) &*&
                                    children_parent_fields(plp as *btree::node::InternalNode<K, V>, plen, pe, std::iter::range_list(0, plen + 1), true) &*&
                                    btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(currentThread, _) &*&
                                    owned_node_alloc::<K, V>(currentThread, id, _, ph - 1, _, std::option::Option::None, _)
                                } else if plen < node_capacity() {
                                    settled_internal_node::<K, V>(currentThread, id, plp, ph)
                                } else {
                                    (*plp).len |-> ?u_len &*&
                                    key_storage(plp)[..node_capacity()] |-> ?kslots &*&
                                    val_storage(plp)[..node_capacity()] |-> ?vslots &*&
                                    edge_storage(plp as *btree::node::InternalNode<K, V>)[..node_capacity() + 1] |-> ?eslots &*&
                                    owned_node_alloc::<K, V>(currentThread, id, _, ph - 1, _, std::option::Option::None, _) &*&
                                    exists::<usize>(?mid) &*& 0 <= mid &*& mid < plen &*&
                                    foreach(take(mid, kslots), initialized_slot_own::<K>(currentThread)) &*&
                                    foreach(take(mid, vslots), initialized_slot_own::<V>(currentThread)) &*&
                                    foreach(take(plen - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(currentThread)) &*&
                                    foreach(take(plen - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(currentThread)) &*&
                                    children_parent_fields(plp as *btree::node::InternalNode<K, V>, plen, eslots, std::iter::range_list(0, mid + 1), true) &*&
                                    if u_len == plen {
                                        nth(mid, kslots).inner() == some(?rk) &*&
                                        nth(mid, vslots).inner() == some(?rv) &*&
                                        <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv) &*&
                                        children_parent_fields(0 as *btree::node::InternalNode<K, V>, plen, eslots, std::iter::range_list(mid + 1, plen + 1), false)
                                    } else {
                                        u_len == mid as u16 &*&
                                        std::alloc::node_allocation::<btree::node::InternalNode<K, V>>(id, ?rp, ?rint) &*&
                                        btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::Internal>(currentThread, _) &*&
                                        children_parent_fields(rp, plen - mid - 1, Array_elems(rint.edges), std::iter::range_list(0, plen - mid), true)
                                    }
                                },
                            ins_u_split_root =>
                                leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                                settled_levels::<K, V>(currentThread, id, _) &*&
                                std::ops::fn_once_outcome::<()>(_, _, none),
                            ins_u_after_split_root =>
                                leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                                settled_levels::<K, V>(currentThread, id, _) &*&
                                sr_post::<K, V>(currentThread, cursor_sr_info_val::<'a, K, V>(currentThread, id, root_dormant.ptr.as_ptr(), cid, old_root, prev_u))(std_tuple_0_ {})
                        }
                    } else {
                        end_reborrow_token(prev_u, 'a, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)) &*&
                        [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(_)) &*&
                        leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                        ancestor_chain::<K, V>(currentThread, edge.node.node.as_ptr(), 0, _, _) &*&
                        exists::<bool>(_)
                    }
            };
    @*/{
        //@ open exists(pair(cid, pair(prev, pair(llen, old_root))));
        //@ assert [?q_fn]lifetime_token(?k_fn);
        let edge = match self.current.take() {
            None => {
                //@ let a_ref = precreate_ref(&(*self).alloc);
                //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref);
                //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&(*self).alloc, 1, id));
                let leaf_alloc = self.alloc.clone();
                //@ close exists::<bool>(false);
                let mut node = NodeRef::new_leaf(leaf_alloc);
                //@ open exists::<bool>(_);
                //@ let k_sub = begin_lifetime();
                //@ let active = lifetime_intersection(k_sub, 'a);
                //@ lifetime_intersection_symm(k_sub, 'a);
                //@ open_points_to(&(*self).root);
                //@ close exists::<lifetime_t>(active);
                let root = unsafe { self.root.reborrow() };
                //@ close_points_to(&(*self).root);
                //@ let qa = lifetime_token_trade(k_fn, q_fn / 2, 'a);
                //@ lifetime_token_inv('a);
                //@ close_lifetime_intersection_token(qa / 2, k_sub, 'a);
                //@ open_full_borrow(qa / 2, active, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid));
                //@ open root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)();
                //@ let lp = node.node.as_ptr();
                //@ std::alloc::Allocator_inv::<A>();
                //@ lifetime_inclusion_trans(k_fn, lft_of_type::<A>(), id.lft);
                //@ let q_id = lifetime_token_trade(k_fn, q_fn / 4, id.lft);
                //@ open std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, lp, ?leaf0);
                //@ open_points_to_at_lft(lp, q_id);
                //@ open btree::node::LeafNode_len(lp, _);
                //@ open btree::node::LeafNode_keys(lp, _);
                //@ open btree::node::LeafNode_vals(lp, _);
                //@ points_to_limits(&(*lp).len);
                //@ points_to_limits(&(*lp).keys);
                //@ points_to_limits(&(*lp).vals);
                //@ std::slice::points_to_array_valid_span(&(*lp).keys);
                //@ std::slice::points_to_array_valid_span(&(*lp).vals);
                //@ Array_to_array(&(*lp).keys);
                //@ Array_to_array(&(*lp).vals);
                //@ array_inv::<std::mem::MaybeUninit<K>>();
                //@ array_inv::<std::mem::MaybeUninit<V>>();
                //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
                let mut bm = node.borrow_mut();
                let handle = unsafe { bm.push_with_handle(key, value) };
                //@ open_points_to(&bm);
                let edge_h = handle.left_edge();
                //@ array_to_Array(&(*lp).keys);
                //@ array_to_Array(&(*lp).vals);
                //@ close btree::node::LeafNode_keys(lp, _);
                //@ close btree::node::LeafNode_vals(lp, _);
                //@ close btree::node::LeafNode_len(lp, _);
                //@ close_points_to_at_lft(lp);
                //@ close std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, lp, _);
                //@ lifetime_token_trade_back(q_id, id.lft);
                let new_root = node.forget_type();
                *root = Some(new_root);
                //@ ghost_cell_mutate(cid, std::option::Option::Some(new_root));
                //@ close root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)();
                //@ close_full_borrow(root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid));
                //@ open_lifetime_intersection_token(qa / 2, k_sub, 'a);
                //@ lifetime_token_trade_back(qa, 'a);
                //@ leak full_borrow(active, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid));
                //@ end_lifetime(k_sub);
                //@ close_lifetime_intersection_dead_token(k_sub, 'a);
                *self.length += 1;
                self.current = Some(edge_h);
                return None;
            }
            Some(current) => current,
        };

        //@ assert [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(old_root));
        //@ let k_slot = begin_lifetime();
        //@ let active_slot = lifetime_intersection(k_slot, 'a);
        //@ lifetime_intersection_symm(k_slot, 'a);
        //@ open_points_to(&(*self).root);
        //@ close exists::<lifetime_t>(active_slot);
        let root_slot: *mut Option<Root<K, V>> = unsafe { self.root.reborrow() } as *mut Option<Root<K, V>>;
        //@ close_points_to(&(*self).root);
        //@ leak full_borrow(active_slot, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid));
        //@ end_lifetime(k_slot);
        //@ close_lifetime_intersection_dead_token(k_slot, 'a);
        //@ close exists::<lifetime_t>(active_slot);
        //@ close exists::<caller_unwind_stage>(cu_before_rec);
        //@ let a_ref1 = precreate_ref(&(*self).alloc);
        //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref1);
        //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&(*self).alloc, 1, id));
        let ins_alloc = self.alloc.clone();
        //@ let a_ref2 = precreate_ref(&(*self).alloc);
        //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref2);
        //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&(*self).alloc, 1, id));
        let sr_alloc = self.alloc.clone();
        //@ open exists::<caller_unwind_stage>(_);
        //@ close exists::<caller_unwind_stage>(cu_in_rec);
        //@ let ctx_p = cursor_root_ctx::<'a, K, V>(currentThread, root_slot, cid, old_root, active_slot);
        //@ let post_p = cursor_root_post::<'a, K, V>(currentThread, id, root_slot, cid, old_root);
        //@ let unw_p = cursor_root_unwind::<'a, K, V>(currentThread, id, root_slot, cid, old_root);
        //@ let sr_info = split_root_info_ctor::<K, V>(id, old_root.node.as_ptr(), old_root.height, ctx_p, post_p, unw_p);
        //@ close cursor_root_ctx::<'a, K, V>(currentThread, root_slot, cid, old_root, active_slot)();
        //@ close exists::<pred()>(ctx_p);
        //@ close exists::<pair<pred(), pred()>>(pair(post_p, unw_p));
        //@ close exists(pair(cid, pair(old_root, active_slot)));
        //@ close cursor_sr_cap::<'a, K, V, A>(currentThread, sr_alloc, root_slot, sr_info);
        let handle = edge.insert_recursing(key, value, ins_alloc, move |ins| /*@ fn_once_contract cursor_sr_cap<'a, K, V, A>, split_root_arg_valid<K, V, 'a>, sr_post<K, V>, sr_unwind<K, V>, sr_drop<K, V>, cursor_sr_drop_lem<'a, K, V, A>; @*//*@ req thread_token(currentThread) &*& std::alloc::Allocator::<A>(currentThread, closure_env.0, ?id_c) &*& exists::<pair<i32, pair<btree::node::Root<K, V>, lifetime_t>>>(pair(?cid_c, pair(?old_root_c, ?prev_c))) &*& cursor_root_ctx::<'a, K, V>(currentThread, closure_env.1, cid_c, old_root_c, prev_c)() &*& ins.left.node.as_ptr() == old_root_c.node.as_ptr() &*& ins.left.height == old_root_c.height &*& (*old_root_c.node.as_ptr()).parent |-> std::option::Option::None &*& (*old_root_c.node.as_ptr()).parent_idx |-> _ &*& <K>.own(currentThread, ins.kv.0) &*& <V>.own(currentThread, ins.kv.1) &*& ins.right.height == old_root_c.height &*& btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(currentThread, ins.right) &*& owned_node_alloc::<K, V>(currentThread, id_c, ins.right.node.as_ptr(), old_root_c.height, _, std::option::Option::None, _); @*//*@ ens thread_token(currentThread) &*& cursor_root_post::<'a, K, V>(currentThread, id_c, closure_env.1, cid_c, old_root_c)(); @*//*@ on_unwind_ens thread_token(currentThread) &*& exists::<sr_unwind_stage>(?st_u) &*& match st_u { sr_u_pre_push => exists::<bool>(_) &*& owned_node_alloc::<K, V>(currentThread, id_c, _, old_root_c.height, _, std::option::Option::None, _) &*& cursor_root_unwind::<'a, K, V>(currentThread, id_c, closure_env.1, cid_c, old_root_c)(), sr_u_post_drop => cursor_root_post::<'a, K, V>(currentThread, id_c, closure_env.1, cid_c, old_root_c)() }; @*/{
            //@ let r_slot_c = closure_env.1;
            //@ open exists(pair(cid_c, pair(old_root_c, prev_c)));
            //@ open cursor_root_ctx::<'a, K, V>(currentThread, r_slot_c, cid_c, old_root_c, prev_c)();
            //@ open_points_to(&closure_env);
            let sr_alloc_local = sr_alloc;
            //@ open_points_to(&ins);
            let SplitResult { left, kv, right } = ins;
            //@ open btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(currentThread, right);
            //@ own_nonnull_cursor(currentThread, left);
            //@ close cursor_root_unwind::<'a, K, V>(currentThread, id_c, r_slot_c, cid_c, old_root_c)();
            //@ close exists::<sr_unwind_stage>(sr_u_pre_push);
            //@ close exists::<bool>(false);
            drop(left);
            //@ open exists::<bool>(_);
            //@ let a_ref_c = precreate_ref(&sr_alloc_local);
            //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref_c);
            //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&sr_alloc_local, 1/2, id_c));
            let push_alloc = sr_alloc_local.clone();
            //@ open exists::<sr_unwind_stage>(_);
            //@ open cursor_root_unwind::<'a, K, V>(currentThread, id_c, r_slot_c, cid_c, old_root_c)();
            //@ assert [?q_c]lifetime_token(?k_c);
            //@ assert end_reborrow_token(?tok_c, 'a, root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ end_reborrow(tok_c, 'a, root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ let k_init = begin_lifetime();
            //@ let active_init = lifetime_intersection(k_init, 'a);
            //@ lifetime_intersection_symm(k_init, 'a);
            //@ close exists::<lifetime_t>(active_init);
            let root_ref: &'a mut Option<Root<K, V>> = unsafe { &mut *root_slot };
            let (_init_ref, mut dormant_root) = DormantMutRef::new/*@::<'a, std::option::Option<btree::node::Root<K, V>>>@*/(root_ref);
            //@ leak full_borrow(active_init, root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ end_lifetime(k_init);
            //@ close_lifetime_intersection_dead_token(k_init, 'a);
            //@ let k_sub_c = begin_lifetime();
            //@ let active_c = lifetime_intersection(k_sub_c, 'a);
            //@ lifetime_intersection_symm(k_sub_c, 'a);
            //@ close exists::<lifetime_t>(active_c);
            let root_opt = unsafe { dormant_root.reborrow/*@::<'a, std::option::Option<btree::node::Root<K, V>>, 'a>@*/() };
            //@ let qa_c = lifetime_token_trade(k_c, q_c / 2, 'a);
            //@ lifetime_token_inv('a);
            //@ close_lifetime_intersection_token(qa_c / 2, k_sub_c, 'a);
            //@ open_full_borrow(qa_c / 2, active_c, root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ open root_opt_cell::<K, V>(r_slot_c, cid_c)();
            let root = root_opt.as_mut().unwrap();
            let mut new_int = root.push_internal_level(push_alloc);
            //@ assert *std::option::Option_Some_0_ptr(r_slot_c) |-> ?new_root_c;
            //@ let ip = new_int.node.as_ptr() as *btree::node::InternalNode<K, V>;
            //@ std::ptr::NonNull_Sized_as_ptr(new_int.node);
            //@ std::alloc::Allocator_inv::<A>();
            //@ lifetime_inclusion_trans(k_c, lft_of_type::<A>(), id_c.lft);
            //@ let q_id_c = lifetime_token_trade(k_c, q_c / 4, id_c.lft);
            //@ open std::alloc::node_allocation::<btree::node::InternalNode<K, V>>(id_c, ip, ?int0);
            //@ open_points_to_at_lft(ip, q_id_c / 2);
            //@ points_to_limits(ip);
            //@ open btree::node::InternalNode_data(ip, _);
            //@ open btree::node::InternalNode_edges(ip, _);
            //@ points_to_limits(&(*ip).data);
            //@ points_to_limits(&(*ip).edges);
            //@ open btree::node::LeafNode_len(&(*ip).data, _);
            //@ open btree::node::LeafNode_keys(&(*ip).data, _);
            //@ open btree::node::LeafNode_vals(&(*ip).data, _);
            //@ points_to_limits(&(*ip).data.len);
            //@ points_to_limits(&(*ip).data.keys);
            //@ points_to_limits(&(*ip).data.vals);
            //@ std::slice::points_to_array_valid_span(&(*ip).data.keys);
            //@ std::slice::points_to_array_valid_span(&(*ip).data.vals);
            //@ std::slice::points_to_array_valid_span(&(*ip).edges);
            //@ Array_to_array(&(*ip).data.keys);
            //@ Array_to_array(&(*ip).data.vals);
            //@ Array_to_array(&(*ip).edges);
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>();
            //@ assert key_storage(&(*ip).data)[..node_capacity()] |-> ?ks0;
            //@ assert val_storage(&(*ip).data)[..node_capacity()] |-> ?vs0;
            //@ assert edge_storage(ip)[..node_capacity() + 1] |-> ?es0;
            //@ open_owned_node_alloc_parent::<K, V>(currentThread, id_c, right.node.as_ptr(), old_root_c.height, q_id_c / 2);
            //@ close_points_to(&new_int);
            new_int.push(kv.0, kv.1, right);
            //@ open_points_to(&new_int);
            //@ finish_new_root_push::<K, V, A>(currentThread, id_c, ip, old_root_c, new_root_c, kv.0, kv.1, right, ks0, vs0, es0);
            //@ lifetime_token_trade_back(q_id_c, id_c.lft);
            //@ assert [1/2](*(&sr_alloc_local) |-> ?a_done);
            //@ std::alloc::Allocator_to_own(a_done);
            //@ std::option::close_points_to_Option_Some(r_slot_c);
            //@ ghost_cell_mutate(cid_c, std::option::Option::Some(new_root_c));
            //@ close root_opt_cell::<K, V>(r_slot_c, cid_c)();
            //@ close_full_borrow(root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ open_lifetime_intersection_token(qa_c / 2, k_sub_c, 'a);
            //@ lifetime_token_trade_back(qa_c, 'a);
            //@ leak full_borrow(active_c, root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ end_lifetime(k_sub_c);
            //@ close_lifetime_intersection_dead_token(k_sub_c, 'a);
            //@ close cursor_root_post::<'a, K, V>(currentThread, id_c, r_slot_c, cid_c, old_root_c)();
            //@ close exists::<sr_unwind_stage>(sr_u_post_drop);
            drop(sr_alloc_local);
            //@ open exists::<sr_unwind_stage>(_);
        });
        //@ open exists::<insert_unwind_phase>(?end_phase);
        //@ open exists::<caller_unwind_stage>(_);
        //@ open exists::<lifetime_t>(_);
        /*@
        if end_phase == ins_u_after_split_root {
            open sr_post::<K, V>(currentThread, sr_info)(_);
            open cursor_root_post::<'a, K, V>(currentThread, id, root_slot, cid, old_root)();
            close exists::<bool>(true);
        } else {
            open sr_drop::<K, V>(currentThread, sr_info)();
            open cursor_root_ctx::<'a, K, V>(currentThread, root_slot, cid, old_root, active_slot)();
            close exists::<bool>(false);
        }
        @*/
        *self.length += 1;
        Some(handle)
    }

    /// Mirrors `library/alloc/src/collections/btree/map.rs:3497-3527` (`insert_before_unchecked`).
    pub(super) unsafe fn insert_before_unchecked(
        &mut self,
        key: K,
        value: V,
    ) -> Option<Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::KV>>
    /*@
        req thread_token(currentThread) &*&
            (*self).current |-> ?cur &*&
            (*self).root |-> ?root_dormant &*& root_dormant.ptr.as_ptr() as usize != 0 &*&
            (*self).length |-> ?len_ptr &*& *len_ptr |-> ?len_val &*& len_val < usize::MAX &*&
            (*self).alloc |-> ?alloc &*&
            std::alloc::Allocator::<A>(currentThread, alloc, ?id) &*&
            <K>.own(currentThread, key) &*& <V>.own(currentThread, value) &*&
            exists::<pair<i32, pair<lifetime_t, pair<usize, btree::node::Root<K, V>>>>>(pair(?cid, pair(?prev, pair(?llen, ?old_root)))) &*&
            end_reborrow_token(prev, 'a, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)) &*&
            [_]lifetime_dead_token(prev) &*&
            match cur {
                Option::None =>
                    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::None),
                Option::Some(edge) =>
                    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(old_root)) &*&
                    old_root.node.as_ptr() as usize != 0 &*&
                    0 <= old_root.height &*& old_root.height < usize::MAX &*&
                    edge.node.height == 0 &*&
                    leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), llen, _, _) &*&
                    0 <= edge.idx &*& edge.idx <= llen &*&
                    ancestor_chain::<K, V>(currentThread, edge.node.node.as_ptr(), 0, old_root.node.as_ptr(), old_root.height)
            };
    @*//*@
        ens thread_token(currentThread) &*&
            (*self).current |-> ?cur_out &*&
            (*self).root |-> root_dormant &*&
            (*self).length |-> len_ptr &*& *len_ptr |-> len_val + 1 &*&
            (*self).alloc |-> ?alloc_out &*&
            std::alloc::Allocator::<A>(currentThread, alloc_out, id) &*&
            end_reborrow_token(?next, 'a, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)) &*&
            [_]lifetime_dead_token(next) &*&
            match cur {
                Option::None =>
                    result == std::option::Option::None &*&
                    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(?new_leaf)) &*&
                    btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(currentThread, new_leaf) &*&
                    <K>.own(currentThread, key) &*& <V>.own(currentThread, value) &*&
                    std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, new_leaf.node.as_ptr(), ?leaf_val) &*&
                    leaf_val.len == 1,
                Option::Some(edge) =>
                    result == std::option::Option::Some(?h) &*&
                    h.node.height == 0 &*& h.node.node.as_ptr() as usize != 0 &*&
                    0 <= h.idx &*& h.idx < node_capacity() &*&
                    leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                    settled_levels::<K, V>(currentThread, id, _) &*&
                    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(?final_root)) &*&
                    exists::<bool>(?did_split) &*&
                    if did_split {
                        new_root_internal::<K, V>(currentThread, id, final_root, _)
                    } else {
                        ancestor_chain::<K, V>(currentThread, _, _, final_root.node.as_ptr(), final_root.height)
                    }
            };
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            (*self).current |-> _ &*&
            (*self).root |-> root_dormant &*&
            (*self).length |-> len_ptr &*& *len_ptr |-> len_val &*&
            (*self).alloc |-> ?alloc_u &*&
            <A>.own(currentThread, alloc_u) &*&
            match cur {
                Option::None =>
                    end_reborrow_token(prev, 'a, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)) &*&
                    [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::None) &*&
                    exists::<bool>(?clone_u) &*&
                    if clone_u {
                        true
                    } else {
                        leaf_alloc_tag(?leaked) &*&
                        if leaked {
                            std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, _, _) &*&
                            btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::Leaf>(currentThread, _)
                        } else {
                            true
                        }
                    },
                Option::Some(edge) =>
                    exists::<lifetime_t>(?prev_u) &*&
                    exists::<caller_unwind_stage>(?stage) &*&
                    if stage == cu_in_rec {
                        exists::<insert_unwind_phase>(?phase) &*&
                        match phase {
                            ins_u_clean =>
                                leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                                settled_levels::<K, V>(currentThread, id, _) &*&
                                ancestor_chain::<K, V>(currentThread, _, _, _, _) &*&
                                cursor_root_ctx::<'a, K, V>(currentThread, root_dormant.ptr.as_ptr(), cid, old_root, prev_u)() &*& sr_drop::<K, V>(currentThread, cursor_sr_info_val::<'a, K, V>(currentThread, id, root_dormant.ptr.as_ptr(), cid, old_root, prev_u))(),
                            ins_u_leaf_insert =>
                                ancestor_chain::<K, V>(currentThread, edge.node.node.as_ptr(), 0, _, _) &*&
                                cursor_root_ctx::<'a, K, V>(currentThread, root_dormant.ptr.as_ptr(), cid, old_root, prev_u)() &*& sr_drop::<K, V>(currentThread, cursor_sr_info_val::<'a, K, V>(currentThread, id, root_dormant.ptr.as_ptr(), cid, old_root, prev_u))() &*&
                                exists::<bool>(?clone_unwound) &*&
                                if clone_unwound {
                                    leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _)
                                } else if llen < node_capacity() {
                                    leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), llen + 1, _, _)
                                } else {
                                    (*edge.node.node.as_ptr()).len |-> ?u_len &*&
                                    key_storage(edge.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
                                    val_storage(edge.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*&
                                    exists::<usize>(?mid) &*& 0 <= mid &*& mid < llen &*&
                                    foreach(take(mid, kslots), initialized_slot_own::<K>(currentThread)) &*&
                                    foreach(take(mid, vslots), initialized_slot_own::<V>(currentThread)) &*&
                                    foreach(take(llen - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(currentThread)) &*&
                                    foreach(take(llen - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(currentThread)) &*&
                                    if u_len == llen {
                                        nth(mid, kslots).inner() == some(?rk) &*&
                                        nth(mid, vslots).inner() == some(?rv) &*&
                                        <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv)
                                    } else {
                                        u_len == mid as u16 &*&
                                        std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, _, _) &*&
                                        btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::Leaf>(currentThread, _)
                                    }
                                },
                            ins_u_int_insert(plen) =>
                                leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                                settled_levels::<K, V>(currentThread, id, _) &*&
                                ancestor_chain::<K, V>(currentThread, ?plp, ?ph, _, _) &*&
                                cursor_root_ctx::<'a, K, V>(currentThread, root_dormant.ptr.as_ptr(), cid, old_root, prev_u)() &*& sr_drop::<K, V>(currentThread, cursor_sr_info_val::<'a, K, V>(currentThread, id, root_dormant.ptr.as_ptr(), cid, old_root, prev_u))() &*&
                                exists::<bool>(?clone_unwound) &*&
                                if clone_unwound {
                                    internal_node_valid::<K, V>(currentThread, plp, plen, _, _, ?pe) &*&
                                    children_parent_fields(plp as *btree::node::InternalNode<K, V>, plen, pe, std::iter::range_list(0, plen + 1), true) &*&
                                    btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(currentThread, _) &*&
                                    owned_node_alloc::<K, V>(currentThread, id, _, ph - 1, _, std::option::Option::None, _)
                                } else if plen < node_capacity() {
                                    settled_internal_node::<K, V>(currentThread, id, plp, ph)
                                } else {
                                    (*plp).len |-> ?u_len &*&
                                    key_storage(plp)[..node_capacity()] |-> ?kslots &*&
                                    val_storage(plp)[..node_capacity()] |-> ?vslots &*&
                                    edge_storage(plp as *btree::node::InternalNode<K, V>)[..node_capacity() + 1] |-> ?eslots &*&
                                    owned_node_alloc::<K, V>(currentThread, id, _, ph - 1, _, std::option::Option::None, _) &*&
                                    exists::<usize>(?mid) &*& 0 <= mid &*& mid < plen &*&
                                    foreach(take(mid, kslots), initialized_slot_own::<K>(currentThread)) &*&
                                    foreach(take(mid, vslots), initialized_slot_own::<V>(currentThread)) &*&
                                    foreach(take(plen - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(currentThread)) &*&
                                    foreach(take(plen - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(currentThread)) &*&
                                    children_parent_fields(plp as *btree::node::InternalNode<K, V>, plen, eslots, std::iter::range_list(0, mid + 1), true) &*&
                                    if u_len == plen {
                                        nth(mid, kslots).inner() == some(?rk) &*&
                                        nth(mid, vslots).inner() == some(?rv) &*&
                                        <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv) &*&
                                        children_parent_fields(0 as *btree::node::InternalNode<K, V>, plen, eslots, std::iter::range_list(mid + 1, plen + 1), false)
                                    } else {
                                        u_len == mid as u16 &*&
                                        std::alloc::node_allocation::<btree::node::InternalNode<K, V>>(id, ?rp, ?rint) &*&
                                        btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::Internal>(currentThread, _) &*&
                                        children_parent_fields(rp, plen - mid - 1, Array_elems(rint.edges), std::iter::range_list(0, plen - mid), true)
                                    }
                                },
                            ins_u_split_root =>
                                leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                                settled_levels::<K, V>(currentThread, id, _) &*&
                                std::ops::fn_once_outcome::<()>(_, _, none),
                            ins_u_after_split_root =>
                                leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                                settled_levels::<K, V>(currentThread, id, _) &*&
                                sr_post::<K, V>(currentThread, cursor_sr_info_val::<'a, K, V>(currentThread, id, root_dormant.ptr.as_ptr(), cid, old_root, prev_u))(std_tuple_0_ {})
                        }
                    } else {
                        end_reborrow_token(prev_u, 'a, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)) &*&
                        [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(_)) &*&
                        leaf_data_valid::<K, V>(currentThread, edge.node.node.as_ptr(), _, _, _) &*&
                        ancestor_chain::<K, V>(currentThread, edge.node.node.as_ptr(), 0, _, _) &*&
                        exists::<bool>(_)
                    }
            };
    @*/{
        //@ open exists(pair(cid, pair(prev, pair(llen, old_root))));
        //@ assert [?q_fn]lifetime_token(?k_fn);
        let edge = match self.current.take() {
            None => {
                //@ let a_ref = precreate_ref(&(*self).alloc);
                //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref);
                //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&(*self).alloc, 1, id));
                let leaf_alloc = self.alloc.clone();
                //@ close exists::<bool>(false);
                let mut node = NodeRef::new_leaf(leaf_alloc);
                //@ open exists::<bool>(_);
                //@ let k_sub = begin_lifetime();
                //@ let active = lifetime_intersection(k_sub, 'a);
                //@ lifetime_intersection_symm(k_sub, 'a);
                //@ open_points_to(&(*self).root);
                //@ close exists::<lifetime_t>(active);
                let root = unsafe { self.root.reborrow() };
                //@ close_points_to(&(*self).root);
                //@ let qa = lifetime_token_trade(k_fn, q_fn / 2, 'a);
                //@ lifetime_token_inv('a);
                //@ close_lifetime_intersection_token(qa / 2, k_sub, 'a);
                //@ open_full_borrow(qa / 2, active, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid));
                //@ open root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)();
                //@ let lp = node.node.as_ptr();
                //@ std::alloc::Allocator_inv::<A>();
                //@ lifetime_inclusion_trans(k_fn, lft_of_type::<A>(), id.lft);
                //@ let q_id = lifetime_token_trade(k_fn, q_fn / 4, id.lft);
                //@ open std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, lp, ?leaf0);
                //@ open_points_to_at_lft(lp, q_id);
                //@ open btree::node::LeafNode_len(lp, _);
                //@ open btree::node::LeafNode_keys(lp, _);
                //@ open btree::node::LeafNode_vals(lp, _);
                //@ points_to_limits(&(*lp).len);
                //@ points_to_limits(&(*lp).keys);
                //@ points_to_limits(&(*lp).vals);
                //@ std::slice::points_to_array_valid_span(&(*lp).keys);
                //@ std::slice::points_to_array_valid_span(&(*lp).vals);
                //@ Array_to_array(&(*lp).keys);
                //@ Array_to_array(&(*lp).vals);
                //@ array_inv::<std::mem::MaybeUninit<K>>();
                //@ array_inv::<std::mem::MaybeUninit<V>>();
                //@ close exists::<option<pair<lifetime_t, std::alloc::alloc_id_t>>>(none);
                let mut bm = node.borrow_mut();
                let handle = unsafe { bm.push_with_handle(key, value) };
                //@ open_points_to(&bm);
                let edge_h = handle.right_edge();
                //@ array_to_Array(&(*lp).keys);
                //@ array_to_Array(&(*lp).vals);
                //@ close btree::node::LeafNode_keys(lp, _);
                //@ close btree::node::LeafNode_vals(lp, _);
                //@ close btree::node::LeafNode_len(lp, _);
                //@ close_points_to_at_lft(lp);
                //@ close std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, lp, _);
                //@ lifetime_token_trade_back(q_id, id.lft);
                let new_root = node.forget_type();
                *root = Some(new_root);
                //@ ghost_cell_mutate(cid, std::option::Option::Some(new_root));
                //@ close root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid)();
                //@ close_full_borrow(root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid));
                //@ open_lifetime_intersection_token(qa / 2, k_sub, 'a);
                //@ lifetime_token_trade_back(qa, 'a);
                //@ leak full_borrow(active, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid));
                //@ end_lifetime(k_sub);
                //@ close_lifetime_intersection_dead_token(k_sub, 'a);
                *self.length += 1;
                self.current = Some(edge_h);
                return None;
            }
            Some(current) => current,
        };

        //@ assert [1/2]ghost_cell::<std::option::Option<btree::node::Root<K, V>>>(cid, std::option::Option::Some(old_root));
        //@ let k_slot = begin_lifetime();
        //@ let active_slot = lifetime_intersection(k_slot, 'a);
        //@ lifetime_intersection_symm(k_slot, 'a);
        //@ open_points_to(&(*self).root);
        //@ close exists::<lifetime_t>(active_slot);
        let root_slot: *mut Option<Root<K, V>> = unsafe { self.root.reborrow() } as *mut Option<Root<K, V>>;
        //@ close_points_to(&(*self).root);
        //@ leak full_borrow(active_slot, root_opt_cell::<K, V>(root_dormant.ptr.as_ptr(), cid));
        //@ end_lifetime(k_slot);
        //@ close_lifetime_intersection_dead_token(k_slot, 'a);
        //@ close exists::<lifetime_t>(active_slot);
        //@ close exists::<caller_unwind_stage>(cu_before_rec);
        //@ let a_ref1 = precreate_ref(&(*self).alloc);
        //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref1);
        //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&(*self).alloc, 1, id));
        let ins_alloc = self.alloc.clone();
        //@ let a_ref2 = precreate_ref(&(*self).alloc);
        //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref2);
        //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&(*self).alloc, 1, id));
        let sr_alloc = self.alloc.clone();
        //@ open exists::<caller_unwind_stage>(_);
        //@ close exists::<caller_unwind_stage>(cu_in_rec);
        //@ let ctx_p = cursor_root_ctx::<'a, K, V>(currentThread, root_slot, cid, old_root, active_slot);
        //@ let post_p = cursor_root_post::<'a, K, V>(currentThread, id, root_slot, cid, old_root);
        //@ let unw_p = cursor_root_unwind::<'a, K, V>(currentThread, id, root_slot, cid, old_root);
        //@ let sr_info = split_root_info_ctor::<K, V>(id, old_root.node.as_ptr(), old_root.height, ctx_p, post_p, unw_p);
        //@ close cursor_root_ctx::<'a, K, V>(currentThread, root_slot, cid, old_root, active_slot)();
        //@ close exists::<pred()>(ctx_p);
        //@ close exists::<pair<pred(), pred()>>(pair(post_p, unw_p));
        //@ close exists(pair(cid, pair(old_root, active_slot)));
        //@ close cursor_sr_cap::<'a, K, V, A>(currentThread, sr_alloc, root_slot, sr_info);
        let handle = edge.insert_recursing(key, value, ins_alloc, move |ins| /*@ fn_once_contract cursor_sr_cap<'a, K, V, A>, split_root_arg_valid<K, V, 'a>, sr_post<K, V>, sr_unwind<K, V>, sr_drop<K, V>, cursor_sr_drop_lem<'a, K, V, A>; @*//*@ req thread_token(currentThread) &*& std::alloc::Allocator::<A>(currentThread, closure_env.0, ?id_c) &*& exists::<pair<i32, pair<btree::node::Root<K, V>, lifetime_t>>>(pair(?cid_c, pair(?old_root_c, ?prev_c))) &*& cursor_root_ctx::<'a, K, V>(currentThread, closure_env.1, cid_c, old_root_c, prev_c)() &*& ins.left.node.as_ptr() == old_root_c.node.as_ptr() &*& ins.left.height == old_root_c.height &*& (*old_root_c.node.as_ptr()).parent |-> std::option::Option::None &*& (*old_root_c.node.as_ptr()).parent_idx |-> _ &*& <K>.own(currentThread, ins.kv.0) &*& <V>.own(currentThread, ins.kv.1) &*& ins.right.height == old_root_c.height &*& btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(currentThread, ins.right) &*& owned_node_alloc::<K, V>(currentThread, id_c, ins.right.node.as_ptr(), old_root_c.height, _, std::option::Option::None, _); @*//*@ ens thread_token(currentThread) &*& cursor_root_post::<'a, K, V>(currentThread, id_c, closure_env.1, cid_c, old_root_c)(); @*//*@ on_unwind_ens thread_token(currentThread) &*& exists::<sr_unwind_stage>(?st_u) &*& match st_u { sr_u_pre_push => exists::<bool>(_) &*& owned_node_alloc::<K, V>(currentThread, id_c, _, old_root_c.height, _, std::option::Option::None, _) &*& cursor_root_unwind::<'a, K, V>(currentThread, id_c, closure_env.1, cid_c, old_root_c)(), sr_u_post_drop => cursor_root_post::<'a, K, V>(currentThread, id_c, closure_env.1, cid_c, old_root_c)() }; @*/{
            //@ let r_slot_c = closure_env.1;
            //@ open exists(pair(cid_c, pair(old_root_c, prev_c)));
            //@ open cursor_root_ctx::<'a, K, V>(currentThread, r_slot_c, cid_c, old_root_c, prev_c)();
            //@ open_points_to(&closure_env);
            let sr_alloc_local = sr_alloc;
            //@ open_points_to(&ins);
            let SplitResult { left, kv, right } = ins;
            //@ open btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(currentThread, right);
            //@ own_nonnull_cursor(currentThread, left);
            //@ close cursor_root_unwind::<'a, K, V>(currentThread, id_c, r_slot_c, cid_c, old_root_c)();
            //@ close exists::<sr_unwind_stage>(sr_u_pre_push);
            //@ close exists::<bool>(false);
            drop(left);
            //@ open exists::<bool>(_);
            //@ let a_ref_c = precreate_ref(&sr_alloc_local);
            //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref_c);
            //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&sr_alloc_local, 1/2, id_c));
            let push_alloc = sr_alloc_local.clone();
            //@ open exists::<sr_unwind_stage>(_);
            //@ open cursor_root_unwind::<'a, K, V>(currentThread, id_c, r_slot_c, cid_c, old_root_c)();
            //@ assert [?q_c]lifetime_token(?k_c);
            //@ assert end_reborrow_token(?tok_c, 'a, root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ end_reborrow(tok_c, 'a, root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ let k_init = begin_lifetime();
            //@ let active_init = lifetime_intersection(k_init, 'a);
            //@ lifetime_intersection_symm(k_init, 'a);
            //@ close exists::<lifetime_t>(active_init);
            let root_ref: &'a mut Option<Root<K, V>> = unsafe { &mut *root_slot };
            let (_init_ref, mut dormant_root) = DormantMutRef::new/*@::<'a, std::option::Option<btree::node::Root<K, V>>>@*/(root_ref);
            //@ leak full_borrow(active_init, root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ end_lifetime(k_init);
            //@ close_lifetime_intersection_dead_token(k_init, 'a);
            //@ let k_sub_c = begin_lifetime();
            //@ let active_c = lifetime_intersection(k_sub_c, 'a);
            //@ lifetime_intersection_symm(k_sub_c, 'a);
            //@ close exists::<lifetime_t>(active_c);
            let root_opt = unsafe { dormant_root.reborrow/*@::<'a, std::option::Option<btree::node::Root<K, V>>, 'a>@*/() };
            //@ let qa_c = lifetime_token_trade(k_c, q_c / 2, 'a);
            //@ lifetime_token_inv('a);
            //@ close_lifetime_intersection_token(qa_c / 2, k_sub_c, 'a);
            //@ open_full_borrow(qa_c / 2, active_c, root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ open root_opt_cell::<K, V>(r_slot_c, cid_c)();
            let root = root_opt.as_mut().unwrap();
            let mut new_int = root.push_internal_level(push_alloc);
            //@ assert *std::option::Option_Some_0_ptr(r_slot_c) |-> ?new_root_c;
            //@ let ip = new_int.node.as_ptr() as *btree::node::InternalNode<K, V>;
            //@ std::ptr::NonNull_Sized_as_ptr(new_int.node);
            //@ std::alloc::Allocator_inv::<A>();
            //@ lifetime_inclusion_trans(k_c, lft_of_type::<A>(), id_c.lft);
            //@ let q_id_c = lifetime_token_trade(k_c, q_c / 4, id_c.lft);
            //@ open std::alloc::node_allocation::<btree::node::InternalNode<K, V>>(id_c, ip, ?int0);
            //@ open_points_to_at_lft(ip, q_id_c / 2);
            //@ points_to_limits(ip);
            //@ open btree::node::InternalNode_data(ip, _);
            //@ open btree::node::InternalNode_edges(ip, _);
            //@ points_to_limits(&(*ip).data);
            //@ points_to_limits(&(*ip).edges);
            //@ open btree::node::LeafNode_len(&(*ip).data, _);
            //@ open btree::node::LeafNode_keys(&(*ip).data, _);
            //@ open btree::node::LeafNode_vals(&(*ip).data, _);
            //@ points_to_limits(&(*ip).data.len);
            //@ points_to_limits(&(*ip).data.keys);
            //@ points_to_limits(&(*ip).data.vals);
            //@ std::slice::points_to_array_valid_span(&(*ip).data.keys);
            //@ std::slice::points_to_array_valid_span(&(*ip).data.vals);
            //@ std::slice::points_to_array_valid_span(&(*ip).edges);
            //@ Array_to_array(&(*ip).data.keys);
            //@ Array_to_array(&(*ip).data.vals);
            //@ Array_to_array(&(*ip).edges);
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>();
            //@ assert key_storage(&(*ip).data)[..node_capacity()] |-> ?ks0;
            //@ assert val_storage(&(*ip).data)[..node_capacity()] |-> ?vs0;
            //@ assert edge_storage(ip)[..node_capacity() + 1] |-> ?es0;
            //@ open_owned_node_alloc_parent::<K, V>(currentThread, id_c, right.node.as_ptr(), old_root_c.height, q_id_c / 2);
            //@ close_points_to(&new_int);
            new_int.push(kv.0, kv.1, right);
            //@ open_points_to(&new_int);
            //@ finish_new_root_push::<K, V, A>(currentThread, id_c, ip, old_root_c, new_root_c, kv.0, kv.1, right, ks0, vs0, es0);
            //@ lifetime_token_trade_back(q_id_c, id_c.lft);
            //@ assert [1/2](*(&sr_alloc_local) |-> ?a_done);
            //@ std::alloc::Allocator_to_own(a_done);
            //@ std::option::close_points_to_Option_Some(r_slot_c);
            //@ ghost_cell_mutate(cid_c, std::option::Option::Some(new_root_c));
            //@ close root_opt_cell::<K, V>(r_slot_c, cid_c)();
            //@ close_full_borrow(root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ open_lifetime_intersection_token(qa_c / 2, k_sub_c, 'a);
            //@ lifetime_token_trade_back(qa_c, 'a);
            //@ leak full_borrow(active_c, root_opt_cell::<K, V>(r_slot_c, cid_c));
            //@ end_lifetime(k_sub_c);
            //@ close_lifetime_intersection_dead_token(k_sub_c, 'a);
            //@ close cursor_root_post::<'a, K, V>(currentThread, id_c, r_slot_c, cid_c, old_root_c)();
            //@ close exists::<sr_unwind_stage>(sr_u_post_drop);
            drop(sr_alloc_local);
            //@ open exists::<sr_unwind_stage>(_);
        });
        //@ open exists::<insert_unwind_phase>(?end_phase);
        //@ open exists::<caller_unwind_stage>(_);
        //@ open exists::<lifetime_t>(_);
        /*@
        if end_phase == ins_u_after_split_root {
            open sr_post::<K, V>(currentThread, sr_info)(_);
            open cursor_root_post::<'a, K, V>(currentThread, id, root_slot, cid, old_root)();
            close exists::<bool>(true);
        } else {
            open sr_drop::<K, V>(currentThread, sr_info)();
            open cursor_root_ctx::<'a, K, V>(currentThread, root_slot, cid, old_root, active_slot)();
            close exists::<bool>(false);
        }
        @*/
        *self.length += 1;
        Some(handle)
    }
}

pub(super) struct MapState<K, V> {
    root: Option<Root<K, V>>,
    length: usize,
}

/*@
pred_ctor map_state_cell<K, V>(slot: *btree::split_root_callers::MapState<K, V>, cid: i32)() =
    (*slot).root |-> ?opt &*&
    (*slot).length |-> ?len &*&
    [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K, V>>, usize>>(cid, pair(opt, len));

pred_ctor entry_map_ctx<'a, K, V>(
    t: thread_id_t,
    m_slot: *btree::split_root_callers::MapState<K, V>,
    cid: i32,
    old_root: btree::node::Root<K, V>,
    old_len: usize,
    prev: lifetime_t)() =
    m_slot as usize != 0 &*&
    end_reborrow_token(prev, 'a, map_state_cell::<K, V>(m_slot, cid)) &*&
    [_]lifetime_dead_token(prev) &*&
    [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K, V>>, usize>>(cid, pair(std::option::Option::Some(old_root), old_len)) &*&
    old_root.node.as_ptr() as usize != 0 &*&
    0 <= old_root.height &*& old_root.height < usize::MAX;

pred_ctor entry_map_post<'a, K, V>(
    t: thread_id_t,
    id: std::alloc::alloc_id_t,
    m_slot: *btree::split_root_callers::MapState<K, V>,
    cid: i32,
    old_root: btree::node::Root<K, V>,
    old_len: usize)() =
    end_reborrow_token(?next, 'a, map_state_cell::<K, V>(m_slot, cid)) &*&
    [_]lifetime_dead_token(next) &*&
    [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K, V>>, usize>>(cid, pair(std::option::Option::Some(?new_root), old_len)) &*&
    new_root_internal::<K, V>(t, id, new_root, old_root);

pred_ctor entry_map_unwind<'a, K, V>(
    t: thread_id_t,
    id: std::alloc::alloc_id_t,
    m_slot: *btree::split_root_callers::MapState<K, V>,
    cid: i32,
    old_root: btree::node::Root<K, V>,
    old_len: usize)() =
    m_slot as usize != 0 &*&
    end_reborrow_token(?tok_u, 'a, map_state_cell::<K, V>(m_slot, cid)) &*&
    [_]lifetime_dead_token(tok_u) &*&
    [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K, V>>, usize>>(cid, pair(std::option::Option::Some(old_root), old_len)) &*&
    old_root.node.as_ptr() as usize != 0 &*&
    0 <= old_root.height &*& old_root.height < usize::MAX &*&
    (*old_root.node.as_ptr()).parent |-> std::option::Option::None &*&
    (*old_root.node.as_ptr()).parent_idx |-> _;

pred entry_sr_cap<'a, K, V, A>(
    t: thread_id_t,
    sr_alloc: A,
    m_slot: *btree::split_root_callers::MapState<K, V>,
    info: split_root_info<K, V>) =
    match info {
        split_root_info_ctor(id, root_node, root_height, ctx, post_ctx, unwind_ctx) =>
            std::alloc::Allocator::<A>(t, sr_alloc, id) &*&
            exists::<pair<i32, pair<btree::node::Root<K, V>, pair<usize, lifetime_t>>>>(
                pair(?cid, pair(?old_root, pair(?old_len, ?prev)))) &*&
            old_root.node.as_ptr() == root_node &*& old_root.height == root_height &*&
            ctx == entry_map_ctx::<'a, K, V>(t, m_slot, cid, old_root, old_len, prev) &*&
            post_ctx == entry_map_post::<'a, K, V>(t, id, m_slot, cid, old_root, old_len) &*&
            unwind_ctx == entry_map_unwind::<'a, K, V>(t, id, m_slot, cid, old_root, old_len)
    };

lem entry_sr_drop_lem<'a, K, V, A>(
    t: thread_id_t,
    info: split_root_info<K, V>,
    sr_alloc: A,
    m_slot: *btree::split_root_callers::MapState<K, V>)
    req entry_sr_cap::<'a, K, V, A>(t, sr_alloc, m_slot, info);
    ens <A>.own(t, sr_alloc) &*&
        <*btree::split_root_callers::MapState<K, V>>.own(t, m_slot) &*&
        sr_drop::<K, V>(t, info)();
{
    open entry_sr_cap::<'a, K, V, A>(t, sr_alloc, m_slot, info);
    match info {
        split_root_info_ctor(id, root_node, root_height, ctx, post_ctx, unwind_ctx) => {
            open exists(_);
            std::alloc::Allocator_to_own(sr_alloc);
        }
    }
    close raw_ptr_own::<btree::split_root_callers::MapState<K, V>>()(t, m_slot);
    close sr_drop::<K, V>(t, info)();
}

fix entry_sr_info_val<'a, K, V>(
    t: thread_id_t,
    id: std::alloc::alloc_id_t,
    m_slot: *btree::split_root_callers::MapState<K, V>,
    cid: i32,
    old_root: btree::node::Root<K, V>,
    old_len: usize,
    prev: lifetime_t) -> split_root_info<K, V> {
    split_root_info_ctor(
        id, old_root.node.as_ptr(), old_root.height,
        entry_map_ctx::<'a, K, V>(t, m_slot, cid, old_root, old_len, prev),
        entry_map_post::<'a, K, V>(t, id, m_slot, cid, old_root, old_len),
        entry_map_unwind::<'a, K, V>(t, id, m_slot, cid, old_root, old_len))
}
@*/

pub(super) struct VacantEntry<'a, K, V, A> {
    key: K,
    handle: Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::Edge>,
    alloc: A,
    _marker: PhantomData<&'a mut (K, V)>,
}

pub(super) struct OccupiedEntry<'a, K, V, A> {
    handle: Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::KV>,
    alloc: A,
    _marker: PhantomData<&'a mut (K, V)>,
}

impl<'a, K: 'a, V: 'a, A: AllocatorClone> VacantEntry<'a, K, V, A> {
    /// Mirrors `library/alloc/src/collections/btree/map/entry.rs:461-480` (`insert_entry`).
    pub(super) fn insert_entry(
        self,
        dormant_map: &mut DormantMutRef<'a, MapState<K, V>>,
        value: V,
    ) -> OccupiedEntry<'a, K, V, A> /*@
        req thread_token(currentThread) &*&
            *dormant_map |-> ?dm_val &*& dm_val.ptr.as_ptr() as usize != 0 &*&
            <K>.own(currentThread, self.key) &*& <V>.own(currentThread, value) &*&
            std::alloc::Allocator::<A>(currentThread, self.alloc, ?id) &*&
            exists::<pair<i32, lifetime_t>>(pair(?cid, ?prev)) &*&
            end_reborrow_token(prev, 'a, map_state_cell::<K, V>(dm_val.ptr.as_ptr(), cid)) &*&
            [_]lifetime_dead_token(prev) &*&
            [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K, V>>, usize>>(cid, pair(std::option::Option::Some(?old_root), ?old_len)) &*&
            old_len < usize::MAX &*&
            old_root.node.as_ptr() as usize != 0 &*&
            0 <= old_root.height &*& old_root.height < usize::MAX &*&
            self.handle.node.height == 0 &*&
            leaf_data_valid::<K, V>(currentThread, self.handle.node.node.as_ptr(), ?llen, _, _) &*&
            0 <= self.handle.idx &*& self.handle.idx <= llen &*&
            ancestor_chain::<K, V>(currentThread, self.handle.node.node.as_ptr(), 0, old_root.node.as_ptr(), old_root.height);
    @*//*@
        ens thread_token(currentThread) &*&
            *dormant_map |-> dm_val &*&
            result.handle.node.height == 0 &*& result.handle.node.node.as_ptr() as usize != 0 &*&
            0 <= result.handle.idx &*& result.handle.idx < node_capacity() &*&
            std::alloc::Allocator::<A>(currentThread, result.alloc, id) &*&
            end_reborrow_token(?next, 'a, map_state_cell::<K, V>(dm_val.ptr.as_ptr(), cid)) &*&
            [_]lifetime_dead_token(next) &*&
            [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K, V>>, usize>>(cid, pair(std::option::Option::Some(?final_root), old_len + 1)) &*&
            leaf_data_valid::<K, V>(currentThread, self.handle.node.node.as_ptr(), _, _, _) &*&
            settled_levels::<K, V>(currentThread, id, _) &*&
            exists::<bool>(?did_split) &*&
            if did_split {
                new_root_internal::<K, V>(currentThread, id, final_root, old_root)
            } else {
                ancestor_chain::<K, V>(currentThread, _, _, old_root.node.as_ptr(), old_root.height)
            };
    @*//*@
        on_unwind_ens thread_token(currentThread) &*&
            *dormant_map |-> dm_val &*&
            exists::<lifetime_t>(?prev_u) &*&
            exists::<caller_unwind_stage>(?stage) &*&
            if stage == cu_in_rec {
                exists::<insert_unwind_phase>(?phase) &*&
                match phase {
                    ins_u_clean =>
                        leaf_data_valid::<K, V>(currentThread, self.handle.node.node.as_ptr(), _, _, _) &*&
                        settled_levels::<K, V>(currentThread, id, _) &*&
                        ancestor_chain::<K, V>(currentThread, _, _, old_root.node.as_ptr(), old_root.height) &*&
                        entry_map_ctx::<'a, K, V>(currentThread, dm_val.ptr.as_ptr(), cid, old_root, old_len, prev_u)() &*&
                        sr_drop::<K, V>(currentThread, entry_sr_info_val::<'a, K, V>(currentThread, id, dm_val.ptr.as_ptr(), cid, old_root, old_len, prev_u))(),
                    ins_u_leaf_insert =>
                        ancestor_chain::<K, V>(currentThread, self.handle.node.node.as_ptr(), 0, old_root.node.as_ptr(), old_root.height) &*&
                        entry_map_ctx::<'a, K, V>(currentThread, dm_val.ptr.as_ptr(), cid, old_root, old_len, prev_u)() &*&
                        sr_drop::<K, V>(currentThread, entry_sr_info_val::<'a, K, V>(currentThread, id, dm_val.ptr.as_ptr(), cid, old_root, old_len, prev_u))() &*&
                        exists::<bool>(?clone_unwound) &*&
                        if clone_unwound {
                            leaf_data_valid::<K, V>(currentThread, self.handle.node.node.as_ptr(), llen, _, _)
                        } else if llen < node_capacity() {
                            leaf_data_valid::<K, V>(currentThread, self.handle.node.node.as_ptr(), llen + 1, _, _)
                        } else {
                            (*self.handle.node.node.as_ptr()).len |-> ?u_len &*&
                            key_storage(self.handle.node.node.as_ptr())[..node_capacity()] |-> ?kslots &*&
                            val_storage(self.handle.node.node.as_ptr())[..node_capacity()] |-> ?vslots &*&
                            exists::<usize>(?mid) &*& 0 <= mid &*& mid < llen &*&
                            foreach(take(mid, kslots), initialized_slot_own::<K>(currentThread)) &*&
                            foreach(take(mid, vslots), initialized_slot_own::<V>(currentThread)) &*&
                            foreach(take(llen - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(currentThread)) &*&
                            foreach(take(llen - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(currentThread)) &*&
                            if u_len == llen {
                                nth(mid, kslots).inner() == some(?rk) &*&
                                nth(mid, vslots).inner() == some(?rv) &*&
                                <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv)
                            } else {
                                u_len == mid as u16 &*&
                                std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, _, _) &*&
                                btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::Leaf>(currentThread, _)
                            }
                        },
                    ins_u_int_insert(plen) =>
                        leaf_data_valid::<K, V>(currentThread, self.handle.node.node.as_ptr(), _, _, _) &*&
                        settled_levels::<K, V>(currentThread, id, _) &*&
                        ancestor_chain::<K, V>(currentThread, ?plp, ?ph, old_root.node.as_ptr(), old_root.height) &*&
                        entry_map_ctx::<'a, K, V>(currentThread, dm_val.ptr.as_ptr(), cid, old_root, old_len, prev_u)() &*&
                        sr_drop::<K, V>(currentThread, entry_sr_info_val::<'a, K, V>(currentThread, id, dm_val.ptr.as_ptr(), cid, old_root, old_len, prev_u))() &*&
                        exists::<bool>(?clone_unwound) &*&
                        if clone_unwound {
                            internal_node_valid::<K, V>(currentThread, plp, plen, _, _, ?pe) &*&
                            children_parent_fields(plp as *btree::node::InternalNode<K, V>, plen, pe, std::iter::range_list(0, plen + 1), true) &*&
                            btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(currentThread, _) &*&
                            owned_node_alloc::<K, V>(currentThread, id, _, ph - 1, _, std::option::Option::None, _)
                        } else if plen < node_capacity() {
                            settled_internal_node::<K, V>(currentThread, id, plp, ph)
                        } else {
                            (*plp).len |-> ?u_len &*&
                            key_storage(plp)[..node_capacity()] |-> ?kslots &*&
                            val_storage(plp)[..node_capacity()] |-> ?vslots &*&
                            edge_storage(plp as *btree::node::InternalNode<K, V>)[..node_capacity() + 1] |-> ?eslots &*&
                            owned_node_alloc::<K, V>(currentThread, id, _, ph - 1, _, std::option::Option::None, _) &*&
                            exists::<usize>(?mid) &*& 0 <= mid &*& mid < plen &*&
                            foreach(take(mid, kslots), initialized_slot_own::<K>(currentThread)) &*&
                            foreach(take(mid, vslots), initialized_slot_own::<V>(currentThread)) &*&
                            foreach(take(plen - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(currentThread)) &*&
                            foreach(take(plen - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(currentThread)) &*&
                            children_parent_fields(plp as *btree::node::InternalNode<K, V>, plen, eslots, std::iter::range_list(0, mid + 1), true) &*&
                            if u_len == plen {
                                nth(mid, kslots).inner() == some(?rk) &*&
                                nth(mid, vslots).inner() == some(?rv) &*&
                                <K>.own(currentThread, rk) &*& <V>.own(currentThread, rv) &*&
                                children_parent_fields(0 as *btree::node::InternalNode<K, V>, plen, eslots, std::iter::range_list(mid + 1, plen + 1), false)
                            } else {
                                u_len == mid as u16 &*&
                                std::alloc::node_allocation::<btree::node::InternalNode<K, V>>(id, ?rp, ?rint) &*&
                                btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::Internal>(currentThread, _) &*&
                                children_parent_fields(rp, plen - mid - 1, Array_elems(rint.edges), std::iter::range_list(0, plen - mid), true)
                            }
                        },
                    ins_u_split_root =>
                        leaf_data_valid::<K, V>(currentThread, self.handle.node.node.as_ptr(), _, _, _) &*&
                        settled_levels::<K, V>(currentThread, id, _) &*&
                        std::ops::fn_once_outcome::<()>(_, _, none),
                    ins_u_after_split_root =>
                        leaf_data_valid::<K, V>(currentThread, self.handle.node.node.as_ptr(), _, _, _) &*&
                        settled_levels::<K, V>(currentThread, id, _) &*&
                        sr_post::<K, V>(currentThread, entry_sr_info_val::<'a, K, V>(currentThread, id, dm_val.ptr.as_ptr(), cid, old_root, old_len, prev_u))(std_tuple_0_ {})
                }
            } else {
                end_reborrow_token(prev_u, 'a, map_state_cell::<K, V>(dm_val.ptr.as_ptr(), cid)) &*&
                [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K, V>>, usize>>(cid, pair(std::option::Option::Some(old_root), old_len)) &*&
                leaf_data_valid::<K, V>(currentThread, self.handle.node.node.as_ptr(), _, _, _) &*&
                ancestor_chain::<K, V>(currentThread, self.handle.node.node.as_ptr(), 0, old_root.node.as_ptr(), old_root.height) &*&
                exists::<bool>(_)
            };
    @*/{
        //@ open exists(pair(cid, prev));
        //@ open_points_to(&self);
        //@ let k_slot = begin_lifetime();
        //@ let active_slot = lifetime_intersection(k_slot, 'a);
        //@ lifetime_intersection_symm(k_slot, 'a);
        //@ open_points_to(dormant_map);
        //@ close exists::<lifetime_t>(active_slot);
        let map_slot: *mut MapState<K, V> = unsafe { dormant_map.reborrow() } as *mut MapState<K, V>;
        //@ close_points_to(dormant_map);
        //@ leak full_borrow(active_slot, map_state_cell::<K, V>(dm_val.ptr.as_ptr(), cid));
        //@ end_lifetime(k_slot);
        //@ close_lifetime_intersection_dead_token(k_slot, 'a);
        //@ close exists::<lifetime_t>(active_slot);
        //@ close exists::<caller_unwind_stage>(cu_before_rec);
        let alloc = self.alloc;
        //@ let a_ref1 = precreate_ref(&alloc);
        //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref1);
        //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&alloc, 1/2, id));
        let ins_alloc = alloc.clone();
        //@ let a_ref2 = precreate_ref(&alloc);
        //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref2);
        //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&alloc, 1/2, id));
        let sr_alloc = alloc.clone();
        //@ open exists::<caller_unwind_stage>(_);
        //@ close exists::<caller_unwind_stage>(cu_in_rec);
        //@ let ctx_p = entry_map_ctx::<'a, K, V>(currentThread, map_slot, cid, old_root, old_len, active_slot);
        //@ let post_p = entry_map_post::<'a, K, V>(currentThread, id, map_slot, cid, old_root, old_len);
        //@ let unw_p = entry_map_unwind::<'a, K, V>(currentThread, id, map_slot, cid, old_root, old_len);
        //@ let sr_info = split_root_info_ctor::<K, V>(id, old_root.node.as_ptr(), old_root.height, ctx_p, post_p, unw_p);
        //@ close entry_map_ctx::<'a, K, V>(currentThread, map_slot, cid, old_root, old_len, active_slot)();
        //@ close exists::<pred()>(ctx_p);
        //@ close exists::<pair<pred(), pred()>>(pair(post_p, unw_p));
        //@ close exists(pair(cid, pair(old_root, pair(old_len, active_slot))));
        //@ close entry_sr_cap::<'a, K, V, A>(currentThread, sr_alloc, map_slot, sr_info);
        let handle = self.handle.insert_recursing(self.key, value, ins_alloc, move |ins| /*@ fn_once_contract entry_sr_cap<'a, K, V, A>, split_root_arg_valid<K, V, 'a>, sr_post<K, V>, sr_unwind<K, V>, sr_drop<K, V>, entry_sr_drop_lem<'a, K, V, A>; @*//*@ req thread_token(currentThread) &*& std::alloc::Allocator::<A>(currentThread, closure_env.0, ?id_c) &*& exists::<pair<i32, pair<btree::node::Root<K, V>, pair<usize, lifetime_t>>>>(pair(?cid_c, pair(?old_root_c, pair(?old_len_c, ?prev_c)))) &*& entry_map_ctx::<'a, K, V>(currentThread, closure_env.1, cid_c, old_root_c, old_len_c, prev_c)() &*& ins.left.node.as_ptr() == old_root_c.node.as_ptr() &*& ins.left.height == old_root_c.height &*& (*old_root_c.node.as_ptr()).parent |-> std::option::Option::None &*& (*old_root_c.node.as_ptr()).parent_idx |-> _ &*& <K>.own(currentThread, ins.kv.0) &*& <V>.own(currentThread, ins.kv.1) &*& ins.right.height == old_root_c.height &*& btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(currentThread, ins.right) &*& owned_node_alloc::<K, V>(currentThread, id_c, ins.right.node.as_ptr(), old_root_c.height, _, std::option::Option::None, _); @*//*@ ens thread_token(currentThread) &*& entry_map_post::<'a, K, V>(currentThread, id_c, closure_env.1, cid_c, old_root_c, old_len_c)(); @*//*@ on_unwind_ens thread_token(currentThread) &*& exists::<sr_unwind_stage>(?st_u) &*& match st_u { sr_u_pre_push => exists::<bool>(_) &*& owned_node_alloc::<K, V>(currentThread, id_c, _, old_root_c.height, _, std::option::Option::None, _) &*& entry_map_unwind::<'a, K, V>(currentThread, id_c, closure_env.1, cid_c, old_root_c, old_len_c)(), sr_u_post_drop => entry_map_post::<'a, K, V>(currentThread, id_c, closure_env.1, cid_c, old_root_c, old_len_c)() }; @*/{
            //@ let m_slot_c = closure_env.1;
            //@ open exists(pair(cid_c, pair(old_root_c, pair(old_len_c, prev_c))));
            //@ open entry_map_ctx::<'a, K, V>(currentThread, m_slot_c, cid_c, old_root_c, old_len_c, prev_c)();
            //@ open_points_to(&closure_env);
            let sr_alloc_local = sr_alloc;
            //@ open_points_to(&ins);
            let SplitResult { left, kv, right } = ins;
            //@ open btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(currentThread, right);
            //@ own_nonnull_cursor(currentThread, left);
            //@ close entry_map_unwind::<'a, K, V>(currentThread, id_c, m_slot_c, cid_c, old_root_c, old_len_c)();
            //@ close exists::<sr_unwind_stage>(sr_u_pre_push);
            //@ close exists::<bool>(false);
            drop(left);
            //@ open exists::<bool>(_);
            //@ let a_ref_c = precreate_ref(&sr_alloc_local);
            //@ std::alloc::init_ref_Allocator_for_clone::<A>(a_ref_c);
            //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(&sr_alloc_local, 1/2, id_c));
            let push_alloc = sr_alloc_local.clone();
            //@ open exists::<sr_unwind_stage>(_);
            //@ open entry_map_unwind::<'a, K, V>(currentThread, id_c, m_slot_c, cid_c, old_root_c, old_len_c)();
            //@ assert [?q_c]lifetime_token(?k_c);
            //@ assert end_reborrow_token(?tok_c, 'a, map_state_cell::<K, V>(m_slot_c, cid_c));
            //@ end_reborrow(tok_c, 'a, map_state_cell::<K, V>(m_slot_c, cid_c));
            //@ let k_init = begin_lifetime();
            //@ let active_init = lifetime_intersection(k_init, 'a);
            //@ lifetime_intersection_symm(k_init, 'a);
            //@ close exists::<lifetime_t>(active_init);
            let map_ref: &'a mut MapState<K, V> = unsafe { &mut *map_slot };
            let (_init_ref, mut dormant_map_c) = DormantMutRef::new/*@::<'a, btree::split_root_callers::MapState<K, V>>@*/(map_ref);
            //@ leak full_borrow(active_init, map_state_cell::<K, V>(m_slot_c, cid_c));
            //@ end_lifetime(k_init);
            //@ close_lifetime_intersection_dead_token(k_init, 'a);
            //@ let k_sub_c = begin_lifetime();
            //@ let active_c = lifetime_intersection(k_sub_c, 'a);
            //@ lifetime_intersection_symm(k_sub_c, 'a);
            //@ close exists::<lifetime_t>(active_c);
            let map = unsafe { dormant_map_c.reborrow/*@::<'a, btree::split_root_callers::MapState<K, V>, 'a>@*/() };
            //@ let qa_c = lifetime_token_trade(k_c, q_c / 2, 'a);
            //@ lifetime_token_inv('a);
            //@ close_lifetime_intersection_token(qa_c / 2, k_sub_c, 'a);
            //@ open_full_borrow(qa_c / 2, active_c, map_state_cell::<K, V>(m_slot_c, cid_c));
            //@ open map_state_cell::<K, V>(m_slot_c, cid_c)();
            let root = map.root.as_mut().unwrap();
            let mut new_int = root.push_internal_level(push_alloc);
            //@ assert *std::option::Option_Some_0_ptr(&(*m_slot_c).root) |-> ?new_root_c;
            //@ let ip = new_int.node.as_ptr() as *btree::node::InternalNode<K, V>;
            //@ std::ptr::NonNull_Sized_as_ptr(new_int.node);
            //@ std::alloc::Allocator_inv::<A>();
            //@ lifetime_inclusion_trans(k_c, lft_of_type::<A>(), id_c.lft);
            //@ let q_id_c = lifetime_token_trade(k_c, q_c / 4, id_c.lft);
            //@ open std::alloc::node_allocation::<btree::node::InternalNode<K, V>>(id_c, ip, ?int0);
            //@ open_points_to_at_lft(ip, q_id_c / 2);
            //@ points_to_limits(ip);
            //@ open btree::node::InternalNode_data(ip, _);
            //@ open btree::node::InternalNode_edges(ip, _);
            //@ points_to_limits(&(*ip).data);
            //@ points_to_limits(&(*ip).edges);
            //@ open btree::node::LeafNode_len(&(*ip).data, _);
            //@ open btree::node::LeafNode_keys(&(*ip).data, _);
            //@ open btree::node::LeafNode_vals(&(*ip).data, _);
            //@ points_to_limits(&(*ip).data.len);
            //@ points_to_limits(&(*ip).data.keys);
            //@ points_to_limits(&(*ip).data.vals);
            //@ std::slice::points_to_array_valid_span(&(*ip).data.keys);
            //@ std::slice::points_to_array_valid_span(&(*ip).data.vals);
            //@ std::slice::points_to_array_valid_span(&(*ip).edges);
            //@ Array_to_array(&(*ip).data.keys);
            //@ Array_to_array(&(*ip).data.vals);
            //@ Array_to_array(&(*ip).edges);
            //@ array_inv::<std::mem::MaybeUninit<K>>();
            //@ array_inv::<std::mem::MaybeUninit<V>>();
            //@ array_inv::<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K, V>>>>();
            //@ assert key_storage(&(*ip).data)[..node_capacity()] |-> ?ks0;
            //@ assert val_storage(&(*ip).data)[..node_capacity()] |-> ?vs0;
            //@ assert edge_storage(ip)[..node_capacity() + 1] |-> ?es0;
            //@ open_owned_node_alloc_parent::<K, V>(currentThread, id_c, right.node.as_ptr(), old_root_c.height, q_id_c / 2);
            //@ close_points_to(&new_int);
            new_int.push(kv.0, kv.1, right);
            //@ open_points_to(&new_int);
            //@ finish_new_root_push::<K, V, A>(currentThread, id_c, ip, old_root_c, new_root_c, kv.0, kv.1, right, ks0, vs0, es0);
            //@ lifetime_token_trade_back(q_id_c, id_c.lft);
            //@ assert [1/2](*(&sr_alloc_local) |-> ?a_done);
            //@ std::alloc::Allocator_to_own(a_done);
            //@ std::option::close_points_to_Option_Some(&(*m_slot_c).root);
            //@ ghost_cell_mutate(cid_c, pair(std::option::Option::Some(new_root_c), old_len_c));
            //@ close map_state_cell::<K, V>(m_slot_c, cid_c)();
            //@ close_full_borrow(map_state_cell::<K, V>(m_slot_c, cid_c));
            //@ open_lifetime_intersection_token(qa_c / 2, k_sub_c, 'a);
            //@ lifetime_token_trade_back(qa_c, 'a);
            //@ leak full_borrow(active_c, map_state_cell::<K, V>(m_slot_c, cid_c));
            //@ end_lifetime(k_sub_c);
            //@ close_lifetime_intersection_dead_token(k_sub_c, 'a);
            //@ close entry_map_post::<'a, K, V>(currentThread, id_c, m_slot_c, cid_c, old_root_c, old_len_c)();
            //@ close exists::<sr_unwind_stage>(sr_u_post_drop);
            drop(sr_alloc_local);
            //@ open exists::<sr_unwind_stage>(_);
        });
        //@ open exists::<insert_unwind_phase>(?end_phase);
        //@ open exists::<caller_unwind_stage>(_);
        //@ open exists::<lifetime_t>(_);
        /*@
        if end_phase == ins_u_after_split_root {
            open sr_post::<K, V>(currentThread, sr_info)(_);
            open entry_map_post::<'a, K, V>(currentThread, id, map_slot, cid, old_root, old_len)();
            close exists::<bool>(true);
        } else {
            open sr_drop::<K, V>(currentThread, sr_info)();
            open entry_map_ctx::<'a, K, V>(currentThread, map_slot, cid, old_root, old_len, active_slot)();
            close exists::<bool>(false);
        }
        @*/
        //@ assert [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K, V>>, usize>>(cid, pair(std::option::Option::Some(?final_root), old_len));
        //@ assert [?q_fn]lifetime_token(?k_fn);
        //@ let k_sub2 = begin_lifetime();
        //@ let active2 = lifetime_intersection(k_sub2, 'a);
        //@ lifetime_intersection_symm(k_sub2, 'a);
        //@ open_points_to(dormant_map);
        //@ close exists::<lifetime_t>(active2);
        let map_after = unsafe { dormant_map.reborrow() };
        //@ close_points_to(dormant_map);
        //@ let qa2 = lifetime_token_trade(k_fn, q_fn / 2, 'a);
        //@ lifetime_token_inv('a);
        //@ close_lifetime_intersection_token(qa2 / 2, k_sub2, 'a);
        //@ open_full_borrow(qa2 / 2, active2, map_state_cell::<K, V>(dm_val.ptr.as_ptr(), cid));
        //@ open map_state_cell::<K, V>(dm_val.ptr.as_ptr(), cid)();
        map_after.length += 1;
        //@ ghost_cell_mutate::<pair<std::option::Option<btree::node::Root<K, V>>, usize>>(cid, pair(std::option::Option::Some(final_root), (old_len + 1) as usize));
        //@ close map_state_cell::<K, V>(dm_val.ptr.as_ptr(), cid)();
        //@ close_full_borrow(map_state_cell::<K, V>(dm_val.ptr.as_ptr(), cid));
        //@ open_lifetime_intersection_token(qa2 / 2, k_sub2, 'a);
        //@ lifetime_token_trade_back(qa2, 'a);
        //@ leak full_borrow(active2, map_state_cell::<K, V>(dm_val.ptr.as_ptr(), cid));
        //@ end_lifetime(k_sub2);
        //@ close_lifetime_intersection_dead_token(k_sub2, 'a);

        OccupiedEntry {
            handle,
            alloc,
            _marker: PhantomData,
        }
    }
}
