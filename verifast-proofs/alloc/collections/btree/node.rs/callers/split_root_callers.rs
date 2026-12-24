// The two editing methods live on CursorMutKey in map.rs. CursorMut here
// models its four fields. MapState projects the root and length of BTreeMap.
use core::alloc::AllocatorClone;
use core::marker::PhantomData;
use super::borrow::DormantMutRef;
use super::node::{Handle, NodeRef, Root, marker};

pub(super) struct CursorMut<'a, K, V, A> {
    current: Option<Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::Edge>>,
    root: DormantMutRef<'a, Option<Root<K, V>>>,
    length: &'a mut usize,
    alloc: &'a mut A,
}

pub(super) struct MapState<K, V> {
    root: Option<Root<K, V>>,
    length: usize,
}

pub(super) struct VacantEntry<'a, K, V, A> {
    key: K,
    handle: Option<Handle<NodeRef<marker::Mut<'a>, K, V, marker::Leaf>, marker::Edge>>,
    dormant_map: DormantMutRef<'a, MapState<K, V>>,
    alloc: A,
    _marker: PhantomData<&'a mut (K, V)>,
}

pub(super) struct OccupiedEntry<'a, K, V, A> {
    handle: Handle<NodeRef<marker::Mut<'a>, K, V, marker::LeafOrInternal>, marker::KV>,
    dormant_map: DormantMutRef<'a, MapState<K, V>>,
    alloc: A,
    _marker: PhantomData<&'a mut (K, V)>,
}

/*@
pred reserved(id: std::alloc::alloc_id_t, q: real) = [q]lifetime_token(id.lft);

pred_ctor root_value<K, V>(cid: i32)(v: std::option::Option<btree::node::Root<K, V>>) =
    [1/2]ghost_cell(cid, v);

pred_ctor map_value<K, V>(cid: i32)(v: btree::split_root_callers::MapState<K, V>) =
    [1/2]ghost_cell(cid, pair(v.root, v.length));

// The last component of split_root_info returns both capture loans on
// every exit. The context tracks the dormant token and the root separately.
pred_ctor sr_post<K, V>(t: thread_id_t, info: split_root_info<K, V>)(res: ()) =
    match info { split_root_info_ctor(id, root, h, rid, ctx, post, restore) => post() &*& restore() };

pred_ctor sr_drop<K, V>(t: thread_id_t, info: split_root_info<K, V>)() =
    match info { split_root_info_ctor(id, root, h, rid, ctx, post, restore) => restore() };

pred_ctor sr_unwind<K, V>(t: thread_id_t, info: split_root_info<K, V>)() =
    match info {
        split_root_info_ctor(id, root, h, rid, ctx, post, restore) =>
            restore() &*& ctx() &*& [1/2]ghost_cell::<*btree::node::LeafNode<K,V>>(rid, ?right) &*&
            (*root).parent |-> std::option::Option::None &*& (*root).parent_idx |-> _ &*&
            (*right).parent |-> std::option::Option::None &*& (*right).parent_idx |-> _
    };

lem own_first_slot<T>(t: thread_id_t, v: T, slots: list<std::mem::MaybeUninit<T>>)
    req <T>.own(t, v) &*& length(slots) == node_capacity();
    ens foreach(take(1, slot_update(0, std::mem::MaybeUninit::new(v), slots)), initialized_slot_own::<T>(t));
{
    close initialized_slot_own::<T>(t)(std::mem::MaybeUninit::new(v));
    close foreach(nil, initialized_slot_own::<T>(t));
    close foreach(cons(std::mem::MaybeUninit::new(v), nil), initialized_slot_own::<T>(t));
}

pred installed_root<K,V>(t: thread_id_t, id: std::alloc::alloc_id_t, rid: i32,
    old: btree::node::Root<K,V>, new: btree::node::Root<K,V>) =
    [1/2]ghost_cell::<*btree::node::LeafNode<K,V>>(rid, ?right) &*&
    new.height == old.height + 1 &*& new.node.as_ptr() as usize != 0 &*&
    internal_storage_open(id, new.node.as_ptr() as *btree::node::InternalNode<K,V>) &*&
    joined_pair(t, new.node.as_ptr(), old.node.as_ptr(), right) &*&
    ancestor_chain(t, new.node.as_ptr(), new.height, new.node.as_ptr(), new.height);

lem finish_new_root_push<K,V>(t: thread_id_t, id: std::alloc::alloc_id_t, rid: i32,
    old: btree::node::Root<K,V>, new: btree::node::Root<K,V>, k: K, v: V, right: btree::node::Root<K,V>,
    ks: list<std::mem::MaybeUninit<K>>, vs: list<std::mem::MaybeUninit<V>>,
    es: list<std::mem::MaybeUninit<std::ptr::NonNull<btree::node::LeafNode<K,V>>>>)
    req [1/2]ghost_cell(rid, right.node.as_ptr()) &*& new.height == old.height + 1 &*&
        new.height < usize::MAX &*& 0 <= old.height &*&
        btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::LeafOrInternal>(t,new) &*&
        internal_storage_open::<K,V>(id, ?ip) &*& new.node.as_ptr() as *btree::node::InternalNode<K,V> == ip &*&
        (*new.node.as_ptr()).parent |-> std::option::Option::None &*& (*new.node.as_ptr()).parent_idx |-> ?pi &*&
        (*new.node.as_ptr()).len |-> 1 as u16 &*&
        pointer_within_limits(&(*ip).data.len) == true &*& pointer_within_limits(&(*ip).data.keys) == true &*&
        pointer_within_limits(&(*ip).data.vals) == true &*& pointer_within_limits(&(*ip).edges) == true &*&
        std::slice::valid_span(key_storage(&(*ip).data),node_capacity()) == true &*&
        std::slice::valid_span(val_storage(&(*ip).data),node_capacity()) == true &*&
        std::slice::valid_span(edge_storage(ip),node_capacity()+1) == true &*&
        (key_storage(&(*ip).data) as pointer).address != 0 &*& (val_storage(&(*ip).data) as pointer).address != 0 &*&
        (edge_storage(ip) as pointer).address != 0 &*&
        length(ks) == node_capacity() &*& length(vs) == node_capacity() &*& length(es) == node_capacity()+1 &*&
        key_storage(&(*ip).data)[..node_capacity()] |-> slot_update(0, std::mem::MaybeUninit::new(k), ks) &*&
        val_storage(&(*ip).data)[..node_capacity()] |-> slot_update(0, std::mem::MaybeUninit::new(v), vs) &*&
        edge_storage(ip)[..node_capacity()+1] |-> slot_update(1, std::mem::MaybeUninit::new(right.node), es) &*&
        <K>.own(t, k) &*& <V>.own(t, v) &*& nth(0, es).inner() == some(old.node) &*&
        children_parent_fields(ip, 0, es, cons(0, nil), true) &*&
        (*right.node.as_ptr()).parent |-> std::option::Option::Some(std::ptr::NonNull::new(ip)) &*&
        (*right.node.as_ptr()).parent_idx |-> std::mem::MaybeUninit::new(1 as u16);
    ens installed_root(t, id, rid, old, new);
{
    open btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::LeafOrInternal>(t,new);
    std::ptr::NonNull_Sized_as_ptr(new.node);
    std::ptr::NonNull_new_as_ptr(old.node);
    std::ptr::NonNull_new_as_ptr(right.node);
    let es1 = slot_update(1, std::mem::MaybeUninit::new(right.node), es);
    nth_slot_update(0, 1, std::mem::MaybeUninit::new(right.node), es);
    nth_slot_update(1, 1, std::mem::MaybeUninit::new(right.node), es);
    open children_parent_fields(ip, 0, es, cons(0, nil), true);
    open children_parent_fields(ip, 0, es, nil, true);
    close children_parent_fields(ip, 1, es1, nil, true);
    close children_parent_fields(ip, 1, es1, cons(1, nil), true);
    close children_parent_fields(ip, 1, es1, cons(0, cons(1, nil)), true);
    std::iter::range_list_cons(0, 2);
    std::iter::range_list_cons(1, 2);
    own_first_slot(t, k, ks);
    own_first_slot(t, v, vs);
    close leaf_data_valid(t, new.node.as_ptr(), 1, _, _);
    close internal_node_valid(t, new.node.as_ptr(), 1, _, _, es1);
    close exists::<usize>(0);
    close joined_pair(t, new.node.as_ptr(), old.node.as_ptr(), right.node.as_ptr());
    close ancestor_chain(t, new.node.as_ptr(), new.height, new.node.as_ptr(), new.height);
    close installed_root(t, id, rid, old, new);
}
// Frame the node-side unwind resources after restoring the two borrowed fields.
pred failed_insert<K,V>(t: thread_id_t, id: std::alloc::alloc_id_t, rid: i32, orig: *btree::node::LeafNode<K,V>,
    len0: usize, root_node: *btree::node::LeafNode<K,V>, root_height: usize, ctx: pred(), post: pred()) =
    exists::<insert_unwind_phase>(?phase) &*&
    match phase {
        ins_u_clean =>
            ghost_cell(rid, orig) &*& exists::<*btree::node::LeafNode<K, V>>(?fresh) &*&
            leaf_data_valid::<K, V>(t, ?target, _, _, _) &*&
            (if len0 < node_capacity() { true } else { split_storage::<K, V>(t, id, _, fresh) }) &*&
            ancestor_chain(t, target, 0, root_node, root_height) &*&
            ctx(),
        ins_u_leaf_insert =>
            ghost_cell(rid, orig) &*&
            ancestor_chain::<K, V>(t, orig, 0, root_node, root_height) &*&
            ctx() &*&
            exists::<bool>(?clone_unwound) &*&
            if clone_unwound {
                leaf_data_valid::<K, V>(t, orig, len0, _, _)
            } else if len0 < node_capacity() {
                leaf_data_valid::<K, V>(t, orig, len0 + 1, _, _)
            } else {
                (*orig).len |-> ?u_len &*&
                key_storage(orig)[..node_capacity()] |-> ?kslots &*&
                val_storage(orig)[..node_capacity()] |-> ?vslots &*&
                exists::<usize>(?mid) &*& 0 <= mid &*& mid < len0 &*&
                foreach(take(mid, kslots), initialized_slot_own::<K>(t)) &*&
                foreach(take(mid, vslots), initialized_slot_own::<V>(t)) &*&
                foreach(take(len0 - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(t)) &*&
                foreach(take(len0 - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(t)) &*&
                if u_len == len0 {
                    nth(mid, kslots).inner() == some(?rk) &*&
                    nth(mid, vslots).inner() == some(?rv) &*&
                    <K>.own(t, rk) &*& <V>.own(t, rv)
                } else {
                    u_len == mid as u16 &*&
                    std::alloc::node_allocation::<btree::node::LeafNode<K, V>>(id, ?rp, ?rleaf) &*&
                    btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::Leaf>(t, _)
                }
            },
        ins_u_int_insert(plen) =>
            ghost_cell(rid, orig) &*& leaf_data_valid::<K, V>(t, ?target, _, _, _) &*&
            split_path(t, id, orig, _, target, _, _, ?right, _) &*&
            ancestor_chain::<K, V>(t, ?plp, ?ph, root_node, root_height) &*&
            0 < ph &*&
            ctx() &*&
            exists::<bool>(?clone_unwound) &*&
            if clone_unwound {
                internal_node_valid::<K, V>(t, plp, plen, _, _, ?pe) &*&
                children_parent_fields(plp as *btree::node::InternalNode<K, V>, plen, pe, std::iter::range_list(0, plen + 1), true) &*&
                btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::LeafOrInternal>(t, _) &*&
                (*right).parent |-> std::option::Option::None &*& (*right).parent_idx |-> _
            } else if plen < node_capacity() {
                joined_pair(t, plp, _, right)
            } else {
                (*plp).len |-> ?u_len &*&
                key_storage(plp)[..node_capacity()] |-> ?kslots &*&
                val_storage(plp)[..node_capacity()] |-> ?vslots &*&
                edge_storage(plp as *btree::node::InternalNode<K, V>)[..node_capacity() + 1] |-> ?eslots &*&
                (*right).parent |-> std::option::Option::None &*& (*right).parent_idx |-> _ &*&
                exists::<usize>(?mid) &*& 0 <= mid &*& mid < plen &*&
                foreach(take(mid, kslots), initialized_slot_own::<K>(t)) &*&
                foreach(take(mid, vslots), initialized_slot_own::<V>(t)) &*&
                foreach(take(plen - mid - 1, drop(mid + 1, kslots)), initialized_slot_own::<K>(t)) &*&
                foreach(take(plen - mid - 1, drop(mid + 1, vslots)), initialized_slot_own::<V>(t)) &*&
                children_parent_fields(plp as *btree::node::InternalNode<K, V>, plen, eslots, std::iter::range_list(0, mid + 1), true) &*&
                if u_len == plen {
                    nth(mid, kslots).inner() == some(?rk) &*&
                    nth(mid, vslots).inner() == some(?rv) &*&
                    <K>.own(t, rk) &*& <V>.own(t, rv) &*&
                    children_parent_fields(0 as *btree::node::InternalNode<K, V>, plen, eslots, std::iter::range_list(mid + 1, plen + 1), false)
                } else {
                    u_len == mid as u16 &*&
                    std::alloc::node_allocation::<btree::node::InternalNode<K, V>>(id, ?rp, ?rint) &*&
                    btree::node::NodeRef_own::<btree::node::marker::Owned, K, V, btree::node::marker::Internal>(t, _) &*&
                    children_parent_fields(rp, plen - mid - 1, Array_elems(rint.edges), std::iter::range_list(0, plen - mid), true)
                }
            },
        ins_u_split_root =>
            leaf_data_valid::<K, V>(t, ?target, _, _, _) &*& [1/2]ghost_cell::<*btree::node::LeafNode<K,V>>(rid, ?right) &*&
            split_path(t, id, orig, _, target, root_height, root_node, right, _) &*&
            ctx() &*& [1/2]ghost_cell(rid,right) &*&
            (*root_node).parent |-> std::option::Option::None &*& (*root_node).parent_idx |-> _ &*&
            (*right).parent |-> std::option::Option::None &*& (*right).parent_idx |-> _,
        ins_u_after_split_root =>
            exists::<*btree::node::LeafNode<K, V>>(?fresh) &*& leaf_data_valid::<K, V>(t, ?target, _, _, _) &*&
            [1/2]ghost_cell::<*btree::node::LeafNode<K,V>>(rid, ?right) &*&
            split_path(t, id, orig, fresh, target, root_height, root_node, right, _) &*&
            post()
    };
pred_ctor cursor_restore<'a,K,V>(d: *btree::borrow::DormantMutRef<'a,std::option::Option<btree::node::Root<K,V>>>, ptr: std::ptr::NonNull<std::option::Option<btree::node::Root<K,V>>>, loan: lifetime_t)() =
    (*d).ptr |-> ptr &*& [1/2]lifetime_token(loan);

pred_ctor cursor_ctx<'a,K,V>(t: thread_id_t, id: std::alloc::alloc_id_t,
    d: *btree::borrow::DormantMutRef<'a,std::option::Option<btree::node::Root<K,V>>>, ptr: std::ptr::NonNull<std::option::Option<btree::node::Root<K,V>>>,
    cid: i32, old: btree::node::Root<K,V>, n: usize)() =
    [?q]lifetime_token(id.lft) &*&
    end_reborrow_token(?prev, 'a, dormant_content::<std::option::Option<btree::node::Root<K,V>>>(t, ptr.as_ptr(), root_value::<K,V>(cid))) &*&
    [_]lifetime_dead_token(prev) &*& [1/2]ghost_cell(cid, std::option::Option::Some(old)) &*&
    0 <= old.height &*& old.height < usize::MAX - 1;

pred_ctor cursor_post<'a,K,V>(t: thread_id_t, id: std::alloc::alloc_id_t,
    d: *btree::borrow::DormantMutRef<'a,std::option::Option<btree::node::Root<K,V>>>, ptr: std::ptr::NonNull<std::option::Option<btree::node::Root<K,V>>>,
    cid: i32, old: btree::node::Root<K,V>, n: usize, rid: i32)() =
    end_reborrow_token(?next, 'a, dormant_content::<std::option::Option<btree::node::Root<K,V>>>(t, ptr.as_ptr(), root_value::<K,V>(cid))) &*&
    [_]lifetime_dead_token(next) &*& [1/2]ghost_cell::<std::option::Option<btree::node::Root<K,V>>>(cid, std::option::Option::Some(?new)) &*&
    installed_root(t,id,rid,old,new);

pred cursor_sr_cap<'a,K,V,A>(t: thread_id_t,
    d: *btree::borrow::DormantMutRef<'a,std::option::Option<btree::node::Root<K,V>>>, tag: *A, info: split_root_info<K,V>) =
    match info {
        split_root_info_ctor(id, root, h, rid, ctx, post, restore) =>
            std::alloc::is_AllocatorClone(typeid(A)) == true &*&
            [_]std::alloc::Allocator_share(?loan,t,tag,id) &*&
            [_]frac_borrow(loan,ref_initialized_::<A>(tag)) &*&
            exists::<pair<std::ptr::NonNull<std::option::Option<btree::node::Root<K,V>>>,pair<i32,pair<btree::node::Root<K,V>,usize>>>>(pair(?ptr,pair(?cid,pair(?old,?n)))) &*&
            old.node.as_ptr() == root &*& old.height == h &*&
            restore == cursor_restore::<'a,K,V>(d,ptr,loan) &*& restore() &*&
            ctx == cursor_ctx::<'a,K,V>(t,id,d,ptr,cid,old,n) &*&
            post == cursor_post::<'a,K,V>(t,id,d,ptr,cid,old,n,rid) &*&
            exists::<i32>(rid)
    };

lem cursor_sr_drop_lem<'a,K,V,A>(t: thread_id_t, info: split_root_info<K,V>,
    d: *btree::borrow::DormantMutRef<'a,std::option::Option<btree::node::Root<K,V>>>, tag: *A)
    req cursor_sr_cap::<'a,K,V,A>(t,d,tag,info);
    ens sr_drop::<K,V>(t,info)();
{
    open cursor_sr_cap::<'a,K,V,A>(t,d,tag,info);
    match info {
        split_root_info_ctor(id, root, h, rid, ctx, post, restore) => {
            open exists::<i32>(rid);
            open exists(_);
        }
    }

    close sr_drop::<K,V>(t,info)();
}
pred_ctor entry_restore<'a,K,V>(d: *btree::borrow::DormantMutRef<'a,btree::split_root_callers::MapState<K,V>>, ptr: std::ptr::NonNull<btree::split_root_callers::MapState<K,V>>, loan: lifetime_t)() =
    (*d).ptr |-> ptr &*& [1/2]lifetime_token(loan);

pred_ctor entry_ctx<'a,K,V>(t: thread_id_t, id: std::alloc::alloc_id_t,
    d: *btree::borrow::DormantMutRef<'a,btree::split_root_callers::MapState<K,V>>, ptr: std::ptr::NonNull<btree::split_root_callers::MapState<K,V>>,
    cid: i32, old: btree::node::Root<K,V>, n: usize)() =
    [?q]lifetime_token(id.lft) &*&
    end_reborrow_token(?prev, 'a, dormant_content::<btree::split_root_callers::MapState<K,V>>(t, ptr.as_ptr(), map_value::<K,V>(cid))) &*&
    [_]lifetime_dead_token(prev) &*& [1/2]ghost_cell(cid, pair(std::option::Option::Some(old),n)) &*&
    0 <= old.height &*& old.height < usize::MAX - 1;

pred_ctor entry_post<'a,K,V>(t: thread_id_t, id: std::alloc::alloc_id_t,
    d: *btree::borrow::DormantMutRef<'a,btree::split_root_callers::MapState<K,V>>, ptr: std::ptr::NonNull<btree::split_root_callers::MapState<K,V>>,
    cid: i32, old: btree::node::Root<K,V>, n: usize, rid: i32)() =
    end_reborrow_token(?next, 'a, dormant_content::<btree::split_root_callers::MapState<K,V>>(t, ptr.as_ptr(), map_value::<K,V>(cid))) &*&
    [_]lifetime_dead_token(next) &*& [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K,V>>,usize>>(cid, pair(std::option::Option::Some(?new),n)) &*&
    installed_root(t,id,rid,old,new);

pred entry_sr_cap<'a,K,V,A>(t: thread_id_t,
    d: *btree::borrow::DormantMutRef<'a,btree::split_root_callers::MapState<K,V>>, tag: *A, info: split_root_info<K,V>) =
    match info {
        split_root_info_ctor(id, root, h, rid, ctx, post, restore) =>
            std::alloc::is_AllocatorClone(typeid(A)) == true &*&
            [_]std::alloc::Allocator_share(?loan,t,tag,id) &*&
            [_]frac_borrow(loan,ref_initialized_::<A>(tag)) &*&
            exists::<pair<std::ptr::NonNull<btree::split_root_callers::MapState<K,V>>,pair<i32,pair<btree::node::Root<K,V>,usize>>>>(pair(?ptr,pair(?cid,pair(?old,?n)))) &*&
            old.node.as_ptr() == root &*& old.height == h &*&
            restore == entry_restore::<'a,K,V>(d,ptr,loan) &*& restore() &*&
            ctx == entry_ctx::<'a,K,V>(t,id,d,ptr,cid,old,n) &*&
            post == entry_post::<'a,K,V>(t,id,d,ptr,cid,old,n,rid) &*&
            exists::<i32>(rid)
    };

lem entry_sr_drop_lem<'a,K,V,A>(t: thread_id_t, info: split_root_info<K,V>,
    d: *btree::borrow::DormantMutRef<'a,btree::split_root_callers::MapState<K,V>>, tag: *A)
    req entry_sr_cap::<'a,K,V,A>(t,d,tag,info);
    ens sr_drop::<K,V>(t,info)();
{
    open entry_sr_cap::<'a,K,V,A>(t,d,tag,info);
    match info {
        split_root_info_ctor(id, root, h, rid, ctx, post, restore) => {
            open exists::<i32>(rid);
            open exists(_);
        }
    }

    close sr_drop::<K,V>(t,info)();
}

// The current edge and its actual parent chain can be consumed by the next insertion.
pred cursor_ready<'a,K,V,A>(t: thread_id_t, c: *btree::split_root_callers::CursorMut<'a,K,V,A>,
    id: std::alloc::alloc_id_t, n: usize) =
    (*c).current |-> ?cur &*&
    (*c).root |-> ?dm &*&
    (*c).length |-> ?length &*& *length |-> n &*& 0 <= n &*&
    (*c).alloc |-> ?a &*& *a |-> ?alloc &*& std::alloc::Allocator::<A>(t,alloc,id) &*&
    [?budget]lifetime_token(id.lft) &*&
    exists::<i32>(?cid) &*&
    end_reborrow_token(?prev,'a,dormant_content::<std::option::Option<btree::node::Root<K,V>>>(t,dm.ptr.as_ptr(),root_value::<K,V>(cid))) &*&
    [_]lifetime_dead_token(prev) &*& match cur {
        Option::None => n == 0 &*& [1/2]ghost_cell::<std::option::Option<btree::node::Root<K,V>>>(cid,std::option::Option::None),
        Option::Some(e) => [1/2]ghost_cell::<std::option::Option<btree::node::Root<K,V>>>(cid,std::option::Option::Some(?old)) &*&
            0 <= old.height &*& old.height <= n &*&
            e.node.height == 0 &*& leaf_data_valid(t,e.node.node.as_ptr(),?len,_,_) &*&
            0 <= e.idx &*& e.idx <= len &*& ancestor_chain(t,e.node.node.as_ptr(),0,old.node.as_ptr(),old.height)
    };

inductive storage_kind = unchanged | first_leaf | split_only | grew_root;

pred retained_nodes<K,V>(t: thread_id_t, id: std::alloc::alloc_id_t) =
    exists::<storage_kind>(?kind) &*& match kind {
        unchanged => true,
        first_leaf => leaf_storage_open::<K,V>(id,_),
        split_only => split_storage::<K,V>(t,id,_,_),
        grew_root => internal_storage_open::<K,V>(id,_) &*& split_storage::<K,V>(t,id,_,_)
    };

pred cursor_failed<'a,K,V,A>(t: thread_id_t, c: *btree::split_root_callers::CursorMut<'a,K,V,A>,
    id: std::alloc::alloc_id_t) =
    (*c).current |-> std::option::Option::None &*& (*c).root.ptr |-> ?ptr &*&
    (*c).length |-> ?length &*& *length |-> _ &*& (*c).alloc |-> ?a &*& *a |-> ?a1 &*& <A>.own(t,a1) &*&
    [?rem]lifetime_token(id.lft) &*& exists::<bool>(?cloning) &*&
    exists::<usize>(?empty) &*& if empty == 1 {
        exists::<i32>(?cid) &*& end_reborrow_token(_,'a,dormant_content::<std::option::Option<btree::node::Root<K,V>>>(t,ptr.as_ptr(),root_value::<K,V>(cid))) &*&
        [1/2]ghost_cell::<std::option::Option<btree::node::Root<K,V>>>(cid,std::option::Option::None) &*&
        if cloning { true } else {
            leaf_alloc_tag(?leaked) &*& if leaked {
                std::alloc::node_allocation::<btree::node::LeafNode<K,V>>(id,_,_) &*&
                btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::Leaf>(t,_)
            } else { true }
        }
    } else if cloning {
        exists::<lifetime_t>(?loan) &*& lifetime_token(loan) &*& ghost_cell::<*btree::node::LeafNode<K,V>>(_,?p) &*&
        exists::<i32>(?cid) &*& end_reborrow_token(_,'a,dormant_content::<std::option::Option<btree::node::Root<K,V>>>(t,ptr.as_ptr(),root_value::<K,V>(cid))) &*&
        [1/2]ghost_cell::<std::option::Option<btree::node::Root<K,V>>>(cid,_) &*& leaf_data_valid(t,p,_,_,_) &*& ancestor_chain(t,p,0,_,_)
    } else {
        failed_insert::<K,V>(t,id,_,_,_,_,_,_,_)
    };

pred<'a,K,V,A> <btree::split_root_callers::OccupiedEntry<'a,K,V,A>>.own(t,entry) =
    entry.handle.node.node.as_ptr() as usize != 0 &*& entry.dormant_map.ptr.as_ptr() as usize != 0 &*&
    <A>.own(t,entry.alloc);

lem btree::split_root_callers::OccupiedEntry_drop<'a,K,V,A>()
    req btree::split_root_callers::OccupiedEntry_own::<'a,K,V,A>(?t,?entry);
    ens btree::node::Handle_own::<btree::node::NodeRef<btree::node::marker::Mut<'a>,K,V,btree::node::marker::LeafOrInternal>,btree::node::marker::KV>(t,entry.handle) &*&
        btree::borrow::DormantMutRef_own::<'a,btree::split_root_callers::MapState<K,V>>(t,entry.dormant_map) &*& <A>.own(t,entry.alloc);
{
    open btree::split_root_callers::OccupiedEntry_own::<'a,K,V,A>(t,entry);
    own_nonnull_cursor(t,entry.handle.node);
    close btree::node::Handle_own::<btree::node::NodeRef<btree::node::marker::Mut<'a>,K,V,btree::node::marker::LeafOrInternal>,btree::node::marker::KV>(t,entry.handle);
    close btree::borrow::DormantMutRef_own::<'a,btree::split_root_callers::MapState<K,V>>(t,entry.dormant_map);
}

lem btree::split_root_callers::OccupiedEntry_send<'a,K,V,A>(t1: thread_id_t)
    req type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<A>() &*&
        is_Send(typeid(btree::split_root_callers::OccupiedEntry<'a,K,V,A>)) == true &*&
        btree::split_root_callers::OccupiedEntry_own::<'a,K,V,A>(?t,?entry);
    ens type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<A>() &*&
        btree::split_root_callers::OccupiedEntry_own::<'a,K,V,A>(t1,entry);
{
    open btree::split_root_callers::OccupiedEntry_own::<'a,K,V,A>(t,entry);
    Send::send::<A>(t,t1,entry.alloc);
    close btree::split_root_callers::OccupiedEntry_own::<'a,K,V,A>(t1,entry);
}

lem btree::split_root_callers::OccupiedEntry_own_mono<'a0,'a1,K,V,A0,A1>()
    req type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        lifetime_inclusion('a1,'a0) == true &*& is_subtype_of::<A0,A1>() == true &*&
        btree::split_root_callers::OccupiedEntry_own::<'a0,K,V,A0>(?t,?entry);
    ens type_interp::<K>() &*& type_interp::<V>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        btree::split_root_callers::OccupiedEntry_own::<'a1,K,V,A1>(t,
            btree::split_root_callers::OccupiedEntry::<'a1,K,V,A1> {
                handle: upcast(entry.handle), dormant_map: upcast(entry.dormant_map), alloc: upcast(entry.alloc) });
{
    open btree::split_root_callers::OccupiedEntry_own::<'a0,K,V,A0>(t,entry);
    own_mono::<A0,A1>(t,entry.alloc);
    close btree::split_root_callers::OccupiedEntry_own::<'a1,K,V,A1>(t,
        btree::split_root_callers::OccupiedEntry::<'a1,K,V,A1> {
            handle: upcast(entry.handle), dormant_map: upcast(entry.dormant_map), alloc: upcast(entry.alloc) });
}
@*/
impl<'a,K:'a,V:'a,A: AllocatorClone> CursorMut<'a,K,V,A> {
    pub(super) unsafe fn insert_after_unchecked(&mut self, key: K, value: V)
    /*@ req thread_token(currentThread) &*&
            cursor_ready::<'a,K,V,A>(currentThread,self,?id,?n) &*& n < usize::MAX - 1 &*&
            <K>.own(currentThread,key) &*& <V>.own(currentThread,value);
    @*//*@ ens thread_token(currentThread) &*& cursor_ready::<'a,K,V,A>(currentThread,self,id,n+1) &*&
            retained_nodes::<K,V>(currentThread,id);
    @*//*@ on_unwind_ens thread_token(currentThread) &*&
            (*self).current |-> std::option::Option::None &*& (*self).root.ptr |-> ?ptr &*&
            (*self).length |-> ?length &*& *length |-> _ &*& (*self).alloc |-> ?a &*& *a |-> ?a1 &*& <A>.own(currentThread,a1) &*&
            [?rem]lifetime_token(id.lft) &*& exists::<bool>(?cloning) &*&
            exists::<usize>(?empty) &*& if empty == 1 {
                exists::<i32>(?cid) &*& end_reborrow_token(_,'a,dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,ptr.as_ptr(),root_value::<K,V>(cid))) &*&
                [1/2]ghost_cell::<std::option::Option<btree::node::Root<K,V>>>(cid,std::option::Option::None) &*&
                if cloning { true } else {
                    leaf_alloc_tag(?leaked) &*& if leaked {
                        std::alloc::node_allocation::<btree::node::LeafNode<K,V>>(id,_,_) &*&
                        btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::Leaf>(currentThread,_)
                    } else { true }
                }
            } else if cloning {
                exists::<lifetime_t>(?loan) &*& lifetime_token(loan) &*& ghost_cell::<*btree::node::LeafNode<K,V>>(_,?p) &*&
                exists::<i32>(?cid) &*& end_reborrow_token(_,'a,dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,ptr.as_ptr(),root_value::<K,V>(cid))) &*&
                [1/2]ghost_cell::<std::option::Option<btree::node::Root<K,V>>>(cid,_) &*& leaf_data_valid(currentThread,p,_,_,_) &*& ancestor_chain(currentThread,p,0,_,_)
            } else {
                failed_insert::<K,V>(currentThread,id,_,_,_,_,_,_,_)
            };
    @*/{
        //@ open cursor_ready::<'a,K,V,A>(currentThread,self,id,n);
        //@ assert (*self).root |-> ?dm;
        //@ assert (*self).alloc |-> ?a;
        //@ assert [?budget]lifetime_token(id.lft);
        //@ assert exists::<i32>(?cid);
        //@ let d = &(*self).root;
        //@ let ptr = dm.ptr;
        //@ open_points_to(d);
        let edge = match self.current.take() {
            None => {
                //@ assert [?q_fn]lifetime_token(func_lft);
                //@ let slot = ptr.as_ptr();
                //@ let sub = begin_lifetime();
                //@ let active = lifetime_intersection(sub,'a);
                //@ lifetime_intersection_symm(sub,'a);
                //@ let content = dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid));
                //@ close exists::<pred(std::option::Option<btree::node::Root<K,V>>)>(root_value::<K,V>(cid));
                //@ close exists::<lifetime_t>(active);
                let root = unsafe { self.root.reborrow() };
                //@ let tag = precreate_ref(a);
                //@ std::alloc::init_ref_Allocator_for_clone::<A>(tag);
                //@ close exists::<usize>(1);
                //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(a,id));
                let leaf_alloc = self.alloc.clone/*@::on_unwind {
                    leak full_borrow(active,content);
                    end_lifetime(sub);
                    close_lifetime_intersection_dead_token(sub,'a);
                } @*/();
                //@ close exists::<bool>(false);
                let mut node = NodeRef::new_leaf/*@::on_unwind {
                    leak full_borrow(active,content);
                    end_lifetime(sub);
                    close_lifetime_intersection_dead_token(sub,'a);
                } @*/(leaf_alloc);
                //@ open exists::<bool>(false);
                //@ open exists::<i32>(cid);
                //@ let qa = lifetime_token_trade(func_lft,q_fn/2,'a);
                //@ lifetime_token_inv('a);
                //@ close_lifetime_intersection_token(qa/2,sub,'a);
                //@ open_full_borrow(qa/2,active,content);
                //@ open dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid))();
                //@ open root_value::<K,V>(cid)(_);
                //@ let lp = node.node.as_ptr();
                //@ expose_leaf(id,lp,budget/2);
                //@ assert key_storage(lp)[..node_capacity()] |-> ?ks;
                //@ assert val_storage(lp)[..node_capacity()] |-> ?vs;
                //@ close exists::<option<pair<lifetime_t,std::alloc::alloc_id_t>>>(none);
                let first = unsafe { node.borrow_mut().push_with_handle(key, value) };
                *root = Some(node.forget_type());
                //@ assert *slot |-> std::option::Option::Some(?new);
                //@ open btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::LeafOrInternal>(currentThread,new);
                //@ ghost_cell_mutate::<std::option::Option<btree::node::Root<K,V>>>(cid,std::option::Option::Some(new));
                //@ close root_value::<K,V>(cid)(std::option::Option::Some(new));
                //@ close dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid))();
                //@ close_full_borrow(content);
                //@ open_lifetime_intersection_token(qa/2,sub,'a);
                //@ lifetime_token_trade_back(qa,'a);
                //@ leak full_borrow(active,content);
                //@ end_lifetime(sub);
                //@ close_lifetime_intersection_dead_token(sub,'a);
                //@ close_points_to(d);
                *self.length += 1;
                self.current = Some(first.left_edge());
                //@ own_first_slot(currentThread,key,ks);
                //@ own_first_slot(currentThread,value,vs);
                //@ close leaf_data_valid(currentThread,lp,1,_,_);
                //@ close ancestor_chain(currentThread,lp,0,lp,0);
                //@ open exists::<usize>(1);
                //@ close exists::<storage_kind>(first_leaf);
                //@ close retained_nodes::<K,V>(currentThread,id);
                //@ close exists::<i32>(cid);
                //@ close cursor_ready::<'a,K,V,A>(currentThread,self,id,n+1);
                return;
            }
            Some(current) => current,
        };
        //@ let e = edge;
        //@ assert leaf_data_valid(currentThread,e.node.node.as_ptr(),?len,_,_);
        //@ assert [1/2]ghost_cell::<std::option::Option<btree::node::Root<K,V>>>(cid,std::option::Option::Some(?old));
        //@ close exists::<usize>(0);
        //@ let loan = begin_lifetime();
        //@ let rid = create_ghost_cell(e.node.node.as_ptr());
        // The allocator share lasts for the call, including closure destruction.
        //@ let ctx = cursor_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n);
        //@ let post = cursor_post::<'a,K,V>(currentThread,id,d,ptr,cid,old,n,rid);
        //@ let info = split_root_info_ctor::<K,V>(id,old.node.as_ptr(),old.height,rid,ctx,post,cursor_restore::<'a,K,V>(d,ptr,loan));
        //@ let alloc_ref = precreate_ref(a);
        //@ std::alloc::init_ref_Allocator_for_clone::<A>(alloc_ref);
        //@ close exists::<lifetime_t>(loan);
        //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(a,id));
        let handle = edge.insert_recursing/*@::on_unwind {
            open exists::<insert_unwind_phase>(?failed);
            if failed == ins_u_after_split_root {
                open sr_post::<K,V>(currentThread,info)(_);
            } else if failed == ins_u_split_root {
                open std::ops::fn_once_outcome::<()>(_,_,none);
                open sr_unwind::<K,V>(currentThread,info)();
            } else {
                open sr_drop::<K,V>(currentThread,info)();
            }
            open cursor_restore::<'a,K,V>(d,ptr,loan)();
            assert [?f]ref_initialized::<A>(?captured);
            close [f]ref_initialized_::<A>(captured)();
            close_frac_borrow(f,ref_initialized_::<A>(captured));
            end_lifetime(loan);
            borrow_end(loan,std::alloc::Allocator_full_borrow_content_::<A>(currentThread,a,id));
            std::alloc::open_Allocator_full_borrow_content_(currentThread,a,id);
            close exists::<insert_unwind_phase>(failed);
            close failed_insert(currentThread,id,rid,e.node.node.as_ptr(),len,old.node.as_ptr(),old.height,ctx,post);
            close exists::<bool>(false);
        } @*/(key, value, self.alloc.clone/*@::after {
            open exists::<lifetime_t>(loan);
            open exists::<i32>(cid);
            let tag = precreate_ref(a);
            std::alloc::close_Allocator_full_borrow_content_(currentThread,a);
            borrow(loan,std::alloc::Allocator_full_borrow_content_::<A>(currentThread,a,id));
            std::alloc::share_Allocator_full_borrow_content_(loan,currentThread,a,id);
            std::alloc::init_ref_Allocator_share(loan,currentThread,tag);
            let ftag = open_frac_borrow(loan,ref_initialized_::<A>(tag),1/2);
            open [ftag]ref_initialized_::<A>(tag)();
            close exists(pair(ptr,pair(cid,pair(old,n))));
            close exists::<i32>(rid);
            close cursor_restore::<'a,K,V>(d,ptr,loan)();
            close cursor_sr_cap::<'a,K,V,A>(currentThread,d,tag,info);
            close reserved(id, budget / 2);
            close cursor_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
            open reserved(id, _);
            close exists::<pred()>(ctx);
            close exists::<pair<pred(),pred()>>(pair(post,cursor_restore::<'a,K,V>(d,ptr,loan)));
        } @*/(), |ins|
        /*@ fn_once_contract cursor_sr_cap<'a,K,V,A>, split_root_arg_valid<K,V,'a>, sr_post<K,V>, sr_unwind<K,V>, sr_drop<K,V>, cursor_sr_drop_lem<'a,K,V,A>; @*/
        /*@ capture_lifetimes 'a, 'a; @*/
        /*@ req thread_token(currentThread) &*&
            std::alloc::is_AllocatorClone(typeid(A)) == true &*&
            [_]std::alloc::Allocator_share(?loan,currentThread,closure_env.1,?id) &*&
            [_]frac_borrow(loan,ref_initialized_::<A>(closure_env.1)) &*&
            exists::<pair<std::ptr::NonNull<std::option::Option<btree::node::Root<K,V>>>,pair<i32,pair<btree::node::Root<K,V>,usize>>>>(pair(?ptr,pair(?cid,pair(?old,?n)))) &*&
            exists::<i32>(?rid) &*&
            cursor_restore::<'a,K,V>(closure_env.0,ptr,loan)() &*&
            cursor_ctx::<'a,K,V>(currentThread,id,closure_env.0,ptr,cid,old,n)() &*&
            ins.left.node.as_ptr() == old.node.as_ptr() &*& ins.left.height == old.height &*&
            (*old.node.as_ptr()).parent |-> std::option::Option::None &*& (*old.node.as_ptr()).parent_idx |-> _ &*&
            <K>.own(currentThread, ins.kv.0) &*& <V>.own(currentThread, ins.kv.1) &*&
            ins.right.height == old.height &*&
            btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::LeafOrInternal>(currentThread,ins.right) &*&
            (*ins.right.node.as_ptr()).parent |-> std::option::Option::None &*& (*ins.right.node.as_ptr()).parent_idx |-> _ &*&
            [1/2]ghost_cell(rid,ins.right.node.as_ptr());
        @*//*@ ens thread_token(currentThread) &*&
            cursor_restore::<'a,K,V>(closure_env.0,ptr,loan)() &*&
            cursor_post::<'a,K,V>(currentThread,id,closure_env.0,ptr,cid,old,n,rid)();
        @*//*@ on_unwind_ens thread_token(currentThread) &*&
            cursor_restore::<'a,K,V>(closure_env.0,ptr,loan)() &*&
            cursor_ctx::<'a,K,V>(currentThread,id,closure_env.0,ptr,cid,old,n)() &*&
            [1/2]ghost_cell(rid,ins.right.node.as_ptr()) &*&
            (*old.node.as_ptr()).parent |-> std::option::Option::None &*& (*old.node.as_ptr()).parent_idx |-> _ &*&
            (*ins.right.node.as_ptr()).parent |-> std::option::Option::None &*& (*ins.right.node.as_ptr()).parent_idx |-> _;
        @*/{
            //@ assert [?q_fn]lifetime_token(?k_fn);
            //@ let d = closure_env.0;
            //@ let tag = closure_env.1;
            //@ let slot = ptr.as_ptr();
            //@ open_points_to(&ins);
            //@ let right = ins.right;
            //@ let kv = ins.kv;
            //@ let k = kv.0;
            //@ let v = kv.1;
            //@ open exists::<i32>(rid);
            //@ open exists(pair(ptr,pair(cid,pair(old,n))));
            //@ open btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::LeafOrInternal>(currentThread,right);
            //@ own_nonnull_cursor(currentThread, ins.left);
            //@ open_points_to(&closure_env);
            drop(ins.left);
            //@ open cursor_restore::<'a,K,V>(d,ptr,loan)();
            //@ open cursor_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
            //@ assert [?budget]lifetime_token(id.lft);
            //@ let sub = begin_lifetime();
            //@ let active = lifetime_intersection(sub, 'a);
            //@ lifetime_intersection_symm(sub, 'a);
            //@ let content = dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread, slot, root_value::<K,V>(cid));
            //@ let qa = lifetime_token_trade(k_fn, q_fn / 2, 'a);
            //@ lifetime_token_inv('a);
            //@ close_lifetime_intersection_token(qa / 2, sub, 'a);
            //@ close exists::<pred(std::option::Option<btree::node::Root<K,V>>)>(root_value::<K,V>(cid));
            //@ close exists::<lifetime_t>(active);
            let root = unsafe { self.root.reborrow/*@::after {
                open_full_borrow(qa / 2, active, content);
                open dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid))();
                open root_value::<K,V>(cid)(_);
            } @*/().as_mut().unwrap() };
            //@ let fr = open_frac_borrow(loan,ref_initialized_::<A>(tag),1/4);
            //@ open [fr]ref_initialized_::<A>(tag)();
            //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_shared(loan,1/4,id));
            root.push_internal_level/*@::after {
                close [fr]ref_initialized_::<A>(tag)();
                close_frac_borrow(fr,ref_initialized_::<A>(tag));
                assert *std::option::Option_Some_0_ptr(slot) |-> ?new;
                std::ptr::NonNull_Sized_as_ptr(new.node);
                expose_internal(id, new.node.as_ptr() as *btree::node::InternalNode<K,V>, budget);
                let ip = new.node.as_ptr() as *btree::node::InternalNode<K,V>;
                assert key_storage(&(*ip).data)[..node_capacity()] |-> ?ks;
                assert val_storage(&(*ip).data)[..node_capacity()] |-> ?vs;
                assert edge_storage(ip)[..node_capacity()+1] |-> ?es;
                close exists(pair(ks,pair(vs,es)));
            } @*/(self.alloc.clone/*@::on_unwind {
                close [fr]ref_initialized_::<A>(tag)();
                close_frac_borrow(fr,ref_initialized_::<A>(tag));
                std::option::close_points_to_Option_Some(slot);
                assert *slot |-> ?updated; close root_value::<K,V>(cid)(updated);
                close dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid))();
                close_full_borrow(content);
                open_lifetime_intersection_token(qa / 2, sub, 'a);
                lifetime_token_trade_back(qa, 'a);
                leak full_borrow(active,content);
                end_lifetime(sub);
                close_lifetime_intersection_dead_token(sub,'a);
                close cursor_restore::<'a,K,V>(d,ptr,loan)();
                close cursor_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
            } @*/()).push/*@::after {
                assert *std::option::Option_Some_0_ptr(slot) |-> ?new;
                let ip = new.node.as_ptr() as *btree::node::InternalNode<K,V>;
                open exists(pair(?ks,pair(?vs,?es)));
                finish_new_root_push(currentThread,id,rid,old,new,k,v,right,ks,vs,es);
                std::option::close_points_to_Option_Some(slot);
                ghost_cell_mutate::<std::option::Option<btree::node::Root<K,V>>>(cid,std::option::Option::Some(new));
                assert *slot |-> ?updated; close root_value::<K,V>(cid)(updated);
                close dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid))();
                close_full_borrow(content);
                open_lifetime_intersection_token(qa / 2, sub, 'a);
                lifetime_token_trade_back(qa, 'a);
                leak full_borrow(active,content);
                end_lifetime(sub);
                close_lifetime_intersection_dead_token(sub,'a);
                close cursor_restore::<'a,K,V>(d,ptr,loan)();
                close cursor_post::<'a,K,V>(currentThread,id,d,ptr,cid,old,n,rid)();
            } @*/(ins.kv.0, ins.kv.1, ins.right)
        });
        //@ open exists::<insert_unwind_phase>(?phase);
        //@ open exists::<*btree::node::LeafNode<K,V>>(?fresh);
        /*@ if phase == ins_u_after_split_root {
            open sr_post::<K,V>(currentThread,info)(_);
            open cursor_post::<'a,K,V>(currentThread,id,d,ptr,cid,old,n,rid)();
            open installed_root(currentThread,id,rid,old,?new);
            assert [1/2]ghost_cell::<*btree::node::LeafNode<K,V>>(rid,?r);
            connect_path(currentThread,id,old.height,old.node.as_ptr(),r,new.node.as_ptr());
            close exists::<storage_kind>(grew_root);
        } else {
            open sr_drop::<K,V>(currentThread,info)();
            open cursor_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
            merge_fractions lifetime_token(id.lft);
            close exists::<storage_kind>(if len < node_capacity() { unchanged } else { split_only });
        } @*/
        //@ open exists::<usize>(0);
        //@ close retained_nodes::<K,V>(currentThread,id);
        //@ leak ghost_cell::<*btree::node::LeafNode<K,V>>(rid,_);
        //@ open cursor_restore::<'a,K,V>(d,ptr,loan)();
        //@ assert [?f]ref_initialized::<A>(?captured);
        //@ close [f]ref_initialized_::<A>(captured)();
        //@ close_frac_borrow(f,ref_initialized_::<A>(captured));
        //@ end_lifetime(loan);
        //@ borrow_end(loan,std::alloc::Allocator_full_borrow_content_::<A>(currentThread,a,id));
        //@ std::alloc::open_Allocator_full_borrow_content_(currentThread,a,id);
        //@ close_points_to(d);
        //@ open leaf_data_valid(currentThread,handle.node.node.as_ptr(),?target_len,?ks,?vs);
        self.current = Some(handle.left_edge());
        *self.length += 1;
        //@ close leaf_data_valid(currentThread,handle.node.node.as_ptr(),target_len,ks,vs);
        //@ close exists::<i32>(cid);
        //@ close cursor_ready::<'a,K,V,A>(currentThread,self,id,n+1);
    }
}

impl<'a,K:'a,V:'a,A: AllocatorClone> CursorMut<'a,K,V,A> {
    pub(super) unsafe fn insert_before_unchecked(&mut self, key: K, value: V)
    /*@ req thread_token(currentThread) &*&
            cursor_ready::<'a,K,V,A>(currentThread,self,?id,?n) &*& n < usize::MAX - 1 &*&
            <K>.own(currentThread,key) &*& <V>.own(currentThread,value);
    @*//*@ ens thread_token(currentThread) &*& cursor_ready::<'a,K,V,A>(currentThread,self,id,n+1) &*&
            retained_nodes::<K,V>(currentThread,id);
    @*//*@ on_unwind_ens thread_token(currentThread) &*&
            (*self).current |-> std::option::Option::None &*& (*self).root.ptr |-> ?ptr &*&
            (*self).length |-> ?length &*& *length |-> _ &*& (*self).alloc |-> ?a &*& *a |-> ?a1 &*& <A>.own(currentThread,a1) &*&
            [?rem]lifetime_token(id.lft) &*& exists::<bool>(?cloning) &*&
            exists::<usize>(?empty) &*& if empty == 1 {
                exists::<i32>(?cid) &*& end_reborrow_token(_,'a,dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,ptr.as_ptr(),root_value::<K,V>(cid))) &*&
                [1/2]ghost_cell::<std::option::Option<btree::node::Root<K,V>>>(cid,std::option::Option::None) &*&
                if cloning { true } else {
                    leaf_alloc_tag(?leaked) &*& if leaked {
                        std::alloc::node_allocation::<btree::node::LeafNode<K,V>>(id,_,_) &*&
                        btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::Leaf>(currentThread,_)
                    } else { true }
                }
            } else if cloning {
                exists::<lifetime_t>(?loan) &*& lifetime_token(loan) &*& ghost_cell::<*btree::node::LeafNode<K,V>>(_,?p) &*&
                exists::<i32>(?cid) &*& end_reborrow_token(_,'a,dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,ptr.as_ptr(),root_value::<K,V>(cid))) &*&
                [1/2]ghost_cell::<std::option::Option<btree::node::Root<K,V>>>(cid,_) &*& leaf_data_valid(currentThread,p,_,_,_) &*& ancestor_chain(currentThread,p,0,_,_)
            } else {
                failed_insert::<K,V>(currentThread,id,_,_,_,_,_,_,_)
            };
    @*/{
        //@ open cursor_ready::<'a,K,V,A>(currentThread,self,id,n);
        //@ assert (*self).root |-> ?dm;
        //@ assert (*self).alloc |-> ?a;
        //@ assert [?budget]lifetime_token(id.lft);
        //@ assert exists::<i32>(?cid);
        //@ let d = &(*self).root;
        //@ let ptr = dm.ptr;
        //@ open_points_to(d);
        let edge = match self.current.take() {
            None => {
                //@ assert [?q_fn]lifetime_token(func_lft);
                //@ let slot = ptr.as_ptr();
                //@ let sub = begin_lifetime();
                //@ let active = lifetime_intersection(sub,'a);
                //@ lifetime_intersection_symm(sub,'a);
                //@ let content = dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid));
                //@ close exists::<pred(std::option::Option<btree::node::Root<K,V>>)>(root_value::<K,V>(cid));
                //@ close exists::<lifetime_t>(active);
                let root = unsafe { self.root.reborrow() };
                //@ let tag = precreate_ref(a);
                //@ std::alloc::init_ref_Allocator_for_clone::<A>(tag);
                //@ close exists::<usize>(1);
                //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(a,id));
                let leaf_alloc = self.alloc.clone/*@::on_unwind {
                    leak full_borrow(active,content);
                    end_lifetime(sub);
                    close_lifetime_intersection_dead_token(sub,'a);
                } @*/();
                //@ close exists::<bool>(false);
                let mut node = NodeRef::new_leaf/*@::on_unwind {
                    leak full_borrow(active,content);
                    end_lifetime(sub);
                    close_lifetime_intersection_dead_token(sub,'a);
                } @*/(leaf_alloc);
                //@ open exists::<bool>(false);
                //@ open exists::<i32>(cid);
                //@ let qa = lifetime_token_trade(func_lft,q_fn/2,'a);
                //@ lifetime_token_inv('a);
                //@ close_lifetime_intersection_token(qa/2,sub,'a);
                //@ open_full_borrow(qa/2,active,content);
                //@ open dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid))();
                //@ open root_value::<K,V>(cid)(_);
                //@ let lp = node.node.as_ptr();
                //@ expose_leaf(id,lp,budget/2);
                //@ assert key_storage(lp)[..node_capacity()] |-> ?ks;
                //@ assert val_storage(lp)[..node_capacity()] |-> ?vs;
                //@ close exists::<option<pair<lifetime_t,std::alloc::alloc_id_t>>>(none);
                let first = unsafe { node.borrow_mut().push_with_handle(key, value) };
                *root = Some(node.forget_type());
                //@ assert *slot |-> std::option::Option::Some(?new);
                //@ open btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::LeafOrInternal>(currentThread,new);
                //@ ghost_cell_mutate::<std::option::Option<btree::node::Root<K,V>>>(cid,std::option::Option::Some(new));
                //@ close root_value::<K,V>(cid)(std::option::Option::Some(new));
                //@ close dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid))();
                //@ close_full_borrow(content);
                //@ open_lifetime_intersection_token(qa/2,sub,'a);
                //@ lifetime_token_trade_back(qa,'a);
                //@ leak full_borrow(active,content);
                //@ end_lifetime(sub);
                //@ close_lifetime_intersection_dead_token(sub,'a);
                //@ close_points_to(d);
                *self.length += 1;
                self.current = Some(first.right_edge());
                //@ own_first_slot(currentThread,key,ks);
                //@ own_first_slot(currentThread,value,vs);
                //@ close leaf_data_valid(currentThread,lp,1,_,_);
                //@ close ancestor_chain(currentThread,lp,0,lp,0);
                //@ open exists::<usize>(1);
                //@ close exists::<storage_kind>(first_leaf);
                //@ close retained_nodes::<K,V>(currentThread,id);
                //@ close exists::<i32>(cid);
                //@ close cursor_ready::<'a,K,V,A>(currentThread,self,id,n+1);
                return;
            }
            Some(current) => current,
        };
        //@ let e = edge;
        //@ assert leaf_data_valid(currentThread,e.node.node.as_ptr(),?len,_,_);
        //@ assert [1/2]ghost_cell::<std::option::Option<btree::node::Root<K,V>>>(cid,std::option::Option::Some(?old));
        //@ close exists::<usize>(0);
        //@ let loan = begin_lifetime();
        //@ let rid = create_ghost_cell(e.node.node.as_ptr());
        // The allocator share lasts for the call, including closure destruction.
        //@ let ctx = cursor_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n);
        //@ let post = cursor_post::<'a,K,V>(currentThread,id,d,ptr,cid,old,n,rid);
        //@ let info = split_root_info_ctor::<K,V>(id,old.node.as_ptr(),old.height,rid,ctx,post,cursor_restore::<'a,K,V>(d,ptr,loan));
        //@ let alloc_ref = precreate_ref(a);
        //@ std::alloc::init_ref_Allocator_for_clone::<A>(alloc_ref);
        //@ close exists::<lifetime_t>(loan);
        //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(a,id));
        let handle = edge.insert_recursing/*@::on_unwind {
            open exists::<insert_unwind_phase>(?failed);
            if failed == ins_u_after_split_root {
                open sr_post::<K,V>(currentThread,info)(_);
            } else if failed == ins_u_split_root {
                open std::ops::fn_once_outcome::<()>(_,_,none);
                open sr_unwind::<K,V>(currentThread,info)();
            } else {
                open sr_drop::<K,V>(currentThread,info)();
            }
            open cursor_restore::<'a,K,V>(d,ptr,loan)();
            assert [?f]ref_initialized::<A>(?captured);
            close [f]ref_initialized_::<A>(captured)();
            close_frac_borrow(f,ref_initialized_::<A>(captured));
            end_lifetime(loan);
            borrow_end(loan,std::alloc::Allocator_full_borrow_content_::<A>(currentThread,a,id));
            std::alloc::open_Allocator_full_borrow_content_(currentThread,a,id);
            close exists::<insert_unwind_phase>(failed);
            close failed_insert(currentThread,id,rid,e.node.node.as_ptr(),len,old.node.as_ptr(),old.height,ctx,post);
            close exists::<bool>(false);
        } @*/(key, value, self.alloc.clone/*@::after {
            open exists::<lifetime_t>(loan);
            open exists::<i32>(cid);
            let tag = precreate_ref(a);
            std::alloc::close_Allocator_full_borrow_content_(currentThread,a);
            borrow(loan,std::alloc::Allocator_full_borrow_content_::<A>(currentThread,a,id));
            std::alloc::share_Allocator_full_borrow_content_(loan,currentThread,a,id);
            std::alloc::init_ref_Allocator_share(loan,currentThread,tag);
            let ftag = open_frac_borrow(loan,ref_initialized_::<A>(tag),1/2);
            open [ftag]ref_initialized_::<A>(tag)();
            close exists(pair(ptr,pair(cid,pair(old,n))));
            close exists::<i32>(rid);
            close cursor_restore::<'a,K,V>(d,ptr,loan)();
            close cursor_sr_cap::<'a,K,V,A>(currentThread,d,tag,info);
            close reserved(id, budget / 2);
            close cursor_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
            open reserved(id, _);
            close exists::<pred()>(ctx);
            close exists::<pair<pred(),pred()>>(pair(post,cursor_restore::<'a,K,V>(d,ptr,loan)));
        } @*/(), |ins|
        /*@ fn_once_contract cursor_sr_cap<'a,K,V,A>, split_root_arg_valid<K,V,'a>, sr_post<K,V>, sr_unwind<K,V>, sr_drop<K,V>, cursor_sr_drop_lem<'a,K,V,A>; @*/
        /*@ capture_lifetimes 'a, 'a; @*/
        /*@ req thread_token(currentThread) &*&
            std::alloc::is_AllocatorClone(typeid(A)) == true &*&
            [_]std::alloc::Allocator_share(?loan,currentThread,closure_env.1,?id) &*&
            [_]frac_borrow(loan,ref_initialized_::<A>(closure_env.1)) &*&
            exists::<pair<std::ptr::NonNull<std::option::Option<btree::node::Root<K,V>>>,pair<i32,pair<btree::node::Root<K,V>,usize>>>>(pair(?ptr,pair(?cid,pair(?old,?n)))) &*&
            exists::<i32>(?rid) &*&
            cursor_restore::<'a,K,V>(closure_env.0,ptr,loan)() &*&
            cursor_ctx::<'a,K,V>(currentThread,id,closure_env.0,ptr,cid,old,n)() &*&
            ins.left.node.as_ptr() == old.node.as_ptr() &*& ins.left.height == old.height &*&
            (*old.node.as_ptr()).parent |-> std::option::Option::None &*& (*old.node.as_ptr()).parent_idx |-> _ &*&
            <K>.own(currentThread, ins.kv.0) &*& <V>.own(currentThread, ins.kv.1) &*&
            ins.right.height == old.height &*&
            btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::LeafOrInternal>(currentThread,ins.right) &*&
            (*ins.right.node.as_ptr()).parent |-> std::option::Option::None &*& (*ins.right.node.as_ptr()).parent_idx |-> _ &*&
            [1/2]ghost_cell(rid,ins.right.node.as_ptr());
        @*//*@ ens thread_token(currentThread) &*&
            cursor_restore::<'a,K,V>(closure_env.0,ptr,loan)() &*&
            cursor_post::<'a,K,V>(currentThread,id,closure_env.0,ptr,cid,old,n,rid)();
        @*//*@ on_unwind_ens thread_token(currentThread) &*&
            cursor_restore::<'a,K,V>(closure_env.0,ptr,loan)() &*&
            cursor_ctx::<'a,K,V>(currentThread,id,closure_env.0,ptr,cid,old,n)() &*&
            [1/2]ghost_cell(rid,ins.right.node.as_ptr()) &*&
            (*old.node.as_ptr()).parent |-> std::option::Option::None &*& (*old.node.as_ptr()).parent_idx |-> _ &*&
            (*ins.right.node.as_ptr()).parent |-> std::option::Option::None &*& (*ins.right.node.as_ptr()).parent_idx |-> _;
        @*/{
            //@ assert [?q_fn]lifetime_token(?k_fn);
            //@ let d = closure_env.0;
            //@ let tag = closure_env.1;
            //@ let slot = ptr.as_ptr();
            //@ open_points_to(&ins);
            //@ let right = ins.right;
            //@ let kv = ins.kv;
            //@ let k = kv.0;
            //@ let v = kv.1;
            //@ open exists::<i32>(rid);
            //@ open exists(pair(ptr,pair(cid,pair(old,n))));
            //@ open btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::LeafOrInternal>(currentThread,right);
            //@ own_nonnull_cursor(currentThread, ins.left);
            //@ open_points_to(&closure_env);
            drop(ins.left);
            //@ open cursor_restore::<'a,K,V>(d,ptr,loan)();
            //@ open cursor_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
            //@ assert [?budget]lifetime_token(id.lft);
            //@ let sub = begin_lifetime();
            //@ let active = lifetime_intersection(sub, 'a);
            //@ lifetime_intersection_symm(sub, 'a);
            //@ let content = dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread, slot, root_value::<K,V>(cid));
            //@ let qa = lifetime_token_trade(k_fn, q_fn / 2, 'a);
            //@ lifetime_token_inv('a);
            //@ close_lifetime_intersection_token(qa / 2, sub, 'a);
            //@ close exists::<pred(std::option::Option<btree::node::Root<K,V>>)>(root_value::<K,V>(cid));
            //@ close exists::<lifetime_t>(active);
            let root = unsafe { self.root.reborrow/*@::after {
                open_full_borrow(qa / 2, active, content);
                open dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid))();
                open root_value::<K,V>(cid)(_);
            } @*/().as_mut().unwrap() };
            //@ let fr = open_frac_borrow(loan,ref_initialized_::<A>(tag),1/4);
            //@ open [fr]ref_initialized_::<A>(tag)();
            //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_shared(loan,1/4,id));
            root.push_internal_level/*@::after {
                close [fr]ref_initialized_::<A>(tag)();
                close_frac_borrow(fr,ref_initialized_::<A>(tag));
                assert *std::option::Option_Some_0_ptr(slot) |-> ?new;
                std::ptr::NonNull_Sized_as_ptr(new.node);
                expose_internal(id, new.node.as_ptr() as *btree::node::InternalNode<K,V>, budget);
                let ip = new.node.as_ptr() as *btree::node::InternalNode<K,V>;
                assert key_storage(&(*ip).data)[..node_capacity()] |-> ?ks;
                assert val_storage(&(*ip).data)[..node_capacity()] |-> ?vs;
                assert edge_storage(ip)[..node_capacity()+1] |-> ?es;
                close exists(pair(ks,pair(vs,es)));
            } @*/(self.alloc.clone/*@::on_unwind {
                close [fr]ref_initialized_::<A>(tag)();
                close_frac_borrow(fr,ref_initialized_::<A>(tag));
                std::option::close_points_to_Option_Some(slot);
                assert *slot |-> ?updated; close root_value::<K,V>(cid)(updated);
                close dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid))();
                close_full_borrow(content);
                open_lifetime_intersection_token(qa / 2, sub, 'a);
                lifetime_token_trade_back(qa, 'a);
                leak full_borrow(active,content);
                end_lifetime(sub);
                close_lifetime_intersection_dead_token(sub,'a);
                close cursor_restore::<'a,K,V>(d,ptr,loan)();
                close cursor_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
            } @*/()).push/*@::after {
                assert *std::option::Option_Some_0_ptr(slot) |-> ?new;
                let ip = new.node.as_ptr() as *btree::node::InternalNode<K,V>;
                open exists(pair(?ks,pair(?vs,?es)));
                finish_new_root_push(currentThread,id,rid,old,new,k,v,right,ks,vs,es);
                std::option::close_points_to_Option_Some(slot);
                ghost_cell_mutate::<std::option::Option<btree::node::Root<K,V>>>(cid,std::option::Option::Some(new));
                assert *slot |-> ?updated; close root_value::<K,V>(cid)(updated);
                close dormant_content::<std::option::Option<btree::node::Root<K,V>>>(currentThread,slot,root_value::<K,V>(cid))();
                close_full_borrow(content);
                open_lifetime_intersection_token(qa / 2, sub, 'a);
                lifetime_token_trade_back(qa, 'a);
                leak full_borrow(active,content);
                end_lifetime(sub);
                close_lifetime_intersection_dead_token(sub,'a);
                close cursor_restore::<'a,K,V>(d,ptr,loan)();
                close cursor_post::<'a,K,V>(currentThread,id,d,ptr,cid,old,n,rid)();
            } @*/(ins.kv.0, ins.kv.1, ins.right)
        });
        //@ open exists::<insert_unwind_phase>(?phase);
        //@ open exists::<*btree::node::LeafNode<K,V>>(?fresh);
        /*@ if phase == ins_u_after_split_root {
            open sr_post::<K,V>(currentThread,info)(_);
            open cursor_post::<'a,K,V>(currentThread,id,d,ptr,cid,old,n,rid)();
            open installed_root(currentThread,id,rid,old,?new);
            assert [1/2]ghost_cell::<*btree::node::LeafNode<K,V>>(rid,?r);
            connect_path(currentThread,id,old.height,old.node.as_ptr(),r,new.node.as_ptr());
            close exists::<storage_kind>(grew_root);
        } else {
            open sr_drop::<K,V>(currentThread,info)();
            open cursor_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
            merge_fractions lifetime_token(id.lft);
            close exists::<storage_kind>(if len < node_capacity() { unchanged } else { split_only });
        } @*/
        //@ open exists::<usize>(0);
        //@ close retained_nodes::<K,V>(currentThread,id);
        //@ leak ghost_cell::<*btree::node::LeafNode<K,V>>(rid,_);
        //@ open cursor_restore::<'a,K,V>(d,ptr,loan)();
        //@ assert [?f]ref_initialized::<A>(?captured);
        //@ close [f]ref_initialized_::<A>(captured)();
        //@ close_frac_borrow(f,ref_initialized_::<A>(captured));
        //@ end_lifetime(loan);
        //@ borrow_end(loan,std::alloc::Allocator_full_borrow_content_::<A>(currentThread,a,id));
        //@ std::alloc::open_Allocator_full_borrow_content_(currentThread,a,id);
        //@ close_points_to(d);
        //@ open leaf_data_valid(currentThread,handle.node.node.as_ptr(),?target_len,?ks,?vs);
        self.current = Some(handle.right_edge());
        *self.length += 1;
        //@ close leaf_data_valid(currentThread,handle.node.node.as_ptr(),target_len,ks,vs);
        //@ close exists::<i32>(cid);
        //@ close cursor_ready::<'a,K,V,A>(currentThread,self,id,n+1);
    }
}

// The insert_recursing call site is the Some(handle) arm. A vacant entry
// with no existing leaf follows the separate initial-allocation path in entry.rs.
impl<'a,K:'a,V:'a,A: AllocatorClone> VacantEntry<'a,K,V,A> {
    pub(super) fn insert_entry(mut self, value: V) -> OccupiedEntry<'a,K,V,A>
    /*@ req thread_token(currentThread) &*& self.handle == std::option::Option::Some(?e) &*&
            <K>.own(currentThread,self.key) &*& <V>.own(currentThread,value) &*&
            self.dormant_map.ptr.as_ptr() as usize != 0 &*&
            std::alloc::Allocator::<A>(currentThread,self.alloc,?id) &*& [?budget]lifetime_token(id.lft) &*&
            exists::<i32>(?cid) &*&
            end_reborrow_token(?prev,'a,dormant_content::<btree::split_root_callers::MapState<K,V>>(currentThread,self.dormant_map.ptr.as_ptr(),map_value::<K,V>(cid))) &*&
            [_]lifetime_dead_token(prev) &*& [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K,V>>,usize>>(cid,pair(std::option::Option::Some(?old),?n)) &*&
            n < usize::MAX &*& 0 <= old.height &*& old.height < usize::MAX - 1 &*&
            e.node.height == 0 &*& leaf_data_valid(currentThread,e.node.node.as_ptr(),?len,_,_) &*&
            0 <= e.idx &*& e.idx <= len &*& ancestor_chain(currentThread,e.node.node.as_ptr(),0,old.node.as_ptr(),old.height);
    @*//*@ ens thread_token(currentThread) &*&
            result.dormant_map.ptr == self.dormant_map.ptr &*& std::alloc::Allocator::<A>(currentThread,result.alloc,id) &*&
            [?remaining]lifetime_token(id.lft) &*& retained_nodes::<K,V>(currentThread,id) &*&
            end_reborrow_token(?next,'a,dormant_content::<btree::split_root_callers::MapState<K,V>>(currentThread,result.dormant_map.ptr.as_ptr(),map_value::<K,V>(cid))) &*&
            [_]lifetime_dead_token(next) &*& [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K,V>>,usize>>(cid,pair(std::option::Option::Some(?root),n+1)) &*&
            result.handle.node.height == 0 &*& leaf_data_valid(currentThread,result.handle.node.node.as_ptr(),?count,_,_) &*&
            0 <= result.handle.idx &*& result.handle.idx < count &*&
            ancestor_chain(currentThread,result.handle.node.node.as_ptr(),0,root.node.as_ptr(),root.height);
    @*//*@ on_unwind_ens thread_token(currentThread) &*&
            [?rem]lifetime_token(id.lft) &*& exists::<bool>(?cloning) &*&
            if cloning {
                exists::<lifetime_t>(?loan) &*& lifetime_token(loan) &*& ghost_cell(_,e.node.node.as_ptr()) &*&
                exists::<i32>(cid) &*& end_reborrow_token(prev,'a,dormant_content::<btree::split_root_callers::MapState<K,V>>(currentThread,self.dormant_map.ptr.as_ptr(),map_value::<K,V>(cid))) &*&
                [1/2]ghost_cell::<pair<std::option::Option<btree::node::Root<K,V>>,usize>>(cid,pair(std::option::Option::Some(old),n)) &*& leaf_data_valid(currentThread,e.node.node.as_ptr(),len,_,_) &*&
                ancestor_chain(currentThread,e.node.node.as_ptr(),0,old.node.as_ptr(),old.height)
            } else {
                failed_insert(currentThread,id,_,e.node.node.as_ptr(),len,old.node.as_ptr(),old.height,_,_)
            };
    @*/{
        //@ assert [?q_fn]lifetime_token(func_lft);
        //@ let k_fn = func_lft;
        //@ open_points_to(&self);
        //@ let a = &self.alloc;
        //@ let d = &self.dormant_map;
        //@ let dm = self.dormant_map;
        //@ let ptr = dm.ptr;
        //@ close_points_to(d);
        //@ let rid = create_ghost_cell(e.node.node.as_ptr());
        //@ let loan = begin_lifetime();
        // The allocator share lasts for the call, including closure destruction.
        //@ let ctx = entry_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n);
        //@ let post = entry_post::<'a,K,V>(currentThread,id,d,ptr,cid,old,n,rid);
        //@ let info = split_root_info_ctor::<K,V>(id,old.node.as_ptr(),old.height,rid,ctx,post,entry_restore::<'a,K,V>(d,ptr,loan));
        //@ let alloc_ref = precreate_ref(a);
        //@ std::alloc::init_ref_Allocator_for_clone::<A>(alloc_ref);
        //@ close exists::<lifetime_t>(loan);
        //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_local(a,id));
        let handle = match self.handle {
            None => unreachable!(),
            Some(handle) => handle.insert_recursing/*@::on_unwind {
                open exists::<insert_unwind_phase>(?failed);
                if failed == ins_u_after_split_root {
                    open sr_post::<K,V>(currentThread,info)(_);
                } else if failed == ins_u_split_root {
                    open std::ops::fn_once_outcome::<()>(_,_,none);
                    open sr_unwind::<K,V>(currentThread,info)();
                } else {
                    open sr_drop::<K,V>(currentThread,info)();
                }
                open entry_restore::<'a,K,V>(d,ptr,loan)();
                close_points_to(d);
                assert [?f]ref_initialized::<A>(?captured);
                close [f]ref_initialized_::<A>(captured)();
                close_frac_borrow(f,ref_initialized_::<A>(captured));
                end_lifetime(loan);
                borrow_end(loan,std::alloc::Allocator_full_borrow_content_::<A>(currentThread,a,id));
                std::alloc::open_Allocator_full_borrow_content_(currentThread,a,id);
                close exists::<insert_unwind_phase>(failed);
                close failed_insert(currentThread,id,rid,e.node.node.as_ptr(),len,old.node.as_ptr(),old.height,ctx,post);
                close exists::<bool>(false);
            } @*/(self.key, value, self.alloc.clone/*@::after {
                open exists::<lifetime_t>(loan);
                open_points_to(d);
                open exists::<i32>(cid);
                let tag = precreate_ref(a);
                std::alloc::close_Allocator_full_borrow_content_(currentThread,a);
                borrow(loan,std::alloc::Allocator_full_borrow_content_::<A>(currentThread,a,id));
                std::alloc::share_Allocator_full_borrow_content_(loan,currentThread,a,id);
                std::alloc::init_ref_Allocator_share(loan,currentThread,tag);
                let ftag = open_frac_borrow(loan,ref_initialized_::<A>(tag),1/2);
                open [ftag]ref_initialized_::<A>(tag)();
                close exists(pair(ptr,pair(cid,pair(old,n))));
                close exists::<i32>(rid);
                close entry_restore::<'a,K,V>(d,ptr,loan)();
                close entry_sr_cap::<'a,K,V,A>(currentThread,d,tag,info);
                close reserved(id, budget / 2);
                close entry_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
                open reserved(id, _);
                close exists::<pred()>(ctx);
                close exists::<pair<pred(),pred()>>(pair(post,entry_restore::<'a,K,V>(d,ptr,loan)));
            } @*/(), |ins|
            /*@ fn_once_contract entry_sr_cap<'a,K,V,A>, split_root_arg_valid<K,V,'a>, sr_post<K,V>, sr_unwind<K,V>, sr_drop<K,V>, entry_sr_drop_lem<'a,K,V,A>; @*/
            /*@ capture_lifetimes 'a, 'a; @*/
            /*@ req thread_token(currentThread) &*&
                std::alloc::is_AllocatorClone(typeid(A)) == true &*&
                [_]std::alloc::Allocator_share(?loan,currentThread,closure_env.1,?id) &*&
                [_]frac_borrow(loan,ref_initialized_::<A>(closure_env.1)) &*&
                exists::<pair<std::ptr::NonNull<btree::split_root_callers::MapState<K,V>>,pair<i32,pair<btree::node::Root<K,V>,usize>>>>(pair(?ptr,pair(?cid,pair(?old,?n)))) &*&
                exists::<i32>(?rid) &*&
                entry_restore::<'a,K,V>(closure_env.0,ptr,loan)() &*&
                entry_ctx::<'a,K,V>(currentThread,id,closure_env.0,ptr,cid,old,n)() &*&
                ins.left.node.as_ptr() == old.node.as_ptr() &*& ins.left.height == old.height &*&
                (*old.node.as_ptr()).parent |-> std::option::Option::None &*& (*old.node.as_ptr()).parent_idx |-> _ &*&
                <K>.own(currentThread, ins.kv.0) &*& <V>.own(currentThread, ins.kv.1) &*&
                ins.right.height == old.height &*&
                btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::LeafOrInternal>(currentThread,ins.right) &*&
                (*ins.right.node.as_ptr()).parent |-> std::option::Option::None &*& (*ins.right.node.as_ptr()).parent_idx |-> _ &*&
                [1/2]ghost_cell(rid,ins.right.node.as_ptr());
            @*//*@ ens thread_token(currentThread) &*&
                entry_restore::<'a,K,V>(closure_env.0,ptr,loan)() &*&
                entry_post::<'a,K,V>(currentThread,id,closure_env.0,ptr,cid,old,n,rid)();
            @*//*@ on_unwind_ens thread_token(currentThread) &*&
                entry_restore::<'a,K,V>(closure_env.0,ptr,loan)() &*&
                entry_ctx::<'a,K,V>(currentThread,id,closure_env.0,ptr,cid,old,n)() &*&
                [1/2]ghost_cell(rid,ins.right.node.as_ptr()) &*&
                (*old.node.as_ptr()).parent |-> std::option::Option::None &*& (*old.node.as_ptr()).parent_idx |-> _ &*&
                (*ins.right.node.as_ptr()).parent |-> std::option::Option::None &*& (*ins.right.node.as_ptr()).parent_idx |-> _;
            @*/{
                //@ assert [?q_fn]lifetime_token(?k_fn);
                //@ let d = closure_env.0;
                //@ let tag = closure_env.1;
                //@ let slot = ptr.as_ptr();
                //@ open_points_to(&ins);
                //@ let right = ins.right;
                //@ let kv = ins.kv;
                //@ let k = kv.0;
                //@ let v = kv.1;
                //@ open exists::<i32>(rid);
                //@ open exists(pair(ptr,pair(cid,pair(old,n))));
                //@ open btree::node::NodeRef_own::<btree::node::marker::Owned,K,V,btree::node::marker::LeafOrInternal>(currentThread,right);
                //@ own_nonnull_cursor(currentThread, ins.left);
                //@ open_points_to(&closure_env);
                drop(ins.left);
                //@ open entry_restore::<'a,K,V>(d,ptr,loan)();
                //@ open entry_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
                //@ assert [?budget]lifetime_token(id.lft);
                //@ let sub = begin_lifetime();
                //@ let active = lifetime_intersection(sub, 'a);
                //@ lifetime_intersection_symm(sub, 'a);
                //@ let content = dormant_content::<btree::split_root_callers::MapState<K,V>>(currentThread, slot, map_value::<K,V>(cid));
                //@ let qa = lifetime_token_trade(k_fn, q_fn / 2, 'a);
                //@ lifetime_token_inv('a);
                //@ close_lifetime_intersection_token(qa / 2, sub, 'a);
                //@ close exists::<pred(btree::split_root_callers::MapState<K,V>)>(map_value::<K,V>(cid));
                //@ close exists::<lifetime_t>(active);
                let map = unsafe { self.dormant_map.reborrow/*@::after {
                    open_full_borrow(qa / 2, active, content);
                    open dormant_content::<btree::split_root_callers::MapState<K,V>>(currentThread,slot,map_value::<K,V>(cid))();
                    open map_value::<K,V>(cid)(_);
                    open_points_to(slot);
                } @*/() };
                let root = map.root.as_mut().unwrap();
                //@ let fr = open_frac_borrow(loan,ref_initialized_::<A>(tag),1/4);
                //@ open [fr]ref_initialized_::<A>(tag)();
                //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_shared(loan,1/4,id));
                root.push_internal_level/*@::after {
                    close [fr]ref_initialized_::<A>(tag)();
                    close_frac_borrow(fr,ref_initialized_::<A>(tag));
                    assert *std::option::Option_Some_0_ptr(&(*slot).root) |-> ?new;
                    std::ptr::NonNull_Sized_as_ptr(new.node);
                    expose_internal(id, new.node.as_ptr() as *btree::node::InternalNode<K,V>, budget);
                    let ip = new.node.as_ptr() as *btree::node::InternalNode<K,V>;
                    assert key_storage(&(*ip).data)[..node_capacity()] |-> ?ks;
                    assert val_storage(&(*ip).data)[..node_capacity()] |-> ?vs;
                    assert edge_storage(ip)[..node_capacity()+1] |-> ?es;
                    close exists(pair(ks,pair(vs,es)));
                } @*/(self.alloc.clone/*@::on_unwind {
                    close [fr]ref_initialized_::<A>(tag)();
                    close_frac_borrow(fr,ref_initialized_::<A>(tag));
                    std::option::close_points_to_Option_Some(&(*slot).root);
                    close_points_to(slot);
                    assert *slot |-> ?updated; close map_value::<K,V>(cid)(updated);
                    close dormant_content::<btree::split_root_callers::MapState<K,V>>(currentThread,slot,map_value::<K,V>(cid))();
                    close_full_borrow(content);
                    open_lifetime_intersection_token(qa / 2, sub, 'a);
                    lifetime_token_trade_back(qa, 'a);
                    leak full_borrow(active,content);
                    end_lifetime(sub);
                    close_lifetime_intersection_dead_token(sub,'a);
                    close entry_restore::<'a,K,V>(d,ptr,loan)();
                    close entry_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
                } @*/()).push/*@::after {
                    assert *std::option::Option_Some_0_ptr(&(*slot).root) |-> ?new;
                    let ip = new.node.as_ptr() as *btree::node::InternalNode<K,V>;
                    open exists(pair(?ks,pair(?vs,?es)));
                    finish_new_root_push(currentThread,id,rid,old,new,k,v,right,ks,vs,es);
                    std::option::close_points_to_Option_Some(&(*slot).root);
                    close_points_to(slot);
                    ghost_cell_mutate::<pair<std::option::Option<btree::node::Root<K,V>>,usize>>(cid,pair(std::option::Option::Some(new),n));
                    assert *slot |-> ?updated; close map_value::<K,V>(cid)(updated);
                    close dormant_content::<btree::split_root_callers::MapState<K,V>>(currentThread,slot,map_value::<K,V>(cid))();
                    close_full_borrow(content);
                    open_lifetime_intersection_token(qa / 2, sub, 'a);
                    lifetime_token_trade_back(qa, 'a);
                    leak full_borrow(active,content);
                    end_lifetime(sub);
                    close_lifetime_intersection_dead_token(sub,'a);
                    close entry_restore::<'a,K,V>(d,ptr,loan)();
                    close entry_post::<'a,K,V>(currentThread,id,d,ptr,cid,old,n,rid)();
                } @*/(ins.kv.0, ins.kv.1, ins.right)
            }),
        };
        //@ open exists::<insert_unwind_phase>(?phase);
        //@ open exists::<*btree::node::LeafNode<K,V>>(?fresh);
        /*@ if phase == ins_u_after_split_root {
            open sr_post::<K,V>(currentThread,info)(_);
            open entry_post::<'a,K,V>(currentThread,id,d,ptr,cid,old,n,rid)();
            open installed_root(currentThread,id,rid,old,?new);
            assert [1/2]ghost_cell::<*btree::node::LeafNode<K,V>>(rid,?r);
            connect_path(currentThread,id,old.height,old.node.as_ptr(),r,new.node.as_ptr());
            close exists::<storage_kind>(grew_root);
        } else {
            open sr_drop::<K,V>(currentThread,info)();
            open entry_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
            merge_fractions lifetime_token(id.lft);
            close exists::<storage_kind>(if len < node_capacity() { unchanged } else { split_only });
        } @*/
        //@ close retained_nodes::<K,V>(currentThread,id);
        //@ leak ghost_cell::<*btree::node::LeafNode<K,V>>(rid,_);
        //@ open entry_restore::<'a,K,V>(d,ptr,loan)();
        //@ assert [?f]ref_initialized::<A>(?captured);
        //@ close [f]ref_initialized_::<A>(captured)();
        //@ close_frac_borrow(f,ref_initialized_::<A>(captured));
        //@ end_lifetime(loan);
        //@ borrow_end(loan,std::alloc::Allocator_full_borrow_content_::<A>(currentThread,a,id));
        //@ std::alloc::open_Allocator_full_borrow_content_(currentThread,a,id);
        //@ let slot = ptr.as_ptr();
        //@ let sub = begin_lifetime();
        //@ let active = lifetime_intersection(sub,'a);
        //@ lifetime_intersection_symm(sub,'a);
        //@ let content = dormant_content::<btree::split_root_callers::MapState<K,V>>(currentThread,slot,map_value::<K,V>(cid));
        //@ let qa = lifetime_token_trade(k_fn,q_fn/2,'a);
        //@ lifetime_token_inv('a);
        //@ close_lifetime_intersection_token(qa/2,sub,'a);
        //@ close exists::<pred(btree::split_root_callers::MapState<K,V>)>(map_value::<K,V>(cid));
        //@ close exists::<lifetime_t>(active);
        unsafe { self.dormant_map.reborrow/*@::after {
            open_full_borrow(qa/2,active,content);
            open dormant_content::<btree::split_root_callers::MapState<K,V>>(currentThread,slot,map_value::<K,V>(cid))();
            open map_value::<K,V>(cid)(_);
            open_points_to(slot);
        } @*/().length += 1 };
        //@ assert (*slot).root |-> ?new_root;
        //@ close_points_to(slot);
        //@ ghost_cell_mutate::<pair<std::option::Option<btree::node::Root<K,V>>,usize>>(cid,pair(new_root,n+1));
        //@ assert *slot |-> ?updated;
        //@ close map_value::<K,V>(cid)(updated);
        //@ close dormant_content::<btree::split_root_callers::MapState<K,V>>(currentThread,slot,map_value::<K,V>(cid))();
        //@ close_full_borrow(content);
        //@ open_lifetime_intersection_token(qa/2,sub,'a);
        //@ lifetime_token_trade_back(qa,'a);
        //@ leak full_borrow(active,content);
        //@ end_lifetime(sub);
        //@ close_lifetime_intersection_dead_token(sub,'a);
        //@ open leaf_data_valid(currentThread,handle.node.node.as_ptr(),?target_len,?ks,?vs);
        //@ own_nonnull_cursor(currentThread,handle.node);
        OccupiedEntry {
            handle: handle.forget_node_type/*@::after {
                open btree::node::NodeRef_own::<btree::node::marker::Mut<'a>,K,V,btree::node::marker::LeafOrInternal>(currentThread,_);
                close leaf_data_valid(currentThread,handle.node.node.as_ptr(),target_len,ks,vs);
            } @*/(),
            dormant_map: self.dormant_map,
            alloc: self.alloc,
            _marker: PhantomData,
        }
    }
}

// No restriction on the first edge beyond cursor_ready. In particular a full
// leaf may split with the inserted pair on either side of the promoted key.
pub(super) unsafe fn insert_twice<'a,K:'a,V:'a,A: AllocatorClone>(
    c: &mut CursorMut<'a,K,V,A>, k1: K, v1: V, k2: K, v2: V)
    /*@ req thread_token(currentThread) &*& cursor_ready::<'a,K,V,A>(currentThread,c,?id,?n) &*& n < usize::MAX - 2 &*&
            <K>.own(currentThread,k1) &*& <V>.own(currentThread,v1) &*&
            <K>.own(currentThread,k2) &*& <V>.own(currentThread,v2);
    @*//*@ ens thread_token(currentThread) &*& cursor_ready::<'a,K,V,A>(currentThread,c,id,n+2) &*&
            retained_nodes::<K,V>(currentThread,id) &*& retained_nodes::<K,V>(currentThread,id);
    @*//*@ on_unwind_ens thread_token(currentThread) &*& cursor_failed::<'a,K,V,A>(currentThread,c,id) &*&
            exists::<bool>(?second) &*& if second { retained_nodes::<K,V>(currentThread,id) } else { true };
    @*/{
    unsafe {
        c.insert_after_unchecked/*@::on_unwind {
            close cursor_failed::<'a,K,V,A>(currentThread,c,id);
            close exists::<bool>(false);
        } @*/(k1, v1);
        c.insert_after_unchecked/*@::on_unwind {
            close cursor_failed::<'a,K,V,A>(currentThread,c,id);
            close exists::<bool>(true);
        } @*/(k2, v2);
    }
}

pub(super) unsafe fn awaken_x<'a,T>(x: DormantMutRef<'a,T>, y: DormantMutRef<'a,T>) -> &'a mut T
    /*@ req thread_token(currentThread) &*& x.ptr.as_ptr() != y.ptr.as_ptr() &*&
            end_reborrow_token(?prev,'a,dormant_content::<T>(currentThread,x.ptr.as_ptr(),dormant_own::<T>(currentThread))) &*&
            [_]lifetime_dead_token(prev);
    @*//*@ ens thread_token(currentThread) &*& result == x.ptr.as_ptr() &*&
            full_borrow('a,dormant_content::<T>(currentThread,x.ptr.as_ptr(),dormant_own::<T>(currentThread)));
    @*//*@ on_unwind_ens false;
    @*/{
    //@ close exists::<pred(T)>(dormant_own::<T>(currentThread));
    unsafe { x.awaken() }
}

/*@
pred other_slots<K,V>(t: thread_id_t, p: *btree::node::LeafNode<K,V>, i: usize, len: usize,
        ks: list<std::mem::MaybeUninit<K>>, vs: list<std::mem::MaybeUninit<V>>) =
    (*p).len |-> ?n &*& n as usize == len &*&
    key_storage(p)[..node_capacity()] |-> ks &*& foreach(take(len,ks),initialized_slot_own::<K>(t)) &*&
    val_storage(p)[..i] |-> take(i,vs) &*&
    (val_storage(p)+i+1)[..(node_capacity()-i-1)] |-> drop(i+1,vs) &*&
    foreach(take(i,take(len,vs)),initialized_slot_own::<V>(t)) &*&
    foreach(drop(i+1,take(len,vs)),initialized_slot_own::<V>(t));
@*/

impl<'a,K:'a,V:'a,A: AllocatorClone> OccupiedEntry<'a,K,V,A> {
    pub(super) fn into_mut(self) -> &'a mut V
    /*@ req thread_token(currentThread) &*& std::alloc::Allocator::<A>(currentThread,self.alloc,?id) &*&
            self.dormant_map.ptr.as_ptr() as usize != 0 &*&
            leaf_data_valid(currentThread,self.handle.node.node.as_ptr(),?len,?ks,?vs) &*&
            0 <= self.handle.idx &*& self.handle.idx < len;
    @*//*@ ens thread_token(currentThread) &*&
            result == (val_storage(self.handle.node.node.as_ptr()) + self.handle.idx) as *V &*&
            *result |-> ?value &*& <V>.own(currentThread,value) &*& nth(self.handle.idx,vs).inner() == some(value) &*&
            other_slots(currentThread,self.handle.node.node.as_ptr(),self.handle.idx,len,ks,vs);
    @*//*@ on_unwind_ens thread_token(currentThread) &*&
            *((val_storage(self.handle.node.node.as_ptr()) + self.handle.idx) as *V) |-> ?value &*& <V>.own(currentThread,value) &*&
            other_slots(currentThread,self.handle.node.node.as_ptr(),self.handle.idx,len,ks,vs);
    @*/{
        //@ open_points_to(&self);
        //@ let h = self.handle;
        //@ let p = h.node.node.as_ptr();
        //@ let i = h.idx;
        //@ open leaf_data_valid(currentThread,p,len,ks,vs);
        //@ length_take(len,vs);
        //@ foreach_extract_at(take(len,vs),i,initialized_slot_own::<V>(currentThread));
        //@ nth_take(i,len,vs);
        //@ open initialized_slot_own::<V>(currentThread)(nth(i,vs));
        self.handle.into_val_mut/*@::after {
            close other_slots(currentThread,p,i,len,ks,vs);
            close_points_to(&self, 1/2);
            assert [1/2](*&self |-> ?obj);
            std::alloc::Allocator_to_own(obj.alloc);
            close btree::split_root_callers::OccupiedEntry_own::<'a,K,V,A>(currentThread,obj);
        } @*/()
    }
}
