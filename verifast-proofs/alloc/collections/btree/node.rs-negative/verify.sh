#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

neg_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
pos_dir=$(cd -- "$neg_dir/../node.rs" && pwd -P)
library=$(cd -- "$neg_dir/../../../../../library" && pwd -P)
work_dir=$(mktemp -d)
trap 'rm -rf -- "$work_dir"' EXIT

NEG_EXPECTED_TOTAL=17
NEG_EXPECTED_VERIFAST=16
NEG_EXPECTED_REFINEMENT=1

# Declarative table of all 17 negative mutation cases:
#   id<TAB>engine<TAB>target_file<TAB>focus_anchor<TAB>expected_regex<TAB>description
emit_cases_tsv() {
cat <<'EOF'
id	engine	target_file	focus_anchor	expected_regex	description
01-slice-insert-oob	verifast	verified/node.rs	unsafe fn slice_insert<T>(	lib\.rsspec.*error: Cannot prove condition.*copy_span	Off-by-one OOB ptr::copy length (len - idx) in slice_insert
02-slice-shr-nonoverlapping	verifast	verified/node.rs	unsafe fn slice_shr<T>(	lib\.rsspec.*error: Cannot prove condition.*copy_disjoint	Overlapping ptr::copy_nonoverlapping UB in slice_shr
03-into-key-val-uninit	verifast	verified/node.rs	pub(super) unsafe fn into_key_val(mut self)	std_extra\.rsspec.*error: Cannot prove condition.*Handle_idx\(self\) \+ 1	Out-of-bounds / uninit key read at self.idx + 1 in into_key_val
04-valmut-aliasing-leaf-mut	verifast	verified/node.rs	unsafe fn into_key_val_mut_at(mut self, idx: usize)	aliasing\.rsspec.*error: No matching heap chunks: ref_precreated_token.*LeafNode_keys_offset	Full &mut LeafNode aliasing violation under ValMut
05-deallocate-wrong-layout	verifast	verified/node.rs	pub(super) unsafe fn deallocate_and_ascend<A: AllocatorClone>(	error: No matching heap chunks: std::alloc::alloc_block_in	Mismatched LeafNode Layout when deallocating InternalNode
06-keys-oob-uninit-slice	verifast	verified/node.rs	pub(super) fn keys(&self) -> &[K]	std_extra\.rsspec.*error: Cannot prove condition.*RangeTo_end	Shared keys slice exposes uninitialized/OOB element past len
07-panic-guard-forget-early	verifast	verified/mem.rs	pub(super) fn replace<T, R>(	mem\.rs.*error: Cannot prove condition\. \(Cannot prove false\.\)	Forgetting PanicGuard before calling closure allows unwind UB
08-dropper-skip-val-drop	verifast	verified/node.rs	req thread_token(currentThread) &*& (*self).0 |-> ?slot &*&	node\.rs.*error: Cannot prove m == std::mem::MaybeUninit::uninit	Dropper::drop skips value assume_init_drop (unwind leak)
09-drop-kvs-skip-guard-drop	verifast	verified/node.rs	local_cursor_len_guard(?orig_self, g_tag, ?g_k, 1/2, ?f_init, ?cursor)	node\.rs.*error: No matching heap chunks: foreach<std::mem::MaybeUninit<K>>	DropGuard::drop skips first remaining slot on unwind
10-do-merge-skip-parent-links	verifast	verified/node.rs	fn do_merge<	node\.rs.*error: No matching heap chunks: children_parent_fields<K, V>	do_merge skips correcting moved internal childrens parent links (stale parent UAF)
11-replace-kv-wrong-return	verifast	verified/node.rs	pub(super) fn replace_kv(&mut self, k: K, v: V) -> (K, V)	node\.rs.*error: Cannot prove .* == k	replace_kv returns incoming (k, v) without replacing node slot
12-refinement-prod-tamper	refinement-checker	verified/node.rs	-	In function btree::node::splitpoint, cannot prove that statement .* refines	refinement-checker --check-unwind detects production body tamper in splitpoint
13-borrow-token-swap	verifast-caller	callers/split_root_callers.rs	fn awaken_x<	borrow\.rs.*error: No matching heap chunks: end_reborrow_token\(.*, dormant_content\(T_typeid, currentThread, .*DormantMutRef_ptr\(x\)	Use the token for y to awaken a distinct x
14-caller-skip-root-update	verifast-caller	callers/split_root_callers.rs	let map = unsafe { self.dormant_map.reborrow	split_root_callers\.rs.*error: No matching heap chunks: installed_root<K, V>	VacantEntry skips installing and populating the new root
15-borrowed-closure-fn-once-drop	verifast-fnonce	verified/fnonce_neg.rs	-	lib\.rsspec.*error: No matching heap chunks: std::ops::fn_once_spec<F, std_tuple_0_, std_tuple_0_>\(currentThread, f, _, _, _, _, true\)	fn_once_drop rejects borrowed-capture closure with recover_own=false
16-drop-ready-repack-callable	verifast-fnonce	verified/fnonce_neg.rs	-	lib\.rsspec.*error: No matching heap chunks: own\(F_typeid\)\(currentThread, f\)	Terminal drop_ready cannot be repacked into callable <F>.own / fn_once_spec
17-mixed-capture-missing-own	verifast-fnonce	verified/fnonce_neg.rs	-	fnonce_neg\.rs.*error: No matching heap chunks: own\(T_typeid\)\(t, get___VeriFastClosure0_1\(closure_env\)\)	Mixed-capture closure drop_lem omitting non-reference <T>.own fails __fn_once_drop_check
EOF
}

emit_fnonce_baseline_rs() {
cat <<'EOF'
/*@
pred mixed_cap<T>(t: thread_id_t, r: *u8, v: T, info: *u8) =
    r == info &*& *r |-> ?_ &*& <T>.own(t, v);
pred_ctor mixed_pre<T>(t: thread_id_t, info: *u8)(args: ()) = true;
pred_ctor mixed_post<T>(t: thread_id_t, info: *u8)(res: ()) = *info |-> ?_;
pred_ctor mixed_unwind<T>(t: thread_id_t, info: *u8)() = *info |-> ?_;
pred_ctor mixed_drop<T>(t: thread_id_t, info: *u8)() = *info |-> ?_;

lem mixed_drop_lem<T>(t: thread_id_t, info: *u8, r: *u8, v: T)
    req mixed_cap::<T>(t, r, v, info);
    ens <T>.own(t, v) &*& mixed_drop::<T>(t, info)();
{
    open mixed_cap::<T>(t, r, v, info);
    close mixed_drop::<T>(t, info)();
}
@*/

pub(super) fn drop_via_spec<F: FnOnce()>(f: F)
    /*@ req thread_token(currentThread) &*&
            std::ops::fn_once_spec::<F, (), ()>(currentThread, f, ?pre, ?post, ?uw, ?on_drop, false);
    @*//*@ ens thread_token(currentThread) &*& on_drop();
    @*//*@ on_unwind_ens thread_token(currentThread) &*& on_drop();
    @*/{
    let _ = f;
}

pub(super) fn terminal_drop_mixed<'a, T>(x: &'a mut u8, val: T)
    /*@ req thread_token(currentThread) &*& *x |-> ?_ &*& <T>.own(currentThread, val);
    @*//*@ ens thread_token(currentThread) &*& *x |-> ?_;
    @*//*@ on_unwind_ens thread_token(currentThread) &*& *x |-> ?_;
    @*/{
    //@ close mixed_cap::<T>(currentThread, x, val, x);
    let f = ||
        /*@ fn_once_contract mixed_cap<T>, mixed_pre<T>, mixed_post<T>, mixed_unwind<T>, mixed_drop<T>, mixed_drop_lem<T>; @*/
        /*@ capture_lifetimes 'a; @*/
        /*@ req thread_token(currentThread) &*& *closure_env.0 |-> ?_ &*& <T>.own(currentThread, closure_env.1);
        @*//*@ ens thread_token(currentThread) &*& *closure_env.0 |-> ?_;
        @*//*@ on_unwind_ens thread_token(currentThread) &*& *closure_env.0 |-> ?_;
        @*/{
            *x = 1;
            core::mem::drop(val);
        };
    drop_via_spec/*@::on_unwind { open mixed_drop::<T>(currentThread, x)(); } @*/(f);
    //@ open mixed_drop::<T>(currentThread, x)();
}//~allow_dead_code

pub(super) fn consume_drop_ready<F: FnOnce()>(f: F)
    /*@ req thread_token(currentThread) &*& std::ops::drop_ready::<F>(currentThread, f);
    @*//*@ ens thread_token(currentThread);
    @*//*@ on_unwind_ens thread_token(currentThread);
    @*/{
    let _ = f;
}
EOF
}

emit_case_patch() {
    case "$1" in
        01-slice-insert-oob)
cat <<'EOF'
--- a/verified/node.rs
+++ b/verified/node.rs
@@ -5685,7 +5685,7 @@
             //@ assert shift_window((slice_ptr + idx) as *u8, ?bytes, ?gap, ?count, true, false);
             //@ open shift_window((slice_ptr + idx) as *u8, bytes, gap, count, true, false);
             //@ if 0 < gap && gap < count { close exists::<i32>(gap); }
-            ptr::copy(slice_ptr.add(idx), slice_ptr.add(idx + 1), len - idx - 1);
+            ptr::copy(slice_ptr.add(idx), slice_ptr.add(idx + 1), len - idx);
             //@ close shift_window((slice_ptr + idx) as *u8, bytes, gap, count, true, true);
             //@ join_shift_window((slice_ptr + idx) as *u8, bytes, gap, true);
             //@ btree_restore_shr(slice_ptr + idx, len - idx, 1, drop(idx, slots), bytes);
EOF
            ;;
        02-slice-shr-nonoverlapping)
cat <<'EOF'
--- a/verified/node.rs
+++ b/verified/node.rs
@@ -5787,7 +5787,7 @@
     //@ if 0 < gap && gap < count { close exists::<i32>(gap); }
     // ignore-tidy-undocumented-unsafe
     unsafe {
-        ptr::copy(slice_ptr, slice_ptr.add(distance), slice.len() - distance);
+        ptr::copy_nonoverlapping(slice_ptr, slice_ptr.add(distance), slice.len() - distance);
     }
     //@ close shift_window(slice_ptr as *u8, bytes, gap, count, true, true);
     //@ join_shift_window(slice_ptr as *u8, bytes, gap, true);
EOF
            ;;
        03-into-key-val-uninit)
cat <<'EOF'
--- a/verified/node.rs
+++ b/verified/node.rs
@@ -3587,7 +3587,7 @@
             //@ let ktag = precreate_ref(key_storage(leaf) + self.idx);
             //@ close exists::<std::slice::mut_array_storage<std::mem::MaybeUninit<K>>>(std::slice::raw_mut_array_storage(kslots));
             //@ close exists::<std::slice::mut_elem_access<std::mem::MaybeUninit<K>>>(std::slice::raw_mut_elem_shared(kslots, ktag));
-            let key = leaf.keys.get_unchecked_mut(self.idx).assume_init_read();
+            let key = leaf.keys.get_unchecked_mut(self.idx + 1).assume_init_read();
             //@ end_ref_readonly(ktag);
             //@ merge_fractions points_to(key_storage(leaf) + self.idx, _);
             //@ drop_n_plus_one(self.idx, kslots);
EOF
            ;;
        04-valmut-aliasing-leaf-mut)
cat <<'EOF'
--- a/verified/node.rs
+++ b/verified/node.rs
@@ -1495,12 +1495,9 @@
         //@ end_ref_readonly(tag);
         //@ merge_fractions points_to(&self, _);
         // ignore-tidy-undocumented-unsafe
-        let keys = unsafe { &raw const (*leaf).keys };
-        // ignore-tidy-undocumented-unsafe
-        let vals = unsafe { &raw mut (*leaf).vals };
-        // We must coerce to unsized array pointers because of Rust issue #74679.
-        let keys: *const [_] = keys;
-        let vals: *mut [_] = vals;
+        let leaf_mut = unsafe { &mut *leaf };
+        let keys: *const [_] = &leaf_mut.keys;
+        let vals: *mut [_] = &mut leaf_mut.vals;
         // ignore-tidy-undocumented-unsafe
         let key = unsafe { (&*keys.get_unchecked(idx)).assume_init_ref/*@::<K, 'a>@*/() };
         //@ close exists::<std::mem::assume_init_mut_mode<V>>(std::mem::assume_init_mut_borrowed(t, q, 'a));
EOF
            ;;
        05-deallocate-wrong-layout)
cat <<'EOF'
--- a/verified/node.rs
+++ b/verified/node.rs
@@ -978,7 +978,7 @@
             alloc.deallocate(
                 node.cast(),
                 if height > 0 {
-                    Layout::new::<InternalNode<K, V>>()
+                    Layout::new::<LeafNode<K, V>>()
                 } else {
                     Layout::new::<LeafNode<K, V>>()
                 },
EOF
            ;;
        06-keys-oob-uninit-slice)
cat <<'EOF'
--- a/verified/node.rs
+++ b/verified/node.rs
@@ -894,7 +894,7 @@
         //@ valid_span_prefix(ref_origin(key_storage(cursor.node.as_ptr())), node_capacity(), len);
         //@ close exists::<std::slice::shared_array_access>(std::slice::shared_array_borrowed('a, q));
         // ignore-tidy-undocumented-unsafe
-        unsafe { leaf.keys.get_unchecked(..usize::from(leaf.len)).assume_init_ref() }
+        unsafe { leaf.keys.get_unchecked(..usize::from(leaf.len) + 1).assume_init_ref() }
     }
 }

EOF
            ;;
        07-panic-guard-forget-early)
cat <<'EOF'
--- a/verified/mem.rs
+++ b/verified/mem.rs
@@ -62,13 +62,13 @@
     // SAFETY: v is valid for reads and we write a new value before returning.
     //@ close exists::<std::ptr::read_mode<T>>(std::ptr::read_raw);
     let value = unsafe { ptr::read(v) };
+    mem::forget(guard);
     let (new_value, ret) = change(value);
     //@ open std::ops::fn_once_outcome::<(T, R)>(post, unwind, some(_));
     // SAFETY: new_value is T and v is valid for writes.
     unsafe {
         ptr::write(v, new_value);
     }
-    mem::forget(guard);
     //@ open_points_to(&guard);
     ret
 }//~allow_dead_code
EOF
            ;;
        08-dropper-skip-val-drop)
cat <<'EOF'
--- a/verified/node.rs
+++ b/verified/node.rs
@@ -3656,7 +3656,6 @@
             @*/{
                 // ignore-tidy-undocumented-unsafe
                 unsafe {
-                    self.0.assume_init_drop();
                 }
             }
         }
EOF
            ;;
        09-drop-kvs-skip-guard-drop)
cat <<'EOF'
--- a/verified/node.rs
+++ b/verified/node.rs
@@ -1092,7 +1092,7 @@
                 //@ array_join(val_storage(lp));
                 //@ drop_append(start_idx, v_pre, cons(std::mem::MaybeUninit::uninit(), v_suf));
                 let len = self.node.len();
-                for i in self.idx..len {
+                for i in (self.idx + 1)..len {
                     /*@
                     inv thread_token(currentThread) &*&
                         (*self).node |-> g_tag &*& (*self).idx |-> start_idx &*&
EOF
            ;;
        10-do-merge-skip-parent-links)
cat <<'EOF'
--- a/verified/node.rs
+++ b/verified/node.rs
@@ -4526,7 +4526,7 @@
                 //@ std::ops::range_no_drop_unwind();
                 //@ std::iter::range_to_iter_remaining(currentThread, std::ops::Range::<usize> { start: old_left_len + 1, end: new_left_len + 1 });

-                left_node.correct_childrens_parent_links(old_left_len + 1..new_left_len + 1);
+                let _ = &mut left_node;
                 //@ Array_to_array(&(*l_int).edges);
                 //@ children_parent_fields_join_range(l_int, new_left_len, le1, 0, old_left_len + 1, new_left_len + 1, true);
                 //@ close leaf_data_valid::<K, V>(currentThread, l_lp, new_left_len, lk2, lv2);
EOF
            ;;
        11-replace-kv-wrong-return)
cat <<'EOF'
--- a/verified/node.rs
+++ b/verified/node.rs
@@ -3567,7 +3567,8 @@
     /// Replaces the key and value that the KV handle refers to.
     pub(super) fn replace_kv(&mut self, k: K, v: V) -> (K, V) /*@ req (*self).node |-> ?cursor &*& (*self).idx |-> ?idx &*& pointer_within_limits(&(*self).node) == true &*& [?fl]((*cursor.node.as_ptr()).len |-> ?len) &*& len <= node_capacity() &*& idx < len &*& pointer_within_limits(&(*cursor.node.as_ptr()).keys) == true &*& pointer_within_limits(&(*cursor.node.as_ptr()).vals) == true &*& std::slice::valid_span(key_storage(cursor.node.as_ptr()), node_capacity()) == true &*& std::slice::valid_span(val_storage(cursor.node.as_ptr()), node_capacity()) == true &*& key_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?kslots &*& val_storage(cursor.node.as_ptr())[..node_capacity()] |-> ?vslots &*& nth(idx, kslots).inner() == some(?old_k) &*& nth(idx, vslots).inner() == some(?old_v); @*//*@ ens (*self).node |-> cursor &*& (*self).idx |-> idx &*& [fl]((*cursor.node.as_ptr()).len |-> len) &*& key_storage(cursor.node.as_ptr())[..idx] |-> take(idx, kslots) &*& *((key_storage(cursor.node.as_ptr()) + idx) as *K) |-> k &*& (key_storage(cursor.node.as_ptr()) + idx + 1)[..(node_capacity() - idx - 1)] |-> drop(idx + 1, kslots) &*& val_storage(cursor.node.as_ptr())[..idx] |-> take(idx, vslots) &*& *((val_storage(cursor.node.as_ptr()) + idx) as *V) |-> v &*& (val_storage(cursor.node.as_ptr()) + idx + 1)[..(node_capacity() - idx - 1)] |-> drop(idx + 1, vslots) &*& result.0 == old_k &*& result.1 == old_v; @*//*@ on_unwind_ens false; @*/{//~allow_dead_code
         let (key, val) = self.kv_mut();
-        (mem::replace(key, k), mem::replace(val, v))//~allow_dead_code
+        let _ = (key, val);
+        (k, v)//~allow_dead_code
     }//~allow_dead_code
 }

EOF
            ;;
        12-refinement-prod-tamper)
cat <<'EOF'
--- a/verified/node.rs
+++ b/verified/node.rs
@@ -2494,7 +2494,7 @@
     //@ if edge_idx < 5 {} else if edge_idx < 6 {} else if edge_idx < 7 {} else { assert node_capacity() == 11; }
     // Rust issue #74834 tries to explain these symmetric rules.
     match edge_idx {
-        0..EDGE_IDX_LEFT_OF_CENTER => (KV_IDX_CENTER - 1, LeftOrRight::Left(edge_idx)),
+        0..EDGE_IDX_LEFT_OF_CENTER => (KV_IDX_CENTER, LeftOrRight::Left(edge_idx)),
         EDGE_IDX_LEFT_OF_CENTER => (KV_IDX_CENTER, LeftOrRight::Left(edge_idx)),
         EDGE_IDX_RIGHT_OF_CENTER => (KV_IDX_CENTER, LeftOrRight::Right(0)),
         _ => (KV_IDX_CENTER + 1, LeftOrRight::Right(edge_idx - (KV_IDX_CENTER + 1 + 1))),
EOF
            ;;
        13-borrow-token-swap)
cat <<'EOF'
--- a/callers/split_root_callers.rs
+++ b/callers/split_root_callers.rs
@@ -1294,7 +1294,7 @@

 pub(super) unsafe fn awaken_x<'a,T>(x: DormantMutRef<'a,T>, y: DormantMutRef<'a,T>) -> &'a mut T
     /*@ req thread_token(currentThread) &*& x.ptr.as_ptr() != y.ptr.as_ptr() &*&
-            end_reborrow_token(?prev,'a,dormant_content::<T>(currentThread,x.ptr.as_ptr(),dormant_own::<T>(currentThread))) &*&
+            end_reborrow_token(?prev,'a,dormant_content::<T>(currentThread,y.ptr.as_ptr(),dormant_own::<T>(currentThread))) &*&
             [_]lifetime_dead_token(prev);
     @*//*@ ens thread_token(currentThread) &*& result == x.ptr.as_ptr() &*&
             full_borrow('a,dormant_content::<T>(currentThread,x.ptr.as_ptr(),dormant_own::<T>(currentThread)));
EOF
            ;;
        14-caller-skip-root-update)
cat <<'EOF'
--- a/callers/split_root_callers.rs
+++ b/callers/split_root_callers.rs
@@ -1155,18 +1155,7 @@
                 //@ let fr = open_frac_borrow(loan,ref_initialized_::<A>(tag),1/4);
                 //@ open [fr]ref_initialized_::<A>(tag)();
                 //@ close exists::<std::clone::clone_mode<A>>(std::clone::clone_allocator_shared(loan,1/4,id));
-                root.push_internal_level/*@::after {
-                    close [fr]ref_initialized_::<A>(tag)();
-                    close_frac_borrow(fr,ref_initialized_::<A>(tag));
-                    assert *std::option::Option_Some_0_ptr(&(*slot).root) |-> ?new;
-                    std::ptr::NonNull_Sized_as_ptr(new.node);
-                    expose_internal(id, new.node.as_ptr() as *btree::node::InternalNode<K,V>, budget);
-                    let ip = new.node.as_ptr() as *btree::node::InternalNode<K,V>;
-                    assert key_storage(&(*ip).data)[..node_capacity()] |-> ?ks;
-                    assert val_storage(&(*ip).data)[..node_capacity()] |-> ?vs;
-                    assert edge_storage(ip)[..node_capacity()+1] |-> ?es;
-                    close exists(pair(ks,pair(vs,es)));
-                } @*/(self.alloc.clone/*@::on_unwind {
+                let _alloc = self.alloc.clone/*@::on_unwind {
                     close [fr]ref_initialized_::<A>(tag)();
                     close_frac_borrow(fr,ref_initialized_::<A>(tag));
                     std::option::close_points_to_Option_Some(&(*slot).root);
@@ -1181,14 +1170,13 @@
                     close_lifetime_intersection_dead_token(sub,'a);
                     close entry_restore::<'a,K,V>(d,ptr,loan)();
                     close entry_ctx::<'a,K,V>(currentThread,id,d,ptr,cid,old,n)();
-                } @*/()).push/*@::after {
-                    assert *std::option::Option_Some_0_ptr(&(*slot).root) |-> ?new;
-                    let ip = new.node.as_ptr() as *btree::node::InternalNode<K,V>;
-                    open exists(pair(?ks,pair(?vs,?es)));
-                    finish_new_root_push(currentThread,id,rid,old,new,k,v,right,ks,vs,es);
+                } @*/();
+                let _uninstalled = (ins.kv.0, ins.kv.1, ins.right);
+                /*@ {
+                    close [fr]ref_initialized_::<A>(tag)();
+                    close_frac_borrow(fr,ref_initialized_::<A>(tag));
                     std::option::close_points_to_Option_Some(&(*slot).root);
                     close_points_to(slot);
-                    ghost_cell_mutate::<pair<std::option::Option<btree::node::Root<K,V>>,usize>>(cid,pair(std::option::Option::Some(new),n));
                     assert *slot |-> ?updated; close map_value::<K,V>(cid)(updated);
                     close dormant_content::<btree::split_root_callers::MapState<K,V>>(currentThread,slot,map_value::<K,V>(cid))();
                     close_full_borrow(content);
@@ -1199,7 +1187,7 @@
                     close_lifetime_intersection_dead_token(sub,'a);
                     close entry_restore::<'a,K,V>(d,ptr,loan)();
                     close entry_post::<'a,K,V>(currentThread,id,d,ptr,cid,old,n,rid)();
-                } @*/(ins.kv.0, ins.kv.1, ins.right)
+                } @*/
             }),
         };
         //@ open exists::<insert_unwind_phase>(?phase);
EOF
            ;;
        15-borrowed-closure-fn-once-drop)
cat <<'EOF'
--- a/verified/fnonce_neg.rs
+++ b/verified/fnonce_neg.rs
@@ -21,5 +21,6 @@
     @*//*@ ens thread_token(currentThread) &*& on_drop();
     @*//*@ on_unwind_ens thread_token(currentThread) &*& on_drop();
     @*/{
+    //@ std::ops::fn_once_drop::<F, (), ()>(currentThread, f);
     let _ = f;
 }
EOF
            ;;
        16-drop-ready-repack-callable)
cat <<'EOF'
--- a/verified/fnonce_neg.rs
+++ b/verified/fnonce_neg.rs
@@ -49,5 +49,6 @@
     @*//*@ ens thread_token(currentThread);
     @*//*@ on_unwind_ens thread_token(currentThread);
     @*/{
+    //@ std::ops::fn_once_from_own::<F, (), ()>(currentThread, f);
     let _ = f;
 }
EOF
            ;;
        17-mixed-capture-missing-own)
cat <<'EOF'
--- a/verified/fnonce_neg.rs
+++ b/verified/fnonce_neg.rs
@@ -9,8 +9,9 @@
 lem mixed_drop_lem<T>(t: thread_id_t, info: *u8, r: *u8, v: T)
     req mixed_cap::<T>(t, r, v, info);
-    ens <T>.own(t, v) &*& mixed_drop::<T>(t, info)();
+    ens mixed_drop::<T>(t, info)();
 {
     open mixed_cap::<T>(t, r, v, info);
+    leak <T>.own(t, v);
     close mixed_drop::<T>(t, info)();
 }
 @*/
EOF
            ;;
        *)
            printf 'Unknown negative case id: %s\n' "$1" >&2
            return 1
            ;;
    esac
}

validate_embedded_manifest() {
    local manifest_file="$work_dir/cases.tsv"
    emit_cases_tsv > "$manifest_file"
    awk -F'\t' \
        -v exp_total="$NEG_EXPECTED_TOTAL" \
        -v exp_vf="$NEG_EXPECTED_VERIFAST" \
        -v exp_ref="$NEG_EXPECTED_REFINEMENT" '
        NR == 1 {
            if ($0 != "id\tengine\ttarget_file\tfocus_anchor\texpected_regex\tdescription") {
                print "Invalid embedded manifest header: " $0 > "/dev/stderr"
                exit 1
            }
            next
        }
        NF != 6 {
            print "Manifest line " NR ": expected 6 columns, got " NF > "/dev/stderr"
            exit 1
        }
        $1 == "" || $2 == "" || $3 == "" || $4 == "" || $5 == "" || $6 == "" {
            print "Manifest line " NR ": empty field" > "/dev/stderr"
            exit 1
        }
        $1 !~ /^[0-9]{2}-[a-z0-9-]+$/ || seen[$1]++ {
            print "Manifest line " NR ": invalid or duplicate id " $1 > "/dev/stderr"
            exit 1
        }
        $2 != "verifast" && $2 != "verifast-caller" && $2 != "verifast-fnonce" && $2 != "refinement-checker" {
            print "Manifest line " NR ": invalid engine " $2 > "/dev/stderr"
            exit 1
        }
        ($2 == "verifast-caller") != ($3 == "callers/split_root_callers.rs") {
            print "Manifest line " NR ": engine/target mismatch" > "/dev/stderr"
            exit 1
        }
        ($2 == "verifast-fnonce") != ($3 == "verified/fnonce_neg.rs") {
            print "Manifest line " NR ": engine/target mismatch" > "/dev/stderr"
            exit 1
        }
        ($2 == "verifast" || $2 == "verifast-caller") && $4 == "-" {
            print "Manifest line " NR ": missing focus_anchor" > "/dev/stderr"
            exit 1
        }
        { total++; if ($2 == "refinement-checker") n_ref++; else n_vf++ }
        END {
            if (total != exp_total || n_vf != exp_vf || n_ref != exp_ref) {
                printf "Manifest count mismatch: total=%d (vf=%d, ref=%d), expected %d (%d, %d)\n", \
                    total+0, n_vf+0, n_ref+0, exp_total, exp_vf, exp_ref > "/dev/stderr"
                exit 1
            }
        }
    ' "$manifest_file"

    local id
    while IFS=$'\t' read -r id _ || [[ -n "${id:-}" ]]; do
        [[ "$id" == "id" ]] && continue
        if ! emit_case_patch "$id" | grep -q '^@@ '; then
            printf 'Empty or malformed embedded patch for %s\n' "$id" >&2
            return 1
        fi
    done < "$manifest_file"
}

check_patches_apply() {
    validate_embedded_manifest
    local stage="$work_dir/patch-check"
    mkdir -p "$stage"
    cp -a "$pos_dir/original" "$pos_dir/verified" "$pos_dir/callers" "$stage/"
    emit_fnonce_baseline_rs > "$stage/verified/fnonce_neg.rs"
    local id checked=0
    while IFS=$'\t' read -r id _ || [[ -n "${id:-}" ]]; do
        [[ "$id" == "id" ]] && continue
        emit_case_patch "$id" > "$work_dir/$id.patch"
        if ! git -C "$stage" apply --check "$work_dir/$id.patch"; then
            printf 'Negative patch %s no longer applies cleanly to %s\n' "$id" "$pos_dir" >&2
            return 1
        fi
        checked=$((checked + 1))
    done < "$work_dir/cases.tsv"
    if [[ "$checked" -ne "$NEG_EXPECTED_TOTAL" ]]; then
        printf 'Validated %d negative patches, expected %d\n' "$checked" "$NEG_EXPECTED_TOTAL" >&2
        return 1
    fi
    printf 'Validated %d negative mutation patches against %s\n' "$checked" "$pos_dir"
}

case ${1:-} in
    --ci)
        bash "$pos_dir/verifast-patches/build.sh" "$work_dir/tool"
        VERIFAST_HOME="$work_dir/tool" bash "$neg_dir/verify.sh"
        exit
        ;;
    --check-manifest)
        validate_embedded_manifest
        printf 'Negative manifest validated (%d cases: %d verifast, %d refinement)\n' \
            "$NEG_EXPECTED_TOTAL" "$NEG_EXPECTED_VERIFAST" "$NEG_EXPECTED_REFINEMENT"
        exit
        ;;
    --check-patches)
        check_patches_apply
        exit
        ;;
    '') ;;
    *) printf 'Usage: %s [--ci | --check-manifest | --check-patches]\n' "$0" >&2; exit 2 ;;
esac

validate_embedded_manifest

: "${VERIFAST_HOME:?Set VERIFAST_HOME to the pinned tool built by ../node.rs/verifast-patches/build.sh}"
tool=$(cd -- "$VERIFAST_HOME/bin" && pwd -P)
export LD_LIBRARY_PATH="$tool${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}"

# Ensure ../node.rs/original is up to date with library/ before running negative tests.
for source in node.rs borrow.rs mem.rs; do
    if ! diff -u "$pos_dir/original/$source" "$library/alloc/src/collections/btree/$source"; then
        printf '::error title=Please run verifast-proofs/patch-verifast-proofs.sh::btree/node.rs original/%s is out of date.\n' "$source" >&2
        exit 1
    fi
done

cd -- "$work_dir"
cat > safety.rs <<'EOF'
use proc_macro::TokenStream;
extern crate proc_macro;
#[proc_macro_attribute]
pub fn requires(_: TokenStream, item: TokenStream) -> TokenStream { item }
#[proc_macro_attribute]
pub fn ensures(_: TokenStream, item: TokenStream) -> TokenStream { item }
#[proc_macro_attribute]
pub fn loop_invariant(_: TokenStream, item: TokenStream) -> TokenStream { item }
EOF
rustc +nightly-2026-09-25 --edition=2024 --crate-name safety --crate-type proc-macro \
    safety.rs -o libsafety.so

mkdir specs
cp -a "$tool/rust/." specs/
cp "$pos_dir/specs/std_extra.rsspec" specs/
patch --batch --forward --fuzz=0 -s -d specs -p1 < "$pos_dir/specs/std_overlay.patch"

# Prepare clean baseline copy once for fast positive control checks.
mkdir baseline
cp -a "$pos_dir/original" "$pos_dir/verified" baseline/
{ printf '/*@\n'; cat -- baseline/verified/ghost.rsspec; printf '@*/\n'; } >> baseline/verified/node.rs

rust_args="--edition=2024 -C panic=unwind -C debug-assertions=on --crate-name ch4_btree --extern safety=$work_dir/libsafety.so"
rust_args+=' --vf-rust-mir-exporter:preserve-overflow-checks --vf-rust-mir-exporter:closure-specs'

find_unique_line() {
    local file=$1 anchor=$2
    local matches count
    matches=$(grep -n -F -- "$anchor" "$file" | cut -d: -f1)
    count=$(printf '%s\n' "$matches" | sed '/^$/d' | wc -l)
    if [[ "$count" -ne 1 ]]; then
        printf 'Anchor %s matched %d lines in %s (expected 1)\n' "$anchor" "$count" "$file" >&2
        return 1
    fi
    printf '%s\n' "$matches"
}

# Positive control for refinement-checker once before running refinement cases.
if ! (cd baseline && "$tool/refinement-checker" --check-unwind --verbose 1 --rustc-args "$rust_args" \
        original/lib.rs verified/lib.rs > "$work_dir/pos-refinement.log" 2>&1); then
    printf 'Positive control FAILED for refinement-checker\n' >&2
    tail -n 30 "$work_dir/pos-refinement.log" >&2
    exit 1
fi

include_caller() {
    local dir=$1
    cp "$dir/callers/split_root_callers.rs" "$dir/verified/"
    sed -i '$s/^}$/    mod split_root_callers;\n}/' "$dir/verified/lib.rs"
}

cp -a baseline caller-baseline
cp -a "$pos_dir/callers" caller-baseline/
include_caller caller-baseline

mkdir -p fnonce-baseline/verified
cat > fnonce-baseline/verified/lib.rs <<'EOF'
#![allow(dead_code, unused_variables)]
mod fnonce_neg;
EOF
emit_fnonce_baseline_rs > fnonce-baseline/verified/fnonce_neg.rs
fnonce_rust_args="--edition=2024 -C panic=unwind -C debug-assertions=on --crate-name ch4_fnonce --vf-rust-mir-exporter:preserve-overflow-checks --vf-rust-mir-exporter:closure-specs"

total=0
passed=0
while IFS=$'\t' read -r id engine target_file focus_anchor expected_regex description || [[ -n "${id:-}" ]]; do
    [[ "$id" == "id" ]] && continue
    total=$((total + 1))

    case_dir="$work_dir/case-$id"
    mkdir -p "$case_dir"
    emit_case_patch "$id" > "$case_dir/mutant.patch"

    clean=baseline
    if [[ $engine == verifast-fnonce ]]; then
        clean=fnonce-baseline
        cp -a fnonce-baseline/verified "$case_dir/"
    else
        cp -a "$pos_dir/original" "$pos_dir/verified" "$case_dir/"
        if [[ $engine == verifast-caller ]]; then
            clean=caller-baseline
            cp -a "$pos_dir/callers" "$case_dir/"
        fi
    fi

    # Step 1: Positive control on baseline target before mutation.
    if [[ "$engine" == "verifast" || "$engine" == "verifast-caller" ]]; then
        pos_ln=$(find_unique_line "$clean/$target_file" "$focus_anchor")
        focus_rel="verified/./${target_file##*/}:$pos_ln"
        if ! (cd "$clean" && "$tool/verifast" -target Linux64 -verbose 1 -allow_dead_code \
                -rust_local_drop -rust_restricted_contracts \
                -focus "$focus_rel" \
                -rust_spec_dir "$work_dir/specs" -rustc_args "$rust_args" \
                verified/lib.rs > "$case_dir/pos.log" 2>&1); then
            printf '[FAIL] %s: positive control failed before mutation!\n' "$id" >&2
            tail -n 25 "$case_dir/pos.log" >&2
            exit 1
        fi
        if ! grep -Eq '^0 errors found \([1-9][0-9]* statements verified\)' "$case_dir/pos.log"; then
            printf '[FAIL] %s: positive control did not report positive statements verified\n' "$id" >&2
            exit 1
        fi
    elif [[ "$engine" == "verifast-fnonce" ]]; then
        if ! (cd "$clean" && "$tool/verifast" -target Linux64 -verbose 1 \
                -rust_local_drop -rust_restricted_contracts \
                -rust_spec_dir "$work_dir/specs" -rustc_args "$fnonce_rust_args" \
                verified/lib.rs > "$case_dir/pos.log" 2>&1); then
            printf '[FAIL] %s: positive control failed before mutation!\n' "$id" >&2
            tail -n 25 "$case_dir/pos.log" >&2
            exit 1
        fi
        if ! grep -Eq '^0 errors found \([1-9][0-9]* statements verified\)' "$case_dir/pos.log"; then
            printf '[FAIL] %s: positive control did not report positive statements verified\n' "$id" >&2
            exit 1
        fi
    fi

    # Step 2: Apply mutant patch & verify non-empty diff.
    git -C "$case_dir" apply "$case_dir/mutant.patch"
    if [[ "$engine" == "verifast-fnonce" ]]; then
        if diff -q "fnonce-baseline/$target_file" "$case_dir/$target_file" >/dev/null 2>&1; then
            printf '[FAIL] %s: patch produced empty diff on %s\n' "$id" "$target_file" >&2
            exit 1
        fi
    else
        if diff -q "$pos_dir/$target_file" "$case_dir/$target_file" >/dev/null 2>&1; then
            printf '[FAIL] %s: patch produced empty diff on %s\n' "$id" "$target_file" >&2
            exit 1
        fi
        { printf '/*@\n'; cat -- "$case_dir/verified/ghost.rsspec"; printf '@*/\n'; } >> "$case_dir/verified/node.rs"
        if [[ $engine == verifast-caller ]]; then include_caller "$case_dir"; fi
    fi

    # Step 3: rustc compile guard (ensures mutant is valid Rust, not a syntax/type error).
    if [[ "$engine" == "verifast-fnonce" ]]; then
        if ! (cd "$case_dir" && rustc +nightly-2026-09-25 --edition=2024 --crate-name ch4_fnonce \
                --crate-type lib --cap-lints allow \
                -o "$case_dir/libch4_fnonce.rlib" verified/lib.rs > "$case_dir/rustc.log" 2>&1); then
            printf '[FAIL] %s: mutated code failed rustc compile guard!\n' "$id" >&2
            cat "$case_dir/rustc.log" >&2
            exit 1
        fi
    else
        if ! (cd "$case_dir" && rustc +nightly-2026-09-25 --edition=2024 --crate-name ch4_btree \
                --crate-type lib --cap-lints allow --extern "safety=$work_dir/libsafety.so" \
                -o "$case_dir/libch4_btree.rlib" verified/lib.rs > "$case_dir/rustc.log" 2>&1); then
            printf '[FAIL] %s: mutated code failed rustc compile guard!\n' "$id" >&2
            cat "$case_dir/rustc.log" >&2
            exit 1
        fi
    fi

    # Step 4: Run expected verification engine and assert non-zero exit + diagnostic match.
    if [[ "$engine" == "verifast" || "$engine" == "verifast-caller" ]]; then
        mut_ln=$(find_unique_line "$case_dir/$target_file" "$focus_anchor")
        focus_rel="verified/./${target_file##*/}:$mut_ln"
        if (cd "$case_dir" && "$tool/verifast" -target Linux64 -verbose 1 -allow_dead_code \
                -rust_local_drop -rust_restricted_contracts \
                -focus "$focus_rel" \
                -rust_spec_dir "$work_dir/specs" -rustc_args "$rust_args" \
                verified/lib.rs > "$case_dir/neg.log" 2>&1); then
            printf '[FAIL] %s: VeriFast UNEXPECTEDLY ACCEPTED mutant (%s)!\n' "$id" "$description" >&2
            tail -n 25 "$case_dir/neg.log" >&2
            exit 1
        fi
    elif [[ "$engine" == "verifast-fnonce" ]]; then
        if (cd "$case_dir" && "$tool/verifast" -target Linux64 -verbose 1 \
                -rust_local_drop -rust_restricted_contracts \
                -rust_spec_dir "$work_dir/specs" -rustc_args "$fnonce_rust_args" \
                verified/lib.rs > "$case_dir/neg.log" 2>&1); then
            printf '[FAIL] %s: VeriFast UNEXPECTEDLY ACCEPTED mutant (%s)!\n' "$id" "$description" >&2
            tail -n 25 "$case_dir/neg.log" >&2
            exit 1
        fi
    elif [[ "$engine" == "refinement-checker" ]]; then
        if (cd "$case_dir" && "$tool/refinement-checker" --check-unwind --verbose 1 \
                --rustc-args "$rust_args" original/lib.rs verified/lib.rs > "$case_dir/neg.log" 2>&1); then
            printf '[FAIL] %s: refinement-checker UNEXPECTEDLY ACCEPTED mutant (%s)!\n' "$id" "$description" >&2
            tail -n 25 "$case_dir/neg.log" >&2
            exit 1
        fi
    else
        printf '[FAIL] %s: unknown engine %s\n' "$id" "$engine" >&2
        exit 1
    fi

    if grep -Ei "inconsisten(t|cy).*axiom|axiom.*inconsisten(t|cy)|Detected an inconsistency" "$case_dir"/*.log >&2; then
        exit 1
    fi

    if ! grep -Eq "$expected_regex" "$case_dir/neg.log"; then
        printf '[FAIL] %s: rejected, but output did not match regex /%s/\n' "$id" "$expected_regex" >&2
        tail -n 25 "$case_dir/neg.log" >&2
        exit 1
    fi

    diag=$(grep -Em 1 "$expected_regex" "$case_dir/neg.log" | tr -d '\r')
    printf '[PASS] %s (%s): %s\n       diag: %s\n' "$id" "$engine" "$description" "$diag"
    passed=$((passed + 1))
done < "$work_dir/cases.tsv"

if [[ "$total" -ne "$NEG_EXPECTED_TOTAL" || "$passed" -ne "$NEG_EXPECTED_TOTAL" ]]; then
    printf '[FAIL] Executed %d/%d negative cases (expected %d)\n' "$passed" "$total" "$NEG_EXPECTED_TOTAL" >&2
    exit 1
fi
printf 'Negative suite PASSED: %d/%d mutants rejected cleanly\n' "$passed" "$total"
