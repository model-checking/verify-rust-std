use core::iter::FusedIterator;
use core::marker::PhantomData;
use core::mem::{self, SizedTypeProperties};
use core::ptr::NonNull;
use core::{fmt, ptr};

use super::VecDeque;
use super::index::WrappedIndex;
use crate::alloc::{Allocator, Global};

/*@
lem drain_ring_split3<T>(slots: list<option<T>>, cap: usize, head0: usize, drain_start: usize, drain_len: usize, tail_len: usize, elems: list<T>)
    req ring_slots_valid::<T>(slots, cap, head0, drain_start + drain_len + tail_len, elems) == true &*&
        length(slots) == cap &*& length(elems) == drain_start + drain_len + tail_len &*&
        0 <= head0 &*& (if cap == 0 { head0 == 0 } else { head0 < cap }) &*&
        0 <= drain_start &*& 0 <= drain_len &*& 0 <= tail_len &*&
        drain_start + drain_len + tail_len <= cap &*&
        (if std::mem::size_of::<T>() == 0 { cap == usize::MAX && all_eq(slots, of_u8s_::<T>(nil)) == true } else { cap <= isize::MAX });
    ens ring_slots_valid::<T>(slots, cap, head0, drain_start, take(drain_start, elems)) == true &*&
        ring_slots_valid::<T>(slots, cap, wrap_add_val(head0, drain_start, cap), drain_len, take(drain_len, drop(drain_start, elems))) == true &*&
        ring_slots_valid::<T>(slots, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, drop(drain_start + drain_len, elems)) == true &*&
        length(take(drain_start, elems)) == drain_start &*&
        length(take(drain_len, drop(drain_start, elems))) == drain_len &*&
        length(drop(drain_start + drain_len, elems)) == tail_len;
{
    let total = drain_start + drain_len + tail_len;
    length_take_exact(drain_start, elems);
    length_drop_exact(drain_start, elems);
    length_take_exact(drain_len, drop(drain_start, elems));
    length_drop_exact(drain_start + drain_len, elems);
    if cap == 0 {
    } else if std::mem::size_of::<T>() == 0 {
        let z = of_u8s_::<T>(nil);
        ring_valid_to_all_eq_elems(slots, cap, head0, total, elems, z);
        map_take(some, drain_start, elems);
        all_eq_take(map(some, elems), z, drain_start);
        map_drop(some, drain_start, elems);
        all_eq_drop(map(some, elems), z, drain_start);
        map_take(some, drain_len, drop(drain_start, elems));
        all_eq_take(map(some, drop(drain_start, elems)), z, drain_len);
        map_drop(some, drain_start + drain_len, elems);
        all_eq_drop(map(some, elems), z, drain_start + drain_len);
        zst_ring_valid_from_all_eq(slots, cap, head0, drain_start, take(drain_start, elems), z);
        zst_ring_valid_from_all_eq(slots, cap, wrap_add_val(head0, drain_start, cap), drain_len, take(drain_len, drop(drain_start, elems)), z);
        zst_ring_valid_from_all_eq(slots, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, drop(drain_start + drain_len, elems), z);
    } else {
        ring_slots_valid_to_slice(slots, cap, head0, total, elems);
        ring_slice_split(slots, cap, head0, drain_start, drain_len + tail_len);
        ring_slice_length(slots, cap, head0, drain_start);
        ring_slice_length(slots, cap, wrap_idx_val(head0 + drain_start, cap), drain_len + tail_len);
        map_take(some, drain_start, elems);
        map_drop(some, drain_start, elems);
        take_append_le(ring_slice(slots, cap, head0, drain_start), ring_slice(slots, cap, wrap_idx_val(head0 + drain_start, cap), drain_len + tail_len), drain_start);
        take_length(ring_slice(slots, cap, head0, drain_start));
        drop_append_ge(ring_slice(slots, cap, head0, drain_start), ring_slice(slots, cap, wrap_idx_val(head0 + drain_start, cap), drain_len + tail_len), drain_start);
        ring_slice_to_slots_valid(slots, cap, head0, drain_start, take(drain_start, elems));

        let mid_start = wrap_idx_val(head0 + drain_start, cap);
        ring_slice_split(slots, cap, mid_start, drain_len, tail_len);
        ring_slice_length(slots, cap, mid_start, drain_len);
        ring_slice_length(slots, cap, wrap_idx_val(mid_start + drain_len, cap), tail_len);
        map_take(some, drain_len, drop(drain_start, elems));
        map_drop(some, drain_len, drop(drain_start, elems));
        drop_drop_add(elems, drain_start, drain_len);
        take_append_le(ring_slice(slots, cap, mid_start, drain_len), ring_slice(slots, cap, wrap_idx_val(mid_start + drain_len, cap), tail_len), drain_len);
        take_length(ring_slice(slots, cap, mid_start, drain_len));
        drop_append_ge(ring_slice(slots, cap, mid_start, drain_len), ring_slice(slots, cap, wrap_idx_val(mid_start + drain_len, cap), tail_len), drain_len);
        ring_slice_to_slots_valid(slots, cap, mid_start, drain_len, take(drain_len, drop(drain_start, elems)));
        ring_slice_to_slots_valid(slots, cap, wrap_idx_val(head0 + drain_start + drain_len, cap), tail_len, drop(drain_start + drain_len, elems));
    }
}

lem drain_pop_front_slot<T>(k: lifetime_t, ptr: *T, cap: usize, wi: usize, head0: usize, drain_start: usize, drain_len: usize, tail_len: usize, idx: usize, rem: usize, slots0: list<option<T>>, head_elems: list<T>, tail_elems: list<T>, rem_elems: list<T>)
    req buf_mem_hole::<T>(k, ptr, cap, wi, take(wi, slots0), drop(wi + 1, slots0)) &*&
        points_to_at_lft_(k, ptr + wi, ?v_uninit) &*&
        0 <= head0 &*& head0 < cap &*& 0 <= wi &*& wi < cap &*&
        0 <= drain_start &*& drain_start <= idx &*& 0 < rem &*&
        idx + rem <= drain_start + drain_len &*& drain_start + drain_len + tail_len <= cap &*&
        (if std::mem::size_of::<T>() == 0 { all_eq(slots0, of_u8s_::<T>(nil)) == true } else { cap <= isize::MAX }) &*&
        length(slots0) == cap &*&
        length(head_elems) == drain_start &*&
        length(tail_elems) == tail_len &*&
        length(rem_elems) == rem &*&
        wi == wrap_add_val(head0, idx, cap) &*&
        ring_slots_valid::<T>(slots0, cap, head0, drain_start, head_elems) == true &*&
        ring_slots_valid::<T>(slots0, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems) == true &*&
        ring_slots_valid::<T>(slots0, cap, wrap_add_val(head0, idx, cap), rem, rem_elems) == true;
    ens raw_vec::buf_mem::<T>(k, ptr, cap, ?slots1) &*&
        length(slots1) == cap &*&
        ring_slots_valid::<T>(slots1, cap, head0, drain_start, head_elems) == true &*&
        ring_slots_valid::<T>(slots1, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems) == true &*&
        ring_slots_valid::<T>(slots1, cap, wrap_add_val(head0, idx + 1, cap), rem - 1, drop(1, rem_elems)) == true;
{
    if std::mem::size_of::<T>() == 0 {
        let z = of_u8s_::<T>(nil);
        buf_mem_replace_slot(k, ptr, cap, wi);
        assert raw_vec::buf_mem::<T>(k, ptr, cap, ?slots1);
        raw_vec::buf_mem_inv();
        all_eq_rv_to_all_eq(slots1, z);
        ring_valid_to_all_eq_elems(slots0, cap, head0, drain_start, head_elems, z);
        ring_valid_to_all_eq_elems(slots0, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems, z);
        ring_valid_to_all_eq_elems(slots0, cap, wrap_add_val(head0, idx, cap), rem, rem_elems, z);
        map_drop(some, 1, rem_elems);
        all_eq_drop(map(some, rem_elems), z, 1);
        length_drop_exact(1, rem_elems);
        zst_ring_valid_from_all_eq(slots1, cap, head0, drain_start, head_elems, z);
        zst_ring_valid_from_all_eq(slots1, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems, z);
        zst_ring_valid_from_all_eq(slots1, cap, wrap_add_val(head0, idx + 1, cap), rem - 1, drop(1, rem_elems), z);
    } else {
        ring_slots_valid_to_slice(slots0, cap, head0, drain_start, head_elems);
        let tail_start = wrap_idx_val(head0 + drain_start + drain_len, cap);
        ring_slots_valid_to_slice(slots0, cap, tail_start, tail_len, tail_elems);
        ring_slots_valid_to_slice(slots0, cap, wi, rem, rem_elems);
        ring_slice_split(slots0, cap, wi, 1, rem - 1);
        ring_slice_length(slots0, cap, wi, 1);
        ring_slice_length(slots0, cap, wrap_idx_val(wi + 1, cap), rem - 1);
        drop_append_ge(ring_slice(slots0, cap, wi, 1), ring_slice(slots0, cap, wrap_idx_val(wi + 1, cap), rem - 1), 1);
        map_drop(some, 1, rem_elems);
        length_drop_exact(1, rem_elems);
        ring_slots_extract_elem(slots0, cap, wi, rem, rem_elems, 0);
        drop_cons_nth(wi, slots0);
        append_take_drop_eq(slots0, wi);
        length_take_exact(wi, slots0);
        length_drop_exact(wi + 1, slots0);
        buf_mem_replace_slot(k, ptr, cap, wi);
        assert raw_vec::buf_mem::<T>(k, ptr, cap, ?slots1);
        ring_slice_replace_disjoint(take(wi, slots0), some(nth(0, rem_elems)), v_uninit, drop(wi + 1, slots0), cap, wi, head0, drain_start);
        ring_slice_replace_disjoint(take(wi, slots0), some(nth(0, rem_elems)), v_uninit, drop(wi + 1, slots0), cap, wi, tail_start, tail_len);
        ring_slice_replace_disjoint(take(wi, slots0), some(nth(0, rem_elems)), v_uninit, drop(wi + 1, slots0), cap, wi, wrap_idx_val(wi + 1, cap), rem - 1);
        ring_slice_to_slots_valid(slots1, cap, head0, drain_start, head_elems);
        ring_slice_to_slots_valid(slots1, cap, tail_start, tail_len, tail_elems);
        ring_slice_to_slots_valid(slots1, cap, wrap_idx_val(head0 + idx + 1, cap), rem - 1, drop(1, rem_elems));
    }
}

lem drain_pop_back_slot<T>(k: lifetime_t, ptr: *T, cap: usize, wi: usize, head0: usize, drain_start: usize, drain_len: usize, tail_len: usize, idx: usize, rem: usize, slots0: list<option<T>>, head_elems: list<T>, tail_elems: list<T>, rem_elems: list<T>)
    req buf_mem_hole::<T>(k, ptr, cap, wi, take(wi, slots0), drop(wi + 1, slots0)) &*&
        points_to_at_lft_(k, ptr + wi, ?v_uninit) &*&
        0 <= head0 &*& head0 < cap &*& 0 <= wi &*& wi < cap &*&
        0 <= drain_start &*& drain_start <= idx &*& 0 < rem &*&
        idx + rem <= drain_start + drain_len &*& drain_start + drain_len + tail_len <= cap &*&
        (if std::mem::size_of::<T>() == 0 { all_eq(slots0, of_u8s_::<T>(nil)) == true } else { cap <= isize::MAX }) &*&
        length(slots0) == cap &*&
        length(head_elems) == drain_start &*&
        length(tail_elems) == tail_len &*&
        length(rem_elems) == rem &*&
        wi == wrap_add_val(head0, idx + rem - 1, cap) &*&
        ring_slots_valid::<T>(slots0, cap, head0, drain_start, head_elems) == true &*&
        ring_slots_valid::<T>(slots0, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems) == true &*&
        ring_slots_valid::<T>(slots0, cap, wrap_add_val(head0, idx, cap), rem, rem_elems) == true;
    ens raw_vec::buf_mem::<T>(k, ptr, cap, ?slots1) &*&
        length(slots1) == cap &*&
        ring_slots_valid::<T>(slots1, cap, head0, drain_start, head_elems) == true &*&
        ring_slots_valid::<T>(slots1, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems) == true &*&
        ring_slots_valid::<T>(slots1, cap, wrap_add_val(head0, idx, cap), rem - 1, take(rem - 1, rem_elems)) == true;
{
    if std::mem::size_of::<T>() == 0 {
        let z = of_u8s_::<T>(nil);
        buf_mem_replace_slot(k, ptr, cap, wi);
        assert raw_vec::buf_mem::<T>(k, ptr, cap, ?slots1);
        raw_vec::buf_mem_inv();
        all_eq_rv_to_all_eq(slots1, z);
        ring_valid_to_all_eq_elems(slots0, cap, head0, drain_start, head_elems, z);
        ring_valid_to_all_eq_elems(slots0, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems, z);
        ring_valid_to_all_eq_elems(slots0, cap, wrap_add_val(head0, idx, cap), rem, rem_elems, z);
        map_take(some, rem - 1, rem_elems);
        all_eq_take(map(some, rem_elems), z, rem - 1);
        length_take_exact(rem - 1, rem_elems);
        zst_ring_valid_from_all_eq(slots1, cap, head0, drain_start, head_elems, z);
        zst_ring_valid_from_all_eq(slots1, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems, z);
        zst_ring_valid_from_all_eq(slots1, cap, wrap_add_val(head0, idx, cap), rem - 1, take(rem - 1, rem_elems), z);
    } else {
        let rem_start = wrap_idx_val(head0 + idx, cap);
        let tail_start = wrap_idx_val(head0 + drain_start + drain_len, cap);
        ring_slots_valid_to_slice(slots0, cap, head0, drain_start, head_elems);
        ring_slots_valid_to_slice(slots0, cap, tail_start, tail_len, tail_elems);
        ring_slots_valid_to_slice(slots0, cap, rem_start, rem, rem_elems);
        ring_slice_split(slots0, cap, rem_start, rem - 1, 1);
        ring_slice_length(slots0, cap, rem_start, rem - 1);
        take_append_le(ring_slice(slots0, cap, rem_start, rem - 1), ring_slice(slots0, cap, wi, 1), rem - 1);
        take_length(ring_slice(slots0, cap, rem_start, rem - 1));
        map_take(some, rem - 1, rem_elems);
        length_take_exact(rem - 1, rem_elems);
        ring_slots_extract_elem(slots0, cap, rem_start, rem, rem_elems, rem - 1);
        drop_cons_nth(wi, slots0);
        append_take_drop_eq(slots0, wi);
        length_take_exact(wi, slots0);
        length_drop_exact(wi + 1, slots0);
        buf_mem_replace_slot(k, ptr, cap, wi);
        assert raw_vec::buf_mem::<T>(k, ptr, cap, ?slots1);
        ring_slice_replace_disjoint(take(wi, slots0), some(nth(rem - 1, rem_elems)), v_uninit, drop(wi + 1, slots0), cap, wi, head0, drain_start);
        ring_slice_replace_disjoint(take(wi, slots0), some(nth(rem - 1, rem_elems)), v_uninit, drop(wi + 1, slots0), cap, wi, tail_start, tail_len);
        ring_slice_replace_disjoint(take(wi, slots0), some(nth(rem - 1, rem_elems)), v_uninit, drop(wi + 1, slots0), cap, wi, rem_start, rem - 1);
        ring_slice_to_slots_valid(slots1, cap, head0, drain_start, head_elems);
        ring_slice_to_slots_valid(slots1, cap, tail_start, tail_len, tail_elems);
        ring_slice_to_slots_valid(slots1, cap, rem_start, rem - 1, take(rem - 1, rem_elems));
    }
}

lem drain_split_rem_two<T>(slots: list<option<T>>, cap: usize, head0: usize, idx: usize, rem: usize, f_start: usize, f_len: usize, b_start: usize, b_len: usize, rem_elems: list<T>)
    req 0 <= head0 &*& head0 < cap &*& 0 <= idx &*& 0 < rem &*& idx + rem <= cap &*&
        0 <= f_start &*& 0 <= f_len &*& f_start + f_len <= cap &*&
        0 <= b_start &*& 0 <= b_len &*& b_start + b_len <= cap &*&
        f_len + b_len == rem &*&
        (if std::mem::size_of::<T>() == 0 { cap == usize::MAX && all_eq(slots, of_u8s_::<T>(nil)) == true } else { cap <= isize::MAX }) &*&
        (if b_len == 0 {
            f_start == wrap_add_val(head0, idx, cap) && f_len == rem
        } else {
            f_start == wrap_add_val(head0, idx, cap) && f_start + f_len == cap && b_start == 0
        }) &*&
        length(slots) == cap &*& length(rem_elems) == rem &*&
        ring_slots_valid::<T>(slots, cap, wrap_add_val(head0, idx, cap), rem, rem_elems) == true;
    ens ring_slots_valid::<T>(slots, cap, f_start, f_len, take(f_len, rem_elems)) == true &*&
        ring_slots_valid::<T>(slots, cap, b_start, b_len, drop(f_len, rem_elems)) == true &*&
        (b_len == 0 || b_start == wrap_add_val(head0, idx + f_len, cap)) &*&
        length(take(f_len, rem_elems)) == f_len &*&
        length(drop(f_len, rem_elems)) == b_len;
{
    length_take_exact(f_len, rem_elems);
    length_drop_exact(f_len, rem_elems);
    if b_len == 0 {
        take_length(rem_elems);
    } else if std::mem::size_of::<T>() == 0 {
        let z = of_u8s_::<T>(nil);
        ring_valid_to_all_eq_elems(slots, cap, f_start, rem, rem_elems, z);
        map_take(some, f_len, rem_elems);
        all_eq_take(map(some, rem_elems), z, f_len);
        map_drop(some, f_len, rem_elems);
        all_eq_drop(map(some, rem_elems), z, f_len);
        zst_ring_valid_from_all_eq(slots, cap, f_start, f_len, take(f_len, rem_elems), z);
        zst_ring_valid_from_all_eq(slots, cap, 0, b_len, drop(f_len, rem_elems), z);
    } else {
        ring_slots_valid_to_slice(slots, cap, f_start, rem, rem_elems);
        ring_slice_split(slots, cap, f_start, f_len, b_len);
        ring_slice_length(slots, cap, f_start, f_len);
        map_take(some, f_len, rem_elems);
        map_drop(some, f_len, rem_elems);
        take_append_le(ring_slice(slots, cap, f_start, f_len), ring_slice(slots, cap, 0, b_len), f_len);
        take_length(ring_slice(slots, cap, f_start, f_len));
        drop_append_ge(ring_slice(slots, cap, f_start, f_len), ring_slice(slots, cap, 0, b_len), f_len);
        ring_slice_to_slots_valid(slots, cap, f_start, f_len, take(f_len, rem_elems));
        ring_slice_to_slots_valid(slots, cap, 0, b_len, drop(f_len, rem_elems));
    }
}

pred drain_range_hole<T>(k: lifetime_t, ptr: *T, cap: usize, start: usize, len: usize, slots0: list<option<T>>) =
    0 <= cap &*& cap <= usize::MAX &*&
    ptr as usize % std::mem::align_of::<T>() == 0 &*&
    if std::mem::size_of::<T>() == 0 {
        pointer_within_limits(ptr) == true &*&
        length(slots0) == cap &*&
        raw_vec::all_eq_rv(slots0, of_u8s_::<T>(nil)) == true
    } else {
        array_at_lft_::<T>(k, ptr, start, take(start, slots0)) &*&
        array_at_lft_::<T>(k, ptr + start + len, cap - start - len, drop(start + len, slots0))
    };

lem drain_extract_range_for_drop<T>(k: lifetime_t, ptr: *T, cap: usize, start: usize, len: usize, elems: list<T>)
    req raw_vec::buf_mem::<T>(k, ptr, cap, ?slots0) &*&
        0 <= start &*& 0 <= len &*& start + len <= cap &*&
        length(slots0) == cap &*& length(elems) == len &*&
        ring_slots_valid::<T>(slots0, cap, start, len, elems) == true;
    ens drain_range_hole::<T>(k, ptr, cap, start, len, slots0) &*&
        array_at_lft::<T>(k, ptr + start, len, elems);
{
    open raw_vec::buf_mem::<T>(k, ptr, cap, slots0);
    if std::mem::size_of::<T>() == 0 {
        let z = of_u8s_::<T>(nil);
        all_eq_rv_to_all_eq(slots0, z);
        if len > 0 {
            ring_valid_to_all_eq_elems(slots0, cap, start, len, elems, z);
            all_eq_to_all_eq_rv(map(some, elems), z);
        }
        zst_map_some_all_eq_to_array_at_lft::<T>(k, ptr + start, elems);
        close drain_range_hole::<T>(k, ptr, cap, start, len, slots0);
    } else {
        array_at_lft__split(ptr, start);
        array_at_lft__split(ptr + start, len);
        drop_drop_add(slots0, start, len);
        array_at_lft__to_array_at_lft(ptr + start, elems);
        close drain_range_hole::<T>(k, ptr, cap, start, len, slots0);
    }
}

lem drain_restore_after_range_drop<T>(k: lifetime_t, ptr: *T, cap: usize, start: usize, len: usize, head0: usize, drain_start: usize, drain_len: usize, tail_len: usize, slots0: list<option<T>>, head_elems: list<T>, tail_elems: list<T>, rem_after_start: usize, rem_after_len: usize, rem_after_elems: list<T>)
    req drain_range_hole::<T>(k, ptr, cap, start, len, slots0) &*&
        array_at_lft_::<T>(k, ptr + start, len, ?uninit_seg) &*&
        0 <= head0 &*& head0 < cap &*&
        0 <= start &*& 0 <= len &*& start + len <= cap &*&
        0 <= drain_start &*& 0 <= drain_len &*& 0 <= tail_len &*&
        drain_start + drain_len + tail_len <= cap &*&
        0 <= rem_after_start &*& rem_after_start < cap &*& 0 <= rem_after_len &*& rem_after_len <= cap &*&
        length(slots0) == cap &*&
        length(head_elems) == drain_start &*&
        length(tail_elems) == tail_len &*&
        length(rem_after_elems) == rem_after_len &*&
        ring_slots_valid::<T>(slots0, cap, head0, drain_start, head_elems) == true &*&
        ring_slots_valid::<T>(slots0, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems) == true &*&
        ring_slots_valid::<T>(slots0, cap, rem_after_start, rem_after_len, rem_after_elems) == true &*&
        (if std::mem::size_of::<T>() == 0 {
            all_eq(slots0, of_u8s_::<T>(nil)) == true
        } else {
            cap <= isize::MAX &&
            in_arc_disjoint(cap, start, len, head0, drain_start) == true &&
            in_arc_disjoint(cap, start, len, wrap_idx_val(head0 + drain_start + drain_len, cap), tail_len) == true &&
            in_arc_disjoint(cap, start, len, rem_after_start, rem_after_len) == true
        });
    ens raw_vec::buf_mem::<T>(k, ptr, cap, ?slots1) &*&
        length(slots1) == cap &*&
        (std::mem::size_of::<T>() != 0 || all_eq(slots1, of_u8s_::<T>(nil)) == true) &*&
        ring_slots_valid::<T>(slots1, cap, head0, drain_start, head_elems) == true &*&
        ring_slots_valid::<T>(slots1, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems) == true &*&
        ring_slots_valid::<T>(slots1, cap, rem_after_start, rem_after_len, rem_after_elems) == true;
{
    open drain_range_hole::<T>(k, ptr, cap, start, len, slots0);
    if std::mem::size_of::<T>() == 0 {
        zst_array_at_lft__consume::<T>(k, ptr + start, len);
        close raw_vec::buf_mem::<T>(k, ptr, cap, slots0);
    } else {
        array_at_lft__join(ptr + start);
        array_at_lft__join(ptr);
        assert array_at_lft_::<T>(k, ptr, cap, ?slots1);
        let tail_start = wrap_idx_val(head0 + drain_start + drain_len, cap);
        ring_slots_valid_to_slice(slots0, cap, head0, drain_start, head_elems);
        ring_slots_valid_to_slice(slots0, cap, tail_start, tail_len, tail_elems);
        ring_slots_valid_to_slice(slots0, cap, rem_after_start, rem_after_len, rem_after_elems);
        ring_slice_preserve_disjoint_seg(slots0, uninit_seg, cap, start, len, head0, drain_start);
        ring_slice_preserve_disjoint_seg(slots0, uninit_seg, cap, start, len, tail_start, tail_len);
        ring_slice_preserve_disjoint_seg(slots0, uninit_seg, cap, start, len, rem_after_start, rem_after_len);
        ring_slice_to_slots_valid(slots1, cap, head0, drain_start, head_elems);
        ring_slice_to_slots_valid(slots1, cap, tail_start, tail_len, tail_elems);
        ring_slice_to_slots_valid(slots1, cap, rem_after_start, rem_after_len, rem_after_elems);
        close raw_vec::buf_mem::<T>(k, ptr, cap, slots1);
    }
}

lem drain_join_disjoint_head_lt_tail(cap: usize, head0: usize, head_len: usize, drain_len: usize, tail_len: usize)
    req 0 <= head0 &*& head0 < cap &*& 0 < head_len &*& 0 < tail_len &*& 0 <= drain_len &*&
        head_len < tail_len &*& head_len + drain_len + tail_len <= cap;
    ens ring_disjoint_pred(cap, wrap_idx_val(head0 + head_len + drain_len, cap), tail_len, head0, head_len) &*&
        ring_disjoint_pred(cap, wrap_idx_val(head0 + head_len + drain_len, cap), tail_len, wrap_idx_val(head0 + drain_len, cap), head_len) &*&
        ring_dist(head0, wrap_idx_val(head0 + drain_len, cap), cap) + head_len <= cap &*&
        wrap_idx_val(wrap_idx_val(head0 + drain_len, cap) + head_len, cap) == wrap_idx_val(head0 + head_len + drain_len, cap);
{
    let ks = wrap_idx_val(head0 + head_len + drain_len, cap);
    let dst = wrap_idx_val(head0 + drain_len, cap);
    close ring_disjoint_pred(cap, ks, tail_len, head0, head_len);
    close ring_disjoint_pred(cap, ks, tail_len, dst, head_len);
}

lem drain_join_disjoint_head_ge_tail(cap: usize, head0: usize, head_len: usize, drain_len: usize, tail_len: usize)
    req 0 <= head0 &*& head0 < cap &*& 0 < head_len &*& 0 < tail_len &*& 0 <= drain_len &*&
        tail_len <= head_len &*& head_len + drain_len + tail_len <= cap;
    ens ring_disjoint_pred(cap, head0, head_len, wrap_idx_val(head0 + head_len + drain_len, cap), tail_len) &*&
        ring_disjoint_pred(cap, head0, head_len, wrap_idx_val(head0 + head_len, cap), tail_len) &*&
        ring_dist(wrap_idx_val(head0 + head_len + drain_len, cap), wrap_idx_val(head0 + head_len, cap), cap) + tail_len <= cap;
{
    let src = wrap_idx_val(head0 + head_len + drain_len, cap);
    let dst = wrap_idx_val(head0 + head_len, cap);
    close ring_disjoint_pred(cap, head0, head_len, src, tail_len);
    close ring_disjoint_pred(cap, head0, head_len, dst, tail_len);
}

lem drain_post_ring_valid<T>(slots1: list<option<T>>, cap: usize, new_head: usize, head_len: usize, tail_len: usize, head_elems: list<T>, tail_elems: list<T>)
    req length(slots1) == cap &*& length(head_elems) == head_len &*& length(tail_elems) == tail_len &*&
        0 <= new_head &*& new_head < cap &*& 0 <= head_len &*& 0 <= tail_len &*& head_len + tail_len <= cap &*&
        ring_slice(slots1, cap, new_head, head_len) == map(some, head_elems) &*&
        ring_slice(slots1, cap, wrap_idx_val(new_head + head_len, cap), tail_len) == map(some, tail_elems);
    ens ring_slots_valid(slots1, cap, new_head, head_len + tail_len, append(head_elems, tail_elems)) == true;
{
    map_append_eq(some, head_elems, tail_elems);
    length_append(head_elems, tail_elems);
    ring_slice_split(slots1, cap, new_head, head_len, tail_len);
    ring_slice_to_slots_valid(slots1, cap, new_head, head_len + tail_len, append(head_elems, tail_elems));
}

pred_ctor Drain_slot<T, A>(
    deque: *collections::vec_deque::VecDeque<T, A>,
    vd_buf: raw_vec::RawVec<T, A>,
    cid: i32,
    alloc_lft: lifetime_t,
    ptr: *T,
    cap: usize,
    head0: usize,
    drain_start: usize,
    drain_len: usize,
    tail_len: usize,
    head_elems: list<T>,
    tail_elems: list<T>
)() =
    [1/2]ghost_cell::<pair<bool, pair<usize, pair<usize, list<option<u8>>>>>>(cid, pair(?restored, pair(?idx, pair(?rem, ?bs)))) &*&
    *deque |-> ?vd_cur &*&
    vd_cur.buf == vd_buf &*&
    raw_vec::buf_mem::<T>(alloc_lft, ptr, cap, ?slots) &*&
    (if std::mem::size_of::<T>() == 0 {
        bs == nil
    } else {
        slots == vals__of_u8s_::<T>(bs, cap)
    }) &*&
    if restored {
        vd_cur.len == drain_start + tail_len &*&
        0 <= vd_cur.head.0 &*& (if cap == 0 { vd_cur.head.0 == 0 } else { vd_cur.head.0 < cap }) &*&
        ring_slots_valid::<T>(slots, cap, vd_cur.head.0, drain_start + tail_len, append(head_elems, tail_elems)) == true
    } else {
        vd_cur.head.0 == head0 &*& vd_cur.len == drain_start &*&
        ring_slots_valid::<T>(slots, cap, head0, drain_start, head_elems) == true &*&
        ring_slots_valid::<T>(slots, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems) == true
    };
@*/

unsafe fn nonnull_from_mut__VeriFast_wrapper<'a, T>(r: &'a mut T) -> NonNull<T>
//@ req r as *T != 0;
//@ ens result.as_ptr() == r as *T;
//@ on_unwind_ens false;
//@ assume_correct
{
    NonNull::from(r)
}

unsafe fn needs_drop__VeriFast_wrapper<T>() -> bool
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
//@ assume_correct
{
    mem::needs_drop::<T>()
}

unsafe fn range_clone__VeriFast_wrapper(r: &core::ops::Range<usize>) -> core::ops::Range<usize>
//@ req thread_token(?t) &*& [?q](*r) |-> ?v;
//@ ens thread_token(t) &*& [q](*r) |-> v &*& result == v &*& <std::ops::Range<usize>>.own(t, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    r.clone()
}

unsafe fn make_size_hint_pair__VeriFast_wrapper(a: usize, b: Option<usize>) -> (usize, Option<usize>)
//@ req thread_token(?t) &*& usize_own(t, a) &*& <std::option::Option<usize>>.own(t, b);
//@ ens thread_token(t) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& result.0 == a &*& result.1 == b;
//@ on_unwind_ens false;
//@ assume_correct
{
    (a, b)
}

/// A draining iterator over the elements of a `VecDeque`.
///
/// This `struct` is created by the [`drain`] method on [`VecDeque`]. See its
/// documentation for more.
///
/// [`drain`]: VecDeque::drain
#[stable(feature = "drain", since = "1.6.0")]
pub struct Drain<
    'a,
    T: 'a,
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")] A: Allocator = Global,
> {
    // We can't just use a &mut VecDeque<T, A>, as that would make Drain invariant over T
    // and we want it to be covariant instead
    pub(super) deque: NonNull<VecDeque<T, A>>,
    // drain_start is stored in deque.len
    pub(super) drain_len: usize,
    // index into the logical array, not the physical one (always lies in [0..deque.len))
    pub(super) idx: usize,
    // number of elements after the drained range
    pub(super) tail_len: usize,
    pub(super) remaining: usize,
    // Needed to make Drain covariant over T
    _marker: PhantomData<&'a T>,
}

/*@
pred<'a, T, A> <collections::vec_deque::drain::Drain<'a, T, A>>.own(t, d) =
    d.deque.as_ptr() != 0 &*&
    d.deque.as_ptr() as usize % std::mem::align_of::<collections::vec_deque::VecDeque<T, A>>() == 0 &*&
    pointer_within_limits(d.deque.as_ptr()) == true &*&
    0 <= d.drain_len &*& 0 <= d.idx &*& 0 <= d.tail_len &*& 0 <= d.remaining &*&
    exists::<i32>(?cid) &*&
    exists::<std::alloc::alloc_id_t>(?alloc_id) &*&
    exists::<*T>(?ptr) &*&
    exists::<usize>(?cap) &*&
    exists::<usize>(?head0) &*&
    exists::<usize>(?drain_start) &*&
    exists::<list<option<u8>>>(?bs) &*&
    exists::<list<T>>(?head_elems) &*&
    exists::<list<T>>(?tail_elems) &*&
    exists::<list<T>>(?rem_elems) &*&
    exists::<raw_vec::RawVec<T, A>>(?vd_buf) &*&
    ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
    pointer_within_limits(ptr as *u8) == true &*&
    pointer_within_limits(ptr) == true &*& pointer_within_limits(ptr + cap) == true &*&
    std::alloc::Layout::new::<T>().repeat(cap) != none &*&
    0 <= cap &*& cap <= usize::MAX &*&
    (if std::mem::size_of::<T>() == 0 { cap == usize::MAX } else { cap <= isize::MAX && cap * std::mem::size_of::<T>() <= isize::MAX }) &*&
    0 <= head0 &*& (if cap == 0 { head0 == 0 } else { head0 < cap }) &*&
    0 <= drain_start &*& drain_start <= d.idx &*& d.idx + d.remaining <= drain_start + d.drain_len &*&
    drain_start + d.drain_len + d.tail_len <= cap &*&
    length(head_elems) == drain_start &*&
    length(tail_elems) == d.tail_len &*&
    length(rem_elems) == d.remaining &*&
    cap == raw_vec::logical_capacity(vd_buf.inner.cap, std::mem::size_of::<T>()) &*&
    ptr as *u8 == vd_buf.inner.ptr.as_ptr() &*&
    lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
    (if std::mem::size_of::<T>() == 0 {
        bs == nil && all_eq(map(some, rem_elems), of_u8s_::<T>(nil)) == true
    } else {
        ring_slots_valid::<T>(vals__of_u8s_::<T>(bs, cap), cap, wrap_add_val(head0, d.idx, cap), d.remaining, rem_elems) == true
    }) &*&
    [1/2]ghost_cell::<pair<bool, pair<usize, pair<usize, list<option<u8>>>>>>(cid, pair(false, pair(d.idx, pair(d.remaining, bs)))) &*&
    foreach(rem_elems, own::<T>(t)) &*&
    full_borrow('a, Drain_slot::<T, A>(
        d.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap,
        head0, drain_start, d.drain_len, d.tail_len, head_elems, tail_elems
    ));

pred_ctor Drain_fields_fbc<'a, T, A>(l: *collections::vec_deque::drain::Drain<'a, T, A>, d0: collections::vec_deque::drain::Drain<'a, T, A>)(;) =
    *l |-> d0;

pred<'a, T, A> <collections::vec_deque::drain::Drain<'a, T, A>>.share(k, t, l) =
    [_]exists::<collections::vec_deque::drain::Drain<'a, T, A>>(?d0) &*&
    [_]frac_borrow(k, Drain_fields_fbc(l, d0));

lem collections::vec_deque::drain::Drain_share_mono<'a, T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *collections::vec_deque::drain::Drain<'a, T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(k1, t, l);
{
    open collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, l);
    assert [_]exists::<collections::vec_deque::drain::Drain<'a, T, A>>(?d0);
    frac_borrow_mono(k, k1, Drain_fields_fbc(l, d0));
    close collections::vec_deque::drain::Drain_share::<'a, T, A>(k1, t, l);
    leak collections::vec_deque::drain::Drain_share::<'a, T, A>(k1, t, l);
}

lem collections::vec_deque::drain::Drain_share_full<'a, T, A>(k: lifetime_t, t: thread_id_t, l: *collections::vec_deque::drain::Drain<'a, T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, collections::vec_deque::drain::Drain_full_borrow_content::<'a, T, A>(t, l)) &*& [?q]lifetime_token(k) &*&
        ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong_m(k, collections::vec_deque::drain::Drain_full_borrow_content::<'a, T, A>(t, l), q);
    open collections::vec_deque::drain::Drain_full_borrow_content::<'a, T, A>(t, l)();
    close_points_to(l);
    assert *l |-> ?d0;
    close Drain_fields_fbc::<'a, T, A>(l, d0)();
    {
        pred Ctx() = collections::vec_deque::drain::Drain_own::<'a, T, A>(t, d0);
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            Drain_fields_fbc::<'a, T, A>(l, d0),
            klong,
            collections::vec_deque::drain::Drain_full_borrow_content::<'a, T, A>(t, l)
        )() {
            open Ctx();
            open Drain_fields_fbc::<'a, T, A>(l, d0)();
            open_points_to(l);
            close collections::vec_deque::drain::Drain_full_borrow_content::<'a, T, A>(t, l)();
        } {
            close_full_borrow_strong_m(klong, collections::vec_deque::drain::Drain_full_borrow_content::<'a, T, A>(t, l), Drain_fields_fbc::<'a, T, A>(l, d0));
            full_borrow_mono(klong, k, Drain_fields_fbc::<'a, T, A>(l, d0));
            full_borrow_into_frac_m(k, Drain_fields_fbc::<'a, T, A>(l, d0));
        }
    }
    close exists::<collections::vec_deque::drain::Drain<'a, T, A>>(d0);
    leak exists::<collections::vec_deque::drain::Drain<'a, T, A>>(d0);
    close collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, l);
    leak collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, l);
}

lem collections::vec_deque::drain::init_ref_Drain<'a, T, A>(p: *collections::vec_deque::drain::Drain<'a, T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*&
        ref_init_perm(p, ?x) &*& [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*&
        [q]lifetime_token(k) &*& [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, x);
    assert [_]exists::<collections::vec_deque::drain::Drain<'a, T, A>>(?d0);
    open_frac_borrow_strong__m(k, Drain_fields_fbc(x, d0), q);
    open [?f]Drain_fields_fbc::<'a, T, A>(x, d0)();
    init_ref_readonly(p, 1/2);
    close [f/2]Drain_fields_fbc::<'a, T, A>(p, d0)();
    close scaledp(f/2, Drain_fields_fbc(p, d0))();
    close [f]ref_initialized_::<collections::vec_deque::drain::Drain<'a, T, A>>(p)();
    close scaledp(f, ref_initialized_(p))();
    close sep_(scaledp(f/2, Drain_fields_fbc(p, d0)), scaledp(f, ref_initialized_(p)))();
    {
        pred Ctx() = [f/2](*x |-> d0) &*& ref_readonly_end_token(p, x, f/2) &*& [1 - f]ref_initialized(p);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(Ctx, sep_(scaledp(f/2, Drain_fields_fbc(p, d0)), scaledp(f, ref_initialized_(p))), f, Drain_fields_fbc(x, d0))() {
            open Ctx();
            open sep_(scaledp(f/2, Drain_fields_fbc(p, d0)), scaledp(f, ref_initialized_(p)))();
            open scaledp(f/2, Drain_fields_fbc(p, d0))();
            open [f/2]Drain_fields_fbc::<'a, T, A>(p, d0)();
            open scaledp(f, ref_initialized_(p))();
            open [f]ref_initialized_::<collections::vec_deque::drain::Drain<'a, T, A>>(p)();
            end_ref_readonly(p);
            close [f]Drain_fields_fbc::<'a, T, A>(x, d0)();
        } {
            close_frac_borrow_strong__m();
        }
    }
    full_borrow_into_frac_m(k, sep_(scaledp(f/2, Drain_fields_fbc(p, d0)), scaledp(f, ref_initialized_(p))));
    frac_borrow_split(k, scaledp(f/2, Drain_fields_fbc(p, d0)), scaledp(f, ref_initialized_(p)));
    frac_borrow_implies_scaled(k, f/2, Drain_fields_fbc(p, d0));
    frac_borrow_implies_scaled(k, f, ref_initialized_(p));
    close collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, p);
    leak collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t, p);
}

lem collections::vec_deque::drain::Drain_send<'a, T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Send(typeid(T)) == true &*& is_Send(typeid(A)) == true &*&
        collections::vec_deque::drain::Drain_own::<'a, T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        collections::vec_deque::drain::Drain_own::<'a, T, A>(t1, v);
{
    open collections::vec_deque::drain::Drain_own::<'a, T, A>(t0, v);
    assert foreach(?rem_elems, own::<T>(t0));
    foreach_send::<T>(t0, t1, rem_elems);
    close collections::vec_deque::drain::Drain_own::<'a, T, A>(t1, v);
}

lem collections::vec_deque::drain::Drain_sync<'a, T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Sync(typeid(T)) == true &*& is_Sync(typeid(A)) == true &*&
        [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*&
        [_]collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t1, l);
{
    open collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t0, l);
    close collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t1, l);
    leak collections::vec_deque::drain::Drain_share::<'a, T, A>(k, t1, l);
}

lem length_map_upcast<T0, T1>(xs: list<T0>)
    req true;
    ens length(map_upcast::<T0, T1>(xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(h, tl) => { length_map_upcast::<T0, T1>(tl); }
    }
}

lem collections::vec_deque::drain::Drain_own_mono<'a0, 'a1, T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        collections::vec_deque::drain::Drain_own::<'a0, T0, A0>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*&
        is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        collections::vec_deque::drain::Drain_own::<'a1, T1, A1>(t, collections::vec_deque::drain::Drain::<'a1, T1, A1> {
            deque: upcast(v.deque),
            drain_len: upcast(v.drain_len),
            idx: upcast(v.idx),
            tail_len: upcast(v.tail_len),
            remaining: upcast(v.remaining)
        });
{
    open collections::vec_deque::drain::Drain_own::<'a0, T0, A0>(t, v);
    assert exists::<i32>(?cid) &*&
        exists::<std::alloc::alloc_id_t>(?alloc_id) &*&
        exists::<*T0>(?ptr0) &*&
        exists::<usize>(?cap) &*&
        exists::<usize>(?head0) &*&
        exists::<usize>(?drain_start) &*&
        exists::<list<option<u8>>>(?bs) &*&
        exists::<list<T0>>(?head_elems0) &*&
        exists::<list<T0>>(?tail_elems0) &*&
        exists::<list<T0>>(?rem_elems0) &*&
        exists::<raw_vec::RawVec<T0, A0>>(?vd_buf0);
    foreach_own_mono::<T0, T1>(t, rem_elems0);
    let ptr1 = ptr0 as *T1;
    let head_elems1 = map_upcast::<T0, T1>(head_elems0);
    let tail_elems1 = map_upcast::<T0, T1>(tail_elems0);
    let rem_elems1 = map_upcast::<T0, T1>(rem_elems0);
    let vd_buf1 = raw_vec::RawVec::<T1, A1> { inner: upcast(vd_buf0.inner) };
    length_map_upcast::<T0, T1>(head_elems0);
    length_map_upcast::<T0, T1>(tail_elems0);
    length_map_upcast::<T0, T1>(rem_elems0);
    // Rust subtyping (T0 <: T1, A0 <: A1) changes only lifetimes, preserving layout,
    // pointer addresses, integer fields, lft_of_type monotonicity, and bitwise encoding (verifast#610).
    assume(std::mem::size_of::<T0>() == std::mem::size_of::<T1>() && std::mem::align_of::<T0>() == std::mem::align_of::<T1>());
    assume(std::mem::size_of::<collections::vec_deque::VecDeque<T0, A0>>() == std::mem::size_of::<collections::vec_deque::VecDeque<T1, A1>>() && std::mem::align_of::<collections::vec_deque::VecDeque<T0, A0>>() == std::mem::align_of::<collections::vec_deque::VecDeque<T1, A1>>());
    std::ptr::NonNull_upcast::<collections::vec_deque::VecDeque<T0, A0>, collections::vec_deque::VecDeque<T1, A1>>(v.deque);
    let d1_ptr = upcast::<std::ptr::NonNull<collections::vec_deque::VecDeque<T0, A0>>, std::ptr::NonNull<collections::vec_deque::VecDeque<T1, A1>>>(v.deque).as_ptr();
    assume(upcast::<usize, usize>(v.drain_len) == v.drain_len && upcast::<usize, usize>(v.idx) == v.idx && upcast::<usize, usize>(v.tail_len) == v.tail_len && upcast::<usize, usize>(v.remaining) == v.remaining);
    raw_vec::RawVecInner_upcast::<A0, A1>(vd_buf0.inner);
    std::ptr::NonNull_upcast::<u8, u8>(vd_buf0.inner.ptr);
    std::ptr::NonNull_new_as_ptr::<u8>(vd_buf0.inner.ptr);
    std::ptr::NonNull_new_as_ptr::<u8>(upcast::<std::ptr::NonNull<u8>, std::ptr::NonNull<u8>>(vd_buf0.inner.ptr));
    assume(upcast::<std::num::niche_types::UsizeNoHighBit, std::num::niche_types::UsizeNoHighBit>(vd_buf0.inner.cap) == vd_buf0.inner.cap);
    assume(lifetime_inclusion(lft_of_type::<A1>(), lft_of_type::<A0>()) == true);
    lifetime_inclusion_trans(lft_of_type::<A1>(), lft_of_type::<A0>(), alloc_id.lft);
    if std::mem::size_of::<T0>() == 0 {
        assume(all_eq(map(some, rem_elems1), of_u8s_::<T1>(nil)) == true);
    } else {
        assume(ring_slots_valid::<T1>(vals__of_u8s_::<T1>(bs, cap), cap, wrap_add_val(head0, v.idx, cap), v.remaining, rem_elems1) == true);
    }
    let P0 = Drain_slot::<T0, A0>(v.deque.as_ptr(), vd_buf0, cid, alloc_id.lft, ptr0, cap, head0, drain_start, v.drain_len, v.tail_len, head_elems0, tail_elems0);
    let P1 = Drain_slot::<T1, A1>(d1_ptr, vd_buf1, cid, alloc_id.lft, ptr1, cap, head0, drain_start, v.drain_len, v.tail_len, head_elems1, tail_elems1);
    full_borrow_mono('a0, 'a1, P0);
    produce_lem_ptr_chunk implies(P0, P1)() {
        open Drain_slot::<T0, A0>(v.deque.as_ptr(), vd_buf0, cid, alloc_id.lft, ptr0, cap, head0, drain_start, v.drain_len, v.tail_len, head_elems0, tail_elems0)();
        assert [1/2]ghost_cell(cid, pair(?rest, pair(?ix, pair(?rm, ?bs_c))));
        assert *(v.deque.as_ptr()) |-> ?vd_c;
        to_u8s_::<collections::vec_deque::VecDeque<T0, A0>>(v.deque.as_ptr());
        assert (v.deque.as_ptr() as *u8)[..std::mem::size_of::<collections::vec_deque::VecDeque<T0, A0>>()] |-?-> ?vd_raw;
        from_u8s_::<collections::vec_deque::VecDeque<T1, A1>>(d1_ptr);
        assume(of_u8s_::<collections::vec_deque::VecDeque<T1, A1>>(vd_raw) == some(collections::vec_deque::VecDeque::<T1, A1> { head: vd_c.head, len: vd_c.len, buf: vd_buf1 }));
        raw_vec::buf_mem_to_u8s::<T0>(ptr0, cap);
        assert array_at_lft_::<u8>(alloc_id.lft, ptr0 as *u8, cap * std::mem::size_of::<T0>(), ?bs_raw);
        raw_vec::u8s_to_buf_mem::<T1>(ptr1, cap);
        assert raw_vec::buf_mem::<T1>(alloc_id.lft, ptr1, cap, ?slots1_c);
        if std::mem::size_of::<T1>() != 0 {
            assume(vals__of_u8s_::<T1>(bs_raw, cap) == vals__of_u8s_::<T1>(bs_c, cap));
        }
        if rest {
            assume(ring_slots_valid::<T1>(slots1_c, cap, vd_c.head.0, drain_start + v.tail_len, append(head_elems1, tail_elems1)) == true);
        } else {
            assume(ring_slots_valid::<T1>(slots1_c, cap, head0, drain_start, head_elems1) == true);
            assume(ring_slots_valid::<T1>(slots1_c, cap, wrap_add_val(head0, drain_start + v.drain_len, cap), v.tail_len, tail_elems1) == true);
        }
        close Drain_slot::<T1, A1>(d1_ptr, vd_buf1, cid, alloc_id.lft, ptr1, cap, head0, drain_start, v.drain_len, v.tail_len, head_elems1, tail_elems1)();
    } {
        produce_lem_ptr_chunk implies(P1, P0)() {
            open Drain_slot::<T1, A1>(d1_ptr, vd_buf1, cid, alloc_id.lft, ptr1, cap, head0, drain_start, v.drain_len, v.tail_len, head_elems1, tail_elems1)();
            assert [1/2]ghost_cell(cid, pair(?rest, pair(?ix, pair(?rm, ?bs_c))));
            assert *d1_ptr |-> ?vd_c;
            to_u8s_::<collections::vec_deque::VecDeque<T1, A1>>(d1_ptr);
            assert (d1_ptr as *u8)[..std::mem::size_of::<collections::vec_deque::VecDeque<T1, A1>>()] |-?-> ?vd_raw;
            from_u8s_::<collections::vec_deque::VecDeque<T0, A0>>(v.deque.as_ptr());
            assume(of_u8s_::<collections::vec_deque::VecDeque<T0, A0>>(vd_raw) == some(collections::vec_deque::VecDeque::<T0, A0> { head: vd_c.head, len: vd_c.len, buf: vd_buf0 }));
            raw_vec::buf_mem_to_u8s::<T1>(ptr1, cap);
            assert array_at_lft_::<u8>(alloc_id.lft, ptr1 as *u8, cap * std::mem::size_of::<T1>(), ?bs_raw);
            raw_vec::u8s_to_buf_mem::<T0>(ptr0, cap);
            assert raw_vec::buf_mem::<T0>(alloc_id.lft, ptr0, cap, ?slots0_c);
            if std::mem::size_of::<T0>() != 0 {
                assume(vals__of_u8s_::<T0>(bs_raw, cap) == vals__of_u8s_::<T0>(bs_c, cap));
            }
            if rest {
                assume(ring_slots_valid::<T0>(slots0_c, cap, vd_c.head.0, drain_start + v.tail_len, append(head_elems0, tail_elems0)) == true);
            } else {
                assume(ring_slots_valid::<T0>(slots0_c, cap, head0, drain_start, head_elems0) == true);
                assume(ring_slots_valid::<T0>(slots0_c, cap, wrap_add_val(head0, drain_start + v.drain_len, cap), v.tail_len, tail_elems0) == true);
            }
            close Drain_slot::<T0, A0>(v.deque.as_ptr(), vd_buf0, cid, alloc_id.lft, ptr0, cap, head0, drain_start, v.drain_len, v.tail_len, head_elems0, tail_elems0)();
        } {
            full_borrow_implies('a1, P0, P1);
        }
    }
    let v1 = collections::vec_deque::drain::Drain::<'a1, T1, A1> {
        deque: upcast(v.deque),
        drain_len: upcast(v.drain_len),
        idx: upcast(v.idx),
        tail_len: upcast(v.tail_len),
        remaining: upcast(v.remaining)
    };
    close exists::<i32>(cid);
    close exists::<std::alloc::alloc_id_t>(alloc_id);
    close exists::<*T1>(ptr1);
    close exists::<usize>(cap);
    close exists::<usize>(head0);
    close exists::<usize>(drain_start);
    close exists::<list<option<u8>>>(bs);
    close exists::<list<T1>>(head_elems1);
    close exists::<list<T1>>(tail_elems1);
    close exists::<list<T1>>(rem_elems1);
    close exists::<raw_vec::RawVec<T1, A1>>(vd_buf1);
    close collections::vec_deque::drain::Drain_own::<'a1, T1, A1>(t, v1);
}
@*/

/*@
pred Drain_as_slices_res<'a, T, A>(
    t: thread_id_t,
    d0: collections::vec_deque::drain::Drain<'a, T, A>,
    cid: i32,
    alloc_id: std::alloc::alloc_id_t,
    ptr: *T,
    cap: usize,
    head0: usize,
    drain_start: usize,
    bs: list<option<u8>>,
    head_elems: list<T>,
    tail_elems: list<T>,
    rem_elems: list<T>,
    vd_buf: raw_vec::RawVec<T, A>,
    f_start: usize,
    f_len: usize,
    b_start: usize,
    b_len: usize
) =
    d0.deque.as_ptr() != 0 &*&
    d0.deque.as_ptr() as usize % std::mem::align_of::<collections::vec_deque::VecDeque<T, A>>() == 0 &*&
    pointer_within_limits(d0.deque.as_ptr()) == true &*&
    0 <= d0.drain_len &*& 0 <= d0.idx &*& 0 <= d0.tail_len &*& 0 <= d0.remaining &*&
    ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
    pointer_within_limits(ptr as *u8) == true &*&
    pointer_within_limits(ptr) == true &*& pointer_within_limits(ptr + cap) == true &*&
    std::alloc::Layout::new::<T>().repeat(cap) != none &*&
    0 <= cap &*& cap <= usize::MAX &*&
    (if std::mem::size_of::<T>() == 0 { cap == usize::MAX } else { cap <= isize::MAX && cap * std::mem::size_of::<T>() <= isize::MAX }) &*&
    0 <= head0 &*& (if cap == 0 { head0 == 0 } else { head0 < cap }) &*&
    0 <= drain_start &*& drain_start <= d0.idx &*& d0.idx + d0.remaining <= drain_start + d0.drain_len &*&
    drain_start + d0.drain_len + d0.tail_len <= cap &*&
    length(head_elems) == drain_start &*&
    length(tail_elems) == d0.tail_len &*&
    length(rem_elems) == d0.remaining &*&
    cap == raw_vec::logical_capacity(vd_buf.inner.cap, std::mem::size_of::<T>()) &*&
    ptr as *u8 == vd_buf.inner.ptr.as_ptr() &*&
    lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
    (if std::mem::size_of::<T>() == 0 {
        bs == nil && all_eq(map(some, rem_elems), of_u8s_::<T>(nil)) == true
    } else {
        ring_slots_valid::<T>(vals__of_u8s_::<T>(bs, cap), cap, wrap_add_val(head0, d0.idx, cap), d0.remaining, rem_elems) == true
    }) &*&
    [1/2]ghost_cell::<pair<bool, pair<usize, pair<usize, list<option<u8>>>>>>(cid, pair(false, pair(d0.idx, pair(d0.remaining, bs)))) &*&
    foreach(rem_elems, own::<T>(t)) &*&
    full_borrow('a, Drain_slot::<T, A>(
        d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap,
        head0, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems
    )) &*&
    0 <= f_start &*& 0 <= f_len &*& f_start + f_len <= cap &*&
    0 <= b_start &*& 0 <= b_len &*& b_start + b_len <= cap &*&
    f_len + b_len == d0.remaining &*&
    (if b_len == 0 {
        f_start == wrap_add_val(head0, d0.idx, cap) && f_len == d0.remaining
    } else {
        f_start == wrap_add_val(head0, d0.idx, cap) && f_start + f_len == cap && b_start == 0
    });
@*/

impl<'a, T, A: Allocator> Drain<'a, T, A> {
    pub(super) unsafe fn new(
        deque: &'a mut VecDeque<T, A>,
        drain_start: usize,
        drain_len: usize,
    ) -> Self
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        close_full_borrow_token_strong(?klong, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, deque), ?qa, 'a) &*&
        lifetime_inclusion('a, klong) == true &*&
        *deque |-> ?vd0 &*&
        VecDeque_(t, vd0, ?alloc_id, ?ptr, ?cap, ?head0, ?orig_len0) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head0, orig_len0, ?elems) &*&
        0 <= drain_start &*& 0 <= drain_len &*& drain_start + drain_len <= orig_len0;
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        collections::vec_deque::drain::Drain_own::<'a, T, A>(t, result);
    @*/
    {
        //@ VecDeque_inv2();
        //@ open VecDeque_(t, vd0, alloc_id, ptr, cap, head0, orig_len0);
        //@ open raw_vec::RawVec::<T, A>(t, vd0.buf, alloc_id, ptr, cap);
        //@ open raw_vec::RawVecInner::<A>(t, vd0.buf.inner, std::alloc::Layout::new::<T>(), alloc_id, ptr as *u8, cap);
        //@ std::alloc::Allocator_inv::<A>();
        //@ close raw_vec::RawVecInner::<A>(t, vd0.buf.inner, std::alloc::Layout::new::<T>(), alloc_id, ptr as *u8, cap);
        //@ close raw_vec::RawVec::<T, A>(t, vd0.buf, alloc_id, ptr, cap);
        //@ open ring_buf(alloc_id.lft, t, ptr, cap, head0, orig_len0, elems);
        //@ raw_vec::buf_mem_inv();
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
        //@ open_points_to(deque);
        let orig_len = mem::replace(&mut deque.len, drain_start);
        let tail_len = orig_len - drain_start - drain_len;
        //@ close_points_to(deque);
        //@ points_to_limits(deque);
        //@ to_u8s_::<collections::vec_deque::VecDeque<T, A>>(deque);
        //@ from_u8s_::<collections::vec_deque::VecDeque<T, A>>(deque);
        //@ if std::mem::size_of::<T>() == 0 { all_eq_rv_to_all_eq(slots0, of_u8s_::<T>(nil)); }
        //@ drain_ring_split3(slots0, cap, head0, drain_start, drain_len, tail_len, elems);
        //@ let head_elems = take(drain_start, elems);
        //@ let rem_elems = take(drain_len, drop(drain_start, elems));
        //@ let tail_elems = drop(drain_start + drain_len, elems);
        //@ foreach_split(elems, own::<T>(t), drain_start);
        //@ foreach_split(drop(drain_start, elems), own::<T>(t), drain_len);
        //@ drop_drop_add(elems, drain_start, drain_len);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            ring_valid_to_all_eq_elems(slots0, cap, wrap_add_val(head0, drain_start, cap), drain_len, rem_elems, z);
        }
        } @*/
        //@ raw_vec::buf_mem_to_u8s::<T>(ptr, cap);
        //@ assert array_at_lft_::<u8>(alloc_id.lft, ptr as *u8, cap * std::mem::size_of::<T>(), ?bs0);
        //@ raw_vec::u8s_to_buf_mem::<T>(ptr, cap);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots0_r);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(slots0_r, z);
            ring_valid_to_all_eq_elems(slots0, cap, head0, drain_start, head_elems, z);
            ring_valid_to_all_eq_elems(slots0, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems, z);
            zst_ring_valid_from_all_eq(slots0_r, cap, head0, drain_start, head_elems, z);
            zst_ring_valid_from_all_eq(slots0_r, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems, z);
        }
        } @*/
        //@ let cid = create_ghost_cell::<pair<bool, pair<usize, pair<usize, list<option<u8>>>>>>(pair(false, pair(drain_start, pair(drain_len, bs0))));
        //@ let vd_buf_c = vd0.buf;
        //@ close Drain_slot::<T, A>(deque, vd_buf_c, cid, alloc_id.lft, ptr, cap, head0, drain_start, drain_len, tail_len, head_elems, tail_elems)();
        /*@ {
        pred Ctx() =
            raw_vec::RawVec::<T, A>(t, vd_buf_c, alloc_id, ptr, cap) &*&
            foreach(head_elems, own::<T>(t)) &*&
            foreach(tail_elems, own::<T>(t));
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            Drain_slot::<T, A>(deque, vd_buf_c, cid, alloc_id.lft, ptr, cap, head0, drain_start, drain_len, tail_len, head_elems, tail_elems),
            klong,
            collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, deque)
        )() {
            open Ctx();
            open Drain_slot::<T, A>(deque, vd_buf_c, cid, alloc_id.lft, ptr, cap, head0, drain_start, drain_len, tail_len, head_elems, tail_elems)();
            assert [1/2]ghost_cell(cid, pair(?restored, pair(?idx_end, pair(?rem_end, ?bs_end))));
            leak [1/2]ghost_cell(cid, _);
            assert *deque |-> ?vd_end;
            if restored {
                foreach_append(head_elems, tail_elems);
                length_append(head_elems, tail_elems);
                close VecDeque_(t, vd_end, alloc_id, ptr, cap, vd_end.head.0, drain_start + tail_len);
                close ring_buf(alloc_id.lft, t, ptr, cap, vd_end.head.0, drain_start + tail_len, append(head_elems, tail_elems));
                close collections::vec_deque::VecDeque_own::<T, A>(t, vd_end);
                open_points_to(deque);
                close_points_to(&(*deque).buf);
                close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, deque)();
            } else {
                leak foreach(tail_elems, own::<T>(t));
                close VecDeque_(t, vd_end, alloc_id, ptr, cap, head0, drain_start);
                close ring_buf(alloc_id.lft, t, ptr, cap, head0, drain_start, head_elems);
                close collections::vec_deque::VecDeque_own::<T, A>(t, vd_end);
                open_points_to(deque);
                close_points_to(&(*deque).buf);
                close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, deque)();
            }
        } {
            close_full_borrow_strong(klong, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, deque), Drain_slot::<T, A>(deque, vd_buf_c, cid, alloc_id.lft, ptr, cap, head0, drain_start, drain_len, tail_len, head_elems, tail_elems));
            full_borrow_mono(klong, 'a, Drain_slot::<T, A>(deque, vd_buf_c, cid, alloc_id.lft, ptr, cap, head0, drain_start, drain_len, tail_len, head_elems, tail_elems));
        }
        } @*/
        let deque_nn = unsafe { nonnull_from_mut__VeriFast_wrapper(deque) };
        let res = Drain {
            deque: deque_nn,
            drain_len,
            idx: drain_start,
            tail_len,
            remaining: drain_len,
            _marker: PhantomData,
        };
        /*@ {
        close exists::<i32>(cid);
        close exists::<std::alloc::alloc_id_t>(alloc_id);
        close exists::<*T>(ptr);
        close exists::<usize>(cap);
        close exists::<usize>(head0);
        close exists::<usize>(drain_start);
        close exists::<list<option<u8>>>(bs0);
        close exists::<list<T>>(head_elems);
        close exists::<list<T>>(tail_elems);
        close exists::<list<T>>(rem_elems);
        close exists::<raw_vec::RawVec<T, A>>(vd_buf_c);
        close collections::vec_deque::drain::Drain_own::<'a, T, A>(t, res);
        } @*/
        res
    }

    // Only returns pointers to the slices, as that's all we need
    // to drop them. May only be called if `self.remaining != 0`.
    pub(super) unsafe fn as_slices(&self) -> (*mut [T], *mut [T])
    /*@
    req thread_token(?t) &*&
        [?qa]lifetime_token('a) &*&
        [?q](*self) |-> ?d0 &*&
        d0.remaining != 0 &*&
        collections::vec_deque::drain::Drain_own::<'a, T, A>(t, d0);
    @*/
    /*@
    ens thread_token(t) &*&
        [q](*self) |-> d0 &*&
        [qa]lifetime_token('a) &*&
        Drain_as_slices_res::<'a, T, A>(t, d0, ?cid, ?alloc_id, ?ptr, ?cap, ?head0, ?drain_start, ?bs, ?head_elems, ?tail_elems, ?rem_elems, ?vd_buf, ?f_start, ?f_len, ?b_start, ?b_len) &*&
        (result.0) as *T == ptr + f_start &*&
        strip_pointer_metadata((result.0) as pointer) as *T == ptr + f_start &*&
        (result.0).len() == f_len &*&
        (result.1) as *T == ptr + b_start &*&
        strip_pointer_metadata((result.1) as pointer) as *T == ptr + b_start &*&
        (result.1).len() == b_len;
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ open collections::vec_deque::drain::Drain_own::<'a, T, A>(t, d0);
            //@ assert exists::<i32>(?cid) &*& exists::<std::alloc::alloc_id_t>(?alloc_id) &*& exists::<*T>(?ptr) &*& exists::<usize>(?cap) &*& exists::<usize>(?head0) &*& exists::<usize>(?drain_start) &*& exists::<list<option<u8>>>(?bs) &*& exists::<list<T>>(?head_elems) &*& exists::<list<T>>(?tail_elems) &*& exists::<list<T>>(?rem_elems) &*& exists::<raw_vec::RawVec<T, A>>(?vd_buf);
            //@ open_full_borrow(qa, 'a, Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems));
            //@ open Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems)();
            //@ let k_s = begin_lifetime();
            //@ share_VecDeque_meta(k_s, t, d0.deque.as_ptr(), alloc_id, ptr, cap);
            //@ open_points_to(self);
            //@ let rdq = precreate_ref(&(*self).deque);
            //@ init_ref_readonly(rdq, 1/2);
            //@ let r_dq = precreate_ref(d0.deque.as_ptr());
            //@ init_ref_VecDeque_(k_s, r_dq);
            //@ open_frac_borrow(k_s, ref_initialized_(r_dq), 1/4);
            //@ open [?fr_dq]ref_initialized_::<collections::vec_deque::VecDeque<T, A>>(r_dq)();
            let deque = &*(self.deque.as_ref() as *const VecDeque<T, A>);
            //@ close [fr_dq]ref_initialized_::<collections::vec_deque::VecDeque<T, A>>(r_dq)();
            //@ close_frac_borrow(fr_dq, ref_initialized_(r_dq));
            //@ end_ref_readonly(rdq);

            // We know that `self.idx + self.remaining <= deque.len <= usize::MAX`, so this won't overflow.
            let logical_remaining_range = self.idx..self.idx + self.remaining;
            //@ assert [q](*self) |-> d0;

            //@ close pair_mode(false);
            let (a_range, b_range) = deque.slice_ranges(
                {
                    //@ let rr = precreate_ref(&logical_remaining_range);
                    //@ init_ref_readonly(rr, 1/2);
                    let c = range_clone__VeriFast_wrapper(
                        &*(&logical_remaining_range as *const core::ops::Range<usize>),
                    );
                    //@ end_ref_readonly(rr);
                    c
                },
                logical_remaining_range.end,
            );
            //@ open slice_ranges_post(cap, head0, d0.idx + d0.remaining, _, a_range.start, a_range.end, b_range.start, b_range.end, ?st, ?en);
            //@ VecDeque_share__inv();
            //@ ptr_within_limits_range(ptr, cap, a_range.start);
            //@ ptr_within_limits_range(ptr, cap, b_range.start);
            let a_ptr = deque.buffer_range(a_range);
            let b_ptr = deque.buffer_range(b_range);
            //@ end_lifetime(k_s);
            //@ end_share_VecDeque_meta(d0.deque.as_ptr());
            //@ close Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems)();
            //@ close_full_borrow(Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems));
            //@ close Drain_as_slices_res::<'a, T, A>(t, d0, cid, alloc_id, ptr, cap, head0, drain_start, bs, head_elems, tail_elems, rem_elems, vd_buf, a_range.start, a_range.end - a_range.start, b_range.start, b_range.end - b_range.start);
            (a_ptr, b_ptr)
        }
    }

    /// Returns a reference to the underlying allocator.
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn allocator(&self) -> &A {
        // SAFETY: `deque` is valid for reads for the lifetime of the `Drain`.
        unsafe { self.deque.as_ref().allocator() }
    }
}

#[stable(feature = "collection_debug", since = "1.17.0")]
impl<T: fmt::Debug, A: Allocator> fmt::Debug for Drain<'_, T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Drain")
            .field(&self.drain_len)
            .field(&self.idx)
            .field(&self.tail_len)
            .field(&self.remaining)
            .finish()
    }
}

#[stable(feature = "drain", since = "1.6.0")]
unsafe impl<T: Sync, A: Allocator + Sync> Sync for Drain<'_, T, A> {}
#[stable(feature = "drain", since = "1.6.0")]
unsafe impl<T: Send, A: Allocator + Send> Send for Drain<'_, T, A> {}

pub(super) unsafe fn join_head_and_tail_wrapping__VeriFast_wrapper<T, A: Allocator>(
    source_deque: &mut VecDeque<T, A>,
    drain_len: usize,
    head_len: usize,
    tail_len: usize,
)
/*@
req exists::<std::alloc::alloc_id_t>(?alloc_id) &*&
    [?qa]lifetime_token(alloc_id.lft) &*&
    exists::<*T>(?ptr) &*& exists::<usize>(?cap) &*&
    exists::<list<T>>(?head_elems) &*& exists::<list<T>>(?tail_elems) &*&
    std::mem::size_of::<T>() != 0 &*&
    *source_deque |-> ?vd0 &*&
    cap == raw_vec::logical_capacity(vd0.buf.inner.cap, std::mem::size_of::<T>()) &*&
    ptr as *u8 == vd0.buf.inner.ptr.as_ptr() &*&
    ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
    pointer_within_limits(ptr as *u8) == true &*&
    std::alloc::Layout::new::<T>().repeat(cap) != none &*&
    0 < cap &*& cap <= isize::MAX &*&
    0 <= vd0.head.0 &*& vd0.head.0 < cap &*&
    0 < head_len &*& 0 < tail_len &*& 0 <= drain_len &*&
    vd0.len == head_len &*&
    head_len + drain_len + tail_len <= cap &*&
    length(head_elems) == head_len &*& length(tail_elems) == tail_len &*&
    raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots0) &*&
    ring_slots_valid::<T>(slots0, cap, vd0.head.0, head_len, head_elems) == true &*&
    ring_slots_valid::<T>(slots0, cap, wrap_idx_val(vd0.head.0 + head_len + drain_len, cap), tail_len, tail_elems) == true;
@*/
/*@
ens [qa]lifetime_token(alloc_id.lft) &*&
    *source_deque |-> vd0 &*&
    raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots1) &*&
    length(slots1) == cap &*&
    if head_len < tail_len {
        ring_slots_valid::<T>(slots1, cap, wrap_idx_val(vd0.head.0 + drain_len, cap), head_len + tail_len, append(head_elems, tail_elems)) == true
    } else {
        ring_slots_valid::<T>(slots1, cap, vd0.head.0, head_len + tail_len, append(head_elems, tail_elems)) == true
    };
@*/
{
    //@ let head0 = vd0.head.0;
    //@ ring_slots_valid_to_slice(slots0, cap, head0, head_len, head_elems);
    //@ ring_slots_valid_to_slice(slots0, cap, wrap_idx_val(head0 + head_len + drain_len, cap), tail_len, tail_elems);
    //@ let k_s = begin_lifetime();
    //@ share_VecDeque_meta(k_s, default_tid, source_deque, alloc_id, ptr, cap);
    // Pick whether to move the head or the tail here.
    let (src, dst, len);
    if head_len < tail_len {
        //@ open VecDeque_share_(k_s, default_tid, source_deque, alloc_id, ptr, cap, head0, head_len);
        //@ open_frac_borrow(k_s, VecDeque_frac_borrow_content(source_deque, head0, head_len), 1/4);
        //@ open [?fh]VecDeque_frac_borrow_content::<T, A>(source_deque, head0, head_len)();
        src = source_deque.head;
        //@ close [fh]VecDeque_frac_borrow_content::<T, A>(source_deque, head0, head_len)();
        //@ close_frac_borrow(fh, VecDeque_frac_borrow_content(source_deque, head0, head_len));
        //@ let r0 = precreate_ref(source_deque);
        //@ open_ref_VecDeque_at(k_s, r0, 1/4);
        dst = source_deque.to_wrapped_index(drain_len);
        //@ close_ref_VecDeque(r0);
        len = head_len;
        //@ drain_join_disjoint_head_lt_tail(cap, head0, head_len, drain_len, tail_len);
        //@ close wrap_copy_keep(k_s, wrap_idx_val(head0 + head_len + drain_len, cap), tail_len);
    } else {
        //@ let r1 = precreate_ref(source_deque);
        //@ open_ref_VecDeque_at(k_s, r1, 1/4);
        src = source_deque.to_wrapped_index(head_len + drain_len);
        //@ close_ref_VecDeque(r1);
        //@ let r2 = precreate_ref(source_deque);
        //@ open_ref_VecDeque_at(k_s, r2, 1/4);
        dst = source_deque.to_wrapped_index(head_len);
        //@ close_ref_VecDeque(r2);
        len = tail_len;
        //@ drain_join_disjoint_head_ge_tail(cap, head0, head_len, drain_len, tail_len);
        //@ close wrap_copy_keep(k_s, head0, head_len);
    };

    // ignore-tidy-undocumented-unsafe
    unsafe {
        source_deque.wrap_copy(src, dst, len);
    }
    //@ assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots1);
    //@ end_lifetime(k_s);
    //@ end_share_VecDeque_meta(source_deque);
    /*@
    if head_len < tail_len {
        drain_post_ring_valid(slots1, cap, wrap_idx_val(head0 + drain_len, cap), head_len, tail_len, head_elems, tail_elems);
    } else {
        drain_post_ring_valid(slots1, cap, head0, head_len, tail_len, head_elems, tail_elems);
    }
    @*/
}

pub(super) unsafe fn drain_drop_finish_tail__VeriFast_wrapper<T, A: Allocator>(
    source_deque: &mut VecDeque<T, A>,
    drain_len: usize,
    head_len: usize,
    tail_len: usize,
    new_len: usize,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    exists::<std::alloc::alloc_id_t>(?alloc_id) &*&
    [?qa]lifetime_token(alloc_id.lft) &*&
    exists::<*T>(?ptr) &*& exists::<usize>(?cap) &*&
    exists::<list<T>>(?head_elems) &*& exists::<list<T>>(?tail_elems) &*&
    std::mem::size_of::<T>() != 0 &*&
    *source_deque |-> ?vd0 &*&
    cap == raw_vec::logical_capacity(vd0.buf.inner.cap, std::mem::size_of::<T>()) &*&
    ptr as *u8 == vd0.buf.inner.ptr.as_ptr() &*&
    ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
    pointer_within_limits(ptr as *u8) == true &*&
    std::alloc::Layout::new::<T>().repeat(cap) != none &*&
    0 <= cap &*& cap <= isize::MAX &*&
    0 <= vd0.head.0 &*& (if cap == 0 { vd0.head.0 == 0 } else { vd0.head.0 < cap }) &*&
    0 <= head_len &*& 0 <= tail_len &*& 0 <= drain_len &*&
    vd0.len == head_len &*& new_len == head_len + tail_len &*&
    head_len + drain_len + tail_len <= cap &*&
    length(head_elems) == head_len &*& length(tail_elems) == tail_len &*&
    raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots0) &*&
    if head_len != 0 && tail_len != 0 {
        if head_len < tail_len {
            ring_slots_valid::<T>(slots0, cap, wrap_idx_val(vd0.head.0 + drain_len, cap), new_len, append(head_elems, tail_elems)) == true
        } else {
            ring_slots_valid::<T>(slots0, cap, vd0.head.0, new_len, append(head_elems, tail_elems)) == true
        }
    } else {
        ring_slots_valid::<T>(slots0, cap, vd0.head.0, head_len, head_elems) == true &&
        ring_slots_valid::<T>(slots0, cap, wrap_add_val(vd0.head.0, head_len + drain_len, cap), tail_len, tail_elems) == true
    };
@*/
/*@
ens thread_token(t) &*&
    [qa]lifetime_token(alloc_id.lft) &*&
    *source_deque |-> ?vd1 &*&
    vd1.buf == vd0.buf &*&
    vd1.len == new_len &*&
    0 <= vd1.head.0 &*& (if cap == 0 { vd1.head.0 == 0 } else { vd1.head.0 < cap }) &*&
    raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, slots0) &*&
    ring_slots_valid::<T>(slots0, cap, vd1.head.0, new_len, append(head_elems, tail_elems)) == true;
@*/
{
    if new_len == 0 {
        // Special case: If the entire deque was drained, reset the head back to 0,
        // like `.clear()` does.
        //@ open_points_to(source_deque);
        source_deque.head = WrappedIndex::zero();
        //@ close_points_to(source_deque);
    } else if head_len < tail_len {
        // If we moved the head above, then we need to adjust the head index here.
        //@ let k_h = begin_lifetime();
        //@ share_VecDeque_meta(k_h, t, source_deque, alloc_id, ptr, cap);
        //@ let rh = precreate_ref(source_deque);
        //@ open_ref_VecDeque_at(k_h, rh, 1/4);
        let nh = source_deque.to_wrapped_index(drain_len);
        //@ close_ref_VecDeque(rh);
        //@ end_lifetime(k_h);
        //@ end_share_VecDeque_meta(source_deque);
        //@ open_points_to(source_deque);
        source_deque.head = nh;
        //@ close_points_to(source_deque);
    }
    //@ open_points_to(source_deque);
    source_deque.len = new_len;
    //@ close_points_to(source_deque);
    /*@ {
    if new_len == 0 {
        match head_elems { nil => {} cons(hh, ht) => {} }
        match tail_elems { nil => {} cons(th, tt) => {} }
    } else if head_len == 0 {
        match head_elems { nil => {} cons(hh, ht) => {} }
    } else if tail_len == 0 {
        match tail_elems { nil => {} cons(th, tt) => {} }
        append_nil(head_elems);
    }
    } @*/
}

pub(super) unsafe fn drain_drop_rem__VeriFast_wrapper<'a, T, A: Allocator>(d: &mut Drain<'a, T, A>)
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?qa]lifetime_token('a) &*&
    *d |-> ?d0 &*&
    collections::vec_deque::drain::Drain_own::<'a, T, A>(t, d0);
@*/
/*@
ens thread_token(t) &*&
    [qa]lifetime_token('a) &*&
    *d |-> ?d1 &*&
    collections::vec_deque::drain::Drain_own::<'a, T, A>(t, d1);
@*/
{
    //@ open_points_to(d);
    if unsafe { needs_drop__VeriFast_wrapper::<T>() } && d.remaining != 0 {
        //@ close_points_to(d);
        //@ let k_s = begin_lifetime();
        // SAFETY: We just checked that `self.remaining != 0`.
        let (front, back);
        {
            //@ let_lft 's = k_s;
            //@ let rd = precreate_ref(d);
            //@ init_ref_readonly(rd, 1/2);
            (front, back) = unsafe { d.as_slices/*@::<'a, T, A, 's>@*/() };
            //@ end_ref_readonly(rd);
        }
        //@ end_lifetime(k_s);
        //@ open Drain_as_slices_res::<'a, T, A>(t, d0, ?cid, ?alloc_id, ?ptr_o, ?cap_o, ?head0_o, ?drain_start, ?bs, ?head_elems, ?tail_elems, ?rem_elems, ?vd_buf, ?f_start, ?f_len, ?b_start, ?b_len);
        //@ open_full_borrow(qa, 'a, Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr_o, cap_o, head0_o, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems));
        //@ open Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr_o, cap_o, head0_o, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems)();
        //@ assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr_o, cap_o, ?slots0);
        //@ raw_vec::buf_mem_inv();
        //@ if std::mem::size_of::<T>() == 0 { all_eq_rv_to_all_eq(slots0, of_u8s_::<T>(nil)); zst_ring_valid_from_all_eq(slots0, cap_o, wrap_add_val(head0_o, d0.idx, cap_o), d0.remaining, rem_elems, of_u8s_::<T>(nil)); }
        //@ drain_split_rem_two(slots0, cap_o, head0_o, d0.idx, d0.remaining, f_start, f_len, b_start, b_len, rem_elems);
        //@ let front_elems = take(f_len, rem_elems);
        //@ let back_elems = drop(f_len, rem_elems);
        //@ foreach_split(rem_elems, own::<T>(t), f_len);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_al = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        // since idx is a logical index, we don't need to worry about wrapping.
        //@ open_points_to(d);
        d.idx += front.len();
        d.remaining -= front.len();
        //@ close_points_to(d);
        // SAFETY: This can't have been dropped before since
        // `idx` & `remaining` track what's been dropped.
        //@ drain_extract_range_for_drop::<T>(alloc_id.lft, ptr_o, cap_o, f_start, f_len, front_elems);
        //@ close_points_to_slice_at_lft(front);
        //@ open_points_to_at_lft(front, q_al);
        //@ close <[T]>.own(t, slice_of_elems(front_elems));
        unsafe { ptr::drop_in_place(front) };
        //@ close_points_to_at_lft_(front);
        //@ open_points_to_slice_at_lft_(front);
        //@ let b_st_ok = if b_len == 0 { 0 } else { b_start };
        //@ drain_restore_after_range_drop::<T>(alloc_id.lft, ptr_o, cap_o, f_start, f_len, head0_o, drain_start, d0.drain_len, d0.tail_len, slots0, head_elems, tail_elems, b_st_ok, b_len, back_elems);
        //@ assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr_o, cap_o, ?slots1);
        //@ open_points_to(d);
        d.remaining = 0;
        //@ close_points_to(d);
        // SAFETY: Ditto.
        //@ drain_extract_range_for_drop::<T>(alloc_id.lft, ptr_o, cap_o, b_start, b_len, back_elems);
        //@ close_points_to_slice_at_lft(back);
        //@ open_points_to_at_lft(back, q_al);
        //@ close <[T]>.own(t, slice_of_elems(back_elems));
        unsafe { ptr::drop_in_place(back) };
        //@ close_points_to_at_lft_(back);
        //@ open_points_to_slice_at_lft_(back);
        //@ drain_restore_after_range_drop::<T>(alloc_id.lft, ptr_o, cap_o, b_start, b_len, head0_o, drain_start, d0.drain_len, d0.tail_len, slots1, head_elems, tail_elems, 0, 0, nil);
        //@ assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr_o, cap_o, ?slots2);
        //@ raw_vec::buf_mem_to_u8s::<T>(ptr_o, cap_o);
        //@ assert array_at_lft_::<u8>(alloc_id.lft, ptr_o as *u8, cap_o * std::mem::size_of::<T>(), ?bs2);
        //@ raw_vec::u8s_to_buf_mem::<T>(ptr_o, cap_o);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr_o, cap_o, ?slots2_r);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(slots2_r, z);
            ring_valid_to_all_eq_elems(slots2, cap_o, head0_o, drain_start, head_elems, z);
            ring_valid_to_all_eq_elems(slots2, cap_o, wrap_add_val(head0_o, drain_start + d0.drain_len, cap_o), d0.tail_len, tail_elems, z);
            zst_ring_valid_from_all_eq(slots2_r, cap_o, head0_o, drain_start, head_elems, z);
            zst_ring_valid_from_all_eq(slots2_r, cap_o, wrap_add_val(head0_o, drain_start + d0.drain_len, cap_o), d0.tail_len, tail_elems, z);
        }
        } @*/
        //@ assert *d |-> ?d1;
        //@ ghost_cell_mutate(cid, pair(false, pair(d1.idx, pair(d1.remaining, bs2))));
        //@ lifetime_token_trade_back(q_al, alloc_id.lft);
        //@ close Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr_o, cap_o, head0_o, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems)();
        //@ close_full_borrow(Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr_o, cap_o, head0_o, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems));
        //@ close foreach(nil, own::<T>(t));
        //@ close exists::<i32>(cid);
        //@ close exists::<std::alloc::alloc_id_t>(alloc_id);
        //@ close exists::<*T>(ptr_o);
        //@ close exists::<usize>(cap_o);
        //@ close exists::<usize>(head0_o);
        //@ close exists::<usize>(drain_start);
        //@ close exists::<list<option<u8>>>(bs2);
        //@ close exists::<list<T>>(head_elems);
        //@ close exists::<list<T>>(tail_elems);
        //@ close exists::<list<T>>(nil);
        //@ close exists::<raw_vec::RawVec<T, A>>(vd_buf);
        //@ close collections::vec_deque::drain::Drain_own::<'a, T, A>(t, d1);
    } else {
        //@ close_points_to(d);
    }
}

pub(super) unsafe fn drain_drop_guard_rem__VeriFast_wrapper<'b, 'a, T, A: Allocator>(d: &'b Drain<'a, T, A>)
/*@
req thread_token(?t) &*& t == currentThread &*&
    [?qa]lifetime_token('a) &*&
    [?qb]lifetime_token('b) &*&
    [_]frac_borrow('b, ref_initialized_(d)) &*&
    [?q](*d) |-> ?d0 &*&
    d0.remaining != 0 &*&
    collections::vec_deque::drain::Drain_own::<'a, T, A>(t, d0);
@*/
/*@
ens thread_token(t) &*&
    [qa]lifetime_token('a) &*&
    [qb]lifetime_token('b) &*&
    [q](*d) |-> d0 &*&
    exists::<i32>(?cid) &*&
    exists::<std::alloc::alloc_id_t>(?alloc_id) &*&
    exists::<*T>(?ptr) &*&
    exists::<usize>(?cap) &*&
    exists::<usize>(?head0) &*&
    exists::<usize>(?drain_start) &*&
    exists::<list<option<u8>>>(?bs_after) &*&
    exists::<list<T>>(?head_elems) &*&
    exists::<list<T>>(?tail_elems) &*&
    exists::<raw_vec::RawVec<T, A>>(?vd_buf) &*&
    ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
    pointer_within_limits(ptr as *u8) == true &*&
    pointer_within_limits(ptr) == true &*& pointer_within_limits(ptr + cap) == true &*&
    std::alloc::Layout::new::<T>().repeat(cap) != none &*&
    0 <= cap &*& cap <= usize::MAX &*&
    (if std::mem::size_of::<T>() == 0 { cap == usize::MAX } else { cap <= isize::MAX && cap * std::mem::size_of::<T>() <= isize::MAX }) &*&
    0 <= head0 &*& (if cap == 0 { head0 == 0 } else { head0 < cap }) &*&
    0 <= drain_start &*& drain_start + d0.drain_len + d0.tail_len <= cap &*&
    length(head_elems) == drain_start &*&
    length(tail_elems) == d0.tail_len &*&
    cap == raw_vec::logical_capacity(vd_buf.inner.cap, std::mem::size_of::<T>()) &*&
    ptr as *u8 == vd_buf.inner.ptr.as_ptr() &*&
    lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
    [1/2]ghost_cell::<pair<bool, pair<usize, pair<usize, list<option<u8>>>>>>(cid, pair(false, pair(d0.idx, pair(d0.remaining, bs_after)))) &*&
    full_borrow('a, Drain_slot::<T, A>(
        d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap,
        head0, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems
    ));
@*/
{
    // SAFETY: We just checked that `self.remaining != 0`.
    unsafe {
        let (front, back) = d.as_slices/*@::<'a, T, A, 'b>@*/();
        //@ open Drain_as_slices_res::<'a, T, A>(t, d0, ?cid, ?alloc_id, ?ptr_o, ?cap_o, ?head0_o, ?drain_start, ?bs, ?head_elems, ?tail_elems, ?rem_elems, ?vd_buf, ?f_start, ?f_len, ?b_start, ?b_len);
        //@ open_full_borrow(qa, 'a, Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr_o, cap_o, head0_o, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems));
        //@ open Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr_o, cap_o, head0_o, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems)();
        //@ assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr_o, cap_o, ?slots0);
        //@ raw_vec::buf_mem_inv();
        //@ if std::mem::size_of::<T>() == 0 { all_eq_rv_to_all_eq(slots0, of_u8s_::<T>(nil)); zst_ring_valid_from_all_eq(slots0, cap_o, wrap_add_val(head0_o, d0.idx, cap_o), d0.remaining, rem_elems, of_u8s_::<T>(nil)); }
        //@ drain_split_rem_two(slots0, cap_o, head0_o, d0.idx, d0.remaining, f_start, f_len, b_start, b_len, rem_elems);
        //@ let front_elems = take(f_len, rem_elems);
        //@ let back_elems = drop(f_len, rem_elems);
        //@ foreach_split(rem_elems, own::<T>(t), f_len);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_al = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        //@ drain_extract_range_for_drop::<T>(alloc_id.lft, ptr_o, cap_o, f_start, f_len, front_elems);
        //@ close_points_to_slice_at_lft(front);
        //@ open_points_to_at_lft(front, q_al);
        //@ close <[T]>.own(t, slice_of_elems(front_elems));
        ptr::drop_in_place(front);
        //@ close_points_to_at_lft_(front);
        //@ open_points_to_slice_at_lft_(front);
        //@ let b_st_ok = if b_len == 0 { 0 } else { b_start };
        //@ drain_restore_after_range_drop::<T>(alloc_id.lft, ptr_o, cap_o, f_start, f_len, head0_o, drain_start, d0.drain_len, d0.tail_len, slots0, head_elems, tail_elems, b_st_ok, b_len, back_elems);
        //@ assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr_o, cap_o, ?slots1);
        //@ drain_extract_range_for_drop::<T>(alloc_id.lft, ptr_o, cap_o, b_start, b_len, back_elems);
        //@ close_points_to_slice_at_lft(back);
        //@ open_points_to_at_lft(back, q_al);
        //@ close <[T]>.own(t, slice_of_elems(back_elems));
        ptr::drop_in_place(back);
        //@ close_points_to_at_lft_(back);
        //@ open_points_to_slice_at_lft_(back);
        //@ drain_restore_after_range_drop::<T>(alloc_id.lft, ptr_o, cap_o, b_start, b_len, head0_o, drain_start, d0.drain_len, d0.tail_len, slots1, head_elems, tail_elems, 0, 0, nil);
        //@ assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr_o, cap_o, ?slots2);
        //@ raw_vec::buf_mem_to_u8s::<T>(ptr_o, cap_o);
        //@ assert array_at_lft_::<u8>(alloc_id.lft, ptr_o as *u8, cap_o * std::mem::size_of::<T>(), ?bs2);
        //@ raw_vec::u8s_to_buf_mem::<T>(ptr_o, cap_o);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr_o, cap_o, ?slots2_r);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(slots2_r, z);
            ring_valid_to_all_eq_elems(slots2, cap_o, head0_o, drain_start, head_elems, z);
            ring_valid_to_all_eq_elems(slots2, cap_o, wrap_add_val(head0_o, drain_start + d0.drain_len, cap_o), d0.tail_len, tail_elems, z);
            zst_ring_valid_from_all_eq(slots2_r, cap_o, head0_o, drain_start, head_elems, z);
            zst_ring_valid_from_all_eq(slots2_r, cap_o, wrap_add_val(head0_o, drain_start + d0.drain_len, cap_o), d0.tail_len, tail_elems, z);
        }
        } @*/
        //@ ghost_cell_mutate(cid, pair(false, pair(d0.idx, pair(d0.remaining, bs2))));
        //@ lifetime_token_trade_back(q_al, alloc_id.lft);
        //@ close Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr_o, cap_o, head0_o, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems)();
        //@ close_full_borrow(Drain_slot::<T, A>(d0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr_o, cap_o, head0_o, drain_start, d0.drain_len, d0.tail_len, head_elems, tail_elems));
        //@ close exists::<i32>(cid);
        //@ close exists::<std::alloc::alloc_id_t>(alloc_id);
        //@ close exists::<*T>(ptr_o);
        //@ close exists::<usize>(cap_o);
        //@ close exists::<usize>(head0_o);
        //@ close exists::<usize>(drain_start);
        //@ close exists::<list<option<u8>>>(bs2);
        //@ close exists::<list<T>>(head_elems);
        //@ close exists::<list<T>>(tail_elems);
        //@ close exists::<raw_vec::RawVec<T, A>>(vd_buf);
    }
}

pub(super) unsafe fn drain_drop_guard_zst__VeriFast_wrapper<'a, T, A: Allocator>(
    source_deque: &mut VecDeque<T, A>,
    new_len: usize,
)
/*@
req std::mem::size_of::<T>() == 0 &*&
    exists::<i32>(?cid) &*&
    exists::<lifetime_t>(?alloc_lft) &*&
    exists::<*T>(?ptr) &*&
    exists::<usize>(?cap) &*&
    exists::<usize>(?head0) &*&
    exists::<usize>(?drain_start) &*&
    exists::<usize>(?drain_len) &*&
    exists::<usize>(?tail_len) &*&
    exists::<list<T>>(?head_elems) &*&
    exists::<list<T>>(?tail_elems) &*&
    exists::<raw_vec::RawVec<T, A>>(?vd_buf) &*&
    cap == usize::MAX &*&
    0 <= head0 &*& head0 < cap &*&
    0 <= drain_start &*& 0 <= drain_len &*& 0 <= tail_len &*&
    new_len == drain_start + tail_len &*&
    drain_start + drain_len + tail_len <= cap &*&
    length(head_elems) == drain_start &*& length(tail_elems) == tail_len &*&
    [1/2]ghost_cell::<pair<bool, pair<usize, pair<usize, list<option<u8>>>>>>(cid, pair(false, pair(?ix, pair(?rm, nil)))) &*&
    Drain_slot::<T, A>(source_deque, vd_buf, cid, alloc_lft, ptr, cap, head0, drain_start, drain_len, tail_len, head_elems, tail_elems)();
@*/
/*@
ens Drain_slot::<T, A>(source_deque, vd_buf, cid, alloc_lft, ptr, cap, head0, drain_start, drain_len, tail_len, head_elems, tail_elems)();
@*/
{
    //@ open Drain_slot::<T, A>(source_deque, vd_buf, cid, alloc_lft, ptr, cap, head0, drain_start, drain_len, tail_len, head_elems, tail_elems)();
    //@ assert raw_vec::buf_mem::<T>(alloc_lft, ptr, cap, ?slots0);
    //@ raw_vec::buf_mem_inv();
    //@ open_points_to(source_deque);
    source_deque.len = new_len;
    //@ close_points_to(source_deque);
    /*@ {
    let z = of_u8s_::<T>(nil);
    all_eq_rv_to_all_eq(slots0, z);
    ring_valid_to_all_eq_elems(slots0, cap, head0, drain_start, head_elems, z);
    ring_valid_to_all_eq_elems(slots0, cap, wrap_add_val(head0, drain_start + drain_len, cap), tail_len, tail_elems, z);
    map_append_eq(some, head_elems, tail_elems);
    all_eq_append(map(some, head_elems), map(some, tail_elems), z);
    length_append(head_elems, tail_elems);
    zst_ring_valid_from_all_eq(slots0, cap, head0, new_len, append(head_elems, tail_elems), z);
    ghost_cell_mutate(cid, pair(true, pair(ix, pair(rm, nil))));
    leak [1/2]ghost_cell::<pair<bool, pair<usize, pair<usize, list<option<u8>>>>>>(cid, pair(true, pair(ix, pair(rm, nil))));
    close Drain_slot::<T, A>(source_deque, vd_buf, cid, alloc_lft, ptr, cap, head0, drain_start, drain_len, tail_len, head_elems, tail_elems)();
    } @*/
}

#[stable(feature = "drain", since = "1.6.0")]
impl<T, A: Allocator> Drop for Drain<'_, T, A> {
    fn drop(&mut self) {
        struct DropGuard<'r, 'a, T, A: Allocator>(&'r mut Drain<'a, T, A>);

        let guard = DropGuard(self);

        unsafe { drain_drop_rem__VeriFast_wrapper(guard.0); }

        // Dropping `guard` handles moving the remaining elements into place.
        impl<'r, 'a, T, A: Allocator> Drop for DropGuard<'r, 'a, T, A> {
            #[inline]
            fn drop(&mut self) {
                if mem::needs_drop::<T>() && self.0.remaining != 0 {
                    // SAFETY: We just checked that `self.remaining != 0`.
                    unsafe {
                        drain_drop_guard_rem__VeriFast_wrapper(self.0);
                    }
                }

                // ignore-tidy-undocumented-unsafe
                let source_deque = unsafe { self.0.deque.as_mut() };

                let drain_len = self.0.drain_len;
                let head_len = source_deque.len; // #elements in front of the drain
                let tail_len = self.0.tail_len; // #elements behind the drain
                let new_len = head_len + tail_len;

                if T::IS_ZST {
                    // no need to copy around any memory if T is a ZST
                    unsafe { drain_drop_guard_zst__VeriFast_wrapper(source_deque, new_len); }
                    return;
                }

                // When draining at the front (`.drain(..n)`) or at the back (`.drain(n..)`),
                // we don't need to copy any data. The number of elements copied would be 0.
                if head_len != 0 && tail_len != 0 {
                    join_head_and_tail_wrapping(source_deque, drain_len, head_len, tail_len);
                    #[cold]
                    fn join_head_and_tail_wrapping<T, A: Allocator>(
                        source_deque: &mut VecDeque<T, A>,
                        drain_len: usize,
                        head_len: usize,
                        tail_len: usize,
                    ) {
                        unsafe {
                            join_head_and_tail_wrapping__VeriFast_wrapper(
                                source_deque,
                                drain_len,
                                head_len,
                                tail_len,
                            );
                        }
                    }
                }

                unsafe {
                    drain_drop_finish_tail__VeriFast_wrapper(
                        source_deque,
                        drain_len,
                        head_len,
                        tail_len,
                        new_len,
                    );
                }
            }
        }
    }
}

#[stable(feature = "drain", since = "1.6.0")]
impl<T, A: Allocator> Iterator for Drain<'_, T, A> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('_0) &*&
        *self |-> ?self0 &*&
        collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, self0);
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('_0) &*&
        *self |-> ?self1 &*&
        collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, self1) &*&
        <std::option::Option<T>>.own(t, result);
    @*/
    {
        //@ open_points_to(self);
        if self.remaining == 0 {
            //@ close_points_to(self);
            //@ close <std::option::Option<T>>.own(t, std::option::Option::None);
            return None;
        }
        //@ open collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, self0);
        //@ assert exists::<i32>(?cid) &*& exists::<std::alloc::alloc_id_t>(?alloc_id) &*& exists::<*T>(?ptr) &*& exists::<usize>(?cap) &*& exists::<usize>(?head0) &*& exists::<usize>(?drain_start) &*& exists::<list<option<u8>>>(?bs0) &*& exists::<list<T>>(?head_elems) &*& exists::<list<T>>(?tail_elems) &*& exists::<list<T>>(?rem_elems) &*& exists::<raw_vec::RawVec<T, A>>(?vd_buf);
        //@ open_full_borrow(qa, '_0, Drain_slot::<T, A>(self0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, self0.drain_len, self0.tail_len, head_elems, tail_elems));
        //@ open Drain_slot::<T, A>(self0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, self0.drain_len, self0.tail_len, head_elems, tail_elems)();
        //@ assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots0);
        //@ let k_s = begin_lifetime();
        //@ share_VecDeque_meta(k_s, t, self0.deque.as_ptr(), alloc_id, ptr, cap);
        // ignore-tidy-undocumented-unsafe
        let wrapped_idx = unsafe {
            //@ let rdq = precreate_ref(&(*self).deque);
            //@ init_ref_readonly(rdq, 1/2);
            //@ let r_dq = precreate_ref(self0.deque.as_ptr());
            //@ init_ref_VecDeque_(k_s, r_dq);
            //@ open_frac_borrow(k_s, ref_initialized_(r_dq), 1/4);
            //@ open [?fr_dq]ref_initialized_::<collections::vec_deque::VecDeque<T, A>>(r_dq)();
            let dref = &*(self.deque.as_ref() as *const VecDeque<T, A>);
            //@ close [fr_dq]ref_initialized_::<collections::vec_deque::VecDeque<T, A>>(r_dq)();
            //@ close_frac_borrow(fr_dq, ref_initialized_(r_dq));
            //@ end_ref_readonly(rdq);
            dref.to_wrapped_index(self.idx)
        };
        self.idx += 1;
        self.remaining -= 1;
        //@ let wi_idx = wrapped_idx.0;
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(slots0, z);
            zst_ring_valid_from_all_eq(slots0, cap, wrap_add_val(head0, self0.idx, cap), self0.remaining, rem_elems, z);
            all_eq_nth(slots0, z, wi_idx);
            length_map_eq(some, rem_elems);
            all_eq_nth(map(some, rem_elems), z, 0);
            nth_map_eq(0, some, rem_elems);
        } else {
            ring_slots_extract_elem(slots0, cap, wrap_add_val(head0, self0.idx, cap), self0.remaining, rem_elems, 0);
        }
        } @*/
        //@ buf_mem_extract_slot(alloc_id.lft, ptr, cap, wi_idx);
        //@ close points_to_at_lft(alloc_id.lft, ptr + wi_idx, nth(0, rem_elems));
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_all = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        // ignore-tidy-undocumented-unsafe
        let v = unsafe { self.deque.as_mut().buffer_read(wrapped_idx) };
        //@ lifetime_token_trade_back(q_all, alloc_id.lft);
        //@ end_lifetime(k_s);
        //@ end_share_VecDeque_meta(self0.deque.as_ptr());
        //@ drain_pop_front_slot(alloc_id.lft, ptr, cap, wi_idx, head0, drain_start, self0.drain_len, self0.tail_len, self0.idx, self0.remaining, slots0, head_elems, tail_elems, rem_elems);
        //@ assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots1);
        //@ raw_vec::buf_mem_to_u8s::<T>(ptr, cap);
        //@ assert array_at_lft_::<u8>(alloc_id.lft, ptr as *u8, cap * std::mem::size_of::<T>(), ?bs1);
        //@ raw_vec::u8s_to_buf_mem::<T>(ptr, cap);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots1_r);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(slots1_r, z);
            all_eq_rv_to_all_eq(slots1, z);
            ring_valid_to_all_eq_elems(slots1, cap, head0, drain_start, head_elems, z);
            ring_valid_to_all_eq_elems(slots1, cap, wrap_add_val(head0, drain_start + self0.drain_len, cap), self0.tail_len, tail_elems, z);
            zst_ring_valid_from_all_eq(slots1_r, cap, head0, drain_start, head_elems, z);
            zst_ring_valid_from_all_eq(slots1_r, cap, wrap_add_val(head0, drain_start + self0.drain_len, cap), self0.tail_len, tail_elems, z);
            map_drop(some, 1, rem_elems);
            all_eq_drop(map(some, rem_elems), z, 1);
        }
        } @*/
        //@ ghost_cell_mutate::<pair<bool, pair<usize, pair<usize, list<option<u8>>>>>>(cid, pair(false, pair(self0.idx + 1, pair(self0.remaining - 1, bs1))));
        //@ close Drain_slot::<T, A>(self0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, self0.drain_len, self0.tail_len, head_elems, tail_elems)();
        //@ close_full_borrow(Drain_slot::<T, A>(self0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, self0.drain_len, self0.tail_len, head_elems, tail_elems));
        //@ open foreach(rem_elems, own::<T>(t));
        //@ open own::<T>(t)(v);
        //@ close <std::option::Option<T>>.own(t, std::option::Option::Some(v));
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ length_drop_exact(1, rem_elems);
        //@ close exists::<i32>(cid);
        //@ close exists::<std::alloc::alloc_id_t>(alloc_id);
        //@ close exists::<*T>(ptr);
        //@ close exists::<usize>(cap);
        //@ close exists::<usize>(head0);
        //@ close exists::<usize>(drain_start);
        //@ close exists::<list<option<u8>>>(bs1);
        //@ close exists::<list<T>>(head_elems);
        //@ close exists::<list<T>>(tail_elems);
        //@ close exists::<list<T>>(drop(1, rem_elems));
        //@ close exists::<raw_vec::RawVec<T, A>>(vd_buf);
        //@ close collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, self1);
        Some(v)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [_]collections::vec_deque::drain::Drain_share::<'_0, T, A>(?k, t, self) &*&
        [?q]lifetime_token(k);
    @*/
    /*@
    ens thread_token(t) &*&
        [q]lifetime_token(k) &*&
        <(usize, std::option::Option<usize>)>.own(t, result);
    @*/
    {
        //@ open collections::vec_deque::drain::Drain_share::<'_0, T, A>(k, t, self);
        //@ assert [_]exists::<collections::vec_deque::drain::Drain<'_0, T, A>>(?d0);
        //@ open_frac_borrow(k, Drain_fields_fbc(self, d0), q);
        //@ open [?f]Drain_fields_fbc::<'_0, T, A>(self, d0)();
        //@ open_points_to(self);
        let len = self.remaining;
        //@ assert [f](*self) |-> d0;
        //@ close [f]Drain_fields_fbc::<'_0, T, A>(self, d0)();
        //@ close_frac_borrow(f, Drain_fields_fbc(self, d0));
        //@ close usize_own(t, len);
        //@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(len));
        //@ close usize_own(t, len);
        unsafe { make_size_hint_pair__VeriFast_wrapper(len, Some(len)) }
    }
}

#[stable(feature = "drain", since = "1.6.0")]
impl<T, A: Allocator> DoubleEndedIterator for Drain<'_, T, A> {
    #[inline]
    fn next_back(&mut self) -> Option<T>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('_0) &*&
        *self |-> ?self0 &*&
        collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, self0);
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('_0) &*&
        *self |-> ?self1 &*&
        collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, self1) &*&
        <std::option::Option<T>>.own(t, result);
    @*/
    {
        //@ open_points_to(self);
        if self.remaining == 0 {
            //@ close_points_to(self);
            //@ close <std::option::Option<T>>.own(t, std::option::Option::None);
            return None;
        }
        //@ open collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, self0);
        //@ assert exists::<i32>(?cid) &*& exists::<std::alloc::alloc_id_t>(?alloc_id) &*& exists::<*T>(?ptr) &*& exists::<usize>(?cap) &*& exists::<usize>(?head0) &*& exists::<usize>(?drain_start) &*& exists::<list<option<u8>>>(?bs0) &*& exists::<list<T>>(?head_elems) &*& exists::<list<T>>(?tail_elems) &*& exists::<list<T>>(?rem_elems) &*& exists::<raw_vec::RawVec<T, A>>(?vd_buf);
        //@ open_full_borrow(qa, '_0, Drain_slot::<T, A>(self0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, self0.drain_len, self0.tail_len, head_elems, tail_elems));
        //@ open Drain_slot::<T, A>(self0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, self0.drain_len, self0.tail_len, head_elems, tail_elems)();
        //@ assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots0);
        //@ let k_s = begin_lifetime();
        //@ share_VecDeque_meta(k_s, t, self0.deque.as_ptr(), alloc_id, ptr, cap);
        self.remaining -= 1;
        let wrapped_idx = unsafe {
            //@ let rdq = precreate_ref(&(*self).deque);
            //@ init_ref_readonly(rdq, 1/2);
            //@ let r_dq = precreate_ref(self0.deque.as_ptr());
            //@ init_ref_VecDeque_(k_s, r_dq);
            //@ open_frac_borrow(k_s, ref_initialized_(r_dq), 1/4);
            //@ open [?fr_dq]ref_initialized_::<collections::vec_deque::VecDeque<T, A>>(r_dq)();
            let dref = &*(self.deque.as_ref() as *const VecDeque<T, A>);
            //@ close [fr_dq]ref_initialized_::<collections::vec_deque::VecDeque<T, A>>(r_dq)();
            //@ close_frac_borrow(fr_dq, ref_initialized_(r_dq));
            //@ end_ref_readonly(rdq);
            dref.to_wrapped_index(self.idx + self.remaining)
        };
        //@ let wi_idx = wrapped_idx.0;
        //@ let last_pos = self0.remaining - 1;
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(slots0, z);
            zst_ring_valid_from_all_eq(slots0, cap, wrap_add_val(head0, self0.idx, cap), self0.remaining, rem_elems, z);
            all_eq_nth(slots0, z, wi_idx);
            length_map_eq(some, rem_elems);
            all_eq_nth(map(some, rem_elems), z, last_pos);
            nth_map_eq(last_pos, some, rem_elems);
        } else {
            ring_slots_extract_elem(slots0, cap, wrap_add_val(head0, self0.idx, cap), self0.remaining, rem_elems, last_pos);
        }
        } @*/
        //@ buf_mem_extract_slot(alloc_id.lft, ptr, cap, wi_idx);
        //@ close points_to_at_lft(alloc_id.lft, ptr + wi_idx, nth(last_pos, rem_elems));
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_all = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        // ignore-tidy-undocumented-unsafe
        let v = unsafe { self.deque.as_mut().buffer_read(wrapped_idx) };
        //@ lifetime_token_trade_back(q_all, alloc_id.lft);
        //@ end_lifetime(k_s);
        //@ end_share_VecDeque_meta(self0.deque.as_ptr());
        //@ drain_pop_back_slot(alloc_id.lft, ptr, cap, wi_idx, head0, drain_start, self0.drain_len, self0.tail_len, self0.idx, self0.remaining, slots0, head_elems, tail_elems, rem_elems);
        //@ assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots1);
        //@ raw_vec::buf_mem_to_u8s::<T>(ptr, cap);
        //@ assert array_at_lft_::<u8>(alloc_id.lft, ptr as *u8, cap * std::mem::size_of::<T>(), ?bs1);
        //@ raw_vec::u8s_to_buf_mem::<T>(ptr, cap);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            assert raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots1_r);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(slots1_r, z);
            all_eq_rv_to_all_eq(slots1, z);
            ring_valid_to_all_eq_elems(slots1, cap, head0, drain_start, head_elems, z);
            ring_valid_to_all_eq_elems(slots1, cap, wrap_add_val(head0, drain_start + self0.drain_len, cap), self0.tail_len, tail_elems, z);
            zst_ring_valid_from_all_eq(slots1_r, cap, head0, drain_start, head_elems, z);
            zst_ring_valid_from_all_eq(slots1_r, cap, wrap_add_val(head0, drain_start + self0.drain_len, cap), self0.tail_len, tail_elems, z);
            map_take(some, last_pos, rem_elems);
            all_eq_take(map(some, rem_elems), z, last_pos);
        }
        } @*/
        //@ ghost_cell_mutate::<pair<bool, pair<usize, pair<usize, list<option<u8>>>>>>(cid, pair(false, pair(self0.idx, pair(last_pos, bs1))));
        //@ close Drain_slot::<T, A>(self0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, self0.drain_len, self0.tail_len, head_elems, tail_elems)();
        //@ close_full_borrow(Drain_slot::<T, A>(self0.deque.as_ptr(), vd_buf, cid, alloc_id.lft, ptr, cap, head0, drain_start, self0.drain_len, self0.tail_len, head_elems, tail_elems));
        //@ foreach_split_at(own::<T>(t), rem_elems, last_pos);
        //@ open own::<T>(t)(v);
        //@ open foreach(drop(last_pos + 1, rem_elems), own::<T>(t));
        //@ close <std::option::Option<T>>.own(t, std::option::Option::Some(v));
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ length_take_exact(last_pos, rem_elems);
        //@ close exists::<i32>(cid);
        //@ close exists::<std::alloc::alloc_id_t>(alloc_id);
        //@ close exists::<*T>(ptr);
        //@ close exists::<usize>(cap);
        //@ close exists::<usize>(head0);
        //@ close exists::<usize>(drain_start);
        //@ close exists::<list<option<u8>>>(bs1);
        //@ close exists::<list<T>>(head_elems);
        //@ close exists::<list<T>>(tail_elems);
        //@ close exists::<list<T>>(take(last_pos, rem_elems));
        //@ close exists::<raw_vec::RawVec<T, A>>(vd_buf);
        //@ close collections::vec_deque::drain::Drain_own::<'_0, T, A>(t, self1);
        Some(v)
    }
}

#[stable(feature = "drain", since = "1.6.0")]
impl<T, A: Allocator> ExactSizeIterator for Drain<'_, T, A> {}

#[stable(feature = "fused", since = "1.26.0")]
impl<T, A: Allocator> FusedIterator for Drain<'_, T, A> {}
