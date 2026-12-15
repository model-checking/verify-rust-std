//! Definitions of a bunch of iterators for `[T]`.

#[macro_use] // import iterator! and forward_iterator!
mod macros;

use safety::requires;

use super::{from_raw_parts, from_raw_parts_mut};
use crate::hint::assert_unchecked;
use crate::iter::{FusedIterator, TrustedLen, TrustedRandomAccess, TrustedRandomAccessNoCoerce};
#[cfg(kani)]
use crate::kani;
use crate::marker::PhantomData;
use crate::mem::{self, SizedTypeProperties};
use crate::num::NonZero;
use crate::ptr::{NonNull, without_provenance, without_provenance_mut};
use crate::ub_checks::Invariant;
use crate::{cmp, fmt};

//@ use std::option::{Option, Option::None, Option::Some};
//@ use std::{open_tuple_2_own, close_tuple_2_own, Array_own, Array_share, Array_full_borrow_content};

/*@
pred<'a, T> <slice::iter::Iter<'a, T>>.size_hint_post(k, t, l, r) = true;
pred<'a, T> <slice::iter::IterMut<'a, T>>.size_hint_post(k, t, l, r) = true;
pred<I> <slice::iter::GenericSplitN<I>>.size_hint_post(k, t, l, r) = true;
pred<'a, T, P> <slice::iter::SplitN<'a, T, P>>.size_hint_post(k, t, l, r) = true;
pred<'a, T, P> <slice::iter::RSplitN<'a, T, P>>.size_hint_post(k, t, l, r) = true;
pred<'a, T, P> <slice::iter::SplitNMut<'a, T, P>>.size_hint_post(k, t, l, r) = true;
pred<'a, T, P> <slice::iter::RSplitNMut<'a, T, P>>.size_hint_post(k, t, l, r) = true;
@*/

/*@

lem mod_add_zero(a: i32, b: i32, m: i32)
    req 0 <= a &*& 0 <= b &*& 0 < m &*& a % m == 0 &*& b % m == 0;
    ens (a + b) % m == 0;
{
    div_rem_nonneg(a, m);
    div_rem_nonneg(b, m);
    div_rem_nonneg_unique(a + b, m, a / m + b / m, 0);
}

lem mod_add_mul_zero(a: i32, k: i32, sz: i32, m: i32)
    req 0 <= a &*& 0 <= k &*& 0 <= sz &*& 0 < m &*& a % m == 0 &*& sz % m == 0;
    ens (a + k * sz) % m == 0;
{
    let i = 0;
    while i < k
        inv 0 <= i &*& i <= k &*& (a + i * sz) % m == 0;
        decreases k - i;
    {
        mul_mono_l(0, i, sz);
        assert (i + 1) * sz == i * sz + sz;
        mod_add_zero(a + i * sz, sz, m);
        i = i + 1;
    }
}

pred slice_ptr_valid<T>(data: *T, len: usize) =
    0 <= len &*& len <= usize::MAX &*&
    data != 0 &*&
    (data as usize) % std::mem::align_of::<T>() == 0 &*&
    len * std::mem::size_of::<T>() <= isize::MAX &*&
    pointer_within_limits(data) == true &*&
    pointer_within_limits(data + len) == true;

pred shared_slice_valid<'a, T>(t: thread_id_t, s: *const [T]) =
    [_](<[T]>.share('a, t, s)) &*&
    slice_ptr_valid::<T>(strip_pointer_metadata(s as pointer) as *T, s.len()) &*&
    (s as *T) == (strip_pointer_metadata(s as pointer) as *T);

// Proven (not trusted): the facts of the stock `array_inv` for the elements behind a full borrow of a
// slice, which `split_at_mut_unchecked` requires.
lem slice_fbc_len_facts<T>(k: lifetime_t, t: thread_id_t, s: *[T])
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, <[T]>.full_borrow_content(t, s));
    ens [q]lifetime_token(k) &*& full_borrow(k, <[T]>.full_borrow_content(t, s)) &*& 0 <= s.len() &*&
        s.len() * std::mem::size_of::<T>() <= isize::MAX &*&
        pointer_within_limits(strip_pointer_metadata(s as pointer) as *T) == true &*&
        pointer_within_limits((strip_pointer_metadata(s as pointer) as *T) + s.len()) == true;
{
    open_full_borrow(q, k, <[T]>.full_borrow_content(t, s));
    open slice_full_borrow_content::<T>(t, s)();
    close slice_full_borrow_content::<T>(t, s)();
    close_full_borrow(<[T]>.full_borrow_content(t, s));
}

lem shared_slice_valid_facts<'a, T>(t: thread_id_t, s: *const [T])
    req [?f]shared_slice_valid::<'a, T>(t, s);
    ens [f]shared_slice_valid::<'a, T>(t, s) &*& [_](<[T]>.share('a, t, s)) &*&
        0 <= s.len() &*& s.len() <= usize::MAX &*& (strip_pointer_metadata(s as pointer) as *T) != 0 &*&
        ((strip_pointer_metadata(s as pointer) as *T) as usize) % std::mem::align_of::<T>() == 0 &*&
        s.len() * std::mem::size_of::<T>() <= isize::MAX &*&
        pointer_within_limits(strip_pointer_metadata(s as pointer) as *T) == true &*&
        pointer_within_limits((strip_pointer_metadata(s as pointer) as *T) + s.len()) == true &*&
        (s as *T) == (strip_pointer_metadata(s as pointer) as *T);
{
    open [f]shared_slice_valid::<'a, T>(t, s);
    open [f]slice_ptr_valid::<T>(strip_pointer_metadata(s as pointer) as *T, s.len());
    close [f]slice_ptr_valid::<T>(strip_pointer_metadata(s as pointer) as *T, s.len());
    close [f]shared_slice_valid::<'a, T>(t, s);
}

lem shared_slice_valid_dup<'a, T>(t: thread_id_t, s: *const [T])
    req [?f]shared_slice_valid::<'a, T>(t, s);
    ens [f]shared_slice_valid::<'a, T>(t, s) &*& shared_slice_valid::<'a, T>(t, s);
{
    shared_slice_valid_facts::<'a, T>(t, s);
    close slice_ptr_valid::<T>(strip_pointer_metadata(s as pointer) as *T, s.len());
    close shared_slice_valid::<'a, T>(t, s);
}

lem ptr_range_split_limits<T>(ptr: *T, len: usize, mid: usize)
    req 0 <= mid &*& mid <= len &*& len * std::mem::size_of::<T>() <= isize::MAX &*&
        pointer_within_limits(ptr) == true &*& pointer_within_limits(ptr + len) == true;
    ens mid * std::mem::size_of::<T>() <= isize::MAX &*&
        (len - mid) * std::mem::size_of::<T>() <= isize::MAX &*&
        pointer_within_limits(ptr + mid) == true &*&
        ((ptr + mid) + (len - mid)) == ptr + len;
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, mid, std::mem::size_of::<T>());
    mul_mono_l(mid, len, std::mem::size_of::<T>());
    mul_mono_l(0, len - mid, std::mem::size_of::<T>());
    mul_mono_l(len - mid, len, std::mem::size_of::<T>());
}

lem ptr_subrange_valid<T>(base: *T, len: usize, start: usize, sub_len: usize)
    req slice_ptr_valid::<T>(base, len) &*& 0 <= start &*& 0 <= sub_len &*& start + sub_len <= len;
    ens slice_ptr_valid::<T>(base, len) &*& slice_ptr_valid::<T>(base + start, sub_len);
{
    open slice_ptr_valid::<T>(base, len);
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    size_align::<T>();
    let sz = std::mem::size_of::<T>();
    let al = std::mem::align_of::<T>();
    ptr_range_split_limits::<T>(base, len, start);
    ptr_range_split_limits::<T>(base, len, start + sub_len);
    mul_mono_l(0, sub_len, sz);
    mul_mono_l(sub_len, len, sz);
    mod_add_mul_zero(base as usize, start, sz, al);
    mul_mono_l(0, start, sz);
    assert ((base + start) as usize) == (base as usize) + start * sz;
    assert ((base + start) as usize) % al == 0;
    assert (base + start) as usize >= base as usize;
    assert (base + start) != 0;
    assert (base + start) + sub_len == base + (start + sub_len);
    close slice_ptr_valid::<T>(base + start, sub_len);
    close slice_ptr_valid::<T>(base, len);
}

lem array_share_split<T>(k: lifetime_t, t: thread_id_t, l: *T, length: usize, mid: usize)
    req [_]array_share::<T>(k, t, l, length) &*& 0 <= mid &*& mid <= length;
    ens array_share::<T>(k, t, l, mid) &*& array_share::<T>(k, t, l + mid, length - mid);
{
    if mid == 0 {
        close array_share::<T>(k, t, l, 0);
        open array_share::<T>(k, t, l, length);
        close array_share::<T>(k, t, l, length);
    } else {
        open array_share::<T>(k, t, l, length);
        array_share_split::<T>(k, t, l + 1, length - 1, mid - 1);
        leak array_share::<T>(k, t, l + 1, mid - 1);
        close array_share::<T>(k, t, l, mid);
    }
}

lem subslice_share<'a, T>(t: thread_id_t, s: *const [T], start: usize, sub: *const [T])
    req [_](<[T]>.share('a, t, s)) &*&
        0 <= start &*& 0 <= sub.len() &*& start + sub.len() <= s.len() &*&
        (strip_pointer_metadata(sub as pointer) as *T) == (strip_pointer_metadata(s as pointer) as *T) + start;
    ens [_](<[T]>.share('a, t, sub));
{
    let base = strip_pointer_metadata(s as pointer) as *T;
    open slice_share::<T>()('a, t, s);
    array_share_split::<T>('a, t, base, s.len(), start);
    leak array_share::<T>('a, t, base, start);
    leak array_share::<T>('a, t, base + start, s.len() - start);
    array_share_split::<T>('a, t, base + start, s.len() - start, sub.len());
    leak array_share::<T>('a, t, base + start + sub.len(), s.len() - start - sub.len());
    close slice_share::<T>()('a, t, sub);
    leak slice_share::<T>()('a, t, sub);
}

lem mul_div_ceil_bound(len: usize, chunk_size: usize, idx: usize)
    req 0 < chunk_size &*& 0 < len &*& len <= usize::MAX &*& 0 <= idx &*& idx < (len - 1) / chunk_size + 1;
    ens 0 <= idx * chunk_size &*& idx * chunk_size < len &*& idx * chunk_size <= usize::MAX;
{
    let q = (len - 1) / chunk_size;
    div_rem_nonneg(len - 1, chunk_size);
    mul_mono_l(0, idx, chunk_size);
    mul_mono_l(idx, q, chunk_size);
    assert idx * chunk_size <= q * chunk_size;
    assert q * chunk_size <= len - 1;
}

lem mul_exact_bound(len: usize, chunk_size: usize, idx: usize)
    req 0 < chunk_size &*& 0 <= len &*& len <= usize::MAX &*& len % chunk_size == 0 &*& 0 <= idx &*& idx < len / chunk_size;
    ens 0 <= idx * chunk_size &*& (idx + 1) * chunk_size <= len &*& idx * chunk_size <= len &*& idx * chunk_size + chunk_size <= len;
{
    let q = len / chunk_size;
    div_rem_nonneg(len, chunk_size);
    assert q * chunk_size == len;
    mul_mono_l(idx + 1, q, chunk_size);
    assert (idx + 1) * chunk_size <= q * chunk_size;
    mul_mono_l(0, idx, chunk_size);
}

pred_ctor array_fbc<T>(t: thread_id_t, data: *T, len: usize)() =
    array::<T>(data, len, ?elems) &*& foreach(elems, own::<T>(t));

pred mut_slice_valid<'a, T>(t: thread_id_t, s: *mut [T]) =
    full_borrow('a, array_fbc::<T>(t, strip_pointer_metadata(s as pointer) as *T, s.len())) &*&
    slice_ptr_valid::<T>(strip_pointer_metadata(s as pointer) as *T, s.len()) &*&
    (s as *T) == (strip_pointer_metadata(s as pointer) as *T);

lem array_fbc_to_slice_fb<T>(k: lifetime_t, t: thread_id_t, s: *[T])
    nonghost_callers_only
    req [?q]lifetime_token(k) &*&
        full_borrow(k, array_fbc::<T>(t, strip_pointer_metadata(s as pointer) as *T, s.len()));
    ens [q]lifetime_token(k) &*&
        full_borrow(k, <[T]>.full_borrow_content(t, s));
{
    let data = strip_pointer_metadata(s as pointer) as *T;
    let len = s.len();
    open_full_borrow_strong_(k, array_fbc::<T>(t, data, len));
    open array_fbc::<T>(t, data, len)();
    close slice_full_borrow_content::<T>(t, s)();
    produce_lem_ptr_chunk restore_full_borrow_(True, <[T]>.full_borrow_content(t, s), array_fbc::<T>(t, data, len))() {
        open True();
        open slice_full_borrow_content::<T>(t, s)();
        close array_fbc::<T>(t, data, len)();
    } {
        close True();
        close_full_borrow_strong_();
    }
}

lem slice_fb_to_array_fbc<T>(k: lifetime_t, t: thread_id_t, s: *[T])
    nonghost_callers_only
    req [?q]lifetime_token(k) &*&
        full_borrow(k, <[T]>.full_borrow_content(t, s));
    ens [q]lifetime_token(k) &*&
        full_borrow(k, array_fbc::<T>(t, strip_pointer_metadata(s as pointer) as *T, s.len()));
{
    let data = strip_pointer_metadata(s as pointer) as *T;
    let len = s.len();
    open_full_borrow_strong_(k, <[T]>.full_borrow_content(t, s));
    open slice_full_borrow_content::<T>(t, s)();
    close array_fbc::<T>(t, data, len)();
    produce_lem_ptr_chunk restore_full_borrow_(True, array_fbc::<T>(t, data, len), <[T]>.full_borrow_content(t, s))() {
        open True();
        open array_fbc::<T>(t, data, len)();
        close slice_full_borrow_content::<T>(t, s)();
    } {
        close True();
        close_full_borrow_strong_();
    }
}

lem array_fbc_split<T>(k: lifetime_t, t: thread_id_t, ptr: *T, len: usize, mid: usize)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, array_fbc::<T>(t, ptr, len)) &*&
        0 <= mid &*& mid <= len;
    ens [q]lifetime_token(k) &*&
        full_borrow(k, array_fbc::<T>(t, ptr, mid)) &*&
        full_borrow(k, array_fbc::<T>(t, ptr + mid, len - mid));
{
    open_full_borrow_strong_(k, array_fbc::<T>(t, ptr, len));
    open array_fbc::<T>(t, ptr, len)();
    assert array::<T>(ptr, len, ?elems) &*& foreach(elems, own::<T>(t));
    array_split(ptr, mid);
    foreach_split(elems, own::<T>(t), mid);
    close array_fbc::<T>(t, ptr, mid)();
    close array_fbc::<T>(t, ptr + mid, len - mid)();
    close sep(array_fbc::<T>(t, ptr, mid), array_fbc::<T>(t, ptr + mid, len - mid))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(array_fbc::<T>(t, ptr, mid), array_fbc::<T>(t, ptr + mid, len - mid)), array_fbc::<T>(t, ptr, len))() {
        open True();
        open sep(array_fbc::<T>(t, ptr, mid), array_fbc::<T>(t, ptr + mid, len - mid))();
        open array_fbc::<T>(t, ptr, mid)();
        open array_fbc::<T>(t, ptr + mid, len - mid)();
        assert array::<T>(ptr, mid, ?elems0) &*& array::<T>(ptr + mid, len - mid, ?elems1);
        array_join(ptr);
        foreach_append(elems0, elems1);
        close array_fbc::<T>(t, ptr, len)();
    } {
        close True();
        close_full_borrow_strong_();
    }
    full_borrow_split(k, array_fbc::<T>(t, ptr, mid), array_fbc::<T>(t, ptr + mid, len - mid));
}

lem array_fbc_1_to_elem_fb<T>(k: lifetime_t, t: thread_id_t, ptr: *T)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, array_fbc::<T>(t, ptr, 1));
    ens [q]lifetime_token(k) &*& full_borrow(k, <T>.full_borrow_content(t, ptr));
{
    open_full_borrow_strong_(k, array_fbc::<T>(t, ptr, 1));
    open array_fbc::<T>(t, ptr, 1)();
    assert array::<T>(ptr, 1, ?elems);
    open array::<T>(ptr, 1, elems);
    assert *ptr |-> ?v0 &*& array::<T>(ptr + 1, 0, ?tail);
    open array::<T>(ptr + 1, 0, tail);
    open foreach(cons(v0, nil), own::<T>(t));
    open own::<T>(t)(v0);
    open foreach(nil, own::<T>(t));
    close_full_borrow_content::<T>(t, ptr);
    produce_lem_ptr_chunk restore_full_borrow_(True, <T>.full_borrow_content(t, ptr), array_fbc::<T>(t, ptr, 1))() {
        open True();
        open_full_borrow_content::<T>(t, ptr);
        assert *ptr |-> ?v1;
        close own::<T>(t)(v1);
        close array::<T>(ptr + 1, 0, nil);
        close foreach(nil, own::<T>(t));
        close array::<T>(ptr, 1, cons(v1, nil));
        close foreach(cons(v1, nil), own::<T>(t));
        close array_fbc::<T>(t, ptr, 1)();
    } {
        close True();
        close_full_borrow_strong_();
    }
}

lem subslice_array_share<'a, T, N>(t: thread_id_t, s: *const [T], start: usize, arr: *const [T; N])
    req [_](<[T]>.share('a, t, s)) &*&
        0 <= start &*& 0 <= int_of_const(typeid(N)) &*& start + int_of_const(typeid(N)) <= s.len() &*&
        (arr as *T) == (strip_pointer_metadata(s as pointer) as *T) + start;
    ens [_](<[T; N]>.share('a, t, arr));
{
    let base = strip_pointer_metadata(s as pointer) as *T;
    open slice_share::<T>()('a, t, s);
    array_share_split::<T>('a, t, base, s.len(), start);
    leak array_share::<T>('a, t, base, start);
    leak array_share::<T>('a, t, base + start, s.len() - start);
    array_share_split::<T>('a, t, base + start, s.len() - start, int_of_const(typeid(N)));
    leak array_share::<T>('a, t, base + start + int_of_const(typeid(N)), s.len() - start - int_of_const(typeid(N)));
    close Array_share::<T, N>()('a, t, arr);
    leak Array_share::<T, N>()('a, t, arr);
}

lem subslice_array_share_elems<'a, T>(t: thread_id_t, s: *const [T], start: usize, sub_len: usize)
    req [_](<[T]>.share('a, t, s)) &*&
        0 <= start &*& 0 <= sub_len &*& start + sub_len <= s.len();
    ens [_]array_share::<T>('a, t, (strip_pointer_metadata(s as pointer) as *T) + start, sub_len);
{
    let base = strip_pointer_metadata(s as pointer) as *T;
    open slice_share::<T>()('a, t, s);
    array_share_split::<T>('a, t, base, s.len(), start);
    leak array_share::<T>('a, t, base, start);
    leak array_share::<T>('a, t, base + start, s.len() - start);
    array_share_split::<T>('a, t, base + start, s.len() - start, sub_len);
    leak array_share::<T>('a, t, base + start, sub_len);
    leak array_share::<T>('a, t, base + start + sub_len, s.len() - start - sub_len);
}

lem rem_chunksz_le_len(len: usize, cs: usize)
    req 0 < cs &*& 0 < len;
    ens (if len % cs != 0 { len % cs } else { cs }) <= len &*&
        (if len % cs != 0 { len % cs } else { cs }) > 0;
{
    div_rem_nonneg(len, cs);
    mul_mono_l(0, len / cs, cs);
    if len % cs == 0 {
        let q = len / cs;
        assert q * cs == len;
        if q == 0 {
            assert false;
        }
        mul_mono_l(1, q, cs);
    }
}

lem mul_sub_mod_zero(len: usize, cs: usize, k: usize)
    req 0 < cs &*& 0 <= len &*& len % cs == 0 &*& 0 <= k &*& k * cs <= len;
    ens (len - k * cs) % cs == 0;
{
    let q = len / cs;
    div_rem_nonneg(len, cs);
    assert q * cs == len;
    if q < k {
        mul_mono_l(q + 1, k, cs);
    }
    div_rem_nonneg_unique(len - k * cs, cs, q - k, 0);
}

pred opt_shared_slice_valid<'a, T>(t: thread_id_t, o: std::option::Option<&'a [T]>) =
    match o {
        Option::None => true,
        Option::Some(s) => shared_slice_valid::<'a, T>(t, s),
    };

pred opt_mut_slice_valid<'a, T>(t: thread_id_t, o: std::option::Option<&'a mut [T]>) =
    match o {
        Option::None => true,
        Option::Some(s) => full_borrow('a, <[T]>.full_borrow_content(t, s)) &*&
            slice_ptr_valid::<T>(strip_pointer_metadata(s as pointer) as *T, s.len()) &*&
            (s as *T) == (strip_pointer_metadata(s as pointer) as *T),
    };

pred opt_array_share<'a, T, N>(t: thread_id_t, o: std::option::Option<&'a [T; N]>) =
    match o {
        Option::None => true,
        Option::Some(r) => [_](<[T; N]>.share('a, t, r)),
    };

lem foreach_own_send<T>(t0: thread_id_t, t1: thread_id_t)
    req foreach(?xs, own::<T>(t0)) &*& type_interp::<T>() &*& is_Send(typeid(T)) == true;
    ens foreach(xs, own::<T>(t1)) &*& type_interp::<T>();
{
    open foreach(xs, own::<T>(t0));
    match xs {
        nil => {}
        cons(x, xs0) => {
            open own::<T>(t0)(x);
            Send::send::<T>(t0, t1, x);
            close own::<T>(t1)(x);
            foreach_own_send::<T>(t0, t1);
        }
    }
    close foreach(xs, own::<T>(t1));
}

lem array_fbc_send<T>(k: lifetime_t, t0: thread_id_t, t1: thread_id_t, data: *T, len: usize)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*&
        full_borrow(k, array_fbc::<T>(t0, data, len));
    ens type_interp::<T>() &*&
        full_borrow(k, array_fbc::<T>(t1, data, len));
{
    produce_lem_ptr_chunk implies(array_fbc::<T>(t0, data, len), array_fbc::<T>(t1, data, len))() {
        ghost_rec_perm_top_weaken(type_depth(typeid(T)));
        produce_lem_ptr_chunk with_type_interp_body<T>(array_fbc::<T>(t0, data, len), array_fbc::<T>(t1, data, len))() {
            open array_fbc::<T>(t0, data, len)();
            foreach_own_send::<T>(t0, t1);
            close array_fbc::<T>(t1, data, len)();
        } {
            with_type_interp::<T>();
        }
        ghost_rec_perm_top_unweaken();
    } {
        produce_lem_ptr_chunk implies(array_fbc::<T>(t1, data, len), array_fbc::<T>(t0, data, len))() {
            ghost_rec_perm_top_weaken(type_depth(typeid(T)));
            produce_lem_ptr_chunk with_type_interp_body<T>(array_fbc::<T>(t1, data, len), array_fbc::<T>(t0, data, len))() {
                open array_fbc::<T>(t1, data, len)();
                foreach_own_send::<T>(t1, t0);
                close array_fbc::<T>(t0, data, len)();
            } {
                with_type_interp::<T>();
            }
            ghost_rec_perm_top_unweaken();
        } {
            full_borrow_implies(k, array_fbc::<T>(t0, data, len), array_fbc::<T>(t1, data, len));
        }
    }
}

lem slice_fbc_send<T>(k: lifetime_t, t0: thread_id_t, t1: thread_id_t, s: *[T])
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*&
        full_borrow(k, <[T]>.full_borrow_content(t0, s));
    ens type_interp::<T>() &*&
        full_borrow(k, <[T]>.full_borrow_content(t1, s));
{
    produce_lem_ptr_chunk implies(<[T]>.full_borrow_content(t0, s), <[T]>.full_borrow_content(t1, s))() {
        ghost_rec_perm_top_weaken(type_depth(typeid(T)));
        produce_lem_ptr_chunk with_type_interp_body<T>(<[T]>.full_borrow_content(t0, s), <[T]>.full_borrow_content(t1, s))() {
            open slice_full_borrow_content::<T>(t0, s)();
            foreach_own_send::<T>(t0, t1);
            close slice_full_borrow_content::<T>(t1, s)();
        } {
            with_type_interp::<T>();
        }
        ghost_rec_perm_top_unweaken();
    } {
        produce_lem_ptr_chunk implies(<[T]>.full_borrow_content(t1, s), <[T]>.full_borrow_content(t0, s))() {
            ghost_rec_perm_top_weaken(type_depth(typeid(T)));
            produce_lem_ptr_chunk with_type_interp_body<T>(<[T]>.full_borrow_content(t1, s), <[T]>.full_borrow_content(t0, s))() {
                open slice_full_borrow_content::<T>(t1, s)();
                foreach_own_send::<T>(t1, t0);
                close slice_full_borrow_content::<T>(t0, s)();
            } {
                with_type_interp::<T>();
            }
            ghost_rec_perm_top_unweaken();
        } {
            full_borrow_implies(k, <[T]>.full_borrow_content(t0, s), <[T]>.full_borrow_content(t1, s));
        }
    }
}

lem array_share_sync<T>(k: lifetime_t, t0: thread_id_t, t1: thread_id_t, l: *T, len: usize)
    req [_]array_share::<T>(k, t0, l, len) &*& type_interp::<T>() &*& is_Sync(typeid(T)) == true &*& 0 <= len;
    ens array_share::<T>(k, t1, l, len) &*& type_interp::<T>();
{
    open array_share::<T>(k, t0, l, len);
    if len == 0 {
        close array_share::<T>(k, t1, l, 0);
    } else {
        Sync::sync::<T>(k, t0, t1, l);
        array_share_sync::<T>(k, t0, t1, l + 1, len - 1);
        leak array_share::<T>(k, t1, l + 1, len - 1);
        close array_share::<T>(k, t1, l, len);
    }
}

lem array_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *T, len: usize)
    req [_]array_share::<T>(k, t, l, len) &*& type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& 0 <= len;
    ens array_share::<T>(k1, t, l, len) &*& type_interp::<T>();
{
    open array_share::<T>(k, t, l, len);
    if len == 0 {
        close array_share::<T>(k1, t, l, 0);
    } else {
        share_mono::<T>(k, k1, t, l);
        array_share_mono::<T>(k, k1, t, l + 1, len - 1);
        leak array_share::<T>(k1, t, l + 1, len - 1);
        close array_share::<T>(k1, t, l, len);
    }
}

lem array_fbc_share_full_m<T>(k: lifetime_t, t: thread_id_t, p: *T, len: usize)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, array_fbc::<T>(t, p, len)) &*& 0 <= len;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share::<T>(k, t, p, len);
{
    let p1 = p;
    let n = len;
    while true
        req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& full_borrow(k, array_fbc::<T>(t, p1, n)) &*& 0 <= n;
        ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share::<T>(k, t, old_p1, old_n);
        decreases n;
    {
        if n == 0 {
            leak full_borrow(_, _);
            close array_share::<T>(k, t, p1, 0);
            leak array_share::<T>(k, t, p1, 0);
            break;
        }
        open_full_borrow_strong_m_(k, array_fbc::<T>(t, p1, n));
        open array_fbc::<T>(t, p1, n)();
        open array::<T>(p1, n, ?elems);
        open foreach(elems, own::<T>(t));
        assert *p1 |-> ?v &*& elems == cons(v, ?elems0);
        open own::<T>(t)(v);
        close_full_borrow_content::<T>(t, p1);
        close array_fbc::<T>(t, p1 + 1, n - 1)();
        close sep(<T>.full_borrow_content(t, p1), array_fbc::<T>(t, p1 + 1, n - 1))();
        produce_lem_ptr_chunk restore_full_borrow_(True, sep(<T>.full_borrow_content(t, p1), array_fbc::<T>(t, p1 + 1, n - 1)), array_fbc::<T>(t, p1, n))() {
            open True();
            open sep(<T>.full_borrow_content(t, p1), array_fbc::<T>(t, p1 + 1, n - 1))();
            open_full_borrow_content::<T>(t, p1);
            open array_fbc::<T>(t, p1 + 1, n - 1)();
            assert *p1 |-> ?elem &*& array::<T>(p1 + 1, n - 1, ?rest_elems);
            close own::<T>(t)(elem);
            close foreach(cons(elem, rest_elems), own::<T>(t));
            close array::<T>(p1, n, cons(elem, rest_elems));
            close array_fbc::<T>(t, p1, n)();
        } {
            close True();
            close_full_borrow_strong_m_();
        }
        full_borrow_split_m(k, <T>.full_borrow_content(t, p1), array_fbc::<T>(t, p1 + 1, n - 1));
        share_full_borrow_m::<T>(k, t, p1);
        p1 = p1 + 1;
        n = n - 1;
        recursive_call();
        close array_share::<T>(k, t, old_p1, old_n);
        leak array_share::<T>(k, t, old_p1, old_n);
    }
}

lem array_share_mono_sub<T0, T1>(k0: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *T0, len: usize)
    req [_]array_share::<T0>(k0, t, l, len) &*& type_interp::<T0>() &*& type_interp::<T1>() &*&
        lifetime_inclusion(k1, k0) == true &*& is_subtype_of::<T0, T1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*& 0 <= len;
    ens array_share::<T1>(k1, t, l as *T1, len) &*& type_interp::<T0>() &*& type_interp::<T1>();
{
    open array_share::<T0>(k0, t, l, len);
    if len == 0 {
        close array_share::<T1>(k1, t, l as *T1, 0);
    } else {
        share_mono::<T0>(k0, k1, t, l);
        std::slice::share_sub::<T0, T1>(k1, t, l);
        array_share_mono_sub::<T0, T1>(k0, k1, t, l + 1, len - 1);
        assert ((l + 1) as *T1) == ((l as *T1) + 1);
        leak array_share::<T1>(k1, t, (l as *T1) + 1, len - 1);
        close array_share::<T1>(k1, t, l as *T1, len);
    }
}

lem shared_slice_valid_sync<'a, T>(t0: thread_id_t, t1: thread_id_t, s: *const [T])
    req type_interp::<T>() &*& is_Sync(typeid(T)) == true &*& shared_slice_valid::<'a, T>(t0, s);
    ens type_interp::<T>() &*& shared_slice_valid::<'a, T>(t1, s);
{
    open shared_slice_valid::<'a, T>(t0, s);
    open slice_ptr_valid::<T>(strip_pointer_metadata(s as pointer) as *T, s.len());
    open slice_share::<T>()('a, t0, s);
    array_share_sync::<T>('a, t0, t1, strip_pointer_metadata(s as pointer) as *T, s.len());
    close slice_share::<T>()('a, t1, s);
    leak slice_share::<T>()('a, t1, s);
    close slice_ptr_valid::<T>(strip_pointer_metadata(s as pointer) as *T, s.len());
    close shared_slice_valid::<'a, T>(t1, s);
}

lem shared_slice_valid_mono<'a0, 'a1, T0, T1>(t: thread_id_t, s: *const [T0])
    req type_interp::<T0>() &*& type_interp::<T1>() &*&
        lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true &*&
        shared_slice_valid::<'a0, T0>(t, s);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*&
        shared_slice_valid::<'a1, T1>(t, s as *const [T1]);
{
    open shared_slice_valid::<'a0, T0>(t, s);
    let base = strip_pointer_metadata(s as pointer) as *T0;
    open slice_ptr_valid::<T0>(base, s.len());
    open slice_share::<T0>()('a0, t, s);
    std::slice::is_subtype_of_layout::<T0, T1>();
    array_share_mono_sub::<T0, T1>('a0, 'a1, t, base, s.len());
    let s1 = s as *const [T1];
    assert (strip_pointer_metadata(s1 as pointer) as *T1) == (base as *T1);
    assert s1.len() == s.len();
    close slice_share::<T1>()('a1, t, s1);
    leak slice_share::<T1>()('a1, t, s1);
    close slice_ptr_valid::<T1>(base as *T1, s1.len());
    close shared_slice_valid::<'a1, T1>(t, s1);
}

lem mut_slice_valid_send<'a, T>(t0: thread_id_t, t1: thread_id_t, s: *mut [T])
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*& mut_slice_valid::<'a, T>(t0, s);
    ens type_interp::<T>() &*& mut_slice_valid::<'a, T>(t1, s);
{
    open mut_slice_valid::<'a, T>(t0, s);
    array_fbc_send::<T>('a, t0, t1, strip_pointer_metadata(s as pointer) as *T, s.len());
    close mut_slice_valid::<'a, T>(t1, s);
}

lem mut_slice_valid_mono<'a0, 'a1, T>(t: thread_id_t, s: *mut [T])
    req lifetime_inclusion('a1, 'a0) == true &*& mut_slice_valid::<'a0, T>(t, s);
    ens mut_slice_valid::<'a1, T>(t, s);
{
    open mut_slice_valid::<'a0, T>(t, s);
    full_borrow_mono('a0, 'a1, array_fbc::<T>(t, strip_pointer_metadata(s as pointer) as *T, s.len()));
    close mut_slice_valid::<'a1, T>(t, s);
}

lem make_empty_mut_slice_valid<'a, T>(t: thread_id_t, s: *mut [T])
    nonghost_callers_only
    req s.len() == 0 &*&
        (strip_pointer_metadata(s as pointer) as *T) != 0 &*&
        ((strip_pointer_metadata(s as pointer) as *T) as usize) % std::mem::align_of::<T>() == 0 &*&
        pointer_within_limits(strip_pointer_metadata(s as pointer) as *T) == true &*&
        (s as *T) == (strip_pointer_metadata(s as pointer) as *T);
    ens mut_slice_valid::<'a, T>(t, s);
{
    let base = strip_pointer_metadata(s as pointer) as *T;
    close array::<T>(base, 0, nil);
    close foreach(nil, own::<T>(t));
    close array_fbc::<T>(t, base, 0)();
    borrow('a, array_fbc::<T>(t, base, 0));
    leak borrow_end_token('a, array_fbc::<T>(t, base, 0));
    close slice_ptr_valid::<T>(base, 0);
    close mut_slice_valid::<'a, T>(t, s);
}

lem begin_shared_reborrow_init<S>(p: *S, k: lifetime_t) -> *S
    nonghost_callers_only
    req *p |-> ?v &*& lifetime_token(k);
    ens [1/2](*p |-> v) &*& [1/2](*result |-> v) &*&
        ref_precreated_token(p, result) &*& ref_readonly_end_token(result, p, 1/2) &*&
        [_]frac_borrow(k, ref_initialized_(result)) &*&
        borrow_end_token(k, ref_initialized_(result)) &*&
        lifetime_token(k);
{
    let r = precreate_ref(p);
    init_ref_readonly(r, 1/2);
    close ref_initialized_::<S>(r)();
    borrow(k, ref_initialized_(r));
    full_borrow_into_frac(k, ref_initialized_(r));
    return r;
}

lem end_shared_reborrow<S>(p: *S, r: *S, k: lifetime_t)
    nonghost_callers_only
    req [1/2](*p |-> ?v) &*& [1/2](*r |-> v) &*&
        ref_readonly_end_token(r, p, 1/2) &*&
        borrow_end_token(k, ref_initialized_(r)) &*&
        lifetime_token(k);
    ens *p |-> v;
{
    end_lifetime(k);
    borrow_end(k, ref_initialized_(r));
    open ref_initialized_::<S>(r)();
    end_ref_readonly(r);
}

fix iter_valid<T>(ptr: std::ptr::NonNull<T>, end_or_len: *T, len: usize) -> bool {
    0 <= len && len <= usize::MAX &&
    ptr.as_ptr() as usize % std::mem::align_of::<T>() == 0 &&
    len * std::mem::size_of::<T>() <= isize::MAX &&
    pointer_within_limits(ptr.as_ptr()) == true &&
    pointer_within_limits(ptr.as_ptr() + len) == true &&
    if std::mem::size_of::<T>() == 0 {
        (end_or_len as usize) == len
    } else {
        end_or_len == ptr.as_ptr() + len &&
        end_or_len != 0 &&
        pointer_within_limits(end_or_len) == true &&
        (ptr.as_ptr() as usize) <= (end_or_len as usize) &&
        ((end_or_len as usize) - (ptr.as_ptr() as usize)) == len * std::mem::size_of::<T>()
    }
}

lem ptr_add_nonneg_props<T>(p: *T, n: usize)
    req 0 <= n &*& n <= usize::MAX &*& p != 0 &*&
        pointer_within_limits(p) == true &*& pointer_within_limits(p + n) == true &*&
        n * std::mem::size_of::<T>() <= isize::MAX &*& std::mem::size_of::<T>() > 0;
    ens (p + n) != 0 &*& (p as usize) <= ((p + n) as usize) &*&
        ((p + n) as usize) - (p as usize) == n * std::mem::size_of::<T>();
{
    mul_mono_l(0, n, std::mem::size_of::<T>());
}

lem iter_valid_offset_from<T>(ptr: std::ptr::NonNull<T>, end_or_len: *T, len: usize)
    req iter_valid::<T>(ptr, end_or_len, len) == true &*& std::mem::size_of::<T>() > 0;
    ens (end_or_len as usize - ptr.as_ptr() as usize) % std::mem::size_of::<T>() == 0 &*&
        (end_or_len as usize - ptr.as_ptr() as usize) / std::mem::size_of::<T>() == len &*&
        (ptr.as_ptr() == end_or_len) == (len == 0) &*&
        ((ptr.as_ptr() as usize) == (end_or_len as usize)) == (len == 0);
{
    div_rem_nonneg_unique(len * std::mem::size_of::<T>(), std::mem::size_of::<T>(), len, 0);
    std::ptr::NonNull_Sized_as_ptr(ptr);
    if len == 0 {
        assert ptr.as_ptr() == end_or_len;
    } else {
        mul_mono_l(1, len, std::mem::size_of::<T>());
        assert (ptr.as_ptr() as usize) < (end_or_len as usize);
        if ptr.as_ptr() == end_or_len {
            assert false;
        }
    }
}

lem iter_valid_adv<T>(ptr: std::ptr::NonNull<T>, end_or_len: *T, len: usize, off: usize)
    req iter_valid::<T>(ptr, end_or_len, len) == true &*& 0 <= off &*& off <= len &*& std::mem::size_of::<T>() > 0;
    ens off * std::mem::size_of::<T>() <= isize::MAX &*&
        pointer_within_limits(ptr.as_ptr() + off) == true &*&
        (ptr.as_ptr() + off) != 0 &*&
        iter_valid::<T>(std::ptr::NonNull::new(ptr.as_ptr() + off), end_or_len, len - off) == true;
{
    close slice_ptr_valid::<T>(ptr.as_ptr(), len);
    ptr_subrange_valid::<T>(ptr.as_ptr(), len, off, len - off);
    open slice_ptr_valid::<T>(ptr.as_ptr(), len);
    open slice_ptr_valid::<T>(ptr.as_ptr() + off, len - off);
    mul_mono_l(0, off, std::mem::size_of::<T>());
    mul_mono_l(off, len, std::mem::size_of::<T>());
    ptr_add_nonneg_props::<T>(ptr.as_ptr(), off);
    ptr_add_nonneg_props::<T>(ptr.as_ptr() + off, len - off);
}

lem iter_valid_dec<T>(ptr: std::ptr::NonNull<T>, end_or_len: *T, len: usize, off: usize)
    req iter_valid::<T>(ptr, end_or_len, len) == true &*& 0 <= off &*& off <= len &*& std::mem::size_of::<T>() > 0;
    ens off * std::mem::size_of::<T>() <= isize::MAX &*&
        (end_or_len - off) == ptr.as_ptr() + (len - off) &*&
        pointer_within_limits(end_or_len - off) == true &*&
        (end_or_len - off) != 0 &*&
        iter_valid::<T>(ptr, end_or_len - off, len - off) == true;
{
    std::ptr::NonNull_Sized_as_ptr(ptr);
    close slice_ptr_valid::<T>(ptr.as_ptr(), len);
    ptr_subrange_valid::<T>(ptr.as_ptr(), len, 0, len - off);
    open slice_ptr_valid::<T>(ptr.as_ptr(), len);
    open slice_ptr_valid::<T>(ptr.as_ptr(), len - off);
    mul_mono_l(0, off, std::mem::size_of::<T>());
    mul_mono_l(off, len, std::mem::size_of::<T>());
    ptr_add_nonneg_props::<T>(ptr.as_ptr(), len - off);
}

@*/

#[stable(feature = "boxed_slice_into_iter", since = "1.80.0")]
impl<T> !Iterator for [T] {}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> IntoIterator for &'a [T] {
    type Item = &'a T;
    type IntoIter = Iter<'a, T>;

    fn into_iter(self) -> Iter<'a, T> {
        self.iter()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> IntoIterator for &'a mut [T] {
    type Item = &'a mut T;
    type IntoIter = IterMut<'a, T>;

    fn into_iter(self) -> IterMut<'a, T> {
        self.iter_mut()
    }
}

/// Immutable slice iterator
///
/// This struct is created by the [`iter`] method on [slices].
///
/// # Examples
///
/// Basic usage:
///
/// ```
/// // First, we need a slice to call the `iter` method on:
/// let slice = &[1, 2, 3];
///
/// // Then we call `iter` on the slice to get the `Iter` iterator,
/// // and iterate over it:
/// for element in slice.iter() {
///     println!("{element}");
/// }
///
/// // This for loop actually already works without calling `iter`:
/// for element in slice {
///     println!("{element}");
/// }
/// ```
///
/// [`iter`]: slice::iter
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[rustc_diagnostic_item = "SliceIter"]
pub struct Iter<'a, T: 'a> {
    /// The pointer to the next element to return, or the past-the-end location
    /// if the iterator is empty.
    ///
    /// This address will be used for all ZST elements, never changed.
    ptr: NonNull<T>,
    /// For non-ZSTs, the non-null pointer to the past-the-end element.
    ///
    /// For ZSTs, this is `ptr::without_provenance_mut(len)`.
    end_or_len: *const T,
    _marker: PhantomData<&'a T>,
}

/*@
pred<'a, T> <slice::iter::Iter<'a, T>>.own(t, s) =
    [_]array_share::<T>('a, t, s.ptr.as_ptr(), ?len) &*&
    iter_valid::<T>(s.ptr, s.end_or_len, len) == true;

pred Iter_own_len<'a, T>(t: thread_id_t, s: slice::iter::Iter<'a, T>, len: usize) =
    [_]array_share::<T>('a, t, s.ptr.as_ptr(), len) &*&
    iter_valid::<T>(s.ptr, s.end_or_len, len) == true;

lem close_Iter_own_with_len<'a, T>(t: thread_id_t, s: slice::iter::Iter<'a, T>, len: usize)
    req [_]array_share::<T>('a, t, s.ptr.as_ptr(), len) &*& iter_valid::<T>(s.ptr, s.end_or_len, len) == true;
    ens <slice::iter::Iter<'a, T>>.own(t, s);
{
    close <slice::iter::Iter<'a, T>>.own(t, s);
}

pred_ctor Iter_shared<'a, T>(l: *slice::iter::Iter<'a, T>, s: slice::iter::Iter<'a, T>)(;) =
    (*l).ptr |-> s.ptr &*& (*l).end_or_len |-> s.end_or_len &*& slice::iter::struct_Iter_padding::<'a, T>(l);

pred_ctor Iter_rest<'a, T>(t: thread_id_t, s: slice::iter::Iter<'a, T>)() =
    slice::iter::Iter_own::<'a, T>(t, s);

pred<'a, T> <slice::iter::Iter<'a, T>>.share(k, t, l) =
    [_]exists::<slice::iter::Iter<'a, T>>(?s) &*&
    [_]frac_borrow(k, Iter_shared::<'a, T>(l, s)) &*&
    [_]array_share::<T>('a, t, s.ptr.as_ptr(), ?len) &*&
    iter_valid::<T>(s.ptr, s.end_or_len, len) == true;

lem slice::iter::Iter_share_mono<'a, T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::Iter<'a, T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::Iter_share::<'a, T>(k, t, l);
    ens type_interp::<T>() &*& [_]slice::iter::Iter_share::<'a, T>(k1, t, l);
{
    open slice::iter::Iter_share::<'a, T>()(k, t, l);
    assert [_]exists::<slice::iter::Iter<'a, T>>(?s);
    frac_borrow_mono(k, k1, Iter_shared::<'a, T>(l, s));
    close slice::iter::Iter_share::<'a, T>()(k1, t, l);
    leak slice::iter::Iter_share::<'a, T>()(k1, t, l);
}

lem slice::iter::Iter_share_full<'a, T>(k: lifetime_t, t: thread_id_t, l: *slice::iter::Iter<'a, T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::Iter_full_borrow_content::<'a, T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::Iter_share::<'a, T>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::Iter_full_borrow_content::<'a, T>(t, l));
    open slice::iter::Iter_full_borrow_content::<'a, T>(t, l)();
    open slice::iter::Iter_own::<'a, T>(t, ?s);
    assert [_]array_share::<T>('a, t, s.ptr.as_ptr(), ?len);
    close slice::iter::Iter_own::<'a, T>(t, s);
    close Iter_shared::<'a, T>(l, s)();
    close Iter_rest::<'a, T>(t, s)();
    close sep(Iter_shared::<'a, T>(l, s), Iter_rest::<'a, T>(t, s))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(Iter_shared::<'a, T>(l, s), Iter_rest::<'a, T>(t, s)), slice::iter::Iter_full_borrow_content::<'a, T>(t, l))() {
        open True();
        open sep(Iter_shared::<'a, T>(l, s), Iter_rest::<'a, T>(t, s))();
        open Iter_shared::<'a, T>(l, s)();
        open Iter_rest::<'a, T>(t, s)();
        close slice::iter::Iter_full_borrow_content::<'a, T>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, Iter_shared::<'a, T>(l, s), Iter_rest::<'a, T>(t, s));
    full_borrow_into_frac_m(k, Iter_shared::<'a, T>(l, s));
    leak full_borrow(k, Iter_rest::<'a, T>(t, s));
    close exists::<slice::iter::Iter<'a, T>>(s);
    leak exists::<slice::iter::Iter<'a, T>>(s);
    close slice::iter::Iter_share::<'a, T>()(k, t, l);
    leak slice::iter::Iter_share::<'a, T>()(k, t, l);
}

lem slice::iter::Iter_sync<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Sync(typeid(slice::iter::Iter<'a, T>)) == true &*& [_]slice::iter::Iter_share::<'a, T>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& [_]slice::iter::Iter_share::<'a, T>(k, t1, l);
{
    open slice::iter::Iter_share::<'a, T>()(k, t0, l);
    assert [_]exists::<slice::iter::Iter<'a, T>>(?s);
    assert [_]array_share::<T>('a, t0, s.ptr.as_ptr(), ?len);
    array_share_sync::<T>('a, t0, t1, s.ptr.as_ptr(), len);
    leak array_share::<T>('a, t1, s.ptr.as_ptr(), len);
    close slice::iter::Iter_share::<'a, T>()(k, t1, l);
    leak slice::iter::Iter_share::<'a, T>()(k, t1, l);
}

lem slice::iter::init_ref_Iter<'a, T>(p: *slice::iter::Iter<'a, T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::Iter_share::<'a, T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::Iter_share::<'a, T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::Iter_share::<'a, T>()(k, t, x);
    assert [_]exists::<slice::iter::Iter<'a, T>>(?s);
    slice::iter::open_ref_init_perm_Iter::<'a, T>(p);
    let klong = open_frac_borrow_strong_m(k, Iter_shared::<'a, T>(x, s), q);
    open [?f]Iter_shared::<'a, T>(x, s)();
    init_ref_readonly(&(*p).ptr, 1/2);
    init_ref_readonly(&(*p).end_or_len, 1/2);
    slice::iter::init_ref_padding_Iter::<'a, T>(p, 1/2);
    {
        pred P() = ref_padding_initialized(p) &*& ref_initialized(&(*p).ptr) &*& ref_initialized(&(*p).end_or_len);
        close [1 - f/2]P();
        slice::iter::close_ref_initialized_Iter::<'a, T>(p);
        open P();
    }
    {
        pred Ctx() =
            ref_padding_end_token(p, x, f/2) &*& [f/2]slice::iter::struct_Iter_padding::<'a, T>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
            ref_readonly_end_token(&(*p).ptr, &(*x).ptr, f/2) &*& [f/2]((*x).ptr |-> s.ptr) &*& [1 - f/2]ref_initialized(&(*p).ptr) &*&
            ref_readonly_end_token(&(*p).end_or_len, &(*x).end_or_len, f/2) &*& [f/2]((*x).end_or_len |-> s.end_or_len) &*& [1 - f/2]ref_initialized(&(*p).end_or_len);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            scaledp(f/2, sep_(ref_initialized_(p), Iter_shared::<'a, T>(p, s))),
            klong,
            f,
            Iter_shared::<'a, T>(x, s)
        )() {
            open scaledp(f/2, sep_(ref_initialized_(p), Iter_shared::<'a, T>(p, s)))();
            open sep_(ref_initialized_(p), Iter_shared::<'a, T>(p, s))();
            open ref_initialized_::<slice::iter::Iter<'a, T>>(p)();
            open Iter_shared::<'a, T>(p, s)();
            slice::iter::open_ref_initialized_Iter::<'a, T>(p);
            open Ctx();
            end_ref_readonly(&(*p).ptr);
            end_ref_readonly(&(*p).end_or_len);
            slice::iter::end_ref_padding_Iter::<'a, T>(p);
            close [f]Iter_shared::<'a, T>(x, s)();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<slice::iter::Iter<'a, T>>(p)();
            close [f/2]Iter_shared::<'a, T>(p, s)();
            close [f/2]sep_(ref_initialized_(p), Iter_shared::<'a, T>(p, s))();
            close scaledp(f/2, sep_(ref_initialized_(p), Iter_shared::<'a, T>(p, s)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), Iter_shared::<'a, T>(p, s))));
            full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(p), Iter_shared::<'a, T>(p, s))));
            frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), Iter_shared::<'a, T>(p, s)));
            frac_borrow_split(k, ref_initialized_(p), Iter_shared::<'a, T>(p, s));
        }
    }
    close slice::iter::Iter_share::<'a, T>()(k, t, p);
    leak slice::iter::Iter_share::<'a, T>()(k, t, p);
}

lem slice::iter::Iter_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& slice::iter::Iter_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& slice::iter::Iter_own::<'a1, T1>(t, slice::iter::Iter::<'a1, T1> { ptr: upcast(v.ptr), end_or_len: v.end_or_len as *T1 });
{
    open slice::iter::Iter_own::<'a0, T0>(t, v);
    assert [_]array_share::<T0>('a0, t, v.ptr.as_ptr(), ?len);
    std::ptr::NonNull_upcast::<T0, T1>(v.ptr);
    std::slice::is_subtype_of_layout::<T0, T1>();
    array_share_mono_sub::<T0, T1>('a0, 'a1, t, v.ptr.as_ptr(), len);
    leak array_share::<T1>('a1, t, v.ptr.as_ptr() as *T1, len);
    close slice::iter::Iter_own::<'a1, T1>(t, slice::iter::Iter::<'a1, T1> { ptr: upcast(v.ptr), end_or_len: v.end_or_len as *T1 });
}

lem slice::iter::Iter_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(slice::iter::Iter<'a, T>)) == true &*& slice::iter::Iter_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& slice::iter::Iter_own::<'a, T>(t1, v);
{
    open slice::iter::Iter_own::<'a, T>(t0, v);
    assert [_]array_share::<T>('a, t0, v.ptr.as_ptr(), ?len);
    array_share_sync::<T>('a, t0, t1, v.ptr.as_ptr(), len);
    leak array_share::<T>('a, t1, v.ptr.as_ptr(), len);
    close slice::iter::Iter_own::<'a, T>(t1, v);
}
@*/

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug> fmt::Debug for Iter<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Iter").field(&self.as_slice()).finish()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Sync> Sync for Iter<'_, T> {}
#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Sync> Send for Iter<'_, T> {}

impl<'a, T> Iter<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T]) -> Self
    //@ req thread_token(?t) &*& [_](<[T]>.share('a, t, slice));
    //@ ens thread_token(t) &*& Iter_own_len::<'a, T>(t, result, slice.len());
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        let result = call();
        open Iter_own_len::<'a, T>(_t, result, _);
        close <slice::iter::Iter<'a, T>>.own(_t, result);
    }
    @*/
    {
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        //@ open slice_share::<T>()('a, t, slice);
        let len = slice.len();
        let ptr: NonNull<T> = NonNull::from_ref(slice).cast();
        //@ std::slice::slice_ref_valid_inv::<T>(slice);
        // SAFETY: Similar to `IterMut::new`.
        unsafe {
            let end_or_len = if T::IS_ZST {
                without_provenance(len)
            } else {
                //@ ptr_add_nonneg_props::<T>(ptr.as_ptr(), len);
                ptr.as_ptr().add(len)
            };

            let r = Self { ptr, end_or_len, _marker: PhantomData };
            //@ close Iter_own_len::<'a, T>(t, r, len);
            r
        }
    }

    /// Views the underlying data as a subslice of the original data.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // First, we need a slice to call the `iter` method on:
    /// let slice = &[1, 2, 3];
    ///
    /// // Then we call `iter` on the slice to get the `Iter` iterator:
    /// let mut iter = slice.iter();
    /// // Here `as_slice` still returns the whole slice, so this prints "[1, 2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // Now, we call the `next` method to remove the first element from the iterator:
    /// iter.next();
    /// // Here the iterator does not contain the first element of the slice any more,
    /// // so `as_slice` only returns the last two elements of the slice,
    /// // and so this prints "[2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // The underlying slice has not been modified and still contains three elements,
    /// // so this prints "[1, 2, 3]":
    /// println!("{:?}", slice);
    /// ```
    #[must_use]
    #[stable(feature = "iter_to_slice", since = "1.4.0")]
    #[inline]
    pub fn as_slice(&self) -> &'a [T]
    //@ req thread_token(?t) &*& [_](<slice::iter::Iter<'a, T>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& [_](<[T]>.share('a, t, result));
    //@ on_unwind_ens false;
    {
        //@ assert thread_token(t);
        //@ produce_type_interp::<slice::iter::Iter<'a, T>>();
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_share::<slice::iter::Iter<'a, T>>(k, t, self_ref);
        //@ leak type_interp::<slice::iter::Iter<'a, T>>();
        //@ open_frac_borrow(k, ref_initialized_(self_ref), q/2);
        //@ open [?f_ri]ref_initialized_::<slice::iter::Iter<'a, T>>(self_ref)();
        //@ let_lft 'k = k;
        let r = unsafe { &*(self as *const Self) }.make_slice/*@::<'a, T, 'k>@*/();
        //@ close [f_ri]ref_initialized_::<slice::iter::Iter<'a, T>>(self_ref)();
        //@ close_frac_borrow(f_ri, ref_initialized_(self_ref));
        r
    }
}

iterator! {struct Iter -> *const T, &'a T, const, {/* no mut */}, as_ref, each_ref, {
    fn is_sorted_by<F>(self, mut compare: F) -> bool
    where
        Self: Sized,
        F: FnMut(&Self::Item, &Self::Item) -> bool,
    {
        self.as_slice().is_sorted_by(|a, b| compare(&a, &b))
    }
}}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Clone for Iter<'_, T> {
    #[inline]
    fn clone(&self) -> Self {
        Iter { ptr: self.ptr, end_or_len: self.end_or_len, _marker: self._marker }
    }
}

#[stable(feature = "slice_iter_as_ref", since = "1.13.0")]
impl<T> AsRef<[T]> for Iter<'_, T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

#[unstable(feature = "ub_checks", issue = "none")]
impl<T> Invariant for Iter<'_, T> {
    /// An iterator can be safely used if its pointer can be read for its current length.
    ///
    /// If the type is a ZST or the encoded length is `0`, the only safety requirement is that
    /// its pointer is aligned (since zero-size access is always safe for aligned pointers).
    ///
    /// For other cases, we need to ensure that it is safe to read the memory between
    /// `self.ptr` and `self.end_or_len`.
    fn is_safe(&self) -> bool {
        let ty_size = crate::mem::size_of::<T>();
        // Use `abs_diff` since `end_or_len` may be smaller than `ptr` if `T` is a ZST.
        let distance = self.ptr.addr().get().abs_diff(self.end_or_len.addr());
        if ty_size == 0 || distance == 0 {
            self.ptr.is_aligned()
        } else {
            let slice_ptr: *const [T] =
                crate::ptr::from_raw_parts(self.ptr.as_ptr(), distance / ty_size);
            crate::ub_checks::same_allocation(self.ptr.as_ptr(), self.end_or_len)
                && self.ptr.addr().get() <= self.end_or_len.addr()
                && distance % ty_size == 0
                && crate::ub_checks::can_dereference(slice_ptr)
        }
    }
}

/// Mutable slice iterator.
///
/// This struct is created by the [`iter_mut`] method on [slices].
///
/// # Examples
///
/// Basic usage:
///
/// ```
/// // First, we need a slice to call the `iter_mut` method on:
/// let slice = &mut [1, 2, 3];
///
/// // Then we call `iter_mut` on the slice to get the `IterMut` iterator,
/// // iterate over it and increment each element value:
/// for element in slice.iter_mut() {
///     *element += 1;
/// }
///
/// // We now have "[2, 3, 4]":
/// println!("{slice:?}");
/// ```
///
/// [`iter_mut`]: slice::iter_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct IterMut<'a, T: 'a> {
    /// The pointer to the next element to return, or the past-the-end location
    /// if the iterator is empty.
    ///
    /// This address will be used for all ZST elements, never changed.
    ptr: NonNull<T>,
    /// For non-ZSTs, the non-null pointer to the past-the-end element.
    ///
    /// For ZSTs, this is `ptr::without_provenance_mut(len)`.
    end_or_len: *mut T,
    _marker: PhantomData<&'a mut T>,
}

/*@
pred<'a, T> <slice::iter::IterMut<'a, T>>.own(t, s) =
    [_]exists::<usize>(?len) &*&
    full_borrow('a, array_fbc::<T>(t, s.ptr.as_ptr(), len)) &*&
    iter_valid::<T>(s.ptr, s.end_or_len, len) == true;

pred mut_arr<'a, T>(t: thread_id_t, ptr: *T, len: usize) =
    full_borrow('a, array_fbc::<T>(t, ptr, len));

pred IterMut_own_len<'a, T>(t: thread_id_t, s: slice::iter::IterMut<'a, T>, len: usize) =
    full_borrow('a, array_fbc::<T>(t, s.ptr.as_ptr(), len)) &*&
    iter_valid::<T>(s.ptr, s.end_or_len, len) == true;

lem close_IterMut_own_with_len<'a, T>(t: thread_id_t, s: slice::iter::IterMut<'a, T>, len: usize)
    req full_borrow('a, array_fbc::<T>(t, s.ptr.as_ptr(), len)) &*& iter_valid::<T>(s.ptr, s.end_or_len, len) == true;
    ens <slice::iter::IterMut<'a, T>>.own(t, s);
{
    close exists::<usize>(len);
    leak exists::<usize>(len);
    close <slice::iter::IterMut<'a, T>>.own(t, s);
}

pred_ctor IterMut_shared<'a, T>(l: *slice::iter::IterMut<'a, T>, s: slice::iter::IterMut<'a, T>)(;) =
    (*l).ptr |-> s.ptr &*& (*l).end_or_len |-> s.end_or_len &*& slice::iter::struct_IterMut_padding::<'a, T>(l);

pred<'a, T> <slice::iter::IterMut<'a, T>>.share(k, t, l) =
    [_]exists::<slice::iter::IterMut<'a, T>>(?s) &*&
    [_]frac_borrow(k, IterMut_shared::<'a, T>(l, s)) &*&
    [_]array_share::<T>(k, t, s.ptr.as_ptr(), ?len) &*&
    iter_valid::<T>(s.ptr, s.end_or_len, len) == true;

lem slice::iter::IterMut_share_mono<'a, T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::IterMut<'a, T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::IterMut_share::<'a, T>(k, t, l);
    ens type_interp::<T>() &*& [_]slice::iter::IterMut_share::<'a, T>(k1, t, l);
{
    open slice::iter::IterMut_share::<'a, T>()(k, t, l);
    assert [_]exists::<slice::iter::IterMut<'a, T>>(?s);
    assert [_]array_share::<T>(k, t, s.ptr.as_ptr(), ?len);
    frac_borrow_mono(k, k1, IterMut_shared::<'a, T>(l, s));
    array_share_mono::<T>(k, k1, t, s.ptr.as_ptr(), len);
    leak array_share::<T>(k1, t, s.ptr.as_ptr(), len);
    close slice::iter::IterMut_share::<'a, T>()(k1, t, l);
    leak slice::iter::IterMut_share::<'a, T>()(k1, t, l);
}

lem slice::iter::IterMut_share_full<'a, T>(k: lifetime_t, t: thread_id_t, l: *slice::iter::IterMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::IterMut_full_borrow_content::<'a, T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l &*& lifetime_inclusion(k, 'a) == true;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::IterMut_share::<'a, T>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::IterMut_full_borrow_content::<'a, T>(t, l));
    open slice::iter::IterMut_full_borrow_content::<'a, T>(t, l)();
    open slice::iter::IterMut_own::<'a, T>(t, ?s);
    assert [_]exists::<usize>(?len);
    close IterMut_shared::<'a, T>(l, s)();
    close full_borrow_('a, array_fbc::<T>(t, s.ptr.as_ptr(), len))();
    close sep(IterMut_shared::<'a, T>(l, s), full_borrow_('a, array_fbc::<T>(t, s.ptr.as_ptr(), len)))();
    {
        pred Ctx() = [_]exists::<usize>(len);
        close Ctx();
        produce_lem_ptr_chunk restore_full_borrow_(Ctx, sep(IterMut_shared::<'a, T>(l, s), full_borrow_('a, array_fbc::<T>(t, s.ptr.as_ptr(), len))), slice::iter::IterMut_full_borrow_content::<'a, T>(t, l))() {
            open Ctx();
            open sep(IterMut_shared::<'a, T>(l, s), full_borrow_('a, array_fbc::<T>(t, s.ptr.as_ptr(), len)))();
            open IterMut_shared::<'a, T>(l, s)();
            open full_borrow_('a, array_fbc::<T>(t, s.ptr.as_ptr(), len))();
            close slice::iter::IterMut_own::<'a, T>(t, s);
            close slice::iter::IterMut_full_borrow_content::<'a, T>(t, l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_split_m(k, IterMut_shared::<'a, T>(l, s), full_borrow_('a, array_fbc::<T>(t, s.ptr.as_ptr(), len)));
    full_borrow_into_frac_m(k, IterMut_shared::<'a, T>(l, s));
    full_borrow_unnest_m(k, 'a, array_fbc::<T>(t, s.ptr.as_ptr(), len));
    lifetime_inclusion_refl(k);
    lifetime_inclusion_glb(k, k, 'a);
    full_borrow_mono(lifetime_intersection(k, 'a), k, array_fbc::<T>(t, s.ptr.as_ptr(), len));
    array_fbc_share_full_m::<T>(k, t, s.ptr.as_ptr(), len);
    close exists::<slice::iter::IterMut<'a, T>>(s);
    leak exists::<slice::iter::IterMut<'a, T>>(s);
    close slice::iter::IterMut_share::<'a, T>()(k, t, l);
    leak slice::iter::IterMut_share::<'a, T>()(k, t, l);
}

lem slice::iter::IterMut_sync<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Sync(typeid(slice::iter::IterMut<'a, T>)) == true &*& [_]slice::iter::IterMut_share::<'a, T>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& [_]slice::iter::IterMut_share::<'a, T>(k, t1, l);
{
    open slice::iter::IterMut_share::<'a, T>()(k, t0, l);
    assert [_]exists::<slice::iter::IterMut<'a, T>>(?s);
    assert [_]array_share::<T>(k, t0, s.ptr.as_ptr(), ?len);
    array_share_sync::<T>(k, t0, t1, s.ptr.as_ptr(), len);
    leak array_share::<T>(k, t1, s.ptr.as_ptr(), len);
    close slice::iter::IterMut_share::<'a, T>()(k, t1, l);
    leak slice::iter::IterMut_share::<'a, T>()(k, t1, l);
}

lem slice::iter::init_ref_IterMut<'a, T>(p: *slice::iter::IterMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::IterMut_share::<'a, T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::IterMut_share::<'a, T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::IterMut_share::<'a, T>()(k, t, x);
    assert [_]exists::<slice::iter::IterMut<'a, T>>(?s);
    slice::iter::open_ref_init_perm_IterMut::<'a, T>(p);
    let klong = open_frac_borrow_strong_m(k, IterMut_shared::<'a, T>(x, s), q);
    open [?f]IterMut_shared::<'a, T>(x, s)();
    init_ref_readonly(&(*p).ptr, 1/2);
    init_ref_readonly(&(*p).end_or_len, 1/2);
    slice::iter::init_ref_padding_IterMut::<'a, T>(p, 1/2);
    {
        pred P() = ref_padding_initialized(p) &*& ref_initialized(&(*p).ptr) &*& ref_initialized(&(*p).end_or_len);
        close [1 - f/2]P();
        slice::iter::close_ref_initialized_IterMut::<'a, T>(p);
        open P();
    }
    {
        pred Ctx() =
            ref_padding_end_token(p, x, f/2) &*& [f/2]slice::iter::struct_IterMut_padding::<'a, T>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
            ref_readonly_end_token(&(*p).ptr, &(*x).ptr, f/2) &*& [f/2]((*x).ptr |-> s.ptr) &*& [1 - f/2]ref_initialized(&(*p).ptr) &*&
            ref_readonly_end_token(&(*p).end_or_len, &(*x).end_or_len, f/2) &*& [f/2]((*x).end_or_len |-> s.end_or_len) &*& [1 - f/2]ref_initialized(&(*p).end_or_len);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            scaledp(f/2, sep_(ref_initialized_(p), IterMut_shared::<'a, T>(p, s))),
            klong,
            f,
            IterMut_shared::<'a, T>(x, s)
        )() {
            open scaledp(f/2, sep_(ref_initialized_(p), IterMut_shared::<'a, T>(p, s)))();
            open sep_(ref_initialized_(p), IterMut_shared::<'a, T>(p, s))();
            open ref_initialized_::<slice::iter::IterMut<'a, T>>(p)();
            open IterMut_shared::<'a, T>(p, s)();
            slice::iter::open_ref_initialized_IterMut::<'a, T>(p);
            open Ctx();
            end_ref_readonly(&(*p).ptr);
            end_ref_readonly(&(*p).end_or_len);
            slice::iter::end_ref_padding_IterMut::<'a, T>(p);
            close [f]IterMut_shared::<'a, T>(x, s)();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<slice::iter::IterMut<'a, T>>(p)();
            close [f/2]IterMut_shared::<'a, T>(p, s)();
            close [f/2]sep_(ref_initialized_(p), IterMut_shared::<'a, T>(p, s))();
            close scaledp(f/2, sep_(ref_initialized_(p), IterMut_shared::<'a, T>(p, s)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), IterMut_shared::<'a, T>(p, s))));
            full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(p), IterMut_shared::<'a, T>(p, s))));
            frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), IterMut_shared::<'a, T>(p, s)));
            frac_borrow_split(k, ref_initialized_(p), IterMut_shared::<'a, T>(p, s));
        }
    }
    close slice::iter::IterMut_share::<'a, T>()(k, t, p);
    leak slice::iter::IterMut_share::<'a, T>()(k, t, p);
}

lem slice::iter::IterMut_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& slice::iter::IterMut_own::<'a0, T>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& slice::iter::IterMut_own::<'a1, T>(t, slice::iter::IterMut::<'a1, T> { ptr: upcast(v.ptr), end_or_len: v.end_or_len as *T });
{
    open slice::iter::IterMut_own::<'a0, T>(t, v);
    std::ptr::NonNull_upcast::<T, T>(v.ptr);
    assert [_]exists::<usize>(?len);
    full_borrow_mono('a0, 'a1, array_fbc::<T>(t, v.ptr.as_ptr(), len));
    close slice::iter::IterMut_own::<'a1, T>(t, slice::iter::IterMut::<'a1, T> { ptr: upcast(v.ptr), end_or_len: v.end_or_len as *T });
}

lem slice::iter::IterMut_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(slice::iter::IterMut<'a, T>)) == true &*& slice::iter::IterMut_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& slice::iter::IterMut_own::<'a, T>(t1, v);
{
    open slice::iter::IterMut_own::<'a, T>(t0, v);
    assert [_]exists::<usize>(?len);
    array_fbc_send::<T>('a, t0, t1, v.ptr.as_ptr(), len);
    close slice::iter::IterMut_own::<'a, T>(t1, v);
}
@*/

#[unstable(feature = "ub_checks", issue = "none")]
impl<T> Invariant for IterMut<'_, T> {
    /// This is similar to [Iter] with an extra write requirement.
    ///
    /// It must be safe to write in the memory interval between `self.ptr`
    /// and `self.end_or_len`.
    fn is_safe(&self) -> bool {
        let ty_size = crate::mem::size_of::<T>();
        let distance = self.ptr.addr().get().abs_diff(self.end_or_len.addr());
        if ty_size == 0 || distance == 0 {
            self.ptr.is_aligned()
        } else {
            let slice_ptr: *mut [T] =
                crate::ptr::from_raw_parts_mut(self.ptr.as_ptr(), distance / ty_size);
            crate::ub_checks::same_allocation(self.ptr.as_ptr(), self.end_or_len)
                && self.ptr.addr().get() <= self.end_or_len.addr()
                && distance % ty_size == 0
                && crate::ub_checks::can_dereference(slice_ptr)
                && crate::ub_checks::can_write(slice_ptr)
        }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug> fmt::Debug for IterMut<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("IterMut").field(&unsafe { self.make_slice() }).finish()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Sync> Sync for IterMut<'_, T> {}
#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: Send> Send for IterMut<'_, T> {}

impl<'a, T> IterMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T]) -> Self
    //@ req thread_token(?t) &*& full_borrow('a, <[T]>.full_borrow_content(t, slice));
    //@ ens thread_token(t) &*& <slice::iter::IterMut<'a, T>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        //@ let q = lifetime_token_trade(flft, 1, 'a);
        //@ slice_fb_to_array_fbc::<T>('a, t, slice);
        //@ lifetime_token_trade_back(q, 'a);
        let len = slice.len();
        let ptr: NonNull<T> = NonNull::from_mut(slice).cast();
        //@ std::slice::slice_ref_valid_inv::<T>(slice);
        // SAFETY: There are several things here:
        //
        // `ptr` has been obtained by `slice.as_ptr()` where `slice` is a valid
        // reference thus it is non-NUL and safe to use and pass to
        // `NonNull::new_unchecked` .
        //
        // Adding `slice.len()` to the starting pointer gives a pointer
        // at the end of `slice`. `end` will never be dereferenced, only checked
        // for direct pointer equality with `ptr` to check if the iterator is
        // done.
        //
        // In the case of a ZST, the end pointer is just the length.  It's never
        // used as a pointer at all, and thus it's fine to have no provenance.
        //
        // See the `next_unchecked!` and `is_empty!` macros as well as the
        // `post_inc_start` method for more information.
        unsafe {
            let end_or_len = if T::IS_ZST {
                without_provenance_mut(len)
            } else {
                //@ ptr_add_nonneg_props::<T>(ptr.as_ptr(), len);
                ptr.as_ptr().add(len)
            };

            let r = Self { ptr, end_or_len, _marker: PhantomData };
            //@ close exists::<usize>(len);
            //@ leak exists::<usize>(len);
            //@ close <slice::iter::IterMut<'a, T>>.own(t, r);
            r
        }
    }

    /// Views the underlying data as a subslice of the original data.
    ///
    /// To avoid creating `&mut` references that alias, this is forced
    /// to consume the iterator.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // First, we need a slice to call the `iter_mut` method on:
    /// let mut slice = &mut [1, 2, 3];
    ///
    /// // Then we call `iter_mut` on the slice to get the `IterMut` struct:
    /// let mut iter = slice.iter_mut();
    /// // Now, we call the `next` method to remove the first element of the iterator,
    /// // unwrap and dereference what we get from `next` and increase its value by 1:
    /// *iter.next().unwrap() += 1;
    /// // Here the iterator does not contain the first element of the slice any more,
    /// // so `into_slice` only returns the last two elements of the slice,
    /// // and so this prints "[2, 3]":
    /// println!("{:?}", iter.into_slice());
    /// // The underlying slice still contains three elements, but its first element
    /// // was increased by 1, so this prints "[2, 2, 3]":
    /// println!("{:?}", slice);
    /// ```
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "iter_to_slice", since = "1.4.0")]
    pub fn into_slice(self) -> &'a mut [T]
    //@ req thread_token(?t) &*& <slice::iter::IterMut<'a, T>>.own(t, self);
    //@ ens thread_token(t) &*& full_borrow('a, <[T]>.full_borrow_content(t, result));
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        //@ open <slice::iter::IterMut<'a, T>>.own(t, self);
        //@ assert [_]exists::<usize>(?it_len);
        //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self.ptr, self.end_or_len, it_len); }
        //@ let q = lifetime_token_trade(flft, 1, 'a);
        //@ open_full_borrow(q / 2, 'a, array_fbc::<T>(t, self.ptr.as_ptr(), it_len));
        //@ open array_fbc::<T>(t, self.ptr.as_ptr(), it_len)();
        // SAFETY: the iterator was created from a mutable slice with pointer
        // `self.ptr` and length `len!(self)`. This guarantees that all the prerequisites
        // for `from_raw_parts_mut` are fulfilled.
        let r = unsafe { from_raw_parts_mut(self.ptr.as_ptr(), len!(self)) };
        //@ close array_fbc::<T>(t, self.ptr.as_ptr(), it_len)();
        //@ close_full_borrow(array_fbc::<T>(t, self.ptr.as_ptr(), it_len));
        //@ array_fbc_to_slice_fb::<T>('a, t, r);
        //@ lifetime_token_trade_back(q, 'a);
        r
    }

    /// Views the underlying data as a subslice of the original data.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // First, we need a slice to call the `iter_mut` method on:
    /// let slice = &mut [1, 2, 3];
    ///
    /// // Then we call `iter_mut` on the slice to get the `IterMut` iterator:
    /// let mut iter = slice.iter_mut();
    /// // Here `as_slice` still returns the whole slice, so this prints "[1, 2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // Now, we call the `next` method to remove the first element from the iterator
    /// // and increment its value:
    /// *iter.next().unwrap() += 1;
    /// // Here the iterator does not contain the first element of the slice any more,
    /// // so `as_slice` only returns the last two elements of the slice,
    /// // and so this prints "[2, 3]":
    /// println!("{:?}", iter.as_slice());
    ///
    /// // The underlying slice still contains three elements, but its first element
    /// // was increased by 1, so this prints "[2, 2, 3]":
    /// println!("{:?}", slice);
    /// ```
    #[must_use]
    #[stable(feature = "slice_iter_mut_as_slice", since = "1.53.0")]
    #[inline]
    pub fn as_slice(&self) -> &[T]
    //@ req thread_token(?t) &*& [_](<slice::iter::IterMut<'a, T>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& [_](<[T]>.share(k, t, result));
    //@ on_unwind_ens false;
    {
        //@ produce_type_interp::<slice::iter::IterMut<'a, T>>();
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_share::<slice::iter::IterMut<'a, T>>(k, t, self_ref);
        //@ leak type_interp::<slice::iter::IterMut<'a, T>>();
        //@ open slice::iter::IterMut_share::<'a, T>()(k, t, self_ref);
        //@ assert [_]exists::<slice::iter::IterMut<'a, T>>(?s);
        //@ assert [_]array_share::<T>(k, t, s.ptr.as_ptr(), ?it_len);
        //@ open_frac_borrow(k, IterMut_shared::<'a, T>(self_ref, s), q/2);
        //@ open [?f]IterMut_shared::<'a, T>(self_ref, s)();
        //@ open_frac_borrow(k, ref_initialized_(self_ref), q/2);
        //@ open [?f_ri]ref_initialized_::<slice::iter::IterMut<'a, T>>(self_ref)();
        // SAFETY: `make_slice` returns `&'a [T]`, which this method immediately
        // shortens to `&'_ [T]` tied to `&self`, preventing aliasing `&mut` access.
        //@ let_lft 'k = k;
        let r = unsafe { (&*(self as *const Self)).make_slice/*@::<'a, T, 'k>@*/() };
        //@ close [f_ri]ref_initialized_::<slice::iter::IterMut<'a, T>>(self_ref)();
        //@ close_frac_borrow(f_ri, ref_initialized_(self_ref));
        //@ close [f]IterMut_shared::<'a, T>(self_ref, s)();
        //@ close_frac_borrow(f, IterMut_shared::<'a, T>(self_ref, s));
        r
    }

    /// Views the underlying data as a mutable subslice of the original data.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// #![feature(slice_iter_mut_as_mut_slice)]
    ///
    /// let mut slice: &mut [usize] = &mut [1, 2, 3];
    ///
    /// // First, we get the iterator:
    /// let mut iter = slice.iter_mut();
    /// // Then, we get a mutable slice from it:
    /// let mut_slice = iter.as_mut_slice();
    /// // So if we check what the `as_mut_slice` method returned, we have "[1, 2, 3]":
    /// assert_eq!(mut_slice, &mut [1, 2, 3]);
    ///
    /// // We can use it to mutate the slice:
    /// mut_slice[0] = 4;
    /// mut_slice[2] = 5;
    ///
    /// // Next, we can move to the second element of the slice, checking that
    /// // it yields the value we just wrote:
    /// assert_eq!(iter.next(), Some(&mut 4));
    /// // Now `as_mut_slice` returns "[2, 5]":
    /// assert_eq!(iter.as_mut_slice(), &mut [2, 5]);
    /// ```
    #[must_use]
    // FIXME: Uncomment the `AsMut<[T]>` impl when this gets stabilized.
    #[unstable(feature = "slice_iter_mut_as_mut_slice", issue = "93079")]
    pub fn as_mut_slice(&mut self) -> &mut [T]
    //@ req thread_token(?t) &*& full_borrow(?k, slice::iter::IterMut_full_borrow_content::<'a, T>(t, self)) &*& [?q]lifetime_token(k) &*& lifetime_inclusion(k, 'a) == true;
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& full_borrow(k, <[T]>.full_borrow_content(t, result));
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        //@ open_full_borrow_strong_(k, slice::iter::IterMut_full_borrow_content::<'a, T>(t, self));
        //@ open slice::iter::IterMut_full_borrow_content::<'a, T>(t, self)();
        //@ open slice::iter::IterMut_own::<'a, T>(t, ?self0);
        //@ assert [_]exists::<usize>(?it_len);
        //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, it_len); }
        //@ open_points_to(self);
        //@ let qa = lifetime_token_trade(flft, 1, 'a);
        //@ open_full_borrow(qa / 2, 'a, array_fbc::<T>(t, self0.ptr.as_ptr(), it_len));
        //@ open array_fbc::<T>(t, self0.ptr.as_ptr(), it_len)();
        // SAFETY: the iterator was created from a mutable slice with pointer
        // `self.ptr` and length `len!(self)`. This guarantees that all the prerequisites
        // for `from_raw_parts_mut` are fulfilled.
        let r = unsafe { from_raw_parts_mut(self.ptr.as_ptr(), len!(self)) };
        //@ close array_fbc::<T>(t, self0.ptr.as_ptr(), it_len)();
        //@ close_full_borrow(array_fbc::<T>(t, self0.ptr.as_ptr(), it_len));
        //@ lifetime_token_trade_back(qa, 'a);
        /*@
        {
            pred Ctx() = (*self).ptr |-> self0.ptr &*& (*self).end_or_len |-> self0.end_or_len &*& slice::iter::struct_IterMut_padding::<'a, T>(self) &*& iter_valid::<T>(self0.ptr, self0.end_or_len, it_len) == true;
            close Ctx();
            close full_borrow_('a, array_fbc::<T>(t, self0.ptr.as_ptr(), it_len))();
            produce_lem_ptr_chunk restore_full_borrow_(
                Ctx,
                full_borrow_('a, array_fbc::<T>(t, self0.ptr.as_ptr(), it_len)),
                slice::iter::IterMut_full_borrow_content::<'a, T>(t, self)
            )() {
                open Ctx();
                open full_borrow_('a, array_fbc::<T>(t, self0.ptr.as_ptr(), it_len))();
                close exists::<usize>(it_len);
                leak exists::<usize>(it_len);
                close slice::iter::IterMut_own::<'a, T>(t, self0);
                close slice::iter::IterMut_full_borrow_content::<'a, T>(t, self)();
            } {
                close_full_borrow_strong_();
            }
        }
        @*/
        //@ full_borrow_unnest(k, 'a, array_fbc::<T>(t, self0.ptr.as_ptr(), it_len));
        //@ lifetime_inclusion_glb(k, k, 'a);
        //@ full_borrow_mono(lifetime_intersection(k, 'a), k, array_fbc::<T>(t, self0.ptr.as_ptr(), it_len));
        //@ array_fbc_to_slice_fb::<T>(k, t, r);
        r
    }
}

#[stable(feature = "slice_iter_mut_as_slice", since = "1.53.0")]
impl<T> AsRef<[T]> for IterMut<'_, T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

// #[stable(feature = "slice_iter_mut_as_mut_slice", since = "FIXME")]
// impl<T> AsMut<[T]> for IterMut<'_, T> {
//     fn as_mut(&mut self) -> &mut [T] {
//         self.as_mut_slice()
//     }
// }

iterator! {struct IterMut -> *mut T, &'a mut T, mut, {mut}, as_mut, each_mut, {}}

/// An internal abstraction over the splitting iterators, so that
/// splitn, splitn_mut etc can be implemented once.
#[doc(hidden)]
pub(super) trait SplitIter: DoubleEndedIterator {
    /// Marks the underlying iterator as complete, extracting the remaining
    /// portion of the slice.
    fn finish(&mut self) -> Option<Self::Item>;
}

/// An iterator over subslices separated by elements that match a predicate
/// function.
///
/// This struct is created by the [`split`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 33, 20];
/// let mut iter = slice.split(|num| num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[10, 40][..]));
/// assert_eq!(iter.next(), Some(&[20][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`split`]: slice::split
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct Split<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    // Used for `SplitWhitespace` and `SplitAsciiWhitespace` `as_str` methods
    pub(crate) v: &'a [T],
    pred: P,
    // Used for `SplitAsciiWhitespace` `as_str` method
    pub(crate) finished: bool,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> Split<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a [T], pred: P) -> Self {
        Self { v: slice, pred, finished: false }
    }
    /// Returns a slice which contains items not yet handled by split.
    /// # Example
    ///
    /// ```
    /// #![feature(split_as_slice)]
    /// let slice = [1,2,3,4,5];
    /// let mut split = slice.split(|v| v % 2 == 0);
    /// assert!(split.next().is_some());
    /// assert_eq!(split.as_slice(), &[3,4,5]);
    /// ```
    #[unstable(feature = "split_as_slice", issue = "96137")]
    pub fn as_slice(&self) -> &'a [T] {
        if self.finished { &[] } else { self.v }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for Split<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Split").field("v", &self.v).field("finished", &self.finished).finish()
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rust1", since = "1.0.0")]
impl<T, P> Clone for Split<'_, T, P>
where
    P: Clone + FnMut(&T) -> bool,
{
    fn clone(&self) -> Self {
        Split { v: self.v, pred: self.pred.clone(), finished: self.finished }
    }
}

/*@
pred<'a, T, P> <slice::iter::Split<'a, T, P>>.own(t, s) =
    shared_slice_valid::<'a, T>(t, s.v) &*& <P>.own(t, s.`pred`);

lem slice::iter::Split_drop<'a, T, P>()
    req slice::iter::Split_own::<'a, T, P>(?t, ?s);
    ens <P>.own(t, s.`pred`);
{
    open slice::iter::Split_own::<'a, T, P>(t, s);
    leak shared_slice_valid::<'a, T>(t, s.v);
}

lem slice::iter::Split_own_mono<'a0, 'a1, T0, T1, P0, P1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::Split_own::<'a0, T0, P0>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<P0, P1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::Split_own::<'a1, T1, P1>(t, slice::iter::Split::<'a1, T1, P1> { v: v.v as *[T1], `pred`: upcast(v.`pred`), finished: upcast(v.finished) });
{
    open slice::iter::Split_own::<'a0, T0, P0>(t, v);
    shared_slice_valid_mono::<'a0, 'a1, T0, T1>(t, v.v);
    own_mono::<P0, P1>(t, v.`pred`);
    close slice::iter::Split_own::<'a1, T1, P1>(t, slice::iter::Split::<'a1, T1, P1> { v: v.v as *[T1], `pred`: upcast(v.`pred`), finished: upcast(v.finished) });
}

lem slice::iter::Split_send<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Send(typeid(slice::iter::Split<'a, T, P>)) == true &*& slice::iter::Split_own::<'a, T, P>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<P>() &*& slice::iter::Split_own::<'a, T, P>(t1, v);
{
    open slice::iter::Split_own::<'a, T, P>(t0, v);
    std::slice::is_Send_slice_ref::<'a, T>();
    shared_slice_valid_sync::<'a, T>(t0, t1, v.v);
    Send::send::<P>(t0, t1, v.`pred`);
    close slice::iter::Split_own::<'a, T, P>(t1, v);
}

pred_ctor Split_vf_shared<'a, T, P>(l: *slice::iter::Split<'a, T, P>, v: *const [T], fin: bool)(;) =
    (*l).v |-> v &*& (*l).finished |-> fin &*& slice::iter::struct_Split_padding::<'a, T, P>(l);

pred_ctor Split_vf_init<'a, T, P>(p: *slice::iter::Split<'a, T, P>)(;) =
    ref_padding_initialized(p) &*& ref_initialized(&(*p).v) &*& ref_initialized(&(*p).finished);

pred<'a, T, P> <slice::iter::Split<'a, T, P>>.share(k, t, l) =
    [_]exists::<*const [T]>(?v) &*& [_]exists::<bool>(?fin) &*&
    [_]frac_borrow(k, Split_vf_shared::<'a, T, P>(l, v, fin)) &*&
    [_]shared_slice_valid::<'a, T>(t, v) &*&
    [_](<P>.share(k, t, &(*l).`pred`)) &*&
    pointer_within_limits(&(*l).`pred`) == true;

lem slice::iter::Split_share_mono<'a, T, P>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::Split<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::Split_share::<'a, T, P>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::Split_share::<'a, T, P>(k1, t, l);
{
    open slice::iter::Split_share::<'a, T, P>()(k, t, l);
    assert [_]exists::<*const [T]>(?v) &*& [_]exists::<bool>(?fin);
    frac_borrow_mono(k, k1, Split_vf_shared::<'a, T, P>(l, v, fin));
    share_mono::<P>(k, k1, t, &(*l).`pred`);
    close slice::iter::Split_share::<'a, T, P>()(k1, t, l);
    leak slice::iter::Split_share::<'a, T, P>()(k1, t, l);
}

pred_ctor Split_vf_restore<'a, T>(t: thread_id_t, v: *const [T])() =
    [_]shared_slice_valid::<'a, T>(t, v);

lem slice::iter::Split_share_full<'a, T, P>(k: lifetime_t, t: thread_id_t, l: *slice::iter::Split<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::Split_full_borrow_content::<'a, T, P>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::Split_share::<'a, T, P>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::Split_full_borrow_content::<'a, T, P>(t, l));
    open slice::iter::Split_full_borrow_content::<'a, T, P>(t, l)();
    open slice::iter::Split_own::<'a, T, P>(t, ?s);
    leak shared_slice_valid::<'a, T>(t, s.v);
    open_points_to(l);
    points_to_limits(&(*l).`pred`);
    close Split_vf_shared::<'a, T, P>(l, s.v, s.finished)();
    close_full_borrow_content::<P>(t, &(*l).`pred`);
    close sep(Split_vf_shared::<'a, T, P>(l, s.v, s.finished), <P>.full_borrow_content(t, &(*l).`pred`))();
    produce_lem_ptr_chunk restore_full_borrow_(Split_vf_restore::<'a, T>(t, s.v), sep(Split_vf_shared::<'a, T, P>(l, s.v, s.finished), <P>.full_borrow_content(t, &(*l).`pred`)), slice::iter::Split_full_borrow_content::<'a, T, P>(t, l))() {
        open Split_vf_restore::<'a, T>(t, s.v)();
        open sep(Split_vf_shared::<'a, T, P>(l, s.v, s.finished), <P>.full_borrow_content(t, &(*l).`pred`))();
        open Split_vf_shared::<'a, T, P>(l, s.v, s.finished)();
        open_full_borrow_content::<P>(t, &(*l).`pred`);
        close_points_to(l);
        assert *l |-> ?s1;
        shared_slice_valid_dup::<'a, T>(t, s.v);
        close slice::iter::Split_own::<'a, T, P>(t, s1);
        close slice::iter::Split_full_borrow_content::<'a, T, P>(t, l)();
    } {
        close Split_vf_restore::<'a, T>(t, s.v)();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, Split_vf_shared::<'a, T, P>(l, s.v, s.finished), <P>.full_borrow_content(t, &(*l).`pred`));
    full_borrow_into_frac_m(k, Split_vf_shared::<'a, T, P>(l, s.v, s.finished));
    share_full_borrow_m::<P>(k, t, &(*l).`pred`);
    close exists::<*const [T]>(s.v);
    leak exists::<*const [T]>(s.v);
    close exists::<bool>(s.finished);
    leak exists::<bool>(s.finished);
    close slice::iter::Split_share::<'a, T, P>()(k, t, l);
    leak slice::iter::Split_share::<'a, T, P>()(k, t, l);
}

lem slice::iter::Split_sync<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Sync(typeid(slice::iter::Split<'a, T, P>)) == true &*& [_]slice::iter::Split_share::<'a, T, P>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::Split_share::<'a, T, P>(k, t1, l);
{
    open slice::iter::Split_share::<'a, T, P>()(k, t0, l);
    assert [_]exists::<*const [T]>(?v) &*& [_]exists::<bool>(?fin);
    std::slice::is_Sync_slice_ref::<'a, T>();
    shared_slice_valid_facts::<'a, T>(t0, v);
    let base = strip_pointer_metadata(v as pointer) as *T;
    open slice_share::<T>()('a, t0, v);
    array_share_sync::<T>('a, t0, t1, base, v.len());
    close slice_share::<T>()('a, t1, v);
    leak slice_share::<T>()('a, t1, v);
    close slice_ptr_valid::<T>(base, v.len());
    close shared_slice_valid::<'a, T>(t1, v);
    leak shared_slice_valid::<'a, T>(t1, v);
    Sync::sync::<P>(k, t0, t1, &(*l).`pred`);
    close slice::iter::Split_share::<'a, T, P>()(k, t1, l);
    leak slice::iter::Split_share::<'a, T, P>()(k, t1, l);
}

lem slice::iter::init_ref_Split<'a, T, P>(p: *slice::iter::Split<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::Split_share::<'a, T, P>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::Split_share::<'a, T, P>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::Split_share::<'a, T, P>()(k, t, x);
    assert [_]exists::<*const [T]>(?v) &*& [_]exists::<bool>(?fin);
    slice::iter::open_ref_init_perm_Split::<'a, T, P>(p);
    init_ref_share_m::<P>(k, t, &(*p).`pred`);
    note(pointer_within_limits(ref_origin(&(*p).`pred`)));
    {
        let klong = open_frac_borrow_strong_m(k, Split_vf_shared::<'a, T, P>(x, v, fin), q);
        open [?f]Split_vf_shared::<'a, T, P>(x, v, fin)();
        init_ref_readonly(&(*p).v, 1/2);
        init_ref_readonly(&(*p).finished, 1/2);
        slice::iter::init_ref_padding_Split::<'a, T, P>(p, 1/2);
        {
            pred Ctx() =
                ref_padding_end_token(p, x, f/2) &*& [f/2]slice::iter::struct_Split_padding::<'a, T, P>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
                ref_readonly_end_token(&(*p).v, &(*x).v, f/2) &*& [f/2]((*x).v |-> v) &*& [1 - f/2]ref_initialized(&(*p).v) &*&
                ref_readonly_end_token(&(*p).finished, &(*x).finished, f/2) &*& [f/2]((*x).finished |-> fin) &*& [1 - f/2]ref_initialized(&(*p).finished);
            produce_lem_ptr_chunk frac_borrow_convert_strong(
                Ctx,
                scaledp(f/2, sep_(Split_vf_init::<'a, T, P>(p), Split_vf_shared::<'a, T, P>(p, v, fin))),
                klong,
                f,
                Split_vf_shared::<'a, T, P>(x, v, fin)
            )() {
                open scaledp(f/2, sep_(Split_vf_init::<'a, T, P>(p), Split_vf_shared::<'a, T, P>(p, v, fin)))();
                open sep_(Split_vf_init::<'a, T, P>(p), Split_vf_shared::<'a, T, P>(p, v, fin))();
                open Split_vf_init::<'a, T, P>(p)();
                open Split_vf_shared::<'a, T, P>(p, v, fin)();
                open Ctx();
                end_ref_readonly(&(*p).v);
                end_ref_readonly(&(*p).finished);
                slice::iter::end_ref_padding_Split::<'a, T, P>(p);
                close [f]Split_vf_shared::<'a, T, P>(x, v, fin)();
            } {
                close Ctx();
                close [f/2]Split_vf_init::<'a, T, P>(p)();
                close [f/2]Split_vf_shared::<'a, T, P>(p, v, fin)();
                close [f/2]sep_(Split_vf_init::<'a, T, P>(p), Split_vf_shared::<'a, T, P>(p, v, fin))();
                close scaledp(f/2, sep_(Split_vf_init::<'a, T, P>(p), Split_vf_shared::<'a, T, P>(p, v, fin)))();
                close_frac_borrow_strong_m();
                full_borrow_mono(klong, k, scaledp(f/2, sep_(Split_vf_init::<'a, T, P>(p), Split_vf_shared::<'a, T, P>(p, v, fin))));
                full_borrow_into_frac_m(k, scaledp(f/2, sep_(Split_vf_init::<'a, T, P>(p), Split_vf_shared::<'a, T, P>(p, v, fin))));
                frac_borrow_implies_scaled(k, f/2, sep_(Split_vf_init::<'a, T, P>(p), Split_vf_shared::<'a, T, P>(p, v, fin)));
                frac_borrow_split(k, Split_vf_init::<'a, T, P>(p), Split_vf_shared::<'a, T, P>(p, v, fin));
            }
        }
    }
    frac_borrow_sep(k, Split_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`));
    produce_lem_ptr_chunk implies_frac(sep_(Split_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`)), ref_initialized_(p))() {
        open [?f]sep_(Split_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`))();
        open [f]Split_vf_init::<'a, T, P>(p)();
        open [f]ref_initialized_::<P>(&(*p).`pred`)();
        slice::iter::close_ref_initialized_Split::<'a, T, P>(p);
        close [f]ref_initialized_::<slice::iter::Split<'a, T, P>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), sep_(Split_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`)))() {
            open [?f]ref_initialized_::<slice::iter::Split<'a, T, P>>(p)();
            slice::iter::open_ref_initialized_Split::<'a, T, P>(p);
            close [f]Split_vf_init::<'a, T, P>(p)();
            close [f]ref_initialized_::<P>(&(*p).`pred`)();
            close [f]sep_(Split_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`))();
        } {
            frac_borrow_implies(k, sep_(Split_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`)), ref_initialized_(p));
        }
    }
    close slice::iter::Split_share::<'a, T, P>()(k, t, p);
    leak slice::iter::Split_share::<'a, T, P>()(k, t, p);
}
@*/

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> Iterator for Split<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& (*self).v |-> ?v0 &*& (*self).finished |-> ?fin0 &*& shared_slice_valid::<'a, T>(t, v0) &*& full_borrow(?k, <P>.full_borrow_content(t, &(*self).`pred`)) &*& [?q]lifetime_token(k) &*& pointer_within_limits(&(*self).`pred`) == true;
    //@ ens thread_token(t) &*& (*self).v |-> ?v1 &*& (*self).finished |-> ?fin1 &*& shared_slice_valid::<'a, T>(t, v1) &*& [q]lifetime_token(k) &*& <std::option::Option<&'a [T]>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& (*self).v |-> ?v1 &*& (*self).finished |-> ?fin1 &*& shared_slice_valid::<'a, T>(t, v1) &*& [q]lifetime_token(k);
    /*@
    safety_proof {
        open slice::iter::Split_own::<'a, T, P>(_t, ?self0);
        open_points_to(self);
        points_to_limits(&(*self).`pred`);
        let k = begin_lifetime();
        close_full_borrow_content::<P>(_t, &(*self).`pred`);
        borrow(k, <P>.full_borrow_content(_t, &(*self).`pred`));
        let result = call();
        end_lifetime(k);
        borrow_end(k, <P>.full_borrow_content(_t, &(*self).`pred`));
        open_full_borrow_content::<P>(_t, &(*self).`pred`);
        close_points_to(self);
        assert *self |-> ?self1;
        close slice::iter::Split_own::<'a, T, P>(_t, self1);
    }
    @*/
    {
        if self.finished {
            //@ leak full_borrow(k, <P>.full_borrow_content(t, &(*self).`pred`));
            //@ close <std::option::Option<&'a [T]>>.own(t, std::option::Option::None);
            return None;
        }

        //@ shared_slice_valid_facts::<'a, T>(t, v0);
        //@ let_lft 'k = k;
        //@ close_ref_mut_own::<'k, P>(t, &(*self).`pred`);
        //@ std::verifast::close_tuple_1_own::<&'k mut P>(t, std_tuple_1_::<&'k mut P> { 0: &(*self).`pred` });
        match self.v.iter/*@::<T, 'a>@*/().position/*@::<'a, T, std_tuple_1_<&'k mut P>, 'a>@*/(|x| {
            //@ assert [?q_cl]lifetime_token('cl_lft);
            //@ open_full_borrow(q_cl/2, 'cl_lft, std_tuple_1__full_borrow_content::<&'cl_lft mut P>(_t, closure_env));
            //@ open_full_borrow_content::<std_tuple_1_<&'cl_lft mut P>>(_t, closure_env);
            //@ assert *closure_env |-> ?cl0;
            //@ open_points_to(closure_env);
            //@ std::verifast::open_tuple_1_own::<&'cl_lft mut P>(_t, cl0);
            //@ std::verifast::open_ref_mut_own::<'cl_lft, P>(_t, cl0.0);
            //@ open_full_borrow(q_cl/4, 'cl_lft, <P>.full_borrow_content(_t, cl0.0));
            //@ open_full_borrow_content::<P>(_t, cl0.0);
            //@ produce_type_interp::<T>();
            //@ let x_ref = precreate_ref(x);
            //@ init_ref_share::<T>('cl_lft, _t, x_ref);
            //@ leak type_interp::<T>();
            //@ open_frac_borrow('cl_lft, ref_initialized_(x_ref), q_cl/4);
            //@ open [?f_x]ref_initialized_::<T>(x_ref)();
            //@ close_ref_own::<'cl_lft, T>(x_ref);
            //@ std::verifast::close_tuple_1_own::<&'cl_lft T>(_t, std_tuple_1_::<&'cl_lft T> { 0: x_ref });
            let r = (self.pred)(unsafe { &*(x as *const T) });
            //@ close [f_x]ref_initialized_::<T>(x_ref)();
            //@ close_frac_borrow(f_x, ref_initialized_(x_ref));
            //@ close_full_borrow_content::<P>(_t, cl0.0);
            //@ close_full_borrow(<P>.full_borrow_content(_t, cl0.0));
            //@ close_ref_mut_own::<'cl_lft, P>(_t, cl0.0);
            //@ std::verifast::close_tuple_1_own::<&'cl_lft mut P>(_t, cl0);
            //@ close_points_to(closure_env);
            //@ close_full_borrow_content::<std_tuple_1_<&'cl_lft mut P>>(_t, closure_env);
            //@ close_full_borrow(std_tuple_1__full_borrow_content::<&'cl_lft mut P>(_t, closure_env));
            //@ leak full_borrow('cl_lft, std_tuple_1__full_borrow_content::<&'cl_lft mut P>(_t, closure_env));
            //@ open bool_own(_t, r);
            r
        }) {
            None => self.finish/*@::<'a, T, P, 'a>@*/(),
            Some(idx) => {
                //@ std::ops::slice_index_range_RangeTo(idx, v0.len());
                //@ std::ops::slice_index_range_RangeFrom(idx + 1, v0.len());
                let (left, right) =
                    // SAFETY: if v.iter().position returns Some(idx), that
                    // idx is definitely a valid index for v
                    unsafe { (self.v.get_unchecked(..idx), self.v.get_unchecked(idx + 1..)) };
                let ret = Some(left);
                self.v = right;
                //@ open shared_slice_valid::<'a, T>(t, v0);
                //@ ptr_subrange_valid::<T>(strip_pointer_metadata(v0 as pointer) as *T, v0.len(), idx + 1, v0.len() - (idx + 1));
                //@ open slice_ptr_valid::<T>(strip_pointer_metadata(v0 as pointer) as *T, v0.len());
                //@ close shared_slice_valid::<'a, T>(t, right);
                //@ std::slice::close_slice_ref_own::<'a, T>(t, left);
                //@ close <std::option::Option<&'a [T]>>.own(t, ret);
                ret
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len() + 1` empty slices.
            (1, Some(self.v.len() + 1))
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> DoubleEndedIterator for Split<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& (*self).v |-> ?v0 &*& (*self).finished |-> ?fin0 &*& shared_slice_valid::<'a, T>(t, v0) &*& full_borrow(?k, <P>.full_borrow_content(t, &(*self).`pred`)) &*& [?q]lifetime_token(k) &*& pointer_within_limits(&(*self).`pred`) == true;
    //@ ens thread_token(t) &*& (*self).v |-> ?v1 &*& (*self).finished |-> ?fin1 &*& shared_slice_valid::<'a, T>(t, v1) &*& [q]lifetime_token(k) &*& <std::option::Option<&'a [T]>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& (*self).v |-> ?v1 &*& (*self).finished |-> ?fin1 &*& shared_slice_valid::<'a, T>(t, v1) &*& [q]lifetime_token(k);
    /*@
    safety_proof {
        open slice::iter::Split_own::<'a, T, P>(_t, ?self0);
        open_points_to(self);
        points_to_limits(&(*self).`pred`);
        let k = begin_lifetime();
        close_full_borrow_content::<P>(_t, &(*self).`pred`);
        borrow(k, <P>.full_borrow_content(_t, &(*self).`pred`));
        let result = call();
        end_lifetime(k);
        borrow_end(k, <P>.full_borrow_content(_t, &(*self).`pred`));
        open_full_borrow_content::<P>(_t, &(*self).`pred`);
        close_points_to(self);
        assert *self |-> ?self1;
        close slice::iter::Split_own::<'a, T, P>(_t, self1);
    }
    @*/
    {
        if self.finished {
            //@ leak full_borrow(k, <P>.full_borrow_content(t, &(*self).`pred`));
            //@ close <std::option::Option<&'a [T]>>.own(t, std::option::Option::None);
            return None;
        }

        //@ shared_slice_valid_facts::<'a, T>(t, v0);
        //@ let_lft 'k = k;
        //@ close_ref_mut_own::<'k, P>(t, &(*self).`pred`);
        //@ std::verifast::close_tuple_1_own::<&'k mut P>(t, std_tuple_1_::<&'k mut P> { 0: &(*self).`pred` });
        match self.v.iter/*@::<T, 'a>@*/().rposition/*@::<'a, T, std_tuple_1_<&'k mut P>, 'a>@*/(|x| {
            //@ assert [?q_cl]lifetime_token('cl_lft);
            //@ open_full_borrow(q_cl/2, 'cl_lft, std_tuple_1__full_borrow_content::<&'cl_lft mut P>(_t, closure_env));
            //@ open_full_borrow_content::<std_tuple_1_<&'cl_lft mut P>>(_t, closure_env);
            //@ assert *closure_env |-> ?cl0;
            //@ open_points_to(closure_env);
            //@ std::verifast::open_tuple_1_own::<&'cl_lft mut P>(_t, cl0);
            //@ std::verifast::open_ref_mut_own::<'cl_lft, P>(_t, cl0.0);
            //@ open_full_borrow(q_cl/4, 'cl_lft, <P>.full_borrow_content(_t, cl0.0));
            //@ open_full_borrow_content::<P>(_t, cl0.0);
            //@ produce_type_interp::<T>();
            //@ let x_ref = precreate_ref(x);
            //@ init_ref_share::<T>('cl_lft, _t, x_ref);
            //@ leak type_interp::<T>();
            //@ open_frac_borrow('cl_lft, ref_initialized_(x_ref), q_cl/4);
            //@ open [?f_x]ref_initialized_::<T>(x_ref)();
            //@ close_ref_own::<'cl_lft, T>(x_ref);
            //@ std::verifast::close_tuple_1_own::<&'cl_lft T>(_t, std_tuple_1_::<&'cl_lft T> { 0: x_ref });
            let r = (self.pred)(unsafe { &*(x as *const T) });
            //@ close [f_x]ref_initialized_::<T>(x_ref)();
            //@ close_frac_borrow(f_x, ref_initialized_(x_ref));
            //@ close_full_borrow_content::<P>(_t, cl0.0);
            //@ close_full_borrow(<P>.full_borrow_content(_t, cl0.0));
            //@ close_ref_mut_own::<'cl_lft, P>(_t, cl0.0);
            //@ std::verifast::close_tuple_1_own::<&'cl_lft mut P>(_t, cl0);
            //@ close_points_to(closure_env);
            //@ close_full_borrow_content::<std_tuple_1_<&'cl_lft mut P>>(_t, closure_env);
            //@ close_full_borrow(std_tuple_1__full_borrow_content::<&'cl_lft mut P>(_t, closure_env));
            //@ leak full_borrow('cl_lft, std_tuple_1__full_borrow_content::<&'cl_lft mut P>(_t, closure_env));
            //@ open bool_own(_t, r);
            r
        }) {
            None => self.finish/*@::<'a, T, P, 'a>@*/(),
            Some(idx) => {
                //@ std::ops::slice_index_range_RangeTo(idx, v0.len());
                //@ std::ops::slice_index_range_RangeFrom(idx + 1, v0.len());
                let (left, right) =
                    // SAFETY: if v.iter().rposition returns Some(idx), then
                    // idx is definitely a valid index for v
                    unsafe { (self.v.get_unchecked(..idx), self.v.get_unchecked(idx + 1..)) };
                let ret = Some(right);
                self.v = left;
                //@ open shared_slice_valid::<'a, T>(t, v0);
                //@ ptr_subrange_valid::<T>(strip_pointer_metadata(v0 as pointer) as *T, v0.len(), 0, idx);
                //@ open slice_ptr_valid::<T>(strip_pointer_metadata(v0 as pointer) as *T, v0.len());
                //@ close shared_slice_valid::<'a, T>(t, left);
                //@ std::slice::close_slice_ref_own::<'a, T>(t, right);
                //@ close <std::option::Option<&'a [T]>>.own(t, ret);
                ret
            }
        }
    }
}

impl<'a, T, P> SplitIter for Split<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& (*self).v |-> ?v0 &*& (*self).finished |-> ?fin0 &*& shared_slice_valid::<'a, T>(t, v0);
    //@ ens thread_token(t) &*& (*self).v |-> v0 &*& (*self).finished |-> true &*& shared_slice_valid::<'a, T>(t, v0) &*& <std::option::Option<&'a [T]>>.own(t, result);
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <slice::iter::Split<'a, T, P>>.own(_t, ?self0);
        open_points_to(self);
        let result = call();
        close_points_to(self);
        assert *self |-> ?self1;
        close <slice::iter::Split<'a, T, P>>.own(_t, self1);
    }
    @*/
    {
        if self.finished {
            //@ close <std::option::Option<&'a [T]>>.own(t, std::option::Option::None);
            None
        } else {
            self.finished = true;
            //@ shared_slice_valid_facts::<'a, T>(t, v0);
            //@ std::slice::close_slice_ref_own::<'a, T>(t, v0);
            //@ close <std::option::Option<&'a [T]>>.own(t, std::option::Option::Some(v0));
            Some(self.v)
        }
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<T, P> FusedIterator for Split<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over subslices separated by elements that match a predicate
/// function. Unlike `Split`, it contains the matched part as a terminator
/// of the subslice.
///
/// This struct is created by the [`split_inclusive`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 33, 20];
/// let mut iter = slice.split_inclusive(|num| num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[10, 40, 33][..]));
/// assert_eq!(iter.next(), Some(&[20][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`split_inclusive`]: slice::split_inclusive
/// [slices]: slice
#[stable(feature = "split_inclusive", since = "1.51.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitInclusive<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    v: &'a [T],
    pred: P,
    finished: bool,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitInclusive<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a [T], pred: P) -> Self {
        let finished = slice.is_empty();
        Self { v: slice, pred, finished }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitInclusive<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitInclusive")
            .field("v", &self.v)
            .field("finished", &self.finished)
            .finish()
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T, P> Clone for SplitInclusive<'_, T, P>
where
    P: Clone + FnMut(&T) -> bool,
{
    fn clone(&self) -> Self {
        SplitInclusive { v: self.v, pred: self.pred.clone(), finished: self.finished }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> Iterator for SplitInclusive<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.finished {
            return None;
        }

        let idx =
            self.v.iter().position(|x| (self.pred)(x)).map(|idx| idx + 1).unwrap_or(self.v.len());
        if idx == self.v.len() {
            self.finished = true;
        }
        let ret = Some(&self.v[..idx]);
        self.v = &self.v[idx..];
        ret
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len()` one-element slices,
            // or a single empty slice.
            (1, Some(cmp::max(1, self.v.len())))
        }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> DoubleEndedIterator for SplitInclusive<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.finished {
            return None;
        }

        // The last index of self.v is already checked and found to match
        // by the last iteration, so we start searching a new match
        // one index to the left.
        let remainder = if self.v.is_empty() { &[] } else { &self.v[..(self.v.len() - 1)] };
        let idx = remainder.iter().rposition(|x| (self.pred)(x)).map(|idx| idx + 1).unwrap_or(0);
        if idx == 0 {
            self.finished = true;
        }
        let ret = Some(&self.v[idx..]);
        self.v = &self.v[..idx];
        ret
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T, P> FusedIterator for SplitInclusive<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over the mutable subslices of the vector which are separated
/// by elements that match `pred`.
///
/// This struct is created by the [`split_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut v = [10, 40, 30, 20, 60, 50];
/// let iter = v.split_mut(|num| *num % 3 == 0);
/// ```
///
/// [`split_mut`]: slice::split_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    v: &'a mut [T],
    pred: P,
    finished: bool,
}
/*@
pred<'a, T, P> <slice::iter::SplitMut<'a, T, P>>.own(t, s) =
    full_borrow('a, <[T]>.full_borrow_content(t, s.v)) &*& <P>.own(t, s.`pred`);

lem slice::iter::SplitMut_drop<'a, T, P>()
    req slice::iter::SplitMut_own::<'a, T, P>(?t, ?s);
    ens <P>.own(t, s.`pred`);
{
    open slice::iter::SplitMut_own::<'a, T, P>(t, s);
    leak full_borrow('a, <[T]>.full_borrow_content(t, s.v));
}

lem slice::iter::SplitMut_own_mono<'a0, 'a1, T, P0, P1>()
    req type_interp::<T>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::SplitMut_own::<'a0, T, P0>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<P0, P1>() == true;
    ens type_interp::<T>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::SplitMut_own::<'a1, T, P1>(t, slice::iter::SplitMut::<'a1, T, P1> { v: v.v, `pred`: upcast(v.`pred`), finished: upcast(v.finished) });
{
    open slice::iter::SplitMut_own::<'a0, T, P0>(t, v);
    full_borrow_mono('a0, 'a1, <[T]>.full_borrow_content(t, v.v));
    own_mono::<P0, P1>(t, v.`pred`);
    close slice::iter::SplitMut_own::<'a1, T, P1>(t, slice::iter::SplitMut::<'a1, T, P1> { v: v.v, `pred`: upcast(v.`pred`), finished: upcast(v.finished) });
}

lem slice::iter::SplitMut_send<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Send(typeid(slice::iter::SplitMut<'a, T, P>)) == true &*& slice::iter::SplitMut_own::<'a, T, P>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<P>() &*& slice::iter::SplitMut_own::<'a, T, P>(t1, v);
{
    open slice::iter::SplitMut_own::<'a, T, P>(t0, v);
    std::slice::is_Send_slice_mut_ref::<'a, T>();
    produce_lem_ptr_chunk implies(<[T]>.full_borrow_content(t0, v.v), <[T]>.full_borrow_content(t1, v.v))() {
        ghost_rec_perm_top_weaken(type_depth(typeid(T)));
        produce_lem_ptr_chunk with_type_interp_body<T>(<[T]>.full_borrow_content(t0, v.v), <[T]>.full_borrow_content(t1, v.v))() {
            open slice_full_borrow_content::<T>(t0, v.v)();
            foreach_own_send::<T>(t0, t1);
            close slice_full_borrow_content::<T>(t1, v.v)();
        } {
            with_type_interp::<T>();
        }
        ghost_rec_perm_top_unweaken();
    } {
        produce_lem_ptr_chunk implies(<[T]>.full_borrow_content(t1, v.v), <[T]>.full_borrow_content(t0, v.v))() {
            ghost_rec_perm_top_weaken(type_depth(typeid(T)));
            produce_lem_ptr_chunk with_type_interp_body<T>(<[T]>.full_borrow_content(t1, v.v), <[T]>.full_borrow_content(t0, v.v))() {
                open slice_full_borrow_content::<T>(t1, v.v)();
                foreach_own_send::<T>(t1, t0);
                close slice_full_borrow_content::<T>(t0, v.v)();
            } {
                with_type_interp::<T>();
            }
            ghost_rec_perm_top_unweaken();
        } {
            full_borrow_implies('a, <[T]>.full_borrow_content(t0, v.v), <[T]>.full_borrow_content(t1, v.v));
        }
    }
    Send::send::<P>(t0, t1, v.`pred`);
    close slice::iter::SplitMut_own::<'a, T, P>(t1, v);
}

pred_ctor SplitMut_vf_shared<'a, T, P>(l: *slice::iter::SplitMut<'a, T, P>, v: *mut [T], fin: bool)(;) =
    (*l).v |-> v &*& (*l).finished |-> fin &*& slice::iter::struct_SplitMut_padding::<'a, T, P>(l);

pred_ctor SplitMut_vf_init<'a, T, P>(p: *slice::iter::SplitMut<'a, T, P>)(;) =
    ref_padding_initialized(p) &*& ref_initialized(&(*p).v) &*& ref_initialized(&(*p).finished);

pred<'a, T, P> <slice::iter::SplitMut<'a, T, P>>.share(k, t, l) =
    [_]exists::<*mut [T]>(?v) &*& [_]exists::<bool>(?fin) &*&
    [_]frac_borrow(k, SplitMut_vf_shared::<'a, T, P>(l, v, fin)) &*&
    [_](<P>.share(k, t, &(*l).`pred`)) &*&
    pointer_within_limits(&(*l).`pred`) == true;

lem slice::iter::SplitMut_share_mono<'a, T, P>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::SplitMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::SplitMut_share::<'a, T, P>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::SplitMut_share::<'a, T, P>(k1, t, l);
{
    open slice::iter::SplitMut_share::<'a, T, P>()(k, t, l);
    assert [_]exists::<*mut [T]>(?v) &*& [_]exists::<bool>(?fin);
    frac_borrow_mono(k, k1, SplitMut_vf_shared::<'a, T, P>(l, v, fin));
    share_mono::<P>(k, k1, t, &(*l).`pred`);
    close slice::iter::SplitMut_share::<'a, T, P>()(k1, t, l);
    leak slice::iter::SplitMut_share::<'a, T, P>()(k1, t, l);
}

lem slice::iter::SplitMut_share_full<'a, T, P>(k: lifetime_t, t: thread_id_t, l: *slice::iter::SplitMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::SplitMut_full_borrow_content::<'a, T, P>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::SplitMut_share::<'a, T, P>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::SplitMut_full_borrow_content::<'a, T, P>(t, l));
    open slice::iter::SplitMut_full_borrow_content::<'a, T, P>(t, l)();
    open slice::iter::SplitMut_own::<'a, T, P>(t, ?s);
    open_points_to(l);
    points_to_limits(&(*l).`pred`);
    close SplitMut_vf_shared::<'a, T, P>(l, s.v, s.finished)();
    close_full_borrow_content::<P>(t, &(*l).`pred`);
    close sep(SplitMut_vf_shared::<'a, T, P>(l, s.v, s.finished), <P>.full_borrow_content(t, &(*l).`pred`))();
    close full_borrow_('a, <[T]>.full_borrow_content(t, s.v))();
    close sep(full_borrow_('a, <[T]>.full_borrow_content(t, s.v)), sep(SplitMut_vf_shared::<'a, T, P>(l, s.v, s.finished), <P>.full_borrow_content(t, &(*l).`pred`)))();
    produce_lem_ptr_chunk restore_full_borrow_(
        True,
        sep(full_borrow_('a, <[T]>.full_borrow_content(t, s.v)), sep(SplitMut_vf_shared::<'a, T, P>(l, s.v, s.finished), <P>.full_borrow_content(t, &(*l).`pred`))),
        slice::iter::SplitMut_full_borrow_content::<'a, T, P>(t, l)
    )() {
        open True();
        open sep(full_borrow_('a, <[T]>.full_borrow_content(t, s.v)), sep(SplitMut_vf_shared::<'a, T, P>(l, s.v, s.finished), <P>.full_borrow_content(t, &(*l).`pred`)))();
        open full_borrow_('a, <[T]>.full_borrow_content(t, s.v))();
        open sep(SplitMut_vf_shared::<'a, T, P>(l, s.v, s.finished), <P>.full_borrow_content(t, &(*l).`pred`))();
        open SplitMut_vf_shared::<'a, T, P>(l, s.v, s.finished)();
        open_full_borrow_content::<P>(t, &(*l).`pred`);
        close_points_to(l);
        assert *l |-> ?s1;
        close slice::iter::SplitMut_own::<'a, T, P>(t, s1);
        close slice::iter::SplitMut_full_borrow_content::<'a, T, P>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, full_borrow_('a, <[T]>.full_borrow_content(t, s.v)), sep(SplitMut_vf_shared::<'a, T, P>(l, s.v, s.finished), <P>.full_borrow_content(t, &(*l).`pred`)));
    leak full_borrow(k, full_borrow_('a, <[T]>.full_borrow_content(t, s.v)));
    full_borrow_split_m(k, SplitMut_vf_shared::<'a, T, P>(l, s.v, s.finished), <P>.full_borrow_content(t, &(*l).`pred`));
    full_borrow_into_frac_m(k, SplitMut_vf_shared::<'a, T, P>(l, s.v, s.finished));
    share_full_borrow_m::<P>(k, t, &(*l).`pred`);
    close exists::<*mut [T]>(s.v);
    leak exists::<*mut [T]>(s.v);
    close exists::<bool>(s.finished);
    leak exists::<bool>(s.finished);
    close slice::iter::SplitMut_share::<'a, T, P>()(k, t, l);
    leak slice::iter::SplitMut_share::<'a, T, P>()(k, t, l);
}

lem slice::iter::SplitMut_sync<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Sync(typeid(slice::iter::SplitMut<'a, T, P>)) == true &*& [_]slice::iter::SplitMut_share::<'a, T, P>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::SplitMut_share::<'a, T, P>(k, t1, l);
{
    open slice::iter::SplitMut_share::<'a, T, P>()(k, t0, l);
    Sync::sync::<P>(k, t0, t1, &(*l).`pred`);
    close slice::iter::SplitMut_share::<'a, T, P>()(k, t1, l);
    leak slice::iter::SplitMut_share::<'a, T, P>()(k, t1, l);
}

lem slice::iter::init_ref_SplitMut<'a, T, P>(p: *slice::iter::SplitMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::SplitMut_share::<'a, T, P>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::SplitMut_share::<'a, T, P>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::SplitMut_share::<'a, T, P>()(k, t, x);
    assert [_]exists::<*mut [T]>(?v) &*& [_]exists::<bool>(?fin);
    slice::iter::open_ref_init_perm_SplitMut::<'a, T, P>(p);
    init_ref_share_m::<P>(k, t, &(*p).`pred`);
    note(pointer_within_limits(ref_origin(&(*p).`pred`)));
    {
        let klong = open_frac_borrow_strong_m(k, SplitMut_vf_shared::<'a, T, P>(x, v, fin), q);
        open [?f]SplitMut_vf_shared::<'a, T, P>(x, v, fin)();
        init_ref_readonly(&(*p).v, 1/2);
        init_ref_readonly(&(*p).finished, 1/2);
        slice::iter::init_ref_padding_SplitMut::<'a, T, P>(p, 1/2);
        {
            pred Ctx() =
                ref_padding_end_token(p, x, f/2) &*& [f/2]slice::iter::struct_SplitMut_padding::<'a, T, P>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
                ref_readonly_end_token(&(*p).v, &(*x).v, f/2) &*& [f/2]((*x).v |-> v) &*& [1 - f/2]ref_initialized(&(*p).v) &*&
                ref_readonly_end_token(&(*p).finished, &(*x).finished, f/2) &*& [f/2]((*x).finished |-> fin) &*& [1 - f/2]ref_initialized(&(*p).finished);
            produce_lem_ptr_chunk frac_borrow_convert_strong(
                Ctx,
                scaledp(f/2, sep_(SplitMut_vf_init::<'a, T, P>(p), SplitMut_vf_shared::<'a, T, P>(p, v, fin))),
                klong,
                f,
                SplitMut_vf_shared::<'a, T, P>(x, v, fin)
            )() {
                open scaledp(f/2, sep_(SplitMut_vf_init::<'a, T, P>(p), SplitMut_vf_shared::<'a, T, P>(p, v, fin)))();
                open sep_(SplitMut_vf_init::<'a, T, P>(p), SplitMut_vf_shared::<'a, T, P>(p, v, fin))();
                open SplitMut_vf_init::<'a, T, P>(p)();
                open SplitMut_vf_shared::<'a, T, P>(p, v, fin)();
                open Ctx();
                end_ref_readonly(&(*p).v);
                end_ref_readonly(&(*p).finished);
                slice::iter::end_ref_padding_SplitMut::<'a, T, P>(p);
                close [f]SplitMut_vf_shared::<'a, T, P>(x, v, fin)();
            } {
                close Ctx();
                close [f/2]SplitMut_vf_init::<'a, T, P>(p)();
                close [f/2]SplitMut_vf_shared::<'a, T, P>(p, v, fin)();
                close [f/2]sep_(SplitMut_vf_init::<'a, T, P>(p), SplitMut_vf_shared::<'a, T, P>(p, v, fin))();
                close scaledp(f/2, sep_(SplitMut_vf_init::<'a, T, P>(p), SplitMut_vf_shared::<'a, T, P>(p, v, fin)))();
                close_frac_borrow_strong_m();
                full_borrow_mono(klong, k, scaledp(f/2, sep_(SplitMut_vf_init::<'a, T, P>(p), SplitMut_vf_shared::<'a, T, P>(p, v, fin))));
                full_borrow_into_frac_m(k, scaledp(f/2, sep_(SplitMut_vf_init::<'a, T, P>(p), SplitMut_vf_shared::<'a, T, P>(p, v, fin))));
                frac_borrow_implies_scaled(k, f/2, sep_(SplitMut_vf_init::<'a, T, P>(p), SplitMut_vf_shared::<'a, T, P>(p, v, fin)));
                frac_borrow_split(k, SplitMut_vf_init::<'a, T, P>(p), SplitMut_vf_shared::<'a, T, P>(p, v, fin));
            }
        }
    }
    frac_borrow_sep(k, SplitMut_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`));
    produce_lem_ptr_chunk implies_frac(sep_(SplitMut_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`)), ref_initialized_(p))() {
        open [?f]sep_(SplitMut_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`))();
        open [f]SplitMut_vf_init::<'a, T, P>(p)();
        open [f]ref_initialized_::<P>(&(*p).`pred`)();
        slice::iter::close_ref_initialized_SplitMut::<'a, T, P>(p);
        close [f]ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), sep_(SplitMut_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`)))() {
            open [?f]ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(p)();
            slice::iter::open_ref_initialized_SplitMut::<'a, T, P>(p);
            close [f]SplitMut_vf_init::<'a, T, P>(p)();
            close [f]ref_initialized_::<P>(&(*p).`pred`)();
            close [f]sep_(SplitMut_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`))();
        } {
            frac_borrow_implies(k, sep_(SplitMut_vf_init::<'a, T, P>(p), ref_initialized_::<P>(&(*p).`pred`)), ref_initialized_(p));
        }
    }
    close slice::iter::SplitMut_share::<'a, T, P>()(k, t, p);
    leak slice::iter::SplitMut_share::<'a, T, P>()(k, t, p);
}
@*/


impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitMut<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a mut [T], pred: P) -> Self {
        Self { v: slice, pred, finished: false }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitMut").field("v", &self.v).field("finished", &self.finished).finish()
    }
}

impl<'a, T, P> SplitIter for SplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            None
        } else {
            self.finished = true;
            Some(mem::take(&mut self.v))
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> Iterator for SplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        match self.v.iter().position(|x| (self.pred)(x)) {
            None => self.finish(),
            Some(idx) => {
                let tmp = mem::take(&mut self.v);
                // idx is the index of the element we are splitting on. We want to set self to the
                // region after idx, and return the subslice before and not including idx.
                // So first we split after idx
                let (head, tail) = tmp.split_at_mut(idx + 1);
                self.v = tail;
                // Then return the subslice up to but not including the found element
                Some(&mut head[..idx])
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len() + 1` empty slices.
            (1, Some(self.v.len() + 1))
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, P> DoubleEndedIterator for SplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        let idx_opt = {
            // work around borrowck limitations
            let pred = &mut self.pred;
            self.v.iter().rposition(|x| (*pred)(x))
        };
        match idx_opt {
            None => self.finish(),
            Some(idx) => {
                let tmp = mem::take(&mut self.v);
                let (head, tail) = tmp.split_at_mut(idx);
                self.v = head;
                Some(&mut tail[1..])
            }
        }
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl<T, P> FusedIterator for SplitMut<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over the mutable subslices of the vector which are separated
/// by elements that match `pred`. Unlike `SplitMut`, it contains the matched
/// parts in the ends of the subslices.
///
/// This struct is created by the [`split_inclusive_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut v = [10, 40, 30, 20, 60, 50];
/// let iter = v.split_inclusive_mut(|num| *num % 3 == 0);
/// ```
///
/// [`split_inclusive_mut`]: slice::split_inclusive_mut
/// [slices]: slice
#[stable(feature = "split_inclusive", since = "1.51.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitInclusiveMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    v: &'a mut [T],
    pred: P,
    finished: bool,
}

impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitInclusiveMut<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a mut [T], pred: P) -> Self {
        let finished = slice.is_empty();
        Self { v: slice, pred, finished }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitInclusiveMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitInclusiveMut")
            .field("v", &self.v)
            .field("finished", &self.finished)
            .finish()
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> Iterator for SplitInclusiveMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        let idx_opt = {
            // work around borrowck limitations
            let pred = &mut self.pred;
            self.v.iter().position(|x| (*pred)(x))
        };
        let idx = idx_opt.map(|idx| idx + 1).unwrap_or(self.v.len());
        if idx == self.v.len() {
            self.finished = true;
        }
        let tmp = mem::take(&mut self.v);
        let (head, tail) = tmp.split_at_mut(idx);
        self.v = tail;
        Some(head)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.finished {
            (0, Some(0))
        } else {
            // If the predicate doesn't match anything, we yield one slice.
            // If it matches every element, we yield `len()` one-element slices,
            // or a single empty slice.
            (1, Some(cmp::max(1, self.v.len())))
        }
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<'a, T, P> DoubleEndedIterator for SplitInclusiveMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        if self.finished {
            return None;
        }

        let idx_opt = if self.v.is_empty() {
            None
        } else {
            // work around borrowck limitations
            let pred = &mut self.pred;

            // The last index of self.v is already checked and found to match
            // by the last iteration, so we start searching a new match
            // one index to the left.
            let remainder = &self.v[..(self.v.len() - 1)];
            remainder.iter().rposition(|x| (*pred)(x))
        };
        let idx = idx_opt.map(|idx| idx + 1).unwrap_or(0);
        if idx == 0 {
            self.finished = true;
        }
        let tmp = mem::take(&mut self.v);
        let (head, tail) = tmp.split_at_mut(idx);
        self.v = head;
        Some(tail)
    }
}

#[stable(feature = "split_inclusive", since = "1.51.0")]
impl<T, P> FusedIterator for SplitInclusiveMut<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over subslices separated by elements that match a predicate
/// function, starting from the end of the slice.
///
/// This struct is created by the [`rsplit`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [11, 22, 33, 0, 44, 55];
/// let mut iter = slice.rsplit(|num| *num == 0);
/// assert_eq!(iter.next(), Some(&[44, 55][..]));
/// assert_eq!(iter.next(), Some(&[11, 22, 33][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rsplit`]: slice::rsplit
/// [slices]: slice
#[stable(feature = "slice_rsplit", since = "1.27.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplit<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: Split<'a, T, P>,
}
/*@
pred<'a, T, P> <slice::iter::RSplit<'a, T, P>>.own(t, s) =
    <slice::iter::Split<'a, T, P>>.own(t, s.inner);

lem slice::iter::RSplit_drop<'a, T, P>()
    req slice::iter::RSplit_own::<'a, T, P>(?t, ?s);
    ens <slice::iter::Split<'a, T, P>>.own(t, s.inner);
{
    open slice::iter::RSplit_own::<'a, T, P>(t, s);
}

lem slice::iter::RSplit_own_mono<'a0, 'a1, T0, T1, P0, P1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::RSplit_own::<'a0, T0, P0>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<P0, P1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::RSplit_own::<'a1, T1, P1>(t, slice::iter::RSplit::<'a1, T1, P1> { inner: upcast(v.inner) });
{
    open slice::iter::RSplit_own::<'a0, T0, P0>(t, v);
    slice::iter::Split_upcast::<'a0, 'a1, T0, T1, P0, P1>(v.inner);
    slice::iter::Split_own_mono::<'a0, 'a1, T0, T1, P0, P1>();
    close slice::iter::RSplit_own::<'a1, T1, P1>(t, slice::iter::RSplit::<'a1, T1, P1> { inner: upcast(v.inner) });
}

lem slice::iter::RSplit_send<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Send(typeid(slice::iter::RSplit<'a, T, P>)) == true &*& slice::iter::RSplit_own::<'a, T, P>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<P>() &*& slice::iter::RSplit_own::<'a, T, P>(t1, v);
{
    open slice::iter::RSplit_own::<'a, T, P>(t0, v);
    slice::iter::Split_send::<'a, T, P>(t1);
    close slice::iter::RSplit_own::<'a, T, P>(t1, v);
}

pred_ctor RSplit_pad<'a, T, P>(l: *slice::iter::RSplit<'a, T, P>)(;) =
    slice::iter::struct_RSplit_padding::<'a, T, P>(l);

pred_ctor RSplit_pad_init<'a, T, P>(p: *slice::iter::RSplit<'a, T, P>)(;) =
    ref_padding_initialized(p);

pred<'a, T, P> <slice::iter::RSplit<'a, T, P>>.share(k, t, l) =
    [_](<slice::iter::Split<'a, T, P>>.share(k, t, &(*l).inner)) &*&
    pointer_within_limits(&(*l).inner) == true;

lem slice::iter::RSplit_share_mono<'a, T, P>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::RSplit<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::RSplit_share::<'a, T, P>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::RSplit_share::<'a, T, P>(k1, t, l);
{
    open slice::iter::RSplit_share::<'a, T, P>()(k, t, l);
    slice::iter::Split_share_mono::<'a, T, P>(k, k1, t, &(*l).inner);
    close slice::iter::RSplit_share::<'a, T, P>()(k1, t, l);
    leak slice::iter::RSplit_share::<'a, T, P>()(k1, t, l);
}

lem slice::iter::RSplit_share_full<'a, T, P>(k: lifetime_t, t: thread_id_t, l: *slice::iter::RSplit<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::RSplit_full_borrow_content::<'a, T, P>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::RSplit_share::<'a, T, P>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::RSplit_full_borrow_content::<'a, T, P>(t, l));
    open slice::iter::RSplit_full_borrow_content::<'a, T, P>(t, l)();
    open slice::iter::RSplit_inner(l, _);
    open slice::iter::RSplit_own::<'a, T, P>(t, ?s);
    points_to_limits(&(*l).inner);
    close RSplit_pad::<'a, T, P>(l)();
    close_full_borrow_content::<slice::iter::Split<'a, T, P>>(t, &(*l).inner);
    close sep(RSplit_pad::<'a, T, P>(l), <slice::iter::Split<'a, T, P>>.full_borrow_content(t, &(*l).inner))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(RSplit_pad::<'a, T, P>(l), <slice::iter::Split<'a, T, P>>.full_borrow_content(t, &(*l).inner)), slice::iter::RSplit_full_borrow_content::<'a, T, P>(t, l))() {
        open True();
        open sep(RSplit_pad::<'a, T, P>(l), <slice::iter::Split<'a, T, P>>.full_borrow_content(t, &(*l).inner))();
        open RSplit_pad::<'a, T, P>(l)();
        open_full_borrow_content::<slice::iter::Split<'a, T, P>>(t, &(*l).inner);
        close slice::iter::RSplit_inner(l, ?inner1);
        close slice::iter::RSplit_own::<'a, T, P>(t, slice::iter::RSplit::<'a, T, P> { inner: inner1 });
        close slice::iter::RSplit_full_borrow_content::<'a, T, P>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, RSplit_pad::<'a, T, P>(l), <slice::iter::Split<'a, T, P>>.full_borrow_content(t, &(*l).inner));
    leak full_borrow(k, RSplit_pad::<'a, T, P>(l));
    slice::iter::Split_share_full::<'a, T, P>(k, t, &(*l).inner);
    close slice::iter::RSplit_share::<'a, T, P>()(k, t, l);
    leak slice::iter::RSplit_share::<'a, T, P>()(k, t, l);
}

lem slice::iter::RSplit_sync<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Sync(typeid(slice::iter::RSplit<'a, T, P>)) == true &*& [_]slice::iter::RSplit_share::<'a, T, P>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::RSplit_share::<'a, T, P>(k, t1, l);
{
    open slice::iter::RSplit_share::<'a, T, P>()(k, t0, l);
    slice::iter::Split_sync::<'a, T, P>(t1);
    close slice::iter::RSplit_share::<'a, T, P>()(k, t1, l);
    leak slice::iter::RSplit_share::<'a, T, P>()(k, t1, l);
}

lem slice::iter::init_ref_RSplit<'a, T, P>(p: *slice::iter::RSplit<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::RSplit_share::<'a, T, P>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::RSplit_share::<'a, T, P>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::RSplit_share::<'a, T, P>()(k, t, x);
    slice::iter::open_ref_init_perm_RSplit::<'a, T, P>(p);
    slice::iter::init_ref_Split::<'a, T, P>(&(*p).inner);
    note(pointer_within_limits(ref_origin(&(*p).inner)));
    produce_lem_ptr_chunk implies_frac(ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*p).inner), ref_initialized_(p))() {
        open [?f]ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*p).inner)();
        slice::iter::close_ref_initialized_RSplit::<'a, T, P>(p, f);
        close [f]ref_initialized_::<slice::iter::RSplit<'a, T, P>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*p).inner))() {
            open [?f]ref_initialized_::<slice::iter::RSplit<'a, T, P>>(p)();
            slice::iter::open_ref_initialized_RSplit::<'a, T, P>(p);
            close [f]ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*p).inner)();
        } {
            frac_borrow_implies(k, ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*p).inner), ref_initialized_(p));
        }
    }
    close slice::iter::RSplit_share::<'a, T, P>()(k, t, p);
    leak slice::iter::RSplit_share::<'a, T, P>()(k, t, p);
}
@*/


impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplit<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a [T], pred: P) -> Self {
        Self { inner: Split::new(slice, pred) }
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplit<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplit")
            .field("v", &self.inner.v)
            .field("finished", &self.inner.finished)
            .finish()
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T, P> Clone for RSplit<'_, T, P>
where
    P: Clone + FnMut(&T) -> bool,
{
    fn clone(&self) -> Self {
        RSplit { inner: self.inner.clone() }
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> Iterator for RSplit<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        self.inner.next_back()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> DoubleEndedIterator for RSplit<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        self.inner.next()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> SplitIter for RSplit<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a [T]> {
        self.inner.finish()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T, P> FusedIterator for RSplit<'_, T, P> where P: FnMut(&T) -> bool {}

/// An iterator over the subslices of the vector which are separated
/// by elements that match `pred`, starting from the end of the slice.
///
/// This struct is created by the [`rsplit_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = [11, 22, 33, 0, 44, 55];
/// let iter = slice.rsplit_mut(|num| *num == 0);
/// ```
///
/// [`rsplit_mut`]: slice::rsplit_mut
/// [slices]: slice
#[stable(feature = "slice_rsplit", since = "1.27.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplitMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: SplitMut<'a, T, P>,
}
/*@
pred<'a, T, P> <slice::iter::RSplitMut<'a, T, P>>.own(t, s) =
    <slice::iter::SplitMut<'a, T, P>>.own(t, s.inner);

lem slice::iter::RSplitMut_drop<'a, T, P>()
    req slice::iter::RSplitMut_own::<'a, T, P>(?t, ?s);
    ens <slice::iter::SplitMut<'a, T, P>>.own(t, s.inner);
{
    open slice::iter::RSplitMut_own::<'a, T, P>(t, s);
}

lem slice::iter::RSplitMut_own_mono<'a0, 'a1, T, P0, P1>()
    req type_interp::<T>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::RSplitMut_own::<'a0, T, P0>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<P0, P1>() == true;
    ens type_interp::<T>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::RSplitMut_own::<'a1, T, P1>(t, slice::iter::RSplitMut::<'a1, T, P1> { inner: upcast(v.inner) });
{
    open slice::iter::RSplitMut_own::<'a0, T, P0>(t, v);
    slice::iter::SplitMut_upcast::<'a0, 'a1, T, P0, P1>(v.inner);
    slice::iter::SplitMut_own_mono::<'a0, 'a1, T, P0, P1>();
    close slice::iter::RSplitMut_own::<'a1, T, P1>(t, slice::iter::RSplitMut::<'a1, T, P1> { inner: upcast(v.inner) });
}

lem slice::iter::RSplitMut_send<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Send(typeid(slice::iter::RSplitMut<'a, T, P>)) == true &*& slice::iter::RSplitMut_own::<'a, T, P>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<P>() &*& slice::iter::RSplitMut_own::<'a, T, P>(t1, v);
{
    open slice::iter::RSplitMut_own::<'a, T, P>(t0, v);
    slice::iter::SplitMut_send::<'a, T, P>(t1);
    close slice::iter::RSplitMut_own::<'a, T, P>(t1, v);
}

pred_ctor RSplitMut_pad<'a, T, P>(l: *slice::iter::RSplitMut<'a, T, P>)(;) =
    slice::iter::struct_RSplitMut_padding::<'a, T, P>(l);

pred_ctor RSplitMut_pad_init<'a, T, P>(p: *slice::iter::RSplitMut<'a, T, P>)(;) =
    ref_padding_initialized(p);

pred<'a, T, P> <slice::iter::RSplitMut<'a, T, P>>.share(k, t, l) =
    [_](<slice::iter::SplitMut<'a, T, P>>.share(k, t, &(*l).inner)) &*&
    pointer_within_limits(&(*l).inner) == true;

lem slice::iter::RSplitMut_share_mono<'a, T, P>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::RSplitMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::RSplitMut_share::<'a, T, P>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::RSplitMut_share::<'a, T, P>(k1, t, l);
{
    open slice::iter::RSplitMut_share::<'a, T, P>()(k, t, l);
    slice::iter::SplitMut_share_mono::<'a, T, P>(k, k1, t, &(*l).inner);
    close slice::iter::RSplitMut_share::<'a, T, P>()(k1, t, l);
    leak slice::iter::RSplitMut_share::<'a, T, P>()(k1, t, l);
}

lem slice::iter::RSplitMut_share_full<'a, T, P>(k: lifetime_t, t: thread_id_t, l: *slice::iter::RSplitMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::RSplitMut_full_borrow_content::<'a, T, P>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::RSplitMut_share::<'a, T, P>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::RSplitMut_full_borrow_content::<'a, T, P>(t, l));
    open slice::iter::RSplitMut_full_borrow_content::<'a, T, P>(t, l)();
    open slice::iter::RSplitMut_inner(l, _);
    open slice::iter::RSplitMut_own::<'a, T, P>(t, ?s);
    points_to_limits(&(*l).inner);
    close RSplitMut_pad::<'a, T, P>(l)();
    close_full_borrow_content::<slice::iter::SplitMut<'a, T, P>>(t, &(*l).inner);
    close sep(RSplitMut_pad::<'a, T, P>(l), <slice::iter::SplitMut<'a, T, P>>.full_borrow_content(t, &(*l).inner))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(RSplitMut_pad::<'a, T, P>(l), <slice::iter::SplitMut<'a, T, P>>.full_borrow_content(t, &(*l).inner)), slice::iter::RSplitMut_full_borrow_content::<'a, T, P>(t, l))() {
        open True();
        open sep(RSplitMut_pad::<'a, T, P>(l), <slice::iter::SplitMut<'a, T, P>>.full_borrow_content(t, &(*l).inner))();
        open RSplitMut_pad::<'a, T, P>(l)();
        open_full_borrow_content::<slice::iter::SplitMut<'a, T, P>>(t, &(*l).inner);
        close slice::iter::RSplitMut_inner(l, ?inner1);
        close slice::iter::RSplitMut_own::<'a, T, P>(t, slice::iter::RSplitMut::<'a, T, P> { inner: inner1 });
        close slice::iter::RSplitMut_full_borrow_content::<'a, T, P>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, RSplitMut_pad::<'a, T, P>(l), <slice::iter::SplitMut<'a, T, P>>.full_borrow_content(t, &(*l).inner));
    leak full_borrow(k, RSplitMut_pad::<'a, T, P>(l));
    slice::iter::SplitMut_share_full::<'a, T, P>(k, t, &(*l).inner);
    close slice::iter::RSplitMut_share::<'a, T, P>()(k, t, l);
    leak slice::iter::RSplitMut_share::<'a, T, P>()(k, t, l);
}

lem slice::iter::RSplitMut_sync<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Sync(typeid(slice::iter::RSplitMut<'a, T, P>)) == true &*& [_]slice::iter::RSplitMut_share::<'a, T, P>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::RSplitMut_share::<'a, T, P>(k, t1, l);
{
    open slice::iter::RSplitMut_share::<'a, T, P>()(k, t0, l);
    slice::iter::SplitMut_sync::<'a, T, P>(t1);
    close slice::iter::RSplitMut_share::<'a, T, P>()(k, t1, l);
    leak slice::iter::RSplitMut_share::<'a, T, P>()(k, t1, l);
}

lem slice::iter::init_ref_RSplitMut<'a, T, P>(p: *slice::iter::RSplitMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::RSplitMut_share::<'a, T, P>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::RSplitMut_share::<'a, T, P>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::RSplitMut_share::<'a, T, P>()(k, t, x);
    slice::iter::open_ref_init_perm_RSplitMut::<'a, T, P>(p);
    slice::iter::init_ref_SplitMut::<'a, T, P>(&(*p).inner);
    note(pointer_within_limits(ref_origin(&(*p).inner)));
    produce_lem_ptr_chunk implies_frac(ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*p).inner), ref_initialized_(p))() {
        open [?f]ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*p).inner)();
        slice::iter::close_ref_initialized_RSplitMut::<'a, T, P>(p, f);
        close [f]ref_initialized_::<slice::iter::RSplitMut<'a, T, P>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*p).inner))() {
            open [?f]ref_initialized_::<slice::iter::RSplitMut<'a, T, P>>(p)();
            slice::iter::open_ref_initialized_RSplitMut::<'a, T, P>(p);
            close [f]ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*p).inner)();
        } {
            frac_borrow_implies(k, ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*p).inner), ref_initialized_(p));
        }
    }
    close slice::iter::RSplitMut_share::<'a, T, P>()(k, t, p);
    leak slice::iter::RSplitMut_share::<'a, T, P>()(k, t, p);
}
@*/


impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplitMut<'a, T, P> {
    #[inline]
    pub(super) fn new(slice: &'a mut [T], pred: P) -> Self {
        Self { inner: SplitMut::new(slice, pred) }
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplitMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplitMut")
            .field("v", &self.inner.v)
            .field("finished", &self.inner.finished)
            .finish()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> SplitIter for RSplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn finish(&mut self) -> Option<&'a mut [T]> {
        self.inner.finish()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> Iterator for RSplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]> {
        self.inner.next_back()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.inner.size_hint()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<'a, T, P> DoubleEndedIterator for RSplitMut<'a, T, P>
where
    P: FnMut(&T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]> {
        self.inner.next()
    }
}

#[stable(feature = "slice_rsplit", since = "1.27.0")]
impl<T, P> FusedIterator for RSplitMut<'_, T, P> where P: FnMut(&T) -> bool {}

/// An private iterator over subslices separated by elements that
/// match a predicate function, splitting at most a fixed number of
/// times.
#[derive(Debug)]
struct GenericSplitN<I> {
    iter: I,
    count: usize,
}

/*@
pred<I> <slice::iter::GenericSplitN<I>>.own(t, s) =
    <I>.own(t, s.iter);

lem slice::iter::GenericSplitN_drop<I>()
    req slice::iter::GenericSplitN_own::<I>(?t, ?s);
    ens <I>.own(t, s.iter);
{
    open slice::iter::GenericSplitN_own::<I>(t, s);
}

lem slice::iter::GenericSplitN_own_mono<I0, I1>()
    req type_interp::<I0>() &*& type_interp::<I1>() &*& slice::iter::GenericSplitN_own::<I0>(?t, ?v) &*& is_subtype_of::<I0, I1>() == true;
    ens type_interp::<I0>() &*& type_interp::<I1>() &*& slice::iter::GenericSplitN_own::<I1>(t, slice::iter::GenericSplitN::<I1> { iter: upcast(v.iter), count: upcast(v.count) });
{
    open slice::iter::GenericSplitN_own::<I0>(t, v);
    own_mono::<I0, I1>(t, v.iter);
    close slice::iter::GenericSplitN_own::<I1>(t, slice::iter::GenericSplitN::<I1> { iter: upcast(v.iter), count: upcast(v.count) });
}

lem slice::iter::GenericSplitN_send<I>(t1: thread_id_t)
    req type_interp::<I>() &*& is_Send(typeid(slice::iter::GenericSplitN<I>)) == true &*& slice::iter::GenericSplitN_own::<I>(?t0, ?v);
    ens type_interp::<I>() &*& slice::iter::GenericSplitN_own::<I>(t1, v);
{
    open slice::iter::GenericSplitN_own::<I>(t0, v);
    Send::send::<I>(t0, t1, v.iter);
    close slice::iter::GenericSplitN_own::<I>(t1, v);
}

pred_ctor GenericSplitN_shared<I>(l: *slice::iter::GenericSplitN<I>, c: usize)(;) =
    (*l).count |-> c &*& slice::iter::struct_GenericSplitN_padding::<I>(l);

pred<I> <slice::iter::GenericSplitN<I>>.share(k, t, l) =
    [_]exists::<usize>(?c) &*&
    [_]frac_borrow(k, GenericSplitN_shared::<I>(l, c)) &*&
    [_](<I>.share(k, t, &(*l).iter)) &*&
    pointer_within_limits(&(*l).iter) == true;

lem slice::iter::GenericSplitN_share_mono<I>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::GenericSplitN<I>)
    req type_interp::<I>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::GenericSplitN_share::<I>(k, t, l);
    ens type_interp::<I>() &*& [_]slice::iter::GenericSplitN_share::<I>(k1, t, l);
{
    open slice::iter::GenericSplitN_share::<I>()(k, t, l);
    assert [_]exists::<usize>(?c);
    frac_borrow_mono(k, k1, GenericSplitN_shared::<I>(l, c));
    share_mono::<I>(k, k1, t, &(*l).iter);
    close slice::iter::GenericSplitN_share::<I>()(k1, t, l);
    leak slice::iter::GenericSplitN_share::<I>()(k1, t, l);
}

lem slice::iter::GenericSplitN_share_full<I>(k: lifetime_t, t: thread_id_t, l: *slice::iter::GenericSplitN<I>)
    req type_interp::<I>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::GenericSplitN_full_borrow_content::<I>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<I>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::GenericSplitN_share::<I>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::GenericSplitN_full_borrow_content::<I>(t, l));
    open slice::iter::GenericSplitN_full_borrow_content::<I>(t, l)();
    open slice::iter::GenericSplitN_own::<I>(t, ?s);
    open_points_to(l);
    points_to_limits(&(*l).iter);
    close GenericSplitN_shared::<I>(l, s.count)();
    close_full_borrow_content::<I>(t, &(*l).iter);
    close sep(GenericSplitN_shared::<I>(l, s.count), <I>.full_borrow_content(t, &(*l).iter))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(GenericSplitN_shared::<I>(l, s.count), <I>.full_borrow_content(t, &(*l).iter)), slice::iter::GenericSplitN_full_borrow_content::<I>(t, l))() {
        open True();
        open sep(GenericSplitN_shared::<I>(l, s.count), <I>.full_borrow_content(t, &(*l).iter))();
        open GenericSplitN_shared::<I>(l, s.count)();
        open_full_borrow_content::<I>(t, &(*l).iter);
        close_points_to(l);
        assert *l |-> ?s1;
        close slice::iter::GenericSplitN_own::<I>(t, s1);
        close slice::iter::GenericSplitN_full_borrow_content::<I>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, GenericSplitN_shared::<I>(l, s.count), <I>.full_borrow_content(t, &(*l).iter));
    full_borrow_into_frac_m(k, GenericSplitN_shared::<I>(l, s.count));
    share_full_borrow_m::<I>(k, t, &(*l).iter);
    close exists::<usize>(s.count);
    leak exists::<usize>(s.count);
    close slice::iter::GenericSplitN_share::<I>()(k, t, l);
    leak slice::iter::GenericSplitN_share::<I>()(k, t, l);
}

lem slice::iter::GenericSplitN_sync<I>(t1: thread_id_t)
    req type_interp::<I>() &*& is_Sync(typeid(slice::iter::GenericSplitN<I>)) == true &*& [_]slice::iter::GenericSplitN_share::<I>(?k, ?t0, ?l);
    ens type_interp::<I>() &*& [_]slice::iter::GenericSplitN_share::<I>(k, t1, l);
{
    open slice::iter::GenericSplitN_share::<I>()(k, t0, l);
    Sync::sync::<I>(k, t0, t1, &(*l).iter);
    close slice::iter::GenericSplitN_share::<I>()(k, t1, l);
    leak slice::iter::GenericSplitN_share::<I>()(k, t1, l);
}

pred_ctor GenericSplitN_shared_init<I>(p: *slice::iter::GenericSplitN<I>)(;) =
    ref_padding_initialized(p) &*& ref_initialized(&(*p).count);

lem slice::iter::init_ref_GenericSplitN<I>(p: *slice::iter::GenericSplitN<I>)
    req type_interp::<I>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::GenericSplitN_share::<I>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<I>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::GenericSplitN_share::<I>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::GenericSplitN_share::<I>()(k, t, x);
    assert [_]exists::<usize>(?c);
    slice::iter::open_ref_init_perm_GenericSplitN::<I>(p);
    init_ref_share_m::<I>(k, t, &(*p).iter);
    note(pointer_within_limits(ref_origin(&(*p).iter)));
    {
        let klong = open_frac_borrow_strong_m(k, GenericSplitN_shared::<I>(x, c), q);
        open [?f]GenericSplitN_shared::<I>(x, c)();
        init_ref_readonly(&(*p).count, 1/2);
        slice::iter::init_ref_padding_GenericSplitN::<I>(p, 1/2);
        {
            pred Ctx() =
                ref_padding_end_token(p, x, f/2) &*& [f/2]slice::iter::struct_GenericSplitN_padding::<I>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
                ref_readonly_end_token(&(*p).count, &(*x).count, f/2) &*& [f/2]((*x).count |-> c) &*& [1 - f/2]ref_initialized(&(*p).count);
            produce_lem_ptr_chunk frac_borrow_convert_strong(
                Ctx,
                scaledp(f/2, sep_(GenericSplitN_shared_init::<I>(p), GenericSplitN_shared::<I>(p, c))),
                klong,
                f,
                GenericSplitN_shared::<I>(x, c)
            )() {
                open scaledp(f/2, sep_(GenericSplitN_shared_init::<I>(p), GenericSplitN_shared::<I>(p, c)))();
                open sep_(GenericSplitN_shared_init::<I>(p), GenericSplitN_shared::<I>(p, c))();
                open GenericSplitN_shared_init::<I>(p)();
                open GenericSplitN_shared::<I>(p, c)();
                open Ctx();
                end_ref_readonly(&(*p).count);
                slice::iter::end_ref_padding_GenericSplitN::<I>(p);
                close [f]GenericSplitN_shared::<I>(x, c)();
            } {
                close Ctx();
                close [f/2]GenericSplitN_shared_init::<I>(p)();
                close [f/2]GenericSplitN_shared::<I>(p, c)();
                close [f/2]sep_(GenericSplitN_shared_init::<I>(p), GenericSplitN_shared::<I>(p, c))();
                close scaledp(f/2, sep_(GenericSplitN_shared_init::<I>(p), GenericSplitN_shared::<I>(p, c)))();
                close_frac_borrow_strong_m();
                full_borrow_mono(klong, k, scaledp(f/2, sep_(GenericSplitN_shared_init::<I>(p), GenericSplitN_shared::<I>(p, c))));
                full_borrow_into_frac_m(k, scaledp(f/2, sep_(GenericSplitN_shared_init::<I>(p), GenericSplitN_shared::<I>(p, c))));
                frac_borrow_implies_scaled(k, f/2, sep_(GenericSplitN_shared_init::<I>(p), GenericSplitN_shared::<I>(p, c)));
                frac_borrow_split(k, GenericSplitN_shared_init::<I>(p), GenericSplitN_shared::<I>(p, c));
            }
        }
    }
    frac_borrow_sep(k, GenericSplitN_shared_init::<I>(p), ref_initialized_::<I>(&(*p).iter));
    produce_lem_ptr_chunk implies_frac(sep_(GenericSplitN_shared_init::<I>(p), ref_initialized_::<I>(&(*p).iter)), ref_initialized_(p))() {
        open [?f]sep_(GenericSplitN_shared_init::<I>(p), ref_initialized_::<I>(&(*p).iter))();
        open [f]GenericSplitN_shared_init::<I>(p)();
        open [f]ref_initialized_::<I>(&(*p).iter)();
        slice::iter::close_ref_initialized_GenericSplitN::<I>(p);
        close [f]ref_initialized_::<slice::iter::GenericSplitN<I>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), sep_(GenericSplitN_shared_init::<I>(p), ref_initialized_::<I>(&(*p).iter)))() {
            open [?f]ref_initialized_::<slice::iter::GenericSplitN<I>>(p)();
            slice::iter::open_ref_initialized_GenericSplitN::<I>(p);
            close [f]GenericSplitN_shared_init::<I>(p)();
            close [f]ref_initialized_::<I>(&(*p).iter)();
            close [f]sep_(GenericSplitN_shared_init::<I>(p), ref_initialized_::<I>(&(*p).iter))();
        } {
            frac_borrow_implies(k, sep_(GenericSplitN_shared_init::<I>(p), ref_initialized_::<I>(&(*p).iter)), ref_initialized_(p));
        }
    }
    close slice::iter::GenericSplitN_share::<I>()(k, t, p);
    leak slice::iter::GenericSplitN_share::<I>()(k, t, p);
}
@*/

impl<T, I: SplitIter<Item = T>> Iterator for GenericSplitN<I> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T>
    //@ req thread_token(currentThread) &*& *self |-> ?self0 &*& <slice::iter::GenericSplitN<I>>.own(currentThread, self0);
    //@ ens thread_token(currentThread) &*& *self |-> ?self1 &*& <slice::iter::GenericSplitN<I>>.own(currentThread, self1) &*& <std::option::Option<T>>.own(currentThread, result);
    //@ on_unwind_ens thread_token(currentThread) &*& *self |-> ?self1 &*& <slice::iter::GenericSplitN<I>>.own(currentThread, self1);
    {
        //@ assert lifetime_token(?flft);
        //@ open slice::iter::GenericSplitN_own::<I>(currentThread, self0);
        //@ open_points_to(self);
        match self.count {
            0 => {
                //@ close_points_to(self);
                //@ close slice::iter::GenericSplitN_own::<I>(currentThread, self0);
                //@ close <std::option::Option<T>>.own(currentThread, std::option::Option::None);
                None
            }
            1 => {
                self.count -= 1;
                //@ let_lft 'f = flft;
                let r = self.iter.finish/*@::<I, 'f>@*/();
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close slice::iter::GenericSplitN_own::<I>(currentThread, self1);
                r
            }
            _ => {
                self.count -= 1;
                //@ let_lft 'f = flft;
                let r = self.iter.next/*@::<I, 'f>@*/();
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close slice::iter::GenericSplitN_own::<I>(currentThread, self1);
                r
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req thread_token(?t) &*& [_](<slice::iter::GenericSplitN<I>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
    //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& [_](<slice::iter::GenericSplitN<I>>.size_hint_post(k, t, self, result));
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);
    {
        //@ open slice::iter::GenericSplitN_share::<I>()(k, t, self);
        //@ assert [_]exists::<usize>(?c);
        //@ produce_type_interp::<I>();
        //@ let iter_ref = precreate_ref(&(*self).iter);
        //@ init_ref_share::<I>(k, t, iter_ref);
        //@ leak type_interp::<I>();
        //@ open_frac_borrow(k, ref_initialized_(iter_ref), q/2);
        //@ open [?f_it]ref_initialized_::<I>(iter_ref)();
        //@ let_lft 'k = k;
        let (lower, upper_opt) = self.iter.size_hint/*@::<I, 'k>@*/();
        //@ close [f_it]ref_initialized_::<I>(iter_ref)();
        //@ close_frac_borrow(f_it, ref_initialized_(iter_ref));
        //@ std::open_tuple_2_own::<usize, std::option::Option<usize>>(t, std_tuple_2_::<usize, std::option::Option<usize>> { 0: lower, 1: upper_opt });
        //@ open usize_own(t, lower);
        //@ open_frac_borrow(k, GenericSplitN_shared::<I>(self, c), q/2);
        //@ open [?f]GenericSplitN_shared::<I>(self, c)();
        //@ close usize_own(t, c);
        //@ produce_type_interp::<slice::iter::GenericSplitN<I>>();
        //@ let self_ref_g = precreate_ref(self);
        //@ init_ref_share::<slice::iter::GenericSplitN<I>>(k, t, self_ref_g);
        //@ leak type_interp::<slice::iter::GenericSplitN<I>>();
        //@ open_frac_borrow(k, ref_initialized_(self_ref_g), q/2);
        //@ open [?f_sr]ref_initialized_::<slice::iter::GenericSplitN<I>>(self_ref_g)();
        let self_ref = unsafe { &*(self as *const Self) };
        //@ close_ref_own::<'k, slice::iter::GenericSplitN<I>>(self_ref_g);
        //@ std::verifast::close_tuple_1_own::<&'k slice::iter::GenericSplitN<I>>(t, std_tuple_1_::<&'k slice::iter::GenericSplitN<I>> { 0: self_ref_g });
        let r = (
            cmp::min(self.count, lower),
            Some(upper_opt.map_or/*@::<usize, usize, std_tuple_1_<&'k slice::iter::GenericSplitN<I>>>@*/(self.count, |upper| cmp::min({
                //@ assert <std_tuple_1_<&'cl_lft slice::iter::GenericSplitN<I>>>.own(_t, ?cl_env);
                //@ std::verifast::open_tuple_1_own::<&'cl_lft slice::iter::GenericSplitN<I>>(_t, cl_env);
                //@ std::verifast::open_ref_own::<'cl_lft, slice::iter::GenericSplitN<I>>(_t, cl_env.0);
                //@ open slice::iter::GenericSplitN_share::<I>()('cl_lft, _t, cl_env.0);
                //@ assert [_]exists::<usize>(?c_cl);
                //@ assert [?q_cl]lifetime_token('cl_lft);
                //@ open_frac_borrow('cl_lft, GenericSplitN_shared::<I>(cl_env.0, c_cl), q_cl);
                //@ open [?f_cl]GenericSplitN_shared::<I>(cl_env.0, c_cl)();
                self_ref.count
            }, {
                //@ close [f_cl]GenericSplitN_shared::<I>(cl_env.0, c_cl)();
                //@ close_frac_borrow(f_cl, GenericSplitN_shared::<I>(cl_env.0, c_cl));
                upper
            }))),
        );
        //@ close [f_sr]ref_initialized_::<slice::iter::GenericSplitN<I>>(self_ref_g)();
        //@ close_frac_borrow(f_sr, ref_initialized_(self_ref_g));
        //@ close [f]GenericSplitN_shared::<I>(self, c)();
        //@ close_frac_borrow(f, GenericSplitN_shared::<I>(self, c));
        //@ close usize_own(t, r.0);
        //@ close <std::option::Option<usize>>.own(t, r.1);
        //@ std::close_tuple_2_own::<usize, std::option::Option<usize>>(t, r);
        //@ close slice::iter::GenericSplitN_size_hint_post::<I>()(k, t, self, r);
        //@ leak slice::iter::GenericSplitN_size_hint_post::<I>()(k, t, self, r);
        r
    }
}

/// An iterator over subslices separated by elements that match a predicate
/// function, limited to a given number of splits.
///
/// This struct is created by the [`splitn`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 30, 20, 60, 50];
/// let mut iter = slice.splitn(2, |num| *num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[10, 40][..]));
/// assert_eq!(iter.next(), Some(&[20, 60, 50][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`splitn`]: slice::splitn
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitN<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<Split<'a, T, P>>,
}
/*@
pred<'a, T, P> <slice::iter::SplitN<'a, T, P>>.own(t, s) =
    <slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>.own(t, s.inner);

lem slice::iter::SplitN_drop<'a, T, P>()
    req slice::iter::SplitN_own::<'a, T, P>(?t, ?s);
    ens <slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>.own(t, s.inner);
{
    open slice::iter::SplitN_own::<'a, T, P>(t, s);
}

lem slice::iter::SplitN_own_mono<'a0, 'a1, T0, T1, P0, P1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::SplitN_own::<'a0, T0, P0>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<P0, P1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::SplitN_own::<'a1, T1, P1>(t, slice::iter::SplitN::<'a1, T1, P1> { inner: upcast(v.inner) });
{
    open slice::iter::SplitN_own::<'a0, T0, P0>(t, v);
    open slice::iter::GenericSplitN_own::<slice::iter::Split<'a0, T0, P0>>(t, v.inner);
    slice::iter::GenericSplitN_upcast::<slice::iter::Split<'a0, T0, P0>, slice::iter::Split<'a1, T1, P1>>(v.inner);
    slice::iter::Split_upcast::<'a0, 'a1, T0, T1, P0, P1>(v.inner.iter);
    slice::iter::Split_own_mono::<'a0, 'a1, T0, T1, P0, P1>();
    close slice::iter::GenericSplitN_own::<slice::iter::Split<'a1, T1, P1>>(t, upcast(v.inner));
    close slice::iter::SplitN_own::<'a1, T1, P1>(t, slice::iter::SplitN::<'a1, T1, P1> { inner: upcast(v.inner) });
}

lem slice::iter::SplitN_send<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Send(typeid(slice::iter::SplitN<'a, T, P>)) == true &*& slice::iter::SplitN_own::<'a, T, P>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<P>() &*& slice::iter::SplitN_own::<'a, T, P>(t1, v);
{
    open slice::iter::SplitN_own::<'a, T, P>(t0, v);
    open slice::iter::GenericSplitN_own::<slice::iter::Split<'a, T, P>>(t0, v.inner);
    slice::iter::Split_send::<'a, T, P>(t1);
    close slice::iter::GenericSplitN_own::<slice::iter::Split<'a, T, P>>(t1, v.inner);
    close slice::iter::SplitN_own::<'a, T, P>(t1, v);
}

pred_ctor SplitN_pad<'a, T, P>(l: *slice::iter::SplitN<'a, T, P>)(;) =
    slice::iter::struct_SplitN_padding::<'a, T, P>(l);

pred_ctor SplitN_pad_init<'a, T, P>(p: *slice::iter::SplitN<'a, T, P>)(;) =
    ref_padding_initialized(p);

pred<'a, T, P> <slice::iter::SplitN<'a, T, P>>.share(k, t, l) =
    [_](<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>.share(k, t, &(*l).inner)) &*&
    pointer_within_limits(&(*l).inner) == true;

lem slice::iter::SplitN_share_mono<'a, T, P>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::SplitN<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::SplitN_share::<'a, T, P>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::SplitN_share::<'a, T, P>(k1, t, l);
{
    open slice::iter::SplitN_share::<'a, T, P>()(k, t, l);
    open slice::iter::GenericSplitN_share::<slice::iter::Split<'a, T, P>>()(k, t, &(*l).inner);
    assert [_]exists::<usize>(?c);
    frac_borrow_mono(k, k1, GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(&(*l).inner, c));
    slice::iter::Split_share_mono::<'a, T, P>(k, k1, t, &(*(&(*l).inner)).iter);
    close slice::iter::GenericSplitN_share::<slice::iter::Split<'a, T, P>>()(k1, t, &(*l).inner);
    leak slice::iter::GenericSplitN_share::<slice::iter::Split<'a, T, P>>()(k1, t, &(*l).inner);
    close slice::iter::SplitN_share::<'a, T, P>()(k1, t, l);
    leak slice::iter::SplitN_share::<'a, T, P>()(k1, t, l);
}

lem slice::iter::SplitN_share_full<'a, T, P>(k: lifetime_t, t: thread_id_t, l: *slice::iter::SplitN<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::SplitN_full_borrow_content::<'a, T, P>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::SplitN_share::<'a, T, P>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::SplitN_full_borrow_content::<'a, T, P>(t, l));
    open slice::iter::SplitN_full_borrow_content::<'a, T, P>(t, l)();
    open slice::iter::SplitN_inner(l, _);
    open slice::iter::SplitN_own::<'a, T, P>(t, ?s);
    points_to_limits(&(*l).inner);
    close SplitN_pad::<'a, T, P>(l)();
    close_full_borrow_content::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(t, &(*l).inner);
    close sep(SplitN_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>.full_borrow_content(t, &(*l).inner))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(SplitN_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>.full_borrow_content(t, &(*l).inner)), slice::iter::SplitN_full_borrow_content::<'a, T, P>(t, l))() {
        open True();
        open sep(SplitN_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>.full_borrow_content(t, &(*l).inner))();
        open SplitN_pad::<'a, T, P>(l)();
        open_full_borrow_content::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(t, &(*l).inner);
        close slice::iter::SplitN_inner(l, ?inner1);
        close slice::iter::SplitN_own::<'a, T, P>(t, slice::iter::SplitN::<'a, T, P> { inner: inner1 });
        close slice::iter::SplitN_full_borrow_content::<'a, T, P>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, SplitN_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>.full_borrow_content(t, &(*l).inner));
    leak full_borrow(k, SplitN_pad::<'a, T, P>(l));
    // Now share_full on &(*l).inner (GenericSplitN<base_ty>) directly without type_interp<base_ty>
    let inner_p = &(*l).inner;
    open_full_borrow_strong_m_(k, slice::iter::GenericSplitN_full_borrow_content::<slice::iter::Split<'a, T, P>>(t, inner_p));
    open slice::iter::GenericSplitN_full_borrow_content::<slice::iter::Split<'a, T, P>>(t, inner_p)();
    open slice::iter::GenericSplitN_iter(inner_p, _);
    open slice::iter::GenericSplitN_count(inner_p, _);
    open slice::iter::GenericSplitN_own::<slice::iter::Split<'a, T, P>>(t, ?gs);
    points_to_limits(&(*inner_p).iter);
    close GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(inner_p, gs.count)();
    close_full_borrow_content::<slice::iter::Split<'a, T, P>>(t, &(*inner_p).iter);
    close sep(GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(inner_p, gs.count), <slice::iter::Split<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(inner_p, gs.count), <slice::iter::Split<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter)), slice::iter::GenericSplitN_full_borrow_content::<slice::iter::Split<'a, T, P>>(t, inner_p))() {
        open True();
        open sep(GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(inner_p, gs.count), <slice::iter::Split<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter))();
        open GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(inner_p, gs.count)();
        open_full_borrow_content::<slice::iter::Split<'a, T, P>>(t, &(*inner_p).iter);
        close slice::iter::GenericSplitN_iter(inner_p, ?iter1);
        close slice::iter::GenericSplitN_count(inner_p, gs.count);
        close slice::iter::GenericSplitN_own::<slice::iter::Split<'a, T, P>>(t, slice::iter::GenericSplitN::<slice::iter::Split<'a, T, P>> { iter: iter1, count: gs.count });
        close slice::iter::GenericSplitN_full_borrow_content::<slice::iter::Split<'a, T, P>>(t, inner_p)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(inner_p, gs.count), <slice::iter::Split<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter));
    full_borrow_into_frac_m(k, GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(inner_p, gs.count));
    slice::iter::Split_share_full::<'a, T, P>(k, t, &(*inner_p).iter);
    close exists::<usize>(gs.count);
    leak exists::<usize>(gs.count);
    close slice::iter::GenericSplitN_share::<slice::iter::Split<'a, T, P>>()(k, t, inner_p);
    leak slice::iter::GenericSplitN_share::<slice::iter::Split<'a, T, P>>()(k, t, inner_p);
    close slice::iter::SplitN_share::<'a, T, P>()(k, t, l);
    leak slice::iter::SplitN_share::<'a, T, P>()(k, t, l);
}

lem slice::iter::SplitN_sync<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Sync(typeid(slice::iter::SplitN<'a, T, P>)) == true &*& [_]slice::iter::SplitN_share::<'a, T, P>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::SplitN_share::<'a, T, P>(k, t1, l);
{
    open slice::iter::SplitN_share::<'a, T, P>()(k, t0, l);
    open slice::iter::GenericSplitN_share::<slice::iter::Split<'a, T, P>>()(k, t0, &(*l).inner);
    slice::iter::Split_sync::<'a, T, P>(t1);
    close slice::iter::GenericSplitN_share::<slice::iter::Split<'a, T, P>>()(k, t1, &(*l).inner);
    leak slice::iter::GenericSplitN_share::<slice::iter::Split<'a, T, P>>()(k, t1, &(*l).inner);
    close slice::iter::SplitN_share::<'a, T, P>()(k, t1, l);
    leak slice::iter::SplitN_share::<'a, T, P>()(k, t1, l);
}

lem slice::iter::init_ref_SplitN<'a, T, P>(p: *slice::iter::SplitN<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::SplitN_share::<'a, T, P>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::SplitN_share::<'a, T, P>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::SplitN_share::<'a, T, P>()(k, t, x);
    slice::iter::open_ref_init_perm_SplitN::<'a, T, P>(p);
    // Inline init_ref_GenericSplitN on &(*p).inner
    let ip = &(*p).inner;
    let ix = &(*x).inner;
    open slice::iter::GenericSplitN_share::<slice::iter::Split<'a, T, P>>()(k, t, ix);
    assert [_]exists::<usize>(?c);
    slice::iter::open_ref_init_perm_GenericSplitN::<slice::iter::Split<'a, T, P>>(ip);
    slice::iter::init_ref_Split::<'a, T, P>(&(*ip).iter);
    note(pointer_within_limits(ref_origin(&(*ip).iter)));
    {
        let klong = open_frac_borrow_strong_m(k, GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ix, c), q);
        open [?f]GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ix, c)();
        init_ref_readonly(&(*ip).count, 1/2);
        slice::iter::init_ref_padding_GenericSplitN::<slice::iter::Split<'a, T, P>>(ip, 1/2);
        {
            pred CtxG() =
                ref_padding_end_token(ip, ix, f/2) &*& [f/2]slice::iter::struct_GenericSplitN_padding::<slice::iter::Split<'a, T, P>>(ix) &*& [1 - f/2]ref_padding_initialized(ip) &*&
                ref_readonly_end_token(&(*ip).count, &(*ix).count, f/2) &*& [f/2]((*ix).count |-> c) &*& [1 - f/2]ref_initialized(&(*ip).count);
            produce_lem_ptr_chunk frac_borrow_convert_strong(
                CtxG,
                scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ip, c))),
                klong,
                f,
                GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ix, c)
            )() {
                open scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ip, c)))();
                open sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ip, c))();
                open GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip)();
                open GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ip, c)();
                open CtxG();
                end_ref_readonly(&(*ip).count);
                slice::iter::end_ref_padding_GenericSplitN::<slice::iter::Split<'a, T, P>>(ip);
                close [f]GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ix, c)();
            } {
                close CtxG();
                close [f/2]GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip)();
                close [f/2]GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ip, c)();
                close [f/2]sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ip, c))();
                close scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ip, c)))();
                close_frac_borrow_strong_m();
                full_borrow_mono(klong, k, scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ip, c))));
                full_borrow_into_frac_m(k, scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ip, c))));
                frac_borrow_implies_scaled(k, f/2, sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ip, c)));
                frac_borrow_split(k, GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::Split<'a, T, P>>(ip, c));
            }
        }
    }
    frac_borrow_sep(k, GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*ip).iter));
    produce_lem_ptr_chunk implies_frac(sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*ip).iter)), ref_initialized_(ip))() {
        open [?f]sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*ip).iter))();
        open [f]GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip)();
        open [f]ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*ip).iter)();
        slice::iter::close_ref_initialized_GenericSplitN::<slice::iter::Split<'a, T, P>>(ip);
        close [f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(ip)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(ip), sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*ip).iter)))() {
            open [?f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(ip)();
            slice::iter::open_ref_initialized_GenericSplitN::<slice::iter::Split<'a, T, P>>(ip);
            close [f]GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip)();
            close [f]ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*ip).iter)();
            close [f]sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*ip).iter))();
        } {
            frac_borrow_implies(k, sep_(GenericSplitN_shared_init::<slice::iter::Split<'a, T, P>>(ip), ref_initialized_::<slice::iter::Split<'a, T, P>>(&(*ip).iter)), ref_initialized_(ip));
        }
    }
    close slice::iter::GenericSplitN_share::<slice::iter::Split<'a, T, P>>()(k, t, ip);
    leak slice::iter::GenericSplitN_share::<slice::iter::Split<'a, T, P>>()(k, t, ip);
    note(pointer_within_limits(ref_origin(&(*p).inner)));
    produce_lem_ptr_chunk implies_frac(ref_initialized_::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(&(*p).inner), ref_initialized_(p))() {
        open [?f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(&(*p).inner)();
        slice::iter::close_ref_initialized_SplitN::<'a, T, P>(p, f);
        close [f]ref_initialized_::<slice::iter::SplitN<'a, T, P>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), ref_initialized_::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(&(*p).inner))() {
            open [?f]ref_initialized_::<slice::iter::SplitN<'a, T, P>>(p)();
            slice::iter::open_ref_initialized_SplitN::<'a, T, P>(p);
            close [f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(&(*p).inner)();
        } {
            frac_borrow_implies(k, ref_initialized_::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(&(*p).inner), ref_initialized_(p));
        }
    }
    close slice::iter::SplitN_share::<'a, T, P>()(k, t, p);
    leak slice::iter::SplitN_share::<'a, T, P>()(k, t, p);
}
@*/


impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitN<'a, T, P> {
    #[inline]
    pub(super) fn new(s: Split<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitN<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitN").field("inner", &self.inner).finish()
    }
}

/// An iterator over subslices separated by elements that match a
/// predicate function, limited to a given number of splits, starting
/// from the end of the slice.
///
/// This struct is created by the [`rsplitn`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [10, 40, 30, 20, 60, 50];
/// let mut iter = slice.rsplitn(2, |num| *num % 3 == 0);
/// assert_eq!(iter.next(), Some(&[50][..]));
/// assert_eq!(iter.next(), Some(&[10, 40, 30, 20][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rsplitn`]: slice::rsplitn
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplitN<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<RSplit<'a, T, P>>,
}
/*@
pred<'a, T, P> <slice::iter::RSplitN<'a, T, P>>.own(t, s) =
    <slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>.own(t, s.inner);

lem slice::iter::RSplitN_drop<'a, T, P>()
    req slice::iter::RSplitN_own::<'a, T, P>(?t, ?s);
    ens <slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>.own(t, s.inner);
{
    open slice::iter::RSplitN_own::<'a, T, P>(t, s);
}

lem slice::iter::RSplitN_own_mono<'a0, 'a1, T0, T1, P0, P1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::RSplitN_own::<'a0, T0, P0>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<P0, P1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::RSplitN_own::<'a1, T1, P1>(t, slice::iter::RSplitN::<'a1, T1, P1> { inner: upcast(v.inner) });
{
    open slice::iter::RSplitN_own::<'a0, T0, P0>(t, v);
    open slice::iter::GenericSplitN_own::<slice::iter::RSplit<'a0, T0, P0>>(t, v.inner);
    slice::iter::GenericSplitN_upcast::<slice::iter::RSplit<'a0, T0, P0>, slice::iter::RSplit<'a1, T1, P1>>(v.inner);
    slice::iter::RSplit_upcast::<'a0, 'a1, T0, T1, P0, P1>(v.inner.iter);
    slice::iter::RSplit_own_mono::<'a0, 'a1, T0, T1, P0, P1>();
    close slice::iter::GenericSplitN_own::<slice::iter::RSplit<'a1, T1, P1>>(t, upcast(v.inner));
    close slice::iter::RSplitN_own::<'a1, T1, P1>(t, slice::iter::RSplitN::<'a1, T1, P1> { inner: upcast(v.inner) });
}

lem slice::iter::RSplitN_send<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Send(typeid(slice::iter::RSplitN<'a, T, P>)) == true &*& slice::iter::RSplitN_own::<'a, T, P>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<P>() &*& slice::iter::RSplitN_own::<'a, T, P>(t1, v);
{
    open slice::iter::RSplitN_own::<'a, T, P>(t0, v);
    open slice::iter::GenericSplitN_own::<slice::iter::RSplit<'a, T, P>>(t0, v.inner);
    slice::iter::RSplit_send::<'a, T, P>(t1);
    close slice::iter::GenericSplitN_own::<slice::iter::RSplit<'a, T, P>>(t1, v.inner);
    close slice::iter::RSplitN_own::<'a, T, P>(t1, v);
}

pred_ctor RSplitN_pad<'a, T, P>(l: *slice::iter::RSplitN<'a, T, P>)(;) =
    slice::iter::struct_RSplitN_padding::<'a, T, P>(l);

pred_ctor RSplitN_pad_init<'a, T, P>(p: *slice::iter::RSplitN<'a, T, P>)(;) =
    ref_padding_initialized(p);

pred<'a, T, P> <slice::iter::RSplitN<'a, T, P>>.share(k, t, l) =
    [_](<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>.share(k, t, &(*l).inner)) &*&
    pointer_within_limits(&(*l).inner) == true;

lem slice::iter::RSplitN_share_mono<'a, T, P>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::RSplitN<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::RSplitN_share::<'a, T, P>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::RSplitN_share::<'a, T, P>(k1, t, l);
{
    open slice::iter::RSplitN_share::<'a, T, P>()(k, t, l);
    open slice::iter::GenericSplitN_share::<slice::iter::RSplit<'a, T, P>>()(k, t, &(*l).inner);
    assert [_]exists::<usize>(?c);
    frac_borrow_mono(k, k1, GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(&(*l).inner, c));
    slice::iter::RSplit_share_mono::<'a, T, P>(k, k1, t, &(*(&(*l).inner)).iter);
    close slice::iter::GenericSplitN_share::<slice::iter::RSplit<'a, T, P>>()(k1, t, &(*l).inner);
    leak slice::iter::GenericSplitN_share::<slice::iter::RSplit<'a, T, P>>()(k1, t, &(*l).inner);
    close slice::iter::RSplitN_share::<'a, T, P>()(k1, t, l);
    leak slice::iter::RSplitN_share::<'a, T, P>()(k1, t, l);
}

lem slice::iter::RSplitN_share_full<'a, T, P>(k: lifetime_t, t: thread_id_t, l: *slice::iter::RSplitN<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::RSplitN_full_borrow_content::<'a, T, P>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::RSplitN_share::<'a, T, P>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::RSplitN_full_borrow_content::<'a, T, P>(t, l));
    open slice::iter::RSplitN_full_borrow_content::<'a, T, P>(t, l)();
    open slice::iter::RSplitN_inner(l, _);
    open slice::iter::RSplitN_own::<'a, T, P>(t, ?s);
    points_to_limits(&(*l).inner);
    close RSplitN_pad::<'a, T, P>(l)();
    close_full_borrow_content::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(t, &(*l).inner);
    close sep(RSplitN_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>.full_borrow_content(t, &(*l).inner))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(RSplitN_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>.full_borrow_content(t, &(*l).inner)), slice::iter::RSplitN_full_borrow_content::<'a, T, P>(t, l))() {
        open True();
        open sep(RSplitN_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>.full_borrow_content(t, &(*l).inner))();
        open RSplitN_pad::<'a, T, P>(l)();
        open_full_borrow_content::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(t, &(*l).inner);
        close slice::iter::RSplitN_inner(l, ?inner1);
        close slice::iter::RSplitN_own::<'a, T, P>(t, slice::iter::RSplitN::<'a, T, P> { inner: inner1 });
        close slice::iter::RSplitN_full_borrow_content::<'a, T, P>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, RSplitN_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>.full_borrow_content(t, &(*l).inner));
    leak full_borrow(k, RSplitN_pad::<'a, T, P>(l));
    // Now share_full on &(*l).inner (GenericSplitN<base_ty>) directly without type_interp<base_ty>
    let inner_p = &(*l).inner;
    open_full_borrow_strong_m_(k, slice::iter::GenericSplitN_full_borrow_content::<slice::iter::RSplit<'a, T, P>>(t, inner_p));
    open slice::iter::GenericSplitN_full_borrow_content::<slice::iter::RSplit<'a, T, P>>(t, inner_p)();
    open slice::iter::GenericSplitN_iter(inner_p, _);
    open slice::iter::GenericSplitN_count(inner_p, _);
    open slice::iter::GenericSplitN_own::<slice::iter::RSplit<'a, T, P>>(t, ?gs);
    points_to_limits(&(*inner_p).iter);
    close GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(inner_p, gs.count)();
    close_full_borrow_content::<slice::iter::RSplit<'a, T, P>>(t, &(*inner_p).iter);
    close sep(GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(inner_p, gs.count), <slice::iter::RSplit<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(inner_p, gs.count), <slice::iter::RSplit<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter)), slice::iter::GenericSplitN_full_borrow_content::<slice::iter::RSplit<'a, T, P>>(t, inner_p))() {
        open True();
        open sep(GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(inner_p, gs.count), <slice::iter::RSplit<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter))();
        open GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(inner_p, gs.count)();
        open_full_borrow_content::<slice::iter::RSplit<'a, T, P>>(t, &(*inner_p).iter);
        close slice::iter::GenericSplitN_iter(inner_p, ?iter1);
        close slice::iter::GenericSplitN_count(inner_p, gs.count);
        close slice::iter::GenericSplitN_own::<slice::iter::RSplit<'a, T, P>>(t, slice::iter::GenericSplitN::<slice::iter::RSplit<'a, T, P>> { iter: iter1, count: gs.count });
        close slice::iter::GenericSplitN_full_borrow_content::<slice::iter::RSplit<'a, T, P>>(t, inner_p)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(inner_p, gs.count), <slice::iter::RSplit<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter));
    full_borrow_into_frac_m(k, GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(inner_p, gs.count));
    slice::iter::RSplit_share_full::<'a, T, P>(k, t, &(*inner_p).iter);
    close exists::<usize>(gs.count);
    leak exists::<usize>(gs.count);
    close slice::iter::GenericSplitN_share::<slice::iter::RSplit<'a, T, P>>()(k, t, inner_p);
    leak slice::iter::GenericSplitN_share::<slice::iter::RSplit<'a, T, P>>()(k, t, inner_p);
    close slice::iter::RSplitN_share::<'a, T, P>()(k, t, l);
    leak slice::iter::RSplitN_share::<'a, T, P>()(k, t, l);
}

lem slice::iter::RSplitN_sync<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Sync(typeid(slice::iter::RSplitN<'a, T, P>)) == true &*& [_]slice::iter::RSplitN_share::<'a, T, P>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::RSplitN_share::<'a, T, P>(k, t1, l);
{
    open slice::iter::RSplitN_share::<'a, T, P>()(k, t0, l);
    open slice::iter::GenericSplitN_share::<slice::iter::RSplit<'a, T, P>>()(k, t0, &(*l).inner);
    slice::iter::RSplit_sync::<'a, T, P>(t1);
    close slice::iter::GenericSplitN_share::<slice::iter::RSplit<'a, T, P>>()(k, t1, &(*l).inner);
    leak slice::iter::GenericSplitN_share::<slice::iter::RSplit<'a, T, P>>()(k, t1, &(*l).inner);
    close slice::iter::RSplitN_share::<'a, T, P>()(k, t1, l);
    leak slice::iter::RSplitN_share::<'a, T, P>()(k, t1, l);
}

lem slice::iter::init_ref_RSplitN<'a, T, P>(p: *slice::iter::RSplitN<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::RSplitN_share::<'a, T, P>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::RSplitN_share::<'a, T, P>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::RSplitN_share::<'a, T, P>()(k, t, x);
    slice::iter::open_ref_init_perm_RSplitN::<'a, T, P>(p);
    // Inline init_ref_GenericSplitN on &(*p).inner
    let ip = &(*p).inner;
    let ix = &(*x).inner;
    open slice::iter::GenericSplitN_share::<slice::iter::RSplit<'a, T, P>>()(k, t, ix);
    assert [_]exists::<usize>(?c);
    slice::iter::open_ref_init_perm_GenericSplitN::<slice::iter::RSplit<'a, T, P>>(ip);
    slice::iter::init_ref_RSplit::<'a, T, P>(&(*ip).iter);
    note(pointer_within_limits(ref_origin(&(*ip).iter)));
    {
        let klong = open_frac_borrow_strong_m(k, GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ix, c), q);
        open [?f]GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ix, c)();
        init_ref_readonly(&(*ip).count, 1/2);
        slice::iter::init_ref_padding_GenericSplitN::<slice::iter::RSplit<'a, T, P>>(ip, 1/2);
        {
            pred CtxG() =
                ref_padding_end_token(ip, ix, f/2) &*& [f/2]slice::iter::struct_GenericSplitN_padding::<slice::iter::RSplit<'a, T, P>>(ix) &*& [1 - f/2]ref_padding_initialized(ip) &*&
                ref_readonly_end_token(&(*ip).count, &(*ix).count, f/2) &*& [f/2]((*ix).count |-> c) &*& [1 - f/2]ref_initialized(&(*ip).count);
            produce_lem_ptr_chunk frac_borrow_convert_strong(
                CtxG,
                scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ip, c))),
                klong,
                f,
                GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ix, c)
            )() {
                open scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ip, c)))();
                open sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ip, c))();
                open GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip)();
                open GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ip, c)();
                open CtxG();
                end_ref_readonly(&(*ip).count);
                slice::iter::end_ref_padding_GenericSplitN::<slice::iter::RSplit<'a, T, P>>(ip);
                close [f]GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ix, c)();
            } {
                close CtxG();
                close [f/2]GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip)();
                close [f/2]GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ip, c)();
                close [f/2]sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ip, c))();
                close scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ip, c)))();
                close_frac_borrow_strong_m();
                full_borrow_mono(klong, k, scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ip, c))));
                full_borrow_into_frac_m(k, scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ip, c))));
                frac_borrow_implies_scaled(k, f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ip, c)));
                frac_borrow_split(k, GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplit<'a, T, P>>(ip, c));
            }
        }
    }
    frac_borrow_sep(k, GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplit<'a, T, P>>(&(*ip).iter));
    produce_lem_ptr_chunk implies_frac(sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplit<'a, T, P>>(&(*ip).iter)), ref_initialized_(ip))() {
        open [?f]sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplit<'a, T, P>>(&(*ip).iter))();
        open [f]GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip)();
        open [f]ref_initialized_::<slice::iter::RSplit<'a, T, P>>(&(*ip).iter)();
        slice::iter::close_ref_initialized_GenericSplitN::<slice::iter::RSplit<'a, T, P>>(ip);
        close [f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(ip)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(ip), sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplit<'a, T, P>>(&(*ip).iter)))() {
            open [?f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(ip)();
            slice::iter::open_ref_initialized_GenericSplitN::<slice::iter::RSplit<'a, T, P>>(ip);
            close [f]GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip)();
            close [f]ref_initialized_::<slice::iter::RSplit<'a, T, P>>(&(*ip).iter)();
            close [f]sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplit<'a, T, P>>(&(*ip).iter))();
        } {
            frac_borrow_implies(k, sep_(GenericSplitN_shared_init::<slice::iter::RSplit<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplit<'a, T, P>>(&(*ip).iter)), ref_initialized_(ip));
        }
    }
    close slice::iter::GenericSplitN_share::<slice::iter::RSplit<'a, T, P>>()(k, t, ip);
    leak slice::iter::GenericSplitN_share::<slice::iter::RSplit<'a, T, P>>()(k, t, ip);
    note(pointer_within_limits(ref_origin(&(*p).inner)));
    produce_lem_ptr_chunk implies_frac(ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(&(*p).inner), ref_initialized_(p))() {
        open [?f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(&(*p).inner)();
        slice::iter::close_ref_initialized_RSplitN::<'a, T, P>(p, f);
        close [f]ref_initialized_::<slice::iter::RSplitN<'a, T, P>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(&(*p).inner))() {
            open [?f]ref_initialized_::<slice::iter::RSplitN<'a, T, P>>(p)();
            slice::iter::open_ref_initialized_RSplitN::<'a, T, P>(p);
            close [f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(&(*p).inner)();
        } {
            frac_borrow_implies(k, ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(&(*p).inner), ref_initialized_(p));
        }
    }
    close slice::iter::RSplitN_share::<'a, T, P>()(k, t, p);
    leak slice::iter::RSplitN_share::<'a, T, P>()(k, t, p);
}
@*/


impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplitN<'a, T, P> {
    #[inline]
    pub(super) fn new(s: RSplit<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplitN<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplitN").field("inner", &self.inner).finish()
    }
}

/// An iterator over subslices separated by elements that match a predicate
/// function, limited to a given number of splits.
///
/// This struct is created by the [`splitn_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = [10, 40, 30, 20, 60, 50];
/// let iter = slice.splitn_mut(2, |num| *num % 3 == 0);
/// ```
///
/// [`splitn_mut`]: slice::splitn_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct SplitNMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<SplitMut<'a, T, P>>,
}
/*@
pred<'a, T, P> <slice::iter::SplitNMut<'a, T, P>>.own(t, s) =
    <slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>.own(t, s.inner);

lem slice::iter::SplitNMut_drop<'a, T, P>()
    req slice::iter::SplitNMut_own::<'a, T, P>(?t, ?s);
    ens <slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>.own(t, s.inner);
{
    open slice::iter::SplitNMut_own::<'a, T, P>(t, s);
}

lem slice::iter::SplitNMut_own_mono<'a0, 'a1, T, P0, P1>()
    req type_interp::<T>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::SplitNMut_own::<'a0, T, P0>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<P0, P1>() == true;
    ens type_interp::<T>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::SplitNMut_own::<'a1, T, P1>(t, slice::iter::SplitNMut::<'a1, T, P1> { inner: upcast(v.inner) });
{
    open slice::iter::SplitNMut_own::<'a0, T, P0>(t, v);
    open slice::iter::GenericSplitN_own::<slice::iter::SplitMut<'a0, T, P0>>(t, v.inner);
    slice::iter::GenericSplitN_upcast::<slice::iter::SplitMut<'a0, T, P0>, slice::iter::SplitMut<'a1, T, P1>>(v.inner);
    slice::iter::SplitMut_upcast::<'a0, 'a1, T, P0, P1>(v.inner.iter);
    slice::iter::SplitMut_own_mono::<'a0, 'a1, T, P0, P1>();
    close slice::iter::GenericSplitN_own::<slice::iter::SplitMut<'a1, T, P1>>(t, upcast(v.inner));
    close slice::iter::SplitNMut_own::<'a1, T, P1>(t, slice::iter::SplitNMut::<'a1, T, P1> { inner: upcast(v.inner) });
}

lem slice::iter::SplitNMut_send<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Send(typeid(slice::iter::SplitNMut<'a, T, P>)) == true &*& slice::iter::SplitNMut_own::<'a, T, P>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<P>() &*& slice::iter::SplitNMut_own::<'a, T, P>(t1, v);
{
    open slice::iter::SplitNMut_own::<'a, T, P>(t0, v);
    open slice::iter::GenericSplitN_own::<slice::iter::SplitMut<'a, T, P>>(t0, v.inner);
    slice::iter::SplitMut_send::<'a, T, P>(t1);
    close slice::iter::GenericSplitN_own::<slice::iter::SplitMut<'a, T, P>>(t1, v.inner);
    close slice::iter::SplitNMut_own::<'a, T, P>(t1, v);
}

pred_ctor SplitNMut_pad<'a, T, P>(l: *slice::iter::SplitNMut<'a, T, P>)(;) =
    slice::iter::struct_SplitNMut_padding::<'a, T, P>(l);

pred_ctor SplitNMut_pad_init<'a, T, P>(p: *slice::iter::SplitNMut<'a, T, P>)(;) =
    ref_padding_initialized(p);

pred<'a, T, P> <slice::iter::SplitNMut<'a, T, P>>.share(k, t, l) =
    [_](<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>.share(k, t, &(*l).inner)) &*&
    pointer_within_limits(&(*l).inner) == true;

lem slice::iter::SplitNMut_share_mono<'a, T, P>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::SplitNMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::SplitNMut_share::<'a, T, P>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::SplitNMut_share::<'a, T, P>(k1, t, l);
{
    open slice::iter::SplitNMut_share::<'a, T, P>()(k, t, l);
    open slice::iter::GenericSplitN_share::<slice::iter::SplitMut<'a, T, P>>()(k, t, &(*l).inner);
    assert [_]exists::<usize>(?c);
    frac_borrow_mono(k, k1, GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(&(*l).inner, c));
    slice::iter::SplitMut_share_mono::<'a, T, P>(k, k1, t, &(*(&(*l).inner)).iter);
    close slice::iter::GenericSplitN_share::<slice::iter::SplitMut<'a, T, P>>()(k1, t, &(*l).inner);
    leak slice::iter::GenericSplitN_share::<slice::iter::SplitMut<'a, T, P>>()(k1, t, &(*l).inner);
    close slice::iter::SplitNMut_share::<'a, T, P>()(k1, t, l);
    leak slice::iter::SplitNMut_share::<'a, T, P>()(k1, t, l);
}

lem slice::iter::SplitNMut_share_full<'a, T, P>(k: lifetime_t, t: thread_id_t, l: *slice::iter::SplitNMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::SplitNMut_full_borrow_content::<'a, T, P>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::SplitNMut_share::<'a, T, P>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::SplitNMut_full_borrow_content::<'a, T, P>(t, l));
    open slice::iter::SplitNMut_full_borrow_content::<'a, T, P>(t, l)();
    open slice::iter::SplitNMut_inner(l, _);
    open slice::iter::SplitNMut_own::<'a, T, P>(t, ?s);
    points_to_limits(&(*l).inner);
    close SplitNMut_pad::<'a, T, P>(l)();
    close_full_borrow_content::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(t, &(*l).inner);
    close sep(SplitNMut_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>.full_borrow_content(t, &(*l).inner))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(SplitNMut_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>.full_borrow_content(t, &(*l).inner)), slice::iter::SplitNMut_full_borrow_content::<'a, T, P>(t, l))() {
        open True();
        open sep(SplitNMut_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>.full_borrow_content(t, &(*l).inner))();
        open SplitNMut_pad::<'a, T, P>(l)();
        open_full_borrow_content::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(t, &(*l).inner);
        close slice::iter::SplitNMut_inner(l, ?inner1);
        close slice::iter::SplitNMut_own::<'a, T, P>(t, slice::iter::SplitNMut::<'a, T, P> { inner: inner1 });
        close slice::iter::SplitNMut_full_borrow_content::<'a, T, P>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, SplitNMut_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>.full_borrow_content(t, &(*l).inner));
    leak full_borrow(k, SplitNMut_pad::<'a, T, P>(l));
    // Now share_full on &(*l).inner (GenericSplitN<base_ty>) directly without type_interp<base_ty>
    let inner_p = &(*l).inner;
    open_full_borrow_strong_m_(k, slice::iter::GenericSplitN_full_borrow_content::<slice::iter::SplitMut<'a, T, P>>(t, inner_p));
    open slice::iter::GenericSplitN_full_borrow_content::<slice::iter::SplitMut<'a, T, P>>(t, inner_p)();
    open slice::iter::GenericSplitN_iter(inner_p, _);
    open slice::iter::GenericSplitN_count(inner_p, _);
    open slice::iter::GenericSplitN_own::<slice::iter::SplitMut<'a, T, P>>(t, ?gs);
    points_to_limits(&(*inner_p).iter);
    close GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(inner_p, gs.count)();
    close_full_borrow_content::<slice::iter::SplitMut<'a, T, P>>(t, &(*inner_p).iter);
    close sep(GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(inner_p, gs.count), <slice::iter::SplitMut<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(inner_p, gs.count), <slice::iter::SplitMut<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter)), slice::iter::GenericSplitN_full_borrow_content::<slice::iter::SplitMut<'a, T, P>>(t, inner_p))() {
        open True();
        open sep(GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(inner_p, gs.count), <slice::iter::SplitMut<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter))();
        open GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(inner_p, gs.count)();
        open_full_borrow_content::<slice::iter::SplitMut<'a, T, P>>(t, &(*inner_p).iter);
        close slice::iter::GenericSplitN_iter(inner_p, ?iter1);
        close slice::iter::GenericSplitN_count(inner_p, gs.count);
        close slice::iter::GenericSplitN_own::<slice::iter::SplitMut<'a, T, P>>(t, slice::iter::GenericSplitN::<slice::iter::SplitMut<'a, T, P>> { iter: iter1, count: gs.count });
        close slice::iter::GenericSplitN_full_borrow_content::<slice::iter::SplitMut<'a, T, P>>(t, inner_p)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(inner_p, gs.count), <slice::iter::SplitMut<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter));
    full_borrow_into_frac_m(k, GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(inner_p, gs.count));
    slice::iter::SplitMut_share_full::<'a, T, P>(k, t, &(*inner_p).iter);
    close exists::<usize>(gs.count);
    leak exists::<usize>(gs.count);
    close slice::iter::GenericSplitN_share::<slice::iter::SplitMut<'a, T, P>>()(k, t, inner_p);
    leak slice::iter::GenericSplitN_share::<slice::iter::SplitMut<'a, T, P>>()(k, t, inner_p);
    close slice::iter::SplitNMut_share::<'a, T, P>()(k, t, l);
    leak slice::iter::SplitNMut_share::<'a, T, P>()(k, t, l);
}

lem slice::iter::SplitNMut_sync<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Sync(typeid(slice::iter::SplitNMut<'a, T, P>)) == true &*& [_]slice::iter::SplitNMut_share::<'a, T, P>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::SplitNMut_share::<'a, T, P>(k, t1, l);
{
    open slice::iter::SplitNMut_share::<'a, T, P>()(k, t0, l);
    open slice::iter::GenericSplitN_share::<slice::iter::SplitMut<'a, T, P>>()(k, t0, &(*l).inner);
    slice::iter::SplitMut_sync::<'a, T, P>(t1);
    close slice::iter::GenericSplitN_share::<slice::iter::SplitMut<'a, T, P>>()(k, t1, &(*l).inner);
    leak slice::iter::GenericSplitN_share::<slice::iter::SplitMut<'a, T, P>>()(k, t1, &(*l).inner);
    close slice::iter::SplitNMut_share::<'a, T, P>()(k, t1, l);
    leak slice::iter::SplitNMut_share::<'a, T, P>()(k, t1, l);
}

lem slice::iter::init_ref_SplitNMut<'a, T, P>(p: *slice::iter::SplitNMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::SplitNMut_share::<'a, T, P>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::SplitNMut_share::<'a, T, P>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::SplitNMut_share::<'a, T, P>()(k, t, x);
    slice::iter::open_ref_init_perm_SplitNMut::<'a, T, P>(p);
    // Inline init_ref_GenericSplitN on &(*p).inner
    let ip = &(*p).inner;
    let ix = &(*x).inner;
    open slice::iter::GenericSplitN_share::<slice::iter::SplitMut<'a, T, P>>()(k, t, ix);
    assert [_]exists::<usize>(?c);
    slice::iter::open_ref_init_perm_GenericSplitN::<slice::iter::SplitMut<'a, T, P>>(ip);
    slice::iter::init_ref_SplitMut::<'a, T, P>(&(*ip).iter);
    note(pointer_within_limits(ref_origin(&(*ip).iter)));
    {
        let klong = open_frac_borrow_strong_m(k, GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ix, c), q);
        open [?f]GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ix, c)();
        init_ref_readonly(&(*ip).count, 1/2);
        slice::iter::init_ref_padding_GenericSplitN::<slice::iter::SplitMut<'a, T, P>>(ip, 1/2);
        {
            pred CtxG() =
                ref_padding_end_token(ip, ix, f/2) &*& [f/2]slice::iter::struct_GenericSplitN_padding::<slice::iter::SplitMut<'a, T, P>>(ix) &*& [1 - f/2]ref_padding_initialized(ip) &*&
                ref_readonly_end_token(&(*ip).count, &(*ix).count, f/2) &*& [f/2]((*ix).count |-> c) &*& [1 - f/2]ref_initialized(&(*ip).count);
            produce_lem_ptr_chunk frac_borrow_convert_strong(
                CtxG,
                scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ip, c))),
                klong,
                f,
                GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ix, c)
            )() {
                open scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ip, c)))();
                open sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ip, c))();
                open GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip)();
                open GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ip, c)();
                open CtxG();
                end_ref_readonly(&(*ip).count);
                slice::iter::end_ref_padding_GenericSplitN::<slice::iter::SplitMut<'a, T, P>>(ip);
                close [f]GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ix, c)();
            } {
                close CtxG();
                close [f/2]GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip)();
                close [f/2]GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ip, c)();
                close [f/2]sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ip, c))();
                close scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ip, c)))();
                close_frac_borrow_strong_m();
                full_borrow_mono(klong, k, scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ip, c))));
                full_borrow_into_frac_m(k, scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ip, c))));
                frac_borrow_implies_scaled(k, f/2, sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ip, c)));
                frac_borrow_split(k, GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::SplitMut<'a, T, P>>(ip, c));
            }
        }
    }
    frac_borrow_sep(k, GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*ip).iter));
    produce_lem_ptr_chunk implies_frac(sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*ip).iter)), ref_initialized_(ip))() {
        open [?f]sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*ip).iter))();
        open [f]GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip)();
        open [f]ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*ip).iter)();
        slice::iter::close_ref_initialized_GenericSplitN::<slice::iter::SplitMut<'a, T, P>>(ip);
        close [f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(ip)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(ip), sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*ip).iter)))() {
            open [?f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(ip)();
            slice::iter::open_ref_initialized_GenericSplitN::<slice::iter::SplitMut<'a, T, P>>(ip);
            close [f]GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip)();
            close [f]ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*ip).iter)();
            close [f]sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*ip).iter))();
        } {
            frac_borrow_implies(k, sep_(GenericSplitN_shared_init::<slice::iter::SplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::SplitMut<'a, T, P>>(&(*ip).iter)), ref_initialized_(ip));
        }
    }
    close slice::iter::GenericSplitN_share::<slice::iter::SplitMut<'a, T, P>>()(k, t, ip);
    leak slice::iter::GenericSplitN_share::<slice::iter::SplitMut<'a, T, P>>()(k, t, ip);
    note(pointer_within_limits(ref_origin(&(*p).inner)));
    produce_lem_ptr_chunk implies_frac(ref_initialized_::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(&(*p).inner), ref_initialized_(p))() {
        open [?f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(&(*p).inner)();
        slice::iter::close_ref_initialized_SplitNMut::<'a, T, P>(p, f);
        close [f]ref_initialized_::<slice::iter::SplitNMut<'a, T, P>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), ref_initialized_::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(&(*p).inner))() {
            open [?f]ref_initialized_::<slice::iter::SplitNMut<'a, T, P>>(p)();
            slice::iter::open_ref_initialized_SplitNMut::<'a, T, P>(p);
            close [f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(&(*p).inner)();
        } {
            frac_borrow_implies(k, ref_initialized_::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(&(*p).inner), ref_initialized_(p));
        }
    }
    close slice::iter::SplitNMut_share::<'a, T, P>()(k, t, p);
    leak slice::iter::SplitNMut_share::<'a, T, P>()(k, t, p);
}
@*/


impl<'a, T: 'a, P: FnMut(&T) -> bool> SplitNMut<'a, T, P> {
    #[inline]
    pub(super) fn new(s: SplitMut<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for SplitNMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SplitNMut").field("inner", &self.inner).finish()
    }
}

/// An iterator over subslices separated by elements that match a
/// predicate function, limited to a given number of splits, starting
/// from the end of the slice.
///
/// This struct is created by the [`rsplitn_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = [10, 40, 30, 20, 60, 50];
/// let iter = slice.rsplitn_mut(2, |num| *num % 3 == 0);
/// ```
///
/// [`rsplitn_mut`]: slice::rsplitn_mut
/// [slices]: slice
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RSplitNMut<'a, T: 'a, P>
where
    P: FnMut(&T) -> bool,
{
    inner: GenericSplitN<RSplitMut<'a, T, P>>,
}
/*@
pred<'a, T, P> <slice::iter::RSplitNMut<'a, T, P>>.own(t, s) =
    <slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>.own(t, s.inner);

lem slice::iter::RSplitNMut_drop<'a, T, P>()
    req slice::iter::RSplitNMut_own::<'a, T, P>(?t, ?s);
    ens <slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>.own(t, s.inner);
{
    open slice::iter::RSplitNMut_own::<'a, T, P>(t, s);
}

lem slice::iter::RSplitNMut_own_mono<'a0, 'a1, T, P0, P1>()
    req type_interp::<T>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::RSplitNMut_own::<'a0, T, P0>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<P0, P1>() == true;
    ens type_interp::<T>() &*& type_interp::<P0>() &*& type_interp::<P1>() &*&
        slice::iter::RSplitNMut_own::<'a1, T, P1>(t, slice::iter::RSplitNMut::<'a1, T, P1> { inner: upcast(v.inner) });
{
    open slice::iter::RSplitNMut_own::<'a0, T, P0>(t, v);
    open slice::iter::GenericSplitN_own::<slice::iter::RSplitMut<'a0, T, P0>>(t, v.inner);
    slice::iter::GenericSplitN_upcast::<slice::iter::RSplitMut<'a0, T, P0>, slice::iter::RSplitMut<'a1, T, P1>>(v.inner);
    slice::iter::RSplitMut_upcast::<'a0, 'a1, T, P0, P1>(v.inner.iter);
    slice::iter::RSplitMut_own_mono::<'a0, 'a1, T, P0, P1>();
    close slice::iter::GenericSplitN_own::<slice::iter::RSplitMut<'a1, T, P1>>(t, upcast(v.inner));
    close slice::iter::RSplitNMut_own::<'a1, T, P1>(t, slice::iter::RSplitNMut::<'a1, T, P1> { inner: upcast(v.inner) });
}

lem slice::iter::RSplitNMut_send<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Send(typeid(slice::iter::RSplitNMut<'a, T, P>)) == true &*& slice::iter::RSplitNMut_own::<'a, T, P>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<P>() &*& slice::iter::RSplitNMut_own::<'a, T, P>(t1, v);
{
    open slice::iter::RSplitNMut_own::<'a, T, P>(t0, v);
    open slice::iter::GenericSplitN_own::<slice::iter::RSplitMut<'a, T, P>>(t0, v.inner);
    slice::iter::RSplitMut_send::<'a, T, P>(t1);
    close slice::iter::GenericSplitN_own::<slice::iter::RSplitMut<'a, T, P>>(t1, v.inner);
    close slice::iter::RSplitNMut_own::<'a, T, P>(t1, v);
}

pred_ctor RSplitNMut_pad<'a, T, P>(l: *slice::iter::RSplitNMut<'a, T, P>)(;) =
    slice::iter::struct_RSplitNMut_padding::<'a, T, P>(l);

pred_ctor RSplitNMut_pad_init<'a, T, P>(p: *slice::iter::RSplitNMut<'a, T, P>)(;) =
    ref_padding_initialized(p);

pred<'a, T, P> <slice::iter::RSplitNMut<'a, T, P>>.share(k, t, l) =
    [_](<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>.share(k, t, &(*l).inner)) &*&
    pointer_within_limits(&(*l).inner) == true;

lem slice::iter::RSplitNMut_share_mono<'a, T, P>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::RSplitNMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::RSplitNMut_share::<'a, T, P>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::RSplitNMut_share::<'a, T, P>(k1, t, l);
{
    open slice::iter::RSplitNMut_share::<'a, T, P>()(k, t, l);
    open slice::iter::GenericSplitN_share::<slice::iter::RSplitMut<'a, T, P>>()(k, t, &(*l).inner);
    assert [_]exists::<usize>(?c);
    frac_borrow_mono(k, k1, GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(&(*l).inner, c));
    slice::iter::RSplitMut_share_mono::<'a, T, P>(k, k1, t, &(*(&(*l).inner)).iter);
    close slice::iter::GenericSplitN_share::<slice::iter::RSplitMut<'a, T, P>>()(k1, t, &(*l).inner);
    leak slice::iter::GenericSplitN_share::<slice::iter::RSplitMut<'a, T, P>>()(k1, t, &(*l).inner);
    close slice::iter::RSplitNMut_share::<'a, T, P>()(k1, t, l);
    leak slice::iter::RSplitNMut_share::<'a, T, P>()(k1, t, l);
}

lem slice::iter::RSplitNMut_share_full<'a, T, P>(k: lifetime_t, t: thread_id_t, l: *slice::iter::RSplitNMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::RSplitNMut_full_borrow_content::<'a, T, P>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::RSplitNMut_share::<'a, T, P>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::RSplitNMut_full_borrow_content::<'a, T, P>(t, l));
    open slice::iter::RSplitNMut_full_borrow_content::<'a, T, P>(t, l)();
    open slice::iter::RSplitNMut_inner(l, _);
    open slice::iter::RSplitNMut_own::<'a, T, P>(t, ?s);
    points_to_limits(&(*l).inner);
    close RSplitNMut_pad::<'a, T, P>(l)();
    close_full_borrow_content::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(t, &(*l).inner);
    close sep(RSplitNMut_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>.full_borrow_content(t, &(*l).inner))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(RSplitNMut_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>.full_borrow_content(t, &(*l).inner)), slice::iter::RSplitNMut_full_borrow_content::<'a, T, P>(t, l))() {
        open True();
        open sep(RSplitNMut_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>.full_borrow_content(t, &(*l).inner))();
        open RSplitNMut_pad::<'a, T, P>(l)();
        open_full_borrow_content::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(t, &(*l).inner);
        close slice::iter::RSplitNMut_inner(l, ?inner1);
        close slice::iter::RSplitNMut_own::<'a, T, P>(t, slice::iter::RSplitNMut::<'a, T, P> { inner: inner1 });
        close slice::iter::RSplitNMut_full_borrow_content::<'a, T, P>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, RSplitNMut_pad::<'a, T, P>(l), <slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>.full_borrow_content(t, &(*l).inner));
    leak full_borrow(k, RSplitNMut_pad::<'a, T, P>(l));
    // Now share_full on &(*l).inner (GenericSplitN<base_ty>) directly without type_interp<base_ty>
    let inner_p = &(*l).inner;
    open_full_borrow_strong_m_(k, slice::iter::GenericSplitN_full_borrow_content::<slice::iter::RSplitMut<'a, T, P>>(t, inner_p));
    open slice::iter::GenericSplitN_full_borrow_content::<slice::iter::RSplitMut<'a, T, P>>(t, inner_p)();
    open slice::iter::GenericSplitN_iter(inner_p, _);
    open slice::iter::GenericSplitN_count(inner_p, _);
    open slice::iter::GenericSplitN_own::<slice::iter::RSplitMut<'a, T, P>>(t, ?gs);
    points_to_limits(&(*inner_p).iter);
    close GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(inner_p, gs.count)();
    close_full_borrow_content::<slice::iter::RSplitMut<'a, T, P>>(t, &(*inner_p).iter);
    close sep(GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(inner_p, gs.count), <slice::iter::RSplitMut<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(inner_p, gs.count), <slice::iter::RSplitMut<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter)), slice::iter::GenericSplitN_full_borrow_content::<slice::iter::RSplitMut<'a, T, P>>(t, inner_p))() {
        open True();
        open sep(GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(inner_p, gs.count), <slice::iter::RSplitMut<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter))();
        open GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(inner_p, gs.count)();
        open_full_borrow_content::<slice::iter::RSplitMut<'a, T, P>>(t, &(*inner_p).iter);
        close slice::iter::GenericSplitN_iter(inner_p, ?iter1);
        close slice::iter::GenericSplitN_count(inner_p, gs.count);
        close slice::iter::GenericSplitN_own::<slice::iter::RSplitMut<'a, T, P>>(t, slice::iter::GenericSplitN::<slice::iter::RSplitMut<'a, T, P>> { iter: iter1, count: gs.count });
        close slice::iter::GenericSplitN_full_borrow_content::<slice::iter::RSplitMut<'a, T, P>>(t, inner_p)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(inner_p, gs.count), <slice::iter::RSplitMut<'a, T, P>>.full_borrow_content(t, &(*inner_p).iter));
    full_borrow_into_frac_m(k, GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(inner_p, gs.count));
    slice::iter::RSplitMut_share_full::<'a, T, P>(k, t, &(*inner_p).iter);
    close exists::<usize>(gs.count);
    leak exists::<usize>(gs.count);
    close slice::iter::GenericSplitN_share::<slice::iter::RSplitMut<'a, T, P>>()(k, t, inner_p);
    leak slice::iter::GenericSplitN_share::<slice::iter::RSplitMut<'a, T, P>>()(k, t, inner_p);
    close slice::iter::RSplitNMut_share::<'a, T, P>()(k, t, l);
    leak slice::iter::RSplitNMut_share::<'a, T, P>()(k, t, l);
}

lem slice::iter::RSplitNMut_sync<'a, T, P>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<P>() &*& is_Sync(typeid(slice::iter::RSplitNMut<'a, T, P>)) == true &*& [_]slice::iter::RSplitNMut_share::<'a, T, P>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<P>() &*& [_]slice::iter::RSplitNMut_share::<'a, T, P>(k, t1, l);
{
    open slice::iter::RSplitNMut_share::<'a, T, P>()(k, t0, l);
    open slice::iter::GenericSplitN_share::<slice::iter::RSplitMut<'a, T, P>>()(k, t0, &(*l).inner);
    slice::iter::RSplitMut_sync::<'a, T, P>(t1);
    close slice::iter::GenericSplitN_share::<slice::iter::RSplitMut<'a, T, P>>()(k, t1, &(*l).inner);
    leak slice::iter::GenericSplitN_share::<slice::iter::RSplitMut<'a, T, P>>()(k, t1, &(*l).inner);
    close slice::iter::RSplitNMut_share::<'a, T, P>()(k, t1, l);
    leak slice::iter::RSplitNMut_share::<'a, T, P>()(k, t1, l);
}

lem slice::iter::init_ref_RSplitNMut<'a, T, P>(p: *slice::iter::RSplitNMut<'a, T, P>)
    req type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::RSplitNMut_share::<'a, T, P>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<P>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::RSplitNMut_share::<'a, T, P>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::RSplitNMut_share::<'a, T, P>()(k, t, x);
    slice::iter::open_ref_init_perm_RSplitNMut::<'a, T, P>(p);
    // Inline init_ref_GenericSplitN on &(*p).inner
    let ip = &(*p).inner;
    let ix = &(*x).inner;
    open slice::iter::GenericSplitN_share::<slice::iter::RSplitMut<'a, T, P>>()(k, t, ix);
    assert [_]exists::<usize>(?c);
    slice::iter::open_ref_init_perm_GenericSplitN::<slice::iter::RSplitMut<'a, T, P>>(ip);
    slice::iter::init_ref_RSplitMut::<'a, T, P>(&(*ip).iter);
    note(pointer_within_limits(ref_origin(&(*ip).iter)));
    {
        let klong = open_frac_borrow_strong_m(k, GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ix, c), q);
        open [?f]GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ix, c)();
        init_ref_readonly(&(*ip).count, 1/2);
        slice::iter::init_ref_padding_GenericSplitN::<slice::iter::RSplitMut<'a, T, P>>(ip, 1/2);
        {
            pred CtxG() =
                ref_padding_end_token(ip, ix, f/2) &*& [f/2]slice::iter::struct_GenericSplitN_padding::<slice::iter::RSplitMut<'a, T, P>>(ix) &*& [1 - f/2]ref_padding_initialized(ip) &*&
                ref_readonly_end_token(&(*ip).count, &(*ix).count, f/2) &*& [f/2]((*ix).count |-> c) &*& [1 - f/2]ref_initialized(&(*ip).count);
            produce_lem_ptr_chunk frac_borrow_convert_strong(
                CtxG,
                scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ip, c))),
                klong,
                f,
                GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ix, c)
            )() {
                open scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ip, c)))();
                open sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ip, c))();
                open GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip)();
                open GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ip, c)();
                open CtxG();
                end_ref_readonly(&(*ip).count);
                slice::iter::end_ref_padding_GenericSplitN::<slice::iter::RSplitMut<'a, T, P>>(ip);
                close [f]GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ix, c)();
            } {
                close CtxG();
                close [f/2]GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip)();
                close [f/2]GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ip, c)();
                close [f/2]sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ip, c))();
                close scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ip, c)))();
                close_frac_borrow_strong_m();
                full_borrow_mono(klong, k, scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ip, c))));
                full_borrow_into_frac_m(k, scaledp(f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ip, c))));
                frac_borrow_implies_scaled(k, f/2, sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ip, c)));
                frac_borrow_split(k, GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), GenericSplitN_shared::<slice::iter::RSplitMut<'a, T, P>>(ip, c));
            }
        }
    }
    frac_borrow_sep(k, GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplitMut<'a, T, P>>(&(*ip).iter));
    produce_lem_ptr_chunk implies_frac(sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplitMut<'a, T, P>>(&(*ip).iter)), ref_initialized_(ip))() {
        open [?f]sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplitMut<'a, T, P>>(&(*ip).iter))();
        open [f]GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip)();
        open [f]ref_initialized_::<slice::iter::RSplitMut<'a, T, P>>(&(*ip).iter)();
        slice::iter::close_ref_initialized_GenericSplitN::<slice::iter::RSplitMut<'a, T, P>>(ip);
        close [f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(ip)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(ip), sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplitMut<'a, T, P>>(&(*ip).iter)))() {
            open [?f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(ip)();
            slice::iter::open_ref_initialized_GenericSplitN::<slice::iter::RSplitMut<'a, T, P>>(ip);
            close [f]GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip)();
            close [f]ref_initialized_::<slice::iter::RSplitMut<'a, T, P>>(&(*ip).iter)();
            close [f]sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplitMut<'a, T, P>>(&(*ip).iter))();
        } {
            frac_borrow_implies(k, sep_(GenericSplitN_shared_init::<slice::iter::RSplitMut<'a, T, P>>(ip), ref_initialized_::<slice::iter::RSplitMut<'a, T, P>>(&(*ip).iter)), ref_initialized_(ip));
        }
    }
    close slice::iter::GenericSplitN_share::<slice::iter::RSplitMut<'a, T, P>>()(k, t, ip);
    leak slice::iter::GenericSplitN_share::<slice::iter::RSplitMut<'a, T, P>>()(k, t, ip);
    note(pointer_within_limits(ref_origin(&(*p).inner)));
    produce_lem_ptr_chunk implies_frac(ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(&(*p).inner), ref_initialized_(p))() {
        open [?f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(&(*p).inner)();
        slice::iter::close_ref_initialized_RSplitNMut::<'a, T, P>(p, f);
        close [f]ref_initialized_::<slice::iter::RSplitNMut<'a, T, P>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(&(*p).inner))() {
            open [?f]ref_initialized_::<slice::iter::RSplitNMut<'a, T, P>>(p)();
            slice::iter::open_ref_initialized_RSplitNMut::<'a, T, P>(p);
            close [f]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(&(*p).inner)();
        } {
            frac_borrow_implies(k, ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(&(*p).inner), ref_initialized_(p));
        }
    }
    close slice::iter::RSplitNMut_share::<'a, T, P>()(k, t, p);
    leak slice::iter::RSplitNMut_share::<'a, T, P>()(k, t, p);
}
@*/


impl<'a, T: 'a, P: FnMut(&T) -> bool> RSplitNMut<'a, T, P> {
    #[inline]
    pub(super) fn new(s: RSplitMut<'a, T, P>, n: usize) -> Self {
        Self { inner: GenericSplitN { iter: s, count: n } }
    }
}

#[stable(feature = "core_impl_debug", since = "1.9.0")]
impl<T: fmt::Debug, P> fmt::Debug for RSplitNMut<'_, T, P>
where
    P: FnMut(&T) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RSplitNMut").field("inner", &self.inner).finish()
    }
}

forward_iterator! { SplitN: T, &'a [T] }
forward_iterator! { RSplitN: T, &'a [T] }
forward_iterator! { SplitNMut: T, &'a mut [T] }
forward_iterator! { RSplitNMut: T, &'a mut [T] }

/// An iterator over overlapping subslices of length `size`.
///
/// This struct is created by the [`windows`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['r', 'u', 's', 't'];
/// let mut iter = slice.windows(2);
/// assert_eq!(iter.next(), Some(&['r', 'u'][..]));
/// assert_eq!(iter.next(), Some(&['u', 's'][..]));
/// assert_eq!(iter.next(), Some(&['s', 't'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`windows`]: slice::windows
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct Windows<'a, T: 'a> {
    v: &'a [T],
    size: NonZero<usize>,
}

impl<'a, T: 'a> Windows<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], size: NonZero<usize>) -> Self {
        Self { v: slice, size }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Clone for Windows<'_, T> {
    fn clone(&self) -> Self {
        Windows { v: self.v, size: self.size }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for Windows<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.size.get() > self.v.len() {
            None
        } else {
            let ret = Some(&self.v[..self.size.get()]);
            self.v = &self.v[1..];
            ret
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.size.get() > self.v.len() {
            (0, Some(0))
        } else {
            let size = self.v.len() - self.size.get() + 1;
            (size, Some(size))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        let size = self.size.get();
        if let Some(rest) = self.v.get(n..)
            && let Some(nth) = rest.get(..size)
        {
            self.v = &rest[1..];
            Some(nth)
        } else {
            // setting length to 0 is cheaper than overwriting the pointer when assigning &[]
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.size.get() > self.v.len() {
            None
        } else {
            let start = self.v.len() - self.size.get();
            Some(&self.v[start..])
        }
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a [T]
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*&
        (*self).v |-> ?v &*& (*self).size |-> ?sz &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        sz.get() <= v.len() &*& idx < v.len() - sz.get() + 1;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        (*self).v |-> v &*& (*self).size |-> sz &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        shared_slice_valid::<'a, T>(t, result) &*&
        (result as *T) == (v as *T) + idx &*& result.len() == sz.get();
    @*/
    //@ on_unwind_ens false;
    {
        //@ open shared_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ std::num::NonZero_usize_limits(sz);
        //@ ptr_subrange_valid::<T>(base, v.len(), idx, sz.get());
        //@ open slice_ptr_valid::<T>(base + idx, sz.get());
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ ptr_range_split_limits::<T>(base, v.len(), idx);
        //@ subslice_array_share_elems::<'a, T>(t, v, idx, sz.get());
        // SAFETY: since the caller guarantees that `i` is in bounds,
        // which means that `i` cannot overflow an `isize`, and the
        // slice created by `from_raw_parts` is a subslice of `self.v`
        // thus is guaranteed to be valid for the lifetime `'a` of `self.v`.
        let r = unsafe { from_raw_parts(self.v.as_ptr().add(idx), self.size.get()) };
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ close shared_slice_valid::<'a, T>(t, v);
        //@ close slice_ptr_valid::<T>(base + idx, sz.get());
        //@ close shared_slice_valid::<'a, T>(t, r);
        r
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> DoubleEndedIterator for Windows<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.nth_back(0)
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(end) = self.v.len().checked_sub(n)
            && let Some(start) = end.checked_sub(self.size.get())
        {
            let res = &self.v[start..end];
            self.v = &self.v[..end - 1];
            Some(res)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> ExactSizeIterator for Windows<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for Windows<'_, T> {}

#[stable(feature = "fused", since = "1.26.0")]
impl<T> FusedIterator for Windows<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for Windows<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for Windows<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`chunks`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.chunks(2);
/// assert_eq!(iter.next(), Some(&['l', 'o'][..]));
/// assert_eq!(iter.next(), Some(&['r', 'e'][..]));
/// assert_eq!(iter.next(), Some(&['m'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`chunks`]: slice::chunks
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct Chunks<'a, T: 'a> {
    v: &'a [T],
    chunk_size: usize,
}

/*@
pred<'a, T> <slice::iter::Chunks<'a, T>>.own(t, s) =
    shared_slice_valid::<'a, T>(t, s.v) &*& 0 < s.chunk_size;

lem slice::iter::Chunks_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& slice::iter::Chunks_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& slice::iter::Chunks_own::<'a1, T1>(t, slice::iter::Chunks::<'a1, T1> { v: v.v as *[T1], chunk_size: upcast(v.chunk_size) });
{
    open slice::iter::Chunks_own::<'a0, T0>(t, v);
    shared_slice_valid_mono::<'a0, 'a1, T0, T1>(t, v.v);
    close slice::iter::Chunks_own::<'a1, T1>(t, slice::iter::Chunks::<'a1, T1> { v: v.v as *[T1], chunk_size: upcast(v.chunk_size) });
}

lem slice::iter::Chunks_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(slice::iter::Chunks<'a, T>)) == true &*& slice::iter::Chunks_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& slice::iter::Chunks_own::<'a, T>(t1, v);
{
    open slice::iter::Chunks_own::<'a, T>(t0, v);
    std::slice::is_Send_slice_ref::<'a, T>();
    shared_slice_valid_sync::<'a, T>(t0, t1, v.v);
    close slice::iter::Chunks_own::<'a, T>(t1, v);
}
@*/

impl<'a, T: 'a> Chunks<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Clone for Chunks<'_, T> {
    fn clone(&self) -> Self {
        Chunks { v: self.v, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for Chunks<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.v.is_empty() {
            None
        } else {
            let chunksz = cmp::min(self.v.len(), self.chunk_size);
            let (fst, snd) = self.v.split_at(chunksz);
            self.v = snd;
            Some(fst)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            let rest = &self.v[start..];
            let (chunk, rest) = rest.split_at(self.chunk_size.min(rest.len()));
            self.v = rest;
            Some(chunk)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.v.is_empty() {
            None
        } else {
            let start = (self.v.len() - 1) / self.chunk_size * self.chunk_size;
            Some(&self.v[start..])
        }
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a [T]
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*&
        (*self).v |-> ?v &*& (*self).chunk_size |-> ?cs &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        0 < cs &*& 0 < v.len() &*& idx < (v.len() - 1) / cs + 1;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        (*self).v |-> v &*& (*self).chunk_size |-> cs &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        shared_slice_valid::<'a, T>(t, result) &*&
        (result as *T) == (v as *T) + idx * cs &*&
        result.len() == (if v.len() - idx * cs <= cs { v.len() - idx * cs } else { cs });
    @*/
    //@ on_unwind_ens false;
    {
        //@ open shared_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ mul_div_ceil_bound(v.len(), cs, idx);
        //@ close slice_ptr_valid::<T>(base, v.len());
        let start = idx * self.chunk_size;
        // SAFETY: the caller guarantees that `i` is in bounds,
        // which means that `start` must be in bounds of the
        // underlying `self.v` slice, and we made sure that `len`
        // is also in bounds of `self.v`. Thus, `start` cannot overflow
        // an `isize`, and the slice constructed by `from_raw_parts`
        // is a subslice of `self.v` which is guaranteed to be valid
        // for the lifetime `'a` of `self.v`.
        let r = unsafe {
            let len = cmp::min(self.v.len().unchecked_sub(start), self.chunk_size);
            //@ ptr_subrange_valid::<T>(base, v.len(), start, len);
            //@ open slice_ptr_valid::<T>(base + start, len);
            //@ open slice_ptr_valid::<T>(base, v.len());
            //@ ptr_range_split_limits::<T>(base, v.len(), start);
            //@ subslice_array_share_elems::<'a, T>(t, v, start, len);
            let res = from_raw_parts(self.v.as_ptr().add(start), len);
            //@ close slice_ptr_valid::<T>(base, v.len());
            //@ close slice_ptr_valid::<T>(base + start, len);
            res
        };
        //@ close shared_slice_valid::<'a, T>(t, v);
        //@ close shared_slice_valid::<'a, T>(t, r);
        r
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> DoubleEndedIterator for Chunks<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::Chunks<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::Chunks<'a, T>>.own(t, self1) &*& <std::option::Option<&'a [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ open <slice::iter::Chunks<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        if self.v.is_empty() {
            //@ close <slice::iter::Chunks<'a, T>>.own(t, self0);
            //@ close_points_to(self);
            //@ close <std::option::Option<&'a [T]>>.own(t, std::option::Option::None);
            None
        } else {
            //@ open shared_slice_valid::<'a, T>(t, v);
            //@ let base = strip_pointer_metadata(v as pointer) as *T;
            //@ open slice_ptr_valid::<T>(base, v.len());
            //@ rem_chunksz_le_len(v.len(), cs);
            //@ close slice_ptr_valid::<T>(base, v.len());
            let remainder = self.v.len() % self.chunk_size;
            let chunksz = if remainder != 0 { remainder } else { self.chunk_size };
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, v.len() - chunksz);
            //@ ptr_subrange_valid::<T>(base, v.len(), v.len() - chunksz, chunksz);
            //@ open slice_ptr_valid::<T>(base, v.len());
            let (fst, snd) = unsafe { self.v.split_at_unchecked(self.v.len() - chunksz) };
            //@ close shared_slice_valid::<'a, T>(t, fst);
            //@ open slice_ptr_valid::<T>(base + (v.len() - chunksz), chunksz);
            self.v = fst;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::Chunks<'a, T>>.own(t, self1);
            //@ std::slice::close_slice_ref_own::<'a, T>(t, snd);
            //@ close <std::option::Option<&'a [T]>>.own(t, std::option::Option::Some(snd));
            Some(snd)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            let start = (len - 1 - n) * self.chunk_size;
            let end = start + (self.v.len() - start).min(self.chunk_size);
            let nth_back = &self.v[start..end];
            self.v = &self.v[..start];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> ExactSizeIterator for Chunks<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for Chunks<'_, T> {}

#[stable(feature = "fused", since = "1.26.0")]
impl<T> FusedIterator for Chunks<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for Chunks<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for Chunks<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`chunks_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.chunks_mut(2);
/// ```
///
/// [`chunks_mut`]: slice::chunks_mut
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rust1", since = "1.0.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunksMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

/*@
pred<'a, T> <slice::iter::ChunksMut<'a, T>>.own(t, s) =
    mut_slice_valid::<'a, T>(t, s.v) &*& 0 < s.chunk_size;

pred_ctor ChunksMut_shared<'a, T>(l: *slice::iter::ChunksMut<'a, T>, s: slice::iter::ChunksMut<'a, T>)(;) =
    (*l).v |-> s.v &*& (*l).chunk_size |-> s.chunk_size &*& slice::iter::struct_ChunksMut_padding::<'a, T>(l);

pred_ctor ChunksMut_rest<'a, T>(t: thread_id_t, s: slice::iter::ChunksMut<'a, T>)() =
    slice::iter::ChunksMut_own::<'a, T>(t, s);

pred<'a, T> <slice::iter::ChunksMut<'a, T>>.share(k, t, l) =
    [_]exists::<slice::iter::ChunksMut<'a, T>>(?s) &*&
    [_]frac_borrow(k, ChunksMut_shared::<'a, T>(l, s)) &*&
    0 < s.chunk_size &*& 0 <= s.v.len() &*& s.v.len() <= usize::MAX;

pred<'a, T> <slice::iter::ChunksMut<'a, T>>.size_hint_post(k, t, l, r) =
    [_]exists::<slice::iter::ChunksMut<'a, T>>(?s) &*&
    [_]frac_borrow(k, ChunksMut_shared::<'a, T>(l, s)) &*&
    0 < s.chunk_size &*&
    r.0 == (if s.v.len() == 0 { 0 } else { (s.v.len() - 1) / s.chunk_size + 1 }) &*&
    r.1 == std::option::Option::Some(r.0);

lem slice::iter::ChunksMut_share_mono<'a, T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::ChunksMut<'a, T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::ChunksMut_share::<'a, T>(k, t, l);
    ens type_interp::<T>() &*& [_]slice::iter::ChunksMut_share::<'a, T>(k1, t, l);
{
    open slice::iter::ChunksMut_share::<'a, T>()(k, t, l);
    assert [_]exists::<slice::iter::ChunksMut<'a, T>>(?s);
    frac_borrow_mono(k, k1, ChunksMut_shared::<'a, T>(l, s));
    close slice::iter::ChunksMut_share::<'a, T>()(k1, t, l);
    leak slice::iter::ChunksMut_share::<'a, T>()(k1, t, l);
}

lem slice::iter::ChunksMut_share_full<'a, T>(k: lifetime_t, t: thread_id_t, l: *slice::iter::ChunksMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::ChunksMut_full_borrow_content::<'a, T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::ChunksMut_share::<'a, T>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::ChunksMut_full_borrow_content::<'a, T>(t, l));
    open slice::iter::ChunksMut_full_borrow_content::<'a, T>(t, l)();
    open slice::iter::ChunksMut_own::<'a, T>(t, ?s);
    open mut_slice_valid::<'a, T>(t, s.v);
    let base = strip_pointer_metadata(s.v as pointer) as *T;
    open slice_ptr_valid::<T>(base, s.v.len());
    close slice_ptr_valid::<T>(base, s.v.len());
    close mut_slice_valid::<'a, T>(t, s.v);
    close slice::iter::ChunksMut_own::<'a, T>(t, s);
    close ChunksMut_shared::<'a, T>(l, s)();
    close ChunksMut_rest::<'a, T>(t, s)();
    close sep(ChunksMut_shared::<'a, T>(l, s), ChunksMut_rest::<'a, T>(t, s))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(ChunksMut_shared::<'a, T>(l, s), ChunksMut_rest::<'a, T>(t, s)), slice::iter::ChunksMut_full_borrow_content::<'a, T>(t, l))() {
        open True();
        open sep(ChunksMut_shared::<'a, T>(l, s), ChunksMut_rest::<'a, T>(t, s))();
        open ChunksMut_shared::<'a, T>(l, s)();
        open ChunksMut_rest::<'a, T>(t, s)();
        close slice::iter::ChunksMut_full_borrow_content::<'a, T>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, ChunksMut_shared::<'a, T>(l, s), ChunksMut_rest::<'a, T>(t, s));
    full_borrow_into_frac_m(k, ChunksMut_shared::<'a, T>(l, s));
    leak full_borrow(k, ChunksMut_rest::<'a, T>(t, s));
    close exists::<slice::iter::ChunksMut<'a, T>>(s);
    leak exists::<slice::iter::ChunksMut<'a, T>>(s);
    close slice::iter::ChunksMut_share::<'a, T>()(k, t, l);
    leak slice::iter::ChunksMut_share::<'a, T>()(k, t, l);
}

lem slice::iter::ChunksMut_sync<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Sync(typeid(slice::iter::ChunksMut<'a, T>)) == true &*& [_]slice::iter::ChunksMut_share::<'a, T>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& [_]slice::iter::ChunksMut_share::<'a, T>(k, t1, l);
{
    open slice::iter::ChunksMut_share::<'a, T>()(k, t0, l);
    close slice::iter::ChunksMut_share::<'a, T>()(k, t1, l);
    leak slice::iter::ChunksMut_share::<'a, T>()(k, t1, l);
}

lem slice::iter::init_ref_ChunksMut<'a, T>(p: *slice::iter::ChunksMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::ChunksMut_share::<'a, T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::ChunksMut_share::<'a, T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::ChunksMut_share::<'a, T>()(k, t, x);
    assert [_]exists::<slice::iter::ChunksMut<'a, T>>(?s);
    slice::iter::open_ref_init_perm_ChunksMut::<'a, T>(p);
    let klong = open_frac_borrow_strong_m(k, ChunksMut_shared::<'a, T>(x, s), q);
    open [?f]ChunksMut_shared::<'a, T>(x, s)();
    init_ref_readonly(&(*p).v, 1/2);
    init_ref_readonly(&(*p).chunk_size, 1/2);
    slice::iter::init_ref_padding_ChunksMut::<'a, T>(p, 1/2);
    {
        pred P() = ref_padding_initialized(p) &*& ref_initialized(&(*p).v) &*& ref_initialized(&(*p).chunk_size);
        close [1 - f/2]P();
        slice::iter::close_ref_initialized_ChunksMut::<'a, T>(p);
        open P();
    }
    {
        pred Ctx() =
            ref_padding_end_token(p, x, f/2) &*& [f/2]slice::iter::struct_ChunksMut_padding::<'a, T>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
            ref_readonly_end_token(&(*p).v, &(*x).v, f/2) &*& [f/2]((*x).v |-> s.v) &*& [1 - f/2]ref_initialized(&(*p).v) &*&
            ref_readonly_end_token(&(*p).chunk_size, &(*x).chunk_size, f/2) &*& [f/2]((*x).chunk_size |-> s.chunk_size) &*& [1 - f/2]ref_initialized(&(*p).chunk_size);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            scaledp(f/2, sep_(ref_initialized_(p), ChunksMut_shared::<'a, T>(p, s))),
            klong,
            f,
            ChunksMut_shared::<'a, T>(x, s)
        )() {
            open scaledp(f/2, sep_(ref_initialized_(p), ChunksMut_shared::<'a, T>(p, s)))();
            open sep_(ref_initialized_(p), ChunksMut_shared::<'a, T>(p, s))();
            open ref_initialized_::<slice::iter::ChunksMut<'a, T>>(p)();
            open ChunksMut_shared::<'a, T>(p, s)();
            slice::iter::open_ref_initialized_ChunksMut::<'a, T>(p);
            open Ctx();
            end_ref_readonly(&(*p).v);
            end_ref_readonly(&(*p).chunk_size);
            slice::iter::end_ref_padding_ChunksMut::<'a, T>(p);
            close [f]ChunksMut_shared::<'a, T>(x, s)();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<slice::iter::ChunksMut<'a, T>>(p)();
            close [f/2]ChunksMut_shared::<'a, T>(p, s)();
            close [f/2]sep_(ref_initialized_(p), ChunksMut_shared::<'a, T>(p, s))();
            close scaledp(f/2, sep_(ref_initialized_(p), ChunksMut_shared::<'a, T>(p, s)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), ChunksMut_shared::<'a, T>(p, s))));
            full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(p), ChunksMut_shared::<'a, T>(p, s))));
            frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), ChunksMut_shared::<'a, T>(p, s)));
            frac_borrow_split(k, ref_initialized_(p), ChunksMut_shared::<'a, T>(p, s));
        }
    }
    close slice::iter::ChunksMut_share::<'a, T>()(k, t, p);
    leak slice::iter::ChunksMut_share::<'a, T>()(k, t, p);
}

lem slice::iter::ChunksMut_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& slice::iter::ChunksMut_own::<'a0, T>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& slice::iter::ChunksMut_own::<'a1, T>(t, slice::iter::ChunksMut::<'a1, T> { v: v.v as *[T], chunk_size: upcast(v.chunk_size) });
{
    open slice::iter::ChunksMut_own::<'a0, T>(t, v);
    mut_slice_valid_mono::<'a0, 'a1, T>(t, v.v);
    close slice::iter::ChunksMut_own::<'a1, T>(t, slice::iter::ChunksMut::<'a1, T> { v: v.v as *[T], chunk_size: upcast(v.chunk_size) });
}

lem slice::iter::ChunksMut_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(slice::iter::ChunksMut<'a, T>)) == true &*& slice::iter::ChunksMut_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& slice::iter::ChunksMut_own::<'a, T>(t1, v);
{
    open slice::iter::ChunksMut_own::<'a, T>(t0, v);
    mut_slice_valid_send::<'a, T>(t0, t1, v.v);
    close slice::iter::ChunksMut_own::<'a, T>(t1, v);
}
@*/

impl<'a, T: 'a> ChunksMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size, _marker: PhantomData }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for ChunksMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ChunksMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ChunksMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::ChunksMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        if self.v.is_empty() {
            //@ close <slice::iter::ChunksMut<'a, T>>.own(t, self0);
            //@ close_points_to(self);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        } else {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open mut_slice_valid::<'a, T>(t, v);
            //@ let base = strip_pointer_metadata(v as pointer) as *T;
            let sz = cmp::min(self.v.len(), self.chunk_size);
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, sz);
            //@ ptr_subrange_valid::<T>(base, v.len(), sz, v.len() - sz);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, tail) = unsafe { self.v.split_at_mut(sz) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), sz);
            //@ array_fbc_to_slice_fb::<T>('a, t, head);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, tail);
            //@ open slice_ptr_valid::<T>(base, sz);
            self.v = tail;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ChunksMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *head };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req [?f](*self).v |-> ?v &*& [f](*self).chunk_size |-> ?cs &*& 0 < cs &*& 0 <= v.len() &*& v.len() <= usize::MAX;
    //@ ens [f](*self).v |-> v &*& [f](*self).chunk_size |-> cs &*& result.0 == (if v.len() == 0 { 0 } else { (v.len() - 1) / cs + 1 }) &*& result.1 == std::option::Option::Some(result.0);
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open slice::iter::ChunksMut_share::<'a, T>()(k, t, self);
        assert [_]exists::<slice::iter::ChunksMut<'a, T>>(?s);
        open_frac_borrow(k, ChunksMut_shared::<'a, T>(self, s), q);
        open [?f]ChunksMut_shared::<'a, T>(self, s)();
        let result = call();
        close [f]ChunksMut_shared::<'a, T>(self, s)();
        close_frac_borrow(f, ChunksMut_shared::<'a, T>(self, s));
        close usize_own(t, result.0);
        close usize_own(t, result.0);
        close <std::option::Option<usize>>.own(t, result.1);
        std::close_tuple_2_own::<usize, std::option::Option<usize>>(t, result);
        close slice::iter::ChunksMut_size_hint_post::<'a, T>()(k, t, self, result);
        leak slice::iter::ChunksMut_size_hint_post::<'a, T>()(k, t, self, result);
    }
    @*/
    {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ChunksMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ChunksMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::ChunksMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        //@ open mut_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            //@ mul_mono_l(0, n, cs);
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ ptr_subrange_valid::<T>(base, v.len(), start, v.len() - start);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: `start < self.v.len()` ensures this is in bounds
            let (_, rest) = unsafe { self.v.split_at_mut(start) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), start);
            //@ leak full_borrow('a, array_fbc::<T>(t, base, start));
            let csz = self.chunk_size.min(rest.len());
            //@ ptr_subrange_valid::<T>(base + start, rest.len(), 0, csz);
            //@ ptr_subrange_valid::<T>(base + start, rest.len(), csz, rest.len() - csz);
            //@ open slice_ptr_valid::<T>(base + start, rest.len());
            // SAFETY: `.min(rest.len()` ensures this is in bounds
            let (chunk, rest) = unsafe { rest.split_at_mut(csz) };
            //@ array_fbc_split::<T>('a, t, base + start, v.len() - start, csz);
            //@ array_fbc_to_slice_fb::<T>('a, t, chunk);
            //@ lifetime_token_trade_back(q, 'a);
            //@ open slice_ptr_valid::<T>(base + start, csz);
            self.v = rest;
            //@ assert (*self).v |-> ?rest2;
            //@ close mut_slice_valid::<'a, T>(t, rest2);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ChunksMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *chunk };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        } else {
            //@ leak full_borrow('a, array_fbc::<T>(t, base, v.len()));
            //@ open slice_ptr_valid::<T>(base, v.len());
            self.v = &mut [];
            //@ assert (*self).v |-> ?ev;
            //@ make_empty_mut_slice_valid::<'a, T>(t, ev);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ChunksMut<'a, T>>.own(t, self1);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.v.is_empty() {
            None
        } else {
            let start = (self.v.len() - 1) / self.chunk_size * self.chunk_size;
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            Some(unsafe { &mut *self.v.get_unchecked_mut(start..) })
        }
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a mut [T]
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*&
        (*self).v |-> ?v &*& (*self).chunk_size |-> ?cs &*&
        slice_ptr_valid::<T>(strip_pointer_metadata(v as pointer) as *T, v.len()) &*&
        (v as *T) == (strip_pointer_metadata(v as pointer) as *T) &*&
        0 < cs &*& 0 < v.len() &*& idx < (v.len() - 1) / cs + 1 &*&
        full_borrow('a, array_fbc::<T>(t, (strip_pointer_metadata(v as pointer) as *T) + idx * cs,
            if v.len() - idx * cs <= cs { v.len() - idx * cs } else { cs }));
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        (*self).v |-> v &*& (*self).chunk_size |-> cs &*&
        slice_ptr_valid::<T>(strip_pointer_metadata(v as pointer) as *T, v.len()) &*&
        full_borrow('a, <[T]>.full_borrow_content(t, result)) &*&
        slice_ptr_valid::<T>(result as *T, result.len()) &*&
        (result as *T) == (v as *T) + idx * cs &*&
        result.len() == (if v.len() - idx * cs <= cs { v.len() - idx * cs } else { cs });
    @*/
    //@ on_unwind_ens false;
    {
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ mul_div_ceil_bound(v.len(), cs, idx);
        //@ close slice_ptr_valid::<T>(base, v.len());
        let start = idx * self.chunk_size;
        // SAFETY: see comments for `Chunks::__iterator_get_unchecked` and `self.v`.
        //
        // Also note that the caller also guarantees that we're never called
        // with the same index again, and that no other methods that will
        // access this subslice are called, so it is valid for the returned
        // slice to be mutable.
        let r = unsafe {
            let len = cmp::min(self.v.len().unchecked_sub(start), self.chunk_size);
            //@ ptr_subrange_valid::<T>(base, v.len(), start, len);
            //@ open slice_ptr_valid::<T>(base + start, len);
            //@ open slice_ptr_valid::<T>(base, v.len());
            //@ ptr_range_split_limits::<T>(base, v.len(), start);
            //@ open_full_borrow(q / 2, 'a, array_fbc::<T>(t, base + start, len));
            //@ open array_fbc::<T>(t, base + start, len)();
            let res = from_raw_parts_mut(self.v.as_mut_ptr().add(start), len);
            //@ close array_fbc::<T>(t, base + start, len)();
            //@ close_full_borrow(array_fbc::<T>(t, base + start, len));
            //@ close slice_ptr_valid::<T>(base, v.len());
            //@ close slice_ptr_valid::<T>(base + start, len);
            res
        };
        //@ array_fbc_to_slice_fb::<T>('a, t, r);
        r
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> DoubleEndedIterator for ChunksMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ChunksMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ChunksMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::ChunksMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        if self.v.is_empty() {
            //@ close <slice::iter::ChunksMut<'a, T>>.own(t, self0);
            //@ close_points_to(self);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        } else {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open mut_slice_valid::<'a, T>(t, v);
            //@ let base = strip_pointer_metadata(v as pointer) as *T;
            //@ open slice_ptr_valid::<T>(base, v.len());
            //@ rem_chunksz_le_len(v.len(), cs);
            //@ close slice_ptr_valid::<T>(base, v.len());
            let remainder = self.v.len() % self.chunk_size;
            let sz = if remainder != 0 { remainder } else { self.chunk_size };
            let len = self.v.len();
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, len - sz);
            //@ ptr_subrange_valid::<T>(base, v.len(), len - sz, sz);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: Similar to `Chunks::next_back`
            let (head, tail) = unsafe { self.v.split_at_mut_unchecked(len - sz) };
            //@ array_fbc_split::<T>('a, t, base, len, len - sz);
            //@ array_fbc_to_slice_fb::<T>('a, t, tail);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, head);
            //@ open slice_ptr_valid::<T>(base + (len - sz), sz);
            self.v = head;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ChunksMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *tail };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ChunksMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ChunksMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open <slice::iter::ChunksMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        //@ open mut_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ let k_sr = begin_lifetime();
        //@ let self_ref = begin_shared_reborrow_init::<slice::iter::ChunksMut<'a, T>>(self, k_sr);
        //@ let k_sh = begin_lifetime();
        //@ open_points_to(self_ref);
        //@ close [1/4]ChunksMut_shared::<'a, T>(self_ref, self0)();
        //@ close scaledp(1/4, ChunksMut_shared::<'a, T>(self_ref, self0))();
        //@ borrow(k_sh, scaledp(1/4, ChunksMut_shared::<'a, T>(self_ref, self0)));
        //@ full_borrow_into_frac(k_sh, scaledp(1/4, ChunksMut_shared::<'a, T>(self_ref, self0)));
        //@ frac_borrow_implies_scaled(k_sh, 1/4, ChunksMut_shared::<'a, T>(self_ref, self0));
        //@ close exists::<slice::iter::ChunksMut<'a, T>>(self0);
        //@ leak exists::<slice::iter::ChunksMut<'a, T>>(self0);
        //@ close slice::iter::ChunksMut_share::<'a, T>()(k_sh, t, self_ref);
        //@ leak slice::iter::ChunksMut_share::<'a, T>()(k_sh, t, self_ref);
        //@ let q_ri = open_frac_borrow(k_sr, ref_initialized_(self_ref), 1/2);
        //@ open [q_ri]ref_initialized_::<slice::iter::ChunksMut<'a, T>>(self_ref)();
        //@ close iter::opt_ref_init::<slice::iter::ChunksMut<'a, T>>(self_ref, true, q_ri/2);
        let len = self.len();
        //@ open iter::opt_ref_init::<slice::iter::ChunksMut<'a, T>>(self_ref, true, q_ri/2);
        //@ open iter::opt_size_hint_post::<slice::iter::ChunksMut<'a, T>>(k_sh, t, self_ref, true, _);
        //@ close [q_ri]ref_initialized_::<slice::iter::ChunksMut<'a, T>>(self_ref)();
        //@ close_frac_borrow(q_ri, ref_initialized_(self_ref));
        //@ open slice::iter::ChunksMut_size_hint_post::<'a, T>()(k_sh, t, self_ref, _);
        //@ assert [_]exists::<slice::iter::ChunksMut<'a, T>>(?s_sh);
        //@ open_frac_borrow(k_sh, ChunksMut_shared::<'a, T>(self_ref, s_sh), 1/2);
        //@ open [?f_sh]ChunksMut_shared::<'a, T>(self_ref, s_sh)();
        //@ close [f_sh]ChunksMut_shared::<'a, T>(self_ref, s_sh)();
        //@ close_frac_borrow(f_sh, ChunksMut_shared::<'a, T>(self_ref, s_sh));
        //@ end_lifetime(k_sh);
        //@ borrow_end(k_sh, scaledp(1/4, ChunksMut_shared::<'a, T>(self_ref, self0)));
        //@ open scaledp(1/4, ChunksMut_shared::<'a, T>(self_ref, self0))();
        //@ open [1/4]ChunksMut_shared::<'a, T>(self_ref, self0)();
        //@ close_points_to(self_ref, 1/2);
        //@ end_shared_reborrow::<slice::iter::ChunksMut<'a, T>>(self, self_ref, k_sr);
        //@ open_points_to(self);
        if n < len {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open slice_ptr_valid::<T>(base, v.len());
            //@ mul_div_ceil_bound(v.len(), cs, len - 1 - n);
            //@ close slice_ptr_valid::<T>(base, v.len());
            let start = (len - 1 - n) * self.chunk_size;
            let end = match start.checked_add(self.chunk_size) {
                Some(res) => cmp::min(self.v.len(), res),
                None => self.v.len(),
            };
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, end);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (temp, _tail) = unsafe { self.v.split_at_mut(end) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), end);
            //@ leak full_borrow('a, array_fbc::<T>(t, base + end, v.len() - end));
            //@ ptr_subrange_valid::<T>(base, end, 0, start);
            //@ ptr_subrange_valid::<T>(base, end, start, end - start);
            //@ open slice_ptr_valid::<T>(base, end);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, nth_back) = unsafe { temp.split_at_mut(start) };
            //@ array_fbc_split::<T>('a, t, base, end, start);
            //@ array_fbc_to_slice_fb::<T>('a, t, nth_back);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, head);
            //@ open slice_ptr_valid::<T>(base + start, end - start);
            self.v = head;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ChunksMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *nth_back };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        } else {
            //@ leak full_borrow('a, array_fbc::<T>(t, base, v.len()));
            //@ open slice_ptr_valid::<T>(base, v.len());
            self.v = &mut [];
            //@ assert (*self).v |-> ?ev;
            //@ make_empty_mut_slice_valid::<'a, T>(t, ev);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ChunksMut<'a, T>>.own(t, self1);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> ExactSizeIterator for ChunksMut<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for ChunksMut<'_, T> {}

#[stable(feature = "fused", since = "1.26.0")]
impl<T> FusedIterator for ChunksMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for ChunksMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for ChunksMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T> Send for ChunksMut<'_, T> where T: Send {}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T> Sync for ChunksMut<'_, T> where T: Sync {}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last
/// up to `chunk_size-1` elements will be omitted but can be retrieved from
/// the [`remainder`] function from the iterator.
///
/// This struct is created by the [`chunks_exact`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.chunks_exact(2);
/// assert_eq!(iter.next(), Some(&['l', 'o'][..]));
/// assert_eq!(iter.next(), Some(&['r', 'e'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`chunks_exact`]: slice::chunks_exact
/// [`remainder`]: ChunksExact::remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "chunks_exact", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunksExact<'a, T: 'a> {
    v: &'a [T],
    rem: &'a [T],
    chunk_size: usize,
}

/*@
pred<'a, T> <slice::iter::ChunksExact<'a, T>>.own(t, s) =
    shared_slice_valid::<'a, T>(t, s.v) &*&
    shared_slice_valid::<'a, T>(t, s.rem) &*&
    0 < s.chunk_size &*& s.v.len() % s.chunk_size == 0;

lem slice::iter::ChunksExact_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& slice::iter::ChunksExact_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& slice::iter::ChunksExact_own::<'a1, T1>(t, slice::iter::ChunksExact::<'a1, T1> { v: v.v as *[T1], rem: v.rem as *[T1], chunk_size: upcast(v.chunk_size) });
{
    open slice::iter::ChunksExact_own::<'a0, T0>(t, v);
    shared_slice_valid_mono::<'a0, 'a1, T0, T1>(t, v.v);
    shared_slice_valid_mono::<'a0, 'a1, T0, T1>(t, v.rem);
    close slice::iter::ChunksExact_own::<'a1, T1>(t, slice::iter::ChunksExact::<'a1, T1> { v: v.v as *[T1], rem: v.rem as *[T1], chunk_size: upcast(v.chunk_size) });
}

lem slice::iter::ChunksExact_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(slice::iter::ChunksExact<'a, T>)) == true &*& slice::iter::ChunksExact_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& slice::iter::ChunksExact_own::<'a, T>(t1, v);
{
    open slice::iter::ChunksExact_own::<'a, T>(t0, v);
    std::slice::is_Send_slice_ref::<'a, T>();
    shared_slice_valid_sync::<'a, T>(t0, t1, v.v);
    std::slice::is_Send_slice_ref::<'a, T>();
    shared_slice_valid_sync::<'a, T>(t0, t1, v.rem);
    close slice::iter::ChunksExact_own::<'a, T>(t1, v);
}
@*/

impl<'a, T> ChunksExact<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], chunk_size: usize) -> Self
    //@ req thread_token(?t) &*& [_](<[T]>.share('a, t, slice));
    //@ ens thread_token(t) &*& <slice::iter::ChunksExact<'a, T>>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        let rem = slice.len() % chunk_size;
        //@ div_rem_nonneg(slice.len(), chunk_size);
        //@ mul_mono_l(0, slice.len() / chunk_size, chunk_size);
        let fst_len = slice.len() - rem;
        //@ div_rem_nonneg_unique(fst_len, chunk_size, slice.len() / chunk_size, 0);
        // SAFETY: 0 <= fst_len <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_unchecked(fst_len) };
        //@ std::slice::slice_ref_valid_inv::<T>(fst);
        //@ close slice_ptr_valid::<T>(strip_pointer_metadata(fst as pointer) as *T, fst.len());
        //@ std::slice::slice_ref_valid_inv::<T>(snd);
        //@ close slice_ptr_valid::<T>(strip_pointer_metadata(snd as pointer) as *T, snd.len());
        //@ close shared_slice_valid::<'a, T>(t, fst);
        //@ close shared_slice_valid::<'a, T>(t, snd);
        let r = Self { v: fst, rem: snd, chunk_size };
        //@ close <slice::iter::ChunksExact<'a, T>>.own(t, r);
        r
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    ///
    /// # Example
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let mut iter = slice.chunks_exact(2);
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// assert_eq!(iter.next(), Some(&['l', 'o'][..]));
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// assert_eq!(iter.next(), Some(&['r', 'e'][..]));
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// assert_eq!(iter.next(), None);
    /// assert_eq!(iter.remainder(), &['m'][..]);
    /// ```
    #[must_use]
    #[stable(feature = "chunks_exact", since = "1.31.0")]
    pub fn remainder(&self) -> &'a [T] {
        self.rem
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> Clone for ChunksExact<'_, T> {
    fn clone(&self) -> Self {
        ChunksExact { v: self.v, rem: self.rem, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> Iterator for ChunksExact<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        self.v.split_at_checked(self.chunk_size).map(|(chunk, rest)| {
            self.v = rest;
            chunk
        })
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            self.v = &self.v[start..];
            self.next()
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a [T]
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*&
        (*self).v |-> ?v &*& (*self).chunk_size |-> ?cs &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        0 < cs &*& v.len() % cs == 0 &*& idx < v.len() / cs;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        (*self).v |-> v &*& (*self).chunk_size |-> cs &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        shared_slice_valid::<'a, T>(t, result) &*&
        (result as *T) == (v as *T) + idx * cs &*& result.len() == cs;
    @*/
    //@ on_unwind_ens false;
    {
        //@ open shared_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ mul_exact_bound(v.len(), cs, idx);
        //@ close slice_ptr_valid::<T>(base, v.len());
        let start = idx * self.chunk_size;
        //@ ptr_subrange_valid::<T>(base, v.len(), start, cs);
        //@ open slice_ptr_valid::<T>(base + start, cs);
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ ptr_range_split_limits::<T>(base, v.len(), start);
        //@ subslice_array_share_elems::<'a, T>(t, v, start, cs);
        // SAFETY: mostly identical to `Chunks::__iterator_get_unchecked`.
        let r = unsafe { from_raw_parts(self.v.as_ptr().add(start), self.chunk_size) };
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ close shared_slice_valid::<'a, T>(t, v);
        //@ close slice_ptr_valid::<T>(base + start, cs);
        //@ close shared_slice_valid::<'a, T>(t, r);
        r
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for ChunksExact<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            let (fst, snd) = self.v.split_at(self.v.len() - self.chunk_size);
            self.v = fst;
            Some(snd)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            let start = (len - 1 - n) * self.chunk_size;
            let end = start + self.chunk_size;
            let nth_back = &self.v[start..end];
            self.v = &self.v[..start];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> ExactSizeIterator for ChunksExact<'_, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for ChunksExact<'_, T> {}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> FusedIterator for ChunksExact<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for ChunksExact<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for ChunksExact<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the beginning of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last up to
/// `chunk_size-1` elements will be omitted but can be retrieved from the
/// [`into_remainder`] function from the iterator.
///
/// This struct is created by the [`chunks_exact_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.chunks_exact_mut(2);
/// ```
///
/// [`chunks_exact_mut`]: slice::chunks_exact_mut
/// [`into_remainder`]: ChunksExactMut::into_remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "chunks_exact", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunksExactMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    rem: &'a mut [T], // The iterator never yields from here, so this can be unique
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

/*@
pred<'a, T> <slice::iter::ChunksExactMut<'a, T>>.own(t, s) =
    mut_slice_valid::<'a, T>(t, s.v) &*&
    full_borrow('a, <[T]>.full_borrow_content(t, s.rem)) &*&
    0 < s.chunk_size &*& s.v.len() % s.chunk_size == 0;

pred_ctor ChunksExactMut_shared<'a, T>(l: *slice::iter::ChunksExactMut<'a, T>, s: slice::iter::ChunksExactMut<'a, T>)(;) =
    (*l).v |-> s.v &*& (*l).rem |-> s.rem &*& (*l).chunk_size |-> s.chunk_size &*& slice::iter::struct_ChunksExactMut_padding::<'a, T>(l);

pred_ctor ChunksExactMut_rest<'a, T>(t: thread_id_t, s: slice::iter::ChunksExactMut<'a, T>)() =
    slice::iter::ChunksExactMut_own::<'a, T>(t, s);

pred<'a, T> <slice::iter::ChunksExactMut<'a, T>>.share(k, t, l) =
    [_]exists::<slice::iter::ChunksExactMut<'a, T>>(?s) &*&
    [_]frac_borrow(k, ChunksExactMut_shared::<'a, T>(l, s)) &*&
    0 < s.chunk_size &*& 0 <= s.v.len() &*& s.v.len() <= usize::MAX;

pred<'a, T> <slice::iter::ChunksExactMut<'a, T>>.size_hint_post(k, t, l, r) =
    [_]exists::<slice::iter::ChunksExactMut<'a, T>>(?s) &*&
    [_]frac_borrow(k, ChunksExactMut_shared::<'a, T>(l, s)) &*&
    0 < s.chunk_size &*&
    r.0 == s.v.len() / s.chunk_size &*&
    r.1 == std::option::Option::Some(r.0);

lem slice::iter::ChunksExactMut_share_mono<'a, T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::ChunksExactMut<'a, T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::ChunksExactMut_share::<'a, T>(k, t, l);
    ens type_interp::<T>() &*& [_]slice::iter::ChunksExactMut_share::<'a, T>(k1, t, l);
{
    open slice::iter::ChunksExactMut_share::<'a, T>()(k, t, l);
    assert [_]exists::<slice::iter::ChunksExactMut<'a, T>>(?s);
    frac_borrow_mono(k, k1, ChunksExactMut_shared::<'a, T>(l, s));
    close slice::iter::ChunksExactMut_share::<'a, T>()(k1, t, l);
    leak slice::iter::ChunksExactMut_share::<'a, T>()(k1, t, l);
}

lem slice::iter::ChunksExactMut_share_full<'a, T>(k: lifetime_t, t: thread_id_t, l: *slice::iter::ChunksExactMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::ChunksExactMut_full_borrow_content::<'a, T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::ChunksExactMut_share::<'a, T>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::ChunksExactMut_full_borrow_content::<'a, T>(t, l));
    open slice::iter::ChunksExactMut_full_borrow_content::<'a, T>(t, l)();
    open slice::iter::ChunksExactMut_own::<'a, T>(t, ?s);
    open mut_slice_valid::<'a, T>(t, s.v);
    let base = strip_pointer_metadata(s.v as pointer) as *T;
    open slice_ptr_valid::<T>(base, s.v.len());
    close slice_ptr_valid::<T>(base, s.v.len());
    close mut_slice_valid::<'a, T>(t, s.v);
    close slice::iter::ChunksExactMut_own::<'a, T>(t, s);
    close ChunksExactMut_shared::<'a, T>(l, s)();
    close ChunksExactMut_rest::<'a, T>(t, s)();
    close sep(ChunksExactMut_shared::<'a, T>(l, s), ChunksExactMut_rest::<'a, T>(t, s))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(ChunksExactMut_shared::<'a, T>(l, s), ChunksExactMut_rest::<'a, T>(t, s)), slice::iter::ChunksExactMut_full_borrow_content::<'a, T>(t, l))() {
        open True();
        open sep(ChunksExactMut_shared::<'a, T>(l, s), ChunksExactMut_rest::<'a, T>(t, s))();
        open ChunksExactMut_shared::<'a, T>(l, s)();
        open ChunksExactMut_rest::<'a, T>(t, s)();
        close slice::iter::ChunksExactMut_full_borrow_content::<'a, T>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, ChunksExactMut_shared::<'a, T>(l, s), ChunksExactMut_rest::<'a, T>(t, s));
    full_borrow_into_frac_m(k, ChunksExactMut_shared::<'a, T>(l, s));
    leak full_borrow(k, ChunksExactMut_rest::<'a, T>(t, s));
    close exists::<slice::iter::ChunksExactMut<'a, T>>(s);
    leak exists::<slice::iter::ChunksExactMut<'a, T>>(s);
    close slice::iter::ChunksExactMut_share::<'a, T>()(k, t, l);
    leak slice::iter::ChunksExactMut_share::<'a, T>()(k, t, l);
}

lem slice::iter::ChunksExactMut_sync<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Sync(typeid(slice::iter::ChunksExactMut<'a, T>)) == true &*& [_]slice::iter::ChunksExactMut_share::<'a, T>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& [_]slice::iter::ChunksExactMut_share::<'a, T>(k, t1, l);
{
    open slice::iter::ChunksExactMut_share::<'a, T>()(k, t0, l);
    close slice::iter::ChunksExactMut_share::<'a, T>()(k, t1, l);
    leak slice::iter::ChunksExactMut_share::<'a, T>()(k, t1, l);
}

lem slice::iter::init_ref_ChunksExactMut<'a, T>(p: *slice::iter::ChunksExactMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::ChunksExactMut_share::<'a, T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::ChunksExactMut_share::<'a, T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::ChunksExactMut_share::<'a, T>()(k, t, x);
    assert [_]exists::<slice::iter::ChunksExactMut<'a, T>>(?s);
    slice::iter::open_ref_init_perm_ChunksExactMut::<'a, T>(p);
    let klong = open_frac_borrow_strong_m(k, ChunksExactMut_shared::<'a, T>(x, s), q);
    open [?f]ChunksExactMut_shared::<'a, T>(x, s)();
    init_ref_readonly(&(*p).v, 1/2);
    init_ref_readonly(&(*p).rem, 1/2);
    init_ref_readonly(&(*p).chunk_size, 1/2);
    slice::iter::init_ref_padding_ChunksExactMut::<'a, T>(p, 1/2);
    {
        pred P() = ref_padding_initialized(p) &*& ref_initialized(&(*p).v) &*& ref_initialized(&(*p).rem) &*& ref_initialized(&(*p).chunk_size);
        close [1 - f/2]P();
        slice::iter::close_ref_initialized_ChunksExactMut::<'a, T>(p);
        open P();
    }
    {
        pred Ctx() =
            ref_padding_end_token(p, x, f/2) &*& [f/2]slice::iter::struct_ChunksExactMut_padding::<'a, T>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
            ref_readonly_end_token(&(*p).v, &(*x).v, f/2) &*& [f/2]((*x).v |-> s.v) &*& [1 - f/2]ref_initialized(&(*p).v) &*&
            ref_readonly_end_token(&(*p).rem, &(*x).rem, f/2) &*& [f/2]((*x).rem |-> s.rem) &*& [1 - f/2]ref_initialized(&(*p).rem) &*&
            ref_readonly_end_token(&(*p).chunk_size, &(*x).chunk_size, f/2) &*& [f/2]((*x).chunk_size |-> s.chunk_size) &*& [1 - f/2]ref_initialized(&(*p).chunk_size);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            scaledp(f/2, sep_(ref_initialized_(p), ChunksExactMut_shared::<'a, T>(p, s))),
            klong,
            f,
            ChunksExactMut_shared::<'a, T>(x, s)
        )() {
            open scaledp(f/2, sep_(ref_initialized_(p), ChunksExactMut_shared::<'a, T>(p, s)))();
            open sep_(ref_initialized_(p), ChunksExactMut_shared::<'a, T>(p, s))();
            open ref_initialized_::<slice::iter::ChunksExactMut<'a, T>>(p)();
            open ChunksExactMut_shared::<'a, T>(p, s)();
            slice::iter::open_ref_initialized_ChunksExactMut::<'a, T>(p);
            open Ctx();
            end_ref_readonly(&(*p).v);
            end_ref_readonly(&(*p).rem);
            end_ref_readonly(&(*p).chunk_size);
            slice::iter::end_ref_padding_ChunksExactMut::<'a, T>(p);
            close [f]ChunksExactMut_shared::<'a, T>(x, s)();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<slice::iter::ChunksExactMut<'a, T>>(p)();
            close [f/2]ChunksExactMut_shared::<'a, T>(p, s)();
            close [f/2]sep_(ref_initialized_(p), ChunksExactMut_shared::<'a, T>(p, s))();
            close scaledp(f/2, sep_(ref_initialized_(p), ChunksExactMut_shared::<'a, T>(p, s)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), ChunksExactMut_shared::<'a, T>(p, s))));
            full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(p), ChunksExactMut_shared::<'a, T>(p, s))));
            frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), ChunksExactMut_shared::<'a, T>(p, s)));
            frac_borrow_split(k, ref_initialized_(p), ChunksExactMut_shared::<'a, T>(p, s));
        }
    }
    close slice::iter::ChunksExactMut_share::<'a, T>()(k, t, p);
    leak slice::iter::ChunksExactMut_share::<'a, T>()(k, t, p);
}

lem slice::iter::ChunksExactMut_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& slice::iter::ChunksExactMut_own::<'a0, T>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& slice::iter::ChunksExactMut_own::<'a1, T>(t, slice::iter::ChunksExactMut::<'a1, T> { v: v.v as *[T], rem: v.rem as *[T], chunk_size: upcast(v.chunk_size) });
{
    open slice::iter::ChunksExactMut_own::<'a0, T>(t, v);
    mut_slice_valid_mono::<'a0, 'a1, T>(t, v.v);
    full_borrow_mono('a0, 'a1, <[T]>.full_borrow_content(t, v.rem));
    close slice::iter::ChunksExactMut_own::<'a1, T>(t, slice::iter::ChunksExactMut::<'a1, T> { v: v.v as *[T], rem: v.rem as *[T], chunk_size: upcast(v.chunk_size) });
}

lem slice::iter::ChunksExactMut_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(slice::iter::ChunksExactMut<'a, T>)) == true &*& slice::iter::ChunksExactMut_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& slice::iter::ChunksExactMut_own::<'a, T>(t1, v);
{
    open slice::iter::ChunksExactMut_own::<'a, T>(t0, v);
    mut_slice_valid_send::<'a, T>(t0, t1, v.v);
    slice_fbc_send::<T>('a, t0, t1, v.rem);
    close slice::iter::ChunksExactMut_own::<'a, T>(t1, v);
}
@*/

impl<'a, T> ChunksExactMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], chunk_size: usize) -> Self
    //@ req thread_token(?t) &*& full_borrow('a, <[T]>.full_borrow_content(t, slice));
    //@ ens thread_token(t) &*& <slice::iter::ChunksExactMut<'a, T>>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ assert lifetime_token(?flft);
        //@ let q = lifetime_token_trade(flft, 1, 'a);
        //@ slice_fbc_len_facts::<T>('a, t, slice);
        //@ lifetime_token_trade_back(q, 'a);
        let rem = slice.len() % chunk_size;
        //@ div_rem_nonneg(slice.len(), chunk_size);
        //@ mul_mono_l(0, slice.len() / chunk_size, chunk_size);
        let fst_len = slice.len() - rem;
        //@ div_rem_nonneg_unique(fst_len, chunk_size, slice.len() / chunk_size, 0);
        //@ let q1 = lifetime_token_trade(flft, 1, 'a);
        // SAFETY: 0 <= fst_len <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_mut_unchecked(fst_len) };
        //@ slice_fb_to_array_fbc::<T>('a, t, fst);
        //@ lifetime_token_trade_back(q1, 'a);
        //@ std::slice::slice_ref_valid_inv::<T>(fst);
        //@ close slice_ptr_valid::<T>(strip_pointer_metadata(fst as pointer) as *T, fst.len());
        //@ close mut_slice_valid::<'a, T>(t, fst);
        let r = Self { v: fst, rem: snd, chunk_size, _marker: PhantomData };
        //@ close <slice::iter::ChunksExactMut<'a, T>>.own(t, r);
        r
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "chunks_exact", since = "1.31.0")]
    pub fn into_remainder(self) -> &'a mut [T] {
        self.rem
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> Iterator for ChunksExactMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ChunksExactMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ChunksExactMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::ChunksExactMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        //@ let q = lifetime_token_trade(flft, 1, 'a);
        //@ open mut_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ array_fbc_to_slice_fb::<T>('a, t, v);
        //@ open slice_ptr_valid::<T>(base, v.len());
        // SAFETY: we have `&mut self`, so are allowed to temporarily materialize a mut slice
        let opt = unsafe { &mut *self.v }.split_at_mut_checked(self.chunk_size);
        let self_v = &mut self.v;
        match opt {
            Some(pair) => {
                let (chunk, rest) = pair;
                //@ close slice_ptr_valid::<T>(base, v.len());
                //@ ptr_subrange_valid::<T>(base, v.len(), 0, cs);
                //@ ptr_subrange_valid::<T>(base, v.len(), cs, v.len() - cs);
                //@ open slice_ptr_valid::<T>(base, v.len());
                //@ open slice_ptr_valid::<T>(base, cs);
                //@ slice_fb_to_array_fbc::<T>('a, t, rest);
                //@ lifetime_token_trade_back(q, 'a);
                //@ close mut_slice_valid::<'a, T>(t, rest);
                //@ mul_sub_mod_zero(v.len(), cs, 1);
                *self_v = rest;
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close <slice::iter::ChunksExactMut<'a, T>>.own(t, self1);
                //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, chunk);
                //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(chunk));
                Some(chunk)
            }
            None => {
                //@ slice_fb_to_array_fbc::<T>('a, t, v);
                //@ lifetime_token_trade_back(q, 'a);
                //@ close slice_ptr_valid::<T>(base, v.len());
                //@ close mut_slice_valid::<'a, T>(t, v);
                //@ close_points_to(self);
                //@ close <slice::iter::ChunksExactMut<'a, T>>.own(t, self0);
                //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
                None
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req [?f](*self).v |-> ?v &*& [f](*self).chunk_size |-> ?cs &*& 0 < cs &*& 0 <= v.len() &*& v.len() <= usize::MAX;
    //@ ens [f](*self).v |-> v &*& [f](*self).chunk_size |-> cs &*& result.0 == v.len() / cs &*& result.1 == std::option::Option::Some(result.0);
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open slice::iter::ChunksExactMut_share::<'a, T>()(k, t, self);
        assert [_]exists::<slice::iter::ChunksExactMut<'a, T>>(?s);
        open_frac_borrow(k, ChunksExactMut_shared::<'a, T>(self, s), q);
        open [?f]ChunksExactMut_shared::<'a, T>(self, s)();
        let result = call();
        close [f]ChunksExactMut_shared::<'a, T>(self, s)();
        close_frac_borrow(f, ChunksExactMut_shared::<'a, T>(self, s));
        close usize_own(t, result.0);
        close usize_own(t, result.0);
        close <std::option::Option<usize>>.own(t, result.1);
        std::close_tuple_2_own::<usize, std::option::Option<usize>>(t, result);
        close slice::iter::ChunksExactMut_size_hint_post::<'a, T>()(k, t, self, result);
        leak slice::iter::ChunksExactMut_size_hint_post::<'a, T>()(k, t, self, result);
    }
    @*/
    {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ChunksExactMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ChunksExactMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::ChunksExactMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        //@ open mut_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            //@ mul_mono_l(0, n, cs);
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ ptr_subrange_valid::<T>(base, v.len(), start, v.len() - start);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: `start < self.v.len()`
            self.v = unsafe { self.v.split_at_mut(start).1 };
            //@ array_fbc_split::<T>('a, t, base, v.len(), start);
            //@ leak full_borrow('a, array_fbc::<T>(t, base, start));
            //@ lifetime_token_trade_back(q, 'a);
            //@ assert (*self).v |-> ?v1;
            //@ close mut_slice_valid::<'a, T>(t, v1);
            //@ mul_sub_mod_zero(v.len(), cs, n);
            //@ close_points_to(self);
            //@ assert *self |-> ?self_mid;
            //@ close <slice::iter::ChunksExactMut<'a, T>>.own(t, self_mid);
            self.next/*@::<'a, T, 'a>@*/()
        } else {
            //@ leak full_borrow('a, array_fbc::<T>(t, base, v.len()));
            //@ open slice_ptr_valid::<T>(base, v.len());
            self.v = &mut [];
            //@ assert (*self).v |-> ?ev;
            //@ make_empty_mut_slice_valid::<'a, T>(t, ev);
            //@ div_rem_nonneg_unique(0, cs, 0, 0);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ChunksExactMut<'a, T>>.own(t, self1);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a mut [T]
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*&
        (*self).v |-> ?v &*& (*self).chunk_size |-> ?cs &*&
        slice_ptr_valid::<T>(strip_pointer_metadata(v as pointer) as *T, v.len()) &*&
        (v as *T) == (strip_pointer_metadata(v as pointer) as *T) &*&
        0 < cs &*& v.len() % cs == 0 &*& idx < v.len() / cs &*&
        full_borrow('a, array_fbc::<T>(t, (strip_pointer_metadata(v as pointer) as *T) + idx * cs, cs));
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        (*self).v |-> v &*& (*self).chunk_size |-> cs &*&
        slice_ptr_valid::<T>(strip_pointer_metadata(v as pointer) as *T, v.len()) &*&
        full_borrow('a, <[T]>.full_borrow_content(t, result)) &*&
        slice_ptr_valid::<T>(result as *T, result.len()) &*&
        (result as *T) == (v as *T) + idx * cs &*& result.len() == cs;
    @*/
    //@ on_unwind_ens false;
    {
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ mul_exact_bound(v.len(), cs, idx);
        //@ close slice_ptr_valid::<T>(base, v.len());
        let start = idx * self.chunk_size;
        //@ ptr_subrange_valid::<T>(base, v.len(), start, cs);
        //@ open slice_ptr_valid::<T>(base + start, cs);
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ ptr_range_split_limits::<T>(base, v.len(), start);
        //@ open_full_borrow(q / 2, 'a, array_fbc::<T>(t, base + start, cs));
        //@ open array_fbc::<T>(t, base + start, cs)();
        // SAFETY: see comments for `Chunks::__iterator_get_unchecked` and `self.v`.
        let r = unsafe { from_raw_parts_mut(self.v.as_mut_ptr().add(start), self.chunk_size) };
        //@ close array_fbc::<T>(t, base + start, cs)();
        //@ close_full_borrow(array_fbc::<T>(t, base + start, cs));
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ close slice_ptr_valid::<T>(base + start, cs);
        //@ array_fbc_to_slice_fb::<T>('a, t, r);
        r
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for ChunksExactMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ChunksExactMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ChunksExactMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::ChunksExactMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        if self.v.len() < self.chunk_size {
            //@ close <slice::iter::ChunksExactMut<'a, T>>.own(t, self0);
            //@ close_points_to(self);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        } else {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open mut_slice_valid::<'a, T>(t, v);
            //@ let base = strip_pointer_metadata(v as pointer) as *T;
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, v.len() - cs);
            //@ ptr_subrange_valid::<T>(base, v.len(), v.len() - cs, cs);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: This subtraction is inbounds because of the check above
            let (head, tail) = unsafe { self.v.split_at_mut(self.v.len() - self.chunk_size) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), v.len() - cs);
            //@ array_fbc_to_slice_fb::<T>('a, t, tail);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, head);
            //@ mul_sub_mod_zero(v.len(), cs, 1);
            //@ open slice_ptr_valid::<T>(base + (v.len() - cs), cs);
            self.v = head;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ChunksExactMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *tail };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ChunksExactMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ChunksExactMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open <slice::iter::ChunksExactMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        //@ open mut_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ let k_sr = begin_lifetime();
        //@ let self_ref = begin_shared_reborrow_init::<slice::iter::ChunksExactMut<'a, T>>(self, k_sr);
        //@ let k_sh = begin_lifetime();
        //@ open_points_to(self_ref);
        //@ close [1/4]ChunksExactMut_shared::<'a, T>(self_ref, self0)();
        //@ close scaledp(1/4, ChunksExactMut_shared::<'a, T>(self_ref, self0))();
        //@ borrow(k_sh, scaledp(1/4, ChunksExactMut_shared::<'a, T>(self_ref, self0)));
        //@ full_borrow_into_frac(k_sh, scaledp(1/4, ChunksExactMut_shared::<'a, T>(self_ref, self0)));
        //@ frac_borrow_implies_scaled(k_sh, 1/4, ChunksExactMut_shared::<'a, T>(self_ref, self0));
        //@ close exists::<slice::iter::ChunksExactMut<'a, T>>(self0);
        //@ leak exists::<slice::iter::ChunksExactMut<'a, T>>(self0);
        //@ close slice::iter::ChunksExactMut_share::<'a, T>()(k_sh, t, self_ref);
        //@ leak slice::iter::ChunksExactMut_share::<'a, T>()(k_sh, t, self_ref);
        //@ let q_ri = open_frac_borrow(k_sr, ref_initialized_(self_ref), 1/2);
        //@ open [q_ri]ref_initialized_::<slice::iter::ChunksExactMut<'a, T>>(self_ref)();
        //@ close iter::opt_ref_init::<slice::iter::ChunksExactMut<'a, T>>(self_ref, true, q_ri/2);
        let len = self.len();
        //@ open iter::opt_ref_init::<slice::iter::ChunksExactMut<'a, T>>(self_ref, true, q_ri/2);
        //@ open iter::opt_size_hint_post::<slice::iter::ChunksExactMut<'a, T>>(k_sh, t, self_ref, true, _);
        //@ close [q_ri]ref_initialized_::<slice::iter::ChunksExactMut<'a, T>>(self_ref)();
        //@ close_frac_borrow(q_ri, ref_initialized_(self_ref));
        //@ open slice::iter::ChunksExactMut_size_hint_post::<'a, T>()(k_sh, t, self_ref, _);
        //@ assert [_]exists::<slice::iter::ChunksExactMut<'a, T>>(?s_sh);
        //@ open_frac_borrow(k_sh, ChunksExactMut_shared::<'a, T>(self_ref, s_sh), 1/2);
        //@ open [?f_sh]ChunksExactMut_shared::<'a, T>(self_ref, s_sh)();
        //@ close [f_sh]ChunksExactMut_shared::<'a, T>(self_ref, s_sh)();
        //@ close_frac_borrow(f_sh, ChunksExactMut_shared::<'a, T>(self_ref, s_sh));
        //@ end_lifetime(k_sh);
        //@ borrow_end(k_sh, scaledp(1/4, ChunksExactMut_shared::<'a, T>(self_ref, self0)));
        //@ open scaledp(1/4, ChunksExactMut_shared::<'a, T>(self_ref, self0))();
        //@ open [1/4]ChunksExactMut_shared::<'a, T>(self_ref, self0)();
        //@ close_points_to(self_ref, 1/2);
        //@ end_shared_reborrow::<slice::iter::ChunksExactMut<'a, T>>(self, self_ref, k_sr);
        //@ open_points_to(self);
        if n < len {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open slice_ptr_valid::<T>(base, v.len());
            //@ mul_exact_bound(v.len(), cs, len - 1 - n);
            //@ close slice_ptr_valid::<T>(base, v.len());
            let start = (len - 1 - n) * self.chunk_size;
            let end = start + self.chunk_size;
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, end);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (temp, _tail) = unsafe { mem::replace(&mut self.v, &mut []).split_at_mut(end) };
            //@ close slice::iter::ChunksExactMut_v::<'a, T>(self, _);
            //@ array_fbc_split::<T>('a, t, base, v.len(), end);
            //@ leak full_borrow('a, array_fbc::<T>(t, base + end, v.len() - end));
            //@ ptr_subrange_valid::<T>(base, end, 0, start);
            //@ ptr_subrange_valid::<T>(base, end, start, end - start);
            //@ open slice_ptr_valid::<T>(base, end);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, nth_back) = unsafe { temp.split_at_mut(start) };
            //@ array_fbc_split::<T>('a, t, base, end, start);
            //@ array_fbc_to_slice_fb::<T>('a, t, nth_back);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, head);
            //@ div_rem_nonneg_unique(start, cs, len - 1 - n, 0);
            //@ open slice_ptr_valid::<T>(base + start, cs);
            self.v = head;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ChunksExactMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *nth_back };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        } else {
            //@ leak full_borrow('a, array_fbc::<T>(t, base, v.len()));
            //@ open slice_ptr_valid::<T>(base, v.len());
            self.v = &mut [];
            //@ assert (*self).v |-> ?ev;
            //@ make_empty_mut_slice_valid::<'a, T>(t, ev);
            //@ div_rem_nonneg_unique(0, cs, 0, 0);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ChunksExactMut<'a, T>>.own(t, self1);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        }
    }
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> ExactSizeIterator for ChunksExactMut<'_, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for ChunksExactMut<'_, T> {}

#[stable(feature = "chunks_exact", since = "1.31.0")]
impl<T> FusedIterator for ChunksExactMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for ChunksExactMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for ChunksExactMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "chunks_exact", since = "1.31.0")]
unsafe impl<T> Send for ChunksExactMut<'_, T> where T: Send {}

#[stable(feature = "chunks_exact", since = "1.31.0")]
unsafe impl<T> Sync for ChunksExactMut<'_, T> where T: Sync {}

/// A windowed iterator over a slice in overlapping chunks (`N` elements at a
/// time), starting at the beginning of the slice
///
/// This struct is created by the [`array_windows`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = [0, 1, 2, 3];
/// let mut iter = slice.array_windows::<2>();
/// assert_eq!(iter.next(), Some(&[0, 1]));
/// assert_eq!(iter.next(), Some(&[1, 2]));
/// assert_eq!(iter.next(), Some(&[2, 3]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`array_windows`]: slice::array_windows
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "array_windows", since = "1.94.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ArrayWindows<'a, T: 'a, const N: usize> {
    v: &'a [T],
}

/*@
pred<'a, T, N> <slice::iter::ArrayWindows<'a, T, N>>.own(t, s) =
    shared_slice_valid::<'a, T>(t, s.v) &*& 0 < int_of_const(typeid(N));

lem slice::iter::ArrayWindows_own_mono<'a0, 'a1, T0, T1, N: ?Sized>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<N>() &*& slice::iter::ArrayWindows_own::<'a0, T0, N>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<N>() &*& slice::iter::ArrayWindows_own::<'a1, T1, N>(t, slice::iter::ArrayWindows::<'a1, T1, N> { v: v.v as *[T1] });
{
    open slice::iter::ArrayWindows_own::<'a0, T0, N>(t, v);
    shared_slice_valid_mono::<'a0, 'a1, T0, T1>(t, v.v);
    close slice::iter::ArrayWindows_own::<'a1, T1, N>(t, slice::iter::ArrayWindows::<'a1, T1, N> { v: v.v as *[T1] });
}

lem slice::iter::ArrayWindows_send<'a, T, N: ?Sized>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<N>() &*& is_Send(typeid(slice::iter::ArrayWindows<'a, T, N>)) == true &*& slice::iter::ArrayWindows_own::<'a, T, N>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<N>() &*& slice::iter::ArrayWindows_own::<'a, T, N>(t1, v);
{
    open slice::iter::ArrayWindows_own::<'a, T, N>(t0, v);
    std::slice::is_Send_slice_ref::<'a, T>();
    shared_slice_valid_sync::<'a, T>(t0, t1, v.v);
    close slice::iter::ArrayWindows_own::<'a, T, N>(t1, v);
}
@*/

impl<'a, T: 'a, const N: usize> ArrayWindows<'a, T, N> {
    #[inline]
    pub(super) const fn new(slice: &'a [T]) -> Self {
        Self { v: slice }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "array_windows", since = "1.94.0")]
impl<T, const N: usize> Clone for ArrayWindows<'_, T, N> {
    fn clone(&self) -> Self {
        Self { v: self.v }
    }
}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<'a, T, const N: usize> Iterator for ArrayWindows<'a, T, N> {
    type Item = &'a [T; N];

    #[inline]
    fn next(&mut self) -> Option<&'a [T; N]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ArrayWindows<'a, T, N>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ArrayWindows<'a, T, N>>.own(t, self1) &*& <std::option::Option<&'a [T; N]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ open <slice::iter::ArrayWindows<'a, T, N>>.own(t, self0);
        //@ let v = self0.v;
        //@ open shared_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        let ret = self.v.first_chunk();
        //@ close slice_ptr_valid::<T>(base, v.len());
        if ret.is_some() {
            //@ ptr_subrange_valid::<T>(base, v.len(), 1, v.len() - 1);
            //@ open slice_ptr_valid::<T>(base, v.len());
            self.v = &self.v[1..];
            //@ assert (*self).v |-> ?v1;
            //@ close shared_slice_valid::<'a, T>(t, v1);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ArrayWindows<'a, T, N>>.own(t, self1);
            //@ assert [_](<[T; N]>.share('a, t, ?r));
            //@ close_ref_own::<'a, [T; N]>(r);
            //@ close <std::option::Option<&'a [T; N]>>.own(t, std::option::Option::Some(r));
        } else {
            //@ close shared_slice_valid::<'a, T>(t, v);
            //@ close_points_to(self);
            //@ close <slice::iter::ArrayWindows<'a, T, N>>.own(t, self0);
            //@ close <std::option::Option<&'a [T; N]>>.own(t, std::option::Option::None);
        }
        ret
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let size = self.v.len().saturating_sub(N - 1);
        (size, Some(size))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a [T; N]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ArrayWindows<'a, T, N>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ArrayWindows<'a, T, N>>.own(t, self1) &*& <std::option::Option<&'a [T; N]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ open <slice::iter::ArrayWindows<'a, T, N>>.own(t, self0);
        //@ let v = self0.v;
        //@ open shared_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        let idx = n.min(self.v.len());
        //@ ptr_subrange_valid::<T>(base, v.len(), idx, v.len() - idx);
        //@ open slice_ptr_valid::<T>(base, v.len());
        self.v = &self.v[idx..];
        //@ assert (*self).v |-> ?v1;
        //@ close shared_slice_valid::<'a, T>(t, v1);
        //@ close_points_to(self);
        //@ assert *self |-> ?self_mid;
        //@ close <slice::iter::ArrayWindows<'a, T, N>>.own(t, self_mid);
        self.next/*@::<'a, T, N, 'a>@*/()
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        self.v.last_chunk()
    }

    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a [T; N]
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*&
        (*self).v |-> ?v &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= v.len() &*&
        idx <= v.len() - int_of_const(typeid(N));
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        (*self).v |-> v &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        [_](<[T; N]>.share('a, t, result)) &*&
        ref_origin(result) == ref_origin(((v as *T) + idx) as *[T; N]);
    @*/
    //@ on_unwind_ens false;
    {
        //@ open shared_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ ptr_range_split_limits::<T>(base, v.len(), idx);
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ subslice_array_share::<'a, T, N>(t, v, idx, (base + idx) as *[T; N]);
        //@ close shared_slice_valid::<'a, T>(t, v);
        //@ produce_type_interp::<[T; N]>();
        //@ let arr_ref = precreate_ref((base + idx) as *[T; N]);
        //@ init_ref_share::<[T; N]>('a, t, arr_ref);
        //@ leak type_interp::<[T; N]>();
        //@ open_frac_borrow('a, ref_initialized_(arr_ref), q/2);
        //@ open [?f_ar]ref_initialized_::<[T; N]>(arr_ref)();
        // SAFETY: since the caller guarantees that `idx` is in bounds,
        // which means that `idx` cannot overflow an `isize`, and the
        // "slice" created by `cast_array` is a subslice of `self.v`
        // thus is guaranteed to be valid for the lifetime `'a` of `self.v`.
        let r = unsafe { &*self.v.as_ptr().add(idx).cast_array() };
        //@ close [f_ar]ref_initialized_::<[T; N]>(arr_ref)();
        //@ close_frac_borrow(f_ar, ref_initialized_(arr_ref));
        r
    }
}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<'a, T, const N: usize> DoubleEndedIterator for ArrayWindows<'a, T, N> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T; N]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ArrayWindows<'a, T, N>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ArrayWindows<'a, T, N>>.own(t, self1) &*& <std::option::Option<&'a [T; N]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ open <slice::iter::ArrayWindows<'a, T, N>>.own(t, self0);
        //@ let v = self0.v;
        //@ open shared_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        let ret = self.v.last_chunk();
        //@ close slice_ptr_valid::<T>(base, v.len());
        if ret.is_some() {
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, v.len() - 1);
            //@ open slice_ptr_valid::<T>(base, v.len());
            self.v = &self.v[..self.v.len() - 1];
            //@ assert (*self).v |-> ?v1;
            //@ close shared_slice_valid::<'a, T>(t, v1);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::ArrayWindows<'a, T, N>>.own(t, self1);
            //@ assert [_](<[T; N]>.share('a, t, ?r));
            //@ close_ref_own::<'a, [T; N]>(r);
            //@ close <std::option::Option<&'a [T; N]>>.own(t, std::option::Option::Some(r));
        } else {
            //@ close shared_slice_valid::<'a, T>(t, v);
            //@ close_points_to(self);
            //@ close <slice::iter::ArrayWindows<'a, T, N>>.own(t, self0);
            //@ close <std::option::Option<&'a [T; N]>>.own(t, std::option::Option::None);
        }
        ret
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<&'a [T; N]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::ArrayWindows<'a, T, N>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::ArrayWindows<'a, T, N>>.own(t, self1) &*& <std::option::Option<&'a [T; N]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ open <slice::iter::ArrayWindows<'a, T, N>>.own(t, self0);
        //@ let v = self0.v;
        //@ open shared_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        let idx = self.v.len().saturating_sub(n);
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ ptr_subrange_valid::<T>(base, v.len(), 0, idx);
        //@ open slice_ptr_valid::<T>(base, v.len());
        self.v = &self.v[..idx];
        //@ assert (*self).v |-> ?v1;
        //@ close shared_slice_valid::<'a, T>(t, v1);
        //@ close_points_to(self);
        //@ assert *self |-> ?self_mid;
        //@ close <slice::iter::ArrayWindows<'a, T, N>>.own(t, self_mid);
        self.next_back/*@::<'a, T, N, 'a>@*/()
    }
}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<T, const N: usize> ExactSizeIterator for ArrayWindows<'_, T, N> {
    fn is_empty(&self) -> bool {
        self.v.len() < N
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T, const N: usize> TrustedLen for ArrayWindows<'_, T, N> {}

#[stable(feature = "array_windows", since = "1.94.0")]
impl<T, const N: usize> FusedIterator for ArrayWindows<'_, T, N> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<T, const N: usize> TrustedRandomAccess for ArrayWindows<'_, T, N> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<T, const N: usize> TrustedRandomAccessNoCoerce for ArrayWindows<'_, T, N> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`rchunks`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.rchunks(2);
/// assert_eq!(iter.next(), Some(&['e', 'm'][..]));
/// assert_eq!(iter.next(), Some(&['o', 'r'][..]));
/// assert_eq!(iter.next(), Some(&['l'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rchunks`]: slice::rchunks
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunks<'a, T: 'a> {
    v: &'a [T],
    chunk_size: usize,
}

/*@
pred<'a, T> <slice::iter::RChunks<'a, T>>.own(t, s) =
    shared_slice_valid::<'a, T>(t, s.v) &*& 0 < s.chunk_size;

lem slice::iter::RChunks_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& slice::iter::RChunks_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& slice::iter::RChunks_own::<'a1, T1>(t, slice::iter::RChunks::<'a1, T1> { v: v.v as *[T1], chunk_size: upcast(v.chunk_size) });
{
    open slice::iter::RChunks_own::<'a0, T0>(t, v);
    shared_slice_valid_mono::<'a0, 'a1, T0, T1>(t, v.v);
    close slice::iter::RChunks_own::<'a1, T1>(t, slice::iter::RChunks::<'a1, T1> { v: v.v as *[T1], chunk_size: upcast(v.chunk_size) });
}

lem slice::iter::RChunks_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(slice::iter::RChunks<'a, T>)) == true &*& slice::iter::RChunks_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& slice::iter::RChunks_own::<'a, T>(t1, v);
{
    open slice::iter::RChunks_own::<'a, T>(t0, v);
    std::slice::is_Send_slice_ref::<'a, T>();
    shared_slice_valid_sync::<'a, T>(t0, t1, v.v);
    close slice::iter::RChunks_own::<'a, T>(t1, v);
}
@*/

impl<'a, T: 'a> RChunks<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size }
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> Clone for RChunks<'_, T> {
    fn clone(&self) -> Self {
        RChunks { v: self.v, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunks<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::RChunks<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::RChunks<'a, T>>.own(t, self1) &*& <std::option::Option<&'a [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ open <slice::iter::RChunks<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        if self.v.is_empty() {
            //@ close <slice::iter::RChunks<'a, T>>.own(t, self0);
            //@ close_points_to(self);
            //@ close <std::option::Option<&'a [T]>>.own(t, std::option::Option::None);
            None
        } else {
            //@ open shared_slice_valid::<'a, T>(t, v);
            //@ let base = strip_pointer_metadata(v as pointer) as *T;
            //@ open slice_ptr_valid::<T>(base, v.len());
            let idx = self.v.len().saturating_sub(self.chunk_size);
            //@ close slice_ptr_valid::<T>(base, v.len());
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, idx);
            //@ ptr_subrange_valid::<T>(base, v.len(), idx, v.len() - idx);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: self.chunk_size() > 0, so 0 <= idx < self.v.len().
            // Thus `idx` is in-bounds for `self.v` and can be used as a valid argument for `split_at_mut_unchecked`.
            let (rest, chunk) = unsafe { self.v.split_at_unchecked(idx) };
            //@ close shared_slice_valid::<'a, T>(t, rest);
            //@ open slice_ptr_valid::<T>(base + idx, v.len() - idx);
            self.v = rest;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunks<'a, T>>.own(t, self1);
            //@ std::slice::close_slice_ref_own::<'a, T>(t, chunk);
            //@ close <std::option::Option<&'a [T]>>.own(t, std::option::Option::Some(chunk));
            Some(chunk)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            let end = self.v.len() - end;
            let rest = &self.v[..end];
            let (rest, chunk) = rest.split_at(end.saturating_sub(self.chunk_size));
            self.v = rest;
            Some(chunk)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(self) -> Option<Self::Item> {
        if self.v.is_empty() {
            None
        } else {
            let rem = self.v.len() % self.chunk_size;
            let end = if rem == 0 { self.chunk_size } else { rem };
            Some(&self.v[0..end])
        }
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a [T]
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*&
        (*self).v |-> ?v &*& (*self).chunk_size |-> ?cs &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        0 < cs &*& 0 < v.len() &*& idx < (v.len() - 1) / cs + 1;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        (*self).v |-> v &*& (*self).chunk_size |-> cs &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        shared_slice_valid::<'a, T>(t, result) &*&
        (result as *T) == (v as *T) + (if v.len() - idx * cs < cs { 0 } else { v.len() - idx * cs - cs }) &*&
        result.len() == (if v.len() - idx * cs < cs { v.len() - idx * cs } else { cs });
    @*/
    //@ on_unwind_ens false;
    {
        //@ open shared_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ mul_div_ceil_bound(v.len(), cs, idx);
        //@ close slice_ptr_valid::<T>(base, v.len());
        let end = self.v.len() - idx * self.chunk_size;
        let start = end.saturating_sub(self.chunk_size);
        //@ ptr_subrange_valid::<T>(base, v.len(), start, end - start);
        //@ open slice_ptr_valid::<T>(base + start, end - start);
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ ptr_range_split_limits::<T>(base, v.len(), start);
        //@ subslice_array_share_elems::<'a, T>(t, v, start, end - start);
        // SAFETY: mostly identical to `Chunks::__iterator_get_unchecked`.
        let r = unsafe { from_raw_parts(self.v.as_ptr().add(start), end - start) };
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ close shared_slice_valid::<'a, T>(t, v);
        //@ close slice_ptr_valid::<T>(base + start, end - start);
        //@ close shared_slice_valid::<'a, T>(t, r);
        r
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunks<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::RChunks<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::RChunks<'a, T>>.own(t, self1) &*& <std::option::Option<&'a [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ open_points_to(self);
        //@ open <slice::iter::RChunks<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        if self.v.is_empty() {
            //@ close <slice::iter::RChunks<'a, T>>.own(t, self0);
            //@ close_points_to(self);
            //@ close <std::option::Option<&'a [T]>>.own(t, std::option::Option::None);
            None
        } else {
            //@ open shared_slice_valid::<'a, T>(t, v);
            //@ let base = strip_pointer_metadata(v as pointer) as *T;
            //@ open slice_ptr_valid::<T>(base, v.len());
            let remainder = self.v.len() % self.chunk_size;
            let chunksz = if remainder != 0 { remainder } else { self.chunk_size };
            //@ rem_chunksz_le_len(v.len(), cs);
            //@ close slice_ptr_valid::<T>(base, v.len());
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, chunksz);
            //@ ptr_subrange_valid::<T>(base, v.len(), chunksz, v.len() - chunksz);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: similar to Chunks::next_back
            let (fst, snd) = unsafe { self.v.split_at_unchecked(chunksz) };
            //@ close shared_slice_valid::<'a, T>(t, snd);
            //@ open slice_ptr_valid::<T>(base, chunksz);
            self.v = snd;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunks<'a, T>>.own(t, self1);
            //@ std::slice::close_slice_ref_own::<'a, T>(t, fst);
            //@ close <std::option::Option<&'a [T]>>.own(t, std::option::Option::Some(fst));
            Some(fst)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            let offset_from_end = (len - 1 - n) * self.chunk_size;
            let end = self.v.len() - offset_from_end;
            let start = end.saturating_sub(self.chunk_size);
            let nth_back = &self.v[start..end];
            self.v = &self.v[end..];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> ExactSizeIterator for RChunks<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunks<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunks<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunks<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunks<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last slice
/// of the iteration will be the remainder.
///
/// This struct is created by the [`rchunks_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.rchunks_mut(2);
/// ```
///
/// [`rchunks_mut`]: slice::rchunks_mut
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunksMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

/*@
pred<'a, T> <slice::iter::RChunksMut<'a, T>>.own(t, s) =
    mut_slice_valid::<'a, T>(t, s.v) &*& 0 < s.chunk_size;

pred_ctor RChunksMut_shared<'a, T>(l: *slice::iter::RChunksMut<'a, T>, s: slice::iter::RChunksMut<'a, T>)(;) =
    (*l).v |-> s.v &*& (*l).chunk_size |-> s.chunk_size &*& slice::iter::struct_RChunksMut_padding::<'a, T>(l);

pred_ctor RChunksMut_rest<'a, T>(t: thread_id_t, s: slice::iter::RChunksMut<'a, T>)() =
    slice::iter::RChunksMut_own::<'a, T>(t, s);

pred<'a, T> <slice::iter::RChunksMut<'a, T>>.share(k, t, l) =
    [_]exists::<slice::iter::RChunksMut<'a, T>>(?s) &*&
    [_]frac_borrow(k, RChunksMut_shared::<'a, T>(l, s)) &*&
    0 < s.chunk_size &*& 0 <= s.v.len() &*& s.v.len() <= usize::MAX;

pred<'a, T> <slice::iter::RChunksMut<'a, T>>.size_hint_post(k, t, l, r) =
    [_]exists::<slice::iter::RChunksMut<'a, T>>(?s) &*&
    [_]frac_borrow(k, RChunksMut_shared::<'a, T>(l, s)) &*&
    0 < s.chunk_size &*&
    r.0 == (if s.v.len() == 0 { 0 } else { (s.v.len() - 1) / s.chunk_size + 1 }) &*&
    r.1 == std::option::Option::Some(r.0);

lem slice::iter::RChunksMut_share_mono<'a, T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::RChunksMut<'a, T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::RChunksMut_share::<'a, T>(k, t, l);
    ens type_interp::<T>() &*& [_]slice::iter::RChunksMut_share::<'a, T>(k1, t, l);
{
    open slice::iter::RChunksMut_share::<'a, T>()(k, t, l);
    assert [_]exists::<slice::iter::RChunksMut<'a, T>>(?s);
    frac_borrow_mono(k, k1, RChunksMut_shared::<'a, T>(l, s));
    close slice::iter::RChunksMut_share::<'a, T>()(k1, t, l);
    leak slice::iter::RChunksMut_share::<'a, T>()(k1, t, l);
}

lem slice::iter::RChunksMut_share_full<'a, T>(k: lifetime_t, t: thread_id_t, l: *slice::iter::RChunksMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::RChunksMut_full_borrow_content::<'a, T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::RChunksMut_share::<'a, T>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::RChunksMut_full_borrow_content::<'a, T>(t, l));
    open slice::iter::RChunksMut_full_borrow_content::<'a, T>(t, l)();
    open slice::iter::RChunksMut_own::<'a, T>(t, ?s);
    open mut_slice_valid::<'a, T>(t, s.v);
    let base = strip_pointer_metadata(s.v as pointer) as *T;
    open slice_ptr_valid::<T>(base, s.v.len());
    close slice_ptr_valid::<T>(base, s.v.len());
    close mut_slice_valid::<'a, T>(t, s.v);
    close slice::iter::RChunksMut_own::<'a, T>(t, s);
    close RChunksMut_shared::<'a, T>(l, s)();
    close RChunksMut_rest::<'a, T>(t, s)();
    close sep(RChunksMut_shared::<'a, T>(l, s), RChunksMut_rest::<'a, T>(t, s))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(RChunksMut_shared::<'a, T>(l, s), RChunksMut_rest::<'a, T>(t, s)), slice::iter::RChunksMut_full_borrow_content::<'a, T>(t, l))() {
        open True();
        open sep(RChunksMut_shared::<'a, T>(l, s), RChunksMut_rest::<'a, T>(t, s))();
        open RChunksMut_shared::<'a, T>(l, s)();
        open RChunksMut_rest::<'a, T>(t, s)();
        close slice::iter::RChunksMut_full_borrow_content::<'a, T>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, RChunksMut_shared::<'a, T>(l, s), RChunksMut_rest::<'a, T>(t, s));
    full_borrow_into_frac_m(k, RChunksMut_shared::<'a, T>(l, s));
    leak full_borrow(k, RChunksMut_rest::<'a, T>(t, s));
    close exists::<slice::iter::RChunksMut<'a, T>>(s);
    leak exists::<slice::iter::RChunksMut<'a, T>>(s);
    close slice::iter::RChunksMut_share::<'a, T>()(k, t, l);
    leak slice::iter::RChunksMut_share::<'a, T>()(k, t, l);
}

lem slice::iter::RChunksMut_sync<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Sync(typeid(slice::iter::RChunksMut<'a, T>)) == true &*& [_]slice::iter::RChunksMut_share::<'a, T>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& [_]slice::iter::RChunksMut_share::<'a, T>(k, t1, l);
{
    open slice::iter::RChunksMut_share::<'a, T>()(k, t0, l);
    close slice::iter::RChunksMut_share::<'a, T>()(k, t1, l);
    leak slice::iter::RChunksMut_share::<'a, T>()(k, t1, l);
}

lem slice::iter::init_ref_RChunksMut<'a, T>(p: *slice::iter::RChunksMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::RChunksMut_share::<'a, T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::RChunksMut_share::<'a, T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::RChunksMut_share::<'a, T>()(k, t, x);
    assert [_]exists::<slice::iter::RChunksMut<'a, T>>(?s);
    slice::iter::open_ref_init_perm_RChunksMut::<'a, T>(p);
    let klong = open_frac_borrow_strong_m(k, RChunksMut_shared::<'a, T>(x, s), q);
    open [?f]RChunksMut_shared::<'a, T>(x, s)();
    init_ref_readonly(&(*p).v, 1/2);
    init_ref_readonly(&(*p).chunk_size, 1/2);
    slice::iter::init_ref_padding_RChunksMut::<'a, T>(p, 1/2);
    {
        pred P() = ref_padding_initialized(p) &*& ref_initialized(&(*p).v) &*& ref_initialized(&(*p).chunk_size);
        close [1 - f/2]P();
        slice::iter::close_ref_initialized_RChunksMut::<'a, T>(p);
        open P();
    }
    {
        pred Ctx() =
            ref_padding_end_token(p, x, f/2) &*& [f/2]slice::iter::struct_RChunksMut_padding::<'a, T>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
            ref_readonly_end_token(&(*p).v, &(*x).v, f/2) &*& [f/2]((*x).v |-> s.v) &*& [1 - f/2]ref_initialized(&(*p).v) &*&
            ref_readonly_end_token(&(*p).chunk_size, &(*x).chunk_size, f/2) &*& [f/2]((*x).chunk_size |-> s.chunk_size) &*& [1 - f/2]ref_initialized(&(*p).chunk_size);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            scaledp(f/2, sep_(ref_initialized_(p), RChunksMut_shared::<'a, T>(p, s))),
            klong,
            f,
            RChunksMut_shared::<'a, T>(x, s)
        )() {
            open scaledp(f/2, sep_(ref_initialized_(p), RChunksMut_shared::<'a, T>(p, s)))();
            open sep_(ref_initialized_(p), RChunksMut_shared::<'a, T>(p, s))();
            open ref_initialized_::<slice::iter::RChunksMut<'a, T>>(p)();
            open RChunksMut_shared::<'a, T>(p, s)();
            slice::iter::open_ref_initialized_RChunksMut::<'a, T>(p);
            open Ctx();
            end_ref_readonly(&(*p).v);
            end_ref_readonly(&(*p).chunk_size);
            slice::iter::end_ref_padding_RChunksMut::<'a, T>(p);
            close [f]RChunksMut_shared::<'a, T>(x, s)();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<slice::iter::RChunksMut<'a, T>>(p)();
            close [f/2]RChunksMut_shared::<'a, T>(p, s)();
            close [f/2]sep_(ref_initialized_(p), RChunksMut_shared::<'a, T>(p, s))();
            close scaledp(f/2, sep_(ref_initialized_(p), RChunksMut_shared::<'a, T>(p, s)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), RChunksMut_shared::<'a, T>(p, s))));
            full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(p), RChunksMut_shared::<'a, T>(p, s))));
            frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), RChunksMut_shared::<'a, T>(p, s)));
            frac_borrow_split(k, ref_initialized_(p), RChunksMut_shared::<'a, T>(p, s));
        }
    }
    close slice::iter::RChunksMut_share::<'a, T>()(k, t, p);
    leak slice::iter::RChunksMut_share::<'a, T>()(k, t, p);
}

lem slice::iter::RChunksMut_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& slice::iter::RChunksMut_own::<'a0, T>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& slice::iter::RChunksMut_own::<'a1, T>(t, slice::iter::RChunksMut::<'a1, T> { v: v.v as *[T], chunk_size: upcast(v.chunk_size) });
{
    open slice::iter::RChunksMut_own::<'a0, T>(t, v);
    mut_slice_valid_mono::<'a0, 'a1, T>(t, v.v);
    close slice::iter::RChunksMut_own::<'a1, T>(t, slice::iter::RChunksMut::<'a1, T> { v: v.v as *[T], chunk_size: upcast(v.chunk_size) });
}

lem slice::iter::RChunksMut_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(slice::iter::RChunksMut<'a, T>)) == true &*& slice::iter::RChunksMut_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& slice::iter::RChunksMut_own::<'a, T>(t1, v);
{
    open slice::iter::RChunksMut_own::<'a, T>(t0, v);
    mut_slice_valid_send::<'a, T>(t0, t1, v.v);
    close slice::iter::RChunksMut_own::<'a, T>(t1, v);
}
@*/

impl<'a, T: 'a> RChunksMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], size: usize) -> Self {
        Self { v: slice, chunk_size: size, _marker: PhantomData }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunksMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::RChunksMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::RChunksMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::RChunksMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        if self.v.is_empty() {
            //@ close <slice::iter::RChunksMut<'a, T>>.own(t, self0);
            //@ close_points_to(self);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        } else {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open mut_slice_valid::<'a, T>(t, v);
            //@ let base = strip_pointer_metadata(v as pointer) as *T;
            //@ open slice_ptr_valid::<T>(base, v.len());
            let idx = self.v.len().saturating_sub(self.chunk_size);
            //@ close slice_ptr_valid::<T>(base, v.len());
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, idx);
            //@ ptr_subrange_valid::<T>(base, v.len(), idx, v.len() - idx);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: self.chunk_size() > 0, so 0 <= idx < self.v.len().
            // Thus `idx` is in-bounds for `self.v` and can be used as a valid argument for `split_at_mut_unchecked`.
            let (rest, chunk) = unsafe { self.v.split_at_mut_unchecked(idx) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), idx);
            //@ array_fbc_to_slice_fb::<T>('a, t, chunk);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, rest);
            //@ open slice_ptr_valid::<T>(base + idx, v.len() - idx);
            self.v = rest;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunksMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *chunk };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req [?f](*self).v |-> ?v &*& [f](*self).chunk_size |-> ?cs &*& 0 < cs &*& 0 <= v.len() &*& v.len() <= usize::MAX;
    //@ ens [f](*self).v |-> v &*& [f](*self).chunk_size |-> cs &*& result.0 == (if v.len() == 0 { 0 } else { (v.len() - 1) / cs + 1 }) &*& result.1 == std::option::Option::Some(result.0);
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open slice::iter::RChunksMut_share::<'a, T>()(k, t, self);
        assert [_]exists::<slice::iter::RChunksMut<'a, T>>(?s);
        open_frac_borrow(k, RChunksMut_shared::<'a, T>(self, s), q);
        open [?f]RChunksMut_shared::<'a, T>(self, s)();
        let result = call();
        close [f]RChunksMut_shared::<'a, T>(self, s)();
        close_frac_borrow(f, RChunksMut_shared::<'a, T>(self, s));
        close usize_own(t, result.0);
        close usize_own(t, result.0);
        close <std::option::Option<usize>>.own(t, result.1);
        std::close_tuple_2_own::<usize, std::option::Option<usize>>(t, result);
        close slice::iter::RChunksMut_size_hint_post::<'a, T>()(k, t, self, result);
        leak slice::iter::RChunksMut_size_hint_post::<'a, T>()(k, t, self, result);
    }
    @*/
    {
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::RChunksMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::RChunksMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::RChunksMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        //@ open mut_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            //@ mul_mono_l(0, n, cs);
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ let end2 = v.len() - end;
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, end2);
            //@ open slice_ptr_valid::<T>(base, v.len());
            let end = self.v.len() - end;
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (rest, _) = unsafe { self.v.split_at_mut(end) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), end2);
            //@ leak full_borrow('a, array_fbc::<T>(t, base + end2, v.len() - end2));
            //@ open slice_ptr_valid::<T>(base, end2);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (rest, chunk) = unsafe { rest.split_at_mut(end.saturating_sub(self.chunk_size)) };
            self.v = rest;
            //@ assert (*self).v |-> ?rest2;
            //@ let idx = rest2.len();
            //@ close slice_ptr_valid::<T>(base, end2);
            //@ ptr_subrange_valid::<T>(base, end2, 0, idx);
            //@ open slice_ptr_valid::<T>(base, end2);
            //@ array_fbc_split::<T>('a, t, base, end2, idx);
            //@ array_fbc_to_slice_fb::<T>('a, t, chunk);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, rest2);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunksMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *chunk };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        } else {
            //@ leak full_borrow('a, array_fbc::<T>(t, base, v.len()));
            //@ open slice_ptr_valid::<T>(base, v.len());
            self.v = &mut [];
            //@ assert (*self).v |-> ?ev;
            //@ make_empty_mut_slice_valid::<'a, T>(t, ev);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunksMut<'a, T>>.own(t, self1);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        }
    }

    #[inline]
    fn last(self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& <slice::iter::RChunksMut<'a, T>>.own(t, self);
    //@ ens thread_token(t) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open <slice::iter::RChunksMut<'a, T>>.own(t, self);
        //@ let v = self.v;
        //@ let cs = self.chunk_size;
        //@ open mut_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        if self.v.is_empty() {
            //@ leak full_borrow('a, array_fbc::<T>(t, base, v.len()));
            //@ open slice_ptr_valid::<T>(base, v.len());
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        } else {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open slice_ptr_valid::<T>(base, v.len());
            let rem = self.v.len() % self.chunk_size;
            let end = if rem == 0 { self.chunk_size } else { rem };
            //@ rem_chunksz_le_len(v.len(), cs);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *self.v.get_unchecked_mut(0..end) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), end);
            //@ leak full_borrow('a, array_fbc::<T>(t, base + end, v.len() - end));
            //@ array_fbc_to_slice_fb::<T>('a, t, r);
            //@ lifetime_token_trade_back(q, 'a);
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        }
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a mut [T]
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*&
        (*self).v |-> ?v &*& (*self).chunk_size |-> ?cs &*&
        slice_ptr_valid::<T>(strip_pointer_metadata(v as pointer) as *T, v.len()) &*&
        (v as *T) == (strip_pointer_metadata(v as pointer) as *T) &*&
        0 < cs &*& 0 < v.len() &*& idx < (v.len() - 1) / cs + 1 &*&
        full_borrow('a, array_fbc::<T>(t,
            (strip_pointer_metadata(v as pointer) as *T) + (if v.len() - idx * cs < cs { 0 } else { v.len() - idx * cs - cs }),
            if v.len() - idx * cs < cs { v.len() - idx * cs } else { cs }));
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        (*self).v |-> v &*& (*self).chunk_size |-> cs &*&
        slice_ptr_valid::<T>(strip_pointer_metadata(v as pointer) as *T, v.len()) &*&
        full_borrow('a, <[T]>.full_borrow_content(t, result)) &*&
        slice_ptr_valid::<T>(result as *T, result.len()) &*&
        (result as *T) == (v as *T) + (if v.len() - idx * cs < cs { 0 } else { v.len() - idx * cs - cs }) &*&
        result.len() == (if v.len() - idx * cs < cs { v.len() - idx * cs } else { cs });
    @*/
    //@ on_unwind_ens false;
    {
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ mul_div_ceil_bound(v.len(), cs, idx);
        //@ close slice_ptr_valid::<T>(base, v.len());
        let end = self.v.len() - idx * self.chunk_size;
        let start = end.saturating_sub(self.chunk_size);
        //@ ptr_subrange_valid::<T>(base, v.len(), start, end - start);
        //@ open slice_ptr_valid::<T>(base + start, end - start);
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ ptr_range_split_limits::<T>(base, v.len(), start);
        //@ open_full_borrow(q / 2, 'a, array_fbc::<T>(t, base + start, end - start));
        //@ open array_fbc::<T>(t, base + start, end - start)();
        // SAFETY: see comments for `RChunks::__iterator_get_unchecked` and
        // `ChunksMut::__iterator_get_unchecked`, `self.v`.
        let r = unsafe { from_raw_parts_mut(self.v.as_mut_ptr().add(start), end - start) };
        //@ close array_fbc::<T>(t, base + start, end - start)();
        //@ close_full_borrow(array_fbc::<T>(t, base + start, end - start));
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ close slice_ptr_valid::<T>(base + start, end - start);
        //@ array_fbc_to_slice_fb::<T>('a, t, r);
        r
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunksMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::RChunksMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::RChunksMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::RChunksMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        if self.v.is_empty() {
            //@ close <slice::iter::RChunksMut<'a, T>>.own(t, self0);
            //@ close_points_to(self);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        } else {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open mut_slice_valid::<'a, T>(t, v);
            //@ let base = strip_pointer_metadata(v as pointer) as *T;
            //@ open slice_ptr_valid::<T>(base, v.len());
            let remainder = self.v.len() % self.chunk_size;
            let sz = if remainder != 0 { remainder } else { self.chunk_size };
            //@ rem_chunksz_le_len(v.len(), cs);
            //@ close slice_ptr_valid::<T>(base, v.len());
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, sz);
            //@ ptr_subrange_valid::<T>(base, v.len(), sz, v.len() - sz);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: Similar to `Chunks::next_back`
            let (head, tail) = unsafe { self.v.split_at_mut_unchecked(sz) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), sz);
            //@ array_fbc_to_slice_fb::<T>('a, t, head);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, tail);
            //@ open slice_ptr_valid::<T>(base, sz);
            self.v = tail;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunksMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *head };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::RChunksMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::RChunksMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open <slice::iter::RChunksMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        //@ open mut_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ let k_sr = begin_lifetime();
        //@ let self_ref = begin_shared_reborrow_init::<slice::iter::RChunksMut<'a, T>>(self, k_sr);
        //@ let k_sh = begin_lifetime();
        //@ open_points_to(self_ref);
        //@ close [1/4]RChunksMut_shared::<'a, T>(self_ref, self0)();
        //@ close scaledp(1/4, RChunksMut_shared::<'a, T>(self_ref, self0))();
        //@ borrow(k_sh, scaledp(1/4, RChunksMut_shared::<'a, T>(self_ref, self0)));
        //@ full_borrow_into_frac(k_sh, scaledp(1/4, RChunksMut_shared::<'a, T>(self_ref, self0)));
        //@ frac_borrow_implies_scaled(k_sh, 1/4, RChunksMut_shared::<'a, T>(self_ref, self0));
        //@ close exists::<slice::iter::RChunksMut<'a, T>>(self0);
        //@ leak exists::<slice::iter::RChunksMut<'a, T>>(self0);
        //@ close slice::iter::RChunksMut_share::<'a, T>()(k_sh, t, self_ref);
        //@ leak slice::iter::RChunksMut_share::<'a, T>()(k_sh, t, self_ref);
        //@ let q_ri = open_frac_borrow(k_sr, ref_initialized_(self_ref), 1/2);
        //@ open [q_ri]ref_initialized_::<slice::iter::RChunksMut<'a, T>>(self_ref)();
        //@ close iter::opt_ref_init::<slice::iter::RChunksMut<'a, T>>(self_ref, true, q_ri/2);
        let len = self.len();
        //@ open iter::opt_ref_init::<slice::iter::RChunksMut<'a, T>>(self_ref, true, q_ri/2);
        //@ open iter::opt_size_hint_post::<slice::iter::RChunksMut<'a, T>>(k_sh, t, self_ref, true, _);
        //@ close [q_ri]ref_initialized_::<slice::iter::RChunksMut<'a, T>>(self_ref)();
        //@ close_frac_borrow(q_ri, ref_initialized_(self_ref));
        //@ open slice::iter::RChunksMut_size_hint_post::<'a, T>()(k_sh, t, self_ref, _);
        //@ assert [_]exists::<slice::iter::RChunksMut<'a, T>>(?s_sh);
        //@ open_frac_borrow(k_sh, RChunksMut_shared::<'a, T>(self_ref, s_sh), 1/2);
        //@ open [?f_sh]RChunksMut_shared::<'a, T>(self_ref, s_sh)();
        //@ close [f_sh]RChunksMut_shared::<'a, T>(self_ref, s_sh)();
        //@ close_frac_borrow(f_sh, RChunksMut_shared::<'a, T>(self_ref, s_sh));
        //@ end_lifetime(k_sh);
        //@ borrow_end(k_sh, scaledp(1/4, RChunksMut_shared::<'a, T>(self_ref, self0)));
        //@ open scaledp(1/4, RChunksMut_shared::<'a, T>(self_ref, self0))();
        //@ open [1/4]RChunksMut_shared::<'a, T>(self_ref, self0)();
        //@ close_points_to(self_ref, 1/2);
        //@ end_shared_reborrow::<slice::iter::RChunksMut<'a, T>>(self, self_ref, k_sr);
        //@ open_points_to(self);
        if n < len {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open slice_ptr_valid::<T>(base, v.len());
            //@ mul_div_ceil_bound(v.len(), cs, len - 1 - n);
            // can't underflow because `n < len`
            let offset_from_end = (len - 1 - n) * self.chunk_size;
            let end = self.v.len() - offset_from_end;
            let start = end.saturating_sub(self.chunk_size);
            //@ close slice_ptr_valid::<T>(base, v.len());
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, end);
            //@ ptr_subrange_valid::<T>(base, v.len(), end, v.len() - end);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (tmp, tail) = unsafe { self.v.split_at_mut(end) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), end);
            //@ ptr_subrange_valid::<T>(base, end, start, end - start);
            //@ open slice_ptr_valid::<T>(base, end);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (_, nth_back) = unsafe { tmp.split_at_mut(start) };
            //@ array_fbc_split::<T>('a, t, base, end, start);
            //@ leak full_borrow('a, array_fbc::<T>(t, base, start));
            //@ array_fbc_to_slice_fb::<T>('a, t, nth_back);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, tail);
            //@ open slice_ptr_valid::<T>(base + start, end - start);
            self.v = tail;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunksMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *nth_back };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        } else {
            //@ leak full_borrow('a, array_fbc::<T>(t, base, v.len()));
            //@ open slice_ptr_valid::<T>(base, v.len());
            self.v = &mut [];
            //@ assert (*self).v |-> ?ev;
            //@ make_empty_mut_slice_valid::<'a, T>(t, ev);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunksMut<'a, T>>.own(t, self1);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> ExactSizeIterator for RChunksMut<'_, T> {}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunksMut<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunksMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunksMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunksMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Send for RChunksMut<'_, T> where T: Send {}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Sync for RChunksMut<'_, T> where T: Sync {}

/// An iterator over a slice in (non-overlapping) chunks (`chunk_size` elements at a
/// time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last
/// up to `chunk_size-1` elements will be omitted but can be retrieved from
/// the [`remainder`] function from the iterator.
///
/// This struct is created by the [`rchunks_exact`] method on [slices].
///
/// # Example
///
/// ```
/// let slice = ['l', 'o', 'r', 'e', 'm'];
/// let mut iter = slice.rchunks_exact(2);
/// assert_eq!(iter.next(), Some(&['e', 'm'][..]));
/// assert_eq!(iter.next(), Some(&['o', 'r'][..]));
/// assert_eq!(iter.next(), None);
/// ```
///
/// [`rchunks_exact`]: slice::rchunks_exact
/// [`remainder`]: RChunksExact::remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunksExact<'a, T: 'a> {
    v: &'a [T],
    rem: &'a [T],
    chunk_size: usize,
}

/*@
pred<'a, T> <slice::iter::RChunksExact<'a, T>>.own(t, s) =
    shared_slice_valid::<'a, T>(t, s.v) &*&
    shared_slice_valid::<'a, T>(t, s.rem) &*&
    0 < s.chunk_size &*& s.v.len() % s.chunk_size == 0;

lem slice::iter::RChunksExact_own_mono<'a0, 'a1, T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& slice::iter::RChunksExact_own::<'a0, T0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& slice::iter::RChunksExact_own::<'a1, T1>(t, slice::iter::RChunksExact::<'a1, T1> { v: v.v as *[T1], rem: v.rem as *[T1], chunk_size: upcast(v.chunk_size) });
{
    open slice::iter::RChunksExact_own::<'a0, T0>(t, v);
    shared_slice_valid_mono::<'a0, 'a1, T0, T1>(t, v.v);
    shared_slice_valid_mono::<'a0, 'a1, T0, T1>(t, v.rem);
    close slice::iter::RChunksExact_own::<'a1, T1>(t, slice::iter::RChunksExact::<'a1, T1> { v: v.v as *[T1], rem: v.rem as *[T1], chunk_size: upcast(v.chunk_size) });
}

lem slice::iter::RChunksExact_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(slice::iter::RChunksExact<'a, T>)) == true &*& slice::iter::RChunksExact_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& slice::iter::RChunksExact_own::<'a, T>(t1, v);
{
    open slice::iter::RChunksExact_own::<'a, T>(t0, v);
    std::slice::is_Send_slice_ref::<'a, T>();
    shared_slice_valid_sync::<'a, T>(t0, t1, v.v);
    std::slice::is_Send_slice_ref::<'a, T>();
    shared_slice_valid_sync::<'a, T>(t0, t1, v.rem);
    close slice::iter::RChunksExact_own::<'a, T>(t1, v);
}
@*/

impl<'a, T> RChunksExact<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a [T], chunk_size: usize) -> Self
    //@ req thread_token(?t) &*& [_](<[T]>.share('a, t, slice));
    //@ ens thread_token(t) &*& <slice::iter::RChunksExact<'a, T>>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        let rem = slice.len() % chunk_size;
        //@ div_rem_nonneg(slice.len(), chunk_size);
        //@ mul_mono_l(0, slice.len() / chunk_size, chunk_size);
        //@ div_rem_nonneg_unique(slice.len() - rem, chunk_size, slice.len() / chunk_size, 0);
        // SAFETY: 0 <= rem <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_unchecked(rem) };
        //@ std::slice::slice_ref_valid_inv::<T>(fst);
        //@ close slice_ptr_valid::<T>(strip_pointer_metadata(fst as pointer) as *T, fst.len());
        //@ std::slice::slice_ref_valid_inv::<T>(snd);
        //@ close slice_ptr_valid::<T>(strip_pointer_metadata(snd as pointer) as *T, snd.len());
        //@ close shared_slice_valid::<'a, T>(t, snd);
        //@ close shared_slice_valid::<'a, T>(t, fst);
        let r = Self { v: snd, rem: fst, chunk_size };
        //@ close <slice::iter::RChunksExact<'a, T>>.own(t, r);
        r
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    ///
    /// # Example
    ///
    /// ```
    /// let slice = ['l', 'o', 'r', 'e', 'm'];
    /// let mut iter = slice.rchunks_exact(2);
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// assert_eq!(iter.next(), Some(&['e', 'm'][..]));
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// assert_eq!(iter.next(), Some(&['o', 'r'][..]));
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// assert_eq!(iter.next(), None);
    /// assert_eq!(iter.remainder(), &['l'][..]);
    /// ```
    #[must_use]
    #[stable(feature = "rchunks", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    pub const fn remainder(&self) -> &'a [T] {
        self.rem
    }
}

// FIXME(#26925) Remove in favor of `#[derive(Clone)]`
#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Clone for RChunksExact<'a, T> {
    fn clone(&self) -> RChunksExact<'a, T> {
        RChunksExact { v: self.v, rem: self.rem, chunk_size: self.chunk_size }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunksExact<'a, T> {
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<&'a [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            let (fst, snd) = self.v.split_at(self.v.len() - self.chunk_size);
            self.v = fst;
            Some(snd)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<Self::Item> {
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            self.v = &self.v[..self.v.len() - end];
            self.next()
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a [T]
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*&
        (*self).v |-> ?v &*& (*self).chunk_size |-> ?cs &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        0 < cs &*& v.len() % cs == 0 &*& idx < v.len() / cs;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        (*self).v |-> v &*& (*self).chunk_size |-> cs &*&
        shared_slice_valid::<'a, T>(t, v) &*&
        shared_slice_valid::<'a, T>(t, result) &*&
        (result as *T) == (v as *T) + (v.len() - idx * cs - cs) &*& result.len() == cs;
    @*/
    //@ on_unwind_ens false;
    {
        //@ open shared_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ mul_exact_bound(v.len(), cs, idx);
        //@ close slice_ptr_valid::<T>(base, v.len());
        let end = self.v.len() - idx * self.chunk_size;
        let start = end - self.chunk_size;
        //@ ptr_subrange_valid::<T>(base, v.len(), start, cs);
        //@ open slice_ptr_valid::<T>(base + start, cs);
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ ptr_range_split_limits::<T>(base, v.len(), start);
        //@ subslice_array_share_elems::<'a, T>(t, v, start, cs);
        // SAFETY: mostly identical to `Chunks::__iterator_get_unchecked`.
        let r = unsafe { from_raw_parts(self.v.as_ptr().add(start), self.chunk_size) };
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ close shared_slice_valid::<'a, T>(t, v);
        //@ close slice_ptr_valid::<T>(base + start, cs);
        //@ close shared_slice_valid::<'a, T>(t, r);
        r
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunksExact<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a [T]> {
        if self.v.len() < self.chunk_size {
            None
        } else {
            let (fst, snd) = self.v.split_at(self.chunk_size);
            self.v = snd;
            Some(fst)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
        let len = self.len();
        if n < len {
            // now that we know that `n` corresponds to a chunk,
            // none of these operations can underflow/overflow
            let offset = (len - n) * self.chunk_size;
            let start = self.v.len() - offset;
            let end = start + self.chunk_size;
            let nth_back = &self.v[start..end];
            self.v = &self.v[end..];
            Some(nth_back)
        } else {
            self.v = &self.v[..0]; // cheaper than &[]
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> ExactSizeIterator for RChunksExact<'a, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunksExact<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunksExact<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunksExact<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunksExact<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over a slice in (non-overlapping) mutable chunks (`chunk_size`
/// elements at a time), starting at the end of the slice.
///
/// When the slice len is not evenly divided by the chunk size, the last up to
/// `chunk_size-1` elements will be omitted but can be retrieved from the
/// [`into_remainder`] function from the iterator.
///
/// This struct is created by the [`rchunks_exact_mut`] method on [slices].
///
/// # Example
///
/// ```
/// let mut slice = ['l', 'o', 'r', 'e', 'm'];
/// let iter = slice.rchunks_exact_mut(2);
/// ```
///
/// [`rchunks_exact_mut`]: slice::rchunks_exact_mut
/// [`into_remainder`]: RChunksExactMut::into_remainder
/// [slices]: slice
#[derive(Debug)]
#[stable(feature = "rchunks", since = "1.31.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct RChunksExactMut<'a, T: 'a> {
    /// # Safety
    /// This slice pointer must point at a valid region of `T` with at least length `v.len()`. Normally,
    /// those requirements would mean that we could instead use a `&mut [T]` here, but we cannot
    /// because `__iterator_get_unchecked` needs to return `&mut [T]`, which guarantees certain aliasing
    /// properties that we cannot uphold if we hold on to the full original `&mut [T]`. Wrapping a raw
    /// slice instead lets us hand out non-overlapping `&mut [T]` subslices of the slice we wrap.
    v: *mut [T],
    rem: &'a mut [T],
    chunk_size: usize,
}

/*@
pred<'a, T> <slice::iter::RChunksExactMut<'a, T>>.own(t, s) =
    mut_slice_valid::<'a, T>(t, s.v) &*&
    full_borrow('a, <[T]>.full_borrow_content(t, s.rem)) &*&
    0 < s.chunk_size &*& s.v.len() % s.chunk_size == 0;

pred_ctor RChunksExactMut_shared<'a, T>(l: *slice::iter::RChunksExactMut<'a, T>, s: slice::iter::RChunksExactMut<'a, T>)(;) =
    (*l).v |-> s.v &*& (*l).rem |-> s.rem &*& (*l).chunk_size |-> s.chunk_size &*& slice::iter::struct_RChunksExactMut_padding::<'a, T>(l);

pred_ctor RChunksExactMut_rest<'a, T>(t: thread_id_t, s: slice::iter::RChunksExactMut<'a, T>)() =
    slice::iter::RChunksExactMut_own::<'a, T>(t, s);

pred<'a, T> <slice::iter::RChunksExactMut<'a, T>>.share(k, t, l) =
    [_]exists::<slice::iter::RChunksExactMut<'a, T>>(?s) &*&
    [_]frac_borrow(k, RChunksExactMut_shared::<'a, T>(l, s)) &*&
    0 < s.chunk_size &*& 0 <= s.v.len() &*& s.v.len() <= usize::MAX;

pred<'a, T> <slice::iter::RChunksExactMut<'a, T>>.size_hint_post(k, t, l, r) =
    [_]exists::<slice::iter::RChunksExactMut<'a, T>>(?s) &*&
    [_]frac_borrow(k, RChunksExactMut_shared::<'a, T>(l, s)) &*&
    0 < s.chunk_size &*&
    r.0 == s.v.len() / s.chunk_size &*&
    r.1 == std::option::Option::Some(r.0);

lem slice::iter::RChunksExactMut_share_mono<'a, T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *slice::iter::RChunksExactMut<'a, T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]slice::iter::RChunksExactMut_share::<'a, T>(k, t, l);
    ens type_interp::<T>() &*& [_]slice::iter::RChunksExactMut_share::<'a, T>(k1, t, l);
{
    open slice::iter::RChunksExactMut_share::<'a, T>()(k, t, l);
    assert [_]exists::<slice::iter::RChunksExactMut<'a, T>>(?s);
    frac_borrow_mono(k, k1, RChunksExactMut_shared::<'a, T>(l, s));
    close slice::iter::RChunksExactMut_share::<'a, T>()(k1, t, l);
    leak slice::iter::RChunksExactMut_share::<'a, T>()(k1, t, l);
}

lem slice::iter::RChunksExactMut_share_full<'a, T>(k: lifetime_t, t: thread_id_t, l: *slice::iter::RChunksExactMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, slice::iter::RChunksExactMut_full_borrow_content::<'a, T>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_]slice::iter::RChunksExactMut_share::<'a, T>(k, t, l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, slice::iter::RChunksExactMut_full_borrow_content::<'a, T>(t, l));
    open slice::iter::RChunksExactMut_full_borrow_content::<'a, T>(t, l)();
    open slice::iter::RChunksExactMut_own::<'a, T>(t, ?s);
    open mut_slice_valid::<'a, T>(t, s.v);
    let base = strip_pointer_metadata(s.v as pointer) as *T;
    open slice_ptr_valid::<T>(base, s.v.len());
    close slice_ptr_valid::<T>(base, s.v.len());
    close mut_slice_valid::<'a, T>(t, s.v);
    close slice::iter::RChunksExactMut_own::<'a, T>(t, s);
    close RChunksExactMut_shared::<'a, T>(l, s)();
    close RChunksExactMut_rest::<'a, T>(t, s)();
    close sep(RChunksExactMut_shared::<'a, T>(l, s), RChunksExactMut_rest::<'a, T>(t, s))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(RChunksExactMut_shared::<'a, T>(l, s), RChunksExactMut_rest::<'a, T>(t, s)), slice::iter::RChunksExactMut_full_borrow_content::<'a, T>(t, l))() {
        open True();
        open sep(RChunksExactMut_shared::<'a, T>(l, s), RChunksExactMut_rest::<'a, T>(t, s))();
        open RChunksExactMut_shared::<'a, T>(l, s)();
        open RChunksExactMut_rest::<'a, T>(t, s)();
        close slice::iter::RChunksExactMut_full_borrow_content::<'a, T>(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, RChunksExactMut_shared::<'a, T>(l, s), RChunksExactMut_rest::<'a, T>(t, s));
    full_borrow_into_frac_m(k, RChunksExactMut_shared::<'a, T>(l, s));
    leak full_borrow(k, RChunksExactMut_rest::<'a, T>(t, s));
    close exists::<slice::iter::RChunksExactMut<'a, T>>(s);
    leak exists::<slice::iter::RChunksExactMut<'a, T>>(s);
    close slice::iter::RChunksExactMut_share::<'a, T>()(k, t, l);
    leak slice::iter::RChunksExactMut_share::<'a, T>()(k, t, l);
}

lem slice::iter::RChunksExactMut_sync<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Sync(typeid(slice::iter::RChunksExactMut<'a, T>)) == true &*& [_]slice::iter::RChunksExactMut_share::<'a, T>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& [_]slice::iter::RChunksExactMut_share::<'a, T>(k, t1, l);
{
    open slice::iter::RChunksExactMut_share::<'a, T>()(k, t0, l);
    close slice::iter::RChunksExactMut_share::<'a, T>()(k, t1, l);
    leak slice::iter::RChunksExactMut_share::<'a, T>()(k, t1, l);
}

lem slice::iter::init_ref_RChunksExactMut<'a, T>(p: *slice::iter::RChunksExactMut<'a, T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]slice::iter::RChunksExactMut_share::<'a, T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]slice::iter::RChunksExactMut_share::<'a, T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open slice::iter::RChunksExactMut_share::<'a, T>()(k, t, x);
    assert [_]exists::<slice::iter::RChunksExactMut<'a, T>>(?s);
    slice::iter::open_ref_init_perm_RChunksExactMut::<'a, T>(p);
    let klong = open_frac_borrow_strong_m(k, RChunksExactMut_shared::<'a, T>(x, s), q);
    open [?f]RChunksExactMut_shared::<'a, T>(x, s)();
    init_ref_readonly(&(*p).v, 1/2);
    init_ref_readonly(&(*p).rem, 1/2);
    init_ref_readonly(&(*p).chunk_size, 1/2);
    slice::iter::init_ref_padding_RChunksExactMut::<'a, T>(p, 1/2);
    {
        pred P() = ref_padding_initialized(p) &*& ref_initialized(&(*p).v) &*& ref_initialized(&(*p).rem) &*& ref_initialized(&(*p).chunk_size);
        close [1 - f/2]P();
        slice::iter::close_ref_initialized_RChunksExactMut::<'a, T>(p);
        open P();
    }
    {
        pred Ctx() =
            ref_padding_end_token(p, x, f/2) &*& [f/2]slice::iter::struct_RChunksExactMut_padding::<'a, T>(x) &*& [1 - f/2]ref_padding_initialized(p) &*&
            ref_readonly_end_token(&(*p).v, &(*x).v, f/2) &*& [f/2]((*x).v |-> s.v) &*& [1 - f/2]ref_initialized(&(*p).v) &*&
            ref_readonly_end_token(&(*p).rem, &(*x).rem, f/2) &*& [f/2]((*x).rem |-> s.rem) &*& [1 - f/2]ref_initialized(&(*p).rem) &*&
            ref_readonly_end_token(&(*p).chunk_size, &(*x).chunk_size, f/2) &*& [f/2]((*x).chunk_size |-> s.chunk_size) &*& [1 - f/2]ref_initialized(&(*p).chunk_size);
        produce_lem_ptr_chunk frac_borrow_convert_strong(
            Ctx,
            scaledp(f/2, sep_(ref_initialized_(p), RChunksExactMut_shared::<'a, T>(p, s))),
            klong,
            f,
            RChunksExactMut_shared::<'a, T>(x, s)
        )() {
            open scaledp(f/2, sep_(ref_initialized_(p), RChunksExactMut_shared::<'a, T>(p, s)))();
            open sep_(ref_initialized_(p), RChunksExactMut_shared::<'a, T>(p, s))();
            open ref_initialized_::<slice::iter::RChunksExactMut<'a, T>>(p)();
            open RChunksExactMut_shared::<'a, T>(p, s)();
            slice::iter::open_ref_initialized_RChunksExactMut::<'a, T>(p);
            open Ctx();
            end_ref_readonly(&(*p).v);
            end_ref_readonly(&(*p).rem);
            end_ref_readonly(&(*p).chunk_size);
            slice::iter::end_ref_padding_RChunksExactMut::<'a, T>(p);
            close [f]RChunksExactMut_shared::<'a, T>(x, s)();
        } {
            close Ctx();
            close [f/2]ref_initialized_::<slice::iter::RChunksExactMut<'a, T>>(p)();
            close [f/2]RChunksExactMut_shared::<'a, T>(p, s)();
            close [f/2]sep_(ref_initialized_(p), RChunksExactMut_shared::<'a, T>(p, s))();
            close scaledp(f/2, sep_(ref_initialized_(p), RChunksExactMut_shared::<'a, T>(p, s)))();
            close_frac_borrow_strong_m();
            full_borrow_mono(klong, k, scaledp(f/2, sep_(ref_initialized_(p), RChunksExactMut_shared::<'a, T>(p, s))));
            full_borrow_into_frac_m(k, scaledp(f/2, sep_(ref_initialized_(p), RChunksExactMut_shared::<'a, T>(p, s))));
            frac_borrow_implies_scaled(k, f/2, sep_(ref_initialized_(p), RChunksExactMut_shared::<'a, T>(p, s)));
            frac_borrow_split(k, ref_initialized_(p), RChunksExactMut_shared::<'a, T>(p, s));
        }
    }
    close slice::iter::RChunksExactMut_share::<'a, T>()(k, t, p);
    leak slice::iter::RChunksExactMut_share::<'a, T>()(k, t, p);
}

lem slice::iter::RChunksExactMut_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& slice::iter::RChunksExactMut_own::<'a0, T>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& slice::iter::RChunksExactMut_own::<'a1, T>(t, slice::iter::RChunksExactMut::<'a1, T> { v: v.v as *[T], rem: v.rem as *[T], chunk_size: upcast(v.chunk_size) });
{
    open slice::iter::RChunksExactMut_own::<'a0, T>(t, v);
    mut_slice_valid_mono::<'a0, 'a1, T>(t, v.v);
    full_borrow_mono('a0, 'a1, <[T]>.full_borrow_content(t, v.rem));
    close slice::iter::RChunksExactMut_own::<'a1, T>(t, slice::iter::RChunksExactMut::<'a1, T> { v: v.v as *[T], rem: v.rem as *[T], chunk_size: upcast(v.chunk_size) });
}

lem slice::iter::RChunksExactMut_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(slice::iter::RChunksExactMut<'a, T>)) == true &*& slice::iter::RChunksExactMut_own::<'a, T>(?t0, ?v);
    ens type_interp::<T>() &*& slice::iter::RChunksExactMut_own::<'a, T>(t1, v);
{
    open slice::iter::RChunksExactMut_own::<'a, T>(t0, v);
    mut_slice_valid_send::<'a, T>(t0, t1, v.v);
    slice_fbc_send::<T>('a, t0, t1, v.rem);
    close slice::iter::RChunksExactMut_own::<'a, T>(t1, v);
}
@*/

impl<'a, T> RChunksExactMut<'a, T> {
    #[inline]
    pub(super) const fn new(slice: &'a mut [T], chunk_size: usize) -> Self
    //@ req thread_token(?t) &*& full_borrow('a, <[T]>.full_borrow_content(t, slice));
    //@ ens thread_token(t) &*& <slice::iter::RChunksExactMut<'a, T>>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ assert lifetime_token(?flft);
        //@ let q = lifetime_token_trade(flft, 1, 'a);
        //@ slice_fbc_len_facts::<T>('a, t, slice);
        //@ lifetime_token_trade_back(q, 'a);
        let rem = slice.len() % chunk_size;
        //@ div_rem_nonneg(slice.len(), chunk_size);
        //@ mul_mono_l(0, slice.len() / chunk_size, chunk_size);
        //@ div_rem_nonneg_unique(slice.len() - rem, chunk_size, slice.len() / chunk_size, 0);
        //@ let q1 = lifetime_token_trade(flft, 1, 'a);
        // SAFETY: 0 <= rem <= slice.len() by construction above
        let (fst, snd) = unsafe { slice.split_at_mut_unchecked(rem) };
        //@ slice_fb_to_array_fbc::<T>('a, t, snd);
        //@ lifetime_token_trade_back(q1, 'a);
        //@ std::slice::slice_ref_valid_inv::<T>(snd);
        //@ close slice_ptr_valid::<T>(strip_pointer_metadata(snd as pointer) as *T, snd.len());
        //@ close mut_slice_valid::<'a, T>(t, snd);
        let r = Self { v: snd, rem: fst, chunk_size };
        //@ close <slice::iter::RChunksExactMut<'a, T>>.own(t, r);
        r
    }

    /// Returns the remainder of the original slice that is not going to be
    /// returned by the iterator. The returned slice has at most `chunk_size-1`
    /// elements.
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "rchunks", since = "1.31.0")]
    #[rustc_const_unstable(feature = "const_slice_make_iter", issue = "137737")]
    pub const fn into_remainder(self) -> &'a mut [T] {
        self.rem
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> Iterator for RChunksExactMut<'a, T> {
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::RChunksExactMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::RChunksExactMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::RChunksExactMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        if self.v.len() < self.chunk_size {
            //@ close <slice::iter::RChunksExactMut<'a, T>>.own(t, self0);
            //@ close_points_to(self);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        } else {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open mut_slice_valid::<'a, T>(t, v);
            //@ let base = strip_pointer_metadata(v as pointer) as *T;
            let len = self.v.len();
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, len - cs);
            //@ ptr_subrange_valid::<T>(base, v.len(), len - cs, cs);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, tail) = unsafe { self.v.split_at_mut(len - self.chunk_size) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), len - cs);
            //@ array_fbc_to_slice_fb::<T>('a, t, tail);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, head);
            //@ mul_sub_mod_zero(v.len(), cs, 1);
            //@ open slice_ptr_valid::<T>(base + (len - cs), cs);
            self.v = head;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunksExactMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *tail };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>)
    //@ req [?f](*self).v |-> ?v &*& [f](*self).chunk_size |-> ?cs &*& 0 < cs &*& 0 <= v.len() &*& v.len() <= usize::MAX;
    //@ ens [f](*self).v |-> v &*& [f](*self).chunk_size |-> cs &*& result.0 == v.len() / cs &*& result.1 == std::option::Option::Some(result.0);
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open slice::iter::RChunksExactMut_share::<'a, T>()(k, t, self);
        assert [_]exists::<slice::iter::RChunksExactMut<'a, T>>(?s);
        open_frac_borrow(k, RChunksExactMut_shared::<'a, T>(self, s), q);
        open [?f]RChunksExactMut_shared::<'a, T>(self, s)();
        let result = call();
        close [f]RChunksExactMut_shared::<'a, T>(self, s)();
        close_frac_borrow(f, RChunksExactMut_shared::<'a, T>(self, s));
        close usize_own(t, result.0);
        close usize_own(t, result.0);
        close <std::option::Option<usize>>.own(t, result.1);
        std::close_tuple_2_own::<usize, std::option::Option<usize>>(t, result);
        close slice::iter::RChunksExactMut_size_hint_post::<'a, T>()(k, t, self, result);
        leak slice::iter::RChunksExactMut_size_hint_post::<'a, T>()(k, t, self, result);
    }
    @*/
    {
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }

    #[inline]
    fn count(self) -> usize {
        self.len()
    }

    #[inline]
    fn nth(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::RChunksExactMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::RChunksExactMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::RChunksExactMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        //@ open mut_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            //@ mul_mono_l(0, n, cs);
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open slice_ptr_valid::<T>(base, v.len());
            let idx = self.v.len() - end;
            //@ close slice_ptr_valid::<T>(base, v.len());
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, idx);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (fst, _) = unsafe { self.v.split_at_mut(idx) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), idx);
            //@ leak full_borrow('a, array_fbc::<T>(t, base + idx, v.len() - idx));
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, fst);
            //@ mul_sub_mod_zero(v.len(), cs, n);
            self.v = fst;
            //@ close_points_to(self);
            //@ assert *self |-> ?self_mid;
            //@ close <slice::iter::RChunksExactMut<'a, T>>.own(t, self_mid);
            self.next/*@::<'a, T, 'a>@*/()
        } else {
            //@ leak full_borrow('a, array_fbc::<T>(t, base, v.len()));
            //@ open slice_ptr_valid::<T>(base, v.len());
            self.v = &mut [];
            //@ assert (*self).v |-> ?ev;
            //@ make_empty_mut_slice_valid::<'a, T>(t, ev);
            //@ div_rem_nonneg_unique(0, cs, 0, 0);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunksExactMut<'a, T>>.own(t, self1);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }

    #[requires(idx < self.len())]
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a mut [T]
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*&
        (*self).v |-> ?v &*& (*self).chunk_size |-> ?cs &*&
        slice_ptr_valid::<T>(strip_pointer_metadata(v as pointer) as *T, v.len()) &*&
        (v as *T) == (strip_pointer_metadata(v as pointer) as *T) &*&
        0 < cs &*& v.len() % cs == 0 &*& idx < v.len() / cs &*&
        full_borrow('a, array_fbc::<T>(t, (strip_pointer_metadata(v as pointer) as *T) + (v.len() - idx * cs - cs), cs));
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        (*self).v |-> v &*& (*self).chunk_size |-> cs &*&
        slice_ptr_valid::<T>(strip_pointer_metadata(v as pointer) as *T, v.len()) &*&
        full_borrow('a, <[T]>.full_borrow_content(t, result)) &*&
        slice_ptr_valid::<T>(result as *T, result.len()) &*&
        (result as *T) == (v as *T) + (v.len() - idx * cs - cs) &*& result.len() == cs;
    @*/
    //@ on_unwind_ens false;
    {
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ mul_exact_bound(v.len(), cs, idx);
        //@ close slice_ptr_valid::<T>(base, v.len());
        let end = self.v.len() - idx * self.chunk_size;
        let start = end - self.chunk_size;
        //@ ptr_subrange_valid::<T>(base, v.len(), start, cs);
        //@ open slice_ptr_valid::<T>(base + start, cs);
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ ptr_range_split_limits::<T>(base, v.len(), start);
        //@ open_full_borrow(q / 2, 'a, array_fbc::<T>(t, base + start, cs));
        //@ open array_fbc::<T>(t, base + start, cs)();
        // SAFETY: see comments for `RChunksMut::__iterator_get_unchecked` and `self.v`.
        let r = unsafe { from_raw_parts_mut(self.v.as_mut_ptr().add(start), self.chunk_size) };
        //@ close array_fbc::<T>(t, base + start, cs)();
        //@ close_full_borrow(array_fbc::<T>(t, base + start, cs));
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ close slice_ptr_valid::<T>(base + start, cs);
        //@ array_fbc_to_slice_fb::<T>('a, t, r);
        r
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<'a, T> DoubleEndedIterator for RChunksExactMut<'a, T> {
    #[inline]
    fn next_back(&mut self) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::RChunksExactMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::RChunksExactMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open_points_to(self);
        //@ open <slice::iter::RChunksExactMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        if self.v.len() < self.chunk_size {
            //@ close <slice::iter::RChunksExactMut<'a, T>>.own(t, self0);
            //@ close_points_to(self);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        } else {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open mut_slice_valid::<'a, T>(t, v);
            //@ let base = strip_pointer_metadata(v as pointer) as *T;
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, cs);
            //@ ptr_subrange_valid::<T>(base, v.len(), cs, v.len() - cs);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (head, tail) = unsafe { self.v.split_at_mut(self.chunk_size) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), cs);
            //@ array_fbc_to_slice_fb::<T>('a, t, head);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, tail);
            //@ mul_sub_mod_zero(v.len(), cs, 1);
            //@ open slice_ptr_valid::<T>(base, cs);
            self.v = tail;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunksExactMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *head };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        }
    }

    #[inline]
    fn nth_back(&mut self, n: usize) -> Option<&'a mut [T]>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::RChunksExactMut<'a, T>>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::RChunksExactMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut [T]>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ assert lifetime_token(?flft);
        //@ open <slice::iter::RChunksExactMut<'a, T>>.own(t, self0);
        //@ let v = self0.v;
        //@ let cs = self0.chunk_size;
        //@ open mut_slice_valid::<'a, T>(t, v);
        //@ let base = strip_pointer_metadata(v as pointer) as *T;
        //@ open slice_ptr_valid::<T>(base, v.len());
        //@ close slice_ptr_valid::<T>(base, v.len());
        //@ let k_sr = begin_lifetime();
        //@ let self_ref = begin_shared_reborrow_init::<slice::iter::RChunksExactMut<'a, T>>(self, k_sr);
        //@ let k_sh = begin_lifetime();
        //@ open_points_to(self_ref);
        //@ close [1/4]RChunksExactMut_shared::<'a, T>(self_ref, self0)();
        //@ close scaledp(1/4, RChunksExactMut_shared::<'a, T>(self_ref, self0))();
        //@ borrow(k_sh, scaledp(1/4, RChunksExactMut_shared::<'a, T>(self_ref, self0)));
        //@ full_borrow_into_frac(k_sh, scaledp(1/4, RChunksExactMut_shared::<'a, T>(self_ref, self0)));
        //@ frac_borrow_implies_scaled(k_sh, 1/4, RChunksExactMut_shared::<'a, T>(self_ref, self0));
        //@ close exists::<slice::iter::RChunksExactMut<'a, T>>(self0);
        //@ leak exists::<slice::iter::RChunksExactMut<'a, T>>(self0);
        //@ close slice::iter::RChunksExactMut_share::<'a, T>()(k_sh, t, self_ref);
        //@ leak slice::iter::RChunksExactMut_share::<'a, T>()(k_sh, t, self_ref);
        //@ let q_ri = open_frac_borrow(k_sr, ref_initialized_(self_ref), 1/2);
        //@ open [q_ri]ref_initialized_::<slice::iter::RChunksExactMut<'a, T>>(self_ref)();
        //@ close iter::opt_ref_init::<slice::iter::RChunksExactMut<'a, T>>(self_ref, true, q_ri/2);
        let len = self.len();
        //@ open iter::opt_ref_init::<slice::iter::RChunksExactMut<'a, T>>(self_ref, true, q_ri/2);
        //@ open iter::opt_size_hint_post::<slice::iter::RChunksExactMut<'a, T>>(k_sh, t, self_ref, true, _);
        //@ close [q_ri]ref_initialized_::<slice::iter::RChunksExactMut<'a, T>>(self_ref)();
        //@ close_frac_borrow(q_ri, ref_initialized_(self_ref));
        //@ open slice::iter::RChunksExactMut_size_hint_post::<'a, T>()(k_sh, t, self_ref, _);
        //@ assert [_]exists::<slice::iter::RChunksExactMut<'a, T>>(?s_sh);
        //@ open_frac_borrow(k_sh, RChunksExactMut_shared::<'a, T>(self_ref, s_sh), 1/2);
        //@ open [?f_sh]RChunksExactMut_shared::<'a, T>(self_ref, s_sh)();
        //@ close [f_sh]RChunksExactMut_shared::<'a, T>(self_ref, s_sh)();
        //@ close_frac_borrow(f_sh, RChunksExactMut_shared::<'a, T>(self_ref, s_sh));
        //@ end_lifetime(k_sh);
        //@ borrow_end(k_sh, scaledp(1/4, RChunksExactMut_shared::<'a, T>(self_ref, self0)));
        //@ open scaledp(1/4, RChunksExactMut_shared::<'a, T>(self_ref, self0))();
        //@ open [1/4]RChunksExactMut_shared::<'a, T>(self_ref, self0)();
        //@ close_points_to(self_ref, 1/2);
        //@ end_shared_reborrow::<slice::iter::RChunksExactMut<'a, T>>(self, self_ref, k_sr);
        //@ open_points_to(self);
        if n < len {
            //@ let q = lifetime_token_trade(flft, 1, 'a);
            //@ open slice_ptr_valid::<T>(base, v.len());
            //@ div_rem_nonneg(v.len(), cs);
            //@ mul_mono_l(1, len - n, cs);
            //@ mul_mono_l(len - n, len, cs);
            // now that we know that `n` corresponds to a chunk,
            // none of these operations can underflow/overflow
            let offset = (len - n) * self.chunk_size;
            let start = self.v.len() - offset;
            let end = start + self.chunk_size;
            //@ close slice_ptr_valid::<T>(base, v.len());
            //@ ptr_subrange_valid::<T>(base, v.len(), 0, end);
            //@ ptr_subrange_valid::<T>(base, v.len(), end, v.len() - end);
            //@ open slice_ptr_valid::<T>(base, v.len());
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (tmp, tail) = unsafe { self.v.split_at_mut(end) };
            //@ array_fbc_split::<T>('a, t, base, v.len(), end);
            //@ ptr_subrange_valid::<T>(base, end, start, end - start);
            //@ open slice_ptr_valid::<T>(base, end);
            // SAFETY: The self.v contract ensures that any split_at_mut is valid.
            let (_, nth_back) = unsafe { tmp.split_at_mut(start) };
            //@ array_fbc_split::<T>('a, t, base, end, start);
            //@ leak full_borrow('a, array_fbc::<T>(t, base, start));
            //@ array_fbc_to_slice_fb::<T>('a, t, nth_back);
            //@ lifetime_token_trade_back(q, 'a);
            //@ close mut_slice_valid::<'a, T>(t, tail);
            //@ div_rem_nonneg_unique(v.len() - end, cs, len - n - 1, 0);
            //@ open slice_ptr_valid::<T>(base + start, cs);
            self.v = tail;
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunksExactMut<'a, T>>.own(t, self1);
            // SAFETY: Nothing else points to or will point to the contents of this slice.
            let r = unsafe { &mut *nth_back };
            //@ std::slice::close_slice_ref_mut_own::<'a, T>(t, r);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::Some(r));
            Some(r)
        } else {
            //@ leak full_borrow('a, array_fbc::<T>(t, base, v.len()));
            //@ open slice_ptr_valid::<T>(base, v.len());
            self.v = &mut [];
            //@ assert (*self).v |-> ?ev;
            //@ make_empty_mut_slice_valid::<'a, T>(t, ev);
            //@ div_rem_nonneg_unique(0, cs, 0, 0);
            //@ close_points_to(self);
            //@ assert *self |-> ?self1;
            //@ close <slice::iter::RChunksExactMut<'a, T>>.own(t, self1);
            //@ close <std::option::Option<&'a mut [T]>>.own(t, std::option::Option::None);
            None
        }
    }
}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> ExactSizeIterator for RChunksExactMut<'_, T> {
    fn is_empty(&self) -> bool {
        self.v.is_empty()
    }
}

#[unstable(feature = "trusted_len", issue = "37572")]
unsafe impl<T> TrustedLen for RChunksExactMut<'_, T> {}

#[stable(feature = "rchunks", since = "1.31.0")]
impl<T> FusedIterator for RChunksExactMut<'_, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for RChunksExactMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for RChunksExactMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Send for RChunksExactMut<'_, T> where T: Send {}

#[stable(feature = "rchunks", since = "1.31.0")]
unsafe impl<T> Sync for RChunksExactMut<'_, T> where T: Sync {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for Iter<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for Iter<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccess for IterMut<'a, T> {}

#[doc(hidden)]
#[unstable(feature = "trusted_random_access", issue = "none")]
unsafe impl<'a, T> TrustedRandomAccessNoCoerce for IterMut<'a, T> {
    const MAY_HAVE_SIDE_EFFECT: bool = false;
}

/// An iterator over slice in (non-overlapping) chunks separated by a predicate.
///
/// This struct is created by the [`chunk_by`] method on [slices].
///
/// [`chunk_by`]: slice::chunk_by
/// [slices]: slice
#[stable(feature = "slice_group_by", since = "1.77.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunkBy<'a, T: 'a, P> {
    slice: &'a [T],
    predicate: P,
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> ChunkBy<'a, T, P> {
    pub(super) const fn new(slice: &'a [T], predicate: P) -> Self {
        ChunkBy { slice, predicate }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> Iterator for ChunkBy<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    type Item = &'a [T];

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let (head, tail) = self.slice.split_at(len);
            self.slice = tail;
            Some(head)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.slice.is_empty() { (0, Some(0)) } else { (1, Some(self.slice.len())) }
    }

    #[inline]
    fn count(mut self) -> usize {
        let Some((mut previous, rest)) = self.slice.split_first() else {
            return 0;
        };

        let mut count = 1;
        for current in rest {
            count += usize::from(!(self.predicate)(previous, current));
            previous = current;
        }
        count
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> DoubleEndedIterator for ChunkBy<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next_back() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let (head, tail) = self.slice.split_at(self.slice.len() - len);
            self.slice = head;
            Some(tail)
        }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> FusedIterator for ChunkBy<'a, T, P> where P: FnMut(&T, &T) -> bool {}

#[stable(feature = "slice_group_by_clone", since = "1.89.0")]
impl<'a, T: 'a, P: Clone> Clone for ChunkBy<'a, T, P> {
    fn clone(&self) -> Self {
        Self { slice: self.slice, predicate: self.predicate.clone() }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a + fmt::Debug, P> fmt::Debug for ChunkBy<'a, T, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChunkBy").field("slice", &self.slice).finish()
    }
}

/// An iterator over slice in (non-overlapping) mutable chunks separated
/// by a predicate.
///
/// This struct is created by the [`chunk_by_mut`] method on [slices].
///
/// [`chunk_by_mut`]: slice::chunk_by_mut
/// [slices]: slice
#[stable(feature = "slice_group_by", since = "1.77.0")]
#[must_use = "iterators are lazy and do nothing unless consumed"]
pub struct ChunkByMut<'a, T: 'a, P> {
    slice: &'a mut [T],
    predicate: P,
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> ChunkByMut<'a, T, P> {
    pub(super) const fn new(slice: &'a mut [T], predicate: P) -> Self {
        ChunkByMut { slice, predicate }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> Iterator for ChunkByMut<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    type Item = &'a mut [T];

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let slice = mem::take(&mut self.slice);
            let (head, tail) = slice.split_at_mut(len);
            self.slice = tail;
            Some(head)
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.slice.is_empty() { (0, Some(0)) } else { (1, Some(self.slice.len())) }
    }

    #[inline]
    fn last(mut self) -> Option<Self::Item> {
        self.next_back()
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> DoubleEndedIterator for ChunkByMut<'a, T, P>
where
    P: FnMut(&T, &T) -> bool,
{
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.slice.is_empty() {
            None
        } else {
            let mut len = 1;
            let mut iter = self.slice.windows(2);
            while let Some([l, r]) = iter.next_back() {
                if (self.predicate)(l, r) { len += 1 } else { break }
            }
            let slice = mem::take(&mut self.slice);
            let (head, tail) = slice.split_at_mut(slice.len() - len);
            self.slice = head;
            Some(tail)
        }
    }
}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a, P> FusedIterator for ChunkByMut<'a, T, P> where P: FnMut(&T, &T) -> bool {}

#[stable(feature = "slice_group_by", since = "1.77.0")]
impl<'a, T: 'a + fmt::Debug, P> fmt::Debug for ChunkByMut<'a, T, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ChunkByMut").field("slice", &self.slice).finish()
    }
}

/// Verify the safety of the code implemented in this module (including generated code from macros).
#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;
    use crate::kani;

    fn any_slice<T>(orig_slice: &[T]) -> &[T] {
        if kani::any() {
            let last = kani::any_where(|idx: &usize| *idx <= orig_slice.len());
            let first = kani::any_where(|idx: &usize| *idx <= last);
            &orig_slice[first..last]
        } else {
            let ptr = kani::any_where::<usize, _>(|val| *val != 0) as *const T;
            kani::assume(ptr.is_aligned());
            unsafe { crate::slice::from_raw_parts(ptr, 0) }
        }
    }

    fn any_iter<'a, T>(orig_slice: &'a [T]) -> Iter<'a, T> {
        let slice = any_slice(orig_slice);
        Iter::new(slice)
    }

    /// Macro that generates a harness for a given `Iter` method.
    ///
    /// Takes the name of the harness, the element type, and an expression to check.
    macro_rules! check_safe_abstraction {
        ($harness:ident, $elem_ty:ty, $call:expr) => {
            #[kani::proof]
            fn $harness() {
                let array: [$elem_ty; MAX_LEN] = kani::any();
                let mut iter = any_iter::<$elem_ty>(&array);
                let target = $call;
                target(&mut iter);
                kani::assert(iter.is_safe(), "Iter is safe");
            }
        };
    }

    /// Macro that generates a harness for a given unsafe `Iter` method.
    ///
    /// Takes:
    /// 1. The name of the harness
    /// 2. the element type
    /// 3. the target function
    /// 4. the optional arguments.
    macro_rules! check_unsafe_contracts {
        ($harness:ident, $elem_ty:ty, $func:ident($($args:expr),*)) => {
            #[kani::proof_for_contract(Iter::$func)]
            fn $harness() {
                let array: [$elem_ty; MAX_LEN] = kani::any();
                let mut iter = any_iter::<$elem_ty>(&array);
                let _ = unsafe { iter.$func($($args),*) };
            }
        };
    }

    macro_rules! check_iter_with_ty {
        ($module:ident, $ty:ty, $max:expr) => {
            mod $module {
                use super::*;
                const MAX_LEN: usize = $max;

                #[kani::proof]
                fn check_new_iter() {
                    let array: [$ty; MAX_LEN] = kani::any();
                    let slice = any_slice::<$ty>(&array);
                    let mut iter = Iter::new(slice);
                    kani::assert(iter.is_safe(), "Iter is safe");
                }

                /// Count consumes the value, thus, invoke it directly.
                #[kani::proof]
                fn check_count() {
                    let array: [$ty; MAX_LEN] = kani::any();
                    let mut iter = any_iter::<$ty>(&array);
                    iter.count();
                }

                #[kani::proof]
                fn check_default() {
                    let iter: Iter<'_, $ty> = Iter::default();
                    kani::assert(iter.is_safe(), "Iter is safe");
                }

                check_unsafe_contracts!(check_next_back_unchecked, $ty, next_back_unchecked());
                check_unsafe_contracts!(check_post_inc_start, $ty, post_inc_start(kani::any()));
                check_unsafe_contracts!(check_pre_dec_end, $ty, pre_dec_end(kani::any()));

                // Public functions that call safe abstraction `make_slice`.
                check_safe_abstraction!(check_as_slice, $ty, |iter: &mut Iter<'_, $ty>| {
                    iter.as_slice();
                });
                check_safe_abstraction!(check_as_ref, $ty, |iter: &mut Iter<'_, $ty>| {
                    iter.as_ref();
                });

                check_safe_abstraction!(check_advance_back_by, $ty, |iter: &mut Iter<'_, $ty>| {
                    iter.advance_back_by(kani::any());
                });

                check_safe_abstraction!(check_is_empty, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.is_empty();
                });
                check_safe_abstraction!(check_len, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.len();
                });
                check_safe_abstraction!(check_size_hint, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.size_hint();
                });
                check_safe_abstraction!(check_nth, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.nth(kani::any());
                });
                check_safe_abstraction!(check_advance_by, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.advance_by(kani::any());
                });
                check_safe_abstraction!(check_next_back, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.next_back();
                });
                check_safe_abstraction!(check_nth_back, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.nth_back(kani::any());
                });
                check_safe_abstraction!(check_next, $ty, |iter: &mut Iter<'_, $ty>| {
                    let _ = iter.next();
                });

                // Ensure that clone always generates a safe object.
                check_safe_abstraction!(check_clone, $ty, |iter: &mut Iter<'_, $ty>| {
                    kani::assert(iter.clone().is_safe(), "Clone is safe");
                });
            }
        };
    }

    // FIXME: Add harnesses for ZST with alignment > 1.
    check_iter_with_ty!(verify_unit, (), isize::MAX as usize);
    check_iter_with_ty!(verify_u8, u8, u32::MAX as usize);
    check_iter_with_ty!(verify_char, char, 50);
    check_iter_with_ty!(verify_tup, (char, u8), 50);
}
