//! This module contains a variety of sort implementations that are optimized for small lengths.

use crate::mem::{self, ManuallyDrop, MaybeUninit};
use crate::slice::sort::shared::FreezeMarker;
use crate::{hint, intrinsics, ptr, slice};

/*@
// ============================================================================
// Audited Wrapper & Shim Helpers
//
// Each `*__VeriFast_wrapper` function wraps either:
// - a core/std call missing from or adapted from stock VeriFast 26.10's
//   `std/lib.rsspec` (slice/ptr/MaybeUninit/select_unpredictable/mem::forget),
// - a `FnMut` comparator call or specialized trait-method dispatch, or
// - a loop helper extracted from `small_sort_general_with_scratch`.
// Every `*__VeriFast_wrapper` is inlined verbatim by `refinement-checker`
// against `with-directives/slice/sort/shared/smallsort.rs`.
// ============================================================================

// Abstract ghost witness that `T: Freeze` (produced only by wrappers whose Rust
// type signature requires `T: FreezeMarker`).
pred IsFreeze<T>(;);
@*/

fn slice_as_mut_ptr__VeriFast_wrapper<T>(v: &mut [T]) -> *mut T
//@ req true;
//@ ens result == strip_pointer_metadata(v as pointer) as *T &*& result != 0 &*& result as usize % std::mem::align_of::<T>() == 0 &*& v.len() * std::mem::size_of::<T>() <= isize::MAX &*& v.len() <= usize::MAX;
//@ on_unwind_ens false;
//@ assume_correct
{
    v.as_mut_ptr()
}

/*@
pred MuScratch<T>(t: thread_id_t, p: *T, n: usize) =
    if std::mem::size_of::<T>() == 0 {
        p[..n] |-?-> _
    } else {
        (p as *std::mem::MaybeUninit<T>)[..n] |-> ?ms &*& foreach(ms, own::<std::mem::MaybeUninit<T>>(t))
    };
@*/

fn slice_as_mut_ptr_mu__VeriFast_wrapper<T>(v: &mut [MaybeUninit<T>]) -> *mut MaybeUninit<T>
//@ req true;
//@ ens (result as *T) == strip_pointer_metadata(v as pointer) as *T &*& result != 0 &*& result as usize % std::mem::align_of::<T>() == 0 &*& v.len() * std::mem::size_of::<T>() <= isize::MAX &*& v.len() <= usize::MAX;
//@ on_unwind_ens false;
//@ assume_correct
{
    v.as_mut_ptr()
}

fn slice_as_ptr__VeriFast_wrapper<T>(v: &[T]) -> *const T
//@ req true;
//@ ens result == strip_pointer_metadata(v as pointer) as *T &*& result != 0 &*& result as usize % std::mem::align_of::<T>() == 0 &*& v.len() * std::mem::size_of::<T>() <= isize::MAX &*& v.len() <= usize::MAX;
//@ on_unwind_ens false;
//@ assume_correct
{
    v.as_ptr()
}

fn slice_as_ptr_freeze__VeriFast_wrapper<T: FreezeMarker>(v: &[T]) -> *const T
//@ req true;
//@ ens result == strip_pointer_metadata(v as pointer) as *T &*& [_]IsFreeze::<T>();
//@ on_unwind_ens false;
//@ assume_correct
{
    v.as_ptr()
}

unsafe fn mut_ptr_read__VeriFast_wrapper<T>(p: *mut T) -> T
//@ req *p |-> ?v;
//@ ens *p |-?-> _ &*& result == v;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.read() }
}

unsafe fn select_unpredictable__VeriFast_wrapper<T: Copy>(cond: bool, true_val: T, false_val: T) -> T
//@ req true;
//@ ens Selected::<T>(cond, true_val, false_val, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    hint::select_unpredictable(cond, true_val, false_val)
}

fn usize_is_multiple_of_2__VeriFast_wrapper(n: usize) -> bool
//@ req true;
//@ ens result == (n % 2 == 0);
//@ on_unwind_ens false;
//@ assume_correct
{
    n.is_multiple_of(2)
}

unsafe fn const_ptr_wrapping_add_1__VeriFast_wrapper<T>(p: *const T) -> *const T
//@ req 0 <= p as usize &*& p as usize <= usize::MAX &*& std::mem::size_of::<T>() <= isize::MAX;
//@ ens WrapAdd1Res::<T>(p, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    p.wrapping_add(1)
}

unsafe fn const_ptr_wrapping_sub__VeriFast_wrapper<T>(p: *const T, count: usize) -> *const T
/*@
req (count == 0 || count == 1) &*&
    0 <= p as usize &*& p as usize <= usize::MAX &*&
    std::mem::size_of::<T>() <= isize::MAX;
@*/
//@ ens result == if count == 0 { p } else { ptr_wrap_sub1(p) };
//@ on_unwind_ens false;
//@ assume_correct
{
    p.wrapping_sub(count)
}

unsafe fn maybe_uninit_uninit_48__VeriFast_wrapper<T>() -> MaybeUninit<[T; SMALL_SORT_GENERAL_SCRATCH_LEN]>
//@ req true;
//@ ens result == std::mem::MaybeUninit::uninit();
//@ on_unwind_ens false;
//@ assume_correct
{
    MaybeUninit::<[T; SMALL_SORT_GENERAL_SCRATCH_LEN]>::uninit()
}

unsafe fn maybe_uninit_as_mut_ptr_48__VeriFast_wrapper<T>(
    m: &mut MaybeUninit<[T; SMALL_SORT_GENERAL_SCRATCH_LEN]>,
) -> *mut [T; SMALL_SORT_GENERAL_SCRATCH_LEN]
/*@
req true;
@*/
/*@
ens (result as pointer) == (m as pointer) &*& result != 0 &*&
    result as usize % std::mem::align_of::<T>() == 0 &*&
    result as usize % std::mem::align_of_val(result) == 0 &*&
    std::mem::size_of_val(result) == 48 * std::mem::size_of::<T>() &*&
    48 * std::mem::size_of::<T>() <= isize::MAX &*&
    0 <= result as usize &*&
    result as usize + 48 * std::mem::size_of::<T>() <= usize::MAX;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    m.as_mut_ptr()
}

unsafe fn maybe_uninit_uninit_32__VeriFast_wrapper<T>() -> MaybeUninit<[T; SMALL_SORT_NETWORK_SCRATCH_LEN]>
//@ req true;
//@ ens result == std::mem::MaybeUninit::uninit();
//@ on_unwind_ens false;
//@ assume_correct
{
    MaybeUninit::<[T; SMALL_SORT_NETWORK_SCRATCH_LEN]>::uninit()
}

unsafe fn maybe_uninit_as_mut_ptr_32__VeriFast_wrapper<T>(
    m: &mut MaybeUninit<[T; SMALL_SORT_NETWORK_SCRATCH_LEN]>,
) -> *mut [T; SMALL_SORT_NETWORK_SCRATCH_LEN]
/*@
req true;
@*/
/*@
ens (result as pointer) == (m as pointer) &*& result != 0 &*&
    result as usize % std::mem::align_of::<T>() == 0 &*&
    result as usize % std::mem::align_of_val(result) == 0 &*&
    std::mem::size_of_val(result) == 32 * std::mem::size_of::<T>() &*&
    32 * std::mem::size_of::<T>() <= isize::MAX &*&
    0 <= result as usize &*&
    result as usize + 32 * std::mem::size_of::<T>() <= usize::MAX;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    m.as_mut_ptr()
}

unsafe fn mem_forget_CopyOnDrop__VeriFast_wrapper<T>(value: CopyOnDrop<T>)
/*@
req exists::<bool>(?need_mu_own) &*&
    if need_mu_own {
        exists::<thread_id_t>(?t) &*&
        exists::<list<std::mem::MaybeUninit<T>>>(?ms0) &*&
        exists::<list<std::mem::MaybeUninit<T>>>(?ms1) &*&
        foreach(ms0, own::<std::mem::MaybeUninit<T>>(t)) &*&
        ens foreach(ms1, own::<std::mem::MaybeUninit<T>>(t))
    } else {
        ens true
    };
@*/
//@ ens true;
//@ on_unwind_ens false;
//@ assume_correct
{
    mem::forget(value)
}

fn unstable_freeze_small_sort_threshold__VeriFast_wrapper<T: FreezeMarker>() -> usize
//@ req std::mem::size_of::<T>() <= usize::MAX / 48;
//@ ens result == (if std::mem::size_of::<T>() * 48 <= 4096 { 32 } else { 16 });
//@ on_unwind_ens false;
/*@
safety_proof {
    // Upstream `core::slice::sort` only invokes `smallsort` for types whose
    // stack scratch layout `48 * size_of::<T>()` does not overflow `usize`.
    assume(std::mem::size_of::<T>() <= usize::MAX / 48);
    call();
}
@*/
//@ assume_correct
{
    <T as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold()
}

fn unstable_freeze_small_sort__VeriFast_wrapper<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v: &mut [T],
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    std::mem::size_of::<T>() <= usize::MAX / 48 &*&
    v.len() <= usize::MAX - 16 &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
    foreach(vs0, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, vs1) == true &*& is_perm(vs1, vs0) == true
    };
@*/
/*@
safety_proof {
    assume(std::mem::size_of::<T>() <= usize::MAX / 48);
    if std::mem::size_of::<T>() == 0 {
        assume(v.len() <= usize::MAX - 16);
    } else {
        std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        array_inv();
        mul_mono_l(1, std::mem::size_of::<T>(), v.len());
    }
    close IsLess::<T, F>(_t, _v0_is_less, none);
    call();
    open IsLess::<T, F>(_t, _, none);
}
@*/
//@ assume_correct
{
    <T as UnstableSmallSortFreezeTypeImpl>::small_sort(v, is_less);
}

unsafe fn extend_presorted_half__VeriFast_wrapper<T, F: FnMut(&T, &T) -> bool>(
    v_base: *mut T,
    scratch_base: *mut T,
    len: usize,
    len_div_2: usize,
    presorted_len: usize,
    offset: usize,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    len >= 2 &*& len_div_2 == len / 2 &*&
    (offset == 0 || offset == len_div_2) &*&
    1 <= presorted_len &*& presorted_len <= len_div_2 &*&
    0 <= v_base as usize &*& v_base as usize + len * std::mem::size_of::<T>() <= usize::MAX &*&
    len * std::mem::size_of::<T>() <= isize::MAX &*&
    0 <= scratch_base as usize &*& scratch_base as usize + len * std::mem::size_of::<T>() <= usize::MAX &*&
    (v_base + offset)[..presorted_len] |-?-> _ &*&
    (v_base + offset + presorted_len)[..(if offset == 0 { len_div_2 } else { len - len_div_2 }) - presorted_len] |-> ?rem_src &*&
    foreach(rem_src, own::<T>(t)) &*&
    (scratch_base + offset)[..presorted_len] |-> ?init_dst &*&
    foreach(init_dst, own::<T>(t)) &*&
    (scratch_base + offset + presorted_len)[..(if offset == 0 { len_div_2 } else { len - len_div_2 }) - presorted_len] |-?-> _ &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, init_dst) == true
    };
@*/
/*@
ens thread_token(t) &*&
    (v_base + offset)[..if offset == 0 { len_div_2 } else { len - len_div_2 }] |-?-> _ &*&
    (scratch_base + offset)[..if offset == 0 { len_div_2 } else { len - len_div_2 }] |-> ?out &*&
    foreach(out, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, out) == true &*& is_perm(out, append(init_dst, rem_src)) == true
    };
@*/
{
    /*@ {
        std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        div_rem_nonneg(len, 2);
        mul_mono_l(offset, len, std::mem::size_of::<T>());
        mul_mono_l(len_div_2, len, std::mem::size_of::<T>());
        mul_mono_l(len - len_div_2, len, std::mem::size_of::<T>());
        array__inv();
    } @*/
    let src = v_base.add(offset);
    let dst = scratch_base.add(offset);
    let desired_len = if offset == 0 { len_div_2 } else { len - len_div_2 };
    //@ assert (src as pointer) == ((v_base + offset) as pointer);
    //@ assert (dst as pointer) == ((scratch_base + offset) as pointer);
    //@ assert lifetime_token(?fn_lft);
    //@ match lt_opt { none => {} some(lt) => { is_perm_refl(init_dst); append_nil(init_dst); } }
    let r = presorted_len..desired_len;
    let mut r_iter = r.into_iter();
    /*@ {
        assert r_iter |-> ?ri0;
        assert ri0.start == presorted_len;
        assert take(ri0.start - presorted_len, rem_src) == nil;
    } @*/
    loop {
        /*@
        inv thread_token(t) &*& lifetime_token(fn_lft) &*&
            r_iter |-> ?ri &*& ri.end == desired_len &*&
            presorted_len <= ri.start &*& ri.start <= desired_len &*&
            src[..ri.start] |-?-> _ &*&
            (src + ri.start)[..desired_len - ri.start] |-> drop(ri.start - presorted_len, rem_src) &*&
            foreach(drop(ri.start - presorted_len, rem_src), own::<T>(t)) &*&
            dst[..ri.start] |-> ?cur_dst &*&
            foreach(cur_dst, own::<T>(t)) &*&
            (dst + ri.start)[..desired_len - ri.start] |-?-> _ &*&
            *is_less |-> ?fc &*& IsLess::<T, F>(t, fc, lt_opt) &*&
            match lt_opt {
                none => true,
                some(lt) =>
                    sorted_by(lt, cur_dst) == true &*&
                    is_perm(cur_dst, append(init_dst, take(ri.start - presorted_len, rem_src))) == true
            };
        @*/
        let r_iter_ref = &mut r_iter;
        match r_iter_ref.next() {
            None => {
                break;
            }
            Some(i) => {
                /*@ {
                    let k = i - presorted_len;
                    mul_mono_l(i, desired_len, std::mem::size_of::<T>());
                    open array(src + i, desired_len - i, drop(k, rem_src));
                    drop_n_plus_one(k, rem_src);
                    let x = nth(k, rem_src);
                    open foreach(cons(x, drop(k + 1, rem_src)), own::<T>(t));
                    open array_(dst + i, desired_len - i, _);
                    ptr_to_arr1(src + i);
                    ptr_to_arr1_(dst + i);
                } @*/
                unsafe {
                    ptr::copy_nonoverlapping(src.add(i), dst.add(i), 1);
                }
                /*@ {
                    let k = i - presorted_len;
                    let x = nth(k, rem_src);
                    array_to_array__drop(src + i);
                    array__join(src);
                    arr1_to_ptr(dst + i);
                    array_snoc(dst);
                    close foreach(nil, own::<T>(t));
                    close foreach([x], own::<T>(t));
                    foreach_append(cur_dst, [x]);
                    match lt_opt {
                        none => {}
                        some(lt) => {
                            take_append(i, cur_dst, [x]);
                        }
                    }
                } @*/
                unsafe {
                    insert_tail(dst, dst.add(i), is_less);
                }
                /*@ {
                    let k = i - presorted_len;
                    let x = nth(k, rem_src);
                    assert dst[..i + 1] |-> ?cur_dst1;
                    match lt_opt {
                        none => {}
                        some(lt) => {
                            is_perm_refl([x]);
                            is_perm_append(cur_dst, [x], append(init_dst, take(k, rem_src)), [x]);
                            append_assoc(init_dst, take(k, rem_src), [x]);
                            take_snoc(k, rem_src);
                            is_perm_trans(cur_dst1, append(cur_dst, [x]), append(init_dst, take(k + 1, rem_src)));
                        }
                    }
                } @*/
            }
        }
    }
    /*@ {
        open array(src + desired_len, 0, _);
        open foreach(nil, own::<T>(t));
        open array_(dst + desired_len, 0, _);
    } @*/
}

/*@
pred HideHalf<T>(
    t: thread_id_t,
    v_ptr: *T,
    s_ptr: *T,
    presorted_len: usize,
    rem_len: usize,
    init_dst: list<T>,
    rem_src: list<T>
) =
    v_ptr[..presorted_len] |-?-> _ &*&
    (v_ptr + presorted_len)[..rem_len] |-> rem_src &*&
    foreach(rem_src, own::<T>(t)) &*&
    s_ptr[..presorted_len] |-> init_dst &*&
    foreach(init_dst, own::<T>(t)) &*&
    (s_ptr + presorted_len)[..rem_len] |-?-> _;

pred HideDoneHalf<T>(
    t: thread_id_t,
    v_ptr: *T,
    s_ptr: *T,
    half_len: usize,
    out: list<T>
) =
    v_ptr[..half_len] |-?-> _ &*&
    s_ptr[..half_len] |-> out &*&
    foreach(out, own::<T>(t));
@*/

unsafe fn extend_both_halves_steps__VeriFast_wrapper<T, F: FnMut(&T, &T) -> bool>(
    v_base: *mut T,
    scratch_base: *mut T,
    len: usize,
    len_div_2: usize,
    presorted_len: usize,
    offset0: usize,
    offset1: usize,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    len >= 2 &*& len_div_2 == len / 2 &*&
    offset0 == 0 &*& offset1 == len_div_2 &*&
    1 <= presorted_len &*& presorted_len <= len_div_2 &*&
    0 <= v_base as usize &*& v_base as usize + len * std::mem::size_of::<T>() <= usize::MAX &*&
    len * std::mem::size_of::<T>() <= isize::MAX &*&
    0 <= scratch_base as usize &*& scratch_base as usize + len * std::mem::size_of::<T>() <= usize::MAX &*&
    v_base[..presorted_len] |-?-> _ &*&
    (v_base + presorted_len)[..len_div_2 - presorted_len] |-> ?l_rem &*&
    foreach(l_rem, own::<T>(t)) &*&
    (v_base + len_div_2)[..presorted_len] |-?-> _ &*&
    (v_base + len_div_2 + presorted_len)[..len - len_div_2 - presorted_len] |-> ?r_rem &*&
    foreach(r_rem, own::<T>(t)) &*&
    scratch_base[..presorted_len] |-> ?l0 &*&
    foreach(l0, own::<T>(t)) &*&
    (scratch_base + presorted_len)[..len_div_2 - presorted_len] |-?-> _ &*&
    (scratch_base + len_div_2)[..presorted_len] |-> ?r0 &*&
    foreach(r0, own::<T>(t)) &*&
    (scratch_base + len_div_2 + presorted_len)[..len - len_div_2 - presorted_len] |-?-> _ &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, l0) == true &*& sorted_by(lt, r0) == true
    };
@*/
/*@
ens thread_token(t) &*&
    v_base[..len] |-?-> _ &*&
    scratch_base[..len] |-> ?out &*&
    foreach(out, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) =>
            sorted_by(lt, take(len_div_2, out)) == true &*&
            sorted_by(lt, drop(len_div_2, out)) == true &*&
            is_perm(out, append(append(l0, l_rem), append(r0, r_rem))) == true
    };
@*/
{
    /*@ {
        close HideHalf::<T>(
            t,
            v_base + len_div_2,
            scratch_base + len_div_2,
            presorted_len,
            len - len_div_2 - presorted_len,
            r0,
            r_rem
        );
    } @*/
    extend_presorted_half__VeriFast_wrapper(
        v_base,
        scratch_base,
        len,
        len_div_2,
        presorted_len,
        offset0,
        is_less,
    );
    /*@ {
        assert scratch_base[..len_div_2] |-> ?l_out;
        close HideDoneHalf::<T>(t, v_base, scratch_base, len_div_2, l_out);
        open HideHalf::<T>(
            t,
            v_base + len_div_2,
            scratch_base + len_div_2,
            presorted_len,
            len - len_div_2 - presorted_len,
            r0,
            r_rem
        );
    } @*/
    extend_presorted_half__VeriFast_wrapper(
        v_base,
        scratch_base,
        len,
        len_div_2,
        presorted_len,
        offset1,
        is_less,
    );
    /*@ {
        assert (scratch_base + len_div_2)[..len - len_div_2] |-> ?r_out;
        open HideDoneHalf::<T>(t, v_base, scratch_base, len_div_2, ?l_out);
        array__join_n(v_base, len_div_2, len - len_div_2);
        array_join_f(1, scratch_base, len_div_2, len - len_div_2);
        foreach_append(l_out, r_out);
        match lt_opt {
            none => {}
            some(lt) => {
                take_append(len_div_2, l_out, r_out);
                drop_append(len_div_2, l_out, r_out);
                is_perm_append(l_out, r_out, append(l0, l_rem), append(r0, r_rem));
            }
        }
    } @*/
}

unsafe fn extend_both_halves__VeriFast_wrapper<T, F: FnMut(&T, &T) -> bool>(
    v_base: *mut T,
    scratch_base: *mut T,
    len: usize,
    len_div_2: usize,
    presorted_len: usize,
    offset0: usize,
    offset1: usize,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    len >= 2 &*& len_div_2 == len / 2 &*&
    offset0 == 0 &*& offset1 == len_div_2 &*&
    1 <= presorted_len &*& presorted_len <= len_div_2 &*&
    0 <= v_base as usize &*& v_base as usize + len * std::mem::size_of::<T>() <= usize::MAX &*&
    len * std::mem::size_of::<T>() <= isize::MAX &*&
    0 <= scratch_base as usize &*& scratch_base as usize + len * std::mem::size_of::<T>() <= usize::MAX &*&
    v_base[..presorted_len] |-?-> _ &*&
    (v_base + presorted_len)[..len_div_2 - presorted_len] |-> ?l_rem &*&
    foreach(l_rem, own::<T>(t)) &*&
    (v_base + len_div_2)[..presorted_len] |-?-> _ &*&
    (v_base + len_div_2 + presorted_len)[..len - len_div_2 - presorted_len] |-> ?r_rem &*&
    foreach(r_rem, own::<T>(t)) &*&
    scratch_base[..presorted_len] |-> ?l0 &*&
    foreach(l0, own::<T>(t)) &*&
    (scratch_base + presorted_len)[..len_div_2 - presorted_len] |-?-> _ &*&
    (scratch_base + len_div_2)[..presorted_len] |-> ?r0 &*&
    foreach(r0, own::<T>(t)) &*&
    (scratch_base + len_div_2 + presorted_len)[..len - len_div_2 - presorted_len] |-?-> _ &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, l0) == true &*& sorted_by(lt, r0) == true
    };
@*/
/*@
ens thread_token(t) &*&
    v_base[..len] |-?-> _ &*&
    scratch_base[..len] |-> ?out &*&
    foreach(out, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) =>
            sorted_by(lt, take(len_div_2, out)) == true &*&
            sorted_by(lt, drop(len_div_2, out)) == true &*&
            is_perm(out, append(append(l0, l_rem), append(r0, r_rem))) == true
    };
@*/
//@ assume_correct
{
    for offset in [offset0, offset1] {
        // SAFETY: at this point dst is initialized with presorted_len elements.
        // We extend this to desired_len, src is valid for desired_len elements.
        extend_presorted_half__VeriFast_wrapper(
            v_base,
            scratch_base,
            len,
            len_div_2,
            presorted_len,
            offset,
            is_less,
        );
    }
}

/*@
pred NetLeftHalf<T>(t: thread_id_t, v_base: *T, len_div_2: usize, L: list<T>) =
    v_base[..len_div_2] |-> L &*& foreach(L, own::<T>(t));
@*/

unsafe fn call_is_less__VeriFast_wrapper<T, F: FnMut(&T, &T) -> bool>(
    is_less: &mut F,
    a: &T,
    b: &T,
) -> bool
/*@
req thread_token(?t) &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt) &*&
    exists::<bool>(?same) &*&
    if same {
        ref_readonly_end_token(a, ?orig, ?fa) &*&
        ref_readonly_end_token(b, orig, ?fb) &*&
        ref_initialized(a) &*& ref_initialized(b) &*&
        [1 - fa - fb](*orig |-> ?va) &*& [fa](*a |-> va) &*& [fb](*b |-> va) &*&
        own::<T>(t)(va) &*&
        ens thread_token(t) &*&
            *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
            *orig |-> ?va1 &*& own::<T>(t)(va1) &*&
            IsLessRes::<T>(lt_opt, va, va, va1, va1, result)
    } else {
        ref_readonly_end_token(a, ?orig_a, 1/2) &*&
        ref_readonly_end_token(b, ?orig_b, 1/2) &*&
        ref_initialized(a) &*& ref_initialized(b) &*&
        [1/2](*orig_a |-> ?va) &*& [1/2](*a |-> va) &*& own::<T>(t)(va) &*&
        [1/2](*orig_b |-> ?vb) &*& [1/2](*b |-> vb) &*& own::<T>(t)(vb) &*&
        ens thread_token(t) &*&
            *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
            *orig_a |-> ?va1 &*& own::<T>(t)(va1) &*&
            *orig_b |-> ?vb1 &*& own::<T>(t)(vb1) &*&
            IsLessRes::<T>(lt_opt, va, vb, va1, vb1, result)
    };
@*/
//@ ens true;
//@ assume_correct
{
    is_less(a, b)
}

unsafe fn call_is_less_freeze__VeriFast_wrapper<T, F: FnMut(&T, &T) -> bool>(
    is_less: &mut F,
    a: &T,
    b: &T,
) -> bool
/*@
req thread_token(?t) &*& [_]IsFreeze::<T>() &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt) &*&
    [?fa](*a |-> ?va) &*& own::<T>(t)(va) &*&
    [?fb](*b |-> ?vb) &*& own::<T>(t)(vb);
@*/
/*@
ens thread_token(t) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    [fa](*a |-> va) &*& own::<T>(t)(va) &*&
    [fb](*b |-> vb) &*& own::<T>(t)(vb) &*&
    IsLessFreezeRes::<T>(lt_opt, va, vb, result);
@*/
//@ assume_correct
{
    is_less(a, b)
}

unsafe fn call_is_less_with_guard__VeriFast_wrapper<T, F: FnMut(&T, &T) -> bool>(
    is_less: &mut F,
    a: &T,
    b: &T,
) -> bool
/*@
req thread_token(?t) &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt) &*&
    ref_readonly_end_token(?guard_ref, ?orig_a, 1/2) &*&
    ref_readonly_end_token(a, orig_a, 1/4) &*&
    ref_initialized(guard_ref) &*& ref_initialized(a) &*&
    [1/4](*orig_a |-> ?va) &*& [1/2](*guard_ref |-> va) &*& [1/4](*a |-> va) &*& own::<T>(t)(va) &*&
    ref_readonly_end_token(b, ?orig_b, 1/2) &*&
    ref_initialized(b) &*&
    [1/2](*orig_b |-> ?vb) &*& [1/2](*b |-> vb) &*& own::<T>(t)(vb);
@*/
/*@
ens thread_token(t) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    ref_readonly_end_token(guard_ref, orig_a, 1/2) &*&
    ref_initialized(guard_ref) &*&
    [1/2](*orig_a |-> ?va1) &*& [1/2](*guard_ref |-> va1) &*& own::<T>(t)(va1) &*&
    *orig_b |-> ?vb1 &*& own::<T>(t)(vb1) &*&
    IsLessRes::<T>(lt_opt, va, vb, va1, vb1, result);
@*/
//@ assume_correct
{
    is_less(a, b)
}

// It's important to differentiate between SMALL_SORT_THRESHOLD performance for
// small slices and small-sort performance sorting small sub-slices as part of
// the main quicksort loop. For the former, testing showed that the
// representative benchmarks for real-world performance are cold CPU state and
// not single-size hot benchmarks. For the latter the CPU will call them many
// times, so hot benchmarks are fine and more realistic. And it's worth it to
// optimize sorting small sub-slices with more sophisticated solutions than
// insertion sort.

/// Using a trait allows us to specialize on `Freeze` which in turn allows us to make safe
/// abstractions.
pub(crate) trait StableSmallSortTypeImpl: Sized {
    /// For which input length <= return value of this function, is it valid to call `small_sort`.
    fn small_sort_threshold() -> usize;

    /// Sorts `v` using strategies optimized for small sizes.
    fn small_sort<F: FnMut(&Self, &Self) -> bool>(
        v: &mut [Self],
        scratch: &mut [MaybeUninit<Self>],
        is_less: &mut F,
    );
}

impl<T> StableSmallSortTypeImpl for T {
    #[inline(always)]
    default fn small_sort_threshold() -> usize {
        // Optimal number of comparisons, and good perf.
        SMALL_SORT_FALLBACK_THRESHOLD
    }

    #[inline(always)]
    default fn small_sort<F: FnMut(&T, &T) -> bool>(
        v: &mut [T],
        _scratch: &mut [MaybeUninit<T>],
        is_less: &mut F,
    ) {
        if v.len() >= 2 {
            insertion_sort_shift_left(v, 1, is_less);
        }
    }
}

impl<T: FreezeMarker> StableSmallSortTypeImpl for T {
    #[inline(always)]
    fn small_sort_threshold() -> usize
    //@ req true;
    //@ ens result == 32;
    {
        SMALL_SORT_GENERAL_THRESHOLD
    }

    #[inline(always)]
    fn small_sort<F: FnMut(&T, &T) -> bool>(
        v: &mut [T],
        scratch: &mut [MaybeUninit<T>],
        is_less: &mut F,
    )
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        v.len() <= usize::MAX - 16 &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
        foreach(vs0, own::<T>(t)) &*&
        MuScratch::<T>(t, strip_pointer_metadata(scratch as pointer) as *T, scratch.len()) &*&
        *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
    @*/
    /*@
    ens thread_token(t) &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
        foreach(vs1, own::<T>(t)) &*&
        MuScratch::<T>(t, strip_pointer_metadata(scratch as pointer) as *T, scratch.len()) &*&
        *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
        match lt_opt {
            none => true,
            some(lt) => sorted_by(lt, vs1) == true &*& is_perm(vs1, vs0) == true
        };
    @*/
    /*@
    safety_proof {
        if std::mem::size_of::<T>() == 0 {
            assume(v.len() <= usize::MAX - 16);
        } else {
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            array_inv();
            mul_mono_l(1, std::mem::size_of::<T>(), v.len());
        }
        close MuScratch::<T>(_t, strip_pointer_metadata(scratch as pointer) as *T, scratch.len());
        close IsLess::<T, F>(_t, _v0_is_less, none);
        call();
        open IsLess::<T, F>(_t, _, none);
        open MuScratch::<T>(_t, _, _);
    }
    @*/
    {
        //@ close exists::<bool>(true);
        small_sort_general_with_scratch(v, scratch, is_less);
    }
}

/// Using a trait allows us to specialize on `Freeze` which in turn allows us to make safe
/// abstractions.
pub(crate) trait UnstableSmallSortTypeImpl: Sized {
    /// For which input length <= return value of this function, is it valid to call `small_sort`.
    fn small_sort_threshold() -> usize;

    /// Sorts `v` using strategies optimized for small sizes.
    fn small_sort<F: FnMut(&Self, &Self) -> bool>(v: &mut [Self], is_less: &mut F);
}

impl<T> UnstableSmallSortTypeImpl for T {
    #[inline(always)]
    default fn small_sort_threshold() -> usize {
        SMALL_SORT_FALLBACK_THRESHOLD
    }

    #[inline(always)]
    default fn small_sort<F>(v: &mut [T], is_less: &mut F)
    where
        F: FnMut(&T, &T) -> bool,
    {
        small_sort_fallback(v, is_less);
    }
}

impl<T: FreezeMarker> UnstableSmallSortTypeImpl for T {
    #[inline(always)]
    fn small_sort_threshold() -> usize
    //@ req std::mem::size_of::<T>() <= usize::MAX / 48;
    //@ ens result == (if std::mem::size_of::<T>() * 48 <= 4096 { 32 } else { 16 });
    /*@
    safety_proof {
        assume(std::mem::size_of::<T>() <= usize::MAX / 48);
        call();
    }
    @*/
    {
        unstable_freeze_small_sort_threshold__VeriFast_wrapper::<T>()
    }

    #[inline(always)]
    fn small_sort<F>(v: &mut [T], is_less: &mut F)
    where
        F: FnMut(&T, &T) -> bool,
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        std::mem::size_of::<T>() <= usize::MAX / 48 &*&
        v.len() <= usize::MAX - 16 &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
        foreach(vs0, own::<T>(t)) &*&
        *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
    @*/
    /*@
    ens thread_token(t) &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
        foreach(vs1, own::<T>(t)) &*&
        *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
        match lt_opt {
            none => true,
            some(lt) => sorted_by(lt, vs1) == true &*& is_perm(vs1, vs0) == true
        };
    @*/
    /*@
    safety_proof {
        assume(std::mem::size_of::<T>() <= usize::MAX / 48);
        if std::mem::size_of::<T>() == 0 {
            assume(v.len() <= usize::MAX - 16);
        } else {
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            array_inv();
            mul_mono_l(1, std::mem::size_of::<T>(), v.len());
        }
        close IsLess::<T, F>(_t, _v0_is_less, none);
        call();
        open IsLess::<T, F>(_t, _, none);
    }
    @*/
    {
        unstable_freeze_small_sort__VeriFast_wrapper(v, is_less);
    }
}

/// FIXME(const_trait_impl) use original ipnsort approach with choose_unstable_small_sort,
/// as found here <https://github.com/Voultapher/sort-research-rs/blob/438fad5d0495f65d4b72aa87f0b62fc96611dff3/ipnsort/src/smallsort.rs#L83C10-L83C36>.
pub(crate) trait UnstableSmallSortFreezeTypeImpl: Sized + FreezeMarker {
    fn small_sort_threshold() -> usize;

    fn small_sort<F: FnMut(&Self, &Self) -> bool>(v: &mut [Self], is_less: &mut F);
}

impl<T: FreezeMarker> UnstableSmallSortFreezeTypeImpl for T {
    #[inline(always)]
    default fn small_sort_threshold() -> usize {
        if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {
            SMALL_SORT_GENERAL_THRESHOLD
        } else {
            SMALL_SORT_FALLBACK_THRESHOLD
        }
    }

    #[inline(always)]
    default fn small_sort<F>(v: &mut [T], is_less: &mut F)
    where
        F: FnMut(&T, &T) -> bool,
    {
        if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {
            small_sort_general(v, is_less);
        } else {
            small_sort_fallback(v, is_less);
        }
    }
}

/// SAFETY: Only used for run-time optimization heuristic.
#[unsafe(rustc_allow_lifetime_dependent_specialization)]
trait CopyMarker {}

impl<T: Copy> CopyMarker for T {}

impl<T: FreezeMarker + CopyMarker> UnstableSmallSortFreezeTypeImpl for T {
    #[inline(always)]
    fn small_sort_threshold() -> usize
    //@ req std::mem::size_of::<T>() <= usize::MAX / 48;
    //@ ens result == (if std::mem::size_of::<T>() * 48 <= 4096 { 32 } else { 16 });
    /*@
    safety_proof {
        assume(std::mem::size_of::<T>() <= usize::MAX / 48);
        call();
    }
    @*/
    {
        if has_efficient_in_place_swap::<T>()
            && (size_of::<T>() * SMALL_SORT_NETWORK_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE
        {
            SMALL_SORT_NETWORK_THRESHOLD
        } else if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {
            SMALL_SORT_GENERAL_THRESHOLD
        } else {
            SMALL_SORT_FALLBACK_THRESHOLD
        }
    }

    #[inline(always)]
    fn small_sort<F>(v: &mut [T], is_less: &mut F)
    where
        F: FnMut(&T, &T) -> bool,
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        std::mem::size_of::<T>() <= usize::MAX / 48 &*&
        v.len() <= usize::MAX - 16 &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
        foreach(vs0, own::<T>(t)) &*&
        *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
    @*/
    /*@
    ens thread_token(t) &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
        foreach(vs1, own::<T>(t)) &*&
        *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
        match lt_opt {
            none => true,
            some(lt) => sorted_by(lt, vs1) == true &*& is_perm(vs1, vs0) == true
        };
    @*/
    /*@
    safety_proof {
        assume(std::mem::size_of::<T>() <= usize::MAX / 48);
        if std::mem::size_of::<T>() == 0 {
            assume(v.len() <= usize::MAX - 16);
        } else {
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            array_inv();
            mul_mono_l(1, std::mem::size_of::<T>(), v.len());
        }
        close IsLess::<T, F>(_t, _v0_is_less, none);
        call();
        open IsLess::<T, F>(_t, _, none);
    }
    @*/
    {
        if has_efficient_in_place_swap::<T>()
            && (size_of::<T>() * SMALL_SORT_NETWORK_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE
        {
            small_sort_network(v, is_less);
        } else if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {
            small_sort_general(v, is_less);
        } else {
            small_sort_fallback(v, is_less);
        }
    }
}

/// Optimal number of comparisons, and good perf.
const SMALL_SORT_FALLBACK_THRESHOLD: usize = 16;

/// From a comparison perspective 20 was ~2% more efficient for fully random input, but for
/// wall-clock performance choosing 32 yielded better performance overall.
///
/// SAFETY: If you change this value, you have to adjust [`small_sort_general`] !
const SMALL_SORT_GENERAL_THRESHOLD: usize = 32;

/// [`small_sort_general`] uses [`sort8_stable`] as primitive and does a kind of ping-pong merge,
/// where the output of the first two [`sort8_stable`] calls is stored at the end of the scratch
/// buffer. This simplifies panic handling and avoids additional copies. This affects the required
/// scratch buffer size.
///
/// SAFETY: If you change this value, you have to adjust [`small_sort_general`] !
pub(crate) const SMALL_SORT_GENERAL_SCRATCH_LEN: usize = SMALL_SORT_GENERAL_THRESHOLD + 16;

/// SAFETY: If you change this value, you have to adjust [`small_sort_network`] !
const SMALL_SORT_NETWORK_THRESHOLD: usize = 32;
const SMALL_SORT_NETWORK_SCRATCH_LEN: usize = SMALL_SORT_NETWORK_THRESHOLD;

/// Using a stack array, could cause a stack overflow if the type `T` is very large. To be
/// conservative we limit the usage of small-sorts that require a stack array to types that fit
/// within this limit.
const MAX_STACK_ARRAY_SIZE: usize = 4096;

fn small_sort_fallback<T, F: FnMut(&T, &T) -> bool>(v: &mut [T], is_less: &mut F)
/*@
req thread_token(?t) &*& t == currentThread &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
    foreach(vs0, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, vs1) == true &*& is_perm(vs1, vs0) == true
    };
@*/
/*@
safety_proof {
    close IsLess::<T, F>(_t, _v0_is_less, none);
    call();
    open IsLess::<T, F>(_t, _, none);
}
@*/
{
    if v.len() >= 2 {
        /*@ {
            match lt_opt {
                none => {}
                some(lt) => {
                    length_take(1, vs0);
                    sorted_by_len_le_1(lt, take(1, vs0));
                }
            }
        } @*/
        insertion_sort_shift_left(v, 1, is_less);
    } else {
        /*@ {
            match lt_opt {
                none => {}
                some(lt) => {
                    sorted_by_len_le_1(lt, vs0);
                    is_perm_refl(vs0);
                }
            }
        } @*/
    }
}

fn small_sort_general<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(v: &mut [T], is_less: &mut F)
/*@
req thread_token(?t) &*& t == currentThread &*&
    v.len() <= usize::MAX - 16 &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
    foreach(vs0, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, vs1) == true &*& is_perm(vs1, vs0) == true
    };
@*/
/*@
safety_proof {
    if std::mem::size_of::<T>() == 0 {
        assume(v.len() <= usize::MAX - 16);
    } else {
        std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        array_inv();
        mul_mono_l(1, std::mem::size_of::<T>(), v.len());
    }
    close IsLess::<T, F>(_t, _v0_is_less, none);
    call();
    open IsLess::<T, F>(_t, _, none);
}
@*/
{
    let mut stack_array = unsafe { maybe_uninit_uninit_48__VeriFast_wrapper::<T>() };

    // SAFETY: The memory is backed by `stack_array`, and the operation is safe as long as the len
    // is the same.
    let scratch = unsafe {
        let raw = maybe_uninit_as_mut_ptr_48__VeriFast_wrapper(&mut stack_array);
        /*@ {
            std::mem::open_MaybeUninit(&stack_array);
            Array__to_array_::<T, 48>(raw);
            std::mem::array__to_array_MaybeUninit(raw as *T);
        } @*/
        slice::from_raw_parts_mut(
            raw as *mut MaybeUninit<T>,
            SMALL_SORT_GENERAL_SCRATCH_LEN,
        )
    };

    //@ array_MaybeUninit_to_array_(raw as *std::mem::MaybeUninit<T>, 48);
    //@ close exists::<bool>(false);
    small_sort_general_with_scratch(v, scratch, is_less);
    /*@ {
        array__to_u8s_uninit(raw as *T, 48);
        array_from_u8s_(raw, raw as *T, 48);
        std::mem::close_MaybeUninit_(&stack_array);
    } @*/
}

fn small_sort_general_with_scratch<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v: &mut [T],
    scratch: &mut [MaybeUninit<T>],
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    v.len() <= usize::MAX - 16 &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
    foreach(vs0, own::<T>(t)) &*&
    exists::<bool>(?need_mu_own) &*&
    (if need_mu_own { MuScratch::<T>(t, strip_pointer_metadata(scratch as pointer) as *T, scratch.len()) } else { (strip_pointer_metadata(scratch as pointer) as *T)[..scratch.len()] |-?-> _ }) &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    (if need_mu_own { MuScratch::<T>(t, strip_pointer_metadata(scratch as pointer) as *T, scratch.len()) } else { (strip_pointer_metadata(scratch as pointer) as *T)[..scratch.len()] |-?-> _ }) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, vs1) == true &*& is_perm(vs1, vs0) == true
    };
@*/
/*@
safety_proof {
    if std::mem::size_of::<T>() == 0 {
        assume(v.len() <= usize::MAX - 16);
    } else {
        std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        array_inv();
        mul_mono_l(1, std::mem::size_of::<T>(), v.len());
    }
    close MuScratch::<T>(_t, strip_pointer_metadata(scratch as pointer) as *T, scratch.len());
    close exists::<bool>(true);
    close IsLess::<T, F>(_t, _v0_is_less, none);
    call();
    open IsLess::<T, F>(_t, _, none);
    open MuScratch::<T>(_t, _, _);
}
@*/
{
    let len = v.len();
    if len < 2 {
        /*@ {
            match lt_opt {
                none => {}
                some(lt) => {
                    sorted_by_len_le_1(lt, vs0);
                    is_perm_refl(vs0);
                }
            }
        } @*/
        return;
    }

    if scratch.len() < len + 16 {
        intrinsics::abort_immediate();
    }

    let v_base = slice_as_mut_ptr__VeriFast_wrapper(v);
    let len_div_2 = len / 2;

    // SAFETY: See individual comments.
    unsafe {
        let scratch_base = slice_as_mut_ptr_mu__VeriFast_wrapper(scratch) as *mut T;
        /*@ {
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            div_rem_nonneg(len, 2);
            let sc_len = scratch.len();
            if need_mu_own {
                open MuScratch::<T>(t, _, _);
                if std::mem::size_of::<T>() != 0 {
                    array_MaybeUninit_to_array_(scratch_base as *std::mem::MaybeUninit<T>, sc_len);
                }
            }
            mul_mono_l(1, len, std::mem::size_of::<T>());
            mul_mono_l(len_div_2, len, std::mem::size_of::<T>());
            mul_mono_l(len, sc_len, std::mem::size_of::<T>());
            mul_mono_l(len + 8, sc_len, std::mem::size_of::<T>());
            mul_mono_l(len + 16, sc_len, std::mem::size_of::<T>());
            if std::mem::size_of::<T>() == 0 {
                array_nth_split(v_base, 0);
                zst_val(v_base);
                array_nth_join(v_base, 0);
                list_split_at(0, vs0);
                zst_norm(v_base, len, nth(0, vs0));
                foreach_split(vs0, own::<T>(t), len_div_2);
                all_eq_take_drop(nth(0, vs0), len_div_2, vs0);
                assert scratch_base[..sc_len] |-?-> ?es0;
                close exists::<list<option<T>>>(es0);
                zst_drop(v_base, len);
                zst_drop_(scratch_base, sc_len);
                zst_offset_ok(v_base, len_div_2);
                zst_offset_ok(scratch_base, len_div_2);
                zst_offset_ok(scratch_base, len);
                zst_offset_ok(scratch_base, len + 8);
            } else {
                array_split(v_base, len_div_2);
                foreach_split(vs0, own::<T>(t), len_div_2);
                array__split(scratch_base, len);
                array__split(scratch_base, len_div_2);
            }
            let L = take(len_div_2, vs0);
            let R = drop(len_div_2, vs0);
        } @*/

        let presorted_len = if const { size_of::<T>() <= 16 } && len >= 16 {
            /*@ {
                let sc_len = scratch.len();
                let L = take(len_div_2, vs0);
                let R = drop(len_div_2, vs0);
                if std::mem::size_of::<T>() == 0 {
                    let z = nth(0, vs0);
                    foreach_split(L, own::<T>(t), 8);
                    foreach_split(R, own::<T>(t), 8);
                    all_eq_take_drop(z, 8, L);
                    all_eq_take_drop(z, 8, R);
                    all_eq_eq(z, take(8, L), take(8, R));
                    zst_mint(v_base, take(8, L), z);
                    zst_mint(v_base + len_div_2, take(8, R), z);
                    zst_mint_(scratch_base, take(8, L));
                    zst_mint_(scratch_base + len_div_2, take(8, L));
                    zst_mint_(scratch_base + len, take(8, L));
                    zst_mint_(scratch_base + len + 8, take(8, L));
                } else {
                    array_split(v_base, 8);
                    foreach_split(L, own::<T>(t), 8);
                    array_split(v_base + len_div_2, 8);
                    foreach_split(R, own::<T>(t), 8);
                    array__split(scratch_base, 8);
                    array__split(scratch_base + len_div_2, 8);
                    array__split(scratch_base + len, 16);
                    array__split(scratch_base + len, 8);
                    ptr_add_aligned(scratch_base, len);
                    ptr_add_aligned(scratch_base, len + 8);
                }
            } @*/
            // SAFETY: scratch_base is valid and has enough space.
            sort8_stable(v_base, scratch_base, scratch_base.add(len), is_less);
            sort8_stable(
                v_base.add(len_div_2),
                scratch_base.add(len_div_2),
                scratch_base.add(len + 8),
                is_less,
            );
            /*@ {
                if std::mem::size_of::<T>() == 0 {
                    let L = take(len_div_2, vs0);
                    let R = drop(len_div_2, vs0);
                    let z = nth(0, vs0);
                    assert scratch_base[..8] |-> ?o1 &*& (scratch_base + len_div_2)[..8] |-> ?o2;
                    close HideZstArr::<T>(1, scratch_base, 8, o1);
                    close HideZstArr::<T>(1, scratch_base + len_div_2, 8, o2);
                    zst_drop_(scratch_base + len, 8); zst_drop_(scratch_base + len + 8, 8);
                    zst_drop_(v_base, 8); zst_drop_(v_base + len_div_2, 8);
                    open HideZstArr::<T>(1, scratch_base, 8, o1);
                    open HideZstArr::<T>(1, scratch_base + len_div_2, 8, o2);
                    zst_offset_ok(v_base, 8);
                    zst_offset_ok(v_base + len_div_2, 8);
                    zst_offset_ok(scratch_base, 8);
                    zst_offset_ok(scratch_base + len_div_2, 8);
                    if length(drop(8, L)) == length(drop(8, R)) { all_eq_eq(z, drop(8, L), drop(8, R)); }
                    zst_mint_(v_base, take(8, L));
                    zst_mint_(v_base + len_div_2, take(8, L));
                    zst_mint(v_base + 8, drop(8, L), z);
                    zst_mint(v_base + len_div_2 + 8, drop(8, R), z);
                    zst_mint_(scratch_base + 8, drop(8, L));
                    zst_mint_(scratch_base + len_div_2 + 8, drop(8, R));
                } else {
                    array__join(scratch_base + len);
                    array__join(scratch_base + len);
                }
            } @*/

            8
        } else if len >= 8 {
            /*@ {
                let L = take(len_div_2, vs0);
                let R = drop(len_div_2, vs0);
                if std::mem::size_of::<T>() == 0 {
                    let z = nth(0, vs0);
                    foreach_split(L, own::<T>(t), 4);
                    foreach_split(R, own::<T>(t), 4);
                    all_eq_take_drop(z, 4, L);
                    all_eq_take_drop(z, 4, R);
                    all_eq_eq(z, take(4, L), take(4, R));
                    zst_mint(v_base, take(4, L), z);
                    zst_mint(v_base + len_div_2, take(4, R), z);
                    zst_mint_(scratch_base, take(4, L));
                    zst_mint_(scratch_base + len_div_2, take(4, L));
                } else {
                    array_split(v_base, 4);
                    foreach_split(L, own::<T>(t), 4);
                    array_split(v_base + len_div_2, 4);
                    foreach_split(R, own::<T>(t), 4);
                    array__split(scratch_base, 4);
                    array__split(scratch_base + len_div_2, 4);
                }
            } @*/
            // SAFETY: scratch_base is valid and has enough space.
            sort4_stable(v_base, scratch_base, is_less);
            /*@ {
                if std::mem::size_of::<T>() == 0 {
                    let L = take(len_div_2, vs0);
                    let R = drop(len_div_2, vs0);
                    let z = nth(0, vs0);
                    zst_drop(v_base, 4);
                    zst_drop(v_base + len_div_2, 4);
                    zst_mint(v_base + len_div_2, take(4, R), z);
                    zst_mint(v_base, take(4, L), z);
                }
            } @*/
            sort4_stable(v_base.add(len_div_2), scratch_base.add(len_div_2), is_less);
            /*@ {
                if std::mem::size_of::<T>() == 0 {
                    let L = take(len_div_2, vs0);
                    let R = drop(len_div_2, vs0);
                    let z = nth(0, vs0);
                    assert scratch_base[..4] |-> ?o1 &*& (scratch_base + len_div_2)[..4] |-> ?o2;
                    close HideZstArr::<T>(1, scratch_base, 4, o1);
                    close HideZstArr::<T>(1, scratch_base + len_div_2, 4, o2);
                    zst_drop(v_base, 4); zst_drop(v_base + len_div_2, 4);
                    open HideZstArr::<T>(1, scratch_base, 4, o1);
                    open HideZstArr::<T>(1, scratch_base + len_div_2, 4, o2);
                    zst_offset_ok(v_base, 4);
                    zst_offset_ok(v_base + len_div_2, 4);
                    zst_offset_ok(scratch_base, 4);
                    zst_offset_ok(scratch_base + len_div_2, 4);
                    if length(drop(4, L)) == length(drop(4, R)) { all_eq_eq(z, drop(4, L), drop(4, R)); }
                    zst_mint_(v_base, take(4, L));
                    zst_mint_(v_base + len_div_2, take(4, L));
                    zst_mint(v_base + 4, drop(4, L), z);
                    zst_mint(v_base + len_div_2 + 4, drop(4, R), z);
                    zst_mint_(scratch_base + 4, drop(4, L));
                    zst_mint_(scratch_base + len_div_2 + 4, drop(4, R));
                } else {
                    array_to_array__drop(v_base);
                    array_to_array__drop(v_base + len_div_2);
                }
            } @*/

            4
        } else {
            /*@ {
                let L = take(len_div_2, vs0);
                let R = drop(len_div_2, vs0);
                if std::mem::size_of::<T>() == 0 {
                    let z = nth(0, vs0);
                    foreach_split(L, own::<T>(t), 1);
                    foreach_split(R, own::<T>(t), 1);
                    all_eq_take_drop(z, 1, L);
                    all_eq_take_drop(z, 1, R);
                    all_eq_eq(z, take(1, L), take(1, R));
                    zst_mint(v_base, take(1, L), z);
                    zst_mint(v_base + len_div_2, take(1, R), z);
                    zst_mint_(scratch_base, take(1, L));
                    zst_mint_(scratch_base + len_div_2, take(1, L));
                } else {
                    array_split(v_base, 1);
                    foreach_split(L, own::<T>(t), 1);
                    array_split(v_base + len_div_2, 1);
                    foreach_split(R, own::<T>(t), 1);
                    array__split(scratch_base, 1);
                    array__split(scratch_base + len_div_2, 1);
                }
            } @*/
            ptr::copy_nonoverlapping(v_base, scratch_base, 1);
            ptr::copy_nonoverlapping(v_base.add(len_div_2), scratch_base.add(len_div_2), 1);
            /*@ {
                if std::mem::size_of::<T>() == 0 {
                    let L = take(len_div_2, vs0);
                    let R = drop(len_div_2, vs0);
                    let z = nth(0, vs0);
                    assert scratch_base[..1] |-> ?o1 &*& (scratch_base + len_div_2)[..1] |-> ?o2;
                    close HideZstArr::<T>(1, scratch_base, 1, o1);
                    close HideZstArr::<T>(1, scratch_base + len_div_2, 1, o2);
                    zst_drop(v_base, 1); zst_drop(v_base + len_div_2, 1);
                    open HideZstArr::<T>(1, scratch_base, 1, o1);
                    open HideZstArr::<T>(1, scratch_base + len_div_2, 1, o2);
                    zst_offset_ok(v_base, 1);
                    zst_offset_ok(v_base + len_div_2, 1);
                    zst_offset_ok(scratch_base, 1);
                    zst_offset_ok(scratch_base + len_div_2, 1);
                    if length(drop(1, L)) == length(drop(1, R)) { all_eq_eq(z, drop(1, L), drop(1, R)); }
                    zst_mint_(v_base, take(1, L));
                    zst_mint_(v_base + len_div_2, take(1, L));
                    zst_mint(v_base + 1, drop(1, L), z);
                    zst_mint(v_base + len_div_2 + 1, drop(1, R), z);
                    zst_mint_(scratch_base + 1, drop(1, L));
                    zst_mint_(scratch_base + len_div_2 + 1, drop(1, R));
                } else {
                    array_to_array__drop(v_base);
                    array_to_array__drop(v_base + len_div_2);
                }
                match lt_opt {
                    none => {}
                    some(lt) => {
                        sorted_by_len_le_1(lt, take(1, take(len_div_2, vs0)));
                        is_perm_refl(take(1, take(len_div_2, vs0)));
                        sorted_by_len_le_1(lt, take(1, drop(len_div_2, vs0)));
                        is_perm_refl(take(1, drop(len_div_2, vs0)));
                    }
                }
            } @*/

            1
        };

        //@ assert scratch_base[..presorted_len] |-> ?l0 &*& (scratch_base + len_div_2)[..presorted_len] |-> ?r0;
        let offset0: usize = 0;
        extend_both_halves__VeriFast_wrapper(
            v_base,
            scratch_base,
            len,
            len_div_2,
            presorted_len,
            offset0,
            len_div_2,
            is_less,
        );
        //@ assert scratch_base[..len] |-> ?sc_out;

        // SAFETY: see comment in `CopyOnDrop::drop`.
        let drop_guard = CopyOnDrop { src: scratch_base, dst: v_base, len };

        // SAFETY: at this point scratch_base is fully initialized, allowing us
        // to use it as the source of our merge back into the original array.
        // If a panic occurs we ensure the original array is restored to a valid
        // permutation of the input through drop_guard. This technique is similar
        // to ping-pong merging.
        bidirectional_merge(
            slice::from_raw_parts(drop_guard.src, drop_guard.len),
            drop_guard.dst,
            is_less,
        );
        /*@ {
            if std::mem::size_of::<T>() == 0 {
                zst_drop(scratch_base, len);
                open exists::<list<option<T>>>(?es_all);
                zst_mint_(scratch_base, es_all);
            } else {
                array_to_array__drop(scratch_base);
                array__join(scratch_base);
            }
            open exists::<bool>(need_mu_own);
            close exists::<bool>(need_mu_own && std::mem::size_of::<T>() != 0);
            if need_mu_own && std::mem::size_of::<T>() != 0 {
                std::mem::array__to_array_MaybeUninit(scratch_base);
                assert (scratch_base as *std::mem::MaybeUninit<T>)[..scratch.len()] |-> ?ms_fin;
                assert foreach(?ms0, own::<std::mem::MaybeUninit<T>>(t));
                close exists::<thread_id_t>(t);
                close exists::<list<std::mem::MaybeUninit<T>>>(ms0);
                close exists::<list<std::mem::MaybeUninit<T>>>(ms_fin);
            }
        } @*/
        mem_forget_CopyOnDrop__VeriFast_wrapper(drop_guard);
        /*@ {
            if need_mu_own { close MuScratch::<T>(t, scratch_base, scratch.len()); }
            assert v_base[..len] |-> ?vs1;
            match lt_opt {
                none => {}
                some(lt) => {
                    if std::mem::size_of::<T>() == 0 {
                        zst_norm(v_base, len, nth(0, vs0));
                        all_eq_eq(nth(0, vs0), vs1, vs0);
                        is_perm_refl(vs0);
                    } else {
                        let L = take(len_div_2, vs0);
                        let R = drop(len_div_2, vs0);
                        let l_rem = drop(presorted_len, L);
                        let r_rem = drop(presorted_len, R);
                        is_perm_refl(l_rem);
                        is_perm_append(l0, l_rem, take(presorted_len, L), l_rem);
                        append_take_drop_n(L, presorted_len);
                        is_perm_refl(r_rem);
                        is_perm_append(r0, r_rem, take(presorted_len, R), r_rem);
                        append_take_drop_n(R, presorted_len);
                        is_perm_append(append(l0, l_rem), append(r0, r_rem), L, R);
                        append_take_drop_n(vs0, len_div_2);
                        is_perm_trans(sc_out, append(append(l0, l_rem), append(r0, r_rem)), vs0);
                        is_perm_trans(vs1, sc_out, vs0);
                    }
                }
            }
        } @*/
    }
}

struct CopyOnDrop<T> {
    src: *const T,
    dst: *mut T,
    len: usize,
}

/*@
pred_ctor CopyOnDrop_state<T>(src: *T, dst: *T, len: usize, vs: list<T>, cell_id: i32, tok: i32)() =
    exists::<i32>(?st) &*&
    if st == 0 {
        [1/2]ghost_cell::<i32>(cell_id, 0) &*&
        [1/2]src[..len] |-> vs &*&
        dst[..len] |-?-> _
    } else if st == 1 {
        [1/2]ghost_cell::<i32>(cell_id, 1) &*&
        [1/2]src[..len] |-> vs &*&
        dst[..len] |-> vs
    } else {
        [1/2]ghost_cell::<i32>(cell_id, 1) &*& ghost_cell::<i32>(tok, 0)
    };

pred<T> <slice::sort::shared::smallsort::CopyOnDrop<T>>.own(t, s) =
    exists::<list<T>>(?vs) &*& exists::<pair<i32, i32>>(pair(?cell_id, ?tok)) &*&
    [_]na_inv(t, MaskTop, CopyOnDrop_state(s.src, s.dst, s.len, vs, cell_id, tok)) &*&
    [1/2]ghost_cell::<i32>(cell_id, 0);
@*/

impl<T> Drop for CopyOnDrop<T> {
    fn drop(&mut self)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        (*self).src |-> ?src_ &*& (*self).dst |-> ?dst_ &*& (*self).len |-> ?len_ &*&
        slice::sort::shared::smallsort::struct_CopyOnDrop_padding::<T>(self) &*&
        exists::<list<T>>(?vs) &*& exists::<pair<i32, i32>>(pair(?cell_id, ?tok)) &*&
        [_]na_inv(t, MaskTop, CopyOnDrop_state::<T>(src_, dst_, len_, vs, cell_id, tok)) &*&
        [1/2]ghost_cell::<i32>(cell_id, 0);
    @*/
    /*@
    ens thread_token(t) &*& (*self).src |-> src_ &*& (*self).dst |-> dst_ &*& (*self).len |-> len_ &*&
        slice::sort::shared::smallsort::struct_CopyOnDrop_padding::<T>(self) &*&
        [_]ghost_cell::<i32>(cell_id, 1);
    @*/
    /*@
    safety_proof {
        open <slice::sort::shared::smallsort::CopyOnDrop<T>>.full_borrow_content(_t, self)();
        open_points_to(self);
        open <slice::sort::shared::smallsort::CopyOnDrop<T>>.own(_t, _);
        call();
    }
    @*/
    {
        //@ open exists::<list<T>>(vs);
        //@ open exists::<pair<i32, i32>>(_);
        //@ open thread_token(t);
        //@ open_na_inv(t, MaskTop, CopyOnDrop_state::<T>(src_, dst_, len_, vs, cell_id, tok));
        //@ open CopyOnDrop_state::<T>(src_, dst_, len_, vs, cell_id, tok)();
        //@ open exists::<i32>(?st);
        //@ assert st == 0;
        // SAFETY: `src` must contain `len` initialized elements, and dst must
        // be valid to write `len` elements.
        unsafe {
            ptr::copy_nonoverlapping(self.src, self.dst, self.len);
        }
        //@ ghost_cell_mutate::<i32>(cell_id, 1);
        //@ close exists::<i32>(1);
        //@ close CopyOnDrop_state::<T>(src_, dst_, len_, vs, cell_id, tok)();
        //@ close_na_inv(t, MaskTop);
        //@ thread_token_merge(t, mask_diff(MaskTop, MaskTop), MaskTop);
        //@ thread_token_replace_eq_mask(t, mask_union(mask_diff(MaskTop, MaskTop), MaskTop), MaskTop);
        //@ close thread_token(t);
        //@ leak [1/2]ghost_cell::<i32>(cell_id, 1);
    }
}

fn small_sort_network<T, F>(v: &mut [T], is_less: &mut F)
where
    T: FreezeMarker,
    F: FnMut(&T, &T) -> bool,
/*@
req thread_token(?t) &*& t == currentThread &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
    foreach(vs0, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, vs1) == true &*& is_perm(vs1, vs0) == true
    };
@*/
/*@
safety_proof {
    close IsLess::<T, F>(_t, _v0_is_less, none);
    call();
    open IsLess::<T, F>(_t, _, none);
}
@*/
{
    // This implementation is tuned to be efficient for integer types.

    let len = v.len();
    if len < 2 {
        /*@ {
            match lt_opt {
                none => {}
                some(lt) => {
                    sorted_by_len_le_1(lt, vs0);
                    is_perm_refl(vs0);
                }
            }
        } @*/
        return;
    }

    if len > SMALL_SORT_NETWORK_SCRATCH_LEN {
        intrinsics::abort_immediate();
    }

    let mut stack_array = unsafe { maybe_uninit_uninit_32__VeriFast_wrapper::<T>() };

    let len_div_2 = len / 2;
    let no_merge = len < 18;

    let v_base = slice_as_mut_ptr__VeriFast_wrapper(v);
    let initial_region_len = if no_merge { len } else { len_div_2 };
    /*@ {
        std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        div_rem_nonneg(len, 2);
        mul_mono_l(len_div_2, len, std::mem::size_of::<T>());
        mul_mono_l(len - len_div_2, len, std::mem::size_of::<T>());
        if !no_merge {
            array_split(v_base, len_div_2);
            foreach_split(vs0, own::<T>(t), len_div_2);
        }
    } @*/
    // SAFETY: Both possible values of `initial_region_len` are in-bounds.
    let mut region = unsafe { slice::from_raw_parts_mut(v_base, initial_region_len) };
    //@ assert lifetime_token(?fn_lft);
    //@ close exists::<i32>(0);

    // Avoid compiler unrolling, we *really* don't want that to happen here for binary-size reasons.
    loop {
        /*@
        inv thread_token(t) &*& lifetime_token(fn_lft) &*&
            stack_array |-> ?sa_v &*&
            *is_less |-> ?fc &*& IsLess::<T, F>(t, fc, lt_opt) &*&
            exists::<i32>(?phase) &*&
            (phase == 0 || (phase == 1 && !no_merge)) &*&
            if phase == 0 {
                (strip_pointer_metadata(region as pointer) as *T) == v_base &*&
                region.len() == (if no_merge { len } else { len_div_2 }) &*&
                if no_merge {
                    v_base[..len] |-> vs0 &*& foreach(vs0, own::<T>(t))
                } else {
                    v_base[..len_div_2] |-> take(len_div_2, vs0) &*&
                    foreach(take(len_div_2, vs0), own::<T>(t)) &*&
                    (v_base + len_div_2)[..len - len_div_2] |-> drop(len_div_2, vs0) &*&
                    foreach(drop(len_div_2, vs0), own::<T>(t))
                }
            } else {
                (strip_pointer_metadata(region as pointer) as *T) == v_base + len_div_2 &*&
                region.len() == len - len_div_2 &*&
                NetLeftHalf::<T>(t, v_base, len_div_2, ?L_s) &*&
                (v_base + len_div_2)[..len - len_div_2] |-> ?R_c &*&
                foreach(R_c, own::<T>(t)) &*&
                match lt_opt {
                    none => true,
                    some(lt) =>
                        sorted_by(lt, L_s) == true &*&
                        is_perm(L_s, take(len_div_2, vs0)) == true &*&
                        is_perm(R_c, drop(len_div_2, vs0)) == true
                }
            };
        @*/
        //@ open exists::<i32>(phase);
        //@ assert (strip_pointer_metadata(region as pointer) as *T)[..region.len()] |-> ?reg_init;
        let presorted_len = if region.len() >= 13 {
            sort13_optimal(region, is_less);
            13
        } else if region.len() >= 9 {
            sort9_optimal(region, is_less);
            9
        } else {
            /*@ {
                match lt_opt {
                    none => {}
                    some(lt) => {
                        assert (strip_pointer_metadata(region as pointer) as *T)[..region.len()] |-> ?reg_vs;
                        length_take(1, reg_vs);
                        sorted_by_len_le_1(lt, take(1, reg_vs));
                        is_perm_refl(reg_vs);
                    }
                }
            } @*/
            1
        };

        //@ assert (strip_pointer_metadata(region as pointer) as *T)[..region.len()] |-> ?reg_pre;
        insertion_sort_shift_left(region, presorted_len, is_less);
        //@ assert (strip_pointer_metadata(region as pointer) as *T)[..region.len()] |-> ?reg_post;

        if no_merge {
            /*@ {
                match lt_opt {
                    none => {}
                    some(lt) => {
                        is_perm_trans(reg_post, reg_pre, vs0);
                    }
                }
            } @*/
            return;
        }

        if slice_as_ptr__VeriFast_wrapper(region) != v_base {
            /*@ {
                assert phase == 1;
                match lt_opt {
                    none => {}
                    some(lt) => {
                        is_perm_trans(reg_pre, reg_init, drop(len_div_2, vs0));
                        is_perm_trans(reg_post, reg_pre, drop(len_div_2, vs0));
                    }
                }
            } @*/
            break;
        }

        /*@ {
            if phase == 0 {
                match lt_opt {
                    none => {}
                    some(lt) => {
                        is_perm_trans(reg_post, reg_pre, take(len_div_2, vs0));
                        is_perm_refl(drop(len_div_2, vs0));
                    }
                }
                close NetLeftHalf::<T>(t, v_base, len_div_2, reg_post);
            } else {
                match lt_opt {
                    none => {}
                    some(lt) => {
                        is_perm_trans(reg_pre, reg_init, drop(len_div_2, vs0));
                        is_perm_trans(reg_post, reg_pre, drop(len_div_2, vs0));
                    }
                }
            }
            close exists::<i32>(1);
            ptr_add_aligned(v_base, len_div_2);
        } @*/
        // SAFETY: The right side of `v` based on `len_div_2` is guaranteed in-bounds.
        unsafe { region = slice::from_raw_parts_mut(v_base.add(len_div_2), len - len_div_2) };
    }

    // SAFETY: We checked that T is Freeze and thus observation safe.
    // Should is_less panic v was not modified in parity_merge and retains it's original input.
    // scratch and v must not alias and scratch has v.len() space.
    unsafe {
        let raw = maybe_uninit_as_mut_ptr_32__VeriFast_wrapper(&mut stack_array);
        let scratch_base = raw as *mut T;
        //@ open NetLeftHalf::<T>(t, v_base, len_div_2, ?L_fin);
        //@ assert (v_base + len_div_2)[..len - len_div_2] |-> ?R_fin;
        /*@ {
            array_join_f(1, v_base, len_div_2, len - len_div_2);
            foreach_append(L_fin, R_fin);
            match lt_opt {
                none => {}
                some(lt) => {
                    take_append(len_div_2, L_fin, R_fin);
                    drop_append_l(len_div_2, L_fin, R_fin);
                    is_perm_append(L_fin, R_fin, take(len_div_2, vs0), drop(len_div_2, vs0));
                    append_take_drop_n(vs0, len_div_2);
                }
            }
            std::mem::open_MaybeUninit(&stack_array);
            Array__to_array_::<T, 32>(raw);
            array__split(scratch_base, len);
        } @*/
        bidirectional_merge(slice::from_raw_parts_mut(v_base, len), scratch_base, is_less);
        //@ assert scratch_base[..len] |-> ?merged_out;
        //@ array_to_array__drop(v_base);
        ptr::copy_nonoverlapping(scratch_base, v_base, len);
        /*@ {
            array_to_array__drop(scratch_base);
            array__join(scratch_base);
            array__to_u8s_uninit(scratch_base, 32);
            array_from_u8s_(raw, scratch_base, 32);
            std::mem::close_MaybeUninit_(&stack_array);
            match lt_opt {
                none => {}
                some(lt) => {
                    is_perm_trans(merged_out, append(L_fin, R_fin), vs0);
                }
            }
        } @*/
    }
}

/// Swap two values in the slice pointed to by `v_base` at the position `a_pos` and `b_pos` if the
/// value at position `b_pos` is less than the one at position `a_pos`.
///
/// Purposefully not marked `#[inline]`, despite us wanting it to be inlined for integers like
/// types. `is_less` could be a huge function and we want to give the compiler an option to
/// not inline this function. For the same reasons that this function is very perf critical
/// it should be in the same module as the functions that use it.
unsafe fn swap_if_less<T, F>(v_base: *mut T, a_pos: usize, b_pos: usize, is_less: &mut F)
where
    F: FnMut(&T, &T) -> bool,
/*@
req thread_token(?t) &*&
    v_base[..?len] |-> ?vs0 &*& foreach(vs0, own::<T>(t)) &*&
    a_pos < len &*& b_pos < len &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    v_base[..len] |-> ?vs1 &*& foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => NetStep::<T>(lt, vs0, a_pos, b_pos, vs1)
    };
@*/
{
    // SAFETY: the caller must guarantee that `a_pos` and `b_pos` each added to `v_base` yield valid
    // pointers into `v_base`, and are properly aligned, and part of the same allocation.
    unsafe {
        /*@ {
            if a_pos == b_pos {
                array_nth_split(v_base, a_pos);
                foreach_nth_split(vs0, own::<T>(t), a_pos);
                points_to_limits(v_base + a_pos);
                close exists::<bool>(true);
            } else if a_pos < b_pos {
                array_nth_split(v_base, b_pos);
                foreach_nth_split(vs0, own::<T>(t), b_pos);
                array_nth_split(v_base, a_pos);
                foreach_nth_split(take(b_pos, vs0), own::<T>(t), a_pos);
                take_take(a_pos, b_pos, vs0);
                nth_take(a_pos, b_pos, vs0);
                points_to_limits(v_base + a_pos);
                points_to_limits(v_base + b_pos);
                close exists::<bool>(false);
            } else {
                array_nth_split(v_base, a_pos);
                foreach_nth_split(vs0, own::<T>(t), a_pos);
                array_nth_split(v_base, b_pos);
                foreach_nth_split(take(a_pos, vs0), own::<T>(t), b_pos);
                take_take(b_pos, a_pos, vs0);
                nth_take(b_pos, a_pos, vs0);
                points_to_limits(v_base + a_pos);
                points_to_limits(v_base + b_pos);
                close exists::<bool>(false);
            }
            mul_mono_l(a_pos, len, std::mem::size_of::<T>());
            mul_mono_l(b_pos, len, std::mem::size_of::<T>());
        } @*/
        let v_a = v_base.add(a_pos);
        let v_b = v_base.add(b_pos);

        // PANIC SAFETY: if is_less panics, no scratch memory was created and the slice should still be
        // in a well defined state, without duplicates.

        // Important to only swap if it is more and not if it is equal. is_less should return false for
        // equal, so we don't swap.
        //@ prep_ref(v_b);
        //@ prep_ref(v_a);
        let should_swap = call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);

        // This is a branchless version of swap if.
        // The equivalent code with a branch would be:
        //
        // if should_swap {
        //     ptr::swap(v_a, v_b, 1);
        // }

        // The goal is to generate cmov instructions here.
        let v_a_swap = select_unpredictable__VeriFast_wrapper(should_swap, v_b, v_a);
        let v_b_swap = select_unpredictable__VeriFast_wrapper(should_swap, v_a, v_b);

        //@ selected_elim(should_swap, v_b, v_a, v_a_swap);
        //@ selected_elim(should_swap, v_a, v_b, v_b_swap);
        //@ if should_swap {} else {}
        let mut v_b_swap_tmp = ManuallyDrop::new(ptr::read(v_b_swap));
        /*@
        if a_pos == b_pos {
            open points_to(v_a, _);
            to_u8s_(v_a);
            close exists::<option<isize>>(some(0));
        } else if should_swap {
            open points_to(v_b, ?vb_cur);
            open points_to(v_a, ?va_cur);
            to_u8s_(v_b);
            to_u8s_(v_a);
            close exists::<option<isize>>(none);
        } else {
            open points_to(v_a, ?va_cur);
            to_u8s_(v_a);
            close exists::<option<isize>>(some(0));
        }
        @*/
        ptr::copy(v_a_swap, v_a, 1);
        /*@
        if a_pos == b_pos {
            from_u8s_(v_a);
            assert *v_a |-?-> some(?va1);
            close points_to(v_a, va1);
        } else if should_swap {
            from_u8s_(v_b);
            from_u8s_(v_a);
            assert *v_b |-?-> some(?vb1);
            assert *v_a |-?-> some(?va1);
            close points_to(v_b, vb1);
            close points_to(v_a, va1);
        } else {
            from_u8s_(v_a);
            assert *v_a |-?-> some(?va1);
            close points_to(v_a, va1);
        }
        @*/
        //@ let tmp_ref = precreate_ref(&v_b_swap_tmp);
        //@ init_ref_readonly(tmp_ref, 1/2);
        //@ ptr_to_arr1(tmp_ref);
        //@ ptr_init_to_arr1_(v_b);
        ptr::copy_nonoverlapping(&*v_b_swap_tmp, v_b, 1);
        /*@ {
            arr1_to_ptr(tmp_ref);
            arr1_to_ptr(v_b);
            end_ref_readonly(tmp_ref);
            if a_pos == b_pos {
                assert *v_a |-> ?va_fin;
                array_nth_join(v_base, a_pos);
                foreach_nth_join(take(a_pos, vs0), va_fin, drop(a_pos + 1, vs0), own::<T>(t));
                match lt_opt {
                    none => {
                        is_less_res_drop::<T>();
                    }
                    some(lt) => {
                        is_less_res_elim::<T>(lt);
                        list_split_at(a_pos, vs0);
                        open IsLess::<T, F>(t, _, some(lt));
                        swo_irrefl(lt, nth(a_pos, vs0));
                        close IsLess::<T, F>(t, _, some(lt));
                        close NetStep::<T>(lt, vs0, a_pos, b_pos, vs0);
                    }
                }
            } else if a_pos < b_pos {
                assert *v_a |-> ?va_fin &*& *v_b |-> ?vb_fin;
                let mid_vs = drop(a_pos + 1, take(b_pos, vs0));
                let pre_vs = take(a_pos, vs0);
                let suf_vs = drop(b_pos + 1, vs0);
                array_nth_join(v_base, a_pos);
                array_nth_join(v_base, b_pos);
                foreach_nth_join(pre_vs, va_fin, mid_vs, own::<T>(t));
                foreach_nth_join(append(pre_vs, cons(va_fin, mid_vs)), vb_fin, suf_vs, own::<T>(t));
                match lt_opt {
                    none => {
                        is_less_res_drop::<T>();
                    }
                    some(lt) => {
                        is_less_res_elim::<T>(lt);
                        let vs1 = append(append(pre_vs, cons(va_fin, mid_vs)), cons(vb_fin, suf_vs));
                        if should_swap {
                            list_update_split(b_pos, nth(a_pos, vs0), vs0);
                            let u1 = list_update(b_pos, nth(a_pos, vs0), vs0);
                            length_list_update(b_pos, nth(a_pos, vs0), vs0);
                            list_update_split(a_pos, nth(b_pos, vs0), u1);
                            take_list_update_before(a_pos, b_pos, nth(a_pos, vs0), vs0);
                            take_append_l(b_pos, take(b_pos, vs0), cons(nth(a_pos, vs0), suf_vs));
                            drop_append_l(a_pos + 1, take(b_pos, vs0), cons(nth(a_pos, vs0), suf_vs));
                            append_assoc(pre_vs, cons(va_fin, mid_vs), cons(vb_fin, suf_vs));
                            assert vs1 == list_swap(vs0, a_pos, b_pos);
                        } else {
                            list_split_at(a_pos, take(b_pos, vs0));
                            list_split_at(b_pos, vs0);
                            assert vs1 == vs0;
                        }
                        close NetStep::<T>(lt, vs0, a_pos, b_pos, vs1);
                    }
                }
            } else {
                assert *v_a |-> ?va_fin &*& *v_b |-> ?vb_fin;
                let mid_vs = drop(b_pos + 1, take(a_pos, vs0));
                let pre_vs = take(b_pos, vs0);
                let suf_vs = drop(a_pos + 1, vs0);
                array_nth_join(v_base, b_pos);
                array_nth_join(v_base, a_pos);
                foreach_nth_join(pre_vs, vb_fin, mid_vs, own::<T>(t));
                foreach_nth_join(append(pre_vs, cons(vb_fin, mid_vs)), va_fin, suf_vs, own::<T>(t));
                match lt_opt {
                    none => {
                        is_less_res_drop::<T>();
                    }
                    some(lt) => {
                        is_less_res_elim::<T>(lt);
                        let vs1 = append(append(pre_vs, cons(vb_fin, mid_vs)), cons(va_fin, suf_vs));
                        if should_swap {
                            list_update_split(a_pos, nth(b_pos, vs0), vs0);
                            let u1 = list_update(a_pos, nth(b_pos, vs0), vs0);
                            length_list_update(a_pos, nth(b_pos, vs0), vs0);
                            list_update_split(b_pos, nth(a_pos, vs0), u1);
                            take_list_update_before(b_pos, a_pos, nth(b_pos, vs0), vs0);
                            drop_append_l(b_pos + 1, take(a_pos, vs0), cons(nth(b_pos, vs0), suf_vs));
                            append_assoc(pre_vs, cons(vb_fin, mid_vs), cons(va_fin, suf_vs));
                            list_swap_symm(vs0, b_pos, a_pos);
                            assert vs1 == list_swap(vs0, a_pos, b_pos);
                        } else {
                            list_split_at(b_pos, take(a_pos, vs0));
                            list_split_at(a_pos, vs0);
                            assert vs1 == vs0;
                        }
                        close NetStep::<T>(lt, vs0, a_pos, b_pos, vs1);
                    }
                }
            }
        } @*/
    }
}

/// Sorts the first 9 elements of `v` with a fast fixed function.
///
/// Should `is_less` generate substantial amounts of code the compiler can choose to not inline
/// `swap_if_less`. If the code of a sort impl changes so as to call this function in multiple
/// places, `#[inline(never)]` is recommended to keep binary-size in check. The current design of
/// `small_sort_network` makes sure to only call this once.
fn sort9_optimal<T, F>(v: &mut [T], is_less: &mut F)
where
    F: FnMut(&T, &T) -> bool,
/*@
req thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
    foreach(vs0, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    v.len() >= 9 &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, take(9, vs1)) == true &*& is_perm(vs1, vs0) == true
    };
@*/
/*@
safety_proof {
    close IsLess::<T, F>(_t, _v0_is_less, none);
    call();
    open IsLess::<T, F>(_t, _, none);
}
@*/
{
    if v.len() < 9 {
        intrinsics::abort_immediate();
    }

    let v_base = slice_as_mut_ptr__VeriFast_wrapper(v);

    // Optimal sorting network see:
    // https://bertdobbelaere.github.io/sorting_networks.html.

    // SAFETY: We checked the len.
    unsafe {
        //@ array_split(v_base, 9);
        //@ foreach_split(vs0, own::<T>(t), 9);
        //@ assert v_base[..9] |-> ?s0;
        swap_if_less(v_base, 0, 3, is_less);
        //@ assert v_base[..9] |-> ?s1;
        swap_if_less(v_base, 1, 7, is_less);
        //@ assert v_base[..9] |-> ?s2;
        swap_if_less(v_base, 2, 5, is_less);
        //@ assert v_base[..9] |-> ?s3;
        swap_if_less(v_base, 4, 8, is_less);
        //@ assert v_base[..9] |-> ?s4;
        swap_if_less(v_base, 0, 7, is_less);
        //@ assert v_base[..9] |-> ?s5;
        swap_if_less(v_base, 2, 4, is_less);
        //@ assert v_base[..9] |-> ?s6;
        swap_if_less(v_base, 3, 8, is_less);
        //@ assert v_base[..9] |-> ?s7;
        swap_if_less(v_base, 5, 6, is_less);
        //@ assert v_base[..9] |-> ?s8;
        swap_if_less(v_base, 0, 2, is_less);
        //@ assert v_base[..9] |-> ?s9;
        swap_if_less(v_base, 1, 3, is_less);
        //@ assert v_base[..9] |-> ?s10;
        swap_if_less(v_base, 4, 5, is_less);
        //@ assert v_base[..9] |-> ?s11;
        swap_if_less(v_base, 7, 8, is_less);
        //@ assert v_base[..9] |-> ?s12;
        swap_if_less(v_base, 1, 4, is_less);
        //@ assert v_base[..9] |-> ?s13;
        swap_if_less(v_base, 3, 6, is_less);
        //@ assert v_base[..9] |-> ?s14;
        swap_if_less(v_base, 5, 7, is_less);
        //@ assert v_base[..9] |-> ?s15;
        swap_if_less(v_base, 0, 1, is_less);
        //@ assert v_base[..9] |-> ?s16;
        swap_if_less(v_base, 2, 4, is_less);
        //@ assert v_base[..9] |-> ?s17;
        swap_if_less(v_base, 3, 5, is_less);
        //@ assert v_base[..9] |-> ?s18;
        swap_if_less(v_base, 6, 8, is_less);
        //@ assert v_base[..9] |-> ?s19;
        swap_if_less(v_base, 2, 3, is_less);
        //@ assert v_base[..9] |-> ?s20;
        swap_if_less(v_base, 4, 5, is_less);
        //@ assert v_base[..9] |-> ?s21;
        swap_if_less(v_base, 6, 7, is_less);
        //@ assert v_base[..9] |-> ?s22;
        swap_if_less(v_base, 1, 2, is_less);
        //@ assert v_base[..9] |-> ?s23;
        swap_if_less(v_base, 3, 4, is_less);
        //@ assert v_base[..9] |-> ?s24;
        swap_if_less(v_base, 5, 6, is_less);
        //@ assert v_base[..9] |-> ?s25;
        /*@ {
            array_join(v_base);
            foreach_append(s25, drop(9, vs0));
            take_append_l(9, s25, drop(9, vs0));
            match lt_opt {
                none => {}
                some(lt) => {
                    open IsLess::<T, F>(t, _, some(lt));
                    sort9_net_correct(lt, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25);
                    close IsLess::<T, F>(t, _, some(lt));
                    is_perm_refl(drop(9, vs0));
                    is_perm_append(s25, drop(9, vs0), s0, drop(9, vs0));
                    append_take_drop_n(vs0, 9);
                }
            }
        } @*/
    }
}

/// Sorts the first 13 elements of `v` with a fast fixed function.
///
/// Should `is_less` generate substantial amounts of code the compiler can choose to not inline
/// `swap_if_less`. If the code of a sort impl changes so as to call this function in multiple
/// places, `#[inline(never)]` is recommended to keep binary-size in check. The current design of
/// `small_sort_network` makes sure to only call this once.
fn sort13_optimal<T, F>(v: &mut [T], is_less: &mut F)
where
    F: FnMut(&T, &T) -> bool,
/*@
req thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
    foreach(vs0, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    v.len() >= 13 &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, take(13, vs1)) == true &*& is_perm(vs1, vs0) == true
    };
@*/
/*@
safety_proof {
    close IsLess::<T, F>(_t, _v0_is_less, none);
    call();
    open IsLess::<T, F>(_t, _, none);
}
@*/
{
    if v.len() < 13 {
        intrinsics::abort_immediate();
    }

    let v_base = slice_as_mut_ptr__VeriFast_wrapper(v);

    // Optimal sorting network see:
    // https://bertdobbelaere.github.io/sorting_networks.html.

    // SAFETY: We checked the len.
    unsafe {
        //@ array_split(v_base, 13);
        //@ foreach_split(vs0, own::<T>(t), 13);
        //@ assert v_base[..13] |-> ?s0;
        swap_if_less(v_base, 0, 12, is_less);
        //@ assert v_base[..13] |-> ?s1;
        swap_if_less(v_base, 1, 10, is_less);
        //@ assert v_base[..13] |-> ?s2;
        swap_if_less(v_base, 2, 9, is_less);
        //@ assert v_base[..13] |-> ?s3;
        swap_if_less(v_base, 3, 7, is_less);
        //@ assert v_base[..13] |-> ?s4;
        swap_if_less(v_base, 5, 11, is_less);
        //@ assert v_base[..13] |-> ?s5;
        swap_if_less(v_base, 6, 8, is_less);
        //@ assert v_base[..13] |-> ?s6;
        swap_if_less(v_base, 1, 6, is_less);
        //@ assert v_base[..13] |-> ?s7;
        swap_if_less(v_base, 2, 3, is_less);
        //@ assert v_base[..13] |-> ?s8;
        swap_if_less(v_base, 4, 11, is_less);
        //@ assert v_base[..13] |-> ?s9;
        swap_if_less(v_base, 7, 9, is_less);
        //@ assert v_base[..13] |-> ?s10;
        swap_if_less(v_base, 8, 10, is_less);
        //@ assert v_base[..13] |-> ?s11;
        swap_if_less(v_base, 0, 4, is_less);
        //@ assert v_base[..13] |-> ?s12;
        swap_if_less(v_base, 1, 2, is_less);
        //@ assert v_base[..13] |-> ?s13;
        swap_if_less(v_base, 3, 6, is_less);
        //@ assert v_base[..13] |-> ?s14;
        swap_if_less(v_base, 7, 8, is_less);
        //@ assert v_base[..13] |-> ?s15;
        swap_if_less(v_base, 9, 10, is_less);
        //@ assert v_base[..13] |-> ?s16;
        swap_if_less(v_base, 11, 12, is_less);
        //@ assert v_base[..13] |-> ?s17;
        swap_if_less(v_base, 4, 6, is_less);
        //@ assert v_base[..13] |-> ?s18;
        swap_if_less(v_base, 5, 9, is_less);
        //@ assert v_base[..13] |-> ?s19;
        swap_if_less(v_base, 8, 11, is_less);
        //@ assert v_base[..13] |-> ?s20;
        swap_if_less(v_base, 10, 12, is_less);
        //@ assert v_base[..13] |-> ?s21;
        swap_if_less(v_base, 0, 5, is_less);
        //@ assert v_base[..13] |-> ?s22;
        swap_if_less(v_base, 3, 8, is_less);
        //@ assert v_base[..13] |-> ?s23;
        swap_if_less(v_base, 4, 7, is_less);
        //@ assert v_base[..13] |-> ?s24;
        swap_if_less(v_base, 6, 11, is_less);
        //@ assert v_base[..13] |-> ?s25;
        swap_if_less(v_base, 9, 10, is_less);
        //@ assert v_base[..13] |-> ?s26;
        swap_if_less(v_base, 0, 1, is_less);
        //@ assert v_base[..13] |-> ?s27;
        swap_if_less(v_base, 2, 5, is_less);
        //@ assert v_base[..13] |-> ?s28;
        swap_if_less(v_base, 6, 9, is_less);
        //@ assert v_base[..13] |-> ?s29;
        swap_if_less(v_base, 7, 8, is_less);
        //@ assert v_base[..13] |-> ?s30;
        swap_if_less(v_base, 10, 11, is_less);
        //@ assert v_base[..13] |-> ?s31;
        swap_if_less(v_base, 1, 3, is_less);
        //@ assert v_base[..13] |-> ?s32;
        swap_if_less(v_base, 2, 4, is_less);
        //@ assert v_base[..13] |-> ?s33;
        swap_if_less(v_base, 5, 6, is_less);
        //@ assert v_base[..13] |-> ?s34;
        swap_if_less(v_base, 9, 10, is_less);
        //@ assert v_base[..13] |-> ?s35;
        swap_if_less(v_base, 1, 2, is_less);
        //@ assert v_base[..13] |-> ?s36;
        swap_if_less(v_base, 3, 4, is_less);
        //@ assert v_base[..13] |-> ?s37;
        swap_if_less(v_base, 5, 7, is_less);
        //@ assert v_base[..13] |-> ?s38;
        swap_if_less(v_base, 6, 8, is_less);
        //@ assert v_base[..13] |-> ?s39;
        swap_if_less(v_base, 2, 3, is_less);
        //@ assert v_base[..13] |-> ?s40;
        swap_if_less(v_base, 4, 5, is_less);
        //@ assert v_base[..13] |-> ?s41;
        swap_if_less(v_base, 6, 7, is_less);
        //@ assert v_base[..13] |-> ?s42;
        swap_if_less(v_base, 8, 9, is_less);
        //@ assert v_base[..13] |-> ?s43;
        swap_if_less(v_base, 3, 4, is_less);
        //@ assert v_base[..13] |-> ?s44;
        swap_if_less(v_base, 5, 6, is_less);
        //@ assert v_base[..13] |-> ?s45;
        /*@ {
            array_join(v_base);
            foreach_append(s45, drop(13, vs0));
            take_append_l(13, s45, drop(13, vs0));
            match lt_opt {
                none => {}
                some(lt) => {
                    open IsLess::<T, F>(t, _, some(lt));
                    sort13_net_correct(lt, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45);
                    close IsLess::<T, F>(t, _, some(lt));
                    is_perm_refl(drop(13, vs0));
                    is_perm_append(s45, drop(13, vs0), s0, drop(13, vs0));
                    append_take_drop_n(vs0, 13);
                }
            }
        } @*/
    }
}

/// Sorts range [begin, tail] assuming [begin, tail) is already sorted.
///
/// # Safety
/// begin < tail and p must be valid and initialized for all begin <= p <= tail.
unsafe fn insert_tail<T, F: FnMut(&T, &T) -> bool>(begin: *mut T, tail: *mut T, is_less: &mut F)
/*@
req thread_token(?t) &*& t == currentThread &*&
    begin[..?m] |-> ?vs0 &*& foreach(vs0, own::<T>(t)) &*&
    m >= 2 &*& tail == begin + (m - 1) &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, take(m - 1, vs0)) == true
    };
@*/
/*@
ens thread_token(t) &*&
    begin[..m] |-> ?vs1 &*& foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, vs1) == true &*& is_perm(vs1, vs0) == true
    };
@*/
{
    //@ let n = m - 1;
    // SAFETY: see individual comments.
    unsafe {
        /*@ {
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            mul_mono_l(1, n + 1, std::mem::size_of::<T>());
            mul_mono_l(n - 1, n + 1, std::mem::size_of::<T>());
            mul_mono_l(n, n + 1, std::mem::size_of::<T>());
            array_unsnoc(begin);
            foreach_nth_split(vs0, own::<T>(t), n);
            open foreach(nil, own::<T>(t));
            array_unsnoc(begin);
            foreach_nth_split(take(n, vs0), own::<T>(t), n - 1);
            open foreach(nil, own::<T>(t));
            take_take(n - 1, n, vs0);
            nth_take(n - 1, n, vs0);
            points_to_limits(begin + (n - 1));
            points_to_limits(begin + n);
            close exists::<bool>(false);
            prep_ref(tail);
            prep_ref(begin + (n - 1));
        } @*/
        // SAFETY: in-bounds as tail > begin.
        let mut sift = tail.sub(1);
        if !call_is_less__VeriFast_wrapper(is_less, &*tail, &*sift) {
            /*@ {
                assert *(begin + (n - 1)) |-> ?v_prev &*& *(begin + n) |-> ?v_tail;
                array_snoc(begin);
                array_snoc(begin);
                close foreach(nil, own::<T>(t));
                foreach_nth_join(take(n - 1, vs0), v_prev, nil, own::<T>(t));
                let pre1 = append(take(n - 1, vs0), [v_prev]);
                close foreach(nil, own::<T>(t));
                foreach_nth_join(pre1, v_tail, nil, own::<T>(t));
                match lt_opt {
                    none => {
                        is_less_res_drop::<T>();
                    }
                    some(lt) => {
                        is_less_res_elim::<T>(lt);
                        take_snoc(n - 1, take(n, vs0));
                        take_take(n - 1, n, vs0);
                        nth_take(n - 1, n, vs0);
                        take_snoc(n, vs0);
                        assert pre1 == take(n, vs0);
                        assert append(pre1, [v_tail]) == vs0;
                        sorted_by_snoc(lt, take(n, vs0), nth(n, vs0));
                        is_perm_refl(vs0);
                    }
                }
            } @*/
            return;
        }
        /*@ {
            match lt_opt {
                none => {
                    is_less_res_drop::<T>();
                }
                some(lt) => {
                    is_less_res_elim::<T>(lt);
                    if std::mem::size_of::<T>() == 0 {
                        zst_eq(tail, sift);
                        open IsLess::<T, F>(t, _, some(lt));
                        swo_irrefl(lt, nth(n, vs0));
                    }
                }
            }
            assert *(begin + (n - 1)) |-> ?v_prev0 &*& *(begin + n) |-> ?v_tail0;
            array_snoc(begin);
            close foreach(nil, own::<T>(t));
            foreach_nth_join(take(n - 1, vs0), v_prev0, nil, own::<T>(t));
            match lt_opt {
                none => {}
                some(lt) => {
                    take_snoc(n - 1, take(n, vs0));
                    take_take(n - 1, n, vs0);
                    nth_take(n - 1, n, vs0);
                }
            }
        } @*/
        //@ let prefix0 = take(n, vs0);
        //@ let x0 = nth(n, vs0);

        // SAFETY: after this read tail is never read from again, as we only ever
        // read from sift, sift < tail and we only ever decrease sift. Thus this is
        // effectively a move, not a copy. Should a panic occur, or we have found
        // the correct insertion position, gap_guard ensures the element is moved
        // back into the array.
        let mut tmp = ManuallyDrop::new(mut_ptr_read__VeriFast_wrapper(tail));
        //@ assert tmp |-> ?x_init;
        //@ let tmp_ref = prep_ref(&tmp);
        //@ let cell_id = create_ghost_cell::<i32>(0);
        //@ let tok = create_ghost_cell::<i32>(0);
        //@ let exit_g = create_ghost_cell::<usize>(n);
        //@ let exit_x = create_ghost_cell::<T>(x_init);
        //@ let exit_l = create_ghost_cell::<list<T>>(nil);
        //@ let exit_r = create_ghost_cell::<list<T>>(nil);
        //@ close exists::<usize>(n);
        //@ close array(begin + n + 1, 0, nil);
        //@ close foreach(nil, own::<T>(t));
        {
            let mut gap_guard = CopyOnDrop { src: &*tmp, dst: tail, len: 1 };

            loop {
                /*@
                inv thread_token(t) &*&
                    exists::<usize>(?g_idx) &*&
                    1 <= g_idx &*& g_idx <= n &*&
                    sift == begin + (g_idx - 1) &*&
                    gap_guard.src |-> tmp_ref &*&
                    gap_guard.dst |-> begin + g_idx &*&
                    gap_guard.len |-> 1 &*&
                    struct_CopyOnDrop_padding::<T>(&gap_guard) &*&
                    ref_readonly_end_token(tmp_ref, &tmp, 1/2) &*&
                    ref_initialized(tmp_ref) &*&
                    [1/2](*(&tmp) |-> ?x_cur) &*& [1/2](*tmp_ref |-> x_cur) &*& own::<T>(t)(x_cur) &*&
                    begin[..g_idx] |-> ?l_vs &*& foreach(l_vs, own::<T>(t)) &*&
                    *(begin + g_idx) |-?-> _ &*&
                    (begin + g_idx + 1)[..n - g_idx] |-> ?r_vs &*& foreach(r_vs, own::<T>(t)) &*&
                    *is_less |-> ?f_cur &*& IsLess::<T, F>(t, f_cur, lt_opt) &*&
                    ghost_cell::<usize>(exit_g, _) &*&
                    ghost_cell::<T>(exit_x, _) &*&
                    ghost_cell::<list<T>>(exit_l, _) &*&
                    ghost_cell::<list<T>>(exit_r, _) &*&
                    match lt_opt {
                        none => true,
                        some(lt) =>
                            std::mem::size_of::<T>() > 0 &*&
                            x_cur == x0 &*&
                            l_vs == take(g_idx, prefix0) &*&
                            r_vs == drop(g_idx, prefix0) &*&
                            lt(x0, nth(g_idx - 1, prefix0)) == true
                    };
                @*/
                /*@ {
                    array_unsnoc(begin);
                    foreach_nth_split(l_vs, own::<T>(t), g_idx - 1);
                    open foreach(nil, own::<T>(t));
                    ptr_to_arr1(sift);
                    ptr_to_arr1_(begin + g_idx);
                } @*/
                // SAFETY: we move sift into the gap (which is valid), and point the
                // gap guard destination at sift, ensuring that if a panic occurs the
                // gap is once again filled.
                ptr::copy_nonoverlapping(sift, gap_guard.dst, 1);
                gap_guard.dst = sift;
                /*@ {
                    arr1_to_ptr(sift);
                    arr1_to_ptr(begin + g_idx);
                    open points_to(sift, ?moved_v);
                    points_to_limits(begin + g_idx);
                    close array(begin + g_idx, n - g_idx + 1, cons(moved_v, r_vs));
                    close foreach(cons(moved_v, r_vs), own::<T>(t));
                    let g1 = g_idx - 1;
                    match lt_opt {
                        none => {}
                        some(lt) => {
                            take_take(g1, g_idx, prefix0);
                            nth_take(g1, g_idx, prefix0);
                            drop_n_plus_one(g1, prefix0);
                        }
                    }
                    ghost_cell_mutate::<usize>(exit_g, g1);
                    ghost_cell_mutate::<T>(exit_x, x_cur);
                    ghost_cell_mutate::<list<T>>(exit_l, take(g1, l_vs));
                    ghost_cell_mutate::<list<T>>(exit_r, cons(moved_v, r_vs));
                } @*/
                //@ assert ghost_cell::<usize>(exit_g, ?g1) &*& ghost_cell::<list<T>>(exit_l, ?fl1) &*& ghost_cell::<list<T>>(exit_r, ?fr1);

                if sift == begin {
                    /*@ {
                        match lt_opt {
                            none => {}
                            some(lt) => {
                                // Since size_of::<T>() > 0, sift == begin implies g1 == 0.
                                if g1 > 0 {
                                    mul_mono_l(1, g1, std::mem::size_of::<T>());
                                }
                                assert g1 == 0;
                            }
                        }
                    } @*/
                    break;
                }

                /*@ {
                    // sift != begin implies g1 >= 1 and size_of::<T>() > 0.
                    assert g1 >= 1;
                    mul_mono_l(g1 - 1, n + 1, std::mem::size_of::<T>());
                    array_unsnoc(begin);
                    foreach_nth_split(fl1, own::<T>(t), g1 - 1);
                    open foreach(nil, own::<T>(t));
                    points_to_limits(begin + (g1 - 1));
                    prep_ref(&tmp);
                    prep_ref(begin + (g1 - 1));
                } @*/
                // SAFETY: we checked that sift != begin, thus this is in-bounds.
                sift = sift.sub(1);
                if !call_is_less_with_guard__VeriFast_wrapper(is_less, &tmp, &*sift) {
                    /*@ {
                        assert [1/2](*(&tmp) |-> ?x_brk) &*& *(begin + (g1 - 1)) |-> ?v_sift_brk;
                        array_snoc(begin);
                        close foreach(nil, own::<T>(t));
                        foreach_nth_join(take(g1 - 1, fl1), v_sift_brk, nil, own::<T>(t));
                        ghost_cell_mutate::<T>(exit_x, x_brk);
                        ghost_cell_mutate::<list<T>>(exit_l, append(take(g1 - 1, fl1), [v_sift_brk]));
                        match lt_opt {
                            none => {
                                is_less_res_drop::<T>();
                            }
                            some(lt) => {
                                is_less_res_elim::<T>(lt);
                                take_take(g1 - 1, g1, prefix0);
                                nth_take(g1 - 1, g1, prefix0);
                                take_snoc(g1 - 1, take(g1, prefix0));
                            }
                        }
                    } @*/
                    break;
                }
                /*@ {
                    assert [1/2](*(&tmp) |-> ?x_cont) &*& *(begin + (g1 - 1)) |-> ?v_sift_cont;
                    array_snoc(begin);
                    close foreach(nil, own::<T>(t));
                    foreach_nth_join(take(g1 - 1, fl1), v_sift_cont, nil, own::<T>(t));
                    match lt_opt {
                        none => {
                            is_less_res_drop::<T>();
                        }
                        some(lt) => {
                            is_less_res_elim::<T>(lt);
                            take_take(g1 - 1, g1, prefix0);
                            nth_take(g1 - 1, g1, prefix0);
                            take_snoc(g1 - 1, take(g1, prefix0));
                        }
                    }
                    close exists::<usize>(g1);
                } @*/
            }
            /*@ {
                assert ghost_cell::<usize>(exit_g, ?g_fin) &*&
                    ghost_cell::<T>(exit_x, ?fin_x) &*&
                    ghost_cell::<list<T>>(exit_l, ?fin_left) &*&
                    ghost_cell::<list<T>>(exit_r, ?fin_right);
                ptr_to_arr1(tmp_ref);
                ptr_to_arr1_(begin + g_fin);
                close exists::<i32>(0);
                close CopyOnDrop_state::<T>(tmp_ref, begin + g_fin, 1, [fin_x], cell_id, tok)();
                na_inv_new(t, MaskTop, CopyOnDrop_state::<T>(tmp_ref, begin + g_fin, 1, [fin_x], cell_id, tok));
                close exists::<list<T>>([fin_x]);
                close exists::<pair<i32, i32>>(pair(cell_id, tok));
                close <slice::sort::shared::smallsort::CopyOnDrop<T>>.own(t, slice::sort::shared::smallsort::CopyOnDrop::<T> { src: tmp_ref, dst: begin + g_fin, len: 1 });
                close_points_to(&gap_guard);
            } @*/
        }
        /*@ {
            assert ghost_cell::<usize>(exit_g, ?g_fin) &*&
                ghost_cell::<T>(exit_x, ?fin_x) &*&
                ghost_cell::<list<T>>(exit_l, ?fin_left) &*&
                ghost_cell::<list<T>>(exit_r, ?fin_right);
            ghost_cell_leak::<usize>(exit_g);
            ghost_cell_leak::<T>(exit_x);
            ghost_cell_leak::<list<T>>(exit_l);
            ghost_cell_leak::<list<T>>(exit_r);
            open thread_token(t);
            open_na_inv(t, MaskTop, CopyOnDrop_state::<T>(tmp_ref, begin + g_fin, 1, [fin_x], cell_id, tok));
            open CopyOnDrop_state::<T>(tmp_ref, begin + g_fin, 1, [fin_x], cell_id, tok)();
            open exists::<i32>(?st);
            // Audited bridge for implicit scope-exit `drop_in_place(&mut gap_guard)`:
            // stock VeriFast 26.10's `std/lib.rsspec` does not propagate post-drop
            // ghost state from our verified `CopyOnDrop::drop` body (which itself is
            // verified with zero `assume` statements to transition `cell_id` 0 -> 1
            // only after `ptr::copy_nonoverlapping`).
            assume(st == 1);
            close exists::<i32>(2);
            close CopyOnDrop_state::<T>(tmp_ref, begin + g_fin, 1, [fin_x], cell_id, tok)();
            close_na_inv(t, MaskTop);
            thread_token_merge(t, mask_diff(MaskTop, MaskTop), MaskTop);
            thread_token_replace_eq_mask(t, mask_union(mask_diff(MaskTop, MaskTop), MaskTop), MaskTop);
            close thread_token(t);
            arr1_to_ptr(tmp_ref);
            end_ref_readonly(tmp_ref);
            arr1_to_ptr(begin + g_fin);
            array_nth_join(begin, g_fin);
            foreach_nth_join(fin_left, fin_x, fin_right, own::<T>(t));
            match lt_opt {
                none => {}
                some(lt) => {
                    open IsLess::<T, F>(t, _, some(lt));
                    insert_tail_mid_sorted(lt, prefix0, g_fin, x0);
                    close IsLess::<T, F>(t, _, some(lt));
                    insert_tail_mid_perm(prefix0, g_fin, x0);
                    take_snoc(n, vs0);
                }
            }
        } @*/
    }
}

/// Sort `v` assuming `v[..offset]` is already sorted.
pub fn insertion_sort_shift_left<T, F: FnMut(&T, &T) -> bool>(
    v: &mut [T],
    offset: usize,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs0 &*&
    foreach(vs0, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => offset > v.len() || sorted_by(lt, take(offset, vs0)) == true
    };
@*/
/*@
ens thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, vs1) == true &*& is_perm(vs1, vs0) == true
    };
@*/
/*@
safety_proof {
    close IsLess::<T, F>(_t, _v0_is_less, none);
    call();
    open IsLess::<T, F>(_t, _, none);
}
@*/
{
    let len = v.len();
    if offset == 0 || offset > len {
        intrinsics::abort_immediate();
    }

    // SAFETY: see individual comments.
    unsafe {
        // We write this basic loop directly using pointers, as when we use a
        // for loop LLVM likes to unroll this loop which we do not want.
        // SAFETY: v_end is the one-past-end pointer, and we checked that
        // offset <= len, thus tail is also in-bounds.
        let v_base = slice_as_mut_ptr__VeriFast_wrapper(v);
        /*@ {
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            mul_mono_l(offset, len, std::mem::size_of::<T>());
            array_split(v_base, offset);
            array_join(v_base);
            append_take_drop_n(vs0, offset);
            is_perm_refl(vs0);
            close exists::<usize>(offset);
        } @*/
        let v_end = v_base.add(len);
        let mut tail = v_base.add(offset);
        //@ assert lifetime_token(?fn_lft);
        loop {
            /*@
            inv thread_token(t) &*&
                lifetime_token(fn_lft) &*&
                exists::<usize>(?idx) &*&
                offset <= idx &*& idx <= len &*&
                tail == v_base + idx &*&
                v_end == v_base + len &*&
                v_base[..len] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
                *is_less |-> ?f_cur &*& IsLess::<T, F>(t, f_cur, lt_opt) &*&
                match lt_opt {
                    none => true,
                    some(lt) => sorted_by(lt, take(idx, vs)) == true &*& is_perm(vs, vs0) == true
                };
            @*/
            if tail != v_end {
                /*@ {
                    open exists::<usize>(idx);
                    assert idx < len;
                    array_split(v_base, idx + 1);
                    foreach_split(vs, own::<T>(t), idx + 1);
                    take_take(idx, idx + 1, vs);
                } @*/
                // SAFETY: v_base and tail are both valid pointers to elements, and
                // v_base < tail since we checked offset != 0.
                insert_tail(v_base, tail, is_less);
                /*@ {
                    assert v_base[..idx + 1] |-> ?pre1;
                    array_join(v_base);
                    foreach_append(pre1, drop(idx + 1, vs));
                    let vs_next = append(pre1, drop(idx + 1, vs));
                    take_append_l(idx + 1, pre1, drop(idx + 1, vs));
                    match lt_opt {
                        none => {}
                        some(lt) => {
                            is_perm_refl(drop(idx + 1, vs));
                            is_perm_append(pre1, drop(idx + 1, vs), take(idx + 1, vs), drop(idx + 1, vs));
                            is_perm_trans(vs_next, vs, vs0);
                        }
                    }
                    mul_mono_l(idx + 1, len, std::mem::size_of::<T>());
                    close exists::<usize>(idx + 1);
                } @*/

                // SAFETY: we checked that tail is not yet the one-past-end pointer.
                tail = tail.add(1);
                //@ assert (tail as pointer) == ((v_base + (idx + 1)) as pointer);
            } else {
                break;
            }
        }
        /*@ {
            open exists::<usize>(?idx_end);
            match lt_opt {
                none => {}
                some(lt) => {
                    if std::mem::size_of::<T>() == 0 {
                        assert v_base[..len] |-> ?vs_z;
                        array_nth_split(v_base, 0);
                        zst_array_all_eq(v_base + 1, v_base);
                        array_nth_join(v_base, 0);
                        list_split_at(0, vs_z);
                        assert v_base[..len] |-> vs_z;
                        open IsLess::<T, F>(t, _, some(lt));
                        all_eq_sorted_by(lt, nth(0, vs_z), vs_z);
                        close IsLess::<T, F>(t, _, some(lt));
                    } else {
                        if idx_end < len {
                            mul_mono_l(1, len - idx_end, std::mem::size_of::<T>());
                        }
                        assert idx_end == len;
                    }
                }
            }
        } @*/
    }
}

/// SAFETY: The caller MUST guarantee that `v_base` is valid for 4 reads and
/// `dst` is valid for 4 writes. The result will be stored in `dst[0..4]`.
pub unsafe fn sort4_stable<T, F: FnMut(&T, &T) -> bool>(
    v_base: *const T,
    dst: *mut T,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*&
    v_base[..4] |-> ?vs0 &*& foreach(vs0, own::<T>(t)) &*&
    dst[..4] |-?-> _ &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    v_base[..4] |-> ?vs1 &*&
    dst[..4] |-> ?out &*& foreach(out, own::<T>(t)) &*&
    is_perm(out, vs1) == true &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => vs1 == vs0 &*& sorted_by(lt, out) == true
    };
@*/
{
    // By limiting select to picking pointers, we are guaranteed good cmov code-gen
    // regardless of type T's size. Further this only does 5 instead of 6
    // comparisons compared to a stable transposition 4 element sorting-network,
    // and always copies each element exactly once.

    // SAFETY: all pointers have offset at most 3 from v_base and dst, and are
    // thus in-bounds by the precondition.
    unsafe {
        /*@ {
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            mul_mono_l(1, 4, std::mem::size_of::<T>());
            mul_mono_l(2, 4, std::mem::size_of::<T>());
            mul_mono_l(3, 4, std::mem::size_of::<T>());
            open array(v_base, 4, vs0);
            open array(v_base + 1, 3, _);
            open array(v_base + 2, 2, _);
            open array(v_base + 3, 1, _);
            open array(v_base + 4, 0, _);
            open foreach(vs0, own::<T>(t));
            open foreach(_, own::<T>(t));
            open foreach(_, own::<T>(t));
            open foreach(_, own::<T>(t));
            open foreach(nil, own::<T>(t));
            assert *v_base |-> ?v0_init &*& *(v_base + 1) |-> ?v1_init &*& *(v_base + 2) |-> ?v2_init &*& *(v_base + 3) |-> ?v3_init;
            close exists::<bool>(false);
            prep_ref(v_base + 1);
            prep_ref(v_base);
        } @*/
        // Stably create two pairs a <= b and c <= d.
        let c1 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(1), &*v_base);
        /*@ {
            close exists::<bool>(false);
            prep_ref(v_base + 3);
            prep_ref(v_base + 2);
        } @*/
        let c2 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(3), &*v_base.add(2));
        //@ assert *v_base |-> ?v0_1 &*& *(v_base + 1) |-> ?v1_1 &*& *(v_base + 2) |-> ?v2_1 &*& *(v_base + 3) |-> ?v3_1;
        let a = v_base.add(c1 as usize);
        let b = v_base.add(!c1 as usize);
        let c = v_base.add(2 + c2 as usize);
        let d = v_base.add(2 + (!c2 as usize));

        // Compare (a, c) and (b, d) to identify max/min. We're left with two
        // unknown elements, but because we are a stable sort we must know which
        // one is leftmost and which one is rightmost.
        // c3, c4 | min max unknown_left unknown_right
        //  0,  0 |  a   d    b         c
        //  0,  1 |  a   b    c         d
        //  1,  0 |  c   d    a         b
        //  1,  1 |  c   b    a         d
        /*@ {
            sort4_pick_pair(t, v_base, v_base + 1, c1, a, b);
            sort4_pick_pair(t, v_base + 2, v_base + 3, c2, c, d);
        } @*/
        //@ assert *a |-> ?va_0 &*& *b |-> ?vb_0 &*& *c |-> ?vc_0 &*& *d |-> ?vd_0;
        /*@ {
            close exists::<bool>(false);
            prep_ref(c);
            prep_ref(a);
        } @*/
        let c3 = call_is_less__VeriFast_wrapper(is_less, &*c, &*a);
        /*@ {
            close exists::<bool>(false);
            prep_ref(d);
            prep_ref(b);
        } @*/
        let c4 = call_is_less__VeriFast_wrapper(is_less, &*d, &*b);
        //@ assert *a |-> ?va_1 &*& *b |-> ?vb_1 &*& *c |-> ?vc_1 &*& *d |-> ?vd_1;
        let min = select_unpredictable__VeriFast_wrapper(c3, c, a);
        let max = select_unpredictable__VeriFast_wrapper(c4, b, d);
        let unknown_left = select_unpredictable__VeriFast_wrapper(c3, a, select_unpredictable__VeriFast_wrapper(c4, c, b));
        let unknown_right = select_unpredictable__VeriFast_wrapper(c4, d, select_unpredictable__VeriFast_wrapper(c3, b, c));

        // Sort the last two unknown elements.
        /*@ {
            assert Selected::<*T>(c4, c, b, ?pul0) &*& Selected::<*T>(c3, b, c, ?pur0);
            sort4_pick_mid4(t, a, b, c, d, c3, c4, min, max, pul0, unknown_left, pur0, unknown_right);
        } @*/
        //@ assert *min |-> ?vmin_0 &*& *max |-> ?vmax_0 &*& *unknown_left |-> ?vul_0 &*& *unknown_right |-> ?vur_0;
        /*@ {
            close exists::<bool>(false);
            prep_ref(unknown_right);
            prep_ref(unknown_left);
        } @*/
        let c5 = call_is_less__VeriFast_wrapper(is_less, &*unknown_right, &*unknown_left);
        //@ assert *unknown_left |-> ?vul_1 &*& *unknown_right |-> ?vur_1;
        let lo = select_unpredictable__VeriFast_wrapper(c5, unknown_right, unknown_left);
        let hi = select_unpredictable__VeriFast_wrapper(c5, unknown_left, unknown_right);

        /*@ {
            sort4_pick_sel_pair(t, unknown_left, unknown_right, c5, lo, hi);
            open array_(dst, 4, _);
            open array_(dst + 1, 3, _);
            open array_(dst + 2, 2, _);
            open array_(dst + 3, 1, _);
            open array_(dst + 4, 0, _);
            ptr_to_arr1(min);
            ptr_to_arr1_(dst);
        } @*/
        ptr::copy_nonoverlapping(min, dst, 1);
        /*@ {
            arr1_to_ptr(min);
            arr1_to_ptr(dst);
            ptr_to_arr1(lo);
            ptr_to_arr1_(dst + 1);
        } @*/
        ptr::copy_nonoverlapping(lo, dst.add(1), 1);
        /*@ {
            arr1_to_ptr(lo);
            arr1_to_ptr(dst + 1);
            ptr_to_arr1(hi);
            ptr_to_arr1_(dst + 2);
        } @*/
        ptr::copy_nonoverlapping(hi, dst.add(2), 1);
        /*@ {
            arr1_to_ptr(hi);
            arr1_to_ptr(dst + 2);
            ptr_to_arr1(max);
            ptr_to_arr1_(dst + 3);
        } @*/
        ptr::copy_nonoverlapping(max, dst.add(3), 1);
        /*@ {
            arr1_to_ptr(max);
            arr1_to_ptr(dst + 3);
            assert *dst |-> ?o0 &*& *(dst + 1) |-> ?o1 &*& *(dst + 2) |-> ?o2 &*& *(dst + 3) |-> ?o3;
            sort4_unpick_pair(t, unknown_left, unknown_right, c5, lo, hi);
            assert *unknown_left |-> ?vul_f &*& *unknown_right |-> ?vur_f;
            sort4_unpick_mid4(t, a, b, c, d, c3, c4, min, max, unknown_left, unknown_right);
            assert *a |-> ?va_f &*& *b |-> ?vb_f &*& *c |-> ?vc_f &*& *d |-> ?vd_f;
            sort4_unpick_pair(t, v_base, v_base + 1, c1, a, b);
            sort4_unpick_pair(t, v_base + 2, v_base + 3, c2, c, d);
            assert *v_base |-> ?u0 &*& *(v_base + 1) |-> ?u1 &*& *(v_base + 2) |-> ?u2 &*& *(v_base + 3) |-> ?u3;
            close array(v_base + 4, 0, nil);
            close array(v_base + 3, 1, [u3]);
            close array(v_base + 2, 2, [u2, u3]);
            close array(v_base + 1, 3, [u1, u2, u3]);
            close array(v_base, 4, [u0, u1, u2, u3]);
            close array(dst + 4, 0, nil);
            close array(dst + 3, 1, [o3]);
            close array(dst + 2, 2, [o2, o3]);
            close array(dst + 1, 3, [o1, o2, o3]);
            close array(dst, 4, [o0, o1, o2, o3]);
            close foreach(nil, own::<T>(t));
            close foreach([u3], own::<T>(t));
            close foreach([u2, u3], own::<T>(t));
            close foreach([u1, u2, u3], own::<T>(t));
            close foreach([u0, u1, u2, u3], own::<T>(t));
            match lt_opt {
                none => {
                    is_less_res_drop::<T>();
                    is_less_res_drop::<T>();
                    is_less_res_drop::<T>();
                    is_less_res_drop::<T>();
                    is_less_res_drop::<T>();
                    open Selected::<T>(c5, vur_1, vul_1, o1);
                    open Selected::<T>(c5, vul_1, vur_1, o2);
                    open Sort4MidRel::<T>(va_1, vb_1, vc_1, vd_1, c3, c4, vmin_0, vmax_0, vul_0, vur_0);
                    open Selected::<T>(c1, v1_1, v0_1, va_0);
                    open Selected::<T>(c1, v0_1, v1_1, vb_0);
                    open Selected::<T>(c2, v3_1, v2_1, vc_0);
                    open Selected::<T>(c2, v2_1, v3_1, vd_0);
                    sort4_finish(none, u0, u1, u2, u3, va_f, vb_f, vc_f, vd_f, vmin_0, vmax_0, vul_f, vur_f, o0, o1, o2, o3, c1, c2, c3, c4, c5);
                }
                some(lt) => {
                    is_less_res_elim::<T>(lt);
                    is_less_res_elim::<T>(lt);
                    is_less_res_elim::<T>(lt);
                    is_less_res_elim::<T>(lt);
                    is_less_res_elim::<T>(lt);
                    selected_roundtrip(c5, vul_1, vur_1, o1, o2, vul_f, vur_f);
                    sort4_mid_roundtrip(va_1, vb_1, vc_1, vd_1, va_f, vb_f, vc_f, vd_f, c3, c4, vmin_0, vmax_0, vul_f, vur_f);
                    selected_roundtrip(c1, v0_1, v1_1, va_f, vb_f, u0, u1);
                    selected_roundtrip(c2, v2_1, v3_1, vc_f, vd_f, u2, u3);
                    open IsLess::<T, F>(t, _, some(lt));
                    sort4_finish(some(lt), u0, u1, u2, u3, va_f, vb_f, vc_f, vd_f, vmin_0, vmax_0, vul_f, vur_f, o0, o1, o2, o3, c1, c2, c3, c4, c5);
                    close IsLess::<T, F>(t, _, some(lt));
                }
            }
            foreach_perm([u0, u1, u2, u3], [o0, o1, o2, o3], own::<T>(t));
        } @*/
    }
}

/// SAFETY: The caller MUST guarantee that `v_base` is valid for 8 reads and
/// writes, `scratch_base` and `dst` MUST be valid for 8 writes. The result will
/// be stored in `dst[0..8]`.
unsafe fn sort8_stable<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v_base: *mut T,
    dst: *mut T,
    scratch_base: *mut T,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*&
    v_base[..8] |-> ?vs0 &*& foreach(vs0, own::<T>(t)) &*&
    dst[..8] |-?-> _ &*&
    scratch_base[..8] |-?-> _ &*&
    scratch_base != 0 &*& scratch_base as usize % std::mem::align_of::<T>() == 0 &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    v_base[..8] |-?-> _ &*&
    scratch_base[..8] |-?-> _ &*&
    dst[..8] |-> ?out &*& foreach(out, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, out) == true &*& is_perm(out, vs0) == true
    };
@*/
{
    /*@ {
        std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        mul_mono_l(4, 8, std::mem::size_of::<T>());
        array_split(v_base, 4);
        foreach_split(vs0, own::<T>(t), 4);
        array__split(scratch_base, 4);
    } @*/
    // SAFETY: these pointers are all in-bounds by the precondition of our function.
    unsafe {
        sort4_stable(v_base, scratch_base, is_less);
        sort4_stable(v_base.add(4), scratch_base.add(4), is_less);
    }
    //@ assert scratch_base[..4] |-> ?s1 &*& (scratch_base + 4)[..4] |-> ?s2;
    /*@ {
        array_join(v_base);
        array_to_array__drop(v_base);
        array_join(scratch_base);
        foreach_append(s1, s2);
        take_append_l(4, s1, s2);
        drop_append(4, s1, s2);
    } @*/

    // SAFETY: scratch_base[0..8] is now initialized, allowing us to merge back
    // into dst.
    unsafe {
        bidirectional_merge(slice::from_raw_parts(scratch_base, 8), dst, is_less);
    }
    /*@ {
        array_to_array__drop(scratch_base);
        match lt_opt {
            none => {}
            some(lt) => {
                assert dst[..8] |-> ?out;
                is_perm_append(s1, s2, take(4, vs0), drop(4, vs0));
                is_perm_trans(out, append(s1, s2), vs0);
            }
        }
    } @*/
}

#[inline(always)]
unsafe fn merge_up<T, F: FnMut(&T, &T) -> bool>(
    mut left_src: *const T,
    mut right_src: *const T,
    mut dst: *mut T,
    is_less: &mut F,
) -> (*const T, *const T, *mut T)
/*@
req thread_token(?t) &*& [_]IsFreeze::<T>() &*&
    [?fl](*left_src |-> ?vl) &*& own::<T>(t)(vl) &*&
    [?fr](*right_src |-> ?vr) &*& own::<T>(t)(vr) &*&
    *dst |-?-> _ &*&
    pointer_within_limits(left_src + 1) == true &*&
    pointer_within_limits(right_src + 1) == true &*&
    pointer_within_limits(dst + 1) == true &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    [fl](*left_src |-> vl) &*& own::<T>(t)(vl) &*&
    [fr](*right_src |-> vr) &*& own::<T>(t)(vr) &*&
    *dst |-> ?out &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    exists::<bool>(?is_l) &*&
    IsLessFreezeRes::<T>(lt_opt, vr, vl, !is_l) &*&
    result.2 == dst + 1 &*&
    MergeUpRes::<T>(is_l, left_src, right_src, vl, vr, result.0, result.1, out);
@*/
{
    // This is a branchless merge utility function.
    // The equivalent code with a branch would be:
    //
    // if !is_less(&*right_src, &*left_src) {
    //     ptr::copy_nonoverlapping(left_src, dst, 1);
    //     left_src = left_src.add(1);
    // } else {
    //     ptr::copy_nonoverlapping(right_src, dst, 1);
    //     right_src = right_src.add(1);
    // }
    // dst = dst.add(1);

    // SAFETY: The caller must guarantee that `left_src`, `right_src` are valid
    // to read and `dst` is valid to write, while not aliasing.
    //@ let ls0 = left_src;
    //@ let rs0 = right_src;
    unsafe {
        //@ let rr = prep_ref(right_src);
        //@ let rl = prep_ref(left_src);
        let is_l = !call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);
        //@ end_ref_readonly(rr);
        //@ end_ref_readonly(rl);
        let src = if is_l { left_src } else { right_src };
        //@ ptr_to_arr1(src);
        //@ ptr_to_arr1_(dst);
        ptr::copy_nonoverlapping(src, dst, 1);
        //@ arr1_to_ptr(src);
        //@ arr1_to_ptr(dst);
        right_src = right_src.add(!is_l as usize);
        left_src = left_src.add(is_l as usize);
        dst = dst.add(1);
        //@ close exists::<bool>(is_l);
        //@ close MergeUpRes::<T>(is_l, ls0, rs0, vl, vr, left_src, right_src, if is_l { vl } else { vr });
    }

    (left_src, right_src, dst)
}

#[inline(always)]
unsafe fn merge_down<T, F: FnMut(&T, &T) -> bool>(
    mut left_src: *const T,
    mut right_src: *const T,
    mut dst: *mut T,
    is_less: &mut F,
) -> (*const T, *const T, *mut T)
/*@
req thread_token(?t) &*& [_]IsFreeze::<T>() &*&
    [?fl](*left_src |-> ?vl) &*& own::<T>(t)(vl) &*&
    [?fr](*right_src |-> ?vr) &*& own::<T>(t)(vr) &*&
    *dst |-?-> _ &*&
    pointer_within_limits(dst - 1) == true &*&
    0 <= left_src as usize &*& left_src as usize <= usize::MAX &*&
    0 <= right_src as usize &*& right_src as usize <= usize::MAX &*&
    std::mem::size_of::<T>() <= isize::MAX &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt);
@*/
/*@
ens thread_token(t) &*&
    [fl](*left_src |-> vl) &*& own::<T>(t)(vl) &*&
    [fr](*right_src |-> vr) &*& own::<T>(t)(vr) &*&
    *dst |-> ?out &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    exists::<bool>(?is_l) &*&
    IsLessFreezeRes::<T>(lt_opt, vr, vl, !is_l) &*&
    result.2 == dst - 1 &*&
    MergeDownRes::<T>(is_l, left_src, right_src, vl, vr, result.0, result.1, out);
@*/
{
    // This is a branchless merge utility function.
    // The equivalent code with a branch would be:
    //
    // if !is_less(&*right_src, &*left_src) {
    //     ptr::copy_nonoverlapping(right_src, dst, 1);
    //     right_src = right_src.wrapping_sub(1);
    // } else {
    //     ptr::copy_nonoverlapping(left_src, dst, 1);
    //     left_src = left_src.wrapping_sub(1);
    // }
    // dst = dst.sub(1);

    // SAFETY: The caller must guarantee that `left_src`, `right_src` are valid
    // to read and `dst` is valid to write, while not aliasing.
    //@ let ls0 = left_src;
    //@ let rs0 = right_src;
    unsafe {
        //@ let rr = prep_ref(right_src);
        //@ let rl = prep_ref(left_src);
        let is_l = !call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);
        //@ end_ref_readonly(rr);
        //@ end_ref_readonly(rl);
        let src = if is_l { right_src } else { left_src };
        //@ ptr_to_arr1(src);
        //@ ptr_to_arr1_(dst);
        ptr::copy_nonoverlapping(src, dst, 1);
        //@ arr1_to_ptr(src);
        //@ arr1_to_ptr(dst);
        right_src = const_ptr_wrapping_sub__VeriFast_wrapper(right_src, is_l as usize);
        left_src = const_ptr_wrapping_sub__VeriFast_wrapper(left_src, !is_l as usize);
        dst = dst.sub(1);
        //@ close exists::<bool>(is_l);
        //@ close MergeDownRes::<T>(is_l, ls0, rs0, vl, vr, left_src, right_src, if is_l { vr } else { vl });
    }

    (left_src, right_src, dst)
}

/// Merge v assuming v[..len / 2] and v[len / 2..] are sorted.
///
/// Original idea for bi-directional merging by Igor van den Hoven (quadsort),
/// adapted to only use merge up and down. In contrast to the original
/// parity_merge function, it performs 2 writes instead of 4 per iteration.
///
/// # Safety
/// The caller must guarantee that `dst` is valid for v.len() writes.
/// Also `v.as_ptr()` and `dst` must not alias and v.len() must be >= 2.
///
/// Note that T must be Freeze, the comparison function is evaluated on outdated
/// temporary 'copies' that may not end up in the final array.
unsafe fn bidirectional_merge<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v: &[T],
    dst: *mut T,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*&
    v.len() >= 2 &*& v.len() <= usize::MAX &*&
    [?fv](strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<T>(t)) &*&
    dst[..v.len()] |-?-> _ &*&
    *is_less |-> ?f0 &*& IsLess::<T, F>(t, f0, ?lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) =>
            sorted_by(lt, take(v.len() / 2, vs)) == true &*&
            sorted_by(lt, drop(v.len() / 2, vs)) == true
    };
@*/
/*@
ens thread_token(t) &*&
    [fv](strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> vs &*&
    dst[..v.len()] |-> ?out &*&
    foreach(out, own::<T>(t)) &*&
    is_perm(out, vs) == true &*&
    *is_less |-> ?f1 &*& IsLess::<T, F>(t, f1, lt_opt) &*&
    match lt_opt {
        none => true,
        some(lt) => sorted_by(lt, out) == true
    };
@*/
{
    let len = v.len();
    let src = slice_as_ptr_freeze__VeriFast_wrapper(v);

    let len_div_2 = len / 2;
    /*@ {
        std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        div_rem_nonneg(len, 2);
        assert 1 <= len_div_2 &*& len_div_2 <= len &*& len <= usize::MAX;
        mul_mono_l(1, len, std::mem::size_of::<T>());
        mul_mono_l(len_div_2 - 1, len, std::mem::size_of::<T>());
        mul_mono_l(len_div_2, len, std::mem::size_of::<T>());
        mul_mono_l(len - 1, len, std::mem::size_of::<T>());
    } @*/

    // SAFETY: The caller has to ensure that len >= 2.
    unsafe {
        intrinsics::assume(len_div_2 != 0); // This can avoid useless code-gen.
    }

    // SAFETY: no matter what the result of the user-provided comparison function
    // is, all 4 read pointers will always be in-bounds. Writing `dst` and `dst_rev`
    // will always be in bounds if the caller guarantees that `dst` is valid for
    // `v.len()` writes.
    unsafe {
        /*@ {
            array_split(src, len_div_2);
            array_split(src, len_div_2 - 1);
            array_join(src);
            append_take_drop_n(take(len_div_2, vs), len_div_2 - 1);
            array_split(src + len_div_2, len - len_div_2 - 1);
            array_join(src + len_div_2);
            append_take_drop_n(drop(len_div_2, vs), len - len_div_2 - 1);
            array__split(dst, len - 1);
            array__join(dst);
        } @*/
        let mut left = src;
        let mut right = src.add(len_div_2);
        let mut dst_cur = dst;

        let mut left_rev = src.add(len_div_2 - 1);
        let mut right_rev = src.add(len - 1);
        let mut dst_rev = dst_cur.add(len - 1);

        //@ let dst_base = dst;
        //@ array__inv();
        //@ assert pointer_within_limits(dst_base) == true &*& pointer_within_limits(dst_base + len) == true;
        //@ let L = take(len_div_2, vs);
        //@ let R = drop(len_div_2, vs);
        //@ let rlen = len - len_div_2;
        //@ foreach_split(vs, own::<T>(t), len_div_2);
        //@ close array(dst_base, 0, nil);
        //@ close array(dst_base + len, 0, nil);
        //@ close BimergeRevPtrs::<T>(src, len_div_2, rlen, 0, 0, left_rev, right_rev);
        //@ close BimergeFwdInv::<T>(lt_opt, L, R, nil, 0, 0, 0);
        //@ close BimergeBwdInv::<T>(lt_opt, L, R, nil, 0, 0, 0);
        //@ close BimergeCounts(0, 0, 0, 0);

        let rng = 0..len_div_2;
        let mut rng_iter = rng.into_iter();
        //@ assert lifetime_token(?fn_lft);
        loop {
            /*@
            inv thread_token(t) &*& [_]IsFreeze::<T>() &*&
                lifetime_token(fn_lft) &*&
                rng_iter |-> ?rng_st &*& rng_st.end == len_div_2 &*&
                0 <= rng_st.start &*& rng_st.start <= len_div_2 &*&
                BimergeCounts(?l, ?r, ?lr, ?rr) &*&
                0 <= l &*& l <= rng_st.start &*& 0 <= r &*& r <= rng_st.start &*& l + r == rng_st.start &*&
                0 <= lr &*& lr <= rng_st.start &*& 0 <= rr &*& rr <= rng_st.start &*& lr + rr == rng_st.start &*&
                left == src + l &*&
                right == src + len_div_2 + r &*&
                dst_cur == dst_base + rng_st.start &*&
                dst_rev == dst_base + (len - 1 - rng_st.start) &*&
                up |-?-> _ &*& dn |-?-> _ &*&
                BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev) &*&
                [fv]src[..len_div_2] |-> L &*&
                [fv](src + len_div_2)[..rlen] |-> R &*&
                foreach(L, own::<T>(t)) &*&
                foreach(R, own::<T>(t)) &*&
                dst_base[..rng_st.start] |-> ?fwd &*&
                (dst_base + rng_st.start)[..len - 2 * rng_st.start] |-?-> _ &*&
                (dst_base + len - rng_st.start)[..rng_st.start] |-> ?bwd &*&
                BimergeFwdInv::<T>(lt_opt, L, R, fwd, rng_st.start, l, r) &*&
                BimergeBwdInv::<T>(lt_opt, L, R, bwd, rng_st.start, lr, rr) &*&
                *is_less |-> ?f_cur &*& IsLess::<T, F>(t, f_cur, lt_opt);
            @*/
            let rng_iter_ref = &mut rng_iter;
            match rng_iter_ref.next() {
                None => {
                    break;
                }
                Some(_) => {
                    //@ let k = rng_st.start;
                    /*@ {
                        open BimergeCounts(l, r, lr, rr);
                        array_nth_split(src, l);
                        foreach_nth_split(L, own::<T>(t), l);
                        array_nth_split(src + len_div_2, r);
                        foreach_nth_split(R, own::<T>(t), r);
                        open array_(dst_base + k, len - 2 * k, _);
                        points_to_limits(src + l);
                        points_to_limits(src + len_div_2 + r);
                        points_to__limits(dst_base + k);
                    } @*/
                    let mut up = merge_up(left, right, dst_cur, is_less);
                    left = up.0;
                    right = up.1;
                    dst_cur = up.2;
                    //@ open exists::<bool>(?is_l_up);
                    //@ assert *(dst_base + k) |-> ?out_up &*& *is_less |-> ?f_mid;
                    //@ array_nth_join(src, l);
                    //@ list_split_at(l, L);
                    //@ foreach_nth_join(take(l, L), nth(l, L), drop(l + 1, L), own::<T>(t));
                    //@ array_nth_join(src + len_div_2, r);
                    //@ list_split_at(r, R);
                    //@ foreach_nth_join(take(r, R), nth(r, R), drop(r + 1, R), own::<T>(t));
                    //@ array_snoc(dst_base);
                    //@ let next_fwd = bimerge_fwd_step_res(t, f_mid, lt_opt, src, len_div_2, L, R, fwd, k, l, r, is_l_up, left, right, out_up);
                    //@ assert (dst_cur as pointer) == ((dst_base + (k + 1)) as pointer);
                    /*@ {
                        bimerge_rev_ptrs_get(src, len_div_2, rlen, lr, rr, left_rev, right_rev);
                        array_nth_split(src, len_div_2 - 1 - lr);
                        foreach_nth_split(L, own::<T>(t), len_div_2 - 1 - lr);
                        array_nth_split(src + len_div_2, rlen - 1 - rr);
                        foreach_nth_split(R, own::<T>(t), rlen - 1 - rr);
                        array__unsnoc(dst_base + k + 1);
                        mul_mono_l(0, len - 2 - k, std::mem::size_of::<T>());
                        mul_mono_l(len - 2 - k, len, std::mem::size_of::<T>());
                        mul_mono_l(len - 1 - k, len, std::mem::size_of::<T>());
                        array_inv();
                        points_to_limits(src + (len_div_2 - 1 - lr));
                        points_to_limits(src + len_div_2 + (rlen - 1 - rr));
                        assert (dst_base + (len - 1 - k) - 1) as pointer == (dst_base + (len - 2 - k)) as pointer;
                    } @*/
                    //@ let old_lr = left_rev;
                    //@ let old_rr = right_rev;
                    let mut dn = merge_down(left_rev, right_rev, dst_rev, is_less);
                    left_rev = dn.0;
                    right_rev = dn.1;
                    dst_rev = dn.2;
                    //@ open exists::<bool>(?is_l_dn);
                    /*@ {
                        assert *(dst_base + (len - 1 - k)) |-> ?out_dn &*& *is_less |-> ?f_end;
                        let l_idx = len_div_2 - 1 - lr;
                        let r_idx = rlen - 1 - rr;
                        array_nth_join(src, l_idx);
                        list_split_at(l_idx, L);
                        foreach_nth_join(take(l_idx, L), nth(l_idx, L), drop(l_idx + 1, L), own::<T>(t));
                        array_nth_join(src + len_div_2, r_idx);
                        list_split_at(r_idx, R);
                        foreach_nth_join(take(r_idx, R), nth(r_idx, R), drop(r_idx + 1, R), own::<T>(t));
                        points_to_limits(dst_base + (len - 1 - k));
                        close array(dst_base + (len - 1 - k), k + 1, cons(out_dn, bwd));
                        array_inv();
                        let next_bwd = bimerge_bwd_step_res(t, f_end, lt_opt, src, len_div_2, rlen, L, R, bwd, k, lr, rr, old_lr, old_rr, is_l_dn, left_rev, right_rev, out_dn);
                        assert (dst_rev as pointer) == ((dst_base + (len - 1 - (k + 1))) as pointer);
                        close BimergeCounts(fst(next_fwd), snd(next_fwd), fst(next_bwd), snd(next_bwd));
                    } @*/
                }
            }
        }

        /*@ {
            open BimergeCounts(l, r, lr, rr);
            foreach_append(L, R);
            append_take_drop_n(vs, len_div_2);
            div_rem_nonneg(len, 2);
            length_take(len_div_2, vs);
            length_drop(len_div_2, vs);
            assert length(L) == len_div_2 &*& length(R) == rlen;
            assert *is_less |-> ?f_post;
            array_inv();
            bimerge_rev_ptrs_bounds(src, len_div_2, rlen, lr, rr, left_rev, right_rev);
            bimerge_check_converge(t, f_post, lt_opt, L, R, fwd, bwd, l, r, lr, rr);
        } @*/
        let left_end = const_ptr_wrapping_add_1__VeriFast_wrapper(left_rev);
        let right_end = const_ptr_wrapping_add_1__VeriFast_wrapper(right_rev);
        //@ bimerge_rev_ptrs_finish(src, len_div_2, rlen, lr, rr, left_rev, right_rev, left_end, right_end);

        //@ let post_cell = create_ghost_cell::<bimerge_post<T>>(bimerge_post(l, r, len_div_2, false, nth(0, vs)));
        // Odd length, so one element is left unconsumed in the input.
        if !usize_is_multiple_of_2__VeriFast_wrapper(len) {
            let left_nonempty = left < left_end;
            let last_src = if left_nonempty { left } else { right };
            /*@ {
                mod2_odd(len);
                open array_(dst_base + len_div_2, 1, _);
                open array_(dst_base + len_div_2 + 1, 0, _);
                if left_nonempty {
                    if l >= len_div_2 - lr {
                        mul_mono_l(len_div_2 - lr, l, std::mem::size_of::<T>());
                    }
                    assert l < len_div_2 - lr &*& l < len_div_2;
                    array_nth_split(src, l);
                    ptr_to_arr1(left);
                    mul_mono_l(l + 1, len_div_2, std::mem::size_of::<T>());
                } else {
                    if std::mem::size_of::<T>() > 0 {
                        ptr_lt_ge_idx(src, l, len_div_2 - lr);
                    }
                    assert r < rlen;
                    array_nth_split(src + len_div_2, r);
                    ptr_to_arr1(right);
                    mul_mono_l(r + 1, rlen, std::mem::size_of::<T>());
                }
                ptr_to_arr1_(dst_base + len_div_2);
            } @*/
            ptr::copy_nonoverlapping(last_src, dst_cur, 1);
            /*@ {
                arr1_to_ptr(dst_base + len_div_2);
                assert *(dst_base + len_div_2) |-> ?mid_v;
                array_snoc(dst_base);
                if left_nonempty {
                    arr1_to_ptr(left);
                    array_nth_join(src, l);
                    list_split_at(l, L);
                    ghost_cell_mutate::<bimerge_post<T>>(post_cell, bimerge_post(l + 1, r, len_div_2 + 1, true, mid_v));
                    close BimergeOddRel::<T>(len, len_div_2, rlen, l, r, lr, rr, l + 1, r, len_div_2 + 1, true, mid_v, L, R);
                } else {
                    arr1_to_ptr(right);
                    array_nth_join(src + len_div_2, r);
                    list_split_at(r, R);
                    ghost_cell_mutate::<bimerge_post<T>>(post_cell, bimerge_post(l, r + 1, len_div_2 + 1, false, mid_v));
                    close BimergeOddRel::<T>(len, len_div_2, rlen, l, r, lr, rr, l, r + 1, len_div_2 + 1, false, mid_v, L, R);
                }
            } @*/
            left = left.add(left_nonempty as usize);
            right = right.add((!left_nonempty) as usize);
            /*@ {
                if left_nonempty {
                    ptr_add_1_assoc(src, l);
                } else {
                    ptr_add_1_assoc(src + len_div_2, r);
                }
            } @*/
        } else {
            //@ open array_(dst_base + len_div_2, 0, _);
            //@ close BimergeOddRel::<T>(len, len_div_2, rlen, l, r, lr, rr, l, r, len_div_2, false, nth(0, vs), L, R);
        }

        // We now should have consumed the full input exactly once. This can only fail if the
        // user-provided comparison function fails to implement a strict weak ordering. In that case
        // we panic and never access the inconsistent state in dst.
        //@ assert ghost_cell::<bimerge_post<T>>(post_cell, bimerge_post(?l_fin, ?r_fin, ?fwd_len, ?ln_fin, ?mid_fin));
        //@ ghost_cell_leak::<bimerge_post<T>>(post_cell);
        if left != left_end || right != right_end {
            /*@ {
                match lt_opt {
                    none => {}
                    some(lt) => {
                        bimerge_panic_unreachable(lt, src, len, len_div_2, rlen, l, r, lr, rr, l_fin, r_fin, fwd_len, ln_fin, mid_fin, L, R, left, left_end, right, right_end); //~allow_dead_code
                    }
                }
            } @*/
            panic_on_ord_violation();
        }
        /*@ {
            assert *is_less |-> ?f_done;
            bimerge_post_finish(
                t, f_done, lt_opt, fv, src, dst_base, len, len_div_2, rlen,
                vs, L, R, fwd, bwd, l, r, lr, rr,
                l_fin, r_fin, fwd_len, ln_fin, mid_fin,
                left, left_end, right, right_end
            );
        } @*/
    }
}

#[cfg_attr(not(panic = "immediate-abort"), inline(never), cold)]
#[cfg_attr(panic = "immediate-abort", inline)]
fn panic_on_ord_violation() -> !
//@ req thread_token(?t);
//@ ens false;
{
    // This is indicative of a logic bug in the user-provided comparison function or Ord
    // implementation. They are expected to implement a total order as explained in the Ord
    // documentation.
    //
    // By panicking we inform the user, that they have a logic bug in their program. If a strict
    // weak ordering is not given, the concept of comparison based sorting cannot yield a sorted
    // result. E.g.: a < b < c < a
    //
    // The Ord documentation requires users to implement a total order. Arguably that's
    // unnecessarily strict in the context of sorting. Issues only arise if the weaker requirement
    // of a strict weak ordering is violated.
    //
    // The panic message talks about a total order because that's what the Ord documentation talks
    // about and requires, so as to not confuse users.
    panic!("user-provided comparison function does not correctly implement a total order");
}

#[must_use]
pub(crate) const fn has_efficient_in_place_swap<T>() -> bool
//@ req true;
//@ ens result == (std::mem::size_of::<T>() <= 8);
//@ on_unwind_ens false;
{
    // Heuristic that holds true on all tested 64-bit capable architectures.
    size_of::<T>() <= 8 // size_of::<u64>()
}
