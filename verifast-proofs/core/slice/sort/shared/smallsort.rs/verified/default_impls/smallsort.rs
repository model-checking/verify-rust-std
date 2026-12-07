//! This module contains a variety of sort implementations that are optimized for small lengths.

use crate::mem::{self, ManuallyDrop, MaybeUninit};
use crate::slice::sort::shared::FreezeMarker;
use crate::{hint, intrinsics, ptr, slice};

//@ use sort_theory::*;
//@ use std::option::Option;
/*@

// ----------------------------------------------------------------------------
// Ghost predicates and sound RustBelt reference-borrowing helpers
// (Zero `-ignore_ref_creation`!)
// ----------------------------------------------------------------------------

pred is_less_args<T, F>(k: lifetime_t, t: thread_id_t, f0: F, a: *T, b: *T, va: T, vb: T, fa: real, fb: real, q: real) =
    if is_sw_order::<T, F>(f0) {
        [fa](*a |-> va) &*& [fb](*b |-> vb)
    } else {
        [q]lifetime_token(k) &*& [_](<T>.share)(k, t, a) &*& [_](<T>.share)(k, t, b)
    };

pred is_less_post<T, F>(k: lifetime_t, t: thread_id_t, f0: F, f1: F, a: *T, b: *T, va: T, vb: T, fa: real, fb: real, q: real, res: bool) =
    if is_sw_order::<T, F>(f0) {
        [fa](*a |-> va) &*& [fb](*b |-> vb) &*&
        is_sw_order::<T, F>(f1) == true &*&
        sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &*&
        res == lt_of(sw_lt::<T, F>(f0), va, vb)
    } else {
        [q]lifetime_token(k)
    };

lem borrow_t_share<T>(k: lifetime_t, t: thread_id_t, p: *T)
    nonghost_callers_only
    req type_interp::<T>() &*& [?q]lifetime_token(k) &*& *p |-> ?v &*& <T>.own(t, v);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*&
        borrow_end_token(k, <T>.full_borrow_content(t, p)) &*&
        [_](<T>.share)(k, t, p);
{
    close_full_borrow_content::<T>(t, p);
    borrow(k, <T>.full_borrow_content(t, p));
    share_full_borrow::<T>(k, t, p);
}

lem init_ref_from_share<T>(k: lifetime_t, t: thread_id_t, rp: *T)
    nonghost_callers_only
    req type_interp::<T>() &*& [?q]lifetime_token(k) &*&
        ref_init_perm(rp, ?p) &*& [_](<T>.share)(k, t, p);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*&
        [_](<T>.share)(k, t, rp) &*& [_]frac_borrow(k, ref_initialized_(rp));
{
    init_ref_share::<T>(k, t, rp);
}

// Pure wrapping pointer arithmetic model for `*const T::{wrapping_sub, wrapping_add}`.
fix ptr_wrap_sub_1<T>(p: *T) -> *T;

// Reusable 4-step protocol for comparing two distinct owned elements `*p1`, `*p2`
// under either SWO (`is_sw_order(f0) == true`) or arbitrary `!Freeze` (`false`).
pred cmp_distinct_tok<T, F>(k: lifetime_t, t: thread_id_t, f0: F, p1: *T, p2: *T, r1: *T, r2: *T, v1: T, v2: T, fra: real, frb: real) =
    if is_sw_order::<T, F>(f0) {
        fra == 1 &*& frb == 1 &*&
        ref_readonly_end_token(r1, p1, 1/2) &*&
        ref_readonly_end_token(r2, p2, 1/2) &*&
        [1/2](*p1 |-> v1) &*& [1/2](*p2 |-> v2) &*&
        <T>.own(t, v1) &*& <T>.own(t, v2) &*&
        lifetime_token(k)
    } else {
        borrow_end_token(k, <T>.full_borrow_content(t, p1)) &*&
        borrow_end_token(k, <T>.full_borrow_content(t, p2)) &*&
        close_frac_borrow_token(fra, ref_initialized_(r1), 1/4, k) &*&
        close_frac_borrow_token(frb, ref_initialized_(r2), 1/4, k)
    };

lem prep_cmp_distinct<T, F>(t: thread_id_t, f0: F, p1: *T, p2: *T, r1: *T, r2: *T) -> lifetime_t
    nonghost_callers_only
    req type_interp::<T>() &*&
        *p1 |-> ?v1 &*& <T>.own(t, v1) &*&
        *p2 |-> ?v2 &*& <T>.own(t, v2) &*&
        ref_init_perm(r1, p1) &*& ref_init_perm(r2, p2);
    ens type_interp::<T>() &*&
        cmp_distinct_tok::<T, F>(result, t, f0, p1, p2, r1, r2, v1, v2, ?fra, ?frb) &*&
        [fra]ref_initialized(r1) &*& [frb]ref_initialized(r2) &*&
        is_less_args::<T, F>(result, t, f0, r1, r2, v1, v2, 1/2, 1/2, 1/2);
{
    let k = begin_lifetime();
    if is_sw_order::<T, F>(f0) {
        init_ref_readonly(r1, 1/2);
        init_ref_readonly(r2, 1/2);
        close cmp_distinct_tok::<T, F>(k, t, f0, p1, p2, r1, r2, v1, v2, 1, 1);
        close is_less_args::<T, F>(k, t, f0, r1, r2, v1, v2, 1/2, 1/2, 1/2);
    } else {
        borrow_t_share(k, t, p1);
        borrow_t_share(k, t, p2);
        init_ref_from_share(k, t, r1);
        init_ref_from_share(k, t, r2);
        let fra = open_frac_borrow(k, ref_initialized_(r1), 1/4);
        open [fra]ref_initialized_::<T>(r1)();
        let frb = open_frac_borrow(k, ref_initialized_(r2), 1/4);
        open [frb]ref_initialized_::<T>(r2)();
        close cmp_distinct_tok::<T, F>(k, t, f0, p1, p2, r1, r2, v1, v2, fra, frb);
        close is_less_args::<T, F>(k, t, f0, r1, r2, v1, v2, 1/2, 1/2, 1/2);
    }
    return k;
}

lem finish_cmp_distinct<T, F>(k: lifetime_t, t: thread_id_t, f0: F, p1: *T, p2: *T, r1: *T, r2: *T, res: bool)
    nonghost_callers_only
    req cmp_distinct_tok::<T, F>(k, t, f0, p1, p2, r1, r2, ?v1, ?v2, ?fra, ?frb) &*&
        [fra]ref_initialized(r1) &*& [frb]ref_initialized(r2) &*&
        is_less_post::<T, F>(k, t, f0, ?f1, r1, r2, v1, v2, 1/2, 1/2, 1/2, res);
    ens *p1 |-> ?v1_ &*& <T>.own(t, v1_) &*&
        *p2 |-> ?v2_ &*& <T>.own(t, v2_) &*&
        (!is_sw_order::<T, F>(f0) || (
            v1_ == v1 && v2_ == v2 &&
            is_sw_order::<T, F>(f1) && sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
            res == lt_of(sw_lt::<T, F>(f0), v1, v2)
        ));
{
    open cmp_distinct_tok::<T, F>(k, t, f0, p1, p2, r1, r2, v1, v2, fra, frb);
    open is_less_post::<T, F>(k, t, f0, f1, r1, r2, v1, v2, 1/2, 1/2, 1/2, res);
    if is_sw_order::<T, F>(f0) {
        end_ref_readonly(r1);
        end_ref_readonly(r2);
        end_lifetime(k);
    } else {
        close [fra]ref_initialized_::<T>(r1)();
        close_frac_borrow(fra, ref_initialized_(r1));
        close [frb]ref_initialized_::<T>(r2)();
        close_frac_borrow(frb, ref_initialized_(r2));
        end_lifetime(k);
        borrow_end(k, <T>.full_borrow_content(t, p1));
        open_full_borrow_content::<T>(t, p1);
        borrow_end(k, <T>.full_borrow_content(t, p2));
        open_full_borrow_content::<T>(t, p2);
    }
}

lem peek_second<T>(t: thread_id_t, a_pos: usize, b_pos: usize, va: T, v_b: *T, is_swo: bool, vb0: T) -> T
    req if a_pos == b_pos { true } else { *v_b |-> ?vb &*& <T>.own(t, vb) &*& (!is_swo || vb == vb0) };
    ens if a_pos == b_pos { result == va } else { *v_b |-> result &*& <T>.own(t, result) &*& (!is_swo || result == vb0) };
{
    if a_pos == b_pos {
        return va;
    } else {
        assert *v_b |-> ?vb;
        return vb;
    }
}
@*/

unsafe fn call_is_less__VeriFast_wrapper<T, F: FnMut(&T, &T) -> bool>(
    is_less: &mut F,
    a: &T,
    b: &T,
) -> bool
/*@
req thread_token(?t) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    [?fra]ref_initialized(a) &*& [?frb]ref_initialized(b) &*&
    is_less_args::<T, F>(?k, t, f0, a, b, ?va, ?vb, ?fa, ?fb, ?q);
@*/
/*@
ens thread_token(t) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    [fra]ref_initialized(a) &*& [frb]ref_initialized(b) &*&
    is_less_post::<T, F>(k, t, f0, f1, a, b, va, vb, fa, fb, q, result);
@*/
//@ assume_correct
{
    is_less(a, b)
}

/*@
fix is_freeze_type(type_id: *_) -> bool;
@*/

unsafe fn slice_as_mut_ptr__VeriFast_wrapper<T>(v: &mut [T]) -> *mut T
//@ req true;
//@ ens result == v as *T;
//@ on_unwind_ens false;
//@ assume_correct
{
    v.as_mut_ptr()
}

unsafe fn slice_as_ptr__VeriFast_wrapper<T>(v: &[T]) -> *const T
//@ req true;
//@ ens result == v as *T;
//@ on_unwind_ens false;
//@ assume_correct
{
    v.as_ptr()
}

unsafe fn slice_as_ptr_freeze__VeriFast_wrapper<T: FreezeMarker>(v: &[T]) -> *const T
//@ req true;
//@ ens result == v as *T &*& is_freeze_type(typeid(T)) == true;
//@ on_unwind_ens false;
//@ assume_correct
{
    v.as_ptr()
}

unsafe fn ptr_from_ref__VeriFast_wrapper<T>(r: &T) -> *const T
//@ req [?fr]ref_initialized(r) &*& ref_readonly_end_token(r, ?x, ?f);
//@ ens [fr]ref_initialized(r) &*& ref_readonly_end_token(r, x, f) &*& result == x;
//@ on_unwind_ens false;
//@ assume_correct
{
    r
}

unsafe fn call_is_less_freeze__VeriFast_wrapper<T, F: FnMut(&T, &T) -> bool>(
    is_less: &mut F,
    a: &T,
    b: &T,
) -> bool
/*@
req thread_token(?t) &*&
    is_freeze_type(typeid(T)) == true &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    [?fra]ref_initialized(a) &*& [?frb]ref_initialized(b) &*&
    [?fa](*a |-> ?va) &*& [?fb](*b |-> ?vb);
@*/
/*@
ens thread_token(t) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    [fra]ref_initialized(a) &*& [frb]ref_initialized(b) &*&
    [fa](*a |-> va) &*& [fb](*b |-> vb) &*&
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f1) &&
        sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
        result == lt_of(sw_lt::<T, F>(f0), va, vb)
    ));
@*/
//@ assume_correct
{
    is_less(a, b)
}

unsafe fn forget_copy_on_drop__VeriFast_wrapper<T>(g: CopyOnDrop<T>)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
//@ assume_correct
{
    mem::forget(g);
}

/*@
pred iter_2_state(it: std::array::IntoIter<usize, 2>, v0: usize, v1: usize, step: i32);
@*/

unsafe fn into_iter_2__VeriFast_wrapper(arr: [usize; 2]) -> core::array::IntoIter<usize, 2>
//@ req true;
//@ ens iter_2_state(result, nth(0, Array_elems(arr)), nth(1, Array_elems(arr)), 0);
//@ on_unwind_ens false;
//@ assume_correct
{
    IntoIterator::into_iter(arr)
}

unsafe fn next_2__VeriFast_wrapper(it: &mut core::array::IntoIter<usize, 2>) -> Option<usize>
//@ req *it |-> ?s0 &*& iter_2_state(s0, ?v0, ?v1, ?step) &*& 0 <= step &*& step <= 2;
/*@
ens *it |-> ?s1 &*&
    if step == 0 {
        result == Option::Some(v0) &*& iter_2_state(s1, v0, v1, 1)
    } else if step == 1 {
        result == Option::Some(v1) &*& iter_2_state(s1, v0, v1, 2)
    } else {
        result == Option::None &*& iter_2_state(s1, v0, v1, 2)
    };
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    Iterator::next(it)
}

unsafe fn const_ptr_wrapping_sub__VeriFast_wrapper<T>(p: *const T, count: usize) -> *const T
//@ req count == 0 || count == 1;
/*@
ens if count == 0 {
        result == p
    } else {
        result == ptr_wrap_sub_1(p) &*&
        (!pointer_within_limits(p - 1) || result == p - 1)
    };
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    p.wrapping_sub(count)
}

/*@
pred ptr_wrap_add_1_post<T>(p: *T, base: *T, res: *T) =
    (p != ptr_wrap_sub_1(base) || res == base) &*&
    (!(pointer_within_limits(p) && pointer_within_limits(p + 1)) || res == p + 1);
@*/

unsafe fn const_ptr_wrapping_add_1__VeriFast_wrapper<T>(p: *const T) -> *const T
//@ req exists::<*T>(?base);
//@ ens ptr_wrap_add_1_post(p, base, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    p.wrapping_add(1)
}

unsafe fn usize_is_multiple_of_2__VeriFast_wrapper(x: usize) -> bool
//@ req true;
//@ ens if x % 2 == 0 { result == true } else { result == false &*& x % 2 > 0 };
//@ on_unwind_ens false;
//@ assume_correct
{
    x.is_multiple_of(2)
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
    fn small_sort_threshold() -> usize {
        SMALL_SORT_GENERAL_THRESHOLD
    }

    #[inline(always)]
    fn small_sort<F: FnMut(&T, &T) -> bool>(
        v: &mut [T],
        scratch: &mut [MaybeUninit<T>],
        is_less: &mut F,
    ) {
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
    fn small_sort_threshold() -> usize {
        <T as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold()
    }

    #[inline(always)]
    fn small_sort<F>(v: &mut [T], is_less: &mut F)
    where
        F: FnMut(&T, &T) -> bool,
    {
        <T as UnstableSmallSortFreezeTypeImpl>::small_sort(v, is_less);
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
    fn small_sort_threshold() -> usize {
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
    (v as *T)[..v.len()] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    (v as *T)[..v.len()] |-> ?vs1 &*& foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f1) && sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
        is_perm(vs1, vs) && is_sorted(sw_lt::<T, F>(f0), vs1)
    ));
@*/
/*@
safety_proof {
    call();
}
@*/
{
    if v.len() >= 2 {
        /*@ {
        match vs { nil => {} cons(x, r) => {} }
        } @*/
        insertion_sort_shift_left(v, 1, is_less);
    } else {
        /*@ {
        if is_sw_order::<T, F>(f0) {
            is_perm_refl(vs);
            match vs {
                nil => {}
                cons(x, r) => {
                    match r { nil => {} cons(y, r2) => {} }
                }
            }
        }
        } @*/
    }
}

fn small_sort_general<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(v: &mut [T], is_less: &mut F) {
    let mut stack_array = MaybeUninit::<[T; SMALL_SORT_GENERAL_SCRATCH_LEN]>::uninit();

    // SAFETY: The memory is backed by `stack_array`, and the operation is safe as long as the len
    // is the same.
    let scratch = unsafe {
        slice::from_raw_parts_mut(
            stack_array.as_mut_ptr() as *mut MaybeUninit<T>,
            SMALL_SORT_GENERAL_SCRATCH_LEN,
        )
    };

    small_sort_general_with_scratch(v, scratch, is_less);
}

fn small_sort_general_with_scratch<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v: &mut [T],
    scratch: &mut [MaybeUninit<T>],
    is_less: &mut F,
) {
    let len = v.len();
    if len < 2 {
        return;
    }

    if scratch.len() < len + 16 {
        intrinsics::abort_immediate();
    }

    let v_base = v.as_mut_ptr();
    let len_div_2 = len / 2;

    // SAFETY: See individual comments.
    unsafe {
        let scratch_base = scratch.as_mut_ptr() as *mut T;

        let presorted_len = if const { size_of::<T>() <= 16 } && len >= 16 {
            // SAFETY: scratch_base is valid and has enough space.
            sort8_stable(v_base, scratch_base, scratch_base.add(len), is_less);
            sort8_stable(
                v_base.add(len_div_2),
                scratch_base.add(len_div_2),
                scratch_base.add(len + 8),
                is_less,
            );

            8
        } else if len >= 8 {
            // SAFETY: scratch_base is valid and has enough space.
            sort4_stable(v_base, scratch_base, is_less);
            sort4_stable(v_base.add(len_div_2), scratch_base.add(len_div_2), is_less);

            4
        } else {
            ptr::copy_nonoverlapping(v_base, scratch_base, 1);
            ptr::copy_nonoverlapping(v_base.add(len_div_2), scratch_base.add(len_div_2), 1);

            1
        };

        for offset in [0, len_div_2] {
            // SAFETY: at this point dst is initialized with presorted_len elements.
            // We extend this to desired_len, src is valid for desired_len elements.
            let src = v_base.add(offset);
            let dst = scratch_base.add(offset);
            let desired_len = if offset == 0 { len_div_2 } else { len - len_div_2 };

            for i in presorted_len..desired_len {
                ptr::copy_nonoverlapping(src.add(i), dst.add(i), 1);
                insert_tail(dst, dst.add(i), is_less);
            }
        }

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
        mem::forget(drop_guard);
    }
}

struct CopyOnDrop<T> {
    src: *const T,
    dst: *mut T,
    len: usize,
}

/*@
pred<T> <CopyOnDrop<T>>.own(t, self_) =
    [?f]self_.src[..self_.len] |-> ?vs &*&
    self_.dst[..self_.len] |-> _;
@*/

impl<T> Drop for CopyOnDrop<T> {
    fn drop(&mut self)
    /*@
    req (*self).src |-> ?s &*& (*self).dst |-> ?d &*& (*self).len |-> ?n &*&
        exists::<real>(?f) &*& exists::<list<T>>(?vs) &*&
        if n == 1 {
            length(vs) == 1 &*& [f](*s |-> head(vs)) &*& points_to_(d, _)
        } else {
            [f]s[..n] |-> vs &*& d[..n] |-> _
        };
    @*/
    /*@
    ens (*self).src |-> s &*& (*self).dst |-> d &*& (*self).len |-> n &*&
        if n == 1 {
            [f](*s |-> head(vs)) &*& *d |-> head(vs)
        } else {
            [f]s[..n] |-> vs &*& d[..n] |-> vs
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <CopyOnDrop<T>>.full_borrow_content(_t, self)();
        assert (*self).src |-> ?s &*& (*self).dst |-> ?d &*& (*self).len |-> ?n;
        open <CopyOnDrop<T>>.own(_t, *self);
        assert [?f]s[..n] |-> ?vs;
        if n == 1 {
            match vs { nil => {} cons(h, tl) => { match tl { nil => {} cons(h2, tl2) => {} } } }
            array1_to_points_to(s);
            array_1_to_points_to_(d);
        }
        close exists::<real>(f);
        close exists::<list<T>>(vs);
        call();
        if n == 1 {
            leak [f](*s |-> _);
            leak *d |-> _;
        } else {
            leak [f]array(s, n, _);
            leak array(d, n, _);
        }
    }
    @*/
    {
        // SAFETY: `src` must contain `len` initialized elements, and dst must
        // be valid to write `len` elements.
        unsafe {
            /*@
            if n == 1 {
                points_to_to_array1(s);
                points_to__to_array_1(d);
            }
            @*/
            ptr::copy_nonoverlapping(self.src, self.dst, self.len);
            /*@
            if n == 1 {
                array1_to_points_to(s);
                array1_to_points_to(d);
            }
            @*/
        }
    }
}

fn small_sort_network<T, F>(v: &mut [T], is_less: &mut F)
where
    T: FreezeMarker,
    F: FnMut(&T, &T) -> bool,
{
    // This implementation is tuned to be efficient for integer types.

    let len = v.len();
    if len < 2 {
        return;
    }

    if len > SMALL_SORT_NETWORK_SCRATCH_LEN {
        intrinsics::abort_immediate();
    }

    let mut stack_array = MaybeUninit::<[T; SMALL_SORT_NETWORK_SCRATCH_LEN]>::uninit();

    let len_div_2 = len / 2;
    let no_merge = len < 18;

    let v_base = v.as_mut_ptr();
    let initial_region_len = if no_merge { len } else { len_div_2 };
    // SAFETY: Both possible values of `initial_region_len` are in-bounds.
    let mut region = unsafe { slice::from_raw_parts_mut(v_base, initial_region_len) };

    // Avoid compiler unrolling, we *really* don't want that to happen here for binary-size reasons.
    loop {
        let presorted_len = if region.len() >= 13 {
            sort13_optimal(region, is_less);
            13
        } else if region.len() >= 9 {
            sort9_optimal(region, is_less);
            9
        } else {
            1
        };

        insertion_sort_shift_left(region, presorted_len, is_less);

        if no_merge {
            return;
        }

        if region.as_ptr() != v_base {
            break;
        }

        // SAFETY: The right side of `v` based on `len_div_2` is guaranteed in-bounds.
        unsafe { region = slice::from_raw_parts_mut(v_base.add(len_div_2), len - len_div_2) };
    }

    // SAFETY: We checked that T is Freeze and thus observation safe.
    // Should is_less panic v was not modified in parity_merge and retains it's original input.
    // scratch and v must not alias and scratch has v.len() space.
    unsafe {
        let scratch_base = stack_array.as_mut_ptr() as *mut T;
        bidirectional_merge(slice::from_raw_parts_mut(v_base, len), scratch_base, is_less);
        ptr::copy_nonoverlapping(scratch_base, v_base, len);
    }
}

/// Swap two values in the slice pointed to by `v_base` at the position `a_pos` and `b_pos` if the
/// value at position `b_pos` is less than the one at position `a_pos`.
///
/// Purposefully not marked `#[inline]`, despite us wanting it to be inlined for integers like
/// types. `is_less` could be a huge function and we want to give the compiler an option to
/// not inline this function. For the same reasons that this function is very perf critical
/// it should be in the same module as the functions that use it.
/*@
pred two_elem_ctx<T>(t: thread_id_t, v_base: *T, n: usize, a_pos: usize, b_pos: usize, vs: list<T>) =
    0 <= a_pos &*& a_pos < n &*& 0 <= b_pos &*& b_pos < n &*& length(vs) == n &*&
    if a_pos == b_pos {
        v_base[..a_pos] |-> take(a_pos, vs) &*&
        (v_base + a_pos + 1)[..n - a_pos - 1] |-> drop(a_pos + 1, vs) &*&
        foreach(take(a_pos, vs), own::<T>(t)) &*&
        foreach(drop(a_pos + 1, vs), own::<T>(t))
    } else if a_pos < b_pos {
        v_base[..a_pos] |-> take(a_pos, vs) &*&
        (v_base + a_pos + 1)[..b_pos - a_pos - 1] |-> take(b_pos - a_pos - 1, drop(a_pos + 1, vs)) &*&
        (v_base + b_pos + 1)[..n - b_pos - 1] |-> drop(b_pos + 1, vs) &*&
        foreach(take(a_pos, vs), own::<T>(t)) &*&
        foreach(take(b_pos - a_pos - 1, drop(a_pos + 1, vs)), own::<T>(t)) &*&
        foreach(drop(b_pos + 1, vs), own::<T>(t))
    } else {
        v_base[..b_pos] |-> take(b_pos, vs) &*&
        (v_base + b_pos + 1)[..a_pos - b_pos - 1] |-> take(a_pos - b_pos - 1, drop(b_pos + 1, vs)) &*&
        (v_base + a_pos + 1)[..n - a_pos - 1] |-> drop(a_pos + 1, vs) &*&
        foreach(take(b_pos, vs), own::<T>(t)) &*&
        foreach(take(a_pos - b_pos - 1, drop(b_pos + 1, vs)), own::<T>(t)) &*&
        foreach(drop(a_pos + 1, vs), own::<T>(t))
    };

lem extract_two<T>(t: thread_id_t, v_base: *T, n: usize, a_pos: usize, b_pos: usize)
    req v_base[..n] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
        0 <= a_pos &*& a_pos < n &*& 0 <= b_pos &*& b_pos < n;
    ens two_elem_ctx(t, v_base, n, a_pos, b_pos, vs) &*&
        *(v_base + a_pos) |-> nth(a_pos, vs) &*& <T>.own(t, nth(a_pos, vs)) &*&
        pointer_within_limits(v_base) == true &*&
        pointer_within_limits(v_base + a_pos) == true &*&
        pointer_within_limits(v_base + a_pos + 1) == true &*&
        pointer_within_limits(v_base + b_pos) == true &*&
        pointer_within_limits(v_base + b_pos + 1) == true &*&
        a_pos * std::mem::size_of::<T>() <= isize::MAX &*&
        b_pos * std::mem::size_of::<T>() <= isize::MAX &*&
        if a_pos == b_pos {
            true
        } else {
            *(v_base + b_pos) |-> nth(b_pos, vs) &*& <T>.own(t, nth(b_pos, vs))
        };
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(a_pos, n, std::mem::size_of::<T>());
    mul_mono_l(b_pos, n, std::mem::size_of::<T>());
    if a_pos == b_pos {
        array_get_elem(v_base, n, a_pos);
        points_to_limits(v_base + a_pos);
        foreach_own_get_elem(t, vs, a_pos);
        close two_elem_ctx(t, v_base, n, a_pos, b_pos, vs);
    } else if a_pos < b_pos {
        array_get_elem(v_base, n, a_pos);
        points_to_limits(v_base + a_pos);
        foreach_own_get_elem(t, vs, a_pos);
        let d = drop(a_pos + 1, vs);
        array_get_elem(v_base + a_pos + 1, n - a_pos - 1, b_pos - a_pos - 1);
        points_to_limits(v_base + b_pos);
        foreach_own_get_elem(t, d, b_pos - a_pos - 1);
        nth_drop(b_pos - a_pos - 1, a_pos + 1, vs);
        drop_drop(b_pos - a_pos, a_pos + 1, vs);
        close two_elem_ctx(t, v_base, n, a_pos, b_pos, vs);
    } else {
        array_get_elem(v_base, n, b_pos);
        points_to_limits(v_base + b_pos);
        foreach_own_get_elem(t, vs, b_pos);
        let d = drop(b_pos + 1, vs);
        array_get_elem(v_base + b_pos + 1, n - b_pos - 1, a_pos - b_pos - 1);
        points_to_limits(v_base + a_pos);
        foreach_own_get_elem(t, d, a_pos - b_pos - 1);
        nth_drop(a_pos - b_pos - 1, b_pos + 1, vs);
        drop_drop(a_pos - b_pos, b_pos + 1, vs);
        close two_elem_ctx(t, v_base, n, a_pos, b_pos, vs);
    }
}

lem restore_two<T>(t: thread_id_t, v_base: *T, n: usize, a_pos: usize, b_pos: usize, vs: list<T>, va1: T, vb1: T) -> list<T>
    req two_elem_ctx(t, v_base, n, a_pos, b_pos, vs) &*&
        *(v_base + a_pos) |-> va1 &*& <T>.own(t, va1) &*&
        if a_pos == b_pos {
            vb1 == va1
        } else {
            *(v_base + b_pos) |-> vb1 &*& <T>.own(t, vb1)
        };
    ens v_base[..n] |-> result &*& foreach(result, own::<T>(t)) &*&
        if a_pos == b_pos {
            result == set_nth(a_pos, va1, vs)
        } else {
            result == set_nth(b_pos, vb1, set_nth(a_pos, va1, vs))
        };
{
    open two_elem_ctx(t, v_base, n, a_pos, b_pos, vs);
    if a_pos == b_pos {
        array_put_elem(v_base, n, a_pos, va1);
        foreach_own_put_elem(t, take(a_pos, vs), va1, drop(a_pos + 1, vs));
        set_nth_split(vs, a_pos, va1);
        return set_nth(a_pos, va1, vs);
    } else if a_pos < b_pos {
        let mid = take(b_pos - a_pos - 1, drop(a_pos + 1, vs));
        let suf = drop(b_pos + 1, vs);
        array_put_elem(v_base + a_pos + 1, n - a_pos - 1, b_pos - a_pos - 1, vb1);
        foreach_own_put_elem(t, mid, vb1, suf);
        let right1 = append(mid, cons(vb1, suf));
        array_put_elem(v_base, n, a_pos, va1);
        foreach_own_put_elem(t, take(a_pos, vs), va1, right1);
        let res = append(take(a_pos, vs), cons(va1, right1));
        set_nth_split(vs, a_pos, va1);
        let vs_a = set_nth(a_pos, va1, vs);
        length_set_nth(vs, a_pos, va1);
        set_nth_split(vs_a, b_pos, vb1);
        take_append(b_pos, take(a_pos, vs), cons(va1, drop(a_pos + 1, vs)));
        drop_append(b_pos + 1, take(a_pos, vs), cons(va1, drop(a_pos + 1, vs)));
        drop_drop(b_pos - a_pos, a_pos + 1, vs);
        append_assoc(take(a_pos, vs), cons(va1, mid), cons(vb1, suf));
        return res;
    } else {
        let mid = take(a_pos - b_pos - 1, drop(b_pos + 1, vs));
        let suf = drop(a_pos + 1, vs);
        array_put_elem(v_base + b_pos + 1, n - b_pos - 1, a_pos - b_pos - 1, va1);
        foreach_own_put_elem(t, mid, va1, suf);
        let right1 = append(mid, cons(va1, suf));
        array_put_elem(v_base, n, b_pos, vb1);
        foreach_own_put_elem(t, take(b_pos, vs), vb1, right1);
        let res = append(take(b_pos, vs), cons(vb1, right1));
        set_nth_split(vs, b_pos, vb1);
        let vs_b = set_nth(b_pos, vb1, vs);
        length_set_nth(vs, b_pos, vb1);
        set_nth_split(vs_b, a_pos, va1);
        take_append(a_pos, take(b_pos, vs), cons(vb1, drop(b_pos + 1, vs)));
        drop_append(a_pos + 1, take(b_pos, vs), cons(vb1, drop(b_pos + 1, vs)));
        drop_drop(a_pos - b_pos, b_pos + 1, vs);
        append_assoc(take(b_pos, vs), cons(vb1, mid), cons(va1, suf));
        set_nth_comm(vs, a_pos, b_pos, va1, vb1);
        return res;
    }
}
@*/

unsafe fn swap_if_less<T, F>(v_base: *mut T, a_pos: usize, b_pos: usize, is_less: &mut F)
where
    F: FnMut(&T, &T) -> bool,
/*@
req thread_token(?t) &*& t == currentThread &*&
    v_base[..?n] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    0 <= a_pos &*& a_pos < n &*& 0 <= b_pos &*& b_pos < n &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    v_base[..n] |-> ?vs1 &*& foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f1) && sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
        is_perm(vs1, vs) &&
        if a_pos == b_pos {
            vs1 == vs
        } else {
            vs1 == set_nth(b_pos, max2(sw_lt::<T, F>(f0), nth(a_pos, vs), nth(b_pos, vs)),
                   set_nth(a_pos, min2(sw_lt::<T, F>(f0), nth(a_pos, vs), nth(b_pos, vs)), vs))
        }
    ));
@*/
{
    // SAFETY: the caller must guarantee that `a_pos` and `b_pos` each added to `v_base` yield valid
    // pointers into `v_base`, and are properly aligned, and part of the same allocation.
    unsafe {
        //@ extract_two(t, v_base, n, a_pos, b_pos);
        let v_a = v_base.add(a_pos);
        let v_b = v_base.add(b_pos);

        // PANIC SAFETY: if is_less panics, no scratch memory was created and the slice should still be
        // in a well defined state, without duplicates.

        // Important to only swap if it is more and not if it is equal. is_less should return false for
        // equal, so we don't swap.
        //@ let rb = precreate_ref(v_b);
        //@ let ra = precreate_ref(v_a);
        //@ let k = begin_lifetime();
        //@ let va0 = nth(a_pos, vs);
        //@ let vb0 = nth(b_pos, vs);
        /*@
        if is_sw_order::<T, F>(f0) {
            init_ref_readonly(rb, 1/2);
            init_ref_readonly(ra, 1/2);
            if a_pos == b_pos {
                close is_less_args::<T, F>(k, t, f0, rb, ra, vb0, va0, 1/2, 1/4, 0);
            } else {
                close is_less_args::<T, F>(k, t, f0, rb, ra, vb0, va0, 1/2, 1/2, 0);
            }
        } else {
            produce_type_interp::<T>();
            if a_pos == b_pos {
                borrow_t_share(k, t, v_a);
            } else {
                borrow_t_share(k, t, v_a);
                borrow_t_share(k, t, v_b);
            }
            init_ref_from_share(k, t, rb);
            init_ref_from_share(k, t, ra);
            leak type_interp::<T>();
            open_frac_borrow(k, ref_initialized_(rb), 1/4);
            open [?frb_]ref_initialized_::<T>(rb)();
            open_frac_borrow(k, ref_initialized_(ra), 1/4);
            open [?fra_]ref_initialized_::<T>(ra)();
            close is_less_args::<T, F>(k, t, f0, rb, ra, vb0, va0, 0, 0, 1/2);
        }
        @*/
        let should_swap = call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);
        //@ open is_less_post::<T, F>(k, t, f0, ?f1_, rb, ra, vb0, va0, _, _, _, should_swap);
        /*@
        if is_sw_order::<T, F>(f0) {
            end_ref_readonly(ra);
            end_ref_readonly(rb);
            end_lifetime(k);
        } else {
            assert [?fra_]ref_initialized(ra) &*& [?frb_]ref_initialized(rb);
            close [fra_]ref_initialized_::<T>(ra)();
            close_frac_borrow(fra_, ref_initialized_(ra));
            close [frb_]ref_initialized_::<T>(rb)();
            close_frac_borrow(frb_, ref_initialized_(rb));
            end_lifetime(k);
            if a_pos == b_pos {
                borrow_end(k, <T>.full_borrow_content(t, v_a));
                open_full_borrow_content::<T>(t, v_a);
            } else {
                borrow_end(k, <T>.full_borrow_content(t, v_a));
                open_full_borrow_content::<T>(t, v_a);
                borrow_end(k, <T>.full_borrow_content(t, v_b));
                open_full_borrow_content::<T>(t, v_b);
            }
        }
        @*/

        // This is a branchless version of swap if.
        // The equivalent code with a branch would be:
        //
        // if should_swap {
        //     ptr::swap(v_a, v_b, 1);
        // }

        // The goal is to generate cmov instructions here.
        let v_a_swap = hint::select_unpredictable(should_swap, v_b, v_a);
        let v_b_swap = hint::select_unpredictable(should_swap, v_a, v_b);
        //@ std::hint::select_val_elim(should_swap, v_b, v_a);
        //@ std::hint::select_val_elim(should_swap, v_a, v_b);

        //@ assert *v_a |-> ?va_cur;
        //@ let vb_cur = peek_second(t, a_pos, b_pos, va_cur, v_b, is_sw_order::<T, F>(f0), vb0);
        /*@ if should_swap {} else {} @*/
        let /*@~mut@*/ v_b_swap_tmp = ManuallyDrop::new(ptr::read(v_b_swap));
        /*@
        if a_pos == b_pos {
            // v_b_swap == v_a was just read into v_b_swap_tmp, so *v_a is points_to_(v_a, _)
            to_u8s_(v_a);
            close exists::<option<isize>>(some(0));
        } else if !should_swap {
            // v_a_swap == v_a, v_b_swap == v_b (read into v_b_swap_tmp)
            open points_to(v_a, _);
            to_u8s_(v_a);
            close exists::<option<isize>>(some(0));
        } else {
            // v_a_swap == v_b != v_a, v_b_swap == v_a (read into v_b_swap_tmp)
            open points_to(v_b, _);
            to_u8s_(v_b);
            to_u8s_(v_a);
            close exists::<option<isize>>(none);
        }
        @*/
        ptr::copy(v_a_swap, v_a, 1);
        /*@
        if a_pos == b_pos {
            from_u8s_(v_a);
        } else if !should_swap {
            from_u8s_(v_a);
            close points_to(v_a, va_cur);
        } else {
            from_u8s_(v_b);
            from_u8s_(v_a);
            close points_to(v_a, vb_cur);
        }
        @*/
        //@ let rtmp = precreate_ref(&v_b_swap_tmp);
        //@ init_ref_readonly(rtmp, 1/2);
        //@ points_to_to_array1(rtmp);
        //@ points_to__to_array_1(v_b);
        ptr::copy_nonoverlapping(&*v_b_swap_tmp, v_b, 1);
        //@ array1_to_points_to(rtmp);
        //@ end_ref_readonly(rtmp);
        //@ array1_to_points_to(v_b);
        //@ let va1 = if should_swap && a_pos != b_pos { vb_cur } else { va_cur };
        //@ let vb1 = if should_swap && a_pos != b_pos { va_cur } else { vb_cur };
        //@ let res = restore_two(t, v_base, n, a_pos, b_pos, vs, va1, vb1);
        /*@
        if is_sw_order::<T, F>(f0) {
            if a_pos == b_pos {
                set_nth_same(vs, a_pos);
                is_perm_refl(vs);
            } else {
                if should_swap {
                    is_perm_swap_idx(vs, a_pos, b_pos);
                } else {
                    set_nth_same(vs, a_pos);
                    set_nth_same(vs, b_pos);
                    is_perm_refl(vs);
                }
            }
        }
        @*/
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
{
    if v.len() < 9 {
        intrinsics::abort_immediate();
    }

    let v_base = v.as_mut_ptr();

    // Optimal sorting network see:
    // https://bertdobbelaere.github.io/sorting_networks.html.

    // SAFETY: We checked the len.
    unsafe {
        swap_if_less(v_base, 0, 3, is_less);
        swap_if_less(v_base, 1, 7, is_less);
        swap_if_less(v_base, 2, 5, is_less);
        swap_if_less(v_base, 4, 8, is_less);
        swap_if_less(v_base, 0, 7, is_less);
        swap_if_less(v_base, 2, 4, is_less);
        swap_if_less(v_base, 3, 8, is_less);
        swap_if_less(v_base, 5, 6, is_less);
        swap_if_less(v_base, 0, 2, is_less);
        swap_if_less(v_base, 1, 3, is_less);
        swap_if_less(v_base, 4, 5, is_less);
        swap_if_less(v_base, 7, 8, is_less);
        swap_if_less(v_base, 1, 4, is_less);
        swap_if_less(v_base, 3, 6, is_less);
        swap_if_less(v_base, 5, 7, is_less);
        swap_if_less(v_base, 0, 1, is_less);
        swap_if_less(v_base, 2, 4, is_less);
        swap_if_less(v_base, 3, 5, is_less);
        swap_if_less(v_base, 6, 8, is_less);
        swap_if_less(v_base, 2, 3, is_less);
        swap_if_less(v_base, 4, 5, is_less);
        swap_if_less(v_base, 6, 7, is_less);
        swap_if_less(v_base, 1, 2, is_less);
        swap_if_less(v_base, 3, 4, is_less);
        swap_if_less(v_base, 5, 6, is_less);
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
{
    if v.len() < 13 {
        intrinsics::abort_immediate();
    }

    let v_base = v.as_mut_ptr();

    // Optimal sorting network see:
    // https://bertdobbelaere.github.io/sorting_networks.html.

    // SAFETY: We checked the len.
    unsafe {
        swap_if_less(v_base, 0, 12, is_less);
        swap_if_less(v_base, 1, 10, is_less);
        swap_if_less(v_base, 2, 9, is_less);
        swap_if_less(v_base, 3, 7, is_less);
        swap_if_less(v_base, 5, 11, is_less);
        swap_if_less(v_base, 6, 8, is_less);
        swap_if_less(v_base, 1, 6, is_less);
        swap_if_less(v_base, 2, 3, is_less);
        swap_if_less(v_base, 4, 11, is_less);
        swap_if_less(v_base, 7, 9, is_less);
        swap_if_less(v_base, 8, 10, is_less);
        swap_if_less(v_base, 0, 4, is_less);
        swap_if_less(v_base, 1, 2, is_less);
        swap_if_less(v_base, 3, 6, is_less);
        swap_if_less(v_base, 7, 8, is_less);
        swap_if_less(v_base, 9, 10, is_less);
        swap_if_less(v_base, 11, 12, is_less);
        swap_if_less(v_base, 4, 6, is_less);
        swap_if_less(v_base, 5, 9, is_less);
        swap_if_less(v_base, 8, 11, is_less);
        swap_if_less(v_base, 10, 12, is_less);
        swap_if_less(v_base, 0, 5, is_less);
        swap_if_less(v_base, 3, 8, is_less);
        swap_if_less(v_base, 4, 7, is_less);
        swap_if_less(v_base, 6, 11, is_less);
        swap_if_less(v_base, 9, 10, is_less);
        swap_if_less(v_base, 0, 1, is_less);
        swap_if_less(v_base, 2, 5, is_less);
        swap_if_less(v_base, 6, 9, is_less);
        swap_if_less(v_base, 7, 8, is_less);
        swap_if_less(v_base, 10, 11, is_less);
        swap_if_less(v_base, 1, 3, is_less);
        swap_if_less(v_base, 2, 4, is_less);
        swap_if_less(v_base, 5, 6, is_less);
        swap_if_less(v_base, 9, 10, is_less);
        swap_if_less(v_base, 1, 2, is_less);
        swap_if_less(v_base, 3, 4, is_less);
        swap_if_less(v_base, 5, 7, is_less);
        swap_if_less(v_base, 6, 8, is_less);
        swap_if_less(v_base, 2, 3, is_less);
        swap_if_less(v_base, 4, 5, is_less);
        swap_if_less(v_base, 6, 7, is_less);
        swap_if_less(v_base, 8, 9, is_less);
        swap_if_less(v_base, 3, 4, is_less);
        swap_if_less(v_base, 5, 6, is_less);
    }
}

/*@
pred insert_tail_post_ctx<T, F>(
    t: thread_id_t, begin: *T, n: usize, vs: list<T>, f0: F,
    gap_pos: i32, pre_vs: list<T>, suf_vs: list<T>, v_tmp: T, f_end: F
) =
    0 <= gap_pos &*& gap_pos <= n - 2 &*&
    begin[..gap_pos] |-> pre_vs &*& foreach(pre_vs, own::<T>(t)) &*&
    (begin + gap_pos + 1)[..n - gap_pos - 1] |-> suf_vs &*& foreach(suf_vs, own::<T>(t)) &*&
    <T>.own(t, v_tmp) &*&
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f_end) && sw_lt::<T, F>(f_end) == sw_lt::<T, F>(f0) &&
        v_tmp == nth(n - 1, vs) &&
        pre_vs == take(gap_pos, take(n - 1, vs)) &&
        suf_vs == drop(gap_pos, take(n - 1, vs)) &&
        lt_of(sw_lt::<T, F>(f0), v_tmp, nth(gap_pos, take(n - 1, vs))) == true &&
        (gap_pos == 0 || lt_of(sw_lt::<T, F>(f0), v_tmp, nth(gap_pos - 1, take(n - 1, vs))) == false)
    ));

lem ptr_add_eq_cancel<T>(base: *T, a: i32, b: i32)
    req base + a == base + b &*& std::mem::size_of::<T>() > 0;
    ens a == b;
{
    if a < b {
        mul_mono_l(a + 1, b, std::mem::size_of::<T>());
    } else if b < a {
        mul_mono_l(b + 1, a, std::mem::size_of::<T>());
    }
}
@*/

/// Sorts range [begin, tail] assuming [begin, tail) is already sorted.
///
/// # Safety
/// begin < tail and p must be valid and initialized for all begin <= p <= tail.
unsafe fn insert_tail<T, F: FnMut(&T, &T) -> bool>(begin: *mut T, tail: *mut T, is_less: &mut F)
/*@
req thread_token(?t) &*& t == currentThread &*&
    begin[..?n] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    n >= 2 &*& tail == begin + (n - 1) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    begin[..n] |-> ?vs1 &*& foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f1) && sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
        is_perm(vs1, vs) &&
        (!is_sorted(sw_lt::<T, F>(f0), take(n - 1, vs)) || is_sorted(sw_lt::<T, F>(f0), vs1))
    ));
@*/
{
    // SAFETY: see individual comments.
    unsafe {
        /*@ {
        produce_type_interp::<T>();
        std::alloc::is_valid_layout_size_of_align_of::<T>();
        mul_mono_l(1, n, std::mem::size_of::<T>());
        mul_mono_l(n - 2, n, std::mem::size_of::<T>());
        mul_mono_l(n - 1, n, std::mem::size_of::<T>());
        array_get_elem(begin, n, n - 1);
        foreach_own_get_elem(t, vs, n - 1);
        array_get_elem(begin, n - 1, n - 2);
        foreach_own_get_elem(t, take(n - 1, vs), n - 2);
        take_take(n - 2, n - 1, vs);
        nth_take(n - 2, n - 1, vs);
        points_to_limits(begin + (n - 2));
        points_to_limits(begin + (n - 1));
        } @*/
        // SAFETY: in-bounds as tail > begin.
        let mut sift = tail.sub(1);
        //@ let r0_t = precreate_ref(tail);
        //@ let r0_s = precreate_ref(sift);
        //@ let k0 = prep_cmp_distinct::<T, F>(t, f0, tail, sift, r0_t, r0_s);
        if !call_is_less__VeriFast_wrapper(is_less, &*tail, &*sift) {
            /*@ {
            finish_cmp_distinct::<T, F>(k0, t, f0, tail, sift, r0_t, r0_s, false);
            assert *(begin + (n - 2)) |-> ?vs_n2 &*& *(begin + (n - 1)) |-> ?vs_n1;
            array_put_elem(begin, n - 1, n - 2, vs_n2);
            foreach_own_put_elem(t, take(n - 2, vs), vs_n2, nil);
            array_put_elem(begin, n, n - 1, vs_n1);
            foreach_own_put_elem(t, append(take(n - 2, vs), cons(vs_n2, nil)), vs_n1, nil);
            if is_sw_order::<T, F>(f0) {
                take_drop_nth(take(n - 1, vs), n - 2);
                take_drop_nth(vs, n - 1);
                is_perm_refl(vs);
                if is_sorted(sw_lt::<T, F>(f0), take(n - 1, vs)) {
                    is_sorted_snoc(sw_lt::<T, F>(f0), take(n - 1, vs), nth(n - 1, vs));
                }
            }
            leak type_interp::<T>();
            } @*/
            return;
        }
        //@ finish_cmp_distinct::<T, F>(k0, t, f0, tail, sift, r0_t, r0_s, true);
        /*@ {
        if is_sw_order::<T, F>(f0) && std::mem::size_of::<T>() == 0 {
            is_sw_order_implies_swo::<T, F>(f0);
            zst_points_to_eq(tail, sift);
            swo_irrefl(sw_lt::<T, F>(f0), nth(n - 1, vs));
            assert false;
        }
        } @*/

        // SAFETY: after this read tail is never read from again, as we only ever
        // read from sift, sift < tail and we only ever decrease sift. Thus this is
        // effectively a move, not a copy. Should a panic occur, or we have found
        // the correct insertion position, gap_guard ensures the element is moved
        // back into the array.
        //@ assert *(begin + (n - 1)) |-> ?v_tail0;
        let /*@~mut@*/ tmp = ManuallyDrop::new(tail.read());
        //@ let r_tmp_init = precreate_ref(&tmp);
        //@ init_ref_readonly(r_tmp_init, 1/2);
        let mut gap_guard = CopyOnDrop { src: ptr_from_ref__VeriFast_wrapper(&*tmp), dst: tail, len: 1 };
        //@ end_ref_readonly(r_tmp_init);
        //@ open array(begin + (n - 1), 0, _);
        //@ open foreach(drop(n - 1, take(n - 1, vs)), own::<T>(t));
        //@ close exists::<i32>(n - 2);

        loop {
            /*@
            req thread_token(t) &*& type_interp::<T>() &*&
                exists::<i32>(?k) &*& 0 <= k &*& k <= n - 2 &*&
                sift == begin + k &*&
                gap_guard.src |-> &tmp &*& gap_guard.dst |-> begin + (k + 1) &*& gap_guard.len |-> 1 &*&
                begin[..k] |-> ?pre_vs &*& foreach(pre_vs, own::<T>(t)) &*&
                *(begin + k) |-> ?v_sift &*& <T>.own(t, v_sift) &*&
                points_to_(begin + (k + 1), _) &*&
                (begin + (k + 2))[..n - k - 2] |-> ?suf_vs &*& foreach(suf_vs, own::<T>(t)) &*&
                *(&tmp) |-> ?v_tmp &*& <T>.own(t, v_tmp) &*&
                *is_less |-> ?f_cur &*& <F>.own(t, f_cur) &*&
                (!is_sw_order::<T, F>(f0) || (
                    std::mem::size_of::<T>() > 0 &&
                    is_sw_order::<T, F>(f_cur) && sw_lt::<T, F>(f_cur) == sw_lt::<T, F>(f0) &&
                    v_tmp == nth(n - 1, vs) &&
                    pre_vs == take(k, take(n - 1, vs)) &&
                    v_sift == nth(k, take(n - 1, vs)) &&
                    suf_vs == drop(k + 1, take(n - 1, vs)) &&
                    lt_of(sw_lt::<T, F>(f0), v_tmp, v_sift) == true
                ));
            ens thread_token(t) &*& type_interp::<T>() &*&
                gap_guard.src |-> &tmp &*& gap_guard.dst |-> ?gd_e &*& gap_guard.len |-> 1 &*&
                *(&tmp) |-> ?v_tmp_e &*&
                *is_less |-> ?f_end &*& <F>.own(t, f_end) &*&
                insert_tail_post_ctx::<T, F>(t, begin, n, vs, f0, ?gap_pos, ?pre_e, ?suf_e, v_tmp_e, f_end) &*&
                gd_e == begin + gap_pos &*&
                points_to_(begin + gap_pos, _);
            @*/
            //@ open exists::<i32>(k);
            // SAFETY: we move sift into the gap (which is valid), and point the
            // gap guard destination at sift, ensuring that if a panic occurs the
            // gap is once again filled.
            //@ points_to_to_array1(sift);
            //@ points_to__to_array_1(begin + (k + 1));
            ptr::copy_nonoverlapping(sift, gap_guard.dst, 1);
            //@ array1_to_points_to(sift);
            //@ array1_to_points_to(begin + (k + 1));
            //@ open points_to(begin + k, _);
            gap_guard.dst = sift;
            /*@ {
            points_to_limits(begin + (k + 1));
            close array(begin + (k + 1), n - k - 1, cons(v_sift, suf_vs));
            close own::<T>(t)(v_sift);
            close foreach(cons(v_sift, suf_vs), own::<T>(t));
            if is_sw_order::<T, F>(f0) {
                drop_n_plus_one(k, take(n - 1, vs));
            }
            } @*/

            if sift == begin {
                /*@ {
                if is_sw_order::<T, F>(f0) {
                    ptr_add_eq_cancel(begin, k, 0);
                }
                close insert_tail_post_ctx::<T, F>(t, begin, n, vs, f0, k, pre_vs, cons(v_sift, suf_vs), v_tmp, f_cur);
                } @*/
                break;
            }
            /*@ {
            array_get_elem(begin, k, k - 1);
            foreach_own_get_elem(t, pre_vs, k - 1);
            open array(begin + k, 0, _);
            open foreach(drop(k, pre_vs), own::<T>(t));
            points_to_limits(begin + (k - 1));
            if is_sw_order::<T, F>(f0) {
                take_take(k - 1, k, take(n - 1, vs));
                nth_take(k - 1, k, take(n - 1, vs));
            }
            } @*/

            // SAFETY: we checked that sift != begin, thus this is in-bounds.
            sift = sift.sub(1);
            //@ let r_t = precreate_ref(&tmp);
            //@ let r_s = precreate_ref(sift);
            //@ let kl = prep_cmp_distinct::<T, F>(t, f_cur, &tmp, sift, r_t, r_s);
            if !call_is_less__VeriFast_wrapper(is_less, &tmp, &*sift) {
                /*@ {
                finish_cmp_distinct::<T, F>(kl, t, f_cur, &tmp, sift, r_t, r_s, false);
                assert *is_less |-> ?f_next;
                assert *(&tmp) |-> ?v_tmp_b;
                assert *(begin + (k - 1)) |-> ?v_km1;
                close array(begin + k, 0, nil);
                array_put_elem(begin, k, k - 1, v_km1);
                close foreach(nil, own::<T>(t));
                foreach_own_put_elem(t, take(k - 1, pre_vs), v_km1, nil);
                if is_sw_order::<T, F>(f0) {
                    take_drop_nth(pre_vs, k - 1);
                }
                close insert_tail_post_ctx::<T, F>(t, begin, n, vs, f0, k, append(take(k - 1, pre_vs), cons(v_km1, nil)), cons(v_sift, suf_vs), v_tmp_b, f_next);
                } @*/
                break;
            }
            //@ finish_cmp_distinct::<T, F>(kl, t, f_cur, &tmp, sift, r_t, r_s, true);
            //@ close exists::<i32>(k - 1);
        }
        //@ open insert_tail_post_ctx::<T, F>(t, begin, n, vs, f0, gap_pos, pre_e, suf_e, v_tmp_e, f_end);
        //@ points_to_to_array1(&tmp);
        //@ points_to__to_array_1(begin + gap_pos);
        ptr::copy_nonoverlapping(gap_guard.src, gap_guard.dst, gap_guard.len);
        //@ array1_to_points_to(&tmp);
        //@ array1_to_points_to(begin + gap_pos);
        forget_copy_on_drop__VeriFast_wrapper(gap_guard);
        /*@ {
        array_put_elem(begin, n, gap_pos, v_tmp_e);
        foreach_own_put_elem(t, pre_e, v_tmp_e, suf_e);
        if is_sw_order::<T, F>(f0) {
            is_sw_order_implies_swo::<T, F>(f0);
            swo_asym(sw_lt::<T, F>(f0), v_tmp_e, nth(gap_pos, take(n - 1, vs)));
            take_take(gap_pos, n - 1, vs);
            drop_drop(0, n, vs);
            assert drop(n, vs) == nil;
            append_nil(drop(gap_pos, take(n - 1, vs)));
            is_perm_move_left(vs, gap_pos, n - 1);
            if is_sorted(sw_lt::<T, F>(f0), take(n - 1, vs)) {
                is_sorted_insert_at(sw_lt::<T, F>(f0), take(n - 1, vs), gap_pos, v_tmp_e);
            }
        }
        leak type_interp::<T>();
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
    (v as *T)[..v.len()] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    (v as *T)[..v.len()] |-> ?vs1 &*& foreach(vs1, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f1) && sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
        is_perm(vs1, vs) &&
        (!is_sorted(sw_lt::<T, F>(f0), take(offset, vs)) || is_sorted(sw_lt::<T, F>(f0), vs1))
    ));
@*/
/*@
safety_proof {
    call();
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
        std::alloc::is_valid_layout_size_of_align_of::<T>();
        mul_mono_l(offset, len, std::mem::size_of::<T>());
        mul_mono_l(1, len, std::mem::size_of::<T>());
        array_split(v_base, offset);
        array_join(v_base);
        if std::mem::size_of::<T>() == 0 {
            open array(v_base, len, vs);
            zst_array_all_eq(v_base + 1, len - 1, v_base, head(vs));
            close array(v_base, len, vs);
        }
        } @*/
        let v_end = v_base.add(len);
        let mut tail = v_base.add(offset);
        //@ is_perm_refl(vs);
        //@ close exists::<i32>(offset);
        loop { // while tail != v_end {
            /*@
            inv thread_token(t) &*&
                exists::<i32>(?k) &*& offset <= k &*& k <= len &*&
                tail == v_base + k &*&
                v_base[..len] |-> ?vs_cur &*& foreach(vs_cur, own::<T>(t)) &*&
                *is_less |-> ?f_cur &*& <F>.own(t, f_cur) &*&
                (std::mem::size_of::<T>() != 0 || vs_cur == vs) &*&
                (!is_sw_order::<T, F>(f0) || (
                    is_sw_order::<T, F>(f_cur) && sw_lt::<T, F>(f_cur) == sw_lt::<T, F>(f0) &&
                    is_perm(vs_cur, vs) &&
                    (!is_sorted(sw_lt::<T, F>(f0), take(offset, vs)) || is_sorted(sw_lt::<T, F>(f0), take(k, vs_cur)))
                ));
            @*/
            if !(tail != v_end) {
                break;
            }
            //@ open exists::<i32>(k);
            /*@ {
            array_split(v_base, k + 1);
            foreach_own_split(t, vs_cur, k + 1);
            if is_sw_order::<T, F>(f0) {
                take_take(k, k + 1, vs_cur);
            }
            } @*/
            // SAFETY: v_base and tail are both valid pointers to elements, and
            // v_base < tail since we checked offset != 0.
            insert_tail(v_base, tail, is_less);
            /*@ {
            assert v_base[..k + 1] |-> ?pref1;
            array_join(v_base);
            foreach_own_join(t, pref1, drop(k + 1, vs_cur));
            if is_sw_order::<T, F>(f0) {
                is_perm_refl(drop(k + 1, vs_cur));
                is_perm_append(pref1, take(k + 1, vs_cur), drop(k + 1, vs_cur), drop(k + 1, vs_cur));
                append_take_drop_n(vs_cur, k + 1);
                is_perm_trans(append(pref1, drop(k + 1, vs_cur)), vs_cur, vs);
                take_append(k + 1, pref1, drop(k + 1, vs_cur));
            }
            } @*/

            // SAFETY: we checked that tail is not yet the one-past-end pointer.
            tail = tail.add(1);
            //@ close exists::<i32>(k + 1);
        }
        /*@ {
        open exists::<i32>(?k_end);
        assert v_base[..len] |-> ?vs_end;
        if is_sw_order::<T, F>(f0) {
            if std::mem::size_of::<T>() == 0 {
                is_sw_order_implies_swo::<T, F>(f0);
                open array(v_base, len, vs_end);
                zst_array_all_eq(v_base + 1, len - 1, v_base, head(vs_end));
                close array(v_base, len, vs_end);
                zst_list_sorted_and_perm(sw_lt::<T, F>(f0), vs_end, vs, head(vs));
            } else {
                ptr_add_eq_cancel(v_base, k_end, len);
                take_length(vs_end);
            }
        }
        } @*/
    }
}

/*@
lem lem_ptr_add_bool<T>(p: *T, c: bool)
    req true;
    ens p + (if c { 1 } else { 0 }) == std::hint::select_val(c, p + 1, p) &*&
        p + (if !c { 1 } else { 0 }) == std::hint::select_val(c, p, p + 1);
{
    std::hint::select_val_elim(c, p + 1, p);
    std::hint::select_val_elim(c, p, p + 1);
    if c {} else {}
}

lem select_pair_own<T>(t: thread_id_t, c: bool, p0: *T, p1: *T)
    req *p0 |-> ?v0 &*& <T>.own(t, v0) &*& *p1 |-> ?v1 &*& <T>.own(t, v1);
    ens *(std::hint::select_val(c, p1, p0)) |-> std::hint::select_val(c, v1, v0) &*&
        <T>.own(t, std::hint::select_val(c, v1, v0)) &*&
        *(std::hint::select_val(c, p0, p1)) |-> std::hint::select_val(c, v0, v1) &*&
        <T>.own(t, std::hint::select_val(c, v0, v1));
{
    std::hint::select_val_elim(c, p1, p0);
    std::hint::select_val_elim(c, p0, p1);
    std::hint::select_val_elim(c, v1, v0);
    std::hint::select_val_elim(c, v0, v1);
    if c {} else {}
}

lem select_pair_raw<T>(c: bool, p0: *T, p1: *T, v0: T, v1: T)
    req *(std::hint::select_val(c, p1, p0)) |-> ?va &*& *(std::hint::select_val(c, p0, p1)) |-> ?vb &*&
        (va != std::hint::select_val(c, v1, v0) || vb != std::hint::select_val(c, v0, v1) || true);
    ens *p0 |-> ?r0 &*& *p1 |-> ?r1 &*&
        (!(va == std::hint::select_val(c, v1, v0) && vb == std::hint::select_val(c, v0, v1)) || (r0 == v0 && r1 == v1));
{
    std::hint::select_val_elim(c, p1, p0);
    std::hint::select_val_elim(c, p0, p1);
    std::hint::select_val_elim(c, v1, v0);
    std::hint::select_val_elim(c, v0, v1);
    if c {} else {}
}

lem reorder4_own<T>(t: thread_id_t, c3: bool, c4: bool, a: *T, b: *T, c: *T, d: *T)
    req *a |-> ?va &*& <T>.own(t, va) &*& *b |-> ?vb &*& <T>.own(t, vb) &*&
        *c |-> ?vc &*& <T>.own(t, vc) &*& *d |-> ?vd &*& <T>.own(t, vd);
    ens *(std::hint::select_val(c3, c, a)) |-> std::hint::select_val(c3, vc, va) &*&
        <T>.own(t, std::hint::select_val(c3, vc, va)) &*&
        *(std::hint::select_val(c4, b, d)) |-> std::hint::select_val(c4, vb, vd) &*&
        <T>.own(t, std::hint::select_val(c4, vb, vd)) &*&
        *(std::hint::select_val(c3, a, std::hint::select_val(c4, c, b))) |-> std::hint::select_val(c3, va, std::hint::select_val(c4, vc, vb)) &*&
        <T>.own(t, std::hint::select_val(c3, va, std::hint::select_val(c4, vc, vb))) &*&
        *(std::hint::select_val(c4, d, std::hint::select_val(c3, b, c))) |-> std::hint::select_val(c4, vd, std::hint::select_val(c3, vb, vc)) &*&
        <T>.own(t, std::hint::select_val(c4, vd, std::hint::select_val(c3, vb, vc)));
{
    std::hint::select_val_elim(c3, c, a);
    std::hint::select_val_elim(c3, vc, va);
    std::hint::select_val_elim(c4, b, d);
    std::hint::select_val_elim(c4, vb, vd);
    std::hint::select_val_elim(c4, c, b);
    std::hint::select_val_elim(c3, a, std::hint::select_val(c4, c, b));
    std::hint::select_val_elim(c4, vc, vb);
    std::hint::select_val_elim(c3, va, std::hint::select_val(c4, vc, vb));
    std::hint::select_val_elim(c3, b, c);
    std::hint::select_val_elim(c4, d, std::hint::select_val(c3, b, c));
    std::hint::select_val_elim(c3, vb, vc);
    std::hint::select_val_elim(c4, vd, std::hint::select_val(c3, vb, vc));
    if c3 { if c4 {} else {} } else { if c4 {} else {} }
}

lem unreorder4_raw<T>(c3: bool, c4: bool, a: *T, b: *T, c: *T, d: *T, va: T, vb: T, vc: T, vd: T)
    req *(std::hint::select_val(c3, c, a)) |-> ?v_min &*&
        *(std::hint::select_val(c4, b, d)) |-> ?v_max &*&
        *(std::hint::select_val(c3, a, std::hint::select_val(c4, c, b))) |-> ?v_ul &*&
        *(std::hint::select_val(c4, d, std::hint::select_val(c3, b, c))) |-> ?v_ur;
    ens *a |-> ?ra &*& *b |-> ?rb &*& *c |-> ?rc &*& *d |-> ?rd &*&
        (!(v_min == std::hint::select_val(c3, vc, va) &&
           v_max == std::hint::select_val(c4, vb, vd) &&
           v_ul == std::hint::select_val(c3, va, std::hint::select_val(c4, vc, vb)) &&
           v_ur == std::hint::select_val(c4, vd, std::hint::select_val(c3, vb, vc)))
         || (ra == va && rb == vb && rc == vc && rd == vd));
{
    std::hint::select_val_elim(c3, c, a);
    std::hint::select_val_elim(c4, b, d);
    std::hint::select_val_elim(c4, c, b);
    std::hint::select_val_elim(c3, a, std::hint::select_val(c4, c, b));
    std::hint::select_val_elim(c3, b, c);
    std::hint::select_val_elim(c4, d, std::hint::select_val(c3, b, c));
    std::hint::select_val_elim(c3, vc, va);
    std::hint::select_val_elim(c4, vb, vd);
    std::hint::select_val_elim(c4, vc, vb);
    std::hint::select_val_elim(c3, va, std::hint::select_val(c4, vc, vb));
    std::hint::select_val_elim(c3, vb, vc);
    std::hint::select_val_elim(c4, vd, std::hint::select_val(c3, vb, vc));
    if c3 { if c4 {} else {} } else { if c4 {} else {} }
}

lem sort4_select_eq_out<T>(lt: rel_t, x0: T, x1: T, x2: T, x3: T)
    req true;
    ens [
        std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x3, x2), std::hint::select_val(lt_of(lt, x1, x0), x1, x0)),
            std::hint::select_val(lt_of(lt, x3, x2), x3, x2),
            std::hint::select_val(lt_of(lt, x1, x0), x1, x0)),
        std::hint::select_val(
            lt_of(lt,
                std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x2, x3), std::hint::select_val(lt_of(lt, x1, x0), x0, x1)),
                    std::hint::select_val(lt_of(lt, x3, x2), x2, x3),
                    std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x3, x2), std::hint::select_val(lt_of(lt, x1, x0), x1, x0)),
                        std::hint::select_val(lt_of(lt, x1, x0), x0, x1),
                        std::hint::select_val(lt_of(lt, x3, x2), x3, x2))),
                std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x3, x2), std::hint::select_val(lt_of(lt, x1, x0), x1, x0)),
                    std::hint::select_val(lt_of(lt, x1, x0), x1, x0),
                    std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x2, x3), std::hint::select_val(lt_of(lt, x1, x0), x0, x1)),
                        std::hint::select_val(lt_of(lt, x3, x2), x3, x2),
                        std::hint::select_val(lt_of(lt, x1, x0), x0, x1)))),
            std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x2, x3), std::hint::select_val(lt_of(lt, x1, x0), x0, x1)),
                std::hint::select_val(lt_of(lt, x3, x2), x2, x3),
                std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x3, x2), std::hint::select_val(lt_of(lt, x1, x0), x1, x0)),
                    std::hint::select_val(lt_of(lt, x1, x0), x0, x1),
                    std::hint::select_val(lt_of(lt, x3, x2), x3, x2))),
            std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x3, x2), std::hint::select_val(lt_of(lt, x1, x0), x1, x0)),
                std::hint::select_val(lt_of(lt, x1, x0), x1, x0),
                std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x2, x3), std::hint::select_val(lt_of(lt, x1, x0), x0, x1)),
                    std::hint::select_val(lt_of(lt, x3, x2), x3, x2),
                    std::hint::select_val(lt_of(lt, x1, x0), x0, x1)))),
        std::hint::select_val(
            lt_of(lt,
                std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x2, x3), std::hint::select_val(lt_of(lt, x1, x0), x0, x1)),
                    std::hint::select_val(lt_of(lt, x3, x2), x2, x3),
                    std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x3, x2), std::hint::select_val(lt_of(lt, x1, x0), x1, x0)),
                        std::hint::select_val(lt_of(lt, x1, x0), x0, x1),
                        std::hint::select_val(lt_of(lt, x3, x2), x3, x2))),
                std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x3, x2), std::hint::select_val(lt_of(lt, x1, x0), x1, x0)),
                    std::hint::select_val(lt_of(lt, x1, x0), x1, x0),
                    std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x2, x3), std::hint::select_val(lt_of(lt, x1, x0), x0, x1)),
                        std::hint::select_val(lt_of(lt, x3, x2), x3, x2),
                        std::hint::select_val(lt_of(lt, x1, x0), x0, x1)))),
            std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x3, x2), std::hint::select_val(lt_of(lt, x1, x0), x1, x0)),
                std::hint::select_val(lt_of(lt, x1, x0), x1, x0),
                std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x2, x3), std::hint::select_val(lt_of(lt, x1, x0), x0, x1)),
                    std::hint::select_val(lt_of(lt, x3, x2), x3, x2),
                    std::hint::select_val(lt_of(lt, x1, x0), x0, x1))),
            std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x2, x3), std::hint::select_val(lt_of(lt, x1, x0), x0, x1)),
                std::hint::select_val(lt_of(lt, x3, x2), x2, x3),
                std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x3, x2), std::hint::select_val(lt_of(lt, x1, x0), x1, x0)),
                    std::hint::select_val(lt_of(lt, x1, x0), x0, x1),
                    std::hint::select_val(lt_of(lt, x3, x2), x3, x2)))),
        std::hint::select_val(lt_of(lt, std::hint::select_val(lt_of(lt, x3, x2), x2, x3), std::hint::select_val(lt_of(lt, x1, x0), x0, x1)),
            std::hint::select_val(lt_of(lt, x1, x0), x0, x1),
            std::hint::select_val(lt_of(lt, x3, x2), x2, x3))
    ] == sort4_out(lt, x0, x1, x2, x3);
{
    let c1 = lt_of(lt, x1, x0);
    let c2 = lt_of(lt, x3, x2);
    std::hint::select_val_elim(c1, x1, x0);
    std::hint::select_val_elim(c1, x0, x1);
    std::hint::select_val_elim(c2, x3, x2);
    std::hint::select_val_elim(c2, x2, x3);
    let a = std::hint::select_val(c1, x1, x0);
    let b = std::hint::select_val(c1, x0, x1);
    let c = std::hint::select_val(c2, x3, x2);
    let d = std::hint::select_val(c2, x2, x3);
    let c3 = lt_of(lt, c, a);
    let c4 = lt_of(lt, d, b);
    std::hint::select_val_elim(c3, c, a);
    std::hint::select_val_elim(c4, b, d);
    std::hint::select_val_elim(c4, c, b);
    std::hint::select_val_elim(c3, a, std::hint::select_val(c4, c, b));
    std::hint::select_val_elim(c3, b, c);
    std::hint::select_val_elim(c4, d, std::hint::select_val(c3, b, c));
    let ul = std::hint::select_val(c3, a, std::hint::select_val(c4, c, b));
    let ur = std::hint::select_val(c4, d, std::hint::select_val(c3, b, c));
    let c5 = lt_of(lt, ur, ul);
    std::hint::select_val_elim(c5, ur, ul);
    std::hint::select_val_elim(c5, ul, ur);
}
@*/

/// SAFETY: The caller MUST guarantee that `v_base` is valid for 4 reads and
/// `dst` is valid for 4 writes. The result will be stored in `dst[0..4]`.
pub unsafe fn sort4_stable<T, F: FnMut(&T, &T) -> bool>(
    v_base: *const T,
    dst: *mut T,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    v_base[..4] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    dst[..4] |-> _ &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    v_base[..4] |-> ?vs_src &*&
    dst[..4] |-> ?vs_dst &*& foreach(vs_dst, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f1) && sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
        vs_src == vs &&
        is_perm(vs_dst, vs) && is_sorted(sw_lt::<T, F>(f0), vs_dst)
    ));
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
        produce_type_interp::<T>();
        std::alloc::is_valid_layout_size_of_align_of::<T>();
        mul_mono_l(1, 4, std::mem::size_of::<T>());
        mul_mono_l(2, 4, std::mem::size_of::<T>());
        mul_mono_l(3, 4, std::mem::size_of::<T>());
        open array(v_base, 4, vs);
        open array(v_base + 1, 3, _);
        open array(v_base + 2, 2, _);
        open array(v_base + 3, 1, _);
        open array(v_base + 4, 0, _);
        open foreach(vs, own::<T>(t));
        open foreach(_, own::<T>(t));
        open foreach(_, own::<T>(t));
        open foreach(_, own::<T>(t));
        open foreach(_, own::<T>(t));
        assert *v_base |-> ?x0 &*& *(v_base + 1) |-> ?x1 &*& *(v_base + 2) |-> ?x2 &*& *(v_base + 3) |-> ?x3;
        open own::<T>(t)(x0);
        open own::<T>(t)(x1);
        open own::<T>(t)(x2);
        open own::<T>(t)(x3);
        } @*/
        // Stably create two pairs a <= b and c <= d.
        //@ let r1_1 = precreate_ref(v_base + 1);
        //@ let r1_0 = precreate_ref(v_base);
        //@ let k1 = prep_cmp_distinct::<T, F>(t, f0, v_base + 1, v_base, r1_1, r1_0);
        let c1 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(1), &*v_base);
        //@ finish_cmp_distinct::<T, F>(k1, t, f0, v_base + 1, v_base, r1_1, r1_0, c1);
        //@ assert *is_less |-> ?f_1;

        //@ let r2_3 = precreate_ref(v_base + 3);
        //@ let r2_2 = precreate_ref(v_base + 2);
        //@ let k2 = prep_cmp_distinct::<T, F>(t, f_1, v_base + 3, v_base + 2, r2_3, r2_2);
        let c2 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(3), &*v_base.add(2));
        //@ finish_cmp_distinct::<T, F>(k2, t, f_1, v_base + 3, v_base + 2, r2_3, r2_2, c2);
        //@ assert *is_less |-> ?f_2;

        let a = v_base.add(c1 as usize);
        let b = v_base.add(!c1 as usize);
        let c = v_base.add(2 + c2 as usize);
        let d = v_base.add(2 + (!c2 as usize));
        //@ lem_ptr_add_bool(v_base, c1);
        //@ lem_ptr_add_bool(v_base + 2, c2);
        //@ select_pair_own(t, c1, v_base, v_base + 1);
        //@ select_pair_own(t, c2, v_base + 2, v_base + 3);

        // Compare (a, c) and (b, d) to identify max/min. We're left with two
        // unknown elements, but because we are a stable sort we must know which
        // one is leftmost and which one is rightmost.
        // c3, c4 | min max unknown_left unknown_right
        //  0,  0 |  a   d    b         c
        //  0,  1 |  a   b    c         d
        //  1,  0 |  c   d    a         b
        //  1,  1 |  c   b    a         d
        //@ let r3_c = precreate_ref(c);
        //@ let r3_a = precreate_ref(a);
        //@ let k3 = prep_cmp_distinct::<T, F>(t, f_2, c, a, r3_c, r3_a);
        let c3 = call_is_less__VeriFast_wrapper(is_less, &*c, &*a);
        //@ finish_cmp_distinct::<T, F>(k3, t, f_2, c, a, r3_c, r3_a, c3);
        //@ assert *is_less |-> ?f_3;

        //@ let r4_d = precreate_ref(d);
        //@ let r4_b = precreate_ref(b);
        //@ let k4 = prep_cmp_distinct::<T, F>(t, f_3, d, b, r4_d, r4_b);
        let c4 = call_is_less__VeriFast_wrapper(is_less, &*d, &*b);
        //@ finish_cmp_distinct::<T, F>(k4, t, f_3, d, b, r4_d, r4_b, c4);
        //@ assert *is_less |-> ?f_4;

        let min = hint::select_unpredictable(c3, c, a);
        let max = hint::select_unpredictable(c4, b, d);
        let unknown_left = hint::select_unpredictable(c3, a, hint::select_unpredictable(c4, c, b));
        let unknown_right = hint::select_unpredictable(c4, d, hint::select_unpredictable(c3, b, c));
        //@ reorder4_own(t, c3, c4, a, b, c, d);

        // Sort the last two unknown elements.
        //@ let r5_ur = precreate_ref(unknown_right);
        //@ let r5_ul = precreate_ref(unknown_left);
        //@ let k5 = prep_cmp_distinct::<T, F>(t, f_4, unknown_right, unknown_left, r5_ur, r5_ul);
        let c5 = call_is_less__VeriFast_wrapper(is_less, &*unknown_right, &*unknown_left);
        //@ finish_cmp_distinct::<T, F>(k5, t, f_4, unknown_right, unknown_left, r5_ur, r5_ul, c5);

        let lo = hint::select_unpredictable(c5, unknown_right, unknown_left);
        let hi = hint::select_unpredictable(c5, unknown_left, unknown_right);
        //@ select_pair_own(t, c5, unknown_left, unknown_right);

        /*@ {
        open array_(dst, 4, _);
        open array_(dst + 1, 3, _);
        open array_(dst + 2, 2, _);
        open array_(dst + 3, 1, _);
        open array_(dst + 4, 0, _);
        points_to_to_array1(min);
        points_to__to_array_1(dst);
        } @*/
        ptr::copy_nonoverlapping(min, dst, 1);
        /*@ {
        array1_to_points_to(min);
        array1_to_points_to(dst);
        points_to_to_array1(lo);
        points_to__to_array_1(dst + 1);
        } @*/
        ptr::copy_nonoverlapping(lo, dst.add(1), 1);
        /*@ {
        array1_to_points_to(lo);
        array1_to_points_to(dst + 1);
        points_to_to_array1(hi);
        points_to__to_array_1(dst + 2);
        } @*/
        ptr::copy_nonoverlapping(hi, dst.add(2), 1);
        /*@ {
        array1_to_points_to(hi);
        array1_to_points_to(dst + 2);
        points_to_to_array1(max);
        points_to__to_array_1(dst + 3);
        } @*/
        ptr::copy_nonoverlapping(max, dst.add(3), 1);
        /*@ {
        array1_to_points_to(max);
        array1_to_points_to(dst + 3);
        assert *dst |-> ?v_min &*& *(dst + 1) |-> ?v_lo &*& *(dst + 2) |-> ?v_hi &*& *(dst + 3) |-> ?v_max;
        close array(dst + 4, 0, nil);
        close array(dst + 3, 1, [v_max]);
        close array(dst + 2, 2, [v_hi, v_max]);
        close array(dst + 1, 3, [v_lo, v_hi, v_max]);
        close array(dst, 4, [v_min, v_lo, v_hi, v_max]);
        close own::<T>(t)(v_max);
        close own::<T>(t)(v_hi);
        close own::<T>(t)(v_lo);
        close own::<T>(t)(v_min);
        close foreach(nil, own::<T>(t));
        close foreach([v_max], own::<T>(t));
        close foreach([v_hi, v_max], own::<T>(t));
        close foreach([v_lo, v_hi, v_max], own::<T>(t));
        close foreach([v_min, v_lo, v_hi, v_max], own::<T>(t));
        let va_ = std::hint::select_val(c1, nth(1, vs), nth(0, vs));
        let vb_ = std::hint::select_val(c1, nth(0, vs), nth(1, vs));
        let vc_ = std::hint::select_val(c2, nth(3, vs), nth(2, vs));
        let vd_ = std::hint::select_val(c2, nth(2, vs), nth(3, vs));
        let vul_ = std::hint::select_val(c3, va_, std::hint::select_val(c4, vc_, vb_));
        let vur_ = std::hint::select_val(c4, vd_, std::hint::select_val(c3, vb_, vc_));
        select_pair_raw(c5, unknown_left, unknown_right, vul_, vur_);
        unreorder4_raw(c3, c4, a, b, c, d, va_, vb_, vc_, vd_);
        select_pair_raw(c1, v_base, v_base + 1, nth(0, vs), nth(1, vs));
        select_pair_raw(c2, v_base + 2, v_base + 3, nth(2, vs), nth(3, vs));
        close array(v_base + 4, 0, nil);
        close array(v_base + 3, 1, _);
        close array(v_base + 2, 2, _);
        close array(v_base + 1, 3, _);
        close array(v_base, 4, _);
        if is_sw_order::<T, F>(f0) {
            is_sw_order_implies_swo::<T, F>(f0);
            sort4_select_eq_out(sw_lt::<T, F>(f0), nth(0, vs), nth(1, vs), nth(2, vs), nth(3, vs));
            sort4_correct(sw_lt::<T, F>(f0), nth(0, vs), nth(1, vs), nth(2, vs), nth(3, vs));
        }
        leak type_interp::<T>();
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
req thread_token(?t) &*& t == currentThread &*&
    v_base[..8] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    scratch_base[..8] |-> _ &*&
    dst[..8] |-> _ &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    v_base[..8] |-> ?vs_src &*&
    scratch_base[..8] |-> _ &*&
    dst[..8] |-> ?vs_dst &*& foreach(vs_dst, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f1) && sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
        vs_src == vs &&
        is_perm(vs_dst, vs) && is_sorted(sw_lt::<T, F>(f0), vs_dst)
    ));
@*/
{
    // SAFETY: these pointers are all in-bounds by the precondition of our function.
    unsafe {
        /*@ {
        std::alloc::is_valid_layout_size_of_align_of::<T>();
        mul_mono_l(4, 8, std::mem::size_of::<T>());
        array_split(v_base, 4);
        foreach_own_split(t, vs, 4);
        array__split(scratch_base, 4);
        } @*/
        sort4_stable(v_base, scratch_base, is_less);
        sort4_stable(v_base.add(4), scratch_base.add(4), is_less);
        /*@ {
        assert scratch_base[..4] |-> ?s1 &*& (scratch_base + 4)[..4] |-> ?s2;
        array_join(v_base);
        array_join(scratch_base);
        foreach_own_join(t, s1, s2);
        array_valid_ptr(scratch_base);
        take_append(4, s1, s2);
        drop_append(4, s1, s2);
        } @*/
    }

    // SAFETY: scratch_base[0..8] is now initialized, allowing us to merge back
    // into dst.
    unsafe {
        bidirectional_merge(slice::from_raw_parts(scratch_base, 8), dst, is_less);
        /*@ {
        assert scratch_base[..8] |-> ?s_end &*& dst[..8] |-> ?d_end;
        array_to_array_(scratch_base);
        if is_sw_order::<T, F>(f0) {
            append_take_drop_n(vs, 4);
            append_take_drop_n(s_end, 4);
            is_perm_append(take(4, s_end), take(4, vs), drop(4, s_end), drop(4, vs));
            is_perm_trans(d_end, s_end, vs);
        }
        } @*/
    }
}

/*@
pred merge_up_post<T, F>(f0: F, f1: F, vl: T, vr: T, is_l: bool) =
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f1) && sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
        is_l == !lt_of(sw_lt::<T, F>(f0), vr, vl)
    ));

pred merge_down_post<T, F>(
    f0: F, f1: F, left_src: *T, right_src: *T, left_out: *T, right_out: *T,
    vl: T, vr: T, is_l: bool
) =
    (is_l || !pointer_within_limits(left_src - 1) || left_out == left_src - 1) &*&
    (!is_l || !pointer_within_limits(right_src - 1) || right_out == right_src - 1) &*&
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f1) && sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
        is_l == !lt_of(sw_lt::<T, F>(f0), vr, vl)
    ));
@*/

#[inline(always)]
unsafe fn merge_up<T, F: FnMut(&T, &T) -> bool>(
    mut left_src: *const T,
    mut right_src: *const T,
    mut dst: *mut T,
    is_less: &mut F,
) -> (*const T, *const T, *mut T)
/*@
req thread_token(?t) &*& t == currentThread &*&
    is_freeze_type(typeid(T)) == true &*&
    [?fl](*left_src |-> ?vl) &*& [?fr](*right_src |-> ?vr) &*&
    points_to_(dst, _) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    [fl](*left_src |-> vl) &*& [fr](*right_src |-> vr) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    exists::<bool>(?is_l) &*&
    *dst |-> std::hint::select_val(is_l, vl, vr) &*&
    result.0 == std::hint::select_val(is_l, left_src + 1, left_src) &*&
    result.1 == std::hint::select_val(is_l, right_src, right_src + 1) &*&
    result.2 == dst + 1 &*&
    merge_up_post(f0, f1, vl, vr, is_l);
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
    unsafe {
        /*@ {
        std::alloc::is_valid_layout_size_of_align_of::<T>();
        points_to_limits(left_src);
        points_to_limits(right_src);
        points_to__limits(dst);
        } @*/
        //@ let rr = precreate_ref(right_src);
        //@ let rl = precreate_ref(left_src);
        //@ init_ref_readonly(rr, 1/2);
        //@ init_ref_readonly(rl, 1/2);
        let is_l = !call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);
        //@ end_ref_readonly(rl);
        //@ end_ref_readonly(rr);
        let src = if is_l { left_src } else { right_src };
        /*@
        if is_l {
            points_to_to_array1(left_src);
        } else {
            points_to_to_array1(right_src);
        }
        @*/
        //@ points_to__to_array_1(dst);
        ptr::copy_nonoverlapping(src, dst, 1);
        /*@
        if is_l {
            array1_to_points_to(left_src);
        } else {
            array1_to_points_to(right_src);
        }
        @*/
        //@ array1_to_points_to(dst);
        //@ std::hint::select_val_elim(is_l, vl, vr);
        //@ std::hint::select_val_elim(is_l, left_src + 1, left_src);
        //@ std::hint::select_val_elim(is_l, right_src, right_src + 1);
        right_src = right_src.add(!is_l as usize);
        left_src = left_src.add(is_l as usize);
        dst = dst.add(1);
        //@ assert *is_less |-> ?f1_;
        //@ close merge_up_post(f0, f1_, vl, vr, is_l);
        //@ close exists::<bool>(is_l);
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
req thread_token(?t) &*& t == currentThread &*&
    is_freeze_type(typeid(T)) == true &*&
    [?fl](*left_src |-> ?vl) &*& [?fr](*right_src |-> ?vr) &*&
    points_to_(dst, _) &*&
    pointer_within_limits(dst - 1) == true &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    [fl](*left_src |-> vl) &*& [fr](*right_src |-> vr) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    exists::<bool>(?is_l) &*&
    *dst |-> std::hint::select_val(is_l, vr, vl) &*&
    result.0 == std::hint::select_val(is_l, left_src, ptr_wrap_sub_1(left_src)) &*&
    result.1 == std::hint::select_val(is_l, ptr_wrap_sub_1(right_src), right_src) &*&
    result.2 == dst - 1 &*&
    merge_down_post(f0, f1, left_src, right_src, result.0, result.1, vl, vr, is_l);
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
    unsafe {
        /*@ {
        std::alloc::is_valid_layout_size_of_align_of::<T>();
        points_to_limits(left_src);
        points_to_limits(right_src);
        points_to__limits(dst);
        } @*/
        //@ let rr = precreate_ref(right_src);
        //@ let rl = precreate_ref(left_src);
        //@ init_ref_readonly(rr, 1/2);
        //@ init_ref_readonly(rl, 1/2);
        let is_l = !call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);
        //@ end_ref_readonly(rl);
        //@ end_ref_readonly(rr);
        let src = if is_l { right_src } else { left_src };
        /*@
        if is_l {
            points_to_to_array1(right_src);
        } else {
            points_to_to_array1(left_src);
        }
        @*/
        //@ points_to__to_array_1(dst);
        ptr::copy_nonoverlapping(src, dst, 1);
        /*@
        if is_l {
            array1_to_points_to(right_src);
        } else {
            array1_to_points_to(left_src);
        }
        @*/
        //@ array1_to_points_to(dst);
        //@ std::hint::select_val_elim(is_l, vr, vl);
        //@ std::hint::select_val_elim(is_l, left_src, ptr_wrap_sub_1(left_src));
        //@ std::hint::select_val_elim(is_l, ptr_wrap_sub_1(right_src), right_src);
        //@ let l0 = left_src;
        //@ let r0 = right_src;
        right_src = const_ptr_wrapping_sub__VeriFast_wrapper(right_src, is_l as usize);
        left_src = const_ptr_wrapping_sub__VeriFast_wrapper(left_src, !is_l as usize);
        dst = dst.sub(1);
        //@ assert *is_less |-> ?f1_;
        //@ close merge_down_post(f0, f1_, l0, r0, left_src, right_src, vl, vr, is_l);
        //@ close exists::<bool>(is_l);
    }

    (left_src, right_src, dst)
}

/*@
pred bimerge_up_inv<T>(
    lt: rel_t, l_xs: list<T>, r_xs: list<T>,
    l: i32, r: i32, up_out: list<T>, check_sorted: bool
) =
    is_perm(up_out, append(take(l, l_xs), take(r, r_xs))) == true &*&
    (std::mem::size_of::<T>() != 0 || forall(up_out, (eq)(head(l_xs))) == true) &*&
    if check_sorted {
        is_sorted(lt, up_out) == true &*&
        (up_out == nil || l == length(l_xs) || lt_of(lt, nth(l, l_xs), nth(length(up_out) - 1, up_out)) == false) &*&
        (up_out == nil || r == length(r_xs) || lt_of(lt, nth(r, r_xs), nth(length(up_out) - 1, up_out)) == false) &*&
        (l == 0 || r == length(r_xs) || lt_of(lt, nth(r, r_xs), nth(l - 1, l_xs)) == false) &*&
        (r == 0 || l == length(l_xs) || lt_of(lt, nth(r - 1, r_xs), nth(l, l_xs)) == true)
    } else {
        true
    };

pred bimerge_dn_inv<T>(
    lt: rel_t, l_xs: list<T>, r_xs: list<T>,
    lr: i32, rr: i32, dn_out: list<T>, check_sorted: bool
) =
    is_perm(dn_out, append(drop(length(l_xs) - lr, l_xs), drop(length(r_xs) - rr, r_xs))) == true &*&
    (std::mem::size_of::<T>() != 0 || forall(dn_out, (eq)(head(l_xs))) == true) &*&
    if check_sorted {
        is_sorted(lt, dn_out) == true &*&
        (dn_out == nil || lr == length(l_xs) || lt_of(lt, head(dn_out), nth(length(l_xs) - 1 - lr, l_xs)) == false) &*&
        (dn_out == nil || rr == length(r_xs) || lt_of(lt, head(dn_out), nth(length(r_xs) - 1 - rr, r_xs)) == false) &*&
        (lr == 0 || rr == length(r_xs) || lt_of(lt, nth(length(r_xs) - 1 - rr, r_xs), nth(length(l_xs) - lr, l_xs)) == true) &*&
        (rr == 0 || lr == length(l_xs) || lt_of(lt, nth(length(r_xs) - rr, r_xs), nth(length(l_xs) - 1 - lr, l_xs)) == false)
    } else {
        true
    };

pred bimerge_rev_ptrs<T>(src: *T, m: usize, rlen: usize, lr: i32, rr: i32, left_rev: *T, right_rev: *T) =
    (if lr < m { left_rev == src + (m - 1 - lr) } else { left_rev == ptr_wrap_sub_1(src) }) &*&
    (if rr < rlen { right_rev == src + (m + rlen - 1 - rr) } else { right_rev == ptr_wrap_sub_1(src + m) });

pred bimerge_up_idx(l: i32, r: i32) = true;
pred bimerge_dn_idx(lr: i32, rr: i32) = true;

pred bimerge_zst_facts<T>(l_xs: list<T>, r_xs: list<T>) =
    (std::mem::size_of::<T>() != 0 || (
        forall(l_xs, (eq)(head(l_xs))) == true &&
        forall(r_xs, (eq)(head(l_xs))) == true
    ));

pred bimerge_cmp_inv<T, F>(f0: F, f_cur: F) =
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f_cur) && sw_lt::<T, F>(f_cur) == sw_lt::<T, F>(f0)
    ));

pred bimerge_dn_bounds<T>(src: *T, m: usize, rlen: usize, lr: i32, rr: i32) =
    (m - 1 - lr == 0 || pointer_within_limits(src + (m - 2 - lr)) == true) &*&
    (rlen - 1 - rr == 0 || pointer_within_limits(src + (m + rlen - 2 - rr)) == true);

pred bimerge_sorted_pre<T, F>(f0: F, l_xs: list<T>, r_xs: list<T>, check_sorted: bool) =
    check_sorted == (is_sw_order::<T, F>(f0) && is_sorted(sw_lt::<T, F>(f0), l_xs) && is_sorted(sw_lt::<T, F>(f0), r_xs)) &*&
    (!check_sorted || is_swo::<T>(sw_lt::<T, F>(f0)) == true);
@*/

/*@
lem array_snoc<T>(p: *T, n: usize, v: T)
    req p[..n] |-> ?xs &*& *(p + n) |-> v;
    ens p[..n + 1] |-> append(xs, [v]);
{
    if n == 0 {
        open array(p, 0, xs);
        points_to_limits(p);
        close array(p + 1, 0, nil);
        close array(p, 1, [v]);
    } else {
        open array(p, n, xs);
        array_snoc(p + 1, n - 1, v);
        close array(p, n + 1, cons(head(xs), append(tail(xs), [v])));
    }
}

lem bimerge_put_pair<T>(
    src: *T, m: usize, rlen: usize, l_xs: list<T>, r_xs: list<T>, li: i32, ri: i32
)
    req src[..li] |-> take(li, l_xs) &*& *(src + li) |-> nth(li, l_xs) &*& (src + li + 1)[..m - li - 1] |-> drop(li + 1, l_xs) &*&
        (src + m)[..ri] |-> take(ri, r_xs) &*& *(src + m + ri) |-> nth(ri, r_xs) &*& (src + m + ri + 1)[..rlen - ri - 1] |-> drop(ri + 1, r_xs) &*&
        0 <= li &*& li < m &*& length(l_xs) == m &*&
        0 <= ri &*& ri < rlen &*& length(r_xs) == rlen &*&
        bimerge_zst_facts(l_xs, r_xs);
    ens src[..m] |-> l_xs &*& (src + m)[..rlen] |-> r_xs &*&
        bimerge_zst_facts(l_xs, r_xs);
{
    if std::mem::size_of::<T>() == 0 {
        open bimerge_zst_facts(l_xs, r_xs);
        forall_eq_nth(l_xs, head(l_xs), li);
        forall_eq_nth(r_xs, head(l_xs), ri);
        close bimerge_zst_facts(l_xs, r_xs);
    }
    array_put_elem(src, m, li, nth(li, l_xs));
    take_drop_nth(l_xs, li);
    array_put_elem(src + m, rlen, ri, nth(ri, r_xs));
    take_drop_nth(r_xs, ri);
}

lem bimerge_dst_rev_sub1_limits<T>(dst0: *T, len: usize, i: usize)
    req dst0[..i + 1] |-> ?up &*& array_(dst0 + i + 1, len - 2 * i - 2, _) &*&
        0 <= i &*& 2 * i + 2 <= len;
    ens dst0[..i + 1] |-> up &*& array_(dst0 + i + 1, len - 2 * i - 2, _) &*&
        pointer_within_limits((dst0 + (len - 1 - i)) - 1) == true;
{
    if len - 2 * i - 2 == 0 {
        array_split(dst0, i);
        open array(dst0 + i, 1, _);
        points_to_limits(dst0 + i);
        close array(dst0 + i, 1, drop(i, up));
        array_join(dst0);
    } else {
        array__split(dst0 + i + 1, len - 2 * i - 3);
        open array_(dst0 + (len - 2 - i), 1, _);
        points_to__limits(dst0 + (len - 2 - i));
        close array_(dst0 + (len - 2 - i), 1, _);
        array__join(dst0 + i + 1);
    }
}

lem bimerge_init_lem<T, F>(src: *T, dst0: *T, len: usize, m: usize, rlen: usize, f0: F)
    req src[..len] |-> ?vs &*& dst0[..len] |-> _ &*&
        len >= 2 &*& m == len / 2 &*& rlen == len - m &*& m >= 1 &*& rlen >= 1 &*&
        len * std::mem::size_of::<T>() <= isize::MAX;
    ens src[..m] |-> take(m, vs) &*& (src + m)[..rlen] |-> drop(m, vs) &*&
        dst0[..len] |-> _ &*&
        pointer_within_limits(src + (m - 1)) == true &*&
        pointer_within_limits(src + m) == true &*&
        pointer_within_limits(src + (len - 1)) == true &*&
        pointer_within_limits(dst0 + (len - 1)) == true &*&
        (m - 1) * std::mem::size_of::<T>() <= isize::MAX &*&
        m * std::mem::size_of::<T>() <= isize::MAX &*&
        (len - 1) * std::mem::size_of::<T>() <= isize::MAX &*&
        bimerge_zst_facts(take(m, vs), drop(m, vs)) &*&
        bimerge_cmp_inv::<T, F>(f0, f0) &*&
        exists::<bool>(?check_sorted) &*&
        bimerge_sorted_pre::<T, F>(f0, take(m, vs), drop(m, vs), check_sorted);
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(m - 1, len, std::mem::size_of::<T>());
    mul_mono_l(m, len, std::mem::size_of::<T>());
    mul_mono_l(len - 1, len, std::mem::size_of::<T>());
    mul_mono_l(1, len, std::mem::size_of::<T>());
    array_split(src, m);
    array_split(src, m - 1);
    array_join(src);
    array_split(src + m, rlen - 1);
    array_join(src + m);
    array__split(dst0, len - 1);
    array__join(dst0);
    let l_xs = take(m, vs);
    let r_xs = drop(m, vs);
    if std::mem::size_of::<T>() == 0 {
        open array(src, m, l_xs);
        zst_array_all_eq(src + 1, m - 1, src, head(l_xs));
        zst_array_all_eq(src + m, rlen, src, head(l_xs));
        close array(src, m, l_xs);
    }
    let cs = is_sw_order::<T, F>(f0) && is_sorted(sw_lt::<T, F>(f0), l_xs) && is_sorted(sw_lt::<T, F>(f0), r_xs);
    if cs {
        is_sw_order_implies_swo::<T, F>(f0);
    }
    close bimerge_zst_facts(l_xs, r_xs);
    close bimerge_cmp_inv::<T, F>(f0, f0);
    close bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, cs);
    close exists::<bool>(cs);
}

lem bimerge_prep_dn_bounds<T>(src: *T, m: usize, rlen: usize, lr: i32, rr: i32)
    req src[..m] |-> ?l_xs &*& (src + m)[..rlen] |-> ?r_xs &*&
        0 <= lr &*& lr < m &*& 0 <= rr &*& rr < rlen;
    ens src[..m] |-> l_xs &*& (src + m)[..rlen] |-> r_xs &*&
        bimerge_dn_bounds(src, m, rlen, lr, rr);
{
    if std::mem::size_of::<T>() > 0 {
        if m - 1 - lr > 0 {
            array_split(src, m - 2 - lr);
            array_join(src);
        }
        if rlen - 1 - rr > 0 {
            array_split(src + m, rlen - 2 - rr);
            array_join(src + m);
        }
    } else {
        open array(src, m, l_xs);
        points_to_limits(src);
        close array(src, m, l_xs);
        open array(src + m, rlen, r_xs);
        points_to_limits(src + m);
        close array(src + m, rlen, r_xs);
    }
    close bimerge_dn_bounds(src, m, rlen, lr, rr);
}
@*/

/*@
lem bimerge_step_up_lem<T, F>(
    f0: F, f_cur: F, f_next: F, src: *T, m: usize, l_xs: list<T>, r_xs: list<T>,
    l: i32, r: i32, left0: *T, right0: *T, left1: *T, right1: *T,
    up_out: list<T>, is_l_up: bool, check_sorted: bool
)
    req bimerge_up_inv(sw_lt::<T, F>(f0), l_xs, r_xs, l, r, up_out, check_sorted) &*&
        bimerge_zst_facts(l_xs, r_xs) &*&
        bimerge_cmp_inv::<T, F>(f0, f_cur) &*&
        bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted) &*&
        merge_up_post(f_cur, f_next, nth(l, l_xs), nth(r, r_xs), is_l_up) &*&
        0 <= l &*& l < length(l_xs) &*& 0 <= r &*& r < length(r_xs) &*& length(l_xs) == m &*&
        left0 == src + l &*& right0 == src + m + r &*&
        left1 == std::hint::select_val(is_l_up, left0 + 1, left0) &*&
        right1 == std::hint::select_val(is_l_up, right0, right0 + 1);
    ens bimerge_up_idx(?l1, ?r1) &*&
        bimerge_zst_facts(l_xs, r_xs) &*&
        bimerge_cmp_inv::<T, F>(f0, f_next) &*&
        bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted) &*&
        0 <= l1 &*& l1 <= l + 1 &*& 0 <= r1 &*& r1 <= r + 1 &*& l1 + r1 == l + r + 1 &*&
        left1 == src + l1 &*& right1 == src + m + r1 &*&
        bimerge_up_inv(
            sw_lt::<T, F>(f0), l_xs, r_xs, l1, r1,
            append(up_out, [std::hint::select_val(is_l_up, nth(l, l_xs), nth(r, r_xs))]),
            check_sorted
        );
{
    let lt = sw_lt::<T, F>(f0);
    open bimerge_up_inv(lt, l_xs, r_xs, l, r, up_out, check_sorted);
    open bimerge_zst_facts(l_xs, r_xs);
    open bimerge_cmp_inv::<T, F>(f0, f_cur);
    open bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted);
    open merge_up_post(f_cur, f_next, nth(l, l_xs), nth(r, r_xs), is_l_up);
    std::hint::select_val_elim(is_l_up, left0 + 1, left0);
    std::hint::select_val_elim(is_l_up, right0, right0 + 1);
    std::hint::select_val_elim(is_l_up, nth(l, l_xs), nth(r, r_xs));
    if is_l_up {
        bimerge_up_step(lt, l_xs, r_xs, up_out, l, r, true, check_sorted);
        if std::mem::size_of::<T>() == 0 {
            forall_eq_nth(l_xs, head(l_xs), l);
            forall_append(up_out, [nth(l, l_xs)], (eq)(head(l_xs)));
        }
        close bimerge_up_idx(l + 1, r);
        close bimerge_up_inv(
            lt, l_xs, r_xs, l + 1, r,
            append(up_out, [std::hint::select_val(is_l_up, nth(l, l_xs), nth(r, r_xs))]),
            check_sorted
        );
    } else {
        bimerge_up_step(lt, l_xs, r_xs, up_out, l, r, false, check_sorted);
        if std::mem::size_of::<T>() == 0 {
            forall_eq_nth(r_xs, head(l_xs), r);
            forall_append(up_out, [nth(r, r_xs)], (eq)(head(l_xs)));
        }
        close bimerge_up_idx(l, r + 1);
        close bimerge_up_inv(
            lt, l_xs, r_xs, l, r + 1,
            append(up_out, [std::hint::select_val(is_l_up, nth(l, l_xs), nth(r, r_xs))]),
            check_sorted
        );
    }
    close bimerge_zst_facts(l_xs, r_xs);
    close bimerge_cmp_inv::<T, F>(f0, f_next);
    close bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted);
}

lem bimerge_step_dn_lem<T, F>(
    f0: F, f_cur: F, f_next: F, src: *T, m: usize, rlen: usize, l_xs: list<T>, r_xs: list<T>,
    lr: i32, rr: i32, left_rev0: *T, right_rev0: *T, left_rev1: *T, right_rev1: *T,
    dn_out: list<T>, is_l_dn: bool, check_sorted: bool
)
    req bimerge_dn_inv(sw_lt::<T, F>(f0), l_xs, r_xs, lr, rr, dn_out, check_sorted) &*&
        bimerge_zst_facts(l_xs, r_xs) &*&
        bimerge_cmp_inv::<T, F>(f0, f_cur) &*&
        bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted) &*&
        bimerge_dn_bounds(src, m, rlen, lr, rr) &*&
        merge_down_post(f_cur, f_next, left_rev0, right_rev0, left_rev1, right_rev1, nth(m - 1 - lr, l_xs), nth(rlen - 1 - rr, r_xs), is_l_dn) &*&
        0 <= lr &*& lr < m &*& 0 <= rr &*& rr < rlen &*& length(l_xs) == m &*& length(r_xs) == rlen &*&
        left_rev0 == src + (m - 1 - lr) &*& right_rev0 == src + (m + rlen - 1 - rr) &*&
        left_rev1 == std::hint::select_val(is_l_dn, left_rev0, ptr_wrap_sub_1(left_rev0)) &*&
        right_rev1 == std::hint::select_val(is_l_dn, ptr_wrap_sub_1(right_rev0), right_rev0);
    ens bimerge_dn_idx(?lr1, ?rr1) &*&
        bimerge_zst_facts(l_xs, r_xs) &*&
        bimerge_cmp_inv::<T, F>(f0, f_next) &*&
        bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted) &*&
        0 <= lr1 &*& lr1 <= lr + 1 &*& 0 <= rr1 &*& rr1 <= rr + 1 &*& lr1 + rr1 == lr + rr + 1 &*&
        bimerge_rev_ptrs(src, m, rlen, lr1, rr1, left_rev1, right_rev1) &*&
        bimerge_dn_inv(
            sw_lt::<T, F>(f0), l_xs, r_xs, lr1, rr1,
            cons(std::hint::select_val(is_l_dn, nth(rlen - 1 - rr, r_xs), nth(m - 1 - lr, l_xs)), dn_out),
            check_sorted
        );
{
    let lt = sw_lt::<T, F>(f0);
    open bimerge_dn_inv(lt, l_xs, r_xs, lr, rr, dn_out, check_sorted);
    open bimerge_zst_facts(l_xs, r_xs);
    open bimerge_cmp_inv::<T, F>(f0, f_cur);
    open bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted);
    open bimerge_dn_bounds(src, m, rlen, lr, rr);
    open merge_down_post(f_cur, f_next, left_rev0, right_rev0, left_rev1, right_rev1, nth(m - 1 - lr, l_xs), nth(rlen - 1 - rr, r_xs), is_l_dn);
    std::hint::select_val_elim(is_l_dn, left_rev0, ptr_wrap_sub_1(left_rev0));
    std::hint::select_val_elim(is_l_dn, ptr_wrap_sub_1(right_rev0), right_rev0);
    std::hint::select_val_elim(is_l_dn, nth(rlen - 1 - rr, r_xs), nth(m - 1 - lr, l_xs));
    if is_l_dn {
        bimerge_down_step(lt, l_xs, r_xs, dn_out, lr, rr, true, check_sorted);
        if std::mem::size_of::<T>() == 0 {
            forall_eq_nth(r_xs, head(l_xs), rlen - 1 - rr);
        }
        close bimerge_dn_idx(lr, rr + 1);
        close bimerge_rev_ptrs(src, m, rlen, lr, rr + 1, left_rev1, right_rev1);
        close bimerge_dn_inv(
            lt, l_xs, r_xs, lr, rr + 1,
            cons(std::hint::select_val(is_l_dn, nth(rlen - 1 - rr, r_xs), nth(m - 1 - lr, l_xs)), dn_out),
            check_sorted
        );
    } else {
        bimerge_down_step(lt, l_xs, r_xs, dn_out, lr, rr, false, check_sorted);
        if std::mem::size_of::<T>() == 0 {
            forall_eq_nth(l_xs, head(l_xs), m - 1 - lr);
        }
        close bimerge_dn_idx(lr + 1, rr);
        close bimerge_rev_ptrs(src, m, rlen, lr + 1, rr, left_rev1, right_rev1);
        close bimerge_dn_inv(
            lt, l_xs, r_xs, lr + 1, rr,
            cons(std::hint::select_val(is_l_dn, nth(rlen - 1 - rr, r_xs), nth(m - 1 - lr, l_xs)), dn_out),
            check_sorted
        );
    }
    close bimerge_zst_facts(l_xs, r_xs);
    close bimerge_cmp_inv::<T, F>(f0, f_next);
    close bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted);
}
@*/

/*@
lem ptr_lt_order<T>(base: *T, a: i32, b: i32)
    req 0 <= a &*& 0 <= b &*& std::mem::size_of::<T>() > 0 &*&
        pointer_within_limits(base + a) == true &*& pointer_within_limits(base + b) == true;
    ens (base + a < base + b) == (a < b);
{
    if a < b {
        mul_mono_l(a + 1, b, std::mem::size_of::<T>());
    } else if b < a {
        mul_mono_l(b + 1, a, std::mem::size_of::<T>());
    }
}

lem array_append_exact<T>(p: *T, n1: usize, n2: usize)
    req p[..n1] |-> ?xs &*& (p + n1)[..n2] |-> ?ys;
    ens p[..n1 + n2] |-> append(xs, ys);
{
    if n1 == 0 {
        open array(p, 0, xs);
    } else {
        open array(p, n1, xs);
        array_append_exact(p + 1, n1 - 1, n2);
        close array(p, n1 + n2, cons(head(xs), append(tail(xs), ys)));
    }
}

lem bimerge_resolve_ends_lem<T>(
    src: *T, m: usize, rlen: usize, lr_f: i32, rr_f: i32,
    left_rev: *T, right_rev: *T, left_end: *T, right_end: *T
)
    req src[..m] |-> ?l_xs &*& (src + m)[..rlen] |-> ?r_xs &*&
        0 <= lr_f &*& lr_f <= m &*& 0 <= rr_f &*& rr_f <= rlen &*&
        bimerge_rev_ptrs(src, m, rlen, lr_f, rr_f, left_rev, right_rev) &*&
        ptr_wrap_add_1_post(left_rev, src, left_end) &*&
        ptr_wrap_add_1_post(right_rev, src + m, right_end);
    ens src[..m] |-> l_xs &*& (src + m)[..rlen] |-> r_xs &*&
        left_end == src + (m - lr_f) &*& right_end == src + m + (rlen - rr_f);
{
    open bimerge_rev_ptrs(src, m, rlen, lr_f, rr_f, left_rev, right_rev);
    open ptr_wrap_add_1_post(left_rev, src, left_end);
    open ptr_wrap_add_1_post(right_rev, src + m, right_end);
    if lr_f < m {
        array_split(src, m - 1 - lr_f);
        open array(src + (m - 1 - lr_f), lr_f + 1, _);
        points_to_limits(src + (m - 1 - lr_f));
        close array(src + (m - 1 - lr_f), lr_f + 1, drop(m - 1 - lr_f, l_xs));
        array_join(src);
    }
    if rr_f < rlen {
        array_split(src + m, rlen - 1 - rr_f);
        open array(src + m + (rlen - 1 - rr_f), rr_f + 1, _);
        points_to_limits(src + m + (rlen - 1 - rr_f));
        close array(src + m + (rlen - 1 - rr_f), rr_f + 1, drop(rlen - 1 - rr_f, r_xs));
        array_join(src + m);
    }
}

lem bimerge_odd_left_lt_lem<T>(src: *T, m: usize, l_f: i32, lr_f: i32)
    req src[..m] |-> ?l_xs &*& 0 <= l_f &*& l_f <= m &*& 0 <= lr_f &*& lr_f <= m &*&
        src + l_f < src + (m - lr_f);
    ens src[..m] |-> l_xs &*& l_f < m - lr_f &*& l_f < m;
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    if std::mem::size_of::<T>() > 0 {
        array_split(src, l_f);
        array_join(src);
        array_split(src, m - lr_f);
        array_join(src);
        ptr_lt_order(src, l_f, m - lr_f);
    }
}

lem bimerge_odd_add_limits_lem<T>(src: *T, m: usize, rlen: usize, l2: i32, r2: i32)
    req src[..m] |-> ?l_xs &*& (src + m)[..rlen] |-> ?r_xs &*&
        0 <= l2 &*& l2 <= m &*& 0 <= r2 &*& r2 <= rlen;
    ens src[..m] |-> l_xs &*& (src + m)[..rlen] |-> r_xs &*&
        pointer_within_limits(src + l2) == true &*&
        pointer_within_limits((src + m) + r2) == true;
{
    array_split(src, l2);
    array_join(src);
    array_split(src + m, r2);
    array_join(src + m);
}

lem bimerge_finalize_odd_lem<T, F>(
    t: thread_id_t, f0: F, f_final: F, src: *T, dst0: *T, len: usize, m: usize, rlen: usize,
    vs: list<T>, l_xs: list<T>, r_xs: list<T>, up_f: list<T>, dn_f: list<T>,
    l_f: i32, r_f: i32, lr_f: i32, rr_f: i32, ln: bool, v_mid: T, check_sorted: bool
)
    req src[..m] |-> l_xs &*& (src + m)[..rlen] |-> r_xs &*&
        dst0[..len] |-> append(up_f, cons(v_mid, dn_f)) &*&
        foreach(vs, own::<T>(t)) &*&
        len >= 2 &*& m == len / 2 &*& rlen == len - m &*& len % 2 != 0 &*&
        l_xs == take(m, vs) &*& r_xs == drop(m, vs) &*& length(vs) == len &*&
        0 <= l_f &*& l_f <= m &*& 0 <= r_f &*& r_f <= m &*& l_f + r_f == m &*&
        0 <= lr_f &*& lr_f <= m &*& 0 <= rr_f &*& rr_f <= m &*& lr_f + rr_f == m &*&
        (if ln { l_f < m && v_mid == nth(l_f, l_xs) } else { r_f < rlen && v_mid == nth(r_f, r_xs) }) &*&
        src + (l_f + (if ln { 1 } else { 0 })) == src + (m - lr_f) &*&
        src + m + (r_f + (if ln { 0 } else { 1 })) == src + m + (rlen - rr_f) &*&
        bimerge_zst_facts(l_xs, r_xs) &*&
        bimerge_cmp_inv::<T, F>(f0, f_final) &*&
        bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted) &*&
        bimerge_up_inv(sw_lt::<T, F>(f0), l_xs, r_xs, l_f, r_f, up_f, check_sorted) &*&
        bimerge_dn_inv(sw_lt::<T, F>(f0), l_xs, r_xs, lr_f, rr_f, dn_f, check_sorted);
    ens src[..len] |-> vs &*&
        dst0[..len] |-> append(up_f, cons(v_mid, dn_f)) &*&
        foreach(append(up_f, cons(v_mid, dn_f)), own::<T>(t)) &*&
        is_perm(append(up_f, cons(v_mid, dn_f)), vs) == true &*&
        (!is_sw_order::<T, F>(f0) || (
            is_sw_order::<T, F>(f_final) && sw_lt::<T, F>(f_final) == sw_lt::<T, F>(f0) &&
            (!(is_sorted(sw_lt::<T, F>(f0), l_xs) && is_sorted(sw_lt::<T, F>(f0), r_xs)) ||
             is_sorted(sw_lt::<T, F>(f0), append(up_f, cons(v_mid, dn_f))))
        ));
{
    let dst_all = append(up_f, cons(v_mid, dn_f));
    open bimerge_zst_facts(l_xs, r_xs);
    open bimerge_cmp_inv::<T, F>(f0, f_final);
    open bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted);
    open bimerge_up_inv(sw_lt::<T, F>(f0), l_xs, r_xs, l_f, r_f, up_f, check_sorted);
    open bimerge_dn_inv(sw_lt::<T, F>(f0), l_xs, r_xs, lr_f, rr_f, dn_f, check_sorted);
    array_append_exact(src, m, rlen);
    append_take_drop_n(vs, m);
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    is_perm_length(up_f, append(take(l_f, l_xs), take(r_f, r_xs)));
    is_perm_length(dn_f, append(drop(m - lr_f, l_xs), drop(rlen - rr_f, r_xs)));
    if std::mem::size_of::<T>() == 0 {
        if ln {
            forall_eq_nth(l_xs, head(l_xs), l_f);
        } else {
            forall_eq_nth(r_xs, head(l_xs), r_f);
        }
        forall_append(up_f, cons(v_mid, dn_f), (eq)(head(l_xs)));
        forall_append(l_xs, r_xs, (eq)(head(l_xs)));
        zst_list_perm_only(dst_all, vs, head(l_xs));
        is_perm_foreach_own(t, dst_all, vs);
        if check_sorted {
            zst_list_sorted_and_perm(sw_lt::<T, F>(f0), dst_all, vs, head(l_xs));
        }
    } else {
        let lf2 = l_f + (if ln { 1 } else { 0 });
        let rf2 = r_f + (if ln { 0 } else { 1 });
        ptr_add_eq_cancel(src, lf2, m - lr_f);
        ptr_add_eq_cancel(src + m, rf2, rlen - rr_f);
        bimerge_odd_step_perm(l_xs, r_xs, up_f, l_f, r_f, ln);
        append_assoc(up_f, [v_mid], dn_f);
        bimerge_perm_only(l_xs, r_xs, append(up_f, [v_mid]), dn_f, lf2, rf2, lr_f, rr_f);
        is_perm_foreach_own(t, dst_all, vs);
        if check_sorted {
            bimerge_finish_odd(sw_lt::<T, F>(f0), l_xs, r_xs, up_f, dn_f, l_f, r_f, lr_f, rr_f);
        }
    }
}

lem bimerge_finalize_even_lem<T, F>(
    t: thread_id_t, f0: F, f_final: F, src: *T, dst0: *T, len: usize, m: usize, rlen: usize,
    vs: list<T>, l_xs: list<T>, r_xs: list<T>, up_f: list<T>, dn_f: list<T>,
    l_f: i32, r_f: i32, lr_f: i32, rr_f: i32, check_sorted: bool
)
    req src[..m] |-> l_xs &*& (src + m)[..rlen] |-> r_xs &*&
        dst0[..m] |-> up_f &*& array_(dst0 + m, 0, _) &*& (dst0 + m)[..m] |-> dn_f &*&
        foreach(vs, own::<T>(t)) &*&
        len >= 2 &*& m == len / 2 &*& rlen == len - m &*& len % 2 == 0 &*&
        l_xs == take(m, vs) &*& r_xs == drop(m, vs) &*& length(vs) == len &*&
        0 <= l_f &*& l_f <= m &*& 0 <= r_f &*& r_f <= m &*& l_f + r_f == m &*&
        0 <= lr_f &*& lr_f <= m &*& 0 <= rr_f &*& rr_f <= m &*& lr_f + rr_f == m &*&
        src + l_f == src + (m - lr_f) &*&
        src + m + r_f == src + m + (rlen - rr_f) &*&
        bimerge_zst_facts(l_xs, r_xs) &*&
        bimerge_cmp_inv::<T, F>(f0, f_final) &*&
        bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted) &*&
        bimerge_up_inv(sw_lt::<T, F>(f0), l_xs, r_xs, l_f, r_f, up_f, check_sorted) &*&
        bimerge_dn_inv(sw_lt::<T, F>(f0), l_xs, r_xs, lr_f, rr_f, dn_f, check_sorted);
    ens src[..len] |-> vs &*&
        dst0[..len] |-> append(up_f, dn_f) &*&
        foreach(append(up_f, dn_f), own::<T>(t)) &*&
        is_perm(append(up_f, dn_f), vs) == true &*&
        (!is_sw_order::<T, F>(f0) || (
            is_sw_order::<T, F>(f_final) && sw_lt::<T, F>(f_final) == sw_lt::<T, F>(f0) &&
            (!(is_sorted(sw_lt::<T, F>(f0), l_xs) && is_sorted(sw_lt::<T, F>(f0), r_xs)) ||
             is_sorted(sw_lt::<T, F>(f0), append(up_f, dn_f)))
        ));
{
    let dst_all = append(up_f, dn_f);
    open bimerge_zst_facts(l_xs, r_xs);
    open bimerge_cmp_inv::<T, F>(f0, f_final);
    open bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted);
    open bimerge_up_inv(sw_lt::<T, F>(f0), l_xs, r_xs, l_f, r_f, up_f, check_sorted);
    open bimerge_dn_inv(sw_lt::<T, F>(f0), l_xs, r_xs, lr_f, rr_f, dn_f, check_sorted);
    open array_(dst0 + m, 0, _);
    div_rem_nonneg(len, 2);
    array_append_exact(dst0, m, m);
    array_append_exact(src, m, rlen);
    append_take_drop_n(vs, m);
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    is_perm_length(up_f, append(take(l_f, l_xs), take(r_f, r_xs)));
    is_perm_length(dn_f, append(drop(m - lr_f, l_xs), drop(rlen - rr_f, r_xs)));
    if std::mem::size_of::<T>() == 0 {
        forall_append(up_f, dn_f, (eq)(head(l_xs)));
        forall_append(l_xs, r_xs, (eq)(head(l_xs)));
        zst_list_perm_only(dst_all, vs, head(l_xs));
        is_perm_foreach_own(t, dst_all, vs);
        if check_sorted {
            zst_list_sorted_and_perm(sw_lt::<T, F>(f0), dst_all, vs, head(l_xs));
        }
    } else {
        ptr_add_eq_cancel(src, l_f, m - lr_f);
        ptr_add_eq_cancel(src + m, r_f, rlen - rr_f);
        bimerge_perm_only(l_xs, r_xs, up_f, dn_f, l_f, r_f, lr_f, rr_f);
        is_perm_foreach_own(t, dst_all, vs);
        if check_sorted {
            bimerge_finish_even(sw_lt::<T, F>(f0), l_xs, r_xs, up_f, dn_f, l_f, r_f, lr_f, rr_f);
        }
    }
}
@*/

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
req thread_token(?t) &*& t == currentThread &*&
    (v as *T)[..v.len()] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    v.len() >= 2 &*&
    dst[..v.len()] |-> _ &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    (v as *T)[..v.len()] |-> vs &*&
    dst[..v.len()] |-> ?vs_dst &*& foreach(vs_dst, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    is_perm(vs_dst, vs) == true &*&
    (!is_sw_order::<T, F>(f0) || (
        is_sw_order::<T, F>(f1) && sw_lt::<T, F>(f1) == sw_lt::<T, F>(f0) &&
        (!(is_sorted(sw_lt::<T, F>(f0), take(v.len() / 2, vs)) &&
           is_sorted(sw_lt::<T, F>(f0), drop(v.len() / 2, vs))) ||
         is_sorted(sw_lt::<T, F>(f0), vs_dst))
    ));
@*/
{
    let len = v.len();
    //@ std::slice::slice_len_range(v);
    let src = slice_as_ptr_freeze__VeriFast_wrapper(v);

    let len_div_2 = len / 2;
    //@ div_rem_nonneg(len, 2);
    //@ let m = len_div_2;
    //@ let rlen = len - m;
    //@ let l_xs = take(m, vs);
    //@ let r_xs = drop(m, vs);
    //@ let dst0 = dst;

    // SAFETY: The caller has to ensure that len >= 2.
    unsafe {
        intrinsics::assume(len_div_2 != 0); // This can avoid useless code-gen.
    }

    // SAFETY: no matter what the result of the user-provided comparison function
    // is, all 4 read pointers will always be in-bounds. Writing `dst` and `dst_rev`
    // will always be in bounds if the caller guarantees that `dst` is valid for
    // `v.len()` writes.
    unsafe {
        //@ bimerge_init_lem::<T, F>(src, dst0, len, m, rlen, f0);
        //@ open exists::<bool>(?check_sorted);
        let mut left = src;
        let mut right = src.add(len_div_2);
        let mut dst_cur = dst;

        let mut left_rev = src.add(len_div_2 - 1);
        let mut right_rev = src.add(len - 1);
        let mut dst_rev = dst_cur.add(len - 1);

        //@ close array(dst0, 0, nil);
        //@ close array(dst0 + len, 0, nil);
        //@ close bimerge_up_inv(sw_lt::<T, F>(f0), l_xs, r_xs, 0, 0, nil, check_sorted);
        //@ close bimerge_dn_inv(sw_lt::<T, F>(f0), l_xs, r_xs, 0, 0, nil, check_sorted);
        //@ close bimerge_rev_ptrs(src, m, rlen, 0, 0, left_rev, right_rev);
        //@ close bimerge_up_idx(0, 0);
        //@ close bimerge_dn_idx(0, 0);
        let r_range = core::ops::Range { start: 0, end: len_div_2 };
        let mut it = r_range.into_iter();
        loop {
            /*@
            inv thread_token(t) &*&
                it |-> ?it_cur &*& it_cur.end == m &*& 0 <= it_cur.start &*& it_cur.start <= m &*&
                up_res.0 |-> _ &*& up_res.1 |-> _ &*& up_res.2 |-> _ &*& struct_std_tuple_3__padding(&up_res) &*&
                dn_res.0 |-> _ &*& dn_res.1 |-> _ &*& dn_res.2 |-> _ &*& struct_std_tuple_3__padding(&dn_res) &*&
                bimerge_up_idx(?l, ?r) &*&
                bimerge_dn_idx(?lr, ?rr) &*&
                0 <= l &*& l <= it_cur.start &*& 0 <= r &*& r <= it_cur.start &*& l + r == it_cur.start &*&
                0 <= lr &*& lr <= it_cur.start &*& 0 <= rr &*& rr <= it_cur.start &*& lr + rr == it_cur.start &*&
                left == src + l &*& right == src + m + r &*&
                dst_cur == dst0 + it_cur.start &*&
                dst_rev == dst0 + (len - 1 - it_cur.start) &*&
                bimerge_rev_ptrs(src, m, rlen, lr, rr, left_rev, right_rev) &*&
                src[..m] |-> l_xs &*& (src + m)[..rlen] |-> r_xs &*&
                dst0[..it_cur.start] |-> ?up_out &*&
                array_(dst0 + it_cur.start, len - 2 * it_cur.start, _) &*&
                (dst0 + (len - it_cur.start))[..it_cur.start] |-> ?dn_out &*&
                *is_less |-> ?f_cur &*& <F>.own(t, f_cur) &*&
                bimerge_zst_facts(l_xs, r_xs) &*&
                bimerge_cmp_inv::<T, F>(f0, f_cur) &*&
                bimerge_sorted_pre::<T, F>(f0, l_xs, r_xs, check_sorted) &*&
                bimerge_up_inv(sw_lt::<T, F>(f0), l_xs, r_xs, l, r, up_out, check_sorted) &*&
                bimerge_dn_inv(sw_lt::<T, F>(f0), l_xs, r_xs, lr, rr, dn_out, check_sorted);
            @*/
            let it_ref = &mut it;
            let opt = it_ref.next();
            match opt {
                None => break,
                Some(_) => {
                    //@ let i = it_cur.start;
                    //@ let left0 = left;
                    //@ let right0 = right;
                    //@ let left_rev0 = left_rev;
                    //@ let right_rev0 = right_rev;
                    //@ open bimerge_up_idx(l, r);
                    //@ open bimerge_dn_idx(lr, rr);
                    /*@ {
                    array_get_elem(src, m, l);
                    array_get_elem(src + m, rlen, r);
                    open array_(dst0 + i, len - 2 * i, _);
                    } @*/
                    let mut up_res = merge_up(left, right, dst_cur, is_less);
                    left = up_res.0;
                    right = up_res.1;
                    dst_cur = up_res.2;
                    //@ open exists::<bool>(?is_l_up);
                    //@ assert *is_less |-> ?f_mid;
                    /*@ {
                    bimerge_put_pair(src, m, rlen, l_xs, r_xs, l, r);
                    array_snoc(dst0, i, std::hint::select_val(is_l_up, nth(l, l_xs), nth(r, r_xs)));
                    bimerge_step_up_lem::<T, F>(f0, f_cur, f_mid, src, m, l_xs, r_xs, l, r, left0, right0, left, right, up_out, is_l_up, check_sorted);
                    open bimerge_rev_ptrs(src, m, rlen, lr, rr, left_rev0, right_rev0);
                    bimerge_prep_dn_bounds(src, m, rlen, lr, rr);
                    array_get_elem(src, m, m - 1 - lr);
                    array_get_elem(src + m, rlen, rlen - 1 - rr);
                    array__split(dst0 + i + 1, len - 2 * i - 2);
                    bimerge_dst_rev_sub1_limits(dst0, len, i);
                    open array_(dst0 + (len - 1 - i), 1, _);
                    open array_(dst0 + (len - i), 0, _);
                    } @*/
                    let mut dn_res = merge_down(left_rev, right_rev, dst_rev, is_less);
                    left_rev = dn_res.0;
                    right_rev = dn_res.1;
                    dst_rev = dn_res.2;
                    //@ open exists::<bool>(?is_l_dn);
                    //@ assert *is_less |-> ?f_end;
                    /*@ {
                    bimerge_put_pair(src, m, rlen, l_xs, r_xs, m - 1 - lr, rlen - 1 - rr);
                    points_to_limits(dst0 + (len - 1 - i));
                    close array(dst0 + (len - 1 - i), i + 1, cons(std::hint::select_val(is_l_dn, nth(rlen - 1 - rr, r_xs), nth(m - 1 - lr, l_xs)), dn_out));
                    bimerge_step_dn_lem::<T, F>(f0, f_mid, f_end, src, m, rlen, l_xs, r_xs, lr, rr, left_rev0, right_rev0, left_rev, right_rev, dn_out, is_l_dn, check_sorted);
                    } @*/
                }
            }
        }
        //@ open bimerge_up_idx(?l_f, ?r_f);
        //@ open bimerge_dn_idx(?lr_f, ?rr_f);
        //@ assert dst0[..m] |-> ?up_f &*& (dst0 + (len - m))[..m] |-> ?dn_f;
        //@ assert *is_less |-> ?f_final;

        //@ close exists::<*T>(src);
        let left_end = const_ptr_wrapping_add_1__VeriFast_wrapper(left_rev);
        //@ close exists::<*T>(src + m);
        let right_end = const_ptr_wrapping_add_1__VeriFast_wrapper(right_rev);
        //@ bimerge_resolve_ends_lem(src, m, rlen, lr_f, rr_f, left_rev, right_rev, left_end, right_end);
        //@ div_rem_nonneg(len, 2);

        // Odd length, so one element is left unconsumed in the input.
        if !usize_is_multiple_of_2__VeriFast_wrapper(len) {
            let left_nonempty = left < left_end;
            let last_src = if left_nonempty { left } else { right };
            /*@ {
            open array_(dst0 + m, 1, _);
            open array_(dst0 + m + 1, 0, _);
            if left_nonempty {
                bimerge_odd_left_lt_lem(src, m, l_f, lr_f);
                array_get_elem(src, m, l_f);
                points_to_to_array1(src + l_f);
            } else {
                array_get_elem(src + m, rlen, r_f);
                points_to_to_array1(src + m + r_f);
            }
            points_to__to_array_1(dst0 + m);
            } @*/
            ptr::copy_nonoverlapping(last_src, dst_cur, 1);
            /*@ {
            let v_mid = if left_nonempty { nth(l_f, l_xs) } else { nth(r_f, r_xs) };
            if left_nonempty {
                array1_to_points_to(src + l_f);
                array_put_elem(src, m, l_f, nth(l_f, l_xs));
                take_drop_nth(l_xs, l_f);
                bimerge_odd_add_limits_lem(src, m, rlen, l_f + 1, r_f);
            } else {
                array1_to_points_to(src + m + r_f);
                array_put_elem(src + m, rlen, r_f, nth(r_f, r_xs));
                take_drop_nth(r_xs, r_f);
                bimerge_odd_add_limits_lem(src, m, rlen, l_f, r_f + 1);
            }
            array1_to_points_to(dst0 + m);
            points_to_limits(dst0 + m);
            close array(dst0 + m, m + 1, cons(v_mid, dn_f));
            array_append_exact(dst0, m, m + 1);
            close exists::<pair<bool, T>>(pair(left_nonempty, v_mid));
            } @*/
            left = left.add(left_nonempty as usize);
            right = right.add((!left_nonempty) as usize);
        }

        // We now should have consumed the full input exactly once. This can only fail if the
        // user-provided comparison function fails to implement a strict weak ordering. In that case
        // we panic and never access the inconsistent state in dst.
        if left != left_end || right != right_end {
            panic_on_ord_violation();
        }
        /*@ {
        if len % 2 != 0 {
            open exists::<pair<bool, T>>(pair(?ln, ?v_mid));
            bimerge_finalize_odd_lem::<T, F>(t, f0, f_final, src, dst0, len, m, rlen, vs, l_xs, r_xs, up_f, dn_f, l_f, r_f, lr_f, rr_f, ln, v_mid, check_sorted);
        } else {
            bimerge_finalize_even_lem::<T, F>(t, f0, f_final, src, dst0, len, m, rlen, vs, l_xs, r_xs, up_f, dn_f, l_f, r_f, lr_f, rr_f, check_sorted);
        }
        } @*/
    }
}

#[cfg_attr(not(panic = "immediate-abort"), inline(never), cold)]
#[cfg_attr(panic = "immediate-abort", inline)]
fn panic_on_ord_violation() -> !
//@ req thread_token(?t) &*& t == currentThread;
//@ ens false;
//@ safety_proof { call(); }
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
