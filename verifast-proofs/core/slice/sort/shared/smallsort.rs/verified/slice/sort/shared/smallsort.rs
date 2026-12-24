//! This module contains a variety of sort implementations that are optimized for small lengths.

use crate::mem::{self, ManuallyDrop, MaybeUninit};
use crate::slice::sort::shared::FreezeMarker;
use crate::{hint, intrinsics, ptr, slice};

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
    default fn small_sort_threshold() -> usize
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& result == 16;
    //@ on_unwind_ens false; // can't panic
    {
        // Optimal number of comparisons, and good perf.
        SMALL_SORT_FALLBACK_THRESHOLD
    }

    #[inline(always)]
    default fn small_sort<F: FnMut(&T, &T) -> bool>(
        v: &mut [T],
        _scratch: &mut [MaybeUninit<T>],
        is_less: &mut F,
    )
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
        *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
        exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
    @*/
    /*@
    ens thread_token(t) &*&
        // A comparator can change a T with interior mutability. For a Freeze T, these are the same elements as before.
        array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& (!is_Freeze(typeid(T)) || perm(vs1, vs)) &*&
        *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
        // cs: the comparator's calls in this sort. If rel fits their answers, and is an order on these values: sorted (for a Freeze T).
        exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
        (!is_Freeze(typeid(T)) || !fits(rel, cs) || !order_on(rel, vs) || sorted_by(rel, vs1));
    @*/
    // As for insertion_sort_shift_left: shift_panicked gives all elements of v back, each once.
    /*@
    on_unwind_ens thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
        v.len() != 0 &*& array::<T>(v as *T, 0, nil) &*& shift_rest::<T>(t, v as *T, v.len(), vs, ?m, ?us, _) &*& tail_at(?in_loop) &*&
        if in_loop {
            tail_in_loop::<T>(t, v as *T, m, us, ?s, ?xs, ?x, ?ys, ?z, ?k, ?r, ?f) &*& [1/2]lifetime_token(k) &*& [f]ref_initialized::<T>(r) &*&
            *(v as *T + s + 1) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == z)
        } else {
            tail_first::<T>(t, v as *T, m, us, ?xs, ?y, ?z, ?k, ?rx, ?ry, ?fx, ?fy) &*& [1/2]lifetime_token(k) &*&
            [fx]ref_initialized::<T>(rx) &*& [fy]ref_initialized::<T>(ry)
        };
    @*/
    /*@
    safety_proof {
        close exists::<fix(T, T, bool)>(no_relation); // a safe caller doesn't choose a relation
        call();
        assert array::<T>(v as *T, ?n, _);
        if n != v.len() { leak type_interp::<T>(); shift_panicked::<T>(_t, v as *T, v.len()); } else { leak exists::<list<answer<F, T>>>(_); } // after a panic, or not
    }
    @*/
    {
        //@ perm_refl(vs);
        //@ array_length(v as *T);
        //@ open exists::<fix(T, T, bool)>(rel);
        //@ if v.len() < 2 { short_sorted(rel, vs); close exists::<list<answer<F, T>>>(nil); } else { short_sorted(rel, take(1, vs)); close exists::<fix(T, T, bool)>(rel); }
        if v.len() >= 2 {
            insertion_sort_shift_left(v, 1, is_less);
        }
    }
}

impl<T: FreezeMarker> StableSmallSortTypeImpl for T {
    #[inline(always)]
    fn small_sort_threshold() -> usize
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& result == 32;
    //@ on_unwind_ens false; // can't panic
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
    req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true &*&
        array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
        array::<std::mem::MaybeUninit<T>>(scratch as *std::mem::MaybeUninit<T>, scratch.len(), _) &*&
        slice_ptr_valid::<std::mem::MaybeUninit<T>>(scratch as *std::mem::MaybeUninit<T>, scratch.len()) == true &*&
        *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
        exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
    @*/
    /*@
    ens thread_token(t) &*&
        // The same elements as before, in some order. Stable quicksort relies on this: it keeps a copy of its pivot.
        array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& perm(vs1, vs) == true &*&
        array::<std::mem::MaybeUninit<T>>(scratch as *std::mem::MaybeUninit<T>, scratch.len(), _) &*&
        *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
        // cs: the comparator's calls in this sort. If rel fits their answers, and is an order on these values: sorted.
        exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
        (!fits(rel, cs) || !order_on(rel, vs) || sorted_by(rel, vs1));
    @*/
    /*@
    safety_proof {
        leak foreach(_, own::<std::mem::MaybeUninit<T>>(_t));
        close exists::<fix(T, T, bool)>(no_relation); // a safe caller doesn't choose a relation
        call();
        leak exists::<list<answer<F, T>>>(_);
        assert array::<std::mem::MaybeUninit<T>>(_, _, ?ms);
        mu_all_own::<T>(_t, ms);
    }
    @*/
    {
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
    default fn small_sort_threshold() -> usize
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& result == 16;
    //@ on_unwind_ens false; // can't panic
    {
        SMALL_SORT_FALLBACK_THRESHOLD
    }

    #[inline(always)]
    default fn small_sort<F>(v: &mut [T], is_less: &mut F)
    where
        F: FnMut(&T, &T) -> bool,
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
        *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
        exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
    @*/
    /*@
    ens thread_token(t) &*&
        // A comparator can change a T with interior mutability. For a Freeze T, these are the same elements as before.
        array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& (!is_Freeze(typeid(T)) || perm(vs1, vs)) &*&
        *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
        // cs: the comparator's calls in this sort. If rel fits their answers, and is an order on these values: sorted (for a Freeze T).
        exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
        (!is_Freeze(typeid(T)) || !fits(rel, cs) || !order_on(rel, vs) || sorted_by(rel, vs1));
    @*/
    // As for insertion_sort_shift_left: shift_panicked gives all elements of v back, each once.
    /*@
    on_unwind_ens thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
        v.len() != 0 &*& array::<T>(v as *T, 0, nil) &*& shift_rest::<T>(t, v as *T, v.len(), vs, ?m, ?us, _) &*& tail_at(?in_loop) &*&
        if in_loop {
            tail_in_loop::<T>(t, v as *T, m, us, ?s, ?xs, ?x, ?ys, ?z, ?k, ?r, ?f) &*& [1/2]lifetime_token(k) &*& [f]ref_initialized::<T>(r) &*&
            *(v as *T + s + 1) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == z)
        } else {
            tail_first::<T>(t, v as *T, m, us, ?xs, ?y, ?z, ?k, ?rx, ?ry, ?fx, ?fy) &*& [1/2]lifetime_token(k) &*&
            [fx]ref_initialized::<T>(rx) &*& [fy]ref_initialized::<T>(ry)
        };
    @*/
    /*@
    safety_proof {
        close exists::<fix(T, T, bool)>(no_relation); // a safe caller doesn't choose a relation
        call();
        assert array::<T>(v as *T, ?n, _);
        if n != v.len() { leak type_interp::<T>(); shift_panicked::<T>(_t, v as *T, v.len()); } else { leak exists::<list<answer<F, T>>>(_); } // after a panic, or not
    }
    @*/
    {
        small_sort_fallback(v, is_less);
    }
}

impl<T: FreezeMarker> UnstableSmallSortTypeImpl for T {
    #[inline(always)]
    fn small_sort_threshold() -> usize
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true;
    //@ ens thread_token(t);
    {
        <T as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold()
    }

    #[inline(always)]
    fn small_sort<F>(v: &mut [T], is_less: &mut F)
    where
        F: FnMut(&T, &T) -> bool,
    /*@
    req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true &*&
        array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
        *is_less |-> ?f0 &*& <F>.own(t, f0);
    @*/
    /*@
    ens thread_token(t) &*&
        array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*&
        *is_less |-> ?f1 &*& <F>.own(t, f1);
    @*/
    {
        //@ produce_lifetime_token_static();
        <T as UnstableSmallSortFreezeTypeImpl>::small_sort(v, is_less);
    }
}

/// FIXME(const_trait_impl) use original ipnsort approach with choose_unstable_small_sort,
/// as found here <https://github.com/Voultapher/sort-research-rs/blob/438fad5d0495f65d4b72aa87f0b62fc96611dff3/ipnsort/src/smallsort.rs#L83C10-L83C36>.
pub(crate) trait UnstableSmallSortFreezeTypeImpl: Sized + FreezeMarker {
    // Because this trait demands Freeze, VeriFast wants is_Freeze(Self) in the contract of each of its safe fns, also where no version uses it.
    // A safe trait fn can't promise more than any safe version keeps, so nothing about the result. VeriFast checks that the
    // contract of a safe trait fn follows from the one its signature gives. So small_sort here can't promise an order either, nor can
    // the version of UnstableSmallSortTypeImpl::small_sort that calls it.
    fn small_sort_threshold() -> usize;
    //@ req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true;
    //@ ens thread_token(t);

    fn small_sort<F: FnMut(&Self, &Self) -> bool>(v: &mut [Self], is_less: &mut F);
    // `strip_pointer_metadata(v as pointer) as *Self` is `v as *Self`. In a trait, VeriFast doesn't use that Self is Sized, so the
    // short form wouldn't match the versions' own contracts.
    /*@
    req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(Self)) == true &*&
        array::<Self>(strip_pointer_metadata(v as pointer) as *Self, v.len(), ?vs) &*&
        slice_ptr_valid::<Self>(strip_pointer_metadata(v as pointer) as *Self, v.len()) == true &*& foreach(vs, own::<Self>(t)) &*&
        *is_less |-> ?f0 &*& <F>.own(t, f0);
    @*/
    /*@
    ens thread_token(t) &*&
        array::<Self>(strip_pointer_metadata(v as pointer) as *Self, v.len(), ?vs1) &*& foreach(vs1, own::<Self>(t)) &*&
        *is_less |-> ?f1 &*& <F>.own(t, f1);
    @*/
}

impl<T: FreezeMarker> UnstableSmallSortFreezeTypeImpl for T {
    #[inline(always)]
    default fn small_sort_threshold() -> usize
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& (result == 32 || result == 16);
    {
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
    /*@
    req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true &*&
        array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
        *is_less |-> ?f0 &*& <F>.own(t, f0);
    @*/
    /*@
    ens thread_token(t) &*&
        // The same elements as before, in some order.
        array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& perm(vs1, vs) == true &*&
        *is_less |-> ?f1 &*& <F>.own(t, f1);
    @*/
    {
        if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {
            //@ close exists::<fix(T, T, bool)>(no_relation);
            small_sort_general(v, is_less);
            //@ leak exists::<list<answer<F, T>>>(_);
        } else {
            //@ close exists::<fix(T, T, bool)>(no_relation);
            small_sort_fallback(v, is_less);
            //@ leak exists::<list<answer<F, T>>>(_);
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
    //@ req thread_token(?t) &*& t == currentThread;
    //@ ens thread_token(t) &*& (result == 32 || result == 16);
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
    req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true &*&
        array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
        *is_less |-> ?f0 &*& <F>.own(t, f0);
    @*/
    /*@
    ens thread_token(t) &*&
        // The same elements as before, in some order.
        array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& perm(vs1, vs) == true &*&
        *is_less |-> ?f1 &*& <F>.own(t, f1);
    @*/
    {
        if has_efficient_in_place_swap::<T>()
            && (size_of::<T>() * SMALL_SORT_NETWORK_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE
        {
            small_sort_network(v, is_less);
        } else if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {
            //@ close exists::<fix(T, T, bool)>(no_relation);
            small_sort_general(v, is_less);
            //@ leak exists::<list<answer<F, T>>>(_);
        } else {
            //@ close exists::<fix(T, T, bool)>(no_relation);
            small_sort_fallback(v, is_less);
            //@ leak exists::<list<answer<F, T>>>(_);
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
    array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
@*/
/*@
ens thread_token(t) &*&
    // A comparator can change a T with interior mutability. For a Freeze T, these are the same elements as before.
    array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& (!is_Freeze(typeid(T)) || perm(vs1, vs)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    // cs: the comparator's calls in this sort. If rel fits their answers, and is an order on these values: sorted.
    exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
    (!is_Freeze(typeid(T)) || !fits(rel, cs) || !order_on(rel, vs) || sorted_by(rel, vs1));
@*/
// As for insertion_sort_shift_left: shift_panicked gives all elements of v back, each once.
/*@
on_unwind_ens thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    v.len() != 0 &*& array::<T>(v as *T, 0, nil) &*& shift_rest::<T>(t, v as *T, v.len(), vs, ?m, ?us, _) &*& tail_at(?in_loop) &*&
    if in_loop {
        tail_in_loop::<T>(t, v as *T, m, us, ?s, ?xs, ?x, ?ys, ?z, ?k, ?r, ?f) &*& [1/2]lifetime_token(k) &*& [f]ref_initialized::<T>(r) &*&
        *(v as *T + s + 1) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == z)
    } else {
        tail_first::<T>(t, v as *T, m, us, ?xs, ?y, ?z, ?k, ?rx, ?ry, ?fx, ?fy) &*& [1/2]lifetime_token(k) &*&
        [fx]ref_initialized::<T>(rx) &*& [fy]ref_initialized::<T>(ry)
    };
@*/
/*@
safety_proof {
    close exists::<fix(T, T, bool)>(no_relation); // a safe caller doesn't choose a relation
    call();
    assert array::<T>(v as *T, ?n, _);
    if n != v.len() { leak type_interp::<T>(); shift_panicked::<T>(_t, v as *T, v.len()); } else { leak exists::<list<answer<F, T>>>(_); } // after a panic, or not
}
@*/
{
    //@ perm_refl(vs);
    //@ array_length(v as *T);
    //@ open exists::<fix(T, T, bool)>(rel);
    if v.len() >= 2 {
        //@ short_sorted(rel, take(1, vs));
        //@ close exists::<fix(T, T, bool)>(rel);
        insertion_sort_shift_left(v, 1, is_less);
    } else {
        //@ short_sorted(rel, vs);
        //@ close exists::<list<answer<F, T>>>(nil);
    }
}

fn small_sort_general<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(v: &mut [T], is_less: &mut F)
/*@
req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true &*&
    array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
@*/
/*@
ens thread_token(t) &*&
    // The same elements as before, in some order.
    array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& perm(vs1, vs) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    // cs: the comparator's calls. If rel fits their answers and is an order on these values: sorted.
    exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
    (!fits(rel, cs) || !order_on(rel, vs) || sorted_by(rel, vs1));
@*/
/*@
safety_proof {
    close exists::<fix(T, T, bool)>(no_relation); // a safe caller doesn't choose a relation
    call();
    leak exists::<list<answer<F, T>>>(_);
}
@*/
{
    let mut stack_array = MaybeUninit::<[T; SMALL_SORT_GENERAL_SCRATCH_LEN]>::uninit();

    // SAFETY: The memory is backed by `stack_array`, and the operation is safe as long as the len
    // is the same.
    let scratch = unsafe {
        // The original has this call inside the next one. `as_mut_ptr` asks for the whole array, and `from_raw_parts_mut`
        // for its elements, so the proof needs a place between them. The refinement check compares the two.
        let stack_ptr = stack_array.as_mut_ptr() as *mut MaybeUninit<T>;
        /*@
        {
            std::mem::open_MaybeUninit::<[T; 48]>(&stack_array);
            to_u8s_::<[T; 48]>(&stack_array as *[T; 48]);
            from_u8s_::<[T; 48]>(&stack_array as *[T; 48]);
            size_of_array_in_memory::<T, 48>(&stack_array as *[T; 48]);
            Array__to_array_::<T, 48>(&stack_array as *[T; 48]);
            raw_ok::<T>(&stack_array as *T, 48);
            std::mem::array__to_array_MaybeUninit::<T>(&stack_array as *T);
        }
        @*/
        slice::from_raw_parts_mut(stack_ptr, SMALL_SORT_GENERAL_SCRATCH_LEN)
    };

    small_sort_general_with_scratch(v, scratch, is_less);
    /*@
    {
        end_slice_mut::<std::mem::MaybeUninit<T>>(scratch as *std::mem::MaybeUninit<T>, &stack_array as *std::mem::MaybeUninit<T>, 48);
        mu_to_raw::<T>(&stack_array as *std::mem::MaybeUninit<T>, 48);
        array__to_u8s_::<T>(&stack_array as *T, 48);
        from_u8s_::<[T; 48]>(&stack_array as *[T; 48]);
        std::mem::close_MaybeUninit_::<[T; 48]>(&stack_array);
    }
    @*/
}

/*@
// Splitting and joining with every length named. For a zero-sized T, all pieces of an array have the same address, so a lemma
// that looks for "the array at p" could take the wrong piece.
lem raw_split<T>(p: *T, n: i32, i: i32)
    req p[..n] |-?-> _ &*& 0 <= i &*& i <= n;
    ens p[..i] |-?-> _ &*& (p + i)[..n - i] |-?-> _;
{
    array__split(p, i);
}

lem raw_join<T>(p: *T, i: i32, j: i32)
    req p[..i] |-?-> _ &*& (p + i)[..j] |-?-> _;
    ens p[..i + j] |-?-> _;
{
    array__join(p);
}

lem to_raw<T>(p: *T, n: i32)
    req array::<T>(p, n, _);
    ens p[..n] |-?-> _;
{
    array_to_array_(p);
}

// Any number of zero-sized values fit at one aligned address.
lem zst_array_<T>(p: *T, n: i32)
    req std::mem::size_of::<T>() == 0 &*& p as usize != 0 &*& p as usize % std::mem::align_of::<T>() == 0 &*&
        pointer_within_limits(p) == true &*& 0 <= n;
    ens p[..n] |-?-> _;
{
    let i = n;
    close array_::<T>(p + i, 0, nil);
    while 0 < i
        inv 0 <= i &*& i <= n &*& (p + i)[..n - i] |-?-> _;
        decreases i;
    {
        i = i - 1;
        close array_::<u8>((p + i) as *u8, 0, nil);
        from_u8s_::<T>(p + i);
        close array_::<T>(p + i, n - i, _);
    }
}

// A non-empty array's pointer is non-null and aligned.
lem raw_ok<T>(p: *T, n: usize)
    req p[..n] |-> _ &*& 1 <= n;
    ens p[..n] |-> _ &*& p != 0 &*& p as usize != 0 &*& p as usize % std::mem::align_of::<T>() == 0;
{
    open array_::<T>(p, n, _);
    points_to__limits(p);
    to_u8s_(p);
    from_u8s_(p);
    close array_::<T>(p, n, _);
}

lem arr_ok<T>(p: *T, n: usize)
    req p[..n] |-> ?xs &*& 1 <= n;
    ens p[..n] |-> xs &*& p != 0 &*& p as usize != 0 &*& p as usize % std::mem::align_of::<T>() == 0;
{
    open array::<T>(p, n, xs);
    assert *p |-> ?x;
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
    close array::<T>(p, n, xs);
}

// A MaybeUninit<T> array as possibly uninitialized Ts.
lem mu_to_raw<T>(p: *std::mem::MaybeUninit<T>, n: usize)
    req p[..n] |-> ?ms;
    ens (p as *T)[..n] |-> _;
{
    open array::<std::mem::MaybeUninit<T>>(p, n, ms);
    if n != 0 {
        std::mem::open_MaybeUninit(p);
        mu_to_raw::<T>(p + 1, n - 1);
    }
    close array_::<T>(p as *T, n, _);
}

// Every value of type MaybeUninit<T> is valid, and owns nothing.
lem mu_all_own<T>(t: thread_id_t, ms: list<std::mem::MaybeUninit<T>>)
    req true;
    ens foreach(ms, own::<std::mem::MaybeUninit<T>>(t));
{
    match ms {
        nil => { close foreach(nil, own::<std::mem::MaybeUninit<T>>(t)); }
        cons(m, ms0) => {
            std::mem::close_MaybeUninit_own::<T>(t, m);
            close own::<std::mem::MaybeUninit<T>>(t)(m);
            mu_all_own::<T>(t, ms0);
            close foreach(ms, own::<std::mem::MaybeUninit<T>>(t));
        }
    }
}
@*/

fn small_sort_general_with_scratch<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v: &mut [T],
    scratch: &mut [MaybeUninit<T>],
    is_less: &mut F,
)
/*@
// `len + 16` below can overflow, but only for a slice of zero-sized Ts. Then the scratch space needs no bytes.
req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true &*&
    array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
    array::<std::mem::MaybeUninit<T>>(scratch as *std::mem::MaybeUninit<T>, scratch.len(), _) &*&
    slice_ptr_valid::<std::mem::MaybeUninit<T>>(scratch as *std::mem::MaybeUninit<T>, scratch.len()) == true &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
@*/
/*@
ens thread_token(t) &*&
    // The same elements as before, in some order.
    array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& perm(vs1, vs) == true &*&
    array::<std::mem::MaybeUninit<T>>(scratch as *std::mem::MaybeUninit<T>, scratch.len(), _) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    // cs: the comparator's calls. If rel fits their answers and is an order on these values: sorted.
    exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
    (!fits(rel, cs) || !order_on(rel, vs) || sorted_by(rel, vs1));
@*/
// The scratch slice goes back with other contents, so its ownership is made anew.
/*@
safety_proof {
    leak foreach(_, own::<std::mem::MaybeUninit<T>>(_t));
    close exists::<fix(T, T, bool)>(no_relation); // a safe caller doesn't choose a relation
    call();
    leak exists::<list<answer<F, T>>>(_);
    assert array::<std::mem::MaybeUninit<T>>(_, _, ?ms);
    mu_all_own::<T>(_t, ms);
}
@*/
{
    //@ produce_type_interp::<T>();
    //@ open exists::<fix(T, T, bool)>(rel);
    let len = v.len();
    if len < 2 {
        //@ perm_refl(vs);
        //@ short_sorted(rel, vs);
        //@ close exists::<list<answer<F, T>>>(nil);
        //@ leak type_interp::<T>();
        return;
    }
    //@ produce_limits(len);
    //@ size_nonneg(v as *T, len);
    //@ if 0 < std::mem::size_of::<T>() { mul_mono_l(1, std::mem::size_of::<T>(), len); } else {}

    if scratch.len() < len + 16 {
        intrinsics::abort_immediate();
    }

    let v_base = v.as_mut_ptr();
    let len_div_2 = len / 2;

    // SAFETY: See individual comments.
    unsafe {
        let scratch_base = scratch.as_mut_ptr() as *mut T;
        //@ let slen = scratch.len();
        //@ let half = len_div_2;
        // How much scratch space there is after the first len.
        //@ let extra = if slen < len + 16 { 16 } else { slen - len };
        // The elements of the two halves.
        //@ let u1 = take(half, vs);
        //@ let u2 = drop(half, vs);
        // When the order part of the contract applies.
        //@ let ok = order_on(rel, vs);
        //@ all_in_take(half, vs);
        //@ all_in_drop(half, vs);
        // Each half is opened and closed by itself, so two pieces with the same address are never open at the same time.
        /*@
        {
            div_rem_nonneg(len, 2);
            assert 1 <= half &*& 2 * half <= len &*& len <= 2 * half + 1;
            if slen < len + 16 {
                // Only possible if the sum has overflowed, so T is zero-sized. The chunk for scratch itself is set aside.
                zst_array_(scratch_base, len);
                zst_array_(scratch_base + len, 16);
            } else {
                mu_to_raw::<T>(scratch as *std::mem::MaybeUninit<T>, slen);
                raw_split(scratch_base, slen, len);
            }
            close insert_seg::<T>(t, v_base, len, vs);
            iseg_split(t, v_base, len, half);
            raw_split(scratch_base, len, half);
            raw_ok(scratch_base, half);
        }
        @*/

        let presorted_len = if const { size_of::<T>() <= 16 } && len >= 16 {
            /*@
            {
                raw_split(scratch_base + len, extra, 8);
                raw_split(scratch_base + len + 8, extra - 8, 8);
                raw_ok(scratch_base + len, 8);
                raw_ok(scratch_base + len + 8, 8);
                half_open(t, v_base, scratch_base, half, 8);
            }
            @*/
            // SAFETY: scratch_base is valid and has enough space.
            //@ close exists::<fix(T, T, bool)>(rel);
            sort8_stable(v_base, scratch_base, scratch_base.add(len), is_less);
            //@ open exists::<list<answer<F, T>>>(?ca);
            //@ assert *is_less |-> ?ga;
            /*@
            {
                to_raw(v_base, 8);
                half_close_sorted(t, v_base, scratch_base, half, 8, u1, vs, rel, ca);
                to_raw(scratch_base + len, 8);
                half_open(t, v_base + half, scratch_base + half, len - half, 8);
            }
            @*/
            //@ close exists::<fix(T, T, bool)>(rel);
            sort8_stable(
                v_base.add(len_div_2),
                scratch_base.add(len_div_2),
                scratch_base.add(len + 8),
                is_less,
            );
            //@ open exists::<list<answer<F, T>>>(?cb);
            /*@
            {
                to_raw(v_base + half, 8);
                assert *is_less |-> ?gb;
                calls_append::<F, T>(f0, ca, ga, cb, gb);
                half_close_sorted(t, v_base + half, scratch_base + half, len - half, 8, u2, vs, rel, cb);
                sorted_if_two::<F, T>(rel, ok, ca, cb);
                close exists::<list<answer<F, T>>>(append(ca, cb));
                to_raw(scratch_base + len + 8, 8);
                raw_join(scratch_base + len + 8, 8, extra - 16);
                raw_join(scratch_base + len, 8, extra - 8);
            }
            @*/

            8
        } else if len >= 8 {
            /*@
            {
                half_open(t, v_base, scratch_base, half, 4);
                cells4_open(t, v_base);
            }
            @*/
            // SAFETY: scratch_base is valid and has enough space.
            //@ close exists::<fix(T, T, bool)>(rel);
            sort4_stable(v_base, scratch_base, is_less);
            //@ open exists::<list<answer<F, T>>>(?ca);
            //@ assert *is_less |-> ?ga;
            /*@
            {
                cells4_close(v_base);
                to_raw(v_base, 4);
                assert scratch_base[..4] |-> ?ds1;
                own4_foreach(t, ds1);
                list4_nth(take(4, u1));
                half_close_sorted(t, v_base, scratch_base, half, 4, u1, vs, rel, ca);
                half_open(t, v_base + half, scratch_base + half, len - half, 4);
                one_value4(v_base + half);
                cells4_open(t, v_base + half);
            }
            @*/
            //@ close exists::<fix(T, T, bool)>(rel);
            sort4_stable(v_base.add(len_div_2), scratch_base.add(len_div_2), is_less);
            //@ open exists::<list<answer<F, T>>>(?cb);
            /*@
            {
                cells4_close(v_base + half);
                to_raw(v_base + half, 4);
                assert (scratch_base + half)[..4] |-> ?ds2;
                own4_foreach(t, ds2);
                assert *is_less |-> ?gb;
                calls_append::<F, T>(f0, ca, ga, cb, gb);
                list4_nth(take(4, u2));
                half_close_sorted(t, v_base + half, scratch_base + half, len - half, 4, u2, vs, rel, cb);
                sorted_if_two::<F, T>(rel, ok, ca, cb);
                close exists::<list<answer<F, T>>>(append(ca, cb));
            }
            @*/

            4
        } else {
            //@ half_open(t, v_base, scratch_base, half, 1);
            ptr::copy_nonoverlapping(v_base, scratch_base, 1);
            /*@
            {
                to_raw(v_base, 1);
                short_sorted(rel, take(1, u1));
                perm_refl(take(1, u1));
                half_close(t, v_base, scratch_base, half, 1, u1, rel, true);
                half_open(t, v_base + half, scratch_base + half, len - half, 1);
            }
            @*/
            ptr::copy_nonoverlapping(v_base.add(len_div_2), scratch_base.add(len_div_2), 1);
            /*@
            {
                to_raw(v_base + half, 1);
                short_sorted(rel, take(1, u2));
                perm_refl(take(1, u2));
                half_close(t, v_base + half, scratch_base + half, len - half, 1, u2, rel, true);
                close sorted_if::<F, T>(rel, ok, nil, true);
                close sorted_if::<F, T>(rel, ok, nil, true);
                close exists::<list<answer<F, T>>>(nil);
            }
            @*/

            1
        };

        // In the loop spec, iter_1 is the inner loop's iterator (VeriFast keeps every local's storage for the whole fn).
        for offset in [0, len_div_2] {
            /*@
            req iter |-> ?it &*& iter_1 |-?-> _ &*& <std::array::IntoIter<usize, 2>>.own(t, it) &*&
                thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?fi &*& <F>.own(t, fi) &*&
                // The calls so far; if they fit rel and rel is an order, each half is sorted as far as it is done.
                exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, fi) == true &*&
                match std::array::IntoIter_rest(it) {
                    nil =>
                        half_state::<T>(t, v_base, scratch_base, half, half, u1, rel, ?s1) &*& sorted_if::<F, T>(rel, ok, cs, s1) &*&
                        half_state::<T>(t, v_base + half, scratch_base + half, len - half, len - half, u2, rel, ?s2) &*&
                        sorted_if::<F, T>(rel, ok, cs, s2),
                    cons(o1, rest1) =>
                        half_state::<T>(t, v_base + half, scratch_base + half, presorted_len, len - half, u2, rel, ?s2) &*&
                        sorted_if::<F, T>(rel, ok, cs, s2) &*&
                        match rest1 {
                            nil => o1 == half &*& half_state::<T>(t, v_base, scratch_base, half, half, u1, rel, ?s1) &*&
                                sorted_if::<F, T>(rel, ok, cs, s1),
                            cons(o2, rest2) => o1 == 0 &*& o2 == half &*& rest2 == nil &*&
                                half_state::<T>(t, v_base, scratch_base, presorted_len, half, u1, rel, ?s1) &*&
                                sorted_if::<F, T>(rel, ok, cs, s1)
                        }
                };
            ens iter |-> _ &*& iter_1 |-?-> _ &*& thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?fe &*& <F>.own(t, fe) &*&
                exists::<list<answer<F, T>>>(?cs2) &*& calls::<F, T>(f0, cs2, fe) == true &*&
                half_state::<T>(t, v_base, scratch_base, half, half, u1, rel, ?s1e) &*& sorted_if::<F, T>(rel, ok, cs2, s1e) &*&
                half_state::<T>(t, v_base + half, scratch_base + half, len - half, len - half, u2, rel, ?s2e) &*&
                sorted_if::<F, T>(rel, ok, cs2, s2e);
            @*/
            //@ let uo = if offset == 0 { u1 } else { u2 };
            /*@
            {
                let i1 = if offset == 0 { presorted_len } else { half };
                open half_state::<T>(t, v_base, scratch_base, i1, half, u1, rel, ?sa);
                close half_state::<T>(t, v_base, scratch_base, i1, half, u1, rel, sa);
                open half_state::<T>(t, v_base + half, scratch_base + half, presorted_len, len - half, u2, rel, ?sb);
                close half_state::<T>(t, v_base + half, scratch_base + half, presorted_len, len - half, u2, rel, sb);
            }
            @*/
            // SAFETY: at this point dst is initialized with presorted_len elements.
            // We extend this to desired_len, src is valid for desired_len elements.
            let src = v_base.add(offset);
            let dst = scratch_base.add(offset);
            let desired_len = if offset == 0 { len_div_2 } else { len - len_div_2 };

            for i in presorted_len..desired_len {
                /*@
                req iter_1 |-> ?ri &*& ri.end == desired_len &*& 1 <= ri.start &*& ri.start <= desired_len &*&
                    thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?fj &*& <F>.own(t, fj) &*&
                    exists::<list<answer<F, T>>>(?csi) &*& calls::<F, T>(f0, csi, fj) == true &*&
                    all_in(uo, vs) == true &*&
                    half_state::<T>(t, src, dst, ri.start, desired_len, uo, rel, ?s) &*& sorted_if::<F, T>(rel, ok, csi, s) &*&
                    // The other half, which this loop does not touch.
                    sorted_if::<F, T>(rel, ok, csi, ?so);
                ens iter_1 |-> _ &*& thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?fk &*& <F>.own(t, fk) &*&
                    exists::<list<answer<F, T>>>(?csi2) &*& calls::<F, T>(f0, csi2, fk) == true &*&
                    half_state::<T>(t, src, dst, desired_len, desired_len, uo, rel, ?s2) &*& sorted_if::<F, T>(rel, ok, csi2, s2) &*&
                    sorted_if::<F, T>(rel, ok, csi2, so);
                @*/
                //@ open half_state::<T>(t, src, dst, i, desired_len, uo, rel, s);
                //@ open exists::<list<answer<F, T>>>(csi);
                //@ assert insert_seg::<T>(t, src + i, desired_len - i, ?rest) &*& insert_seg::<T>(t, dst, i, ?ds);
                /*@
                {
                    open insert_seg::<T>(t, dst, i, ds);
                    array_length(dst);
                    close insert_seg::<T>(t, dst, i, ds);
                }
                @*/
                /*@
                {
                    iseg_split(t, src + i, desired_len - i, 1);
                    open insert_seg::<T>(t, src + i, 1, take(1, rest));
                    raw_split(dst + i, desired_len - i, 1);
                }
                @*/
                ptr::copy_nonoverlapping(src.add(i), dst.add(i), 1);
                /*@
                {
                    to_raw(src + i, 1);
                    raw_join(src, i, 1);
                    close insert_seg::<T>(t, dst + i, 1, take(1, rest));
                    iseg_join(t, dst, i, 1);
                    open insert_seg::<T>(t, dst, i + 1, append(ds, take(1, rest)));
                }
                @*/
                /*@
                {
                    // insert_tail's order: its elements are some of uo, so some of vs.
                    take_front(ds, take(1, rest));
                    insert_order(rel, vs, uo, ds, rest);
                }
                @*/
                //@ close exists::<fix(T, T, bool)>(rel);
                insert_tail(dst, dst.add(i), is_less);
                //@ open exists::<list<answer<F, T>>>(?ci);
                /*@
                {
                    assert foreach(?ds1, own::<T>(t));
                    assert *is_less |-> ?fn1;
                    calls_append::<F, T>(f0, csi, fj, ci, fn1);
                    fits_append(rel, csi, ci);
                    open sorted_if::<F, T>(rel, ok, csi, s);
                    sorted_if_more::<F, T>(csi, ci);
                    close insert_seg::<T>(t, dst, i + 1, ds1);
                    half_step(ds, rest, ds1, uo);
                    close half_state::<T>(t, src, dst, i + 1, desired_len, uo, rel, ok && fits(rel, append(csi, ci)));
                    close sorted_if::<F, T>(rel, ok, append(csi, ci), ok && fits(rel, append(csi, ci)));
                    close exists::<list<answer<F, T>>>(append(csi, ci));
                }
                @*/
            }
        }
        //@ open exists::<list<answer<F, T>>>(?cl);
        //@ open sorted_if::<F, T>(rel, ok, cl, ?se1);
        //@ open sorted_if::<F, T>(rel, ok, cl, ?se2);
        //@ assert *is_less |-> ?gl;
        /*@
        {
            half_finish(t, v_base, scratch_base, half);
            assert insert_seg::<T>(t, scratch_base, half, ?d1);
            half_finish(t, v_base + half, scratch_base + half, len - half);
            assert insert_seg::<T>(t, scratch_base + half, len - half, ?d2);
            raw_join(v_base, half, len - half);
            perm_append(d1, u1, d2, u2);
            take_front(d1, d2);
            drop_append(half, d1, d2);
            iseg_join(t, scratch_base, half, len - half);
            open insert_seg::<T>(t, scratch_base, len, append(d1, d2));
            assert scratch_base[..len] |-> ?ss;
            open array::<T>(scratch_base, len, ss);
            points_to_limits(scratch_base);
            close array::<T>(scratch_base, len, ss);
        }
        @*/

        // SAFETY: see comment in `CopyOnDrop::drop`.
        let drop_guard = CopyOnDrop { src: scratch_base, dst: v_base, len };

        // SAFETY: at this point scratch_base is fully initialized, allowing us
        // to use it as the source of our merge back into the original array.
        // If a panic occurs we ensure the original array is restored to a valid
        // permutation of the input through drop_guard. This technique is similar
        // to ping-pong merging.
        //@ assert scratch_base[..len] |-> ?ss;
        //@ arr_ok(scratch_base, len);
        // The elements are lent for k, a new lifetime cut off at the end of this function (func_lft). So T outlives k.
        //@ let k0 = begin_lifetime();
        //@ let k = lifetime_intersection(k0, func_lft);
        //@ lifetime_intersection_symm(k0, func_lft);
        //@ lifetime_inclusion_trans(k, func_lft, lft_of_type::<T>());
        //@ close_lifetime_intersection_token(1/2, k0, func_lft);
        //@ let sp = merge_lend(k, t, scratch_base, len, ss);
        //@ let g = open_frac_borrow(k, sref_init::<T>(sp, len), 1/4);
        //@ open [g]sref_init::<T>(sp, len)();
        //@ close exists::<fix(T, T, bool)>(rel);
        bidirectional_merge(
            slice::from_raw_parts(drop_guard.src, drop_guard.len),
            drop_guard.dst,
            is_less,
        );
        //@ open exists::<list<answer<F, T>>>(?cm);
        //@ close [g]sref_init::<T>(sp, len)();
        //@ close_frac_borrow(g, sref_init::<T>(sp, len));
        //@ open_lifetime_intersection_token(1/2, k0, func_lft);
        //@ end_lifetime(k0);
        //@ close_lifetime_intersection_dead_token(k0, func_lft);
        //@ merge_return(k, t, scratch_base, v_base, ss);
        //@ assert foreach(?vs1, own::<T>(t));
        //@ perm_trans(vs1, ss, vs);
        /*@
        {
            // The calls of the presorting, the insertions and the merge, and the order.
            assert *is_less |-> ?gm;
            calls_append::<F, T>(f0, cl, gl, cm, gm);
            fits_append(rel, cl, cm);
            if ok && fits(rel, append(cl, cm)) {
                if 0 < std::mem::size_of::<T>() {
                    all_in_self(ss);
                    all_in_perm(ss, ss, vs);
                    order_sub_list(rel, ss, vs);
                } else {
                    zst_sorted(v_base, len, rel, vs);
                }
            }
            close exists::<list<answer<F, T>>>(append(cl, cm));
        }
        @*/
        mem::forget(drop_guard);
        /*@
        {
            to_raw(scratch_base, len);
            if slen < len + 16 {
                // These were made by zst_array_ and hold no bytes.
                leak scratch_base[..len] |-?-> _ &*& (scratch_base + len)[..16] |-?-> _;
            } else {
                raw_join(scratch_base, len, extra);
                std::mem::array__to_array_MaybeUninit(scratch_base);
            }
            leak type_interp::<T>();
        }
        @*/
    }
}

struct CopyOnDrop<T> {
    src: *const T,
    dst: *mut T,
    len: usize,
}

/*@

// The place l, which holds v, is lent for k, and p is a shared reference to it.
// For a Freeze T, p can read v as long as k lasts. For any other T, p can read when k has ended; the comparator may have changed the value.
pred gap_lent<T>(k: lifetime_t, t: thread_id_t, l: *T, p: *T, v: T) =
    if is_Freeze(typeid(T)) {
        share_Freeze_end_token::<T>(k, t, l, v) &*& [_]frac_borrow(k, mk_points_to::<T>(p, v))
    } else {
        share_ref_end_token::<T>(k, t, l, p)
    };

lem gap_lend<T>(k: lifetime_t, t: thread_id_t, p: *T)
    nonghost_callers_only
    req type_interp::<T>() &*& ref_init_perm(p, ?l) &*& *l |-> ?v &*& <T>.own(t, v) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_](<T>.share)(k, t, l) &*& [_]frac_borrow(k, ref_initialized_(p)) &*&
        gap_lent::<T>(k, t, l, p, v) &*& [_]cell_known::<T>(k, l, v);
{
    if is_Freeze(typeid(T)) {
        share_Freeze_begin::<T>(k, t, l);
        init_ref_frozen::<T>(k, t, p, v);
    } else {
        share_ref_begin::<T>(k, t, p);
    }
    close cell_known::<T>(k, l, v);
    leak cell_known::<T>(k, l, v);
    close gap_lent::<T>(k, t, l, p, v);
}

// While the guard's drop reads through p.
pred gap_reading<T>(k: lifetime_t, t: thread_id_t, l: *T, p: *T, w: T, q: real) =
    if is_Freeze(typeid(T)) {
        [1/2]lifetime_token(k) &*& close_frac_borrow_token(q, mk_points_to::<T>(p, w), 1/2, k) &*& share_Freeze_end_token::<T>(k, t, l, w)
    } else {
        q == 1/2 &*& [1/2](*l |-> w) &*& <T>.own(t, w) &*& ref_initialized(p) &*& ref_readonly_end_token(p, l, 1/2)
    };

lem gap_read_begin<T>(k: lifetime_t, t: thread_id_t, p: *T) -> real
    nonghost_callers_only
    req lifetime_token(k) &*& gap_lent::<T>(k, t, ?l, p, ?v);
    ens [result](*p |-> ?w) &*& gap_reading::<T>(k, t, l, p, w, result) &*& (!is_Freeze(typeid(T)) || w == v);
{
    open gap_lent::<T>(k, t, l, p, v);
    if is_Freeze(typeid(T)) {
        let q = open_frac_borrow(k, mk_points_to::<T>(p, v), 1/2);
        open [q]mk_points_to::<T>(p, v)();
        close gap_reading::<T>(k, t, l, p, v, q);
        return q;
    } else {
        end_lifetime(k);
        share_ref_end::<T>(k, t, p);
        assert [1/2](*p |-> ?w);
        close gap_reading::<T>(k, t, l, p, w, 1/2);
        return 1/2;
    }
}

lem gap_read_end<T>(p: *T)
    nonghost_callers_only
    req gap_reading::<T>(?k, ?t, ?l, p, ?w, ?q) &*& [q](*p |-> w);
    ens *l |-> w &*& <T>.own(t, w);
{
    open gap_reading::<T>(k, t, l, p, w, q);
    if is_Freeze(typeid(T)) {
        close [q]mk_points_to::<T>(p, w)();
        close_frac_borrow(q, mk_points_to::<T>(p, w));
        end_lifetime(k);
        share_Freeze_end::<T>(k, t, l);
    } else {
        end_ref_readonly::<T>(p);
    }
}

// A guard for one element: the place `l`, which holds v, is lent for k, `src` is a shared reference to it, and `dst` is the gap.
// The guard's drop reads the element through `src` to fill the gap, ends k, and gives the place back before its variable goes out of scope.
// `comparing`: a comparator that was given the reference r to the place has panicked. No ghost code runs between the panic and the drop, so a
// part of k's token is then still in the borrow for r, and the drop takes it back. The other half of the token is beside this predicate,
// because the comparator's `let_lft` holds it until the panic.
pred gap_ready<T>(t: thread_id_t, g: CopyOnDrop<T>, k: lifetime_t, l: *T, v: T, comparing: bool, r: *T, f: real) =
    g.len == 1 &*& gap_lent::<T>(k, t, l, g.src, v) &*& *g.dst |-> ?old &*&
    if comparing {
        [1/4]lifetime_token(k) &*& close_frac_borrow_token(f, ref_initialized_::<T>(r), 1/4, k)
    } else {
        [1/2]lifetime_token(k)
    };

pred<T> <CopyOnDrop<T>>.own(t, g) = gap_ready::<T>(t, g, ?k, _, _, false, _, _) &*& [1/2]lifetime_token(k);

@*/

impl<T> Drop for CopyOnDrop<T> {
    fn drop(&mut self)
    /*@
    req thread_token(?t) &*& *self |-> ?g &*& gap_ready::<T>(t, g, ?k, ?l, ?v, ?comparing, ?r, ?f) &*& [1/2]lifetime_token(k) &*&
        if comparing { [f]ref_initialized::<T>(r) } else { true };
    @*/
    /*@
    ens thread_token(t) &*& (*self).src |-> g.src &*& (*self).dst |-> g.dst &*& (*self).len |-> g.len &*&
        struct_CopyOnDrop_padding(self) &*&
        *l |-> ?w &*& *g.dst |-> w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == v);
    @*/
    //@ on_unwind_ens false;
    //@ safety_proof { open <CopyOnDrop<T>>.own(_t, _v); call(); }
    {
        /*@
        {
            open gap_ready::<T>(t, g, k, l, v, comparing, r, f);
            if comparing {
                close [f]ref_initialized_::<T>(r)();
                close_frac_borrow(f, ref_initialized_::<T>(r));
            }
        }
        @*/
        //@ open_points_to(self);
        /*@
        {
            points_to_limits::<T>(g.dst);
            assert *g.dst |-> ?old;
            close array::<T>(g.dst + 1, 0, nil);
            close array::<T>(g.dst, 1, cons(old, nil));
            array_to_array_::<T>(g.dst);
        }
        @*/
        //@ let q = gap_read_begin::<T>(k, t, g.src);
        //@ assert [q](*g.src |-> ?w);
        //@ points_to_limits::<T>(g.src);
        //@ close [q]array::<T>(g.src + 1, 0, nil);
        //@ close [q]array::<T>(g.src, 1, cons(w, nil));
        // SAFETY: `src` must contain `len` initialized elements, and dst must
        // be valid to write `len` elements.
        unsafe {
            ptr::copy_nonoverlapping(self.src, self.dst, self.len);
        }
        /*@
        {
            open [q]array::<T>(g.src, 1, _);
            open [q]array::<T>(g.src + 1, 0, _);
            open array::<T>(g.dst, 1, _);
            open array::<T>(g.dst + 1, 0, _);
        }
        @*/
        //@ gap_read_end::<T>(g.src);
    }
}

/*@
// A shared slice for a short call, element by element (init_ref_readonly). Proved, nothing trusted.
pred ro_slice<T>(p: *T, x: *T, n: usize) =
    if n <= 0 { true } else { ref_readonly_end_token::<T>(p, x, 1/2) &*& ro_slice::<T>(p + 1, x + 1, n - 1) };

lem ro_slice_start<T>(p: *T, x: *T, n: usize)
    req slice_ref_init_perm::<T>(p, x, n) &*& x[..n] |-> ?vs &*& n != 0 || pointer_within_limits(p);
    ens ro_slice::<T>(p, x, n) &*& slice_ref_initialized::<T>(p, n) &*& [1/2]array::<T>(x, n, vs) &*& [1/2]array::<T>(p, n, vs);
{
    open slice_ref_init_perm::<T>(p, x, n);
    open array::<T>(x, n, vs);
    if n > 0 {
        init_ref_readonly::<T>(p, 1/2);
        points_to_limits::<T>(p);
        ro_slice_start::<T>(p + 1, x + 1, n - 1);
    }
    close [1/2]array::<T>(x, n, vs);
    close [1/2]array::<T>(p, n, vs);
    close slice_ref_initialized::<T>(p, n);
    close ro_slice::<T>(p, x, n);
}

lem ro_slice_end<T>(p: *T, x: *T, n: usize)
    req ro_slice::<T>(p, x, n) &*& slice_ref_initialized::<T>(p, n) &*& [1/2]array::<T>(x, n, ?vs) &*& [1/2]array::<T>(p, n, vs);
    ens x[..n] |-> vs;
{
    open ro_slice::<T>(p, x, n);
    open slice_ref_initialized::<T>(p, n);
    open [1/2]array::<T>(x, n, vs);
    open [1/2]array::<T>(p, n, vs);
    if n > 0 {
        end_ref_readonly::<T>(p);
        ro_slice_end::<T>(p + 1, x + 1, n - 1);
    }
    close array::<T>(x, n, vs);
}

// small_sort_network's loop. While `region` is in use, its elements are at its own pointer rp, not at v_base (p).
// `second`: region is the second half of v. The token gives the elements back to p or p + half.
// vs: the elements of v at the start. Each half keeps its own.
pred net_regions<T>(t: thread_id_t, p: *T, len: usize, half: usize, no_merge: bool, rp: *T, rlen: usize, vs: list<T>) =
    if no_merge {
        rlen == len &*& net_seg::<T>(t, rp, rlen, vs) &*& slice_mut_ends::<T>(rp, p, rlen)
    } else {
        exists::<bool>(?second) &*&
        if second {
            rlen == len - half &*& net_seg::<T>(t, p, half, take(half, vs)) &*&
            net_seg::<T>(t, rp, rlen, drop(half, vs)) &*& slice_mut_ends::<T>(rp, p + half, rlen)
        } else {
            rlen == half &*& net_seg::<T>(t, rp, rlen, take(half, vs)) &*& slice_mut_ends::<T>(rp, p, rlen) &*&
            net_seg::<T>(t, p + half, len - half, drop(half, vs))
        }
    };
@*/

fn small_sort_network<T, F>(v: &mut [T], is_less: &mut F)
where
    T: FreezeMarker,
    F: FnMut(&T, &T) -> bool,
/*@
req thread_token(?t) &*& t == currentThread &*& is_Freeze(typeid(T)) == true &*&
    array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*&
    // The same elements as before, in some order.
    array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& perm(vs1, vs) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1);
@*/
{
    // This implementation is tuned to be efficient for integer types.

    let len = v.len();
    if len < 2 {
        //@ perm_refl(vs);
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
    //@ let half = len_div_2;
    /*@
    {
        div_rem_nonneg(len, 2);
        assert 1 <= half &*& 2 * half <= len &*& len <= 2 * half + 1;
        close insert_seg::<T>(t, v_base, len, vs);
        if no_merge {} else {
            iseg_split(t, v_base, len, half);
            net_start(t, v_base + half, len - half);
        }
        open insert_seg::<T>(t, v_base, initial_region_len, ?first);
        arr_ok(v_base, initial_region_len);
    }
    @*/
    // SAFETY: Both possible values of `initial_region_len` are in-bounds.
    let mut region = unsafe { slice::from_raw_parts_mut(v_base, initial_region_len) };
    /*@
    {
        close insert_seg::<T>(t, region as *T, initial_region_len, _);
        net_start(t, region as *T, initial_region_len);
        if no_merge {} else { close exists::<bool>(false); }
        close net_regions::<T>(t, v_base, len, half, no_merge, region as *T, region.len(), vs);
    }
    @*/

    // Avoid compiler unrolling, we *really* don't want that to happen here for binary-size reasons.
    loop {
        /*@
        inv lifetime_token(func_lft) &*& thread_token(t) &*& *is_less |-> ?fi &*& <F>.own(t, fi) &*& stack_array |-> ?sm &*&
            net_regions::<T>(t, v_base, len, half, no_merge, region as *T, region.len(), vs);
        @*/
        //@ let rp = region as *T;
        //@ let rlen = region.len();
        //@ open net_regions::<T>(t, v_base, len, half, no_merge, rp, rlen, vs);
        //@ if no_merge {} else { open exists::<bool>(?second); if second {} else {} }
        //@ assert slice_mut_ends::<T>(rp, ?from, rlen);
        // The region's elements: us at the start, and r0 now.
        //@ open net_seg::<T>(t, rp, rlen, ?us);
        //@ open insert_seg::<T>(t, rp, rlen, ?r0);
        /*@
        {
            assert 1 <= rlen;
            arr_ok(rp, rlen);
            assert slice_ptr_valid::<T>(rp, rlen) == true;
        }
        @*/
        let presorted_len = if region.len() >= 13 {
            //@ close exists::<fix(T, T, bool)>(no_relation);
            sort13_optimal(region, is_less);
            //@ leak exists::<list<answer<F, T>>>(_);
            //@ assert rp[..rlen] |-> ?r13;
            //@ perm_trans(r13, r0, us);
            13
        } else if region.len() >= 9 {
            //@ close exists::<fix(T, T, bool)>(no_relation);
            sort9_optimal(region, is_less);
            //@ leak exists::<list<answer<F, T>>>(_);
            //@ assert rp[..rlen] |-> ?r9;
            //@ perm_trans(r9, r0, us);
            9
        } else {
            1
        };

        //@ assert rp[..rlen] |-> ?r1;
        //@ close exists::<fix(T, T, bool)>(no_relation);
        insertion_sort_shift_left(region, presorted_len, is_less);
        //@ leak exists::<list<answer<F, T>>>(_);
        //@ assert rp[..rlen] |-> ?r2;
        //@ perm_trans(r2, r1, us);

        if no_merge {
            //@ end_slice_mut::<T>(rp, v_base, rlen);
            return;
        }

        //@ let shp = precreate_slice_ref::<T>(rp, rlen);
        //@ ro_slice_start::<T>(shp, rp, rlen);
        if region.as_ptr() != v_base {
            //@ ro_slice_end::<T>(shp, rp, rlen);
            //@ end_slice_mut::<T>(rp, from, rlen);
            //@ close insert_seg::<T>(t, from, rlen, r2);
            //@ close net_seg::<T>(t, from, rlen, us);
            break;
        }
        //@ ro_slice_end::<T>(shp, rp, rlen);
        // Also in a third round, which happens only for types of size zero: the old region ends before the new one is made.
        //@ end_slice_mut::<T>(rp, from, rlen);
        //@ close insert_seg::<T>(t, from, rlen, r2);
        //@ close net_seg::<T>(t, from, rlen, us);

        //@ open net_seg::<T>(t, v_base + half, len - half, drop(half, vs));
        //@ open insert_seg::<T>(t, v_base + half, len - half, ?r3);
        //@ arr_ok(v_base + half, len - half);
        // SAFETY: The right side of `v` based on `len_div_2` is guaranteed in-bounds.
        unsafe { region = slice::from_raw_parts_mut(v_base.add(len_div_2), len - len_div_2) };
        /*@
        {
            close insert_seg::<T>(t, region as *T, len - half, r3);
            close net_seg::<T>(t, region as *T, len - half, drop(half, vs));
            close exists::<bool>(true);
            close net_regions::<T>(t, v_base, len, half, no_merge, region as *T, region.len(), vs);
        }
        @*/
    }
    /*@
    {
        net_join(t, v_base, half, len - half, take(half, vs), drop(half, vs));
        take_drop_join(half, vs);
        open net_seg::<T>(t, v_base, len, vs);
        open insert_seg::<T>(t, v_base, len, _);
        arr_ok(v_base, len);
        produce_type_interp::<T>();
    }
    @*/

    // SAFETY: We checked that T is Freeze and thus observation safe.
    // Should is_less panic v was not modified in parity_merge and retains it's original input.
    // scratch and v must not alias and scratch has v.len() space.
    unsafe {
        let scratch_base = stack_array.as_mut_ptr() as *mut T;
        /*@
        {
            std::mem::open_MaybeUninit::<[T; 32]>(&stack_array);
            to_u8s_::<[T; 32]>(&stack_array as *[T; 32]);
            from_u8s_::<[T; 32]>(&stack_array as *[T; 32]);
            size_of_array_in_memory::<T, 32>(&stack_array as *[T; 32]);
            Array__to_array_::<T, 32>(&stack_array as *[T; 32]);
            array__split(&stack_array as *T, len);
        }
        @*/
        // The original has this call inside the next one. `from_raw_parts_mut` asks for the full permission, and the `&[T]` made
        // from it for frozen elements, so the proof needs a place between them. The refinement check compares the two.
        let v_slice = slice::from_raw_parts_mut(v_base, len);
        //@ let vp = v_slice as *T;
        //@ assert vp[..len] |-> ?mv;
        // The elements are lent for k, a new lifetime cut off at the end of this function (func_lft). So T outlives k.
        //@ let k0 = begin_lifetime();
        //@ let k = lifetime_intersection(k0, func_lft);
        //@ lifetime_intersection_symm(k0, func_lft);
        //@ lifetime_inclusion_trans(k, func_lft, lft_of_type::<T>());
        //@ close_lifetime_intersection_token(1/2, k0, func_lft);
        //@ let sp = merge_lend(k, t, vp, len, mv);
        //@ let g = open_frac_borrow(k, sref_init::<T>(sp, len), 1/4);
        //@ open [g]sref_init::<T>(sp, len)();
        //@ close exists::<fix(T, T, bool)>(no_relation);
        bidirectional_merge(v_slice, scratch_base, is_less);
        //@ leak exists::<list<answer<F, T>>>(_);
        //@ close [g]sref_init::<T>(sp, len)();
        //@ close_frac_borrow(g, sref_init::<T>(sp, len));
        //@ open_lifetime_intersection_token(1/2, k0, func_lft);
        //@ end_lifetime(k0);
        //@ close_lifetime_intersection_dead_token(k0, func_lft);
        //@ merge_return(k, t, vp, scratch_base, mv);
        //@ assert foreach(?vs1, own::<T>(t));
        //@ perm_trans(vs1, mv, vs);
        // The next line writes through v_base, so v_slice has to end here.
        //@ end_slice_mut::<T>(vp, v_base, len);
        //@ array_to_array_(v_base);
        ptr::copy_nonoverlapping(scratch_base, v_base, len);
        /*@
        {
            leak type_interp::<T>();
            array_to_array_(scratch_base);
            array__join(scratch_base);
            array__to_u8s_::<T>(&stack_array as *T, 32);
            from_u8s_::<[T; 32]>(&stack_array as *[T; 32]);
            std::mem::close_MaybeUninit_::<[T; 32]>(&stack_array);
        }
        @*/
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
req thread_token(?t) &*& type_interp::<T>() &*& a_pos != b_pos &*&
    pointer_within_limits(v_base + a_pos) == true &*& pointer_within_limits(v_base + b_pos) == true &*&
    *(v_base + a_pos) |-> ?va &*& *(v_base + b_pos) |-> ?vb &*&
    <T>.own(t, va) &*& <T>.own(t, vb) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*& type_interp::<T>() &*&
    *(v_base + a_pos) |-> ?va1 &*& *(v_base + b_pos) |-> ?vb1 &*&
    <T>.own(t, va1) &*& <T>.own(t, vb1) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    // cs: the one comparison, of the cell at b_pos with the one at a_pos. For a Freeze T the two have changed places if the answer was
    // true, and not if false (cx_done). (A comparator can change a T with interior mutability; then nothing is said.)
    exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*& cx_done::<F, T>(cs, va, vb, va1, vb1);
@*/
// If the comparator panics, nothing has moved yet: the lemma swap_panicked gives both elements back, in their own places. VeriFast's
// contract of `select_unpredictable` doesn't rule out a panic (see panic_site); nothing has moved then either. `ptr::copy` doesn't
// unwind (VeriFast's contract of it says so).
/*@
on_unwind_ens thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*& panic_at(?site) &*&
    if site == in_is_less {
        cmp_lent::<T>(?k, t, v_base + b_pos, v_base + a_pos, vb, va, ?rb, ?ra, ?fb, ?fa) &*& [1/2]lifetime_token(k) &*&
        [fb]ref_initialized::<T>(rb) &*& [fa]ref_initialized::<T>(ra)
    } else {
        *(v_base + b_pos) |-> ?vb1 &*& <T>.own(t, vb1) &*& *(v_base + a_pos) |-> ?va1 &*& <T>.own(t, va1) &*&
        (!is_Freeze(typeid(T)) || vb1 == vb && va1 == va)
    };
@*/
{
    // SAFETY: the caller must guarantee that `a_pos` and `b_pos` each added to `v_base` yield valid
    // pointers into `v_base`, and are properly aligned, and part of the same allocation.
    unsafe {
        let v_a = v_base.add(a_pos);
        let v_b = v_base.add(b_pos);

        // PANIC SAFETY: if is_less panics, no scratch memory was created and the slice should still be
        // in a well defined state, without duplicates.

        // Important to only swap if it is more and not if it is equal. is_less should return false for
        // equal, so we don't swap.
        //@ if is_Freeze(typeid(T)) {} else {}
        //@ let k = begin_lifetime();
        //@ cell_share::<T>(k, t, v_b);
        //@ cell_share::<T>(k, t, v_a);
        let should_swap;
        {
            //@ let_lft 'a = k;
            //@ let rb = precreate_ref(v_b);
            //@ cell_ref::<T>(k, t, rb);
            //@ let ra = precreate_ref(v_a);
            //@ cell_ref::<T>(k, t, ra);
            //@ let fb = open_frac_borrow(k, ref_initialized_(rb), 1/4);
            //@ open [fb]ref_initialized_::<T>(rb)();
            //@ let fa = open_frac_borrow(k, ref_initialized_(ra), 1/4);
            //@ open [fa]ref_initialized_::<T>(ra)();
            //@ close_ref_own::<'a, T>(rb);
            //@ close_ref_own::<'a, T>(ra);
            //@ close_tuple_2_own::<&'a T, &'a T>(t, std_tuple_2_::<&'a T, &'a T> { 0: rb, 1: ra });
            //@ close cmp_lent::<T>(k, t, v_b, v_a, vb, va, rb, ra, fb, fa);
            //@ close panic_at(in_is_less);
            should_swap = is_less/*@::<F, (&'a T, &'a T), 'static>@*/(&*v_b, &*v_a);
            //@ open panic_at(in_is_less);
            //@ open cmp_lent::<T>(k, t, v_b, v_a, vb, va, rb, ra, fb, fa);
            //@ leak < <F as std::ops::FnOnce<(&'a T, &'a T)>>::Output>.own(_, _);
            //@ close [fb]ref_initialized_::<T>(rb)();
            //@ close_frac_borrow(fb, ref_initialized_(rb));
            //@ close [fa]ref_initialized_::<T>(ra)();
            //@ close_frac_borrow(fa, ref_initialized_(ra));
            //@ assert *is_less |-> ?g;
            //@ cell_answer::<'a, F, T>(k, f0, rb, ra, should_swap, g);
        }
        //@ end_lifetime(k);
        //@ cell_unshare::<T>(k, t, v_b);
        //@ cell_unshare::<T>(k, t, v_a);

        // This is a branchless version of swap if.
        // The equivalent code with a branch would be:
        //
        // if should_swap {
        //     ptr::swap(v_a, v_b, 1);
        // }

        // The goal is to generate cmov instructions here.
        /*@
        {
            close raw_ptr_own::<T>()(t, v_b);
            close raw_ptr_own::<T>()(t, v_a);
            close panic_at(in_select);
        }
        @*/
        let v_a_swap = hint::select_unpredictable(should_swap, v_b, v_a);
        /*@
        {
            leak raw_ptr_own::<T>()(t, v_a_swap);
            close raw_ptr_own::<T>()(t, v_a);
            close raw_ptr_own::<T>()(t, v_b);
        }
        @*/
        let v_b_swap = hint::select_unpredictable(should_swap, v_a, v_b);
        /*@
        {
            leak raw_ptr_own::<T>()(t, v_b_swap);
            open panic_at(in_select);
            if should_swap {} else {}
        }
        @*/

        let /*@~mut@*/ v_b_swap_tmp = ManuallyDrop::new(ptr::read(v_b_swap));
        /*@
        {
            if should_swap {
                to_u8s_(v_b);
                to_u8s_(v_a);
                close exists::<option<isize>>(none);
            } else {
                to_u8s_(v_a);
                close exists::<option<isize>>(some(0));
            }
        }
        @*/
        ptr::copy(v_a_swap, v_a, 1);
        /*@
        {
            if should_swap {
                from_u8s_(v_b);
                from_u8s_(v_a);
            } else {
                from_u8s_(v_a);
            }
        }
        @*/
        //@ let tmp_p = precreate_ref(&v_b_swap_tmp as *T);
        //@ init_ref_readonly(tmp_p, 1/2);
        /*@
        {
            points_to_limits::<T>(v_b);
            close array_::<T>(v_b + 1, 0, nil);
            close array_::<T>(v_b, 1, _);
            points_to_limits::<T>(tmp_p);
            close [1/2]array::<T>(tmp_p + 1, 0, nil);
        }
        @*/
        ptr::copy_nonoverlapping(&*v_b_swap_tmp, v_b, 1);
        //@ end_ref_readonly(tmp_p);
        //@ open array::<T>(v_b, 1, _);
        //@ open array::<T>(v_b + 1, 0, _);
        //@ close exists::<list<answer<F, T>>>(cons(answer(f0, vb, va, should_swap, g), nil));
        //@ assert *v_a |-> ?wa &*& *v_b |-> ?wb;
        //@ close cx_done::<F, T>(cons(answer(f0, vb, va, should_swap, g), nil), va, vb, wa, wb);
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
req thread_token(?t) &*& t == currentThread &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*&
    array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
@*/
/*@
ens thread_token(t) &*&
    // A comparator can change a T with interior mutability. For a Freeze T, these are the same elements as before.
    array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& (!is_Freeze(typeid(T)) || perm(vs1, vs)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    // cs: the comparator's calls. If rel fits their answers and is an order on these values: the first 9 are sorted (for a Freeze T).
    exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
    (!is_Freeze(typeid(T)) || !fits(rel, cs) || !order_on(rel, vs) || sorted_by(rel, take(9, vs1)));
@*/
// After a panic in the comparator (or, as far as VeriFast's contracts say, in `select_unpredictable`) in one of the swap_if_less of
// cells i and j: the other cells are in net_hole2, and those two are where swap_if_less left them. The lemma net_panicked gives all
// elements of v back, each once. The empty array is there only to tell the safety proof that there was a panic.
/*@
on_unwind_ens thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    9 <= v.len() &*& array::<T>(v as *T, 0, nil) &*& net_hole2::<T>(t, v as *T, v.len(), ?i, ?j, ?a, ?b, vs, _) &*& panic_at(?site) &*&
    if site == in_is_less {
        cmp_lent::<T>(?k, t, v as *T + j, v as *T + i, b, a, ?rb, ?ra, ?fb, ?fa) &*& [1/2]lifetime_token(k) &*&
        [fb]ref_initialized::<T>(rb) &*& [fa]ref_initialized::<T>(ra)
    } else {
        *(v as *T + j) |-> ?b1 &*& <T>.own(t, b1) &*& *(v as *T + i) |-> ?a1 &*& <T>.own(t, a1) &*& (!is_Freeze(typeid(T)) || b1 == b && a1 == a)
    };
@*/
/*@
safety_proof {
    close exists::<fix(T, T, bool)>(no_relation); // a safe caller doesn't choose a relation
    call();
    assert array::<T>(v as *T, ?n, _);
    if n != v.len() { leak type_interp::<T>(); open array::<T>(v as *T, 0, nil); net_panicked::<T>(_t, v as *T, v.len()); } else { leak exists::<list<answer<F, T>>>(_); } // after a panic, or not
}
@*/
{
    //@ produce_type_interp::<T>();
    if v.len() < 9 {
        intrinsics::abort_immediate();
    }

    let v_base = v.as_mut_ptr();
    //@ open exists::<fix(T, T, bool)>(rel);
    /*@
    {
        close insert_seg::<T>(t, v_base, v.len(), vs);
        close array::<T>(v_base, 0, nil);
    }
    @*/
    // c0: what the cells hold at the start, under a new name (netc_start), so that the order proof never unfolds vs.
    //@ netc_start(t, v_base);
    //@ assert netc::<T>(t, v_base, _, vs, ?c0);
    //@ drop_n_plus_one(0, c0);
    //@ drop_n_plus_one(1, c0);
    //@ drop_n_plus_one(2, c0);
    //@ drop_n_plus_one(3, c0);
    //@ drop_n_plus_one(4, c0);
    //@ drop_n_plus_one(5, c0);
    //@ drop_n_plus_one(6, c0);
    //@ drop_n_plus_one(7, c0);
    //@ drop_n_plus_one(8, c0);

    // Optimal sorting network see:
    // https://bertdobbelaere.github.io/sorting_networks.html.

    // SAFETY: We checked the len.
    unsafe {
        //@ net_open2(t, v_base, 0, 3);
        swap_if_less(v_base, 0, 3, is_less);
        //@ net_step::<F, T>(t, v_base, 0, 3);
        //@ open cx_last::<F, T>(?cs1, ?a1, ?b1);
        //@ assert *is_less |-> ?g1;
        //@ calls_append::<F, T>(f0, nil, f0, cs1, g1);
        //@ fits_append(rel, nil, cs1);
        //@ let acc1 = append(nil, cs1);
        //@ net_open2(t, v_base, 1, 7);
        swap_if_less(v_base, 1, 7, is_less);
        //@ net_step::<F, T>(t, v_base, 1, 7);
        //@ open cx_last::<F, T>(?cs2, ?a2, ?b2);
        //@ assert *is_less |-> ?g2;
        //@ calls_append::<F, T>(f0, acc1, g1, cs2, g2);
        //@ fits_append(rel, acc1, cs2);
        //@ let acc2 = append(acc1, cs2);
        //@ net_open2(t, v_base, 2, 5);
        swap_if_less(v_base, 2, 5, is_less);
        //@ net_step::<F, T>(t, v_base, 2, 5);
        //@ open cx_last::<F, T>(?cs3, ?a3, ?b3);
        //@ assert *is_less |-> ?g3;
        //@ calls_append::<F, T>(f0, acc2, g2, cs3, g3);
        //@ fits_append(rel, acc2, cs3);
        //@ let acc3 = append(acc2, cs3);
        //@ net_open2(t, v_base, 4, 8);
        swap_if_less(v_base, 4, 8, is_less);
        //@ net_step::<F, T>(t, v_base, 4, 8);
        //@ open cx_last::<F, T>(?cs4, ?a4, ?b4);
        //@ assert *is_less |-> ?g4;
        //@ calls_append::<F, T>(f0, acc3, g3, cs4, g4);
        //@ fits_append(rel, acc3, cs4);
        //@ let acc4 = append(acc3, cs4);
        //@ net_open2(t, v_base, 0, 7);
        swap_if_less(v_base, 0, 7, is_less);
        //@ net_step::<F, T>(t, v_base, 0, 7);
        //@ open cx_last::<F, T>(?cs5, ?a5, ?b5);
        //@ assert *is_less |-> ?g5;
        //@ calls_append::<F, T>(f0, acc4, g4, cs5, g5);
        //@ fits_append(rel, acc4, cs5);
        //@ let acc5 = append(acc4, cs5);
        //@ net_open2(t, v_base, 2, 4);
        swap_if_less(v_base, 2, 4, is_less);
        //@ net_step::<F, T>(t, v_base, 2, 4);
        //@ open cx_last::<F, T>(?cs6, ?a6, ?b6);
        //@ assert *is_less |-> ?g6;
        //@ calls_append::<F, T>(f0, acc5, g5, cs6, g6);
        //@ fits_append(rel, acc5, cs6);
        //@ let acc6 = append(acc5, cs6);
        //@ net_open2(t, v_base, 3, 8);
        swap_if_less(v_base, 3, 8, is_less);
        //@ net_step::<F, T>(t, v_base, 3, 8);
        //@ open cx_last::<F, T>(?cs7, ?a7, ?b7);
        //@ assert *is_less |-> ?g7;
        //@ calls_append::<F, T>(f0, acc6, g6, cs7, g7);
        //@ fits_append(rel, acc6, cs7);
        //@ let acc7 = append(acc6, cs7);
        //@ net_open2(t, v_base, 5, 6);
        swap_if_less(v_base, 5, 6, is_less);
        //@ net_step::<F, T>(t, v_base, 5, 6);
        //@ open cx_last::<F, T>(?cs8, ?a8, ?b8);
        //@ assert *is_less |-> ?g8;
        //@ calls_append::<F, T>(f0, acc7, g7, cs8, g8);
        //@ fits_append(rel, acc7, cs8);
        //@ let acc8 = append(acc7, cs8);
        //@ net_open2(t, v_base, 0, 2);
        swap_if_less(v_base, 0, 2, is_less);
        //@ net_step::<F, T>(t, v_base, 0, 2);
        //@ open cx_last::<F, T>(?cs9, ?a9, ?b9);
        //@ assert *is_less |-> ?g9;
        //@ calls_append::<F, T>(f0, acc8, g8, cs9, g9);
        //@ fits_append(rel, acc8, cs9);
        //@ let acc9 = append(acc8, cs9);
        //@ net_open2(t, v_base, 1, 3);
        swap_if_less(v_base, 1, 3, is_less);
        //@ net_step::<F, T>(t, v_base, 1, 3);
        //@ open cx_last::<F, T>(?cs10, ?a10, ?b10);
        //@ assert *is_less |-> ?g10;
        //@ calls_append::<F, T>(f0, acc9, g9, cs10, g10);
        //@ fits_append(rel, acc9, cs10);
        //@ let acc10 = append(acc9, cs10);
        //@ net_open2(t, v_base, 4, 5);
        swap_if_less(v_base, 4, 5, is_less);
        //@ net_step::<F, T>(t, v_base, 4, 5);
        //@ open cx_last::<F, T>(?cs11, ?a11, ?b11);
        //@ assert *is_less |-> ?g11;
        //@ calls_append::<F, T>(f0, acc10, g10, cs11, g11);
        //@ fits_append(rel, acc10, cs11);
        //@ let acc11 = append(acc10, cs11);
        //@ net_open2(t, v_base, 7, 8);
        swap_if_less(v_base, 7, 8, is_less);
        //@ net_step::<F, T>(t, v_base, 7, 8);
        //@ open cx_last::<F, T>(?cs12, ?a12, ?b12);
        //@ assert *is_less |-> ?g12;
        //@ calls_append::<F, T>(f0, acc11, g11, cs12, g12);
        //@ fits_append(rel, acc11, cs12);
        //@ let acc12 = append(acc11, cs12);
        //@ net_open2(t, v_base, 1, 4);
        swap_if_less(v_base, 1, 4, is_less);
        //@ net_step::<F, T>(t, v_base, 1, 4);
        //@ open cx_last::<F, T>(?cs13, ?a13, ?b13);
        //@ assert *is_less |-> ?g13;
        //@ calls_append::<F, T>(f0, acc12, g12, cs13, g13);
        //@ fits_append(rel, acc12, cs13);
        //@ let acc13 = append(acc12, cs13);
        //@ net_open2(t, v_base, 3, 6);
        swap_if_less(v_base, 3, 6, is_less);
        //@ net_step::<F, T>(t, v_base, 3, 6);
        //@ open cx_last::<F, T>(?cs14, ?a14, ?b14);
        //@ assert *is_less |-> ?g14;
        //@ calls_append::<F, T>(f0, acc13, g13, cs14, g14);
        //@ fits_append(rel, acc13, cs14);
        //@ let acc14 = append(acc13, cs14);
        //@ net_open2(t, v_base, 5, 7);
        swap_if_less(v_base, 5, 7, is_less);
        //@ net_step::<F, T>(t, v_base, 5, 7);
        //@ open cx_last::<F, T>(?cs15, ?a15, ?b15);
        //@ assert *is_less |-> ?g15;
        //@ calls_append::<F, T>(f0, acc14, g14, cs15, g15);
        //@ fits_append(rel, acc14, cs15);
        //@ let acc15 = append(acc14, cs15);
        //@ net_open2(t, v_base, 0, 1);
        swap_if_less(v_base, 0, 1, is_less);
        //@ net_step::<F, T>(t, v_base, 0, 1);
        //@ open cx_last::<F, T>(?cs16, ?a16, ?b16);
        //@ assert *is_less |-> ?g16;
        //@ calls_append::<F, T>(f0, acc15, g15, cs16, g16);
        //@ fits_append(rel, acc15, cs16);
        //@ let acc16 = append(acc15, cs16);
        //@ net_open2(t, v_base, 2, 4);
        swap_if_less(v_base, 2, 4, is_less);
        //@ net_step::<F, T>(t, v_base, 2, 4);
        //@ open cx_last::<F, T>(?cs17, ?a17, ?b17);
        //@ assert *is_less |-> ?g17;
        //@ calls_append::<F, T>(f0, acc16, g16, cs17, g17);
        //@ fits_append(rel, acc16, cs17);
        //@ let acc17 = append(acc16, cs17);
        //@ net_open2(t, v_base, 3, 5);
        swap_if_less(v_base, 3, 5, is_less);
        //@ net_step::<F, T>(t, v_base, 3, 5);
        //@ open cx_last::<F, T>(?cs18, ?a18, ?b18);
        //@ assert *is_less |-> ?g18;
        //@ calls_append::<F, T>(f0, acc17, g17, cs18, g18);
        //@ fits_append(rel, acc17, cs18);
        //@ let acc18 = append(acc17, cs18);
        //@ net_open2(t, v_base, 6, 8);
        swap_if_less(v_base, 6, 8, is_less);
        //@ net_step::<F, T>(t, v_base, 6, 8);
        //@ open cx_last::<F, T>(?cs19, ?a19, ?b19);
        //@ assert *is_less |-> ?g19;
        //@ calls_append::<F, T>(f0, acc18, g18, cs19, g19);
        //@ fits_append(rel, acc18, cs19);
        //@ let acc19 = append(acc18, cs19);
        //@ net_open2(t, v_base, 2, 3);
        swap_if_less(v_base, 2, 3, is_less);
        //@ net_step::<F, T>(t, v_base, 2, 3);
        //@ open cx_last::<F, T>(?cs20, ?a20, ?b20);
        //@ assert *is_less |-> ?g20;
        //@ calls_append::<F, T>(f0, acc19, g19, cs20, g20);
        //@ fits_append(rel, acc19, cs20);
        //@ let acc20 = append(acc19, cs20);
        //@ net_open2(t, v_base, 4, 5);
        swap_if_less(v_base, 4, 5, is_less);
        //@ net_step::<F, T>(t, v_base, 4, 5);
        //@ open cx_last::<F, T>(?cs21, ?a21, ?b21);
        //@ assert *is_less |-> ?g21;
        //@ calls_append::<F, T>(f0, acc20, g20, cs21, g21);
        //@ fits_append(rel, acc20, cs21);
        //@ let acc21 = append(acc20, cs21);
        //@ net_open2(t, v_base, 6, 7);
        swap_if_less(v_base, 6, 7, is_less);
        //@ net_step::<F, T>(t, v_base, 6, 7);
        //@ open cx_last::<F, T>(?cs22, ?a22, ?b22);
        //@ assert *is_less |-> ?g22;
        //@ calls_append::<F, T>(f0, acc21, g21, cs22, g22);
        //@ fits_append(rel, acc21, cs22);
        //@ let acc22 = append(acc21, cs22);
        //@ net_open2(t, v_base, 1, 2);
        swap_if_less(v_base, 1, 2, is_less);
        //@ net_step::<F, T>(t, v_base, 1, 2);
        //@ open cx_last::<F, T>(?cs23, ?a23, ?b23);
        //@ assert *is_less |-> ?g23;
        //@ calls_append::<F, T>(f0, acc22, g22, cs23, g23);
        //@ fits_append(rel, acc22, cs23);
        //@ let acc23 = append(acc22, cs23);
        //@ net_open2(t, v_base, 3, 4);
        swap_if_less(v_base, 3, 4, is_less);
        //@ net_step::<F, T>(t, v_base, 3, 4);
        //@ open cx_last::<F, T>(?cs24, ?a24, ?b24);
        //@ assert *is_less |-> ?g24;
        //@ calls_append::<F, T>(f0, acc23, g23, cs24, g24);
        //@ fits_append(rel, acc23, cs24);
        //@ let acc24 = append(acc23, cs24);
        //@ net_open2(t, v_base, 5, 6);
        swap_if_less(v_base, 5, 6, is_less);
        //@ net_step::<F, T>(t, v_base, 5, 6);
        //@ open cx_last::<F, T>(?cs25, ?a25, ?b25);
        //@ assert *is_less |-> ?g25;
        //@ calls_append::<F, T>(f0, acc24, g24, cs25, g25);
        //@ fits_append(rel, acc24, cs25);
        //@ let acc25 = append(acc24, cs25);
        //@ net9_sorted::<F, T>(rel, vs, nth(0, c0), nth(1, c0), nth(2, c0), nth(3, c0), nth(4, c0), nth(5, c0), nth(6, c0), nth(7, c0), nth(8, c0), cs1, a1, b1, cs2, a2, b2, cs3, a3, b3, cs4, a4, b4, cs5, a5, b5, cs6, a6, b6, cs7, a7, b7, cs8, a8, b8, cs9, a9, b9, cs10, a10, b10, cs11, a11, b11, cs12, a12, b12, cs13, a13, b13, cs14, a14, b14, cs15, a15, b15, cs16, a16, b16, cs17, a17, b17, cs18, a18, b18, cs19, a19, b19, cs20, a20, b20, cs21, a21, b21, cs22, a22, b22, cs23, a23, b23, cs24, a24, b24, cs25, a25, b25);
        //@ netc_finish(t, v_base, cons(a16, cons(a23, cons(b23, cons(a24, cons(b24, cons(a25, cons(b25, cons(b22, cons(b19, nil))))))))), drop(9, c0));
        //@ close exists::<list<answer<F, T>>>(acc25);
        //@ open array::<T>(v_base, 0, nil);
        //@ leak type_interp::<T>();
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
req thread_token(?t) &*& t == currentThread &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*&
    array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
@*/
/*@
ens thread_token(t) &*&
    // A comparator can change a T with interior mutability. For a Freeze T, these are the same elements as before.
    array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& (!is_Freeze(typeid(T)) || perm(vs1, vs)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    // cs: the comparator's calls. If rel fits their answers and is an order on these values: the first 13 are sorted (for a Freeze T).
    exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
    (!is_Freeze(typeid(T)) || !fits(rel, cs) || !order_on(rel, vs) || sorted_by(rel, take(13, vs1)));
@*/
// After a panic: as for sort9_optimal.
/*@
on_unwind_ens thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    13 <= v.len() &*& array::<T>(v as *T, 0, nil) &*& net_hole2::<T>(t, v as *T, v.len(), ?i, ?j, ?a, ?b, vs, _) &*& panic_at(?site) &*&
    if site == in_is_less {
        cmp_lent::<T>(?k, t, v as *T + j, v as *T + i, b, a, ?rb, ?ra, ?fb, ?fa) &*& [1/2]lifetime_token(k) &*&
        [fb]ref_initialized::<T>(rb) &*& [fa]ref_initialized::<T>(ra)
    } else {
        *(v as *T + j) |-> ?b1 &*& <T>.own(t, b1) &*& *(v as *T + i) |-> ?a1 &*& <T>.own(t, a1) &*& (!is_Freeze(typeid(T)) || b1 == b && a1 == a)
    };
@*/
/*@
safety_proof {
    close exists::<fix(T, T, bool)>(no_relation); // a safe caller doesn't choose a relation
    call();
    assert array::<T>(v as *T, ?n, _);
    if n != v.len() { leak type_interp::<T>(); open array::<T>(v as *T, 0, nil); net_panicked::<T>(_t, v as *T, v.len()); } else { leak exists::<list<answer<F, T>>>(_); } // after a panic, or not
}
@*/
{
    //@ produce_type_interp::<T>();
    if v.len() < 13 {
        intrinsics::abort_immediate();
    }

    let v_base = v.as_mut_ptr();
    //@ open exists::<fix(T, T, bool)>(rel);
    /*@
    {
        close insert_seg::<T>(t, v_base, v.len(), vs);
        close array::<T>(v_base, 0, nil);
    }
    @*/
    // c0: what the cells hold at the start, under a new name (netc_start), so that the order proof never unfolds vs.
    //@ netc_start(t, v_base);
    //@ assert netc::<T>(t, v_base, _, vs, ?c0);
    //@ drop_n_plus_one(0, c0);
    //@ drop_n_plus_one(1, c0);
    //@ drop_n_plus_one(2, c0);
    //@ drop_n_plus_one(3, c0);
    //@ drop_n_plus_one(4, c0);
    //@ drop_n_plus_one(5, c0);
    //@ drop_n_plus_one(6, c0);
    //@ drop_n_plus_one(7, c0);
    //@ drop_n_plus_one(8, c0);
    //@ drop_n_plus_one(9, c0);
    //@ drop_n_plus_one(10, c0);
    //@ drop_n_plus_one(11, c0);
    //@ drop_n_plus_one(12, c0);

    // Optimal sorting network see:
    // https://bertdobbelaere.github.io/sorting_networks.html.

    // SAFETY: We checked the len.
    unsafe {
        //@ net_open2(t, v_base, 0, 12);
        swap_if_less(v_base, 0, 12, is_less);
        //@ net_step::<F, T>(t, v_base, 0, 12);
        //@ open cx_last::<F, T>(?cs1, ?a1, ?b1);
        //@ assert *is_less |-> ?g1;
        //@ calls_append::<F, T>(f0, nil, f0, cs1, g1);
        //@ fits_append(rel, nil, cs1);
        //@ let acc1 = append(nil, cs1);
        //@ net_open2(t, v_base, 1, 10);
        swap_if_less(v_base, 1, 10, is_less);
        //@ net_step::<F, T>(t, v_base, 1, 10);
        //@ open cx_last::<F, T>(?cs2, ?a2, ?b2);
        //@ assert *is_less |-> ?g2;
        //@ calls_append::<F, T>(f0, acc1, g1, cs2, g2);
        //@ fits_append(rel, acc1, cs2);
        //@ let acc2 = append(acc1, cs2);
        //@ net_open2(t, v_base, 2, 9);
        swap_if_less(v_base, 2, 9, is_less);
        //@ net_step::<F, T>(t, v_base, 2, 9);
        //@ open cx_last::<F, T>(?cs3, ?a3, ?b3);
        //@ assert *is_less |-> ?g3;
        //@ calls_append::<F, T>(f0, acc2, g2, cs3, g3);
        //@ fits_append(rel, acc2, cs3);
        //@ let acc3 = append(acc2, cs3);
        //@ net_open2(t, v_base, 3, 7);
        swap_if_less(v_base, 3, 7, is_less);
        //@ net_step::<F, T>(t, v_base, 3, 7);
        //@ open cx_last::<F, T>(?cs4, ?a4, ?b4);
        //@ assert *is_less |-> ?g4;
        //@ calls_append::<F, T>(f0, acc3, g3, cs4, g4);
        //@ fits_append(rel, acc3, cs4);
        //@ let acc4 = append(acc3, cs4);
        //@ net_open2(t, v_base, 5, 11);
        swap_if_less(v_base, 5, 11, is_less);
        //@ net_step::<F, T>(t, v_base, 5, 11);
        //@ open cx_last::<F, T>(?cs5, ?a5, ?b5);
        //@ assert *is_less |-> ?g5;
        //@ calls_append::<F, T>(f0, acc4, g4, cs5, g5);
        //@ fits_append(rel, acc4, cs5);
        //@ let acc5 = append(acc4, cs5);
        //@ net_open2(t, v_base, 6, 8);
        swap_if_less(v_base, 6, 8, is_less);
        //@ net_step::<F, T>(t, v_base, 6, 8);
        //@ open cx_last::<F, T>(?cs6, ?a6, ?b6);
        //@ assert *is_less |-> ?g6;
        //@ calls_append::<F, T>(f0, acc5, g5, cs6, g6);
        //@ fits_append(rel, acc5, cs6);
        //@ let acc6 = append(acc5, cs6);
        //@ net_open2(t, v_base, 1, 6);
        swap_if_less(v_base, 1, 6, is_less);
        //@ net_step::<F, T>(t, v_base, 1, 6);
        //@ open cx_last::<F, T>(?cs7, ?a7, ?b7);
        //@ assert *is_less |-> ?g7;
        //@ calls_append::<F, T>(f0, acc6, g6, cs7, g7);
        //@ fits_append(rel, acc6, cs7);
        //@ let acc7 = append(acc6, cs7);
        //@ net_open2(t, v_base, 2, 3);
        swap_if_less(v_base, 2, 3, is_less);
        //@ net_step::<F, T>(t, v_base, 2, 3);
        //@ open cx_last::<F, T>(?cs8, ?a8, ?b8);
        //@ assert *is_less |-> ?g8;
        //@ calls_append::<F, T>(f0, acc7, g7, cs8, g8);
        //@ fits_append(rel, acc7, cs8);
        //@ let acc8 = append(acc7, cs8);
        //@ net_open2(t, v_base, 4, 11);
        swap_if_less(v_base, 4, 11, is_less);
        //@ net_step::<F, T>(t, v_base, 4, 11);
        //@ open cx_last::<F, T>(?cs9, ?a9, ?b9);
        //@ assert *is_less |-> ?g9;
        //@ calls_append::<F, T>(f0, acc8, g8, cs9, g9);
        //@ fits_append(rel, acc8, cs9);
        //@ let acc9 = append(acc8, cs9);
        //@ net_open2(t, v_base, 7, 9);
        swap_if_less(v_base, 7, 9, is_less);
        //@ net_step::<F, T>(t, v_base, 7, 9);
        //@ open cx_last::<F, T>(?cs10, ?a10, ?b10);
        //@ assert *is_less |-> ?g10;
        //@ calls_append::<F, T>(f0, acc9, g9, cs10, g10);
        //@ fits_append(rel, acc9, cs10);
        //@ let acc10 = append(acc9, cs10);
        //@ net_open2(t, v_base, 8, 10);
        swap_if_less(v_base, 8, 10, is_less);
        //@ net_step::<F, T>(t, v_base, 8, 10);
        //@ open cx_last::<F, T>(?cs11, ?a11, ?b11);
        //@ assert *is_less |-> ?g11;
        //@ calls_append::<F, T>(f0, acc10, g10, cs11, g11);
        //@ fits_append(rel, acc10, cs11);
        //@ let acc11 = append(acc10, cs11);
        //@ net_open2(t, v_base, 0, 4);
        swap_if_less(v_base, 0, 4, is_less);
        //@ net_step::<F, T>(t, v_base, 0, 4);
        //@ open cx_last::<F, T>(?cs12, ?a12, ?b12);
        //@ assert *is_less |-> ?g12;
        //@ calls_append::<F, T>(f0, acc11, g11, cs12, g12);
        //@ fits_append(rel, acc11, cs12);
        //@ let acc12 = append(acc11, cs12);
        //@ net_open2(t, v_base, 1, 2);
        swap_if_less(v_base, 1, 2, is_less);
        //@ net_step::<F, T>(t, v_base, 1, 2);
        //@ open cx_last::<F, T>(?cs13, ?a13, ?b13);
        //@ assert *is_less |-> ?g13;
        //@ calls_append::<F, T>(f0, acc12, g12, cs13, g13);
        //@ fits_append(rel, acc12, cs13);
        //@ let acc13 = append(acc12, cs13);
        //@ net_open2(t, v_base, 3, 6);
        swap_if_less(v_base, 3, 6, is_less);
        //@ net_step::<F, T>(t, v_base, 3, 6);
        //@ open cx_last::<F, T>(?cs14, ?a14, ?b14);
        //@ assert *is_less |-> ?g14;
        //@ calls_append::<F, T>(f0, acc13, g13, cs14, g14);
        //@ fits_append(rel, acc13, cs14);
        //@ let acc14 = append(acc13, cs14);
        //@ net_open2(t, v_base, 7, 8);
        swap_if_less(v_base, 7, 8, is_less);
        //@ net_step::<F, T>(t, v_base, 7, 8);
        //@ open cx_last::<F, T>(?cs15, ?a15, ?b15);
        //@ assert *is_less |-> ?g15;
        //@ calls_append::<F, T>(f0, acc14, g14, cs15, g15);
        //@ fits_append(rel, acc14, cs15);
        //@ let acc15 = append(acc14, cs15);
        //@ net_open2(t, v_base, 9, 10);
        swap_if_less(v_base, 9, 10, is_less);
        //@ net_step::<F, T>(t, v_base, 9, 10);
        //@ open cx_last::<F, T>(?cs16, ?a16, ?b16);
        //@ assert *is_less |-> ?g16;
        //@ calls_append::<F, T>(f0, acc15, g15, cs16, g16);
        //@ fits_append(rel, acc15, cs16);
        //@ let acc16 = append(acc15, cs16);
        //@ net_open2(t, v_base, 11, 12);
        swap_if_less(v_base, 11, 12, is_less);
        //@ net_step::<F, T>(t, v_base, 11, 12);
        //@ open cx_last::<F, T>(?cs17, ?a17, ?b17);
        //@ assert *is_less |-> ?g17;
        //@ calls_append::<F, T>(f0, acc16, g16, cs17, g17);
        //@ fits_append(rel, acc16, cs17);
        //@ let acc17 = append(acc16, cs17);
        //@ net_open2(t, v_base, 4, 6);
        swap_if_less(v_base, 4, 6, is_less);
        //@ net_step::<F, T>(t, v_base, 4, 6);
        //@ open cx_last::<F, T>(?cs18, ?a18, ?b18);
        //@ assert *is_less |-> ?g18;
        //@ calls_append::<F, T>(f0, acc17, g17, cs18, g18);
        //@ fits_append(rel, acc17, cs18);
        //@ let acc18 = append(acc17, cs18);
        //@ net_open2(t, v_base, 5, 9);
        swap_if_less(v_base, 5, 9, is_less);
        //@ net_step::<F, T>(t, v_base, 5, 9);
        //@ open cx_last::<F, T>(?cs19, ?a19, ?b19);
        //@ assert *is_less |-> ?g19;
        //@ calls_append::<F, T>(f0, acc18, g18, cs19, g19);
        //@ fits_append(rel, acc18, cs19);
        //@ let acc19 = append(acc18, cs19);
        //@ net_open2(t, v_base, 8, 11);
        swap_if_less(v_base, 8, 11, is_less);
        //@ net_step::<F, T>(t, v_base, 8, 11);
        //@ open cx_last::<F, T>(?cs20, ?a20, ?b20);
        //@ assert *is_less |-> ?g20;
        //@ calls_append::<F, T>(f0, acc19, g19, cs20, g20);
        //@ fits_append(rel, acc19, cs20);
        //@ let acc20 = append(acc19, cs20);
        //@ net_open2(t, v_base, 10, 12);
        swap_if_less(v_base, 10, 12, is_less);
        //@ net_step::<F, T>(t, v_base, 10, 12);
        //@ open cx_last::<F, T>(?cs21, ?a21, ?b21);
        //@ assert *is_less |-> ?g21;
        //@ calls_append::<F, T>(f0, acc20, g20, cs21, g21);
        //@ fits_append(rel, acc20, cs21);
        //@ let acc21 = append(acc20, cs21);
        //@ net_open2(t, v_base, 0, 5);
        swap_if_less(v_base, 0, 5, is_less);
        //@ net_step::<F, T>(t, v_base, 0, 5);
        //@ open cx_last::<F, T>(?cs22, ?a22, ?b22);
        //@ assert *is_less |-> ?g22;
        //@ calls_append::<F, T>(f0, acc21, g21, cs22, g22);
        //@ fits_append(rel, acc21, cs22);
        //@ let acc22 = append(acc21, cs22);
        //@ net_open2(t, v_base, 3, 8);
        swap_if_less(v_base, 3, 8, is_less);
        //@ net_step::<F, T>(t, v_base, 3, 8);
        //@ open cx_last::<F, T>(?cs23, ?a23, ?b23);
        //@ assert *is_less |-> ?g23;
        //@ calls_append::<F, T>(f0, acc22, g22, cs23, g23);
        //@ fits_append(rel, acc22, cs23);
        //@ let acc23 = append(acc22, cs23);
        //@ net_open2(t, v_base, 4, 7);
        swap_if_less(v_base, 4, 7, is_less);
        //@ net_step::<F, T>(t, v_base, 4, 7);
        //@ open cx_last::<F, T>(?cs24, ?a24, ?b24);
        //@ assert *is_less |-> ?g24;
        //@ calls_append::<F, T>(f0, acc23, g23, cs24, g24);
        //@ fits_append(rel, acc23, cs24);
        //@ let acc24 = append(acc23, cs24);
        //@ net_open2(t, v_base, 6, 11);
        swap_if_less(v_base, 6, 11, is_less);
        //@ net_step::<F, T>(t, v_base, 6, 11);
        //@ open cx_last::<F, T>(?cs25, ?a25, ?b25);
        //@ assert *is_less |-> ?g25;
        //@ calls_append::<F, T>(f0, acc24, g24, cs25, g25);
        //@ fits_append(rel, acc24, cs25);
        //@ let acc25 = append(acc24, cs25);
        //@ net_open2(t, v_base, 9, 10);
        swap_if_less(v_base, 9, 10, is_less);
        //@ net_step::<F, T>(t, v_base, 9, 10);
        //@ open cx_last::<F, T>(?cs26, ?a26, ?b26);
        //@ assert *is_less |-> ?g26;
        //@ calls_append::<F, T>(f0, acc25, g25, cs26, g26);
        //@ fits_append(rel, acc25, cs26);
        //@ let acc26 = append(acc25, cs26);
        //@ net_open2(t, v_base, 0, 1);
        swap_if_less(v_base, 0, 1, is_less);
        //@ net_step::<F, T>(t, v_base, 0, 1);
        //@ open cx_last::<F, T>(?cs27, ?a27, ?b27);
        //@ assert *is_less |-> ?g27;
        //@ calls_append::<F, T>(f0, acc26, g26, cs27, g27);
        //@ fits_append(rel, acc26, cs27);
        //@ let acc27 = append(acc26, cs27);
        //@ net_open2(t, v_base, 2, 5);
        swap_if_less(v_base, 2, 5, is_less);
        //@ net_step::<F, T>(t, v_base, 2, 5);
        //@ open cx_last::<F, T>(?cs28, ?a28, ?b28);
        //@ assert *is_less |-> ?g28;
        //@ calls_append::<F, T>(f0, acc27, g27, cs28, g28);
        //@ fits_append(rel, acc27, cs28);
        //@ let acc28 = append(acc27, cs28);
        //@ net_open2(t, v_base, 6, 9);
        swap_if_less(v_base, 6, 9, is_less);
        //@ net_step::<F, T>(t, v_base, 6, 9);
        //@ open cx_last::<F, T>(?cs29, ?a29, ?b29);
        //@ assert *is_less |-> ?g29;
        //@ calls_append::<F, T>(f0, acc28, g28, cs29, g29);
        //@ fits_append(rel, acc28, cs29);
        //@ let acc29 = append(acc28, cs29);
        //@ net_open2(t, v_base, 7, 8);
        swap_if_less(v_base, 7, 8, is_less);
        //@ net_step::<F, T>(t, v_base, 7, 8);
        //@ open cx_last::<F, T>(?cs30, ?a30, ?b30);
        //@ assert *is_less |-> ?g30;
        //@ calls_append::<F, T>(f0, acc29, g29, cs30, g30);
        //@ fits_append(rel, acc29, cs30);
        //@ let acc30 = append(acc29, cs30);
        //@ net_open2(t, v_base, 10, 11);
        swap_if_less(v_base, 10, 11, is_less);
        //@ net_step::<F, T>(t, v_base, 10, 11);
        //@ open cx_last::<F, T>(?cs31, ?a31, ?b31);
        //@ assert *is_less |-> ?g31;
        //@ calls_append::<F, T>(f0, acc30, g30, cs31, g31);
        //@ fits_append(rel, acc30, cs31);
        //@ let acc31 = append(acc30, cs31);
        //@ net_open2(t, v_base, 1, 3);
        swap_if_less(v_base, 1, 3, is_less);
        //@ net_step::<F, T>(t, v_base, 1, 3);
        //@ open cx_last::<F, T>(?cs32, ?a32, ?b32);
        //@ assert *is_less |-> ?g32;
        //@ calls_append::<F, T>(f0, acc31, g31, cs32, g32);
        //@ fits_append(rel, acc31, cs32);
        //@ let acc32 = append(acc31, cs32);
        //@ net_open2(t, v_base, 2, 4);
        swap_if_less(v_base, 2, 4, is_less);
        //@ net_step::<F, T>(t, v_base, 2, 4);
        //@ open cx_last::<F, T>(?cs33, ?a33, ?b33);
        //@ assert *is_less |-> ?g33;
        //@ calls_append::<F, T>(f0, acc32, g32, cs33, g33);
        //@ fits_append(rel, acc32, cs33);
        //@ let acc33 = append(acc32, cs33);
        //@ net_open2(t, v_base, 5, 6);
        swap_if_less(v_base, 5, 6, is_less);
        //@ net_step::<F, T>(t, v_base, 5, 6);
        //@ open cx_last::<F, T>(?cs34, ?a34, ?b34);
        //@ assert *is_less |-> ?g34;
        //@ calls_append::<F, T>(f0, acc33, g33, cs34, g34);
        //@ fits_append(rel, acc33, cs34);
        //@ let acc34 = append(acc33, cs34);
        //@ net_open2(t, v_base, 9, 10);
        swap_if_less(v_base, 9, 10, is_less);
        //@ net_step::<F, T>(t, v_base, 9, 10);
        //@ open cx_last::<F, T>(?cs35, ?a35, ?b35);
        //@ assert *is_less |-> ?g35;
        //@ calls_append::<F, T>(f0, acc34, g34, cs35, g35);
        //@ fits_append(rel, acc34, cs35);
        //@ let acc35 = append(acc34, cs35);
        //@ net_open2(t, v_base, 1, 2);
        swap_if_less(v_base, 1, 2, is_less);
        //@ net_step::<F, T>(t, v_base, 1, 2);
        //@ open cx_last::<F, T>(?cs36, ?a36, ?b36);
        //@ assert *is_less |-> ?g36;
        //@ calls_append::<F, T>(f0, acc35, g35, cs36, g36);
        //@ fits_append(rel, acc35, cs36);
        //@ let acc36 = append(acc35, cs36);
        //@ net_open2(t, v_base, 3, 4);
        swap_if_less(v_base, 3, 4, is_less);
        //@ net_step::<F, T>(t, v_base, 3, 4);
        //@ open cx_last::<F, T>(?cs37, ?a37, ?b37);
        //@ assert *is_less |-> ?g37;
        //@ calls_append::<F, T>(f0, acc36, g36, cs37, g37);
        //@ fits_append(rel, acc36, cs37);
        //@ let acc37 = append(acc36, cs37);
        //@ net_open2(t, v_base, 5, 7);
        swap_if_less(v_base, 5, 7, is_less);
        //@ net_step::<F, T>(t, v_base, 5, 7);
        //@ open cx_last::<F, T>(?cs38, ?a38, ?b38);
        //@ assert *is_less |-> ?g38;
        //@ calls_append::<F, T>(f0, acc37, g37, cs38, g38);
        //@ fits_append(rel, acc37, cs38);
        //@ let acc38 = append(acc37, cs38);
        //@ net_open2(t, v_base, 6, 8);
        swap_if_less(v_base, 6, 8, is_less);
        //@ net_step::<F, T>(t, v_base, 6, 8);
        //@ open cx_last::<F, T>(?cs39, ?a39, ?b39);
        //@ assert *is_less |-> ?g39;
        //@ calls_append::<F, T>(f0, acc38, g38, cs39, g39);
        //@ fits_append(rel, acc38, cs39);
        //@ let acc39 = append(acc38, cs39);
        //@ net_open2(t, v_base, 2, 3);
        swap_if_less(v_base, 2, 3, is_less);
        //@ net_step::<F, T>(t, v_base, 2, 3);
        //@ open cx_last::<F, T>(?cs40, ?a40, ?b40);
        //@ assert *is_less |-> ?g40;
        //@ calls_append::<F, T>(f0, acc39, g39, cs40, g40);
        //@ fits_append(rel, acc39, cs40);
        //@ let acc40 = append(acc39, cs40);
        //@ net_open2(t, v_base, 4, 5);
        swap_if_less(v_base, 4, 5, is_less);
        //@ net_step::<F, T>(t, v_base, 4, 5);
        //@ open cx_last::<F, T>(?cs41, ?a41, ?b41);
        //@ assert *is_less |-> ?g41;
        //@ calls_append::<F, T>(f0, acc40, g40, cs41, g41);
        //@ fits_append(rel, acc40, cs41);
        //@ let acc41 = append(acc40, cs41);
        //@ net_open2(t, v_base, 6, 7);
        swap_if_less(v_base, 6, 7, is_less);
        //@ net_step::<F, T>(t, v_base, 6, 7);
        //@ open cx_last::<F, T>(?cs42, ?a42, ?b42);
        //@ assert *is_less |-> ?g42;
        //@ calls_append::<F, T>(f0, acc41, g41, cs42, g42);
        //@ fits_append(rel, acc41, cs42);
        //@ let acc42 = append(acc41, cs42);
        //@ net_open2(t, v_base, 8, 9);
        swap_if_less(v_base, 8, 9, is_less);
        //@ net_step::<F, T>(t, v_base, 8, 9);
        //@ open cx_last::<F, T>(?cs43, ?a43, ?b43);
        //@ assert *is_less |-> ?g43;
        //@ calls_append::<F, T>(f0, acc42, g42, cs43, g43);
        //@ fits_append(rel, acc42, cs43);
        //@ let acc43 = append(acc42, cs43);
        //@ net_open2(t, v_base, 3, 4);
        swap_if_less(v_base, 3, 4, is_less);
        //@ net_step::<F, T>(t, v_base, 3, 4);
        //@ open cx_last::<F, T>(?cs44, ?a44, ?b44);
        //@ assert *is_less |-> ?g44;
        //@ calls_append::<F, T>(f0, acc43, g43, cs44, g44);
        //@ fits_append(rel, acc43, cs44);
        //@ let acc44 = append(acc43, cs44);
        //@ net_open2(t, v_base, 5, 6);
        swap_if_less(v_base, 5, 6, is_less);
        //@ net_step::<F, T>(t, v_base, 5, 6);
        //@ open cx_last::<F, T>(?cs45, ?a45, ?b45);
        //@ assert *is_less |-> ?g45;
        //@ calls_append::<F, T>(f0, acc44, g44, cs45, g45);
        //@ fits_append(rel, acc44, cs45);
        //@ let acc45 = append(acc44, cs45);
        //@ net13_sorted::<F, T>(rel, vs, nth(0, c0), nth(1, c0), nth(2, c0), nth(3, c0), nth(4, c0), nth(5, c0), nth(6, c0), nth(7, c0), nth(8, c0), nth(9, c0), nth(10, c0), nth(11, c0), nth(12, c0), cs1, a1, b1, cs2, a2, b2, cs3, a3, b3, cs4, a4, b4, cs5, a5, b5, cs6, a6, b6, cs7, a7, b7, cs8, a8, b8, cs9, a9, b9, cs10, a10, b10, cs11, a11, b11, cs12, a12, b12, cs13, a13, b13, cs14, a14, b14, cs15, a15, b15, cs16, a16, b16, cs17, a17, b17, cs18, a18, b18, cs19, a19, b19, cs20, a20, b20, cs21, a21, b21, cs22, a22, b22, cs23, a23, b23, cs24, a24, b24, cs25, a25, b25, cs26, a26, b26, cs27, a27, b27, cs28, a28, b28, cs29, a29, b29, cs30, a30, b30, cs31, a31, b31, cs32, a32, b32, cs33, a33, b33, cs34, a34, b34, cs35, a35, b35, cs36, a36, b36, cs37, a37, b37, cs38, a38, b38, cs39, a39, b39, cs40, a40, b40, cs41, a41, b41, cs42, a42, b42, cs43, a43, b43, cs44, a44, b44, cs45, a45, b45);
        //@ netc_finish(t, v_base, cons(a27, cons(a36, cons(a40, cons(a44, cons(b44, cons(a45, cons(b45, cons(b42, cons(a43, cons(b43, cons(b35, cons(b31, cons(b21, nil))))))))))))), drop(13, c0));
        //@ close exists::<list<answer<F, T>>>(acc45);
        //@ open array::<T>(v_base, 0, nil);
        //@ leak type_interp::<T>();
    }
}

/*@

// `len` elements vs at `p`, each owned.
pred insert_seg<T>(t: thread_id_t, p: *T, len: usize, vs: list<T>) = p[..len] |-> vs &*& foreach(vs, own::<T>(t));

// The elements us at `p[..n]` except the one at `g` (the gap), each owned. If q: with z in the gap, they are sorted by r.
pred insert_hole<T>(t: thread_id_t, p: *T, n: usize, g: *T, us: list<T>, r: fix(T, T, bool), z: T, q: bool) =
    insert_seg::<T>(t, p, ?gi, ?xs) &*& g == p + gi &*& gi < n &*& insert_seg::<T>(t, g + 1, n - gi - 1, ?ys) &*& us == append(xs, ys) &*&
    (!q || sorted_by(r, append(xs, cons(z, ys))));

lem insert_seg_empty<T>(t: thread_id_t, p: *T)
    req pointer_within_limits(p) == true;
    ens insert_seg::<T>(t, p, 0, nil);
{
    close array::<T>(p, 0, nil);
    close foreach(nil, own::<T>(t));
    close insert_seg::<T>(t, p, 0, nil);
}

lem insert_seg_split<T>(p: *T, k: usize)
    req insert_seg::<T>(?t, p, ?len, ?vs) &*& 0 <= k &*& k <= len;
    ens insert_seg::<T>(t, p, k, take(k, vs)) &*& insert_seg::<T>(t, p + k, len - k, drop(k, vs)) &*&
        vs == append(take(k, vs), drop(k, vs));
{
    open insert_seg::<T>(t, p, len, vs);
    array_split(p, k);
    foreach_split(vs, own::<T>(t), k);
    close insert_seg::<T>(t, p, k, take(k, vs));
    close insert_seg::<T>(t, p + k, len - k, drop(k, vs));
}

lem insert_seg_join<T>(p: *T)
    req insert_seg::<T>(?t, p, ?k, ?vs1) &*& insert_seg::<T>(t, p + k, ?m, ?vs2);
    ens insert_seg::<T>(t, p, k + m, append(vs1, vs2));
{
    open insert_seg::<T>(t, p, k, vs1);
    open insert_seg::<T>(t, p + k, m, vs2);
    array_join(p);
    foreach_append(vs1, vs2);
    close insert_seg::<T>(t, p, k + m, append(vs1, vs2));
}

lem insert_seg_open1<T>(p: *T)
    req insert_seg::<T>(?t, p, 1, ?vs);
    ens *p |-> ?x &*& <T>.own(t, x) &*& pointer_within_limits(p + 1) == true &*& vs == cons(x, nil);
{
    open insert_seg::<T>(t, p, 1, vs);
    open array::<T>(p, 1, vs);
    open array::<T>(p + 1, 0, _);
    open foreach(vs, own::<T>(t));
    open foreach(tail(vs), own::<T>(t));
    open own::<T>(t)(head(vs));
}

lem insert_seg_close1<T>(p: *T)
    req *p |-> ?x &*& <T>.own(?t, x);
    ens insert_seg::<T>(t, p, 1, cons(x, nil));
{
    points_to_limits::<T>(p);
    close array::<T>(p + 1, 0, nil);
    close array::<T>(p, 1, cons(x, nil));
    close own::<T>(t)(x);
    close foreach(nil, own::<T>(t));
    close foreach(cons(x, nil), own::<T>(t));
    close insert_seg::<T>(t, p, 1, cons(x, nil));
}

// What insert_tail holds while the comparator runs: before the loop, where no element has moved yet, or in the loop.
pred tail_at(in_loop: bool) = true;

// Before the loop: the last two elements are lent.
pred tail_first<T>(t: thread_id_t, p: *T, n: usize, vs: list<T>, xs: list<T>, y: T, z: T, k: lifetime_t, rx: *T, ry: *T, fx: real, fy: real) =
    2 <= n &*& insert_seg::<T>(t, p, n - 2, xs) &*& cmp_lent::<T>(k, t, p + (n - 2) + 1, p + (n - 2), z, y, rx, ry, fx, fy) &*&
    vs == append(xs, cons(y, cons(z, nil)));

// In the loop: the gap is at p + s + 1, the element x left of it is lent, and the guard has z, the last element of vs.
pred tail_in_loop<T>(t: thread_id_t, p: *T, n: usize, vs: list<T>, s: i32, xs: list<T>, x: T, ys: list<T>, z: T, k: lifetime_t, r: *T, f: real) =
    0 <= s &*& s + 2 <= n &*& insert_seg::<T>(t, p, s, xs) &*& insert_seg::<T>(t, p + s + 2, n - s - 2, ys) &*&
    cell_shared::<T>(k, t, p + s, x) &*& [1/4]lifetime_token(k) &*& close_frac_borrow_token(f, ref_initialized_::<T>(r), 1/4, k) &*&
    (!is_Freeze(typeid(T)) || vs == append(append(xs, cons(x, ys)), cons(z, nil)));

// What insertion_sort_shift_left holds during a call of insert_tail for the first m elements: the others. vs were all elements at the start,
// and us are the first m before the call.
pred shift_rest<T>(t: thread_id_t, p: *T, len: usize, vs: list<T>, m: i32, us: list<T>, rest: list<T>) =
    m <= len &*& insert_seg::<T>(t, p + m, len - m, rest) &*& (!is_Freeze(typeid(T)) || perm(append(us, rest), vs));

@*/

/// Sorts range [begin, tail] assuming [begin, tail) is already sorted.
///
/// # Safety
/// begin < tail and p must be valid and initialized for all begin <= p <= tail.
unsafe fn insert_tail<T, F: FnMut(&T, &T) -> bool>(begin: *mut T, tail: *mut T, is_less: &mut F)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& begin[..?n] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    2 <= n &*& tail == begin + (n - 1) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
@*/
/*@
ens thread_token(t) &*& type_interp::<T>() &*& begin[..n] |-> ?vs1 &*& foreach(vs1, own::<T>(t)) &*&
    // A comparator can change a T with interior mutability. For a Freeze T, these are the same elements as before.
    (!is_Freeze(typeid(T)) || perm(vs1, vs)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    // cs: the comparator's calls. If rel fits their answers and is an order on these values, and all but the last were sorted: all are sorted.
    exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
    (!is_Freeze(typeid(T)) || !fits(rel, cs) || !order_on(rel, vs) || !sorted_by(rel, take(n - 1, vs)) || sorted_by(rel, vs1));
@*/
// After a panic in the comparator, tail_panicked gives all elements back, each once. In the loop, the guard's drop has filled the gap.
/*@
on_unwind_ens thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*& tail_at(?in_loop) &*&
    if in_loop {
        tail_in_loop::<T>(t, begin, n, vs, ?s, ?xs, ?x, ?ys, ?z, ?k, ?r, ?f) &*& [1/2]lifetime_token(k) &*& [f]ref_initialized::<T>(r) &*&
        *(begin + s + 1) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == z)
    } else {
        tail_first::<T>(t, begin, n, vs, ?xs, ?y, ?z, ?k, ?rx, ?ry, ?fx, ?fy) &*& [1/2]lifetime_token(k) &*&
        [fx]ref_initialized::<T>(rx) &*& [fy]ref_initialized::<T>(ry)
    };
@*/
{
    // SAFETY: see individual comments.
    unsafe {
        //@ open exists::<fix(T, T, bool)>(rel);
        //@ if is_Freeze(typeid(T)) {} else {}
        //@ let xs0 = take(n - 2, vs);
        //@ zst_one_value(begin, n);
        /*@
        {
            close insert_seg::<T>(t, begin, n, vs);
            insert_seg_split(begin, n - 2);
            insert_seg_split(begin + (n - 2), 1);
            insert_seg_open1(begin + (n - 2));
            insert_seg_open1(begin + (n - 2) + 1);
            points_to_limits::<T>(begin + (n - 2));
            assert tail == begin + (n - 2) + 1;
            assert tail - 1 == begin + (n - 2);
        }
        @*/
        // SAFETY: in-bounds as tail > begin.
        let mut sift = tail.sub(1);
        //@ assert *sift |-> ?y0 &*& *tail |-> ?z0;
        // us: all elements but the last, z0.
        //@ let us = append(xs0, cons(y0, nil));
        //@ append_assoc(xs0, cons(y0, nil), cons(z0, nil));
        //@ assert vs == append(us, cons(z0, nil));
        //@ assert length(us) == n - 1;
        //@ take_front(us, cons(z0, nil));
        //@ let k0 = begin_lifetime();
        //@ cell_share::<T>(k0, t, tail);
        //@ cell_share::<T>(k0, t, sift);
        let c0;
        {
            //@ let_lft 'a = k0;
            //@ let rt = precreate_ref(tail);
            //@ cell_ref::<T>(k0, t, rt);
            //@ let rs = precreate_ref(sift);
            //@ cell_ref::<T>(k0, t, rs);
            //@ let ft = open_frac_borrow(k0, ref_initialized_(rt), 1/4);
            //@ open [ft]ref_initialized_::<T>(rt)();
            //@ let fs = open_frac_borrow(k0, ref_initialized_(rs), 1/4);
            //@ open [fs]ref_initialized_::<T>(rs)();
            //@ close_ref_own::<'a, T>(rt);
            //@ close_ref_own::<'a, T>(rs);
            //@ close_tuple_2_own::<&'a T, &'a T>(t, std_tuple_2_::<&'a T, &'a T> { 0: rt, 1: rs });
            /*@
            {
                close cmp_lent::<T>(k0, t, begin + (n - 2) + 1, begin + (n - 2), z0, y0, rt, rs, ft, fs);
                close tail_first::<T>(t, begin, n, vs, xs0, y0, z0, k0, rt, rs, ft, fs);
                close tail_at(false);
            }
            @*/
            c0 = is_less/*@::<F, (&'a T, &'a T), 'static>@*/(&*tail, &*sift);
            /*@
            {
                open tail_at(false);
                open tail_first::<T>(t, begin, n, vs, xs0, y0, z0, k0, rt, rs, ft, fs);
                open cmp_lent::<T>(k0, t, begin + (n - 2) + 1, begin + (n - 2), z0, y0, rt, rs, ft, fs);
            }
            @*/
            //@ leak < <F as std::ops::FnOnce<(&'a T, &'a T)>>::Output>.own(_, _);
            //@ close [ft]ref_initialized_::<T>(rt)();
            //@ close_frac_borrow(ft, ref_initialized_(rt));
            //@ close [fs]ref_initialized_::<T>(rs)();
            //@ close_frac_borrow(fs, ref_initialized_(rs));
            //@ assert *is_less |-> ?g0;
            //@ cell_answer::<'a, F, T>(k0, f0, rt, rs, c0, g0);
            //@ close exists::<list<answer<F, T>>>(cons(answer(f0, z0, y0, c0, g0), nil));
        }
        //@ end_lifetime(k0);
        //@ cell_unshare::<T>(k0, t, tail);
        //@ cell_unshare::<T>(k0, t, sift);
        //@ assert *tail |-> ?z;
        if !c0 {
            /*@
            {
                insert_seg_close1(tail);
                insert_seg_close1(sift);
                insert_seg_join(sift);
                insert_seg_join(begin);
                open insert_seg::<T>(t, begin, n, _);
                perm_refl(vs);
                if is_Freeze(typeid(T)) && !rel(z0, y0) && order_on(rel, vs) && sorted_by(rel, us) { insert_spot(rel, vs, us, z0, xs0, y0, nil); }
            }
            @*/
            return;
        }

        // SAFETY: after this read tail is never read from again, as we only ever
        // read from sift, sift < tail and we only ever decrease sift. Thus this is
        // effectively a move, not a copy. Should a panic occur, or we have found
        // the correct insertion position, gap_guard ensures the element is moved
        // back into the array.
        let /*@~mut@*/ tmp = ManuallyDrop::new(tail.read());
        // tmp is lent for the whole loop. `src` is a shared reference to it, which the guard's drop may still read through when the lending has ended.
        //@ let k = begin_lifetime();
        //@ let src = precreate_ref(&tmp as *T);
        //@ gap_lend::<T>(k, t, src);
        //@ let f0_ = open_frac_borrow(k, ref_initialized_(src), 1/4);
        //@ open [f0_]ref_initialized_::<T>(src)();
        let mut gap_guard = CopyOnDrop { src: &*tmp, dst: tail, len: 1 };
        //@ close [f0_]ref_initialized_::<T>(src)();
        //@ close_frac_borrow(f0_, ref_initialized_(src));
        //@ insert_seg_empty::<T>(t, tail + 1);

        loop {
            /*@
            inv thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?fi &*& <F>.own(t, fi) &*&
                insert_seg::<T>(t, begin, ?s, ?xs) &*& sift == begin + s &*& 0 <= s &*& s + 2 <= n &*&
                *sift |-> ?x &*& <T>.own(t, x) &*& *(sift + 1) |-> ?gv &*&
                insert_seg::<T>(t, sift + 2, n - s - 2, ?ys) &*&
                (!is_Freeze(typeid(T)) || append(xs, cons(x, ys)) == us) &*&
                // The calls so far. If r fits them, the last element is less than each one that has moved or is about to.
                exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, fi) == true &*&
                (!is_Freeze(typeid(T)) || !fits(rel, cs) || less_all(rel, z, cons(x, ys))) &*&
                [_]cell_known::<T>(k, &tmp as *T, z) &*&
                lifetime_token(k) &*& [_](<T>.share)(k, t, &tmp as *T) &*& gap_lent::<T>(k, t, &tmp as *T, src, z) &*&
                gap_guard.src |-> src &*& gap_guard.dst |-> sift + 1 &*& gap_guard.len |-> 1;
            @*/
            // SAFETY: we move sift into the gap (which is valid), and point the
            // gap guard destination at sift, ensuring that if a panic occurs the
            // gap is once again filled.
            /*@
            {
                points_to_limits::<T>(sift + 1);
                close array::<T>(sift + 1 + 1, 0, nil);
                close array::<T>(sift + 1, 1, cons(gv, nil));
                array_to_array_::<T>(sift + 1);
                points_to_limits::<T>(sift);
                close array::<T>(sift + 1, 0, nil);
                close array::<T>(sift, 1, cons(x, nil));
            }
            @*/
            ptr::copy_nonoverlapping(sift, gap_guard.dst, 1);
            /*@
            {
                open array::<T>(sift, 1, _);
                open array::<T>(sift + 1, 0, _);
                open array::<T>(sift + 1, 1, _);
                open array::<T>(sift + 1 + 1, 0, _);
            }
            @*/
            gap_guard.dst = sift;

            if sift == begin {
                /*@
                {
                    insert_seg_close1(sift + 1);
                    insert_seg_join(sift + 1);
                    let q = is_Freeze(typeid(T)) && fits(rel, cs) && order_on(rel, vs) && sorted_by(rel, us);
                    insert_at_front::<T>(t, begin, s, rel, vs, us, z, x, ys, q);
                    close insert_hole::<T>(t, begin, n, sift, append(xs, cons(x, ys)), rel, z, q);
                }
                @*/
                break;
            }

            /*@
            {
                insert_seg_close1(sift + 1);
                insert_seg_join(sift + 1);
                insert_seg_split(begin, s - 1);
                insert_seg_open1(begin + (s - 1));
                points_to_limits::<T>(begin + (s - 1));
                assert sift - 1 == begin + (s - 1);
                append_assoc(take(s - 1, xs), drop(s - 1, xs), cons(x, ys));
            }
            @*/
            // SAFETY: we checked that sift != begin, thus this is in-bounds.
            sift = sift.sub(1);
            //@ assert *sift |-> ?y;
            //@ open exists::<list<answer<F, T>>>(cs);
            //@ let k1 = begin_lifetime();
            //@ cell_share::<T>(k1, t, sift);
            let c1;
            {
                //@ let_lft 'b = k;
                {
                //@ let_lft 'c = k1;
                //@ let rt1 = precreate_ref(&tmp as *T);
                //@ cell_ref::<T>(k, t, rt1);
                //@ let rs1 = precreate_ref(sift);
                //@ cell_ref::<T>(k1, t, rs1);
                //@ let ft1 = open_frac_borrow(k, ref_initialized_(rt1), 1/4);
                //@ open [ft1]ref_initialized_::<T>(rt1)();
                //@ let fs1 = open_frac_borrow(k1, ref_initialized_(rs1), 1/4);
                //@ open [fs1]ref_initialized_::<T>(rs1)();
                //@ close_ref_own::<'b, T>(rt1);
                //@ close_ref_own::<'c, T>(rs1);
                //@ close_tuple_2_own::<&'b T, &'c T>(t, std_tuple_2_::<&'b T, &'c T> { 0: rt1, 1: rs1 });
                //@ assert cell_shared::<T>(k1, t, sift, ?x2);
                // If the comparator panics, the guard's drop runs with these.
                /*@
                {
                    close gap_ready::<T>(t, gap_guard, k, &tmp as *T, z, true, rt1, ft1);
                    close tail_in_loop::<T>(t, begin, n, vs, s - 1, take(s - 1, xs), x2, cons(x, ys), z, k1, rs1, fs1);
                    close tail_at(true);
                }
                @*/
                c1 = is_less/*@::<F, (&'b T, &'c T), 'static>@*/(&tmp, &*sift);
                /*@
                {
                    open tail_at(true);
                    open tail_in_loop::<T>(t, begin, n, vs, s - 1, take(s - 1, xs), x2, cons(x, ys), z, k1, rs1, fs1);
                    open gap_ready::<T>(t, gap_guard, k, &tmp as *T, z, true, rt1, ft1);
                }
                @*/
                //@ leak < <F as std::ops::FnOnce<(&'b T, &'c T)>>::Output>.own(_, _);
                //@ close [ft1]ref_initialized_::<T>(rt1)();
                //@ close_frac_borrow(ft1, ref_initialized_(rt1));
                //@ close [fs1]ref_initialized_::<T>(rs1)();
                //@ close_frac_borrow(fs1, ref_initialized_(rs1));
                //@ assert *is_less |-> ?g1;
                //@ cell_answer2::<'b, 'c, F, T>(k, k1, fi, rt1, rs1, c1, g1);
                /*@
                {
                    let d1 = cons(answer(fi, z, y, c1, g1), nil);
                    calls_append::<F, T>(f0, cs, fi, d1, g1);
                    fits_append(rel, cs, d1);
                    close exists::<list<answer<F, T>>>(append(cs, d1));
                }
                @*/
                }
            }
            //@ end_lifetime(k1);
            //@ cell_unshare::<T>(k1, t, sift);
            if !c1 {
                /*@
                {
                    assert *sift |-> ?x1;
                    insert_seg_close1(sift);
                    insert_seg_join(begin);
                    assert exists::<list<answer<F, T>>>(?cs1);
                    let q = is_Freeze(typeid(T)) && fits(rel, cs1) && order_on(rel, vs) && sorted_by(rel, us);
                    if q { insert_spot(rel, vs, us, z, take(s - 1, xs), x1, cons(x, ys)); }
                    append_assoc(take(s - 1, xs), cons(x1, nil), cons(z, cons(x, ys)));
                    close insert_hole::<T>(t, begin, n, sift + 1, append(append(take(s - 1, xs), cons(x1, nil)), cons(x, ys)), rel, z, q);
                }
                @*/
                break;
            }
        }
        // The guard's drop, here, fills the gap and ends the lending of tmp.
        //@ close gap_ready::<T>(t, gap_guard, k, &tmp as *T, z, false, src, 1);
    }
    //@ insert_finish::<T>();
    //@ open insert_seg::<T>(t, begin, n, _);
}

/// Sort `v` assuming `v[..offset]` is already sorted.
pub fn insertion_sort_shift_left<T, F: FnMut(&T, &T) -> bool>(
    v: &mut [T],
    offset: usize,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*&
    array::<T>(v as *T, v.len(), ?vs) &*& slice_ptr_valid::<T>(v as *T, v.len()) == true &*& foreach(vs, own::<T>(t)) &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
@*/
/*@
ens thread_token(t) &*&
    // A comparator can change a T with interior mutability. For a Freeze T, these are the same elements as before.
    array::<T>(v as *T, v.len(), ?vs1) &*& foreach(vs1, own::<T>(t)) &*& (!is_Freeze(typeid(T)) || perm(vs1, vs)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    // cs: the comparator's calls. If rel fits their answers and is an order on these values, and v[..offset] was sorted: all are sorted.
    exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
    (!is_Freeze(typeid(T)) || !fits(rel, cs) || !order_on(rel, vs) || !sorted_by(rel, take(offset, vs)) || sorted_by(rel, vs1));
@*/
// After a panic in the comparator, shift_panicked gives all elements of v back, each once. The empty array is there only to tell the safety
// proof that there was a panic. (`match` on the outcome of `call()` is refused with -ignore_unwind_paths.)
/*@
on_unwind_ens thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    v.len() != 0 &*& array::<T>(v as *T, 0, nil) &*& shift_rest::<T>(t, v as *T, v.len(), vs, ?m, ?us, _) &*& tail_at(?in_loop) &*&
    if in_loop {
        tail_in_loop::<T>(t, v as *T, m, us, ?s, ?xs, ?x, ?ys, ?z, ?k, ?r, ?f) &*& [1/2]lifetime_token(k) &*& [f]ref_initialized::<T>(r) &*&
        *(v as *T + s + 1) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == z)
    } else {
        tail_first::<T>(t, v as *T, m, us, ?xs, ?y, ?z, ?k, ?rx, ?ry, ?fx, ?fy) &*& [1/2]lifetime_token(k) &*&
        [fx]ref_initialized::<T>(rx) &*& [fy]ref_initialized::<T>(ry)
    };
@*/
/*@
safety_proof {
    close exists::<fix(T, T, bool)>(no_relation); // a safe caller doesn't choose a relation
    call();
    assert array::<T>(v as *T, ?n, _);
    if n != v.len() { leak type_interp::<T>(); shift_panicked::<T>(_t, v as *T, v.len()); } else { leak exists::<list<answer<F, T>>>(_); } // after a panic, or not
}
@*/
{
    //@ open exists::<fix(T, T, bool)>(rel);
    //@ produce_type_interp::<T>();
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
        let v_base = v.as_mut_ptr();
        let v_end = v_base.add(len);
        /*@
        {
            close insert_seg::<T>(t, v_base, len, vs);
            insert_seg_split(v_base, offset);
            open insert_seg::<T>(t, v_base, offset, take(offset, vs));
            close insert_seg::<T>(t, v_base, offset, take(offset, vs));
            perm_refl(vs);
            close exists::<list<answer<F, T>>>(nil);
        }
        @*/
        //@ let q0 = is_Freeze(typeid(T)) && order_on(rel, vs) && sorted_by(rel, take(offset, vs));
        let mut tail = v_base.add(offset);
        while tail != v_end {
            /*@
            inv lifetime_token(func_lft) &*& thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?fi &*& <F>.own(t, fi) &*&
                insert_seg::<T>(t, v_base, ?i, ?ds) &*& insert_seg::<T>(t, v_base + i, len - i, ?rest) &*&
                (!is_Freeze(typeid(T)) || perm(append(ds, rest), vs)) &*&
                // The calls so far.
                exists::<list<answer<F, T>>>(?ci) &*& calls::<F, T>(f0, ci, fi) == true &*& (!q0 || !fits(rel, ci) || sorted_by(rel, ds)) &*&
                tail == v_base + i &*& tail != v_end &*& 1 <= i &*& i <= len &*&
                pointer_within_limits(&done as *()) == true &*& &done as *() as usize != 0;
            @*/
            //@ open exists::<list<answer<F, T>>>(ci);
            //@ if len <= i {} else {}
            // Shows how long rest is.
            //@ open insert_seg::<T>(t, v_base + i, len - i, rest);
            //@ close insert_seg::<T>(t, v_base + i, len - i, rest);
            //@ insert_seg_split(v_base + i, 1);
            //@ insert_seg_join(v_base);
            //@ close array::<T>(v_base, 0, nil);
            //@ open insert_seg::<T>(t, v_base, i + 1, _);
            //@ append_assoc(ds, take(1, rest), drop(1, rest));
            //@ if is_Freeze(typeid(T)) {} else {}
            //@ close shift_rest::<T>(t, v_base, len, vs, i + 1, append(ds, take(1, rest)), drop(1, rest));
            // The original has no `let done =`. It names the place of the result `()`, for the loop invariant.
            // SAFETY: v_base and tail are both valid pointers to elements, and
            // v_base < tail since we checked offset != 0.
            //@ close exists::<fix(T, T, bool)>(rel);
            let done = insert_tail(v_base, tail, is_less);
            //@ open shift_rest::<T>(t, v_base, len, vs, i + 1, append(ds, take(1, rest)), drop(1, rest));
            //@ assert foreach(?ds1, own::<T>(t));
            //@ close insert_seg::<T>(t, v_base, i + 1, ds1);
            //@ open array::<T>(v_base, 0, nil);
            //@ if is_Freeze(typeid(T)) { half_step(ds, rest, ds1, vs); } else {}
            /*@
            {
                assert *is_less |-> ?g1;
                open exists::<list<answer<F, T>>>(?c1);
                calls_append::<F, T>(f0, ci, fi, c1, g1);
                fits_append(rel, ci, c1);
                take_front(ds, take(1, rest));
                if q0 { order_part(rel, ds, rest, vs); }
                close exists::<list<answer<F, T>>>(append(ci, c1));
                assert !q0 || !fits(rel, append(ci, c1)) || sorted_by(rel, ds1);
            }
            @*/

            // SAFETY: we checked that tail is not yet the one-past-end pointer.
            tail = tail.add(1);
        }
        /*@
        {
            assert insert_seg::<T>(t, v_base, ?j, ?dsj) &*& insert_seg::<T>(t, v_base + j, len - j, ?restj) &*& exists::<list<answer<F, T>>>(?cj);
            rest_empty(v_base, j, len);
            insert_seg_join(v_base);
            open insert_seg::<T>(t, v_base, len, ?rs);
            // The loop does nothing for a zero-sized T. It has one value only.
            zst_one_value(v_base, len);
            if q0 { if 0 < std::mem::size_of::<T>() {} else { one_value_order(rel, vs, rs); } }
        }
        @*/
        //@ leak type_interp::<T>();
    }
}

/*@
// One owned cell lent to the comparator for lifetime k. For a Freeze T the value v comes back unchanged; for any
// other T the comparator may have changed it.
pred cell_shared<T>(k: lifetime_t, t: thread_id_t, l: *T, v: T) =
    if is_Freeze(typeid(T)) {
        share_Freeze_end_token::<T>(k, t, l, v)
    } else {
        borrow_end_token(k, <T>.full_borrow_content(t, l))
    };

lem cell_share<T>(k: lifetime_t, t: thread_id_t, l: *T)
    nonghost_callers_only
    req type_interp::<T>() &*& [?q]lifetime_token(k) &*& *l |-> ?v &*& <T>.own(t, v);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_](<T>.share)(k, t, l) &*& cell_shared::<T>(k, t, l, v) &*& [_]cell_known::<T>(k, l, v);
{
    if is_Freeze(typeid(T)) {
        share_Freeze_begin(k, t, l);
    } else {
        close_full_borrow_content::<T>(t, l);
        borrow(k, <T>.full_borrow_content(t, l));
        share_full_borrow::<T>(k, t, l);
    }
    close cell_known::<T>(k, l, v);
    leak cell_known::<T>(k, l, v);
    close cell_shared::<T>(k, t, l, v);
}

lem cell_unshare<T>(k: lifetime_t, t: thread_id_t, l: *T)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& cell_shared::<T>(k, t, l, ?v);
    ens *l |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == v);
{
    open cell_shared::<T>(k, t, l, v);
    if is_Freeze(typeid(T)) {
        share_Freeze_end(k, t, l);
    } else {
        borrow_end(k, <T>.full_borrow_content(t, l));
        open_full_borrow_content::<T>(t, l);
    }
}

// ---- Panics in the comparator.
// VeriFast runs no ghost code after a panic, so a function's on_unwind_ens lists what is still lent at that moment. Everything that
// the call itself doesn't need is folded into one predicate before the call. The lemmas below, proved, end the loan afterwards.

// Two cells are lent to the comparator for a lifetime k of their own, through the references rx and ry. Half of k's token is in the two
// borrows opened here, and `let_lft` keeps the other half until its block ends, also by a panic.
pred cmp_lent<T>(k: lifetime_t, t: thread_id_t, lx: *T, ly: *T, vx: T, vy: T, rx: *T, ry: *T, fx: real, fy: real) =
    close_frac_borrow_token(fx, ref_initialized_::<T>(rx), 1/4, k) &*& close_frac_borrow_token(fy, ref_initialized_::<T>(ry), 1/4, k) &*&
    cell_shared::<T>(k, t, lx, vx) &*& cell_shared::<T>(k, t, ly, vy);

// After a panic: both cells are back, each with its owned value. For a Freeze T, these are the values from before the call.
lem cmp_panicked<T>(lx: *T, ly: *T)
    nonghost_callers_only
    req cmp_lent::<T>(?k, ?t, lx, ly, ?vx, ?vy, ?rx, ?ry, ?fx, ?fy) &*& [1/2]lifetime_token(k) &*& [fx]ref_initialized::<T>(rx) &*& [fy]ref_initialized::<T>(ry);
    ens *lx |-> ?wx &*& <T>.own(t, wx) &*& *ly |-> ?wy &*& <T>.own(t, wy) &*& (!is_Freeze(typeid(T)) || wx == vx && wy == vy);
{
    open cmp_lent::<T>(k, t, lx, ly, vx, vy, rx, ry, fx, fy);
    close [fx]ref_initialized_::<T>(rx)();
    close_frac_borrow(fx, ref_initialized_::<T>(rx));
    close [fy]ref_initialized_::<T>(ry)();
    close_frac_borrow(fy, ref_initialized_::<T>(ry));
    end_lifetime(k);
    cell_unshare::<T>(k, t, lx);
    cell_unshare::<T>(k, t, ly);
}

// The same for merge_up and merge_down, whose two cells stay frozen for the whole merge: only the part q of k's token has to come back.
pred merge_lent<T>(k: lifetime_t, q: real, rx: *T, ry: *T, fx: real, fy: real) =
    close_frac_borrow_token(fx, ref_initialized_::<T>(rx), q/4, k) &*& close_frac_borrow_token(fy, ref_initialized_::<T>(ry), q/4, k);

lem merge_panicked<T>(k: lifetime_t)
    nonghost_callers_only
    req merge_lent::<T>(k, ?q, ?rx, ?ry, ?fx, ?fy) &*& [q/2]lifetime_token(k) &*& [fx]ref_initialized::<T>(rx) &*& [fy]ref_initialized::<T>(ry);
    ens [q]lifetime_token(k);
{
    open merge_lent::<T>(k, q, rx, ry, fx, fy);
    close [fx]ref_initialized_::<T>(rx)();
    close_frac_borrow(fx, ref_initialized_::<T>(rx));
    close [fy]ref_initialized_::<T>(ry)();
    close_frac_borrow(fy, ref_initialized_::<T>(ry));
}

// The calls in which, as far as VeriFast's contracts say, a panic can start. Only in_is_less can really happen: `select_unpredictable` drops
// the value that is not chosen, which is a raw pointer here. (VeriFast's contract of `ptr::copy` says that it doesn't unwind.)
inductive panic_site = in_is_less | in_select;

// Marks, before such a call, which one it is.
pred panic_at(site: panic_site) = true;

// After a panic in swap_if_less: no element has moved.
lem swap_panicked<T>(t: thread_id_t, pb: *T, pa: *T, vb: T, va: T)
    nonghost_callers_only
    req panic_at(?site) &*&
        if site == in_is_less {
            cmp_lent::<T>(?k, t, pb, pa, vb, va, ?rb, ?ra, ?fb, ?fa) &*& [1/2]lifetime_token(k) &*&
            [fb]ref_initialized::<T>(rb) &*& [fa]ref_initialized::<T>(ra)
        } else {
            *pb |-> ?vb1 &*& <T>.own(t, vb1) &*& *pa |-> ?va1 &*& <T>.own(t, va1) &*& (!is_Freeze(typeid(T)) || vb1 == vb && va1 == va)
        };
    ens *pb |-> ?wb &*& <T>.own(t, wb) &*& *pa |-> ?wa &*& <T>.own(t, wa) &*& (!is_Freeze(typeid(T)) || wb == vb && wa == va);
{
    open panic_at(site);
    if site == in_is_less { cmp_panicked::<T>(pb, pa); }
}

// sort4_stable's elements p[..4] while it compares those at i and j, which hold x and y: the other two. v0..v3 were there at the start.
pred sort4_cell<T>(t: thread_id_t, p: *T, v: T, lent: bool) =
    if lent { true } else { *p |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == v) };

pred sort4_rest<T>(t: thread_id_t, p: *T, i: i32, j: i32, x: T, y: T, v0: T, v1: T, v2: T, v3: T) =
    0 <= i &*& i < 4 &*& 0 <= j &*& j < 4 &*& i != j &*&
    sort4_cell::<T>(t, p, v0, i == 0 || j == 0) &*& sort4_cell::<T>(t, p + 1, v1, i == 1 || j == 1) &*&
    sort4_cell::<T>(t, p + 2, v2, i == 2 || j == 2) &*& sort4_cell::<T>(t, p + 3, v3, i == 3 || j == 3) &*&
    (!is_Freeze(typeid(T)) || x == nth(i, list4(v0, v1, v2, v3)) && y == nth(j, list4(v0, v1, v2, v3)));

// Before and after a comparison of the elements at i and j.
lem sort4_put<T>(t: thread_id_t, p: *T, i: i32, j: i32, x: T, y: T, v0: T, v1: T, v2: T, v3: T)
    req 0 <= i &*& i < 4 &*& 0 <= j &*& j < 4 &*& i != j &*&
        if i == 0 || j == 0 { true } else { *p |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == v0) } &*&
        if i == 1 || j == 1 { true } else { *(p + 1) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == v1) } &*&
        if i == 2 || j == 2 { true } else { *(p + 2) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == v2) } &*&
        if i == 3 || j == 3 { true } else { *(p + 3) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == v3) } &*&
        (!is_Freeze(typeid(T)) || x == nth(i, list4(v0, v1, v2, v3)) && y == nth(j, list4(v0, v1, v2, v3)));
    ens sort4_rest::<T>(t, p, i, j, x, y, v0, v1, v2, v3) &*& panic_at(in_is_less);
{
    close sort4_cell::<T>(t, p, v0, i == 0 || j == 0);
    close sort4_cell::<T>(t, p + 1, v1, i == 1 || j == 1);
    close sort4_cell::<T>(t, p + 2, v2, i == 2 || j == 2);
    close sort4_cell::<T>(t, p + 3, v3, i == 3 || j == 3);
    close sort4_rest::<T>(t, p, i, j, x, y, v0, v1, v2, v3);
    close panic_at(in_is_less);
}

lem sort4_take<T>(t: thread_id_t, p: *T)
    req sort4_rest::<T>(t, p, ?i, ?j, ?x, ?y, ?v0, ?v1, ?v2, ?v3) &*& panic_at(in_is_less);
    ens if i == 0 || j == 0 { true } else { *p |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == v0) } &*&
        if i == 1 || j == 1 { true } else { *(p + 1) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == v1) } &*&
        if i == 2 || j == 2 { true } else { *(p + 2) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == v2) } &*&
        if i == 3 || j == 3 { true } else { *(p + 3) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == v3) };
{
    open panic_at(in_is_less);
    open sort4_rest::<T>(t, p, i, j, x, y, v0, v1, v2, v3);
    open sort4_cell::<T>(t, p, v0, i == 0 || j == 0);
    open sort4_cell::<T>(t, p + 1, v1, i == 1 || j == 1);
    open sort4_cell::<T>(t, p + 2, v2, i == 2 || j == 2);
    open sort4_cell::<T>(t, p + 3, v3, i == 3 || j == 3);
}

// Before and after some calls of select_unpredictable, with all four elements in place.
lem sort4_all_put<T>(t: thread_id_t, p: *T, v0: T, v1: T, v2: T, v3: T)
    req *p |-> ?w0 &*& <T>.own(t, w0) &*& *(p + 1) |-> ?w1 &*& <T>.own(t, w1) &*&
        *(p + 2) |-> ?w2 &*& <T>.own(t, w2) &*& *(p + 3) |-> ?w3 &*& <T>.own(t, w3) &*&
        (!is_Freeze(typeid(T)) || w0 == v0 && w1 == v1 && w2 == v2 && w3 == v3);
    ens sort4_cell::<T>(t, p, v0, false) &*& sort4_cell::<T>(t, p + 1, v1, false) &*&
        sort4_cell::<T>(t, p + 2, v2, false) &*& sort4_cell::<T>(t, p + 3, v3, false) &*& panic_at(in_select) &*& raw_ptr_own::<T>()(t, p);
{
    close raw_ptr_own::<T>()(t, p);
    close sort4_cell::<T>(t, p, v0, false);
    close sort4_cell::<T>(t, p + 1, v1, false);
    close sort4_cell::<T>(t, p + 2, v2, false);
    close sort4_cell::<T>(t, p + 3, v3, false);
    close panic_at(in_select);
}

lem sort4_all_take<T>(t: thread_id_t, p: *T)
    req sort4_cell::<T>(t, p, ?v0, false) &*& sort4_cell::<T>(t, p + 1, ?v1, false) &*&
        sort4_cell::<T>(t, p + 2, ?v2, false) &*& sort4_cell::<T>(t, p + 3, ?v3, false) &*& panic_at(in_select);
    ens *p |-> ?w0 &*& <T>.own(t, w0) &*& *(p + 1) |-> ?w1 &*& <T>.own(t, w1) &*&
        *(p + 2) |-> ?w2 &*& <T>.own(t, w2) &*& *(p + 3) |-> ?w3 &*& <T>.own(t, w3) &*&
        (!is_Freeze(typeid(T)) || w0 == v0 && w1 == v1 && w2 == v2 && w3 == v3);
{
    open panic_at(in_select);
    open sort4_cell::<T>(t, p, v0, false);
    open sort4_cell::<T>(t, p + 1, v1, false);
    open sort4_cell::<T>(t, p + 2, v2, false);
    open sort4_cell::<T>(t, p + 3, v3, false);
}

// After a panic in sort4_stable: the four elements are in their own places, each once and owned. They are the same if T is Freeze.
lem sort4_panicked<T>(t: thread_id_t, p: *T, v0: T, v1: T, v2: T, v3: T)
    nonghost_callers_only
    req panic_at(?site) &*&
        if site == in_is_less {
            sort4_rest::<T>(t, p, ?i, ?j, ?x, ?y, v0, v1, v2, v3) &*&
            cmp_lent::<T>(?k, t, p + i, p + j, x, y, ?rx, ?ry, ?fx, ?fy) &*& [1/2]lifetime_token(k) &*&
            [fx]ref_initialized::<T>(rx) &*& [fy]ref_initialized::<T>(ry)
        } else {
            sort4_cell::<T>(t, p, v0, false) &*& sort4_cell::<T>(t, p + 1, v1, false) &*&
            sort4_cell::<T>(t, p + 2, v2, false) &*& sort4_cell::<T>(t, p + 3, v3, false)
        };
    ens *p |-> ?w0 &*& *(p + 1) |-> ?w1 &*& *(p + 2) |-> ?w2 &*& *(p + 3) |-> ?w3 &*&
        <T>.own(t, w0) &*& <T>.own(t, w1) &*& <T>.own(t, w2) &*& <T>.own(t, w3) &*&
        (!is_Freeze(typeid(T)) || w0 == v0 && w1 == v1 && w2 == v2 && w3 == v3);
{
    open panic_at(site);
    if site == in_is_less {
        open sort4_rest::<T>(t, p, ?i, ?j, ?x, ?y, v0, v1, v2, v3);
        if i < 1 {} else if i < 2 {} else if i < 3 {} else {}
        if j < 1 {} else if j < 2 {} else if j < 3 {} else {}
        cmp_panicked::<T>(p + i, p + j);
        open sort4_cell::<T>(t, p, v0, i == 0 || j == 0);
        open sort4_cell::<T>(t, p + 1, v1, i == 1 || j == 1);
        open sort4_cell::<T>(t, p + 2, v2, i == 2 || j == 2);
        open sort4_cell::<T>(t, p + 3, v3, i == 3 || j == 3);    } else {
        open sort4_cell::<T>(t, p, v0, false);
        open sort4_cell::<T>(t, p + 1, v1, false);
        open sort4_cell::<T>(t, p + 2, v2, false);
        open sort4_cell::<T>(t, p + 3, v3, false);
    }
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
req thread_token(?t) &*& type_interp::<T>() &*&
    pointer_within_limits(v_base + 1) == true &*& pointer_within_limits(v_base + 2) == true &*&
    pointer_within_limits(v_base + 3) == true &*&
    *v_base |-> ?v0 &*& *(v_base + 1) |-> ?v1 &*& *(v_base + 2) |-> ?v2 &*& *(v_base + 3) |-> ?v3 &*&
    <T>.own(t, v0) &*& <T>.own(t, v1) &*& <T>.own(t, v2) &*& <T>.own(t, v3) &*&
    dst[..4] |-> _ &*&
    *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
@*/
/*@
ens thread_token(t) &*& type_interp::<T>() &*&
    *v_base |-> ?w0 &*& *(v_base + 1) |-> ?w1 &*& *(v_base + 2) |-> ?w2 &*& *(v_base + 3) |-> ?w3 &*&
    // A comparator can change a T with interior mutability through the references it is given, so `dst` is a
    // permutation of what the sources hold at the end. For a Freeze T that is what they held at the start.
    (!is_Freeze(typeid(T)) || w0 == v0 && w1 == v1 && w2 == v2 && w3 == v3) &*&
    dst[..4] |-> ?ds &*& perm(ds, list4(w0, w1, w2, w3)) == true &*&
    <T>.own(t, nth(0, ds)) &*& <T>.own(t, nth(1, ds)) &*& <T>.own(t, nth(2, ds)) &*& <T>.own(t, nth(3, ds)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    // cs: the comparator's calls. If rel fits their answers and is an order on these four values: dst is sorted.
    exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
    (!is_Freeze(typeid(T)) || !fits(rel, cs) || !order_on(rel, list4(v0, v1, v2, v3)) || sorted_by(rel, ds));
@*/
// If the comparator panics, nothing has been written to dst, and sort4_panicked gives the four elements back in their own places. The same
// for `select_unpredictable`, whose contract doesn't rule out a panic (see panic_site).
/*@
on_unwind_ens thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*& dst[..4] |-> _ &*& panic_at(?site) &*&
    if site == in_is_less {
        sort4_rest::<T>(t, v_base, ?i, ?j, ?x, ?y, v0, v1, v2, v3) &*&
        cmp_lent::<T>(?k, t, v_base + i, v_base + j, x, y, ?rx, ?ry, ?fx, ?fy) &*& [1/2]lifetime_token(k) &*&
        [fx]ref_initialized::<T>(rx) &*& [fy]ref_initialized::<T>(ry)
    } else {
        // (The ownership of a raw pointer, which is nothing: the argument of the outer of two nested calls.)
        site == in_select &*& [?fp]raw_ptr_own::<T>()(t, _) &*&
        sort4_cell::<T>(t, v_base, v0, false) &*& sort4_cell::<T>(t, v_base + 1, v1, false) &*&
        sort4_cell::<T>(t, v_base + 2, v2, false) &*& sort4_cell::<T>(t, v_base + 3, v3, false)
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
        // Stably create two pairs a <= b and c <= d.
        //@ open exists::<fix(T, T, bool)>(rel);
        //@ if is_Freeze(typeid(T)) {} else {}
        //@ let k1 = begin_lifetime();
        //@ cell_share::<T>(k1, t, v_base + 1);
        //@ cell_share::<T>(k1, t, v_base);
        let c1;
        {
            //@ let_lft 'a = k1;
            //@ let rx1 = precreate_ref(v_base + 1);
            //@ cell_ref::<T>(k1, t, rx1);
            //@ let ry1 = precreate_ref(v_base);
            //@ cell_ref::<T>(k1, t, ry1);
            //@ let fx1 = open_frac_borrow(k1, ref_initialized_(rx1), 1/4);
            //@ open [fx1]ref_initialized_::<T>(rx1)();
            //@ let fy1 = open_frac_borrow(k1, ref_initialized_(ry1), 1/4);
            //@ open [fy1]ref_initialized_::<T>(ry1)();
            //@ close_ref_own::<'a, T>(rx1);
            //@ close_ref_own::<'a, T>(ry1);
            //@ close_tuple_2_own::<&'a T, &'a T>(t, std_tuple_2_::<&'a T, &'a T> { 0: rx1, 1: ry1 });
            //@ close cmp_lent::<T>(k1, t, v_base + 1, v_base + 0, v1, v0, rx1, ry1, fx1, fy1);
            //@ sort4_put::<T>(t, v_base, 1, 0, v1, v0, v0, v1, v2, v3);
            c1 = is_less/*@::<F, (&'a T, &'a T), 'static>@*/(&*v_base.add(1), &*v_base);
            //@ sort4_take::<T>(t, v_base);
            //@ open cmp_lent::<T>(k1, t, v_base + 1, v_base + 0, v1, v0, rx1, ry1, fx1, fy1);
            //@ leak < <F as std::ops::FnOnce<(&'a T, &'a T)>>::Output>.own(_, _);
            //@ close [fx1]ref_initialized_::<T>(rx1)();
            //@ close_frac_borrow(fx1, ref_initialized_(rx1));
            //@ close [fy1]ref_initialized_::<T>(ry1)();
            //@ close_frac_borrow(fy1, ref_initialized_(ry1));
            //@ assert *is_less |-> ?g1;
            //@ cell_answer::<'a, F, T>(k1, f0, rx1, ry1, c1, g1);
        }
        //@ end_lifetime(k1);
        //@ cell_unshare::<T>(k1, t, v_base + 1);
        //@ cell_unshare::<T>(k1, t, v_base);
        //@ let k2 = begin_lifetime();
        //@ cell_share::<T>(k2, t, v_base + 3);
        //@ cell_share::<T>(k2, t, v_base + 2);
        let c2;
        {
            //@ let_lft 'a2 = k2;
            //@ let rx2 = precreate_ref(v_base + 3);
            //@ cell_ref::<T>(k2, t, rx2);
            //@ let ry2 = precreate_ref(v_base + 2);
            //@ cell_ref::<T>(k2, t, ry2);
            //@ let fx2 = open_frac_borrow(k2, ref_initialized_(rx2), 1/4);
            //@ open [fx2]ref_initialized_::<T>(rx2)();
            //@ let fy2 = open_frac_borrow(k2, ref_initialized_(ry2), 1/4);
            //@ open [fy2]ref_initialized_::<T>(ry2)();
            //@ close_ref_own::<'a2, T>(rx2);
            //@ close_ref_own::<'a2, T>(ry2);
            //@ close_tuple_2_own::<&'a2 T, &'a2 T>(t, std_tuple_2_::<&'a2 T, &'a2 T> { 0: rx2, 1: ry2 });
            //@ assert cell_shared::<T>(k2, t, v_base + 3, ?x2) &*& cell_shared::<T>(k2, t, v_base + 2, ?y2);
            //@ close cmp_lent::<T>(k2, t, v_base + 3, v_base + 2, x2, y2, rx2, ry2, fx2, fy2);
            //@ sort4_put::<T>(t, v_base, 3, 2, x2, y2, v0, v1, v2, v3);
            c2 = is_less/*@::<F, (&'a2 T, &'a2 T), 'static>@*/(&*v_base.add(3), &*v_base.add(2));
            //@ sort4_take::<T>(t, v_base);
            //@ open cmp_lent::<T>(k2, t, v_base + 3, v_base + 2, x2, y2, rx2, ry2, fx2, fy2);
            //@ leak < <F as std::ops::FnOnce<(&'a2 T, &'a2 T)>>::Output>.own(_, _);
            //@ close [fx2]ref_initialized_::<T>(rx2)();
            //@ close_frac_borrow(fx2, ref_initialized_(rx2));
            //@ close [fy2]ref_initialized_::<T>(ry2)();
            //@ close_frac_borrow(fy2, ref_initialized_(ry2));
            //@ assert *is_less |-> ?g2;
            //@ cell_answer::<'a2, F, T>(k2, g1, rx2, ry2, c2, g2);
        }
        //@ end_lifetime(k2);
        //@ cell_unshare::<T>(k2, t, v_base + 3);
        //@ cell_unshare::<T>(k2, t, v_base + 2);
        //@ if c1 {} else {}
        //@ if c2 {} else {}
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
        //@ let k3 = begin_lifetime();
        //@ cell_share::<T>(k3, t, c);
        //@ cell_share::<T>(k3, t, a);
        let c3;
        {
            //@ let_lft 'a3 = k3;
            //@ let rx3 = precreate_ref(c);
            //@ cell_ref::<T>(k3, t, rx3);
            //@ let ry3 = precreate_ref(a);
            //@ cell_ref::<T>(k3, t, ry3);
            //@ let fx3 = open_frac_borrow(k3, ref_initialized_(rx3), 1/4);
            //@ open [fx3]ref_initialized_::<T>(rx3)();
            //@ let fy3 = open_frac_borrow(k3, ref_initialized_(ry3), 1/4);
            //@ open [fy3]ref_initialized_::<T>(ry3)();
            //@ close_ref_own::<'a3, T>(rx3);
            //@ close_ref_own::<'a3, T>(ry3);
            //@ close_tuple_2_own::<&'a3 T, &'a3 T>(t, std_tuple_2_::<&'a3 T, &'a3 T> { 0: rx3, 1: ry3 });
            //@ let ic = if c2 { 3 } else { 2 };
            //@ let ia = if c1 { 1 } else { 0 };
            //@ assert cell_shared::<T>(k3, t, c, ?x3) &*& cell_shared::<T>(k3, t, a, ?y3);
            //@ close cmp_lent::<T>(k3, t, v_base + ic, v_base + ia, x3, y3, rx3, ry3, fx3, fy3);
            //@ sort4_put::<T>(t, v_base, ic, ia, x3, y3, v0, v1, v2, v3);
            c3 = is_less/*@::<F, (&'a3 T, &'a3 T), 'static>@*/(&*c, &*a);
            //@ sort4_take::<T>(t, v_base);
            //@ open cmp_lent::<T>(k3, t, v_base + ic, v_base + ia, x3, y3, rx3, ry3, fx3, fy3);
            //@ leak < <F as std::ops::FnOnce<(&'a3 T, &'a3 T)>>::Output>.own(_, _);
            //@ close [fx3]ref_initialized_::<T>(rx3)();
            //@ close_frac_borrow(fx3, ref_initialized_(rx3));
            //@ close [fy3]ref_initialized_::<T>(ry3)();
            //@ close_frac_borrow(fy3, ref_initialized_(ry3));
            //@ assert *is_less |-> ?g3;
            //@ cell_answer::<'a3, F, T>(k3, g2, rx3, ry3, c3, g3);
        }
        //@ end_lifetime(k3);
        //@ cell_unshare::<T>(k3, t, c);
        //@ cell_unshare::<T>(k3, t, a);
        //@ let k4 = begin_lifetime();
        //@ cell_share::<T>(k4, t, d);
        //@ cell_share::<T>(k4, t, b);
        let c4;
        {
            //@ let_lft 'a4 = k4;
            //@ let rx4 = precreate_ref(d);
            //@ cell_ref::<T>(k4, t, rx4);
            //@ let ry4 = precreate_ref(b);
            //@ cell_ref::<T>(k4, t, ry4);
            //@ let fx4 = open_frac_borrow(k4, ref_initialized_(rx4), 1/4);
            //@ open [fx4]ref_initialized_::<T>(rx4)();
            //@ let fy4 = open_frac_borrow(k4, ref_initialized_(ry4), 1/4);
            //@ open [fy4]ref_initialized_::<T>(ry4)();
            //@ close_ref_own::<'a4, T>(rx4);
            //@ close_ref_own::<'a4, T>(ry4);
            //@ close_tuple_2_own::<&'a4 T, &'a4 T>(t, std_tuple_2_::<&'a4 T, &'a4 T> { 0: rx4, 1: ry4 });
            //@ let id = if c2 { 2 } else { 3 };
            //@ let ib = if c1 { 0 } else { 1 };
            //@ assert cell_shared::<T>(k4, t, d, ?x4) &*& cell_shared::<T>(k4, t, b, ?y4);
            //@ close cmp_lent::<T>(k4, t, v_base + id, v_base + ib, x4, y4, rx4, ry4, fx4, fy4);
            //@ sort4_put::<T>(t, v_base, id, ib, x4, y4, v0, v1, v2, v3);
            c4 = is_less/*@::<F, (&'a4 T, &'a4 T), 'static>@*/(&*d, &*b);
            //@ sort4_take::<T>(t, v_base);
            //@ open cmp_lent::<T>(k4, t, v_base + id, v_base + ib, x4, y4, rx4, ry4, fx4, fy4);
            //@ leak < <F as std::ops::FnOnce<(&'a4 T, &'a4 T)>>::Output>.own(_, _);
            //@ close [fx4]ref_initialized_::<T>(rx4)();
            //@ close_frac_borrow(fx4, ref_initialized_(rx4));
            //@ close [fy4]ref_initialized_::<T>(ry4)();
            //@ close_frac_borrow(fy4, ref_initialized_(ry4));
            //@ assert *is_less |-> ?g4;
            //@ cell_answer::<'a4, F, T>(k4, g3, rx4, ry4, c4, g4);
        }
        //@ end_lifetime(k4);
        //@ cell_unshare::<T>(k4, t, d);
        //@ cell_unshare::<T>(k4, t, b);
        //@ if c3 {} else {}
        //@ if c4 {} else {}
        /*@
        {
            sort4_all_put::<T>(t, v_base, v0, v1, v2, v3);
            close raw_ptr_own::<T>()(t, c);
            close raw_ptr_own::<T>()(t, a);
        }
        @*/
        let min = hint::select_unpredictable(c3, c, a);
        /*@
        {
            open raw_ptr_own::<T>()(t, min);
            close raw_ptr_own::<T>()(t, b);
            close raw_ptr_own::<T>()(t, d);
        }
        @*/
        let max = hint::select_unpredictable(c4, b, d);
        /*@
        {
            open raw_ptr_own::<T>()(t, max);
            open raw_ptr_own::<T>()(t, v_base);
            close raw_ptr_own::<T>()(t, c);
            close raw_ptr_own::<T>()(t, b);
            // Twice, because the outer call takes one: so a part of it is left over after a panic in either call, as the contract says.
            close [2]raw_ptr_own::<T>()(t, a);
        }
        @*/
        let unknown_left = hint::select_unpredictable(c3, a, hint::select_unpredictable(c4, c, b));
        /*@
        {
            open raw_ptr_own::<T>()(t, unknown_left);
            open raw_ptr_own::<T>()(t, a);
            close raw_ptr_own::<T>()(t, b);
            close raw_ptr_own::<T>()(t, c);
            close [2]raw_ptr_own::<T>()(t, d);
        }
        @*/
        let unknown_right = hint::select_unpredictable(c4, d, hint::select_unpredictable(c3, b, c));
        //@ open raw_ptr_own::<T>()(t, unknown_right);
        //@ open raw_ptr_own::<T>()(t, d);
        //@ sort4_all_take::<T>(t, v_base);

        // Sort the last two unknown elements.
        //@ let k5 = begin_lifetime();
        //@ cell_share::<T>(k5, t, unknown_right);
        //@ cell_share::<T>(k5, t, unknown_left);
        let c5;
        {
            //@ let_lft 'a5 = k5;
            //@ let rx5 = precreate_ref(unknown_right);
            //@ cell_ref::<T>(k5, t, rx5);
            //@ let ry5 = precreate_ref(unknown_left);
            //@ cell_ref::<T>(k5, t, ry5);
            //@ let fx5 = open_frac_borrow(k5, ref_initialized_(rx5), 1/4);
            //@ open [fx5]ref_initialized_::<T>(rx5)();
            //@ let fy5 = open_frac_borrow(k5, ref_initialized_(ry5), 1/4);
            //@ open [fy5]ref_initialized_::<T>(ry5)();
            //@ close_ref_own::<'a5, T>(rx5);
            //@ close_ref_own::<'a5, T>(ry5);
            //@ close_tuple_2_own::<&'a5 T, &'a5 T>(t, std_tuple_2_::<&'a5 T, &'a5 T> { 0: rx5, 1: ry5 });
            //@ let ir = if c4 { if c2 { 2 } else { 3 } } else { if c3 { if c1 { 0 } else { 1 } } else { if c2 { 3 } else { 2 } } };
            //@ let il = if c3 { if c1 { 1 } else { 0 } } else { if c4 { if c2 { 3 } else { 2 } } else { if c1 { 0 } else { 1 } } };
            //@ assert cell_shared::<T>(k5, t, unknown_right, ?x5) &*& cell_shared::<T>(k5, t, unknown_left, ?y5);
            //@ close cmp_lent::<T>(k5, t, v_base + ir, v_base + il, x5, y5, rx5, ry5, fx5, fy5);
            //@ sort4_put::<T>(t, v_base, ir, il, x5, y5, v0, v1, v2, v3);
            c5 = is_less/*@::<F, (&'a5 T, &'a5 T), 'static>@*/(&*unknown_right, &*unknown_left);
            //@ sort4_take::<T>(t, v_base);
            //@ open cmp_lent::<T>(k5, t, v_base + ir, v_base + il, x5, y5, rx5, ry5, fx5, fy5);
            //@ leak < <F as std::ops::FnOnce<(&'a5 T, &'a5 T)>>::Output>.own(_, _);
            //@ close [fx5]ref_initialized_::<T>(rx5)();
            //@ close_frac_borrow(fx5, ref_initialized_(rx5));
            //@ close [fy5]ref_initialized_::<T>(ry5)();
            //@ close_frac_borrow(fy5, ref_initialized_(ry5));
            //@ assert *is_less |-> ?g5;
            //@ cell_answer::<'a5, F, T>(k5, g4, rx5, ry5, c5, g5);
        }
        //@ end_lifetime(k5);
        //@ cell_unshare::<T>(k5, t, unknown_right);
        //@ cell_unshare::<T>(k5, t, unknown_left);
        //@ if c5 {} else {}
        /*@
        {
            sort4_all_put::<T>(t, v_base, v0, v1, v2, v3);
            close raw_ptr_own::<T>()(t, unknown_right);
            close raw_ptr_own::<T>()(t, unknown_left);
        }
        @*/
        let lo = hint::select_unpredictable(c5, unknown_right, unknown_left);
        /*@
        {
            open raw_ptr_own::<T>()(t, lo);
            close raw_ptr_own::<T>()(t, unknown_left);
            close raw_ptr_own::<T>()(t, unknown_right);
        }
        @*/
        let hi = hint::select_unpredictable(c5, unknown_left, unknown_right);
        //@ open raw_ptr_own::<T>()(t, hi);
        //@ open raw_ptr_own::<T>()(t, v_base);
        //@ sort4_all_take::<T>(t, v_base);

        /*@
        {
            array__split(dst, 1);
            points_to_limits::<T>(min);
            close array::<T>(min + 1, 0, nil);
        }
        @*/
        ptr::copy_nonoverlapping(min, dst, 1);
        /*@
        {
            open array::<T>(min, 1, _);
            open array::<T>(min + 1, 0, _);
            array__split(dst + 1, 1);
            points_to_limits::<T>(lo);
            close array::<T>(lo + 1, 0, nil);
        }
        @*/
        ptr::copy_nonoverlapping(lo, dst.add(1), 1);
        /*@
        {
            open array::<T>(lo, 1, _);
            open array::<T>(lo + 1, 0, _);
            array__split(dst + 2, 1);
            points_to_limits::<T>(hi);
            close array::<T>(hi + 1, 0, nil);
        }
        @*/
        ptr::copy_nonoverlapping(hi, dst.add(2), 1);
        /*@
        {
            open array::<T>(hi, 1, _);
            open array::<T>(hi + 1, 0, _);
            points_to_limits::<T>(max);
            close array::<T>(max + 1, 0, nil);
        }
        @*/
        ptr::copy_nonoverlapping(max, dst.add(3), 1);
        /*@
        {
            open array::<T>(max, 1, _);
            open array::<T>(max + 1, 0, _);
            array_join(dst + 2);
            array_join(dst + 1);
            array_join(dst);
            assert *v_base |-> ?w0 &*& *(v_base + 1) |-> ?w1 &*& *(v_base + 2) |-> ?w2 &*& *(v_base + 3) |-> ?w3;
            sort4_out_perm(c1, c2, c3, c4, c5, w0, w1, w2, w3);
            let cs = sort4_calls(f0, g1, g2, g3, g4, g5, c1, c2, c3, c4, c5, v0, v1, v2, v3);
            assert calls::<F, T>(f0, cs, g5) == true;
            if is_Freeze(typeid(T)) && fits(rel, cs) && order_on(rel, list4(v0, v1, v2, v3)) {
                sort4_out_sorted(rel, c1, c2, c3, c4, c5, v0, v1, v2, v3);
            }
            close exists::<list<answer<F, T>>>(cs);
        }
        @*/
    }
}

/// SAFETY: The caller MUST guarantee that `v_base` is valid for 8 reads and
/// writes, `scratch_base` and `dst` MUST be valid for 8 writes. The result will
/// be stored in `dst[0..8]`.
/*@
// Four owned cells p[..4] as sort4_stable takes them: each cell, its ownership, and the limits of p + 1..3.
lem cells4_open<T>(t: thread_id_t, p: *T)
    req p[..4] |-> ?xs &*& foreach(xs, own::<T>(t));
    ens *p |-> nth(0, xs) &*& *(p + 1) |-> nth(1, xs) &*& *(p + 2) |-> nth(2, xs) &*& *(p + 3) |-> nth(3, xs) &*&
        <T>.own(t, nth(0, xs)) &*& <T>.own(t, nth(1, xs)) &*& <T>.own(t, nth(2, xs)) &*& <T>.own(t, nth(3, xs)) &*&
        pointer_within_limits(p) == true &*& pointer_within_limits(p + 1) == true &*&
        pointer_within_limits(p + 2) == true &*& pointer_within_limits(p + 3) == true &*&
        pointer_within_limits(p + 4) == true;
{
    open array::<T>(p, 4, xs);
    open array::<T>(p + 1, 3, _);
    open array::<T>(p + 1 + 1, 2, _);
    open array::<T>(p + 1 + 1 + 1, 1, _);
    open array::<T>(p + 1 + 1 + 1 + 1, 0, _);
    open foreach(xs, own::<T>(t));
    open foreach(tail(xs), own::<T>(t));
    open foreach(tail(tail(xs)), own::<T>(t));
    open foreach(tail(tail(tail(xs))), own::<T>(t));
    open foreach(tail(tail(tail(tail(xs)))), own::<T>(t));
    open own::<T>(t)(nth(0, xs));
    open own::<T>(t)(nth(1, xs));
    open own::<T>(t)(nth(2, xs));
    open own::<T>(t)(nth(3, xs));
}

// The four cells back into an array.
lem cells4_close<T>(p: *T)
    req *p |-> ?w0 &*& *(p + 1) |-> ?w1 &*& *(p + 2) |-> ?w2 &*& *(p + 3) |-> ?w3 &*&
        pointer_within_limits(p) == true &*& pointer_within_limits(p + 1) == true &*&
        pointer_within_limits(p + 2) == true &*& pointer_within_limits(p + 3) == true &*&
        pointer_within_limits(p + 4) == true;
    ens p[..4] |-> list4(w0, w1, w2, w3);
{
    close array::<T>(p + 4, 0, nil);
    close array::<T>(p + 3, 1, _);
    close array::<T>(p + 2, 2, _);
    close array::<T>(p + 1, 3, _);
    close array::<T>(p, 4, _);
}

lem list4_nth<t>(xs: list<t>)
    req length(xs) == 4;
    ens list4(nth(0, xs), nth(1, xs), nth(2, xs), nth(3, xs)) == xs;
{
    match xs {
        nil => {}
        cons(a, r1) => {
            match r1 {
                nil => {}
                cons(b, r2) => {
                    match r2 {
                        nil => {}
                        cons(c, r3) => {
                            match r3 {
                                nil => {}
                                cons(d, r4) => { match r4 { nil => {} cons(e, r5) => {} } }
                            }
                        }
                    }
                }
            }
        }
    }
}

// sort4_stable's four owned results as one foreach.
lem own4_foreach<T>(t: thread_id_t, ds: list<T>)
    req length(ds) == 4 &*&
        <T>.own(t, nth(0, ds)) &*& <T>.own(t, nth(1, ds)) &*& <T>.own(t, nth(2, ds)) &*& <T>.own(t, nth(3, ds));
    ens foreach(ds, own::<T>(t));
{
    match ds {
        nil => {}
        cons(a, r1) => {
            match r1 {
                nil => {}
                cons(b, r2) => {
                    match r2 {
                        nil => {}
                        cons(c, r3) => {
                            match r3 {
                                nil => {}
                                cons(d, r4) => {
                                    match r4 { nil => {} cons(e, r5) => {} }
                                    close own::<T>(t)(a);
                                    close own::<T>(t)(b);
                                    close own::<T>(t)(c);
                                    close own::<T>(t)(d);
                                    close foreach(nil, own::<T>(t));
                                    close foreach(cons(d, nil), own::<T>(t));
                                    close foreach(cons(c, cons(d, nil)), own::<T>(t));
                                    close foreach(cons(b, cons(c, cons(d, nil))), own::<T>(t));
                                    close foreach(ds, own::<T>(t));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
@*/

unsafe fn sort8_stable<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v_base: *mut T,
    dst: *mut T,
    scratch_base: *mut T,
    is_less: &mut F,
)
/*@
req thread_token(?t) &*& t == currentThread &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*&
    v_base[..8] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    scratch_base[..8] |-> _ &*& scratch_base as usize != 0 &*& scratch_base as usize % std::mem::align_of::<T>() == 0 &*&
    dst[..8] |-> _ &*& *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
@*/
/*@
// v is unchanged, and the eight elements' ownership ends in dst, which holds a permutation of v.
ens thread_token(t) &*& type_interp::<T>() &*&
    v_base[..8] |-> vs &*& scratch_base[..8] |-> ?ss &*&
    dst[..8] |-> ?ds &*& perm(ds, vs) == true &*& foreach(ds, own::<T>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    // cs: the comparator's calls. If rel fits their answers and is an order on these values: dst is sorted.
    exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
    (!fits(rel, cs) || !order_on(rel, vs) || sorted_by(rel, ds));
@*/
{
    /*@
    {
        open exists::<fix(T, T, bool)>(rel);
        array_split(v_base, 4);
        foreach_split(vs, own::<T>(t), 4);
        one_value4(v_base);
        cells4_open(t, v_base);
        array__split(scratch_base, 4);
    }
    @*/
    // SAFETY: these pointers are all in-bounds by the precondition of our function.
    unsafe {
        //@ close exists::<fix(T, T, bool)>(rel);
        sort4_stable(v_base, scratch_base, is_less);
        //@ open exists::<list<answer<F, T>>>(?cs1);
        //@ assert *is_less |-> ?g1;
        //@ assert scratch_base[..4] |-> ?ds1;
        //@ own4_foreach(t, ds1);
        //@ one_value4(v_base + 4);
        //@ cells4_open(t, v_base + 4);
        //@ close exists::<fix(T, T, bool)>(rel);
        sort4_stable(v_base.add(4), scratch_base.add(4), is_less);
        //@ open exists::<list<answer<F, T>>>(?cs2);
        //@ assert *is_less |-> ?g2;
        //@ assert (scratch_base + 4)[..4] |-> ?ds2;
        //@ own4_foreach(t, ds2);
    }
    /*@
    {
        cells4_close(v_base);
        cells4_close(v_base + 4);
        list4_nth(take(4, vs));
        list4_nth(drop(4, vs));
        array_join(v_base);
        append_take_drop_n(vs, 4);
        array_join(scratch_base);
        foreach_append(ds1, ds2);
        perm_append(ds1, take(4, vs), ds2, drop(4, vs));
    }
    @*/

    // SAFETY: scratch_base[0..8] is now initialized, allowing us to merge back
    // into dst.
    unsafe {
        //@ let sv = append(ds1, ds2);
        // The elements are lent for k, a new lifetime cut off at the end of this function (func_lft). So T outlives k.
        //@ let k0 = begin_lifetime();
        //@ let k = lifetime_intersection(k0, func_lft);
        //@ lifetime_intersection_symm(k0, func_lft);
        //@ lifetime_inclusion_trans(k, func_lft, lft_of_type::<T>());
        //@ close_lifetime_intersection_token(1/2, k0, func_lft);
        //@ let sp = merge_lend(k, t, scratch_base, 8, sv);
        //@ let g = open_frac_borrow(k, sref_init::<T>(sp, 8), 1/4);
        //@ open [g]sref_init::<T>(sp, 8)();
        //@ close exists::<fix(T, T, bool)>(rel);
        bidirectional_merge(slice::from_raw_parts(scratch_base, 8), dst, is_less);
        //@ open exists::<list<answer<F, T>>>(?cs3);
        //@ close [g]sref_init::<T>(sp, 8)();
        //@ close_frac_borrow(g, sref_init::<T>(sp, 8));
        //@ open_lifetime_intersection_token(1/2, k0, func_lft);
        //@ end_lifetime(k0);
        //@ close_lifetime_intersection_dead_token(k0, func_lft);
        //@ merge_return(k, t, scratch_base, dst, sv);
        //@ assert dst[..8] |-> ?ds;
        //@ perm_trans(ds, append(ds1, ds2), vs);
        /*@
        {
            // The calls of the two sorts and the merge, and the order.
            assert *is_less |-> ?g3;
            calls_append::<F, T>(g1, cs2, g2, cs3, g3);
            calls_append::<F, T>(f0, cs1, g1, append(cs2, cs3), g3);
            fits_append(rel, cs2, cs3);
            fits_append(rel, cs1, append(cs2, cs3));
            let cs = append(cs1, append(cs2, cs3));
            if fits(rel, cs) && order_on(rel, vs) {
                all_in_take(4, vs);
                order_sub_list(rel, take(4, vs), vs);
                all_in_drop(4, vs);
                order_sub_list(rel, drop(4, vs), vs);
                if 0 < std::mem::size_of::<T>() {
                    all_in_self(sv);
                    all_in_perm(sv, sv, vs);
                    order_sub_list(rel, sv, vs);
                    take_front(ds1, ds2);
                    drop_append(4, ds1, ds2);
                } else {
                    zst_sorted(dst, 8, rel, vs);
                }
            }
            close exists::<list<answer<F, T>>>(cs);
        }
        @*/
    }
}

/*@
// A cell of the merge's source for lifetime k (from share_Freeze_begin): shared with the comparator, and readable
// for copying, with value v.
pred frozen_cell<T>(k: lifetime_t, t: thread_id_t, l: *T, v: T) =
    [_](<T>.share)(k, t, l) &*& [_]frac_borrow(k, mk_points_to(l, v)) &*&
    pointer_within_limits(l) == true &*& pointer_within_limits(l + 1) == true;

// The cells p[..length(vs)] frozen for lifetime k (duplicable).
pred frozen_seg<T>(k: lifetime_t, t: thread_id_t, p: *T, vs: list<T>) =
    match vs {
        nil => true,
        cons(v, vs0) => [_]frozen_cell::<T>(k, t, p, v) &*& [_]frozen_seg::<T>(k, t, p + 1, vs0)
    };

lem frozen_seg_nth<T>(k: lifetime_t, t: thread_id_t, p: *T, vs: list<T>, i: i32)
    req [_]frozen_seg::<T>(k, t, p, vs) &*& 0 <= i &*& i < length(vs);
    ens [_]frozen_cell::<T>(k, t, p + i, nth(i, vs));
{
    open frozen_seg::<T>(k, t, p, vs);
    match vs {
        nil => {}
        cons(v, vs0) => {
            if i != 0 {
                frozen_seg_nth::<T>(k, t, p + 1, vs0, i - 1);
            }
        }
    }
}

// The end tokens of the frozen cells p[..length(vs)].
pred frozen_tokens<T>(k: lifetime_t, t: thread_id_t, p: *T, vs: list<T>) =
    match vs {
        nil => true,
        cons(v, vs0) => share_Freeze_end_token::<T>(k, t, p, v) &*& frozen_tokens::<T>(k, t, p + 1, vs0)
    };

// ---- Lending a slice to bidirectional_merge: the caller freezes the elements at x, and sets up a shared slice p to them.

// Freeze the cells p[..n] for lifetime k.
lem freeze_seg<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, vs: list<T>)
    nonghost_callers_only
    req array::<T>(p, n, vs) &*& foreach(vs, own::<T>(t)) &*& type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_]frozen_seg::<T>(k, t, p, vs) &*& frozen_tokens::<T>(k, t, p, vs);
{
    open array::<T>(p, n, vs);
    open foreach(vs, own::<T>(t));
    if n != 0 {
        assert vs == cons(?v, ?vs0);
        open own::<T>(t)(v);
        points_to_limits(p);
        freeze_seg(k, t, p + 1, n - 1, vs0);
        share_Freeze_begin(k, t, p);
        close frozen_cell::<T>(k, t, p, v);
        leak frozen_cell::<T>(k, t, p, v);
    }
    close frozen_seg::<T>(k, t, p, vs);
    leak frozen_seg::<T>(k, t, p, vs);
    close frozen_tokens::<T>(k, t, p, vs);
}

// Give the cells back after the end of k.
lem unfreeze_seg<T>(k: lifetime_t, t: thread_id_t, p: *T, vs: list<T>)
    nonghost_callers_only
    req frozen_tokens::<T>(k, t, p, vs) &*& [_]lifetime_dead_token(k) &*& pointer_within_limits(p) == true;
    ens array::<T>(p, length(vs), vs) &*& foreach(vs, own::<T>(t));
{
    open frozen_tokens::<T>(k, t, p, vs);
    match vs {
        nil => {}
        cons(v, vs0) => {
            share_Freeze_end(k, t, p);
            points_to_limits(p);
            unfreeze_seg(k, t, p + 1, vs0);
            close own::<T>(t)(v);
        }
    }
    close array::<T>(p, length(vs), vs);
    close foreach(vs, own::<T>(t));
}

pred_ctor sref_init<T>(p: *T, n: i32)(;) = slice_ref_initialized::<T>(p, n);

// The new slice p is frozen too (init_ref_frozen, element by element), and the evidence for its elements is joined into one loan.
lem frozen_seg_ref<T>(k: lifetime_t, t: thread_id_t, p: *T, x: *T, n: usize, vs: list<T>)
    nonghost_callers_only
    req slice_ref_init_perm::<T>(p, x, n) &*& [_]frozen_seg::<T>(k, t, x, vs) &*& length(vs) == n &*& 1 <= n &*&
        type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_]frozen_seg::<T>(k, t, p, vs) &*& [_]frac_borrow(k, sref_init::<T>(p, n));
{
    open slice_ref_init_perm::<T>(p, x, n);
    open frozen_seg::<T>(k, t, x, vs);
    match vs {
        nil => {}
        cons(v, vs0) => {
            open frozen_cell::<T>(k, t, x, v);
            init_ref_frozen(k, t, p, v);
            let f = open_frac_borrow(k, mk_points_to(p, v), q);
            open [f]mk_points_to::<T>(p, v)();
            points_to_limits(p);
            close [f]mk_points_to::<T>(p, v)();
            close_frac_borrow(f, mk_points_to(p, v));
            close frozen_cell::<T>(k, t, p, v);
            leak frozen_cell::<T>(k, t, p, v);
            if n == 1 {
                match vs0 { nil => {} cons(v1, vs1) => {} }
                open slice_ref_init_perm::<T>(p + 1, x + 1, 0);
                close frozen_seg::<T>(k, t, p + 1, vs0);
                leak frozen_seg::<T>(k, t, p + 1, vs0);
                produce_lem_ptr_chunk implies_frac(ref_initialized_::<T>(p), sref_init::<T>(p, 1))() {
                    open [?g]ref_initialized_::<T>(p)();
                    close [g]slice_ref_initialized::<T>(p + 1, 0);
                    close [g]slice_ref_initialized::<T>(p, 1);
                    close [g]sref_init::<T>(p, 1)();
                }{
                    produce_lem_ptr_chunk implies_frac(sref_init::<T>(p, 1), ref_initialized_::<T>(p))() {
                        open [?g]sref_init::<T>(p, 1)();
                        open [g]slice_ref_initialized::<T>(p, 1);
                        open [g]slice_ref_initialized::<T>(p + 1, 0);
                        close [g]ref_initialized_::<T>(p)();
                    }{
                        frac_borrow_implies(k, ref_initialized_::<T>(p), sref_init::<T>(p, 1));
                    }
                }
            } else {
                frozen_seg_ref(k, t, p + 1, x + 1, n - 1, vs0);
                frac_borrow_sep(k, ref_initialized_::<T>(p), sref_init::<T>(p + 1, n - 1));
                produce_lem_ptr_chunk implies_frac(sep_(ref_initialized_::<T>(p), sref_init::<T>(p + 1, n - 1)), sref_init::<T>(p, n))() {
                    open [?g]sep_(ref_initialized_::<T>(p), sref_init::<T>(p + 1, n - 1))();
                    open [g]ref_initialized_::<T>(p)();
                    open [g]sref_init::<T>(p + 1, n - 1)();
                    close [g]slice_ref_initialized::<T>(p, n);
                    close [g]sref_init::<T>(p, n)();
                }{
                    produce_lem_ptr_chunk implies_frac(sref_init::<T>(p, n), sep_(ref_initialized_::<T>(p), sref_init::<T>(p + 1, n - 1)))() {
                        open [?g]sref_init::<T>(p, n)();
                        open [g]slice_ref_initialized::<T>(p, n);
                        close [g]ref_initialized_::<T>(p)();
                        close [g]sref_init::<T>(p + 1, n - 1)();
                        close [g]sep_(ref_initialized_::<T>(p), sref_init::<T>(p + 1, n - 1))();
                    }{
                        frac_borrow_implies(k, sep_(ref_initialized_::<T>(p), sref_init::<T>(p + 1, n - 1)), sref_init::<T>(p, n));
                    }
                }
            }
        }
    }
    close frozen_seg::<T>(k, t, p, vs);
    leak frozen_seg::<T>(k, t, p, vs);
}

// Before the call.
lem merge_lend<T>(k: lifetime_t, t: thread_id_t, x: *T, n: usize, vs: list<T>) -> *T
    nonghost_callers_only
    req array::<T>(x, n, vs) &*& foreach(vs, own::<T>(t)) &*& 1 <= n &*&
        type_interp::<T>() &*& is_Freeze(typeid(T)) == true &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& frozen_tokens::<T>(k, t, x, vs) &*& length(vs) == n &*&
        slice_ref_precreated_token::<T>(x, n, result) &*& [_]frozen_seg::<T>(k, t, result, vs) &*& [_]frac_borrow(k, sref_init::<T>(result, n));
{
    freeze_seg(k, t, x, n, vs);
    let p = precreate_slice_ref::<T>(x, n);
    frozen_seg_ref(k, t, p, x, n, vs);
    return p;
}

lem size_nonneg_<T>(p: *T, n: i32)
    req p[..n] |-?-> ?xs &*& 1 <= n;
    ens p[..n] |-?-> xs &*& 0 <= std::mem::size_of::<T>();
{
    open array_::<T>(p, n, xs);
    points_to__limits(p);
    close array_::<T>(p, n, xs);
}

// The merge's consumed counts: forward left/right, backward left/right.
pred merge_counts(lf: i32, rf: i32, lb: i32, rb: i32) = true;

// ---- Permutations (v2). Ported from VeriFast's own proved C library bin/permutations.{gh,c} and bin/listex.c
// (is_permutation defined by `remove`); perm_move_fwd/rev, perm_insert, perm_ins4_* and mul_cancel are new.
// All proved here; nothing is trusted.

fix pmem<t>(x: t, xs: list<t>) -> bool {
    match xs {
        nil => false,
        cons(h, t0) => h == x || pmem(x, t0)
    }
}

// xs is a permutation of ys (C: is_permutation).
fix perm<t>(xs: list<t>, ys: list<t>) -> bool {
    match xs {
        nil => ys == nil,
        cons(h, t0) => pmem(h, ys) && perm(t0, remove(h, ys))
    }
}

lem perm_refl<t>(xs: list<t>)
    req true;
    ens perm(xs, xs) == true;
{
    match xs {
        nil => {}
        cons(h, t0) => { perm_refl(t0); }
    }
}

lem pmem_remove_neq<t>(x: t, y: t, xs: list<t>)
    req x != y;
    ens pmem(x, remove(y, xs)) == pmem(x, xs);
{
    match xs {
        nil => {}
        cons(h, t0) => { pmem_remove_neq(x, y, t0); }
    }
}

lem remove_commutes<t>(xs: list<t>, x: t, y: t)
    req true;
    ens remove(x, remove(y, xs)) == remove(y, remove(x, xs));
{
    match xs {
        nil => {}
        cons(h, t0) => { remove_commutes(t0, x, y); }
    }
}

lem perm_remove<t>(xs: list<t>, ys: list<t>, x: t)
    req perm(xs, ys) == true;
    ens perm(remove(x, xs), remove(x, ys)) == true;
{
    match xs {
        nil => {}
        cons(h, t0) => {
            if x != h {
                pmem_remove_neq(h, x, ys);
                remove_commutes(ys, h, x);
                perm_remove(t0, remove(h, ys), x);
            }
        }
    }
}

lem perm_pmem<t>(xs: list<t>, ys: list<t>, x: t)
    req perm(xs, ys) == true;
    ens pmem(x, xs) == pmem(x, ys);
{
    match xs {
        nil => {}
        cons(h, t0) => {
            if h != x {
                perm_pmem(t0, remove(h, ys), x);
                pmem_remove_neq(x, h, ys);
            }
        }
    }
}

lem perm_trans<t>(xs: list<t>, ys: list<t>, zs: list<t>)
    req perm(xs, ys) == true &*& perm(ys, zs) == true;
    ens perm(xs, zs) == true;
{
    match xs {
        nil => {}
        cons(h, t0) => {
            perm_pmem(ys, zs, h);
            perm_remove(ys, zs, h);
            perm_trans(t0, remove(h, ys), remove(h, zs));
        }
    }
}

// Moving x from the front to the middle (and back) is a permutation.
lem perm_move_fwd<t>(x: t, b1: list<t>, b2: list<t>)
    req true;
    ens perm(cons(x, append(b1, b2)), append(b1, cons(x, b2))) == true;
{
    match b1 {
        nil => { perm_refl(cons(x, b2)); }
        cons(h, t0) => { perm_move_fwd(x, t0, b2); }
    }
}

lem perm_move_rev<t>(x: t, b1: list<t>, b2: list<t>)
    req true;
    ens perm(append(b1, cons(x, b2)), cons(x, append(b1, b2))) == true;
{
    match b1 {
        nil => { perm_refl(cons(x, b2)); }
        cons(h, t0) => { perm_move_rev(x, t0, b2); }
    }
}

// Inserting x anywhere on both sides keeps a permutation.
lem perm_insert<t>(a1: list<t>, a2: list<t>, b1: list<t>, b2: list<t>, x: t)
    req perm(append(a1, a2), append(b1, b2)) == true;
    ens perm(append(a1, cons(x, a2)), append(b1, cons(x, b2))) == true;
{
    assert perm(cons(x, append(a1, a2)), cons(x, append(b1, b2))) == true;
    perm_move_rev(x, a1, a2);
    perm_move_fwd(x, b1, b2);
    perm_trans(append(a1, cons(x, a2)), cons(x, append(a1, a2)), cons(x, append(b1, b2)));
    perm_trans(append(a1, cons(x, a2)), cons(x, append(b1, b2)), append(b1, cons(x, b2)));
}

// insert_tail, after the guard's drop has filled the gap with w.
lem insert_finish<T>()
    req insert_hole::<T>(?t, ?b, ?n, ?g, ?us, ?r, ?z, ?q) &*& *g |-> ?w &*& <T>.own(t, w);
    ens insert_seg::<T>(t, b, n, ?rs) &*& perm(rs, append(us, cons(w, nil))) == true &*& (!q || w != z || sorted_by(r, rs));
{
    insert_seg_close1(g);
    open insert_hole::<T>(t, b, n, g, us, r, z, q);
    assert insert_seg::<T>(t, b, _, ?xs) &*& insert_seg::<T>(t, g + 1, _, ?ys);
    insert_seg_join(g);
    insert_seg_join(b);
    append_nil(us);
    perm_refl(us);
    perm_insert(xs, ys, us, nil, w);
}

// After a panic in insert_tail: every element is there once. They are the same as before if T is Freeze.
lem tail_panicked<T>(t: thread_id_t, p: *T, n: usize, vs: list<T>)
    nonghost_callers_only
    req tail_at(?in_loop) &*&
        if in_loop {
            tail_in_loop::<T>(t, p, n, vs, ?s, ?xs, ?x, ?ys, ?z, ?k, ?r, ?f) &*& [1/2]lifetime_token(k) &*& [f]ref_initialized::<T>(r) &*&
            *(p + s + 1) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == z)
        } else {
            tail_first::<T>(t, p, n, vs, ?xs, ?y, ?z, ?k, ?rx, ?ry, ?fx, ?fy) &*& [1/2]lifetime_token(k) &*&
            [fx]ref_initialized::<T>(rx) &*& [fy]ref_initialized::<T>(ry)
        };
    ens insert_seg::<T>(t, p, n, ?vs1) &*& (!is_Freeze(typeid(T)) || perm(vs1, vs));
{
    open tail_at(in_loop);
    if in_loop {
        open tail_in_loop::<T>(t, p, n, vs, ?s, ?xs, ?x, ?ys, ?z, ?k, ?r, ?f);
        close [f]ref_initialized_::<T>(r)();
        close_frac_borrow(f, ref_initialized_::<T>(r));
        end_lifetime(k);
        cell_unshare::<T>(k, t, p + s);
        assert *(p + s) |-> ?x1;
        insert_seg_close1(p + s);
        insert_seg_join(p);
        append_assoc(xs, cons(x1, nil), ys);
        close insert_hole::<T>(t, p, n, p + s + 1, append(append(xs, cons(x1, nil)), ys), no_relation, x1, false);
        insert_finish::<T>();
    } else {
        open tail_first::<T>(t, p, n, vs, ?xs, ?y, ?z, ?k, ?rx, ?ry, ?fx, ?fy);
        cmp_panicked::<T>(p + (n - 2) + 1, p + (n - 2));
        insert_seg_close1(p + (n - 2) + 1);
        insert_seg_close1(p + (n - 2));
        insert_seg_join(p + (n - 2));
        insert_seg_join(p);
        perm_refl(vs);
        if is_Freeze(typeid(T)) {} else {}
    }
}

// The merge's consumed list has four parts, (p1 ++ p2) ++ (p3 ++ p4). Each step inserts at the p1|p2 boundary
// (left-forward grows p1 at its end, left-backward grows p2 at its front) or at the p3|p4 boundary (right).
// On the dst side the copied value goes between front and back.
lem perm_ins4_12<t>(d1: list<t>, d2: list<t>, p1: list<t>, p2: list<t>, p3: list<t>, p4: list<t>, x: t)
    req perm(append(d1, d2), append(append(p1, p2), append(p3, p4))) == true;
    ens perm(append(append(d1, cons(x, nil)), d2), append(append(p1, cons(x, p2)), append(p3, p4))) == true;
{
    append_assoc(p1, p2, append(p3, p4));
    perm_insert(d1, d2, p1, append(p2, append(p3, p4)), x);
    append_assoc(p1, cons(x, p2), append(p3, p4));
    append_assoc(d1, cons(x, nil), d2);
}

lem perm_ins4_34<t>(d1: list<t>, d2: list<t>, p1: list<t>, p2: list<t>, p3: list<t>, p4: list<t>, x: t)
    req perm(append(d1, d2), append(append(p1, p2), append(p3, p4))) == true;
    ens perm(append(append(d1, cons(x, nil)), d2), append(append(p1, p2), append(p3, cons(x, p4)))) == true;
{
    append_assoc(append(p1, p2), p3, p4);
    perm_insert(d1, d2, append(append(p1, p2), p3), p4, x);
    append_assoc(append(p1, p2), p3, cons(x, p4));
    append_assoc(d1, cons(x, nil), d2);
}

// Ownership (any foreach) moves along a permutation.
lem foreach_remove_<t>(x: t, ys: list<t>)
    req foreach(ys, ?p) &*& pmem(x, ys) == true;
    ens p(x) &*& foreach(remove(x, ys), p);
{
    open foreach(ys, p);
    match ys {
        nil => {}
        cons(h, t0) => {
            if h != x {
                foreach_remove_(x, t0);
                close foreach(cons(h, remove(x, t0)), p);
            }
        }
    }
}

lem foreach_perm<t>(xs: list<t>, ys: list<t>)
    req perm(xs, ys) == true &*& foreach(ys, ?p);
    ens foreach(xs, p);
{
    match xs {
        nil => {}
        cons(h, t0) => {
            foreach_remove_(h, ys);
            foreach_perm(t0, remove(h, ys));
            close foreach(xs, p);
        }
    }
}

// Permutations of two parts side by side.
lem remove_append_<t>(x: t, ys: list<t>, zs: list<t>)
    req pmem(x, ys) == true;
    ens remove(x, append(ys, zs)) == append(remove(x, ys), zs) &*& pmem(x, append(ys, zs)) == true;
{
    match ys {
        nil => {}
        cons(h, t0) => { if h != x { remove_append_(x, t0, zs); } }
    }
}

lem perm_append<t>(xs: list<t>, ys: list<t>, xs1: list<t>, ys1: list<t>)
    req perm(xs, ys) == true &*& perm(xs1, ys1) == true;
    ens perm(append(xs, xs1), append(ys, ys1)) == true;
{
    match xs {
        nil => {}
        cons(h, t0) => {
            remove_append_(h, ys, ys1);
            perm_append(t0, remove(h, ys), xs1, ys1);
        }
    }
}

// After a panic in insertion_sort_shift_left: every element of the slice is there once. They are the same as before if T is Freeze.
lem shift_panicked<T>(t: thread_id_t, p: *T, len: usize)
    nonghost_callers_only
    req array::<T>(p, 0, nil) &*& shift_rest::<T>(t, p, len, ?vs, ?m, ?us, ?rest) &*& tail_at(?in_loop) &*&
        if in_loop {
            tail_in_loop::<T>(t, p, m, us, ?s, ?xs, ?x, ?ys, ?z, ?k, ?r, ?f) &*& [1/2]lifetime_token(k) &*& [f]ref_initialized::<T>(r) &*&
            *(p + s + 1) |-> ?w &*& <T>.own(t, w) &*& (!is_Freeze(typeid(T)) || w == z)
        } else {
            tail_first::<T>(t, p, m, us, ?xs, ?y, ?z, ?k, ?rx, ?ry, ?fx, ?fy) &*& [1/2]lifetime_token(k) &*&
            [fx]ref_initialized::<T>(rx) &*& [fy]ref_initialized::<T>(ry)
        };
    ens p[..len] |-> ?vs1 &*& foreach(vs1, own::<T>(t)) &*& (!is_Freeze(typeid(T)) || perm(vs1, vs));
{
    open array::<T>(p, 0, nil);
    tail_panicked::<T>(t, p, m, us);
    open shift_rest::<T>(t, p, len, vs, m, us, rest);
    assert insert_seg::<T>(t, p, m, ?us1);
    insert_seg_join(p);
    open insert_seg::<T>(t, p, len, _);
    if is_Freeze(typeid(T)) {
        perm_refl(rest);
        perm_append(us1, us, rest, rest);
        perm_trans(append(us1, rest), append(us, rest), vs);
    } else {}
}

// Two elements change places.
lem perm_swap<t>(xs: list<t>, a: t, ys: list<t>, b: t, zs: list<t>)
    req true;
    ens perm(append(xs, cons(b, append(ys, cons(a, zs)))), append(xs, cons(a, append(ys, cons(b, zs))))) == true;
{
    perm_move_rev(a, ys, zs);
    perm_insert(nil, append(ys, cons(a, zs)), cons(a, ys), zs, b);
    perm_refl(xs);
    perm_append(xs, xs, cons(b, append(ys, cons(a, zs))), cons(a, append(ys, cons(b, zs))));
}

// ---- The comparator's answers, and sorted lists.
// A sorted contract is about a relation r that the caller chooses, and the calls cs of the comparator during the call: if each answer in
// cs is what r says, and r is an order on the values (a strict weak order: asymmetric, and "not less than" is transitive), the result is
// sorted by r. For a Freeze T only: a call's values are then known. The facts about a call come from std::ops::fn_called and
// std::ops::answered_intro, in this VeriFast's bin/rust/std/lib.rsspec.

// For a Freeze T: p points to the value v for all of k. (A dummy fraction, so it can be dropped.)
pred cell_known<T>(k: lifetime_t, p: *T, v: T) =
    if is_Freeze(typeid(T)) { [_]frac_borrow(k, mk_points_to(p, v)) } else { true };

// A new shared reference p to a lent cell x. For a Freeze T, p points to the same known value.
lem cell_ref<T>(k: lifetime_t, t: thread_id_t, p: *T)
    nonghost_callers_only
    req type_interp::<T>() &*& ref_init_perm(p, ?x) &*& [_](<T>.share)(k, t, x) &*& [_]cell_known::<T>(k, x, ?v) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_](<T>.share)(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p)) &*&
        [_]cell_known::<T>(k, p, v);
{
    open [_]cell_known::<T>(k, x, v);
    if is_Freeze(typeid(T)) {
        init_ref_frozen(k, t, p, v);
    } else {
        init_ref_share::<T>(k, t, p);
    }
    close cell_known::<T>(k, p, v);
    leak cell_known::<T>(k, p, v);
}

// For a Freeze T: this call happened. (For another T nothing is known about the values.)
fix said<F, T>(f0: F, a: T, b: T, c: bool, f1: F) -> bool { !is_Freeze(typeid(T)) || std::ops::answered::<F, T>(f0, a, b, c, f1) }

inductive answer<f, t> = answer(f0: f, a: t, b: t, c: bool, f1: f);

fix real_call<F, T>(h: answer<F, T>) -> bool { said::<F, T>(h.f0, h.a, h.b, h.c, h.f1) }

// The calls in cs happened, one after the other, from state f to state g.
fix calls<F, T>(f: F, cs: list<answer<F, T>>, g: F) -> bool {
    match cs {
        nil => f == g,
        cons(h, cs0) => h.f0 == f && real_call::<F, T>(h) && calls::<F, T>(h.f1, cs0, g)
    }
}

// Every answer in cs is what r says.
fix fits<f, t>(r: fix(t, t, bool), cs: list<answer<f, t>>) -> bool {
    match cs {
        nil => true,
        cons(h, cs0) => h.c == r(h.a, h.b) && fits(r, cs0)
    }
}

lem calls_append<F, T>(f: F, cs: list<answer<F, T>>, g: F, ds: list<answer<F, T>>, h: F)
    req calls::<F, T>(f, cs, g) && calls::<F, T>(g, ds, h);
    ens calls::<F, T>(f, append(cs, ds), h) == true;
{
    match cs {
        nil => {}
        cons(h0, cs0) => { calls_append::<F, T>(h0.f1, cs0, g, ds, h); }
    }
}

lem fits_append<f, t>(r: fix(t, t, bool), cs: list<answer<f, t>>, ds: list<answer<f, t>>)
    req true;
    ens fits(r, append(cs, ds)) == (fits(r, cs) && fits(r, ds));
{
    match cs {
        nil => {}
        cons(h0, cs0) => { fits_append(r, cs0, ds); }
    }
}

// A call of the comparator with two references, each with a lifetime of its own (or the same one twice).
lem cell_answer2<'a, 'b, F, T>(ka: lifetime_t, kb: lifetime_t, f0: F, x: &'a T, y: &'b T, c: bool, f1: F)
    req std::ops::fn_called::<F, (&'a T, &'b T), bool>(f0, std_tuple_2_::<&'a T, &'b T> { 0: x, 1: y }, c, f1) == true &*&
        ka == 'a &*& [?qa]lifetime_token(ka) &*& [_]cell_known::<T>(ka, x, ?a) &*&
        kb == 'b &*& [?qb]lifetime_token(kb) &*& [_]cell_known::<T>(kb, y, ?b);
    ens [qa]lifetime_token(ka) &*& [qb]lifetime_token(kb) &*& said::<F, T>(f0, a, b, c, f1) == true;
{
    open [_]cell_known::<T>(ka, x, a);
    open [_]cell_known::<T>(kb, y, b);
    if is_Freeze(typeid(T)) {
        std::ops::answered_intro::<'a, 'b, F, T>(f0, x, a, qa, y, b, qb, c, f1);
    }
}

lem cell_answer<'a, F, T>(k: lifetime_t, f0: F, x: &'a T, y: &'a T, c: bool, f1: F)
    req std::ops::fn_called::<F, (&'a T, &'a T), bool>(f0, std_tuple_2_::<&'a T, &'a T> { 0: x, 1: y }, c, f1) == true &*&
        k == 'a &*& [?q]lifetime_token(k) &*& [_]cell_known::<T>(k, x, ?a) &*& [_]cell_known::<T>(k, y, ?b);
    ens [q]lifetime_token(k) &*& said::<F, T>(f0, a, b, c, f1) == true;
{
    open [_]cell_known::<T>(k, x, a);
    open [_]cell_known::<T>(k, y, b);
    if is_Freeze(typeid(T)) {
        std::ops::answered_intro::<'a, 'a, F, T>(f0, x, a, q/2, y, b, q/2, c, f1);
    }
}

// ---- Orders and sorted lists. All proved.

// x isn't greater than any element of ys: no y is less than x.
fix below_all<t>(r: fix(t, t, bool), x: t, ys: list<t>) -> bool {
    match ys {
        nil => true,
        cons(y, ys0) => !r(y, x) && below_all(r, x, ys0)
    }
}

// No later element is less than an earlier one.
fix sorted_by<t>(r: fix(t, t, bool), xs: list<t>) -> bool {
    match xs {
        nil => true,
        cons(x, xs0) => below_all(r, x, xs0) && sorted_by(r, xs0)
    }
}

// For the z in zs: r(x, z) and r(z, x) aren't both true.
fix asym1<t>(r: fix(t, t, bool), x: t, zs: list<t>) -> bool {
    match zs {
        nil => true,
        cons(z, zs0) => !(r(x, z) && r(z, x)) && asym1(r, x, zs0)
    }
}

// For the z in zs: if y isn't less than x, and z isn't less than y, then z isn't less than x.
fix trans1<t>(r: fix(t, t, bool), x: t, y: t, zs: list<t>) -> bool {
    match zs {
        nil => true,
        cons(z, zs0) => (r(y, x) || r(z, y) || !r(z, x)) && trans1(r, x, y, zs0)
    }
}

fix trans2<t>(r: fix(t, t, bool), x: t, ys: list<t>, zs: list<t>) -> bool {
    match ys {
        nil => true,
        cons(y, ys0) => trans1(r, x, y, zs) && trans2(r, x, ys0, zs)
    }
}

fix order1<t>(r: fix(t, t, bool), xs: list<t>, zs: list<t>) -> bool {
    match xs {
        nil => true,
        cons(x, xs0) => asym1(r, x, zs) && trans2(r, x, zs, zs) && order1(r, xs0, zs)
    }
}

// On the elements of xs, r is a "less than" as sorting needs it (a strict weak order). Nothing is asked about other values.
fix order_on<t>(r: fix(t, t, bool), xs: list<t>) -> bool { order1(r, xs, xs) }

lem asym1_at<t>(r: fix(t, t, bool), x: t, zs: list<t>, z: t)
    req asym1(r, x, zs) && pmem(z, zs);
    ens !(r(x, z) && r(z, x));
{
    match zs {
        nil => {}
        cons(h, zs0) => { if h == z {} else { asym1_at(r, x, zs0, z); } }
    }
}

lem trans1_at<t>(r: fix(t, t, bool), x: t, y: t, zs: list<t>, z: t)
    req trans1(r, x, y, zs) && pmem(z, zs);
    ens r(y, x) || r(z, y) || !r(z, x);
{
    match zs {
        nil => {}
        cons(h, zs0) => { if h == z {} else { trans1_at(r, x, y, zs0, z); } }
    }
}

lem trans2_at<t>(r: fix(t, t, bool), x: t, ys: list<t>, zs: list<t>, y: t)
    req trans2(r, x, ys, zs) && pmem(y, ys);
    ens trans1(r, x, y, zs) == true;
{
    match ys {
        nil => {}
        cons(h, ys0) => { if h == y {} else { trans2_at(r, x, ys0, zs, y); } }
    }
}

lem order1_at<t>(r: fix(t, t, bool), xs: list<t>, zs: list<t>, x: t)
    req order1(r, xs, zs) && pmem(x, xs);
    ens asym1(r, x, zs) && trans2(r, x, zs, zs);
{
    match xs {
        nil => {}
        cons(h, xs0) => { if h == x {} else { order1_at(r, xs0, zs, x); } }
    }
}

lem order_asym<t>(r: fix(t, t, bool), xs: list<t>, x: t, y: t)
    req order_on(r, xs) && pmem(x, xs) && pmem(y, xs);
    ens !(r(x, y) && r(y, x));
{
    order1_at(r, xs, xs, x);
    asym1_at(r, x, xs, y);
}

lem order_trans<t>(r: fix(t, t, bool), xs: list<t>, x: t, y: t, z: t)
    req order_on(r, xs) && pmem(x, xs) && pmem(y, xs) && pmem(z, xs);
    ens r(y, x) || r(z, y) || !r(z, x);
{
    order1_at(r, xs, xs, x);
    trans2_at(r, x, xs, xs, y);
    trans1_at(r, x, y, xs, z);
}


// ---- Inserting into a sorted list. All proved.

fix all_in<t>(xs: list<t>, ys: list<t>) -> bool {
    match xs {
        nil => true,
        cons(x, xs0) => pmem(x, ys) && all_in(xs0, ys)
    }
}

lem all_in_at<t>(xs: list<t>, ys: list<t>, x: t)
    req all_in(xs, ys) && pmem(x, xs);
    ens pmem(x, ys) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { if h == x {} else { all_in_at(xs0, ys, x); } }
    }
}

lem all_in_cons<t>(xs: list<t>, y: t, ys: list<t>)
    req all_in(xs, ys) == true;
    ens all_in(xs, cons(y, ys)) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { all_in_cons(xs0, y, ys); }
    }
}

lem all_in_self<t>(xs: list<t>)
    req true;
    ens all_in(xs, xs) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { all_in_self(xs0); all_in_cons(xs0, h, xs0); }
    }
}

lem all_in_append<t>(xs: list<t>, ys: list<t>, zs: list<t>)
    req true;
    ens all_in(append(xs, ys), zs) == (all_in(xs, zs) && all_in(ys, zs));
{
    match xs {
        nil => {}
        cons(h, xs0) => { all_in_append(xs0, ys, zs); }
    }
}

lem all_in_perm<t>(ws: list<t>, xs: list<t>, ys: list<t>)
    req all_in(ws, xs) && perm(xs, ys);
    ens all_in(ws, ys) == true;
{
    match ws {
        nil => {}
        cons(h, ws0) => { perm_pmem(xs, ys, h); all_in_perm(ws0, xs, ys); }
    }
}

lem pmem_mid<t>(xs: list<t>, x: t, ys: list<t>)
    req true;
    ens pmem(x, append(xs, cons(x, ys))) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { pmem_mid(xs0, x, ys); }
    }
}

lem take_front<t>(xs: list<t>, ys: list<t>)
    req true;
    ens take(length(xs), append(xs, ys)) == xs;
{
    match xs {
        nil => {}
        cons(h, xs0) => { take_front(xs0, ys); }
    }
}

// An order on ys is an order on any list of elements of ys.
lem asym1_sub<t>(r: fix(t, t, bool), x: t, xs: list<t>, ys: list<t>)
    req asym1(r, x, ys) && all_in(xs, ys);
    ens asym1(r, x, xs) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { asym1_at(r, x, ys, h); asym1_sub(r, x, xs0, ys); }
    }
}

lem trans1_sub<t>(r: fix(t, t, bool), x: t, y: t, xs: list<t>, ys: list<t>)
    req trans1(r, x, y, ys) && all_in(xs, ys);
    ens trans1(r, x, y, xs) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { trans1_at(r, x, y, ys, h); trans1_sub(r, x, y, xs0, ys); }
    }
}

lem trans2_sub<t>(r: fix(t, t, bool), x: t, ws: list<t>, xs: list<t>, ys: list<t>)
    req trans2(r, x, ys, ys) && all_in(ws, ys) && all_in(xs, ys);
    ens trans2(r, x, ws, xs) == true;
{
    match ws {
        nil => {}
        cons(h, ws0) => {
            trans2_at(r, x, ys, ys, h);
            trans1_sub(r, x, h, xs, ys);
            trans2_sub(r, x, ws0, xs, ys);
        }
    }
}

lem order1_sub<t>(r: fix(t, t, bool), ws: list<t>, xs: list<t>, ys: list<t>)
    req order1(r, ys, ys) && all_in(ws, ys) && all_in(xs, ys);
    ens order1(r, ws, xs) == true;
{
    match ws {
        nil => {}
        cons(h, ws0) => {
            order1_at(r, ys, ys, h);
            asym1_sub(r, h, xs, ys);
            trans2_sub(r, h, xs, xs, ys);
            order1_sub(r, ws0, xs, ys);
        }
    }
}

// z is less than every element of ys.
fix less_all<t>(r: fix(t, t, bool), z: t, ys: list<t>) -> bool {
    match ys {
        nil => true,
        cons(y, ys0) => r(z, y) && less_all(r, z, ys0)
    }
}

lem less_below<t>(r: fix(t, t, bool), os: list<t>, z: t, ys: list<t>)
    req order_on(r, os) && pmem(z, os) && all_in(ys, os) && less_all(r, z, ys);
    ens below_all(r, z, ys) == true;
{
    match ys {
        nil => {}
        cons(y, ys0) => { order_asym(r, os, z, y); less_below(r, os, z, ys0); }
    }
}

lem below_all_at<t>(r: fix(t, t, bool), x: t, ys: list<t>, y: t)
    req below_all(r, x, ys) && pmem(y, ys);
    ens !r(y, x);
{
    match ys {
        nil => {}
        cons(h, ys0) => { if h == y {} else { below_all_at(r, x, ys0, y); } }
    }
}

lem below_all_insert<t>(r: fix(t, t, bool), x: t, l: t, xs: list<t>, z: t, ys: list<t>)
    req below_all(r, x, append(xs, cons(l, ys))) && !r(z, x);
    ens below_all(r, x, append(xs, cons(l, cons(z, ys)))) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { below_all_insert(r, x, l, xs0, z, ys); }
    }
}

// z goes after l, the last element that it isn't less than.
lem insert_after<t>(r: fix(t, t, bool), os: list<t>, z: t, xs: list<t>, l: t, ys: list<t>)
    req order_on(r, os) && pmem(z, os) && all_in(append(xs, cons(l, ys)), os) &*&
        sorted_by(r, append(xs, cons(l, ys))) && !r(z, l) && less_all(r, z, ys);
    ens sorted_by(r, append(xs, cons(l, cons(z, ys)))) == true;
{
    match xs {
        nil => { less_below(r, os, z, ys); }
        cons(h, xs0) => {
            insert_after(r, os, z, xs0, l, ys);
            pmem_mid(xs0, l, ys);
            below_all_at(r, h, append(xs0, cons(l, ys)), l);
            all_in_at(append(xs0, cons(l, ys)), os, l);
            order_trans(r, os, h, l, z);
            below_all_insert(r, h, l, xs0, z, ys);
        }
    }
}

// insert_tail has found the place: after l.
lem insert_spot<t>(r: fix(t, t, bool), vs: list<t>, us: list<t>, z: t, xs: list<t>, l: t, ys: list<t>)
    req vs == append(us, cons(z, nil)) &*& us == append(xs, cons(l, ys)) &*&
        order_on(r, vs) && sorted_by(r, us) && !r(z, l) && less_all(r, z, ys);
    ens sorted_by(r, append(xs, cons(l, cons(z, ys)))) == true;
{
    all_in_self(vs);
    all_in_append(us, cons(z, nil), vs);
    insert_after(r, vs, z, xs, l, ys);
}

// insert_tail has come to the front.
lem insert_first<t>(r: fix(t, t, bool), vs: list<t>, us: list<t>, z: t)
    req vs == append(us, cons(z, nil)) &*& order_on(r, vs) && sorted_by(r, us) && less_all(r, z, us);
    ens sorted_by(r, cons(z, us)) == true;
{
    all_in_self(vs);
    all_in_append(us, cons(z, nil), vs);
    less_below(r, vs, z, us);
}

// Lists with one value only.
fix all_are<t>(x: t, xs: list<t>) -> bool {
    match xs {
        nil => true,
        cons(h, xs0) => h == x && all_are(x, xs0)
    }
}

lem all_are_at<t>(x: t, xs: list<t>, y: t)
    req all_are(x, xs) && pmem(y, xs);
    ens y == x;
{
    match xs {
        nil => {}
        cons(h, xs0) => { if h == y {} else { all_are_at(x, xs0, y); } }
    }
}

lem one_value_sorted<t>(r: fix(t, t, bool), x: t, xs: list<t>)
    req all_are(x, xs) && !r(x, x);
    ens below_all(r, x, xs) && sorted_by(r, xs);
{
    match xs {
        nil => {}
        cons(h, xs0) => { one_value_sorted(r, x, xs0); }
    }
}

lem one_value_not_less<t>(r: fix(t, t, bool), vs: list<t>, us: list<t>, z: t, xs: list<t>, x: t, ys: list<t>)
    req vs == append(us, cons(z, nil)) &*& us == append(xs, cons(x, ys)) &*& order_on(r, vs) && all_are(head(vs), vs) && r(z, x);
    ens false;
{
    pmem_mid(us, z, nil);
    all_in_self(vs);
    all_in_append(us, cons(z, nil), vs);
    pmem_mid(xs, x, ys);
    all_in_at(us, vs, x);
    all_are_at(head(vs), vs, z);
    all_are_at(head(vs), vs, x);
    order_asym(r, vs, z, z);
}

lem one_value_order<t>(r: fix(t, t, bool), vs: list<t>, xs: list<t>)
    req order_on(r, vs) && perm(xs, vs) && all_are(head(xs), xs);
    ens sorted_by(r, xs) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            perm_pmem(xs, vs, x);
            order_asym(r, vs, x, x);
            one_value_sorted(r, x, xs);
        }
    }
}

lem array_length<T>(p: *T)
    req p[..?n] |-> ?xs;
    ens p[..n] |-> xs &*& length(xs) == n;
{
    open array::<T>(p, n, xs);
    if n != 0 { array_length(p + 1); }
    close array::<T>(p, n, xs);
}

lem insert_seg_nil<T>(p: *T, n: i32)
    req insert_seg::<T>(?t, p, n, ?xs) &*& n == 0;
    ens insert_seg::<T>(t, p, n, xs) &*& xs == nil;
{
    open insert_seg::<T>(t, p, n, xs);
    open array::<T>(p, n, xs);
    close array::<T>(p, n, xs);
    close insert_seg::<T>(t, p, n, xs);
}

// insertion_sort_shift_left, one step: r is an order on the elements that insert_tail gets.
lem order_part<t>(r: fix(t, t, bool), ds: list<t>, rest: list<t>, vs: list<t>)
    req order_on(r, vs) && perm(append(ds, rest), vs);
    ens order_on(r, append(ds, take(1, rest))) == true;
{
    let xs = append(ds, take(1, rest));
    match rest { nil => {} cons(h, rest0) => {} }
    append_assoc(ds, take(1, rest), drop(1, rest));
    all_in_self(append(ds, rest));
    all_in_append(xs, drop(1, rest), append(ds, rest));
    all_in_perm(xs, append(ds, rest), vs);
    order1_sub(r, xs, xs, vs);
}

lem short_sorted<t>(r: fix(t, t, bool), xs: list<t>)
    req length(xs) <= 1;
    ens sorted_by(r, xs) == true;
{
    match xs { nil => {} cons(h, xs0) => { match xs0 { nil => {} cons(h1, xs1) => {} } } }
}

// No relation in particular, for a caller that doesn't ask for sorted elements.
fix no_relation<t>(a: t, b: t) -> bool { false }

// Sorting networks: the slice stays folded, and each compare-exchange opens just its two cells and closes them again, so the
// symbolic heap never holds more than two loose cells.

// `len` owned elements at `p`. For a Freeze T, they are the elements us, in some order.
pred net_seg<T>(t: thread_id_t, p: *T, len: usize, us: list<T>) =
    insert_seg::<T>(t, p, len, ?vs) &*& (!is_Freeze(typeid(T)) || perm(vs, us));

// The sorting networks (sort9_optimal, sort13_optimal) also keep track of what each cell holds: `cur`. For a Freeze T, a
// permutation of us.
pred netc<T>(t: thread_id_t, p: *T, len: usize, us: list<T>, cur: list<T>) =
    insert_seg::<T>(t, p, len, cur) &*& (!is_Freeze(typeid(T)) || perm(cur, us));

// The segment p[..n] without its cells i and j, which held a and b; with them it held cur.
pred net_hole2<T>(t: thread_id_t, p: *T, n: usize, i: usize, j: usize, a: T, b: T, us: list<T>, cur: list<T>) =
    insert_seg::<T>(t, p, i, ?xs) &*& insert_seg::<T>(t, p + i + 1, j - i - 1, ?ys) &*& insert_seg::<T>(t, p + j + 1, n - j - 1, ?zs) &*&
    0 <= i &*& i < j &*& j < n &*& length(xs) == i &*& length(ys) == j - i - 1 &*&
    cur == append(xs, cons(a, append(ys, cons(b, zs)))) &*&
    (!is_Freeze(typeid(T)) || perm(cur, us));

// xs with its element i replaced by x.
fix put<t>(i: i32, x: t, xs: list<t>) -> list<t> {
    match xs {
        nil => nil,
        cons(h, xs0) => if i == 0 { cons(x, xs0) } else { cons(h, put(i - 1, x, xs0)) }
    }
}

lem put_append<t>(xs: list<t>, ys: list<t>, k: i32, x: t)
    req 0 <= k;
    ens put(length(xs) + k, x, append(xs, ys)) == append(xs, put(k, x, ys));
{
    match xs {
        nil => {}
        cons(h, xs0) => { put_append(xs0, ys, k, x); }
    }
}

lem insert_seg_len<T>(p: *T)
    req insert_seg::<T>(?t, p, ?n, ?vs);
    ens insert_seg::<T>(t, p, n, vs) &*& length(vs) == n;
{
    open insert_seg::<T>(t, p, n, vs);
    array_length(p);
    close insert_seg::<T>(t, p, n, vs);
}

lem take_append_len<t>(xs: list<t>, ys: list<t>)
    req true;
    ens take(length(xs), append(xs, ys)) == xs;
{
    match xs {
        nil => {}
        cons(h, xs0) => { take_append_len(xs0, ys); }
    }
}

// swap_if_less's comparison. cs is its one call of the comparator, on the cell at b_pos (b) and the one at a_pos (a). For a Freeze T,
// the cells now hold a1 and b1: the two exchanged if the answer was true, unmoved if false.
pred cx_done<F, T>(cs: list<answer<F, T>>, a: T, b: T, a1: T, b1: T) =
    if is_Freeze(typeid(T)) {
        cs == cons(?h, nil) &*& h.a == b &*& h.b == a &*& (h.c && a1 == b && b1 == a || !h.c && a1 == a && b1 == b)
    } else {
        true
    };

// Hands the last compare-exchange's names to the caller.
pred cx_last<F, T>(cs: list<answer<F, T>>, a1: T, b1: T) = true;

// A network starts: the cells hold cur, the list it gets here is a new name. For a Freeze T, each element is one of us.
lem netc_start<T>(t: thread_id_t, p: *T)
    req insert_seg::<T>(t, p, ?n, ?us);
    ens netc::<T>(t, p, n, us, ?cur) &*& length(cur) == n &*& (!is_Freeze(typeid(T)) || all_in(cur, us));
{
    insert_seg_len(p);
    perm_refl(us);
    all_in_self(us);
    close netc::<T>(t, p, n, us, us);
}

// A network ends: ws, the first cells, are a new list's first elements; the rest is unchanged.
lem netc_finish<T>(t: thread_id_t, p: *T, ws: list<T>, rest: list<T>)
    req netc::<T>(t, p, ?n, ?us, append(ws, rest));
    ens array::<T>(p, n, ?vs1) &*& foreach(vs1, own::<T>(t)) &*& (!is_Freeze(typeid(T)) || perm(vs1, us)) &*& take(length(ws), vs1) == ws;
{
    open netc::<T>(t, p, n, us, append(ws, rest));
    open insert_seg::<T>(t, p, n, append(ws, rest));
    take_append_len(ws, rest);
}

lem net_start<T>(t: thread_id_t, p: *T, n: i32)
    req insert_seg::<T>(t, p, n, ?us);
    ens net_seg::<T>(t, p, n, us);
{
    perm_refl(us);
    close net_seg::<T>(t, p, n, us);
}

lem net_join<T>(t: thread_id_t, p: *T, i: i32, j: i32, us1: list<T>, us2: list<T>)
    req net_seg::<T>(t, p, i, us1) &*& net_seg::<T>(t, p + i, j, us2);
    ens net_seg::<T>(t, p, i + j, append(us1, us2));
{
    open net_seg::<T>(t, p, i, us1);
    assert insert_seg::<T>(t, p, i, ?vs1);
    open net_seg::<T>(t, p + i, j, us2);
    assert insert_seg::<T>(t, p + i, j, ?vs2);
    insert_seg_join(p);
    if is_Freeze(typeid(T)) { perm_append(vs1, us1, vs2, us2); } else {}
    close net_seg::<T>(t, p, i + j, append(us1, us2));
}

lem net_open2<T>(t: thread_id_t, p: *T, i: usize, j: usize)
    req netc::<T>(t, p, ?n, ?us, ?cur) &*& 0 <= i &*& i < j &*& j < n;
    ens *(p + i) |-> ?a &*& <T>.own(t, a) &*& *(p + j) |-> ?b &*& <T>.own(t, b) &*&
        pointer_within_limits(p + i) == true &*& pointer_within_limits(p + j) == true &*&
        net_hole2::<T>(t, p, n, i, j, a, b, us, cur) &*& a == nth(i, cur) &*& b == nth(j, cur);
{
    open netc::<T>(t, p, n, us, cur);
    insert_seg_split(p, i);
    insert_seg_split(p + i, 1);
    insert_seg_split(p + i + 1, j - i - 1);
    assert p + i + 1 + (j - i - 1) == p + j;
    insert_seg_split(p + j, 1);
    insert_seg_open1(p + i);
    insert_seg_open1(p + j);
    points_to_limits::<T>(p + i);
    points_to_limits::<T>(p + j);
    assert *(p + i) |-> ?a &*& *(p + j) |-> ?b;
    assert insert_seg::<T>(t, p, i, ?xs) &*& insert_seg::<T>(t, p + i + 1, j - i - 1, ?ys) &*& insert_seg::<T>(t, p + j + 1, n - j - 1, ?zs);
    insert_seg_len(p);
    insert_seg_len(p + i + 1);
    assert cur == append(xs, cons(a, append(ys, cons(b, zs))));
    nth_append_r(xs, cons(a, append(ys, cons(b, zs))), 0);
    nth_append_r(xs, cons(a, append(ys, cons(b, zs))), j - i);
    nth_append_r(ys, cons(b, zs), 0);
    close net_hole2::<T>(t, p, n, i, j, a, b, us, cur);
}

// swap_if_less has changed the two elements' places, or not.
lem net_close2<T>(t: thread_id_t, p: *T, i: usize, j: usize)
    req net_hole2::<T>(t, p, ?n, i, j, ?a, ?b, ?us, ?cur) &*& *(p + i) |-> ?a1 &*& <T>.own(t, a1) &*& *(p + j) |-> ?b1 &*& <T>.own(t, b1) &*&
        (!is_Freeze(typeid(T)) || a1 == a && b1 == b || a1 == b && b1 == a);
    ens netc::<T>(t, p, n, us, put(i, a1, put(j, b1, cur)));
{
    open net_hole2::<T>(t, p, n, i, j, a, b, us, cur);
    assert insert_seg::<T>(t, p, i, ?xs) &*& insert_seg::<T>(t, p + i + 1, j - i - 1, ?ys) &*& insert_seg::<T>(t, p + j + 1, n - j - 1, ?zs);
    insert_seg_close1(p + i);
    insert_seg_close1(p + j);
    insert_seg_join(p + j);
    assert p + i + 1 + (j - i - 1) == p + j;
    insert_seg_join(p + i + 1);
    insert_seg_join(p + i);
    insert_seg_join(p);
    put_append(xs, cons(a, append(ys, cons(b, zs))), j - i, b1);
    put_append(ys, cons(b, zs), 0, b1);
    put_append(xs, cons(a, append(ys, cons(b1, zs))), 0, a1);
    if is_Freeze(typeid(T)) {
        if a1 == a && b1 == b {} else {
            perm_swap(xs, a, ys, b, zs);
            perm_trans(append(xs, cons(b, append(ys, cons(a, zs)))), append(xs, cons(a, append(ys, cons(b, zs)))), us);
        }
    } else {}
    close netc::<T>(t, p, n, us, put(i, a1, put(j, b1, cur)));
}

// After a swap_if_less of a network: its comparison is kept (as a dummy fraction) for the order proof, and cx_last names it.
lem net_step<F, T>(t: thread_id_t, p: *T, i: usize, j: usize)
    req net_hole2::<T>(t, p, ?n, i, j, ?a, ?b, ?us, ?cur) &*& *(p + i) |-> ?a1 &*& <T>.own(t, a1) &*& *(p + j) |-> ?b1 &*& <T>.own(t, b1) &*&
        exists::<list<answer<F, T>>>(?cs) &*& cx_done::<F, T>(cs, a, b, a1, b1);
    ens netc::<T>(t, p, n, us, put(i, a1, put(j, b1, cur))) &*& [_]cx_done::<F, T>(cs, a, b, a1, b1) &*& cx_last::<F, T>(cs, a1, b1);
{
    open exists::<list<answer<F, T>>>(cs);
    open cx_done::<F, T>(cs, a, b, a1, b1);
    close cx_done::<F, T>(cs, a, b, a1, b1);
    leak cx_done::<F, T>(cs, a, b, a1, b1);
    net_close2::<T>(t, p, i, j);
    close cx_last::<F, T>(cs, a1, b1);
}

// After a panic in the swap_if_less of cells i and j of a sorting network: swap_panicked gives both cells back, unmoved, and so every
// element of p[..n] is there, once. For a Freeze T, they are the elements us, in some order.
lem net_panicked<T>(t: thread_id_t, p: *T, n: usize)
    nonghost_callers_only
    req net_hole2::<T>(t, p, n, ?i, ?j, ?a, ?b, ?us, ?cur) &*& panic_at(?site) &*&
        if site == in_is_less {
            cmp_lent::<T>(?k, t, p + j, p + i, b, a, ?rb, ?ra, ?fb, ?fa) &*& [1/2]lifetime_token(k) &*&
            [fb]ref_initialized::<T>(rb) &*& [fa]ref_initialized::<T>(ra)
        } else {
            *(p + j) |-> ?b1 &*& <T>.own(t, b1) &*& *(p + i) |-> ?a1 &*& <T>.own(t, a1) &*& (!is_Freeze(typeid(T)) || b1 == b && a1 == a)
        };
    ens array::<T>(p, n, ?vs1) &*& foreach(vs1, own::<T>(t)) &*& (!is_Freeze(typeid(T)) || perm(vs1, us));
{
    swap_panicked::<T>(t, p + j, p + i, b, a);
    net_close2::<T>(t, p, i, j);
    open netc::<T>(t, p, n, us, _);
    open insert_seg::<T>(t, p, n, ?vs1);
}

// ---- Sorting networks sort (the 0-1 principle). All proved.
// For a threshold y, the bit of a value x is !r(x, y): "x is not less than y". A compare-exchange of a and b (b first if
// r(b, a), as swap_if_less does) gives, for every threshold, the AND and the OR of the two bits. So the bits of a network's
// output are what the same network does to the bits of its input, and a network that sorts every list of bits sorts
// every list on whose elements r is an order.

// Bits: after a 1, only 1s.
fix below01(b: bool, cs: list<bool>) -> bool {
    match cs {
        nil => true,
        cons(c, cs0) => (!b || c) && below01(b, cs0)
    }
}

fix sorted01(bs: list<bool>) -> bool {
    match bs {
        nil => true,
        cons(b, bs0) => below01(b, bs0) && sorted01(bs0)
    }
}

// For each y in ys: the bits of a1 and b1 are the AND and the OR of those of a and b.
fix cx_bits<t>(r: fix(t, t, bool), a: t, b: t, a1: t, b1: t, ys: list<t>) -> bool {
    match ys {
        nil => true,
        cons(y, ys0) => (!r(a1, y) == (!r(a, y) && !r(b, y))) && (!r(b1, y) == (!r(a, y) || !r(b, y))) && cx_bits(r, a, b, a1, b1, ys0)
    }
}

// a1, b1: a and b exchanged if c, else unmoved. If c is r's answer for (b, a): the bits are the AND and the OR.

lem cx_bits_intro<t>(r: fix(t, t, bool), vs: list<t>, a: t, b: t, a1: t, b1: t, c: bool, ys: list<t>)
    req order_on(r, vs) && pmem(a, vs) && pmem(b, vs) && all_in(ys, vs) && (c && a1 == b && b1 == a || !c && a1 == a && b1 == b) && c == r(b, a);
    ens cx_bits(r, a, b, a1, b1, ys) && pmem(a1, vs) && pmem(b1, vs);
{
    match ys {
        nil => {}
        cons(y, ys0) => {
            cx_bits_intro(r, vs, a, b, a1, b1, c, ys0);
            order_trans(r, vs, y, b, a);
            order_trans(r, vs, y, a, b);
            order_asym(r, vs, a, b);
        }
    }
}

lem cx_step<F, T>(r: fix(T, T, bool), vs: list<T>, cs: list<answer<F, T>>, a: T, b: T, a1: T, b1: T)
    req [_]cx_done::<F, T>(cs, a, b, a1, b1) &*& is_Freeze(typeid(T)) && order_on(r, vs) && pmem(a, vs) && pmem(b, vs) && fits(r, cs);
    ens cx_bits(r, a, b, a1, b1, vs) && pmem(a1, vs) && pmem(b1, vs);
{
    open [_]cx_done::<F, T>(cs, a, b, a1, b1);
    assert cs == cons(?h, nil);
    all_in_self(vs);
    cx_bits_intro(r, vs, a, b, a1, b1, h.c, vs);
}

lem cx_bits_at<t>(r: fix(t, t, bool), a: t, b: t, a1: t, b1: t, ys: list<t>, y: t)
    req cx_bits(r, a, b, a1, b1, ys) && pmem(y, ys);
    ens (!r(a1, y) == (!r(a, y) && !r(b, y))) && (!r(b1, y) == (!r(a, y) || !r(b, y)));
{
    match ys {
        nil => {}
        cons(h, ys0) => { if h == y {} else { cx_bits_at(r, a, b, a1, b1, ys0, y); } }
    }
}

// The bits of ws for the threshold y.
fix thr_bits<t>(r: fix(t, t, bool), y: t, ws: list<t>) -> list<bool> {
    match ws {
        nil => nil,
        cons(w, ws0) => cons(!r(w, y), thr_bits(r, y, ws0))
    }
}

// For every threshold y in ys, the bits of ws are sorted.
fix all_thr<t>(r: fix(t, t, bool), ys: list<t>, ws: list<t>) -> bool {
    match ys {
        nil => true,
        cons(y, ys0) => sorted01(thr_bits(r, y, ws)) && all_thr(r, ys0, ws)
    }
}

lem all_thr_at<t>(r: fix(t, t, bool), ys: list<t>, ws: list<t>, y: t)
    req all_thr(r, ys, ws) && pmem(y, ys);
    ens sorted01(thr_bits(r, y, ws)) == true;
{
    match ys {
        nil => {}
        cons(h, ys0) => { if h == y {} else { all_thr_at(r, ys0, ws, y); } }
    }
}

lem all_thr_tail<t>(r: fix(t, t, bool), ys: list<t>, w: t, ws: list<t>)
    req all_thr(r, ys, cons(w, ws)) == true;
    ens all_thr(r, ys, ws) == true;
{
    match ys {
        nil => {}
        cons(h, ys0) => { all_thr_tail(r, ys0, w, ws); }
    }
}

// All bits after a 1 are 1: no w is less than y.
lem thr_below<t>(r: fix(t, t, bool), y: t, ws: list<t>)
    req below01(true, thr_bits(r, y, ws)) == true;
    ens below_all(r, y, ws) == true;
{
    match ws {
        nil => {}
        cons(w, ws0) => { thr_below(r, y, ws0); }
    }
}

// The 0-1 principle's last step: the elements of ws are among ys, r is an order on ys, and the bits of ws are sorted for each
// threshold in ys. Then ws is sorted. (For w in ws, take w itself as the threshold: its own bit is 1, so every later bit is 1.)
lem thr_sorted<t>(r: fix(t, t, bool), ys: list<t>, ws: list<t>)
    req order_on(r, ys) && all_in(ws, ys) && all_thr(r, ys, ws);
    ens sorted_by(r, ws) == true;
{
    match ws {
        nil => {}
        cons(w, ws0) => {
            all_thr_at(r, ys, ws, w);
            order_asym(r, ys, w, w);
            thr_below(r, w, ws0);
            all_thr_tail(r, ys, w, ws0);
            thr_sorted(r, ys, ws0);
        }
    }
}
// sort9_optimal's network, for the threshold y: the bits of its output are sorted (a propositional fact about the network).
lem thr9<t>(r: fix(t, t, bool), vs: list<t>, x0: t, x1: t, x2: t, x3: t, x4: t, x5: t, x6: t, x7: t, x8: t, a1: t, b1: t, a2: t, b2: t, a3: t, b3: t, a4: t, b4: t, a5: t, b5: t, a6: t, b6: t, a7: t, b7: t, a8: t, b8: t, a9: t, b9: t, a10: t, b10: t, a11: t, b11: t, a12: t, b12: t, a13: t, b13: t, a14: t, b14: t, a15: t, b15: t, a16: t, b16: t, a17: t, b17: t, a18: t, b18: t, a19: t, b19: t, a20: t, b20: t, a21: t, b21: t, a22: t, b22: t, a23: t, b23: t, a24: t, b24: t, a25: t, b25: t, y: t)
    req pmem(y, vs) && cx_bits(r, x0, x3, a1, b1, vs) && cx_bits(r, x1, x7, a2, b2, vs) && cx_bits(r, x2, x5, a3, b3, vs) && cx_bits(r, x4, x8, a4, b4, vs) && cx_bits(r, a1, b2, a5, b5, vs) && cx_bits(r, a3, a4, a6, b6, vs) && cx_bits(r, b1, b4, a7, b7, vs) && cx_bits(r, b3, x6, a8, b8, vs) && cx_bits(r, a5, a6, a9, b9, vs) && cx_bits(r, a2, a7, a10, b10, vs) && cx_bits(r, b6, a8, a11, b11, vs) && cx_bits(r, b5, b7, a12, b12, vs) && cx_bits(r, a10, a11, a13, b13, vs) && cx_bits(r, b10, b8, a14, b14, vs) && cx_bits(r, b11, a12, a15, b15, vs) && cx_bits(r, a9, a13, a16, b16, vs) && cx_bits(r, b9, b13, a17, b17, vs) && cx_bits(r, a14, a15, a18, b18, vs) && cx_bits(r, b14, b12, a19, b19, vs) && cx_bits(r, a17, a18, a20, b20, vs) && cx_bits(r, b17, b18, a21, b21, vs) && cx_bits(r, a19, b15, a22, b22, vs) && cx_bits(r, b16, a20, a23, b23, vs) && cx_bits(r, b20, a21, a24, b24, vs) && cx_bits(r, b21, a22, a25, b25, vs);
    ens sorted01(thr_bits(r, y, cons(a16, cons(a23, cons(b23, cons(a24, cons(b24, cons(a25, cons(b25, cons(b22, cons(b19, nil))))))))))) == true;
{
    cx_bits_at(r, x0, x3, a1, b1, vs, y);
    cx_bits_at(r, x1, x7, a2, b2, vs, y);
    cx_bits_at(r, x2, x5, a3, b3, vs, y);
    cx_bits_at(r, x4, x8, a4, b4, vs, y);
    cx_bits_at(r, a1, b2, a5, b5, vs, y);
    cx_bits_at(r, a3, a4, a6, b6, vs, y);
    cx_bits_at(r, b1, b4, a7, b7, vs, y);
    cx_bits_at(r, b3, x6, a8, b8, vs, y);
    cx_bits_at(r, a5, a6, a9, b9, vs, y);
    cx_bits_at(r, a2, a7, a10, b10, vs, y);
    cx_bits_at(r, b6, a8, a11, b11, vs, y);
    cx_bits_at(r, b5, b7, a12, b12, vs, y);
    cx_bits_at(r, a10, a11, a13, b13, vs, y);
    cx_bits_at(r, b10, b8, a14, b14, vs, y);
    cx_bits_at(r, b11, a12, a15, b15, vs, y);
    cx_bits_at(r, a9, a13, a16, b16, vs, y);
    cx_bits_at(r, b9, b13, a17, b17, vs, y);
    cx_bits_at(r, a14, a15, a18, b18, vs, y);
    cx_bits_at(r, b14, b12, a19, b19, vs, y);
    cx_bits_at(r, a17, a18, a20, b20, vs, y);
    cx_bits_at(r, b17, b18, a21, b21, vs, y);
    cx_bits_at(r, a19, b15, a22, b22, vs, y);
    cx_bits_at(r, b16, a20, a23, b23, vs, y);
    cx_bits_at(r, b20, a21, a24, b24, vs, y);
    cx_bits_at(r, b21, a22, a25, b25, vs, y);
}

// sort9_optimal sorts: x0..x8 are the first cells' elements at the start, a_k and b_k the two cells after the k-th
// swap_if_less, cs_k its comparison. If r is an order on vs, every x is in vs, and each comparison fits r: the output is sorted.
lem net9_sorted<F, T>(r: fix(T, T, bool), vs: list<T>, x0: T, x1: T, x2: T, x3: T, x4: T, x5: T, x6: T, x7: T, x8: T, cs1: list<answer<F, T>>, a1: T, b1: T, cs2: list<answer<F, T>>, a2: T, b2: T, cs3: list<answer<F, T>>, a3: T, b3: T, cs4: list<answer<F, T>>, a4: T, b4: T, cs5: list<answer<F, T>>, a5: T, b5: T, cs6: list<answer<F, T>>, a6: T, b6: T, cs7: list<answer<F, T>>, a7: T, b7: T, cs8: list<answer<F, T>>, a8: T, b8: T, cs9: list<answer<F, T>>, a9: T, b9: T, cs10: list<answer<F, T>>, a10: T, b10: T, cs11: list<answer<F, T>>, a11: T, b11: T, cs12: list<answer<F, T>>, a12: T, b12: T, cs13: list<answer<F, T>>, a13: T, b13: T, cs14: list<answer<F, T>>, a14: T, b14: T, cs15: list<answer<F, T>>, a15: T, b15: T, cs16: list<answer<F, T>>, a16: T, b16: T, cs17: list<answer<F, T>>, a17: T, b17: T, cs18: list<answer<F, T>>, a18: T, b18: T, cs19: list<answer<F, T>>, a19: T, b19: T, cs20: list<answer<F, T>>, a20: T, b20: T, cs21: list<answer<F, T>>, a21: T, b21: T, cs22: list<answer<F, T>>, a22: T, b22: T, cs23: list<answer<F, T>>, a23: T, b23: T, cs24: list<answer<F, T>>, a24: T, b24: T, cs25: list<answer<F, T>>, a25: T, b25: T)
    req [_]cx_done::<F, T>(cs1, x0, x3, a1, b1) &*& [_]cx_done::<F, T>(cs2, x1, x7, a2, b2) &*& [_]cx_done::<F, T>(cs3, x2, x5, a3, b3) &*& [_]cx_done::<F, T>(cs4, x4, x8, a4, b4) &*& [_]cx_done::<F, T>(cs5, a1, b2, a5, b5) &*& [_]cx_done::<F, T>(cs6, a3, a4, a6, b6) &*& [_]cx_done::<F, T>(cs7, b1, b4, a7, b7) &*& [_]cx_done::<F, T>(cs8, b3, x6, a8, b8) &*& [_]cx_done::<F, T>(cs9, a5, a6, a9, b9) &*& [_]cx_done::<F, T>(cs10, a2, a7, a10, b10) &*& [_]cx_done::<F, T>(cs11, b6, a8, a11, b11) &*& [_]cx_done::<F, T>(cs12, b5, b7, a12, b12) &*& [_]cx_done::<F, T>(cs13, a10, a11, a13, b13) &*& [_]cx_done::<F, T>(cs14, b10, b8, a14, b14) &*& [_]cx_done::<F, T>(cs15, b11, a12, a15, b15) &*& [_]cx_done::<F, T>(cs16, a9, a13, a16, b16) &*& [_]cx_done::<F, T>(cs17, b9, b13, a17, b17) &*& [_]cx_done::<F, T>(cs18, a14, a15, a18, b18) &*& [_]cx_done::<F, T>(cs19, b14, b12, a19, b19) &*& [_]cx_done::<F, T>(cs20, a17, a18, a20, b20) &*& [_]cx_done::<F, T>(cs21, b17, b18, a21, b21) &*& [_]cx_done::<F, T>(cs22, a19, b15, a22, b22) &*& [_]cx_done::<F, T>(cs23, b16, a20, a23, b23) &*& [_]cx_done::<F, T>(cs24, b20, a21, a24, b24) &*& [_]cx_done::<F, T>(cs25, b21, a22, a25, b25);
    ens !is_Freeze(typeid(T)) || !order_on(r, vs) || !all_in(cons(x0, cons(x1, cons(x2, cons(x3, cons(x4, cons(x5, cons(x6, cons(x7, cons(x8, nil))))))))), vs) || !fits(r, cs1) || !fits(r, cs2) || !fits(r, cs3) || !fits(r, cs4) || !fits(r, cs5) || !fits(r, cs6) || !fits(r, cs7) || !fits(r, cs8) || !fits(r, cs9) || !fits(r, cs10) || !fits(r, cs11) || !fits(r, cs12) || !fits(r, cs13) || !fits(r, cs14) || !fits(r, cs15) || !fits(r, cs16) || !fits(r, cs17) || !fits(r, cs18) || !fits(r, cs19) || !fits(r, cs20) || !fits(r, cs21) || !fits(r, cs22) || !fits(r, cs23) || !fits(r, cs24) || !fits(r, cs25) || sorted_by(r, cons(a16, cons(a23, cons(b23, cons(a24, cons(b24, cons(a25, cons(b25, cons(b22, cons(b19, nil))))))))));
{
    if is_Freeze(typeid(T)) && order_on(r, vs) && all_in(cons(x0, cons(x1, cons(x2, cons(x3, cons(x4, cons(x5, cons(x6, cons(x7, cons(x8, nil))))))))), vs) && fits(r, cs1) && fits(r, cs2) && fits(r, cs3) && fits(r, cs4) && fits(r, cs5) && fits(r, cs6) && fits(r, cs7) && fits(r, cs8) && fits(r, cs9) && fits(r, cs10) && fits(r, cs11) && fits(r, cs12) && fits(r, cs13) && fits(r, cs14) && fits(r, cs15) && fits(r, cs16) && fits(r, cs17) && fits(r, cs18) && fits(r, cs19) && fits(r, cs20) && fits(r, cs21) && fits(r, cs22) && fits(r, cs23) && fits(r, cs24) && fits(r, cs25) {
        cx_step::<F, T>(r, vs, cs1, x0, x3, a1, b1);
        cx_step::<F, T>(r, vs, cs2, x1, x7, a2, b2);
        cx_step::<F, T>(r, vs, cs3, x2, x5, a3, b3);
        cx_step::<F, T>(r, vs, cs4, x4, x8, a4, b4);
        cx_step::<F, T>(r, vs, cs5, a1, b2, a5, b5);
        cx_step::<F, T>(r, vs, cs6, a3, a4, a6, b6);
        cx_step::<F, T>(r, vs, cs7, b1, b4, a7, b7);
        cx_step::<F, T>(r, vs, cs8, b3, x6, a8, b8);
        cx_step::<F, T>(r, vs, cs9, a5, a6, a9, b9);
        cx_step::<F, T>(r, vs, cs10, a2, a7, a10, b10);
        cx_step::<F, T>(r, vs, cs11, b6, a8, a11, b11);
        cx_step::<F, T>(r, vs, cs12, b5, b7, a12, b12);
        cx_step::<F, T>(r, vs, cs13, a10, a11, a13, b13);
        cx_step::<F, T>(r, vs, cs14, b10, b8, a14, b14);
        cx_step::<F, T>(r, vs, cs15, b11, a12, a15, b15);
        cx_step::<F, T>(r, vs, cs16, a9, a13, a16, b16);
        cx_step::<F, T>(r, vs, cs17, b9, b13, a17, b17);
        cx_step::<F, T>(r, vs, cs18, a14, a15, a18, b18);
        cx_step::<F, T>(r, vs, cs19, b14, b12, a19, b19);
        cx_step::<F, T>(r, vs, cs20, a17, a18, a20, b20);
        cx_step::<F, T>(r, vs, cs21, b17, b18, a21, b21);
        cx_step::<F, T>(r, vs, cs22, a19, b15, a22, b22);
        cx_step::<F, T>(r, vs, cs23, b16, a20, a23, b23);
        cx_step::<F, T>(r, vs, cs24, b20, a21, a24, b24);
        cx_step::<F, T>(r, vs, cs25, b21, a22, a25, b25);
        let ws = cons(a16, cons(a23, cons(b23, cons(a24, cons(b24, cons(a25, cons(b25, cons(b22, cons(b19, nil)))))))));
        all_in_self(ws);
        order1_sub(r, ws, ws, vs);
        thr9(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a16);
        thr9(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a23);
        thr9(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, b23);
        thr9(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a24);
        thr9(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, b24);
        thr9(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a25);
        thr9(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, b25);
        thr9(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, b22);
        thr9(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, b19);
        thr_sorted(r, ws, ws);
    }
}

// sort13_optimal's network, for the threshold y: the bits of its output are sorted (a propositional fact about the network).
lem thr13<t>(r: fix(t, t, bool), vs: list<t>, x0: t, x1: t, x2: t, x3: t, x4: t, x5: t, x6: t, x7: t, x8: t, x9: t, x10: t, x11: t, x12: t, a1: t, b1: t, a2: t, b2: t, a3: t, b3: t, a4: t, b4: t, a5: t, b5: t, a6: t, b6: t, a7: t, b7: t, a8: t, b8: t, a9: t, b9: t, a10: t, b10: t, a11: t, b11: t, a12: t, b12: t, a13: t, b13: t, a14: t, b14: t, a15: t, b15: t, a16: t, b16: t, a17: t, b17: t, a18: t, b18: t, a19: t, b19: t, a20: t, b20: t, a21: t, b21: t, a22: t, b22: t, a23: t, b23: t, a24: t, b24: t, a25: t, b25: t, a26: t, b26: t, a27: t, b27: t, a28: t, b28: t, a29: t, b29: t, a30: t, b30: t, a31: t, b31: t, a32: t, b32: t, a33: t, b33: t, a34: t, b34: t, a35: t, b35: t, a36: t, b36: t, a37: t, b37: t, a38: t, b38: t, a39: t, b39: t, a40: t, b40: t, a41: t, b41: t, a42: t, b42: t, a43: t, b43: t, a44: t, b44: t, a45: t, b45: t, y: t)
    req pmem(y, vs) && cx_bits(r, x0, x12, a1, b1, vs) && cx_bits(r, x1, x10, a2, b2, vs) && cx_bits(r, x2, x9, a3, b3, vs) && cx_bits(r, x3, x7, a4, b4, vs) && cx_bits(r, x5, x11, a5, b5, vs) && cx_bits(r, x6, x8, a6, b6, vs) && cx_bits(r, a2, a6, a7, b7, vs) && cx_bits(r, a3, a4, a8, b8, vs) && cx_bits(r, x4, b5, a9, b9, vs) && cx_bits(r, b4, b3, a10, b10, vs) && cx_bits(r, b6, b2, a11, b11, vs) && cx_bits(r, a1, a9, a12, b12, vs) && cx_bits(r, a7, a8, a13, b13, vs) && cx_bits(r, b8, b7, a14, b14, vs) && cx_bits(r, a10, a11, a15, b15, vs) && cx_bits(r, b10, b11, a16, b16, vs) && cx_bits(r, b9, b1, a17, b17, vs) && cx_bits(r, b12, b14, a18, b18, vs) && cx_bits(r, a5, a16, a19, b19, vs) && cx_bits(r, b15, a17, a20, b20, vs) && cx_bits(r, b16, b17, a21, b21, vs) && cx_bits(r, a12, a19, a22, b22, vs) && cx_bits(r, a14, a20, a23, b23, vs) && cx_bits(r, a18, a15, a24, b24, vs) && cx_bits(r, b18, b20, a25, b25, vs) && cx_bits(r, b19, a21, a26, b26, vs) && cx_bits(r, a22, a13, a27, b27, vs) && cx_bits(r, b13, b22, a28, b28, vs) && cx_bits(r, a25, a26, a29, b29, vs) && cx_bits(r, b24, b23, a30, b30, vs) && cx_bits(r, b26, b25, a31, b31, vs) && cx_bits(r, b27, a23, a32, b32, vs) && cx_bits(r, a28, a24, a33, b33, vs) && cx_bits(r, b28, a29, a34, b34, vs) && cx_bits(r, b29, a31, a35, b35, vs) && cx_bits(r, a32, a33, a36, b36, vs) && cx_bits(r, b32, b33, a37, b37, vs) && cx_bits(r, a34, a30, a38, b38, vs) && cx_bits(r, b34, b30, a39, b39, vs) && cx_bits(r, b36, a37, a40, b40, vs) && cx_bits(r, b37, a38, a41, b41, vs) && cx_bits(r, a39, b38, a42, b42, vs) && cx_bits(r, b39, a35, a43, b43, vs) && cx_bits(r, b40, a41, a44, b44, vs) && cx_bits(r, b41, a42, a45, b45, vs);
    ens sorted01(thr_bits(r, y, cons(a27, cons(a36, cons(a40, cons(a44, cons(b44, cons(a45, cons(b45, cons(b42, cons(a43, cons(b43, cons(b35, cons(b31, cons(b21, nil))))))))))))))) == true;
{
    cx_bits_at(r, x0, x12, a1, b1, vs, y);
    cx_bits_at(r, x1, x10, a2, b2, vs, y);
    cx_bits_at(r, x2, x9, a3, b3, vs, y);
    cx_bits_at(r, x3, x7, a4, b4, vs, y);
    cx_bits_at(r, x5, x11, a5, b5, vs, y);
    cx_bits_at(r, x6, x8, a6, b6, vs, y);
    cx_bits_at(r, a2, a6, a7, b7, vs, y);
    cx_bits_at(r, a3, a4, a8, b8, vs, y);
    cx_bits_at(r, x4, b5, a9, b9, vs, y);
    cx_bits_at(r, b4, b3, a10, b10, vs, y);
    cx_bits_at(r, b6, b2, a11, b11, vs, y);
    cx_bits_at(r, a1, a9, a12, b12, vs, y);
    cx_bits_at(r, a7, a8, a13, b13, vs, y);
    cx_bits_at(r, b8, b7, a14, b14, vs, y);
    cx_bits_at(r, a10, a11, a15, b15, vs, y);
    cx_bits_at(r, b10, b11, a16, b16, vs, y);
    cx_bits_at(r, b9, b1, a17, b17, vs, y);
    cx_bits_at(r, b12, b14, a18, b18, vs, y);
    cx_bits_at(r, a5, a16, a19, b19, vs, y);
    cx_bits_at(r, b15, a17, a20, b20, vs, y);
    cx_bits_at(r, b16, b17, a21, b21, vs, y);
    cx_bits_at(r, a12, a19, a22, b22, vs, y);
    cx_bits_at(r, a14, a20, a23, b23, vs, y);
    cx_bits_at(r, a18, a15, a24, b24, vs, y);
    cx_bits_at(r, b18, b20, a25, b25, vs, y);
    cx_bits_at(r, b19, a21, a26, b26, vs, y);
    cx_bits_at(r, a22, a13, a27, b27, vs, y);
    cx_bits_at(r, b13, b22, a28, b28, vs, y);
    cx_bits_at(r, a25, a26, a29, b29, vs, y);
    cx_bits_at(r, b24, b23, a30, b30, vs, y);
    cx_bits_at(r, b26, b25, a31, b31, vs, y);
    cx_bits_at(r, b27, a23, a32, b32, vs, y);
    cx_bits_at(r, a28, a24, a33, b33, vs, y);
    cx_bits_at(r, b28, a29, a34, b34, vs, y);
    cx_bits_at(r, b29, a31, a35, b35, vs, y);
    cx_bits_at(r, a32, a33, a36, b36, vs, y);
    cx_bits_at(r, b32, b33, a37, b37, vs, y);
    cx_bits_at(r, a34, a30, a38, b38, vs, y);
    cx_bits_at(r, b34, b30, a39, b39, vs, y);
    cx_bits_at(r, b36, a37, a40, b40, vs, y);
    cx_bits_at(r, b37, a38, a41, b41, vs, y);
    cx_bits_at(r, a39, b38, a42, b42, vs, y);
    cx_bits_at(r, b39, a35, a43, b43, vs, y);
    cx_bits_at(r, b40, a41, a44, b44, vs, y);
    cx_bits_at(r, b41, a42, a45, b45, vs, y);
}

// sort13_optimal sorts: x0..x12 are the first cells' elements at the start, a_k and b_k the two cells after the k-th
// swap_if_less, cs_k its comparison. If r is an order on vs, every x is in vs, and each comparison fits r: the output is sorted.
lem net13_sorted<F, T>(r: fix(T, T, bool), vs: list<T>, x0: T, x1: T, x2: T, x3: T, x4: T, x5: T, x6: T, x7: T, x8: T, x9: T, x10: T, x11: T, x12: T, cs1: list<answer<F, T>>, a1: T, b1: T, cs2: list<answer<F, T>>, a2: T, b2: T, cs3: list<answer<F, T>>, a3: T, b3: T, cs4: list<answer<F, T>>, a4: T, b4: T, cs5: list<answer<F, T>>, a5: T, b5: T, cs6: list<answer<F, T>>, a6: T, b6: T, cs7: list<answer<F, T>>, a7: T, b7: T, cs8: list<answer<F, T>>, a8: T, b8: T, cs9: list<answer<F, T>>, a9: T, b9: T, cs10: list<answer<F, T>>, a10: T, b10: T, cs11: list<answer<F, T>>, a11: T, b11: T, cs12: list<answer<F, T>>, a12: T, b12: T, cs13: list<answer<F, T>>, a13: T, b13: T, cs14: list<answer<F, T>>, a14: T, b14: T, cs15: list<answer<F, T>>, a15: T, b15: T, cs16: list<answer<F, T>>, a16: T, b16: T, cs17: list<answer<F, T>>, a17: T, b17: T, cs18: list<answer<F, T>>, a18: T, b18: T, cs19: list<answer<F, T>>, a19: T, b19: T, cs20: list<answer<F, T>>, a20: T, b20: T, cs21: list<answer<F, T>>, a21: T, b21: T, cs22: list<answer<F, T>>, a22: T, b22: T, cs23: list<answer<F, T>>, a23: T, b23: T, cs24: list<answer<F, T>>, a24: T, b24: T, cs25: list<answer<F, T>>, a25: T, b25: T, cs26: list<answer<F, T>>, a26: T, b26: T, cs27: list<answer<F, T>>, a27: T, b27: T, cs28: list<answer<F, T>>, a28: T, b28: T, cs29: list<answer<F, T>>, a29: T, b29: T, cs30: list<answer<F, T>>, a30: T, b30: T, cs31: list<answer<F, T>>, a31: T, b31: T, cs32: list<answer<F, T>>, a32: T, b32: T, cs33: list<answer<F, T>>, a33: T, b33: T, cs34: list<answer<F, T>>, a34: T, b34: T, cs35: list<answer<F, T>>, a35: T, b35: T, cs36: list<answer<F, T>>, a36: T, b36: T, cs37: list<answer<F, T>>, a37: T, b37: T, cs38: list<answer<F, T>>, a38: T, b38: T, cs39: list<answer<F, T>>, a39: T, b39: T, cs40: list<answer<F, T>>, a40: T, b40: T, cs41: list<answer<F, T>>, a41: T, b41: T, cs42: list<answer<F, T>>, a42: T, b42: T, cs43: list<answer<F, T>>, a43: T, b43: T, cs44: list<answer<F, T>>, a44: T, b44: T, cs45: list<answer<F, T>>, a45: T, b45: T)
    req [_]cx_done::<F, T>(cs1, x0, x12, a1, b1) &*& [_]cx_done::<F, T>(cs2, x1, x10, a2, b2) &*& [_]cx_done::<F, T>(cs3, x2, x9, a3, b3) &*& [_]cx_done::<F, T>(cs4, x3, x7, a4, b4) &*& [_]cx_done::<F, T>(cs5, x5, x11, a5, b5) &*& [_]cx_done::<F, T>(cs6, x6, x8, a6, b6) &*& [_]cx_done::<F, T>(cs7, a2, a6, a7, b7) &*& [_]cx_done::<F, T>(cs8, a3, a4, a8, b8) &*& [_]cx_done::<F, T>(cs9, x4, b5, a9, b9) &*& [_]cx_done::<F, T>(cs10, b4, b3, a10, b10) &*& [_]cx_done::<F, T>(cs11, b6, b2, a11, b11) &*& [_]cx_done::<F, T>(cs12, a1, a9, a12, b12) &*& [_]cx_done::<F, T>(cs13, a7, a8, a13, b13) &*& [_]cx_done::<F, T>(cs14, b8, b7, a14, b14) &*& [_]cx_done::<F, T>(cs15, a10, a11, a15, b15) &*& [_]cx_done::<F, T>(cs16, b10, b11, a16, b16) &*& [_]cx_done::<F, T>(cs17, b9, b1, a17, b17) &*& [_]cx_done::<F, T>(cs18, b12, b14, a18, b18) &*& [_]cx_done::<F, T>(cs19, a5, a16, a19, b19) &*& [_]cx_done::<F, T>(cs20, b15, a17, a20, b20) &*& [_]cx_done::<F, T>(cs21, b16, b17, a21, b21) &*& [_]cx_done::<F, T>(cs22, a12, a19, a22, b22) &*& [_]cx_done::<F, T>(cs23, a14, a20, a23, b23) &*& [_]cx_done::<F, T>(cs24, a18, a15, a24, b24) &*& [_]cx_done::<F, T>(cs25, b18, b20, a25, b25) &*& [_]cx_done::<F, T>(cs26, b19, a21, a26, b26) &*& [_]cx_done::<F, T>(cs27, a22, a13, a27, b27) &*& [_]cx_done::<F, T>(cs28, b13, b22, a28, b28) &*& [_]cx_done::<F, T>(cs29, a25, a26, a29, b29) &*& [_]cx_done::<F, T>(cs30, b24, b23, a30, b30) &*& [_]cx_done::<F, T>(cs31, b26, b25, a31, b31) &*& [_]cx_done::<F, T>(cs32, b27, a23, a32, b32) &*& [_]cx_done::<F, T>(cs33, a28, a24, a33, b33) &*& [_]cx_done::<F, T>(cs34, b28, a29, a34, b34) &*& [_]cx_done::<F, T>(cs35, b29, a31, a35, b35) &*& [_]cx_done::<F, T>(cs36, a32, a33, a36, b36) &*& [_]cx_done::<F, T>(cs37, b32, b33, a37, b37) &*& [_]cx_done::<F, T>(cs38, a34, a30, a38, b38) &*& [_]cx_done::<F, T>(cs39, b34, b30, a39, b39) &*& [_]cx_done::<F, T>(cs40, b36, a37, a40, b40) &*& [_]cx_done::<F, T>(cs41, b37, a38, a41, b41) &*& [_]cx_done::<F, T>(cs42, a39, b38, a42, b42) &*& [_]cx_done::<F, T>(cs43, b39, a35, a43, b43) &*& [_]cx_done::<F, T>(cs44, b40, a41, a44, b44) &*& [_]cx_done::<F, T>(cs45, b41, a42, a45, b45);
    ens !is_Freeze(typeid(T)) || !order_on(r, vs) || !all_in(cons(x0, cons(x1, cons(x2, cons(x3, cons(x4, cons(x5, cons(x6, cons(x7, cons(x8, cons(x9, cons(x10, cons(x11, cons(x12, nil))))))))))))), vs) || !fits(r, cs1) || !fits(r, cs2) || !fits(r, cs3) || !fits(r, cs4) || !fits(r, cs5) || !fits(r, cs6) || !fits(r, cs7) || !fits(r, cs8) || !fits(r, cs9) || !fits(r, cs10) || !fits(r, cs11) || !fits(r, cs12) || !fits(r, cs13) || !fits(r, cs14) || !fits(r, cs15) || !fits(r, cs16) || !fits(r, cs17) || !fits(r, cs18) || !fits(r, cs19) || !fits(r, cs20) || !fits(r, cs21) || !fits(r, cs22) || !fits(r, cs23) || !fits(r, cs24) || !fits(r, cs25) || !fits(r, cs26) || !fits(r, cs27) || !fits(r, cs28) || !fits(r, cs29) || !fits(r, cs30) || !fits(r, cs31) || !fits(r, cs32) || !fits(r, cs33) || !fits(r, cs34) || !fits(r, cs35) || !fits(r, cs36) || !fits(r, cs37) || !fits(r, cs38) || !fits(r, cs39) || !fits(r, cs40) || !fits(r, cs41) || !fits(r, cs42) || !fits(r, cs43) || !fits(r, cs44) || !fits(r, cs45) || sorted_by(r, cons(a27, cons(a36, cons(a40, cons(a44, cons(b44, cons(a45, cons(b45, cons(b42, cons(a43, cons(b43, cons(b35, cons(b31, cons(b21, nil))))))))))))));
{
    if is_Freeze(typeid(T)) && order_on(r, vs) && all_in(cons(x0, cons(x1, cons(x2, cons(x3, cons(x4, cons(x5, cons(x6, cons(x7, cons(x8, cons(x9, cons(x10, cons(x11, cons(x12, nil))))))))))))), vs) && fits(r, cs1) && fits(r, cs2) && fits(r, cs3) && fits(r, cs4) && fits(r, cs5) && fits(r, cs6) && fits(r, cs7) && fits(r, cs8) && fits(r, cs9) && fits(r, cs10) && fits(r, cs11) && fits(r, cs12) && fits(r, cs13) && fits(r, cs14) && fits(r, cs15) && fits(r, cs16) && fits(r, cs17) && fits(r, cs18) && fits(r, cs19) && fits(r, cs20) && fits(r, cs21) && fits(r, cs22) && fits(r, cs23) && fits(r, cs24) && fits(r, cs25) && fits(r, cs26) && fits(r, cs27) && fits(r, cs28) && fits(r, cs29) && fits(r, cs30) && fits(r, cs31) && fits(r, cs32) && fits(r, cs33) && fits(r, cs34) && fits(r, cs35) && fits(r, cs36) && fits(r, cs37) && fits(r, cs38) && fits(r, cs39) && fits(r, cs40) && fits(r, cs41) && fits(r, cs42) && fits(r, cs43) && fits(r, cs44) && fits(r, cs45) {
        cx_step::<F, T>(r, vs, cs1, x0, x12, a1, b1);
        cx_step::<F, T>(r, vs, cs2, x1, x10, a2, b2);
        cx_step::<F, T>(r, vs, cs3, x2, x9, a3, b3);
        cx_step::<F, T>(r, vs, cs4, x3, x7, a4, b4);
        cx_step::<F, T>(r, vs, cs5, x5, x11, a5, b5);
        cx_step::<F, T>(r, vs, cs6, x6, x8, a6, b6);
        cx_step::<F, T>(r, vs, cs7, a2, a6, a7, b7);
        cx_step::<F, T>(r, vs, cs8, a3, a4, a8, b8);
        cx_step::<F, T>(r, vs, cs9, x4, b5, a9, b9);
        cx_step::<F, T>(r, vs, cs10, b4, b3, a10, b10);
        cx_step::<F, T>(r, vs, cs11, b6, b2, a11, b11);
        cx_step::<F, T>(r, vs, cs12, a1, a9, a12, b12);
        cx_step::<F, T>(r, vs, cs13, a7, a8, a13, b13);
        cx_step::<F, T>(r, vs, cs14, b8, b7, a14, b14);
        cx_step::<F, T>(r, vs, cs15, a10, a11, a15, b15);
        cx_step::<F, T>(r, vs, cs16, b10, b11, a16, b16);
        cx_step::<F, T>(r, vs, cs17, b9, b1, a17, b17);
        cx_step::<F, T>(r, vs, cs18, b12, b14, a18, b18);
        cx_step::<F, T>(r, vs, cs19, a5, a16, a19, b19);
        cx_step::<F, T>(r, vs, cs20, b15, a17, a20, b20);
        cx_step::<F, T>(r, vs, cs21, b16, b17, a21, b21);
        cx_step::<F, T>(r, vs, cs22, a12, a19, a22, b22);
        cx_step::<F, T>(r, vs, cs23, a14, a20, a23, b23);
        cx_step::<F, T>(r, vs, cs24, a18, a15, a24, b24);
        cx_step::<F, T>(r, vs, cs25, b18, b20, a25, b25);
        cx_step::<F, T>(r, vs, cs26, b19, a21, a26, b26);
        cx_step::<F, T>(r, vs, cs27, a22, a13, a27, b27);
        cx_step::<F, T>(r, vs, cs28, b13, b22, a28, b28);
        cx_step::<F, T>(r, vs, cs29, a25, a26, a29, b29);
        cx_step::<F, T>(r, vs, cs30, b24, b23, a30, b30);
        cx_step::<F, T>(r, vs, cs31, b26, b25, a31, b31);
        cx_step::<F, T>(r, vs, cs32, b27, a23, a32, b32);
        cx_step::<F, T>(r, vs, cs33, a28, a24, a33, b33);
        cx_step::<F, T>(r, vs, cs34, b28, a29, a34, b34);
        cx_step::<F, T>(r, vs, cs35, b29, a31, a35, b35);
        cx_step::<F, T>(r, vs, cs36, a32, a33, a36, b36);
        cx_step::<F, T>(r, vs, cs37, b32, b33, a37, b37);
        cx_step::<F, T>(r, vs, cs38, a34, a30, a38, b38);
        cx_step::<F, T>(r, vs, cs39, b34, b30, a39, b39);
        cx_step::<F, T>(r, vs, cs40, b36, a37, a40, b40);
        cx_step::<F, T>(r, vs, cs41, b37, a38, a41, b41);
        cx_step::<F, T>(r, vs, cs42, a39, b38, a42, b42);
        cx_step::<F, T>(r, vs, cs43, b39, a35, a43, b43);
        cx_step::<F, T>(r, vs, cs44, b40, a41, a44, b44);
        cx_step::<F, T>(r, vs, cs45, b41, a42, a45, b45);
        let ws = cons(a27, cons(a36, cons(a40, cons(a44, cons(b44, cons(a45, cons(b45, cons(b42, cons(a43, cons(b43, cons(b35, cons(b31, cons(b21, nil)))))))))))));
        all_in_self(ws);
        order1_sub(r, ws, ws, vs);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, a27);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, a36);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, a40);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, a44);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, b44);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, a45);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, b45);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, b42);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, a43);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, b43);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, b35);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, b31);
        thr13(r, vs, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8, a9, b9, a10, b10, a11, b11, a12, b12, a13, b13, a14, b14, a15, b15, a16, b16, a17, b17, a18, b18, a19, b19, a20, b20, a21, b21, a22, b22, a23, b23, a24, b24, a25, b25, a26, b26, a27, b27, a28, b28, a29, b29, a30, b30, a31, b31, a32, b32, a33, b33, a34, b34, a35, b35, a36, b36, a37, b37, a38, b38, a39, b39, a40, b40, a41, b41, a42, b42, a43, b43, a44, b44, a45, b45, b21);
        thr_sorted(r, ws, ws);
    }
}

fix list4<t>(a: t, b: t, c: t, d: t) -> list<t> { cons(a, cons(b, cons(c, cons(d, nil)))) }

// sort4_stable's output, from the pairs (a, b), (c, d) and its comparison results c3, c4, c5.
fix sort4_sel<t>(c3: bool, c4: bool, c5: bool, a: t, b: t, c: t, d: t) -> list<t> {
    list4(
        if c3 { c } else { a },
        if c5 { if c4 { d } else { if c3 { b } else { c } } } else { if c3 { a } else { if c4 { c } else { b } } },
        if c5 { if c3 { a } else { if c4 { c } else { b } } } else { if c4 { d } else { if c3 { b } else { c } } },
        if c4 { b } else { d })
}

// ... and from the four inputs and all five comparison results.
fix sort4_out<t>(c1: bool, c2: bool, c3: bool, c4: bool, c5: bool, w0: t, w1: t, w2: t, w3: t) -> list<t> {
    sort4_sel(c3, c4, c5, if c1 { w1 } else { w0 }, if c1 { w0 } else { w1 }, if c2 { w3 } else { w2 }, if c2 { w2 } else { w3 })
}

lem sort4_sel_perm<t>(c3: bool, c4: bool, c5: bool, a: t, b: t, c: t, d: t)
    req true;
    ens perm(sort4_sel(c3, c4, c5, a, b, c, d), list4(a, b, c, d)) == true;
{
    if a == b {} else {}
    if a == c {} else {}
    if a == d {} else {}
    if b == c {} else {}
    if b == d {} else {}
    if c == d {} else {}
    if c3 {} else {}
    if c4 {} else {}
    if c5 {} else {}
}

lem sort4_out_perm<t>(c1: bool, c2: bool, c3: bool, c4: bool, c5: bool, w0: t, w1: t, w2: t, w3: t)
    req true;
    ens perm(sort4_out(c1, c2, c3, c4, c5, w0, w1, w2, w3), list4(w0, w1, w2, w3)) == true;
{
    let a = if c1 { w1 } else { w0 };
    let b = if c1 { w0 } else { w1 };
    let c = if c2 { w3 } else { w2 };
    let d = if c2 { w2 } else { w3 };
    sort4_sel_perm(c3, c4, c5, a, b, c, d);
    if w0 == w1 {} else {}
    if w2 == w3 {} else {}
    if w0 == w2 {} else {}
    if w0 == w3 {} else {}
    if w1 == w2 {} else {}
    if w1 == w3 {} else {}
    if c1 {} else {}
    if c2 {} else {}
    assert perm(list4(a, b, c, d), list4(w0, w1, w2, w3)) == true;
    perm_trans(sort4_sel(c3, c4, c5, a, b, c, d), list4(a, b, c, d), list4(w0, w1, w2, w3));
}

// The calls that sort4_stable makes, by its five answers, for the inputs w0..w3.
fix sort4_calls<f, t>(f0: f, f1: f, f2: f, f3: f, f4: f, f5: f, c1: bool, c2: bool, c3: bool, c4: bool, c5: bool, w0: t, w1: t, w2: t, w3: t) -> list<answer<f, t>> {
    cons(answer(f0, w1, w0, c1, f1),
    cons(answer(f1, w3, w2, c2, f2),
    cons(answer(f2, if c2 { w3 } else { w2 }, if c1 { w1 } else { w0 }, c3, f3),
    cons(answer(f3, if c2 { w2 } else { w3 }, if c1 { w0 } else { w1 }, c4, f4),
    cons(answer(f4,
        if c4 { if c2 { w2 } else { w3 } } else { if c3 { if c1 { w0 } else { w1 } } else { if c2 { w3 } else { w2 } } },
        if c3 { if c1 { w1 } else { w0 } } else { if c4 { if c2 { w3 } else { w2 } } else { if c1 { w0 } else { w1 } } }, c5, f5),
    nil)))))
}

// sort4_stable: with a <= b and c <= d, its other three answers put the four values in order.
lem sort4_sel_sorted<t>(r: fix(t, t, bool), xs: list<t>, c3: bool, c4: bool, c5: bool, a: t, b: t, c: t, d: t)
    req order_on(r, xs) && pmem(a, xs) && pmem(b, xs) && pmem(c, xs) && pmem(d, xs) &*&
        !r(b, a) && !r(d, c) && c3 == r(c, a) && c4 == r(d, b) &*&
        c5 == r(if c4 { d } else { if c3 { b } else { c } }, if c3 { a } else { if c4 { c } else { b } });
    ens sorted_by(r, sort4_sel(c3, c4, c5, a, b, c, d)) == true;
{
    order_asym(r, xs, c, a);
    order_asym(r, xs, d, b);
    order_asym(r, xs, if c4 { d } else { if c3 { b } else { c } }, if c3 { a } else { if c4 { c } else { b } });
    order_trans(r, xs, a, b, d);
    order_trans(r, xs, a, c, d);
    order_trans(r, xs, c, d, b);
    order_trans(r, xs, c, a, b);
    if c3 {} else {}
    if c4 {} else {}
    if c5 {} else {}
}

lem sort4_out_sorted<t>(r: fix(t, t, bool), c1: bool, c2: bool, c3: bool, c4: bool, c5: bool, w0: t, w1: t, w2: t, w3: t)
    req order_on(r, list4(w0, w1, w2, w3)) == true &*& c1 == r(w1, w0) && c2 == r(w3, w2) &*&
        c3 == r(if c2 { w3 } else { w2 }, if c1 { w1 } else { w0 }) &*&
        c4 == r(if c2 { w2 } else { w3 }, if c1 { w0 } else { w1 }) &*&
        c5 == r(
            if c4 { if c2 { w2 } else { w3 } } else { if c3 { if c1 { w0 } else { w1 } } else { if c2 { w3 } else { w2 } } },
            if c3 { if c1 { w1 } else { w0 } } else { if c4 { if c2 { w3 } else { w2 } } else { if c1 { w0 } else { w1 } } });
    ens sorted_by(r, sort4_out(c1, c2, c3, c4, c5, w0, w1, w2, w3)) == true;
{
    let xs = list4(w0, w1, w2, w3);
    order_asym(r, xs, w1, w0);
    order_asym(r, xs, w3, w2);
    if c1 {} else {}
    if c2 {} else {}
    sort4_sel_sorted(r, xs, c3, c4, c5, if c1 { w1 } else { w0 }, if c1 { w0 } else { w1 }, if c2 { w3 } else { w2 }, if c2 { w2 } else { w3 });
}

// Cancelling a positive factor.
lem mul_cancel(a: i32, b: i32, s: i32)
    req a * s == b * s &*& 0 < s;
    ens a == b;
{
    if a < b {
        mul_mono_l(a + 1, b, s);
    } else if b < a {
        mul_mono_l(b + 1, a, s);
    }
}

lem mul_lt_cancel(a: i32, b: i32, s: i32)
    req a * s < b * s &*& 0 <= s;
    ens a < b;
{
    if b <= a {
        mul_mono_l(b, a, s);
    }
}

lem size_nonneg<T>(p: *T, n: i32)
    req p[..n] |-> ?xs &*& 1 <= n;
    ens p[..n] |-> xs &*& 0 <= std::mem::size_of::<T>();
{
    open array::<T>(p, n, xs);
    points_to_limits(p);
    close array::<T>(p, n, xs);
}

// array_join for one more cell, with both parts named: for a zero-sized T, p + j is p, so array_join(p) at the call site
// could take the parts in the wrong order.
lem array_snoc<T>(p: *T, j: i32, xs: list<T>, x: T)
    req array::<T>(p, j, xs) &*& array::<T>(p + j, 1, cons(x, nil));
    ens array::<T>(p, j + 1, append(xs, cons(x, nil)));
{
    array_join(p);
}

// A zero-sized T has one value only (a value is determined by its bytes), so two arrays of the same length are equal.
lem zst_arrays_eq<T>(p: *T, q: *T, n: i32)
    req p[..n] |-> ?xs &*& q[..n] |-> ?ys &*& std::mem::size_of::<T>() <= 0;
    ens p[..n] |-> xs &*& q[..n] |-> ys &*& xs == ys;
{
    open array::<T>(p, n, xs);
    open array::<T>(q, n, ys);
    if n != 0 {
        to_u8s_(p);
        assert (p as *u8)[..std::mem::size_of::<T>()] |-?-> ?bs;
        match bs { nil => {} cons(b, bs0) => {} }
        from_u8s_(p);
        to_u8s_(q);
        assert (q as *u8)[..std::mem::size_of::<T>()] |-?-> ?cs;
        match cs { nil => {} cons(c, cs0) => {} }
        from_u8s_(q);
        zst_arrays_eq(p + 1, q + 1, n - 1);
    }
    close array::<T>(p, n, xs);
    close array::<T>(q, n, ys);
}

lem zst_all_are<T>(q: *T, p: *T, n: i32)
    req p[..n] |-> ?xs &*& *q |-> ?x &*& std::mem::size_of::<T>() <= 0;
    ens p[..n] |-> xs &*& *q |-> x &*& all_are(x, xs) == true;
{
    open array::<T>(p, n, xs);
    if n != 0 {
        to_u8s_(p);
        assert (p as *u8)[..std::mem::size_of::<T>()] |-?-> ?bs;
        match bs { nil => {} cons(b, bs0) => {} }
        from_u8s_(p);
        to_u8s_(q);
        assert (q as *u8)[..std::mem::size_of::<T>()] |-?-> ?cs;
        match cs { nil => {} cons(c, cs0) => {} }
        from_u8s_(q);
        zst_all_are(q, p + 1, n - 1);
    }
    close array::<T>(p, n, xs);
}

// An array of a zero-sized T holds one value only.
lem zst_one_value<T>(p: *T, n: i32)
    req p[..n] |-> ?xs;
    ens p[..n] |-> xs &*& 0 < std::mem::size_of::<T>() || all_are(head(xs), xs);
{
    if 0 < std::mem::size_of::<T>() {} else {
        open array::<T>(p, n, xs);
        if n != 0 { zst_all_are(p, p + 1, n - 1); }
        close array::<T>(p, n, xs);
    }
}

lem one_value4<T>(p: *T)
    req p[..4] |-> ?xs;
    ens p[..4] |-> xs &*& 0 < std::mem::size_of::<T>() || nth(1, xs) == nth(0, xs) && nth(2, xs) == nth(0, xs) && nth(3, xs) == nth(0, xs);
{
    zst_one_value(p, 4);
    array_length(p);
    list4_nth(xs);
}

// insert_tail's `sift == begin`. For a T with a size, nothing is left in front. A zero-sized T has one value only, which can't be less than itself.
lem insert_at_front<T>(t: thread_id_t, p: *T, s: i32, r: fix(T, T, bool), vs: list<T>, us: list<T>, z: T, x: T, ys: list<T>, q: bool)
    req insert_seg::<T>(t, p, s, ?xs) &*& p + s == p &*& 0 < std::mem::size_of::<T>() || all_are(head(vs), vs) &*&
        (!q || vs == append(us, cons(z, nil)) && us == append(xs, cons(x, ys)) && order_on(r, vs) && sorted_by(r, us) && less_all(r, z, cons(x, ys)));
    ens insert_seg::<T>(t, p, s, xs) &*& (!q || sorted_by(r, append(xs, cons(z, cons(x, ys)))));
{
    if q {
        if 0 < std::mem::size_of::<T>() {
            mul_cancel(s, 0, std::mem::size_of::<T>());
            insert_seg_nil(p, s);
            insert_first(r, vs, us, z);
        } else {
            one_value_not_less(r, vs, us, z, xs, x, ys);
        }
    }
}

// The same for the end of insertion_sort_shift_left's loop: for a T with a size, nothing is left.
lem rest_empty<T>(p: *T, j: i32, n: i32)
    req insert_seg::<T>(?t, p + j, n - j, ?xs) &*& p + j == p + n;
    ens insert_seg::<T>(t, p + j, n - j, xs) &*& std::mem::size_of::<T>() <= 0 || xs == nil;
{
    if 0 < std::mem::size_of::<T>() {
        mul_cancel(j, n, std::mem::size_of::<T>());
        insert_seg_nil(p + j, n - j);
    }
}
// After bidirectional_merge, when k has ended: the elements are back at x, and their ownership moves to dst (see merge_lend).
// (For a zero-sized T, bidirectional_merge says nothing about the order, but then all values are equal.)
lem merge_return<T>(k: lifetime_t, t: thread_id_t, x: *T, dst: *T, vs: list<T>)
    nonghost_callers_only
    req frozen_tokens::<T>(k, t, x, vs) &*& [_]lifetime_dead_token(k) &*& pointer_within_limits(x) == true &*&
        array::<T>(dst, length(vs), ?ds) &*& std::mem::size_of::<T>() <= 0 || perm(ds, vs);
    ens array::<T>(x, length(vs), vs) &*& array::<T>(dst, length(vs), ds) &*& perm(ds, vs) == true &*& foreach(ds, own::<T>(t));
{
    unfreeze_seg(k, t, x, vs);
    if 0 < std::mem::size_of::<T>() {} else {
        zst_arrays_eq(x, dst, length(vs));
        perm_refl(vs);
    }
    foreach_perm(ds, vs);
}

// An order on vs is one on each part of it.
lem order_sub_list<t>(r: fix(t, t, bool), ws: list<t>, vs: list<t>)
    req order_on(r, vs) && all_in(ws, vs);
    ens order_on(r, ws) == true;
{
    order1_sub(r, ws, ws, vs);
}

// A zero-sized T has one value only, which an order doesn't put before itself: its elements are sorted in any order.
lem zst_sorted<T>(p: *T, n: i32, r: fix(T, T, bool), vs: list<T>)
    req p[..n] |-> ?ds &*& std::mem::size_of::<T>() <= 0 &*& perm(ds, vs) && order_on(r, vs);
    ens p[..n] |-> ds &*& sorted_by(r, ds) == true;
{
    zst_one_value(p, n);
    match ds {
        nil => {}
        cons(h, ds0) => {
            perm_pmem(ds, vs, h);
            order_asym(r, vs, h, h);
            one_value_sorted(r, h, ds);
        }
    }
}

lem drop_all<t>(n: i32, xs: list<t>)
    req n == length(xs);
    ens drop(n, xs) == nil;
{
    match xs {
        nil => {}
        cons(h, t0) => { drop_all(n - 1, t0); }
    }
}

lem take_drop_join<t>(n: i32, xs: list<t>)
    req 0 <= n &*& n <= length(xs);
    ens append(take(n, xs), drop(n, xs)) == xs;
{
    match xs {
        nil => {}
        cons(h, t0) => {
            if n != 0 {
                take_drop_join(n - 1, t0);
            }
        }
    }
}

// ---- The two halves of small_sort_general_with_scratch.

// i of the d elements at src have moved to dst. Those and the rest are together the elements us, in some order.
// If s, the part done so far is sorted by r.
pred half_state<T>(t: thread_id_t, src: *T, dst: *T, i: usize, d: usize, us: list<T>, r: fix(T, T, bool), s: bool) =
    0 <= i &*& i <= d &*&
    src[..i] |-> _ &*& insert_seg::<T>(t, src + i, d - i, ?rest) &*&
    insert_seg::<T>(t, dst, i, ?ds) &*& (dst + i)[..d - i] |-> _ &*&
    perm(append(ds, rest), us) == true &*& (!s || sorted_by(r, ds));

// If ok, and the calls cs fit r, then s. A predicate, so that the loop specs of small_sort_general_with_scratch carry no
// disjunction: with them, the prover did not finish the outer loop's body.
pred sorted_if<F, T>(r: fix(T, T, bool), ok: bool, cs: list<answer<F, T>>, s: bool) = !ok || !fits(r, cs) || s;

// After the two presorts with the calls ca and cb: each half's flag, for all the calls so far.
lem sorted_if_two<F, T>(r: fix(T, T, bool), ok: bool, ca: list<answer<F, T>>, cb: list<answer<F, T>>)
    req true;
    ens sorted_if::<F, T>(r, ok, append(ca, cb), ok && fits(r, ca)) &*& sorted_if::<F, T>(r, ok, append(ca, cb), ok && fits(r, cb));
{
    fits_append(r, ca, cb);
    close sorted_if::<F, T>(r, ok, append(ca, cb), ok && fits(r, ca));
    close sorted_if::<F, T>(r, ok, append(ca, cb), ok && fits(r, cb));
}

// More calls: if all of them fit, so did the first ones.
lem sorted_if_more<F, T>(cs: list<answer<F, T>>, ds: list<answer<F, T>>)
    req sorted_if::<F, T>(?r, ?ok, cs, ?s);
    ens sorted_if::<F, T>(r, ok, append(cs, ds), s);
{
    open sorted_if::<F, T>(r, ok, cs, s);
    fits_append(r, cs, ds);
    close sorted_if::<F, T>(r, ok, append(cs, ds), s);
}

// insert_seg_split and insert_seg_join with every length named (see raw_split).
lem iseg_split<T>(t: thread_id_t, p: *T, n: i32, i: i32)
    req insert_seg::<T>(t, p, n, ?vs) &*& 0 <= i &*& i <= n;
    ens insert_seg::<T>(t, p, i, take(i, vs)) &*& insert_seg::<T>(t, p + i, n - i, drop(i, vs)) &*& vs == append(take(i, vs), drop(i, vs));
{
    insert_seg_split(p, i);
}

lem iseg_join<T>(t: thread_id_t, p: *T, i: i32, j: i32)
    req insert_seg::<T>(t, p, i, ?xs) &*& insert_seg::<T>(t, p + i, j, ?ys);
    ens insert_seg::<T>(t, p, i + j, append(xs, ys));
{
    insert_seg_join(p);
}

// Take the first p cells of a half, for the presorting step.
lem half_open<T>(t: thread_id_t, src: *T, dst: *T, d: usize, p: usize)
    req insert_seg::<T>(t, src, d, ?us) &*& dst[..d] |-> _ &*& 0 <= p &*& p <= d;
    ens src[..p] |-> take(p, us) &*& foreach(take(p, us), own::<T>(t)) &*& insert_seg::<T>(t, src + p, d - p, drop(p, us)) &*&
        dst[..p] |-> _ &*& (dst + p)[..d - p] |-> _ &*& length(us) == d &*&
        pointer_within_limits(src) == true &*& pointer_within_limits(dst) == true;
{
    open insert_seg::<T>(t, src, d, us);
    array_split(src, p);
    foreach_split(us, own::<T>(t), p);
    close insert_seg::<T>(t, src + p, d - p, drop(p, us));
    array__split(dst, p);
}

// The foreach comes first: it says which array at dst is meant. (For a zero-sized T, the extra scratch space can have the same
// address and length.)
lem half_close<T>(t: thread_id_t, src: *T, dst: *T, d: usize, p: usize, us: list<T>, r: fix(T, T, bool), s: bool)
    req src[..p] |-> _ &*& insert_seg::<T>(t, src + p, d - p, drop(p, us)) &*&
        foreach(?ds, own::<T>(t)) &*& array::<T>(dst, p, ds) &*& (dst + p)[..d - p] |-> _ &*& 0 <= p &*& p <= d &*&
        length(us) == d &*& perm(ds, take(p, us)) == true &*& (!s || sorted_by(r, ds));
    ens half_state::<T>(t, src, dst, p, d, us, r, s);
{
    close insert_seg::<T>(t, dst, p, ds);
    perm_refl(drop(p, us));
    perm_append(ds, take(p, us), drop(p, us), drop(p, us));
    take_drop_join(p, us);
    close half_state::<T>(t, src, dst, p, d, us, r, s);
}

// One step of the inner loop: the first element of the rest joined ds, and insert_tail made ds1 of them.
lem half_step<t>(ds: list<t>, rest: list<t>, ds1: list<t>, us: list<t>)
    req perm(append(ds, rest), us) == true &*& 1 <= length(rest) &*& perm(ds1, append(ds, take(1, rest))) == true;
    ens perm(append(ds1, drop(1, rest)), us) == true;
{
    perm_refl(drop(1, rest));
    perm_append(ds1, append(ds, take(1, rest)), drop(1, rest), drop(1, rest));
    append_assoc(ds, take(1, rest), drop(1, rest));
    take_drop_join(1, rest);
    perm_trans(append(ds1, drop(1, rest)), append(ds, rest), us);
}

lem half_finish<T>(t: thread_id_t, src: *T, dst: *T, d: usize)
    req half_state::<T>(t, src, dst, d, d, ?us, ?r, ?s);
    ens src[..d] |-> _ &*& insert_seg::<T>(t, dst, d, ?ds) &*& perm(ds, us) == true &*& (!s || sorted_by(r, ds)) &*& length(ds) == d;
{
    open half_state::<T>(t, src, dst, d, d, us, r, s);
    assert insert_seg::<T>(t, dst, d, ?ds);
    open insert_seg::<T>(t, src + d, 0, _);
    open array::<T>(src + d, 0, _);
    open foreach(nil, own::<T>(t));
    open array_::<T>(dst + d, 0, _);
    append_nil(ds);
    open insert_seg::<T>(t, dst, d, ds);
    array_length(dst);
    close insert_seg::<T>(t, dst, d, ds);
}

// After the loop (and the odd-length step): dst's contents ds and the final consumed counts.
pred merge_done<T>(ds: list<T>, vs: list<T>, mid: i32, len: i32, lf: i32, lb: i32, rf: i32, rb: i32) =
    0 <= lf &*& 0 <= lb &*& 0 <= rf &*& 0 <= rb &*&
    perm(ds, merge_consumed(take(mid, vs), drop(mid, vs), mid, len - mid, lf, lb, rf, rb)) == true;

// The merge's consumed list after counts lf, lb (left half l) and rf, rb (right half r, of length nr).
fix merge_consumed<t>(l: list<t>, r: list<t>, mid: i32, nr: i32, lf: i32, lb: i32, rf: i32, rb: i32) -> list<t> {
    append(append(take(lf, l), drop(mid - lb, l)), append(take(rf, r), drop(nr - rb, r)))
}

// bidirectional_merge's loop state after i iterations, with consumed counts lf/rf (forward) and lb/rb (backward).
// The backward pointers are always stated in the wrapping form (one before src + (mid - lb)), so there is no case
// split when left_rev steps before the start. v2: dst's front ++ back is a permutation of the consumed cells.
pred merge_state<T>(k: lifetime_t, t: thread_id_t, src: *T, vs: list<T>, dst0: *T, len: i32, mid: i32, i: i32,
                    left: *T, right: *T, left_rev: *T, right_rev: *T, dst: *T, dst_rev: *T,
                    lf: i32, rf: i32, lb: i32, rb: i32, front: list<T>, back: list<T>) =
    [_]frozen_seg::<T>(k, t, src, vs) &*& length(vs) == len &*& 2 * mid <= len &*& len <= 2 * mid + 1 &*&
    0 <= i &*& i <= mid &*&
    0 <= lf &*& 0 <= rf &*& 0 <= lb &*& 0 <= rb &*& lf + rf == i &*& lb + rb == i &*&
    left == src + lf &*& right == src + (mid + rf) &*&
    left_rev == ptr_wrapping_sub(src + (mid - lb), 1) &*& right_rev == ptr_wrapping_sub(src + (len - rb), 1) &*&
    dst == dst0 + i &*& dst_rev == dst0 + (len - 1 - i) &*&
    dst0[..i] |-> front &*& (dst0 + i)[..len - 2 * i] |-> _ &*& (dst0 + (len - i))[..i] |-> back &*&
    perm(append(front, back),
         merge_consumed(take(mid, vs), drop(mid, vs), mid, len - mid, lf, lb, rf, rb)) == true;

lem take_take_<t>(m: i32, n: i32, xs: list<t>)
    req 0 <= m &*& m <= n;
    ens take(m, take(n, xs)) == take(m, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if m != 0 {
                take_take_(m - 1, n - 1, xs0);
            }
        }
    }
}

lem drop_take_one<t>(i: i32, xs: list<t>)
    req 0 <= i &*& i < length(xs);
    ens drop(i, take(i + 1, xs)) == cons(nth(i, xs), nil);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if i != 0 {
                drop_take_one(i - 1, xs0);
            }
        }
    }
}

lem take_snoc<t>(j: i32, xs: list<t>)
    req 0 <= j &*& j < length(xs);
    ens append(take(j, xs), cons(nth(j, xs), nil)) == take(j + 1, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if j != 0 {
                take_snoc(j - 1, xs0);
            }
        }
    }
}

lem array__limits_at<T>(p: *T, n: i32, j: i32)
    req [?f]array_::<T>(p, n, ?vs) &*& 0 <= j &*& j <= n;
    ens [f]array_::<T>(p, n, vs) &*& pointer_within_limits(p + j) == true;
{
    open [f]array_::<T>(p, n, vs);
    if j != 0 {
        array__limits_at::<T>(p + 1, n - 1, j - 1);
    }
    close [f]array_::<T>(p, n, vs);
}

// ---- bidirectional_merge puts the elements in order. All proved.
// The front part of dst is sorted, and none of it is greater than what the forward pointers have left. The back part is sorted,
// and none of what the backward pointers have left is greater than any of it. After the final check, the forward pointers have
// left exactly what the backward pointers took, so front ++ back is sorted.
// No element of ys is greater than b.
fix above_all<t>(r: fix(t, t, bool), b: t, ys: list<t>) -> bool {
    match ys {
        nil => true,
        cons(y, ys0) => !r(b, y) && above_all(r, b, ys0)
    }
}

// No element of xs is greater than an element of ys.
fix le_all<t>(r: fix(t, t, bool), xs: list<t>, ys: list<t>) -> bool {
    match xs {
        nil => true,
        cons(x, xs0) => below_all(r, x, ys) && le_all(r, xs0, ys)
    }
}

lem pmem_nth<t>(xs: list<t>, i: i32)
    req 0 <= i && i < length(xs);
    ens pmem(nth(i, xs), xs) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { if i != 0 { pmem_nth(xs0, i - 1); } }
    }
}

lem pmem_append<t>(x: t, xs: list<t>, ys: list<t>)
    req true;
    ens pmem(x, append(xs, ys)) == (pmem(x, xs) || pmem(x, ys));
{
    match xs {
        nil => {}
        cons(h, xs0) => { pmem_append(x, xs0, ys); }
    }
}

lem all_in_app_l<t>(xs: list<t>, ys: list<t>, zs: list<t>)
    req all_in(xs, ys) == true;
    ens all_in(xs, append(ys, zs)) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { pmem_append(h, ys, zs); all_in_app_l(xs0, ys, zs); }
    }
}

lem all_in_app_r<t>(xs: list<t>, ys: list<t>, zs: list<t>)
    req all_in(xs, zs) == true;
    ens all_in(xs, append(ys, zs)) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { pmem_append(h, ys, zs); all_in_app_r(xs0, ys, zs); }
    }
}

lem all_in_append_mono<t>(a: list<t>, b: list<t>, c: list<t>, d: list<t>)
    req all_in(a, c) && all_in(b, d);
    ens all_in(append(a, b), append(c, d)) == true;
{
    all_in_app_l(a, c, d);
    all_in_app_r(b, c, d);
    all_in_append(a, b, append(c, d));
}

lem all_in_trans<t>(xs: list<t>, ys: list<t>, zs: list<t>)
    req all_in(xs, ys) && all_in(ys, zs);
    ens all_in(xs, zs) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { all_in_at(ys, zs, h); all_in_trans(xs0, ys, zs); }
    }
}

lem all_in_take<t>(n: i32, xs: list<t>)
    req true;
    ens all_in(take(n, xs), xs) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => {
            if n != 0 { all_in_take(n - 1, xs0); all_in_cons(take(n - 1, xs0), h, xs0); }
        }
    }
}

lem all_in_drop<t>(n: i32, xs: list<t>)
    req true;
    ens all_in(drop(n, xs), xs) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => {
            if n != 0 { all_in_drop(n - 1, xs0); all_in_cons(drop(n - 1, xs0), h, xs0); } else { all_in_self(xs); }
        }
    }
}

lem all_in_take_mono<t>(m: i32, n: i32, xs: list<t>)
    req 0 <= m && m <= n;
    ens all_in(take(m, xs), take(n, xs)) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => {
            if m != 0 { all_in_take_mono(m - 1, n - 1, xs0); all_in_cons(take(m - 1, xs0), h, take(n - 1, xs0)); }
        }
    }
}

lem all_in_drop_mono<t>(m: i32, n: i32, xs: list<t>)
    req 0 <= m && m <= n;
    ens all_in(drop(n, xs), drop(m, xs)) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => {
            if m != 0 { all_in_drop_mono(m - 1, n - 1, xs0); } else { all_in_drop(n, xs); }
        }
    }
}

lem below_all_append<t>(r: fix(t, t, bool), x: t, ys: list<t>, zs: list<t>)
    req true;
    ens below_all(r, x, append(ys, zs)) == (below_all(r, x, ys) && below_all(r, x, zs));
{
    match ys {
        nil => {}
        cons(h, ys0) => { below_all_append(r, x, ys0, zs); }
    }
}

lem above_all_append<t>(r: fix(t, t, bool), b: t, ys: list<t>, zs: list<t>)
    req true;
    ens above_all(r, b, append(ys, zs)) == (above_all(r, b, ys) && above_all(r, b, zs));
{
    match ys {
        nil => {}
        cons(h, ys0) => { above_all_append(r, b, ys0, zs); }
    }
}

lem le_all_append_l<t>(r: fix(t, t, bool), xs: list<t>, ys: list<t>, zs: list<t>)
    req true;
    ens le_all(r, append(xs, ys), zs) == (le_all(r, xs, zs) && le_all(r, ys, zs));
{
    match xs {
        nil => {}
        cons(h, xs0) => { le_all_append_l(r, xs0, ys, zs); }
    }
}

lem le_all_nil_r<t>(r: fix(t, t, bool), xs: list<t>)
    req true;
    ens le_all(r, xs, nil) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { le_all_nil_r(r, xs0); }
    }
}

// What bidirectional_merge's loop keeps: front and back sorted, front not greater than what the forward pointers have left (at lf
// in l and rf in rr), what the backward ones have left (the first nl of l and nr of rr) not greater than back, and back taken from
// the rest.
fix merge_sorted_so_far<t>(r: fix(t, t, bool), l: list<t>, rr: list<t>, front: list<t>, back: list<t>, lf: i32, rf: i32, nl: i32, nr: i32) -> bool {
    sorted_by(r, front) && le_all(r, front, append(drop(lf, l), drop(rf, rr))) &&
    sorted_by(r, back) && le_all(r, append(take(nl, l), take(nr, rr)), back) && all_in(back, append(drop(nl, l), drop(nr, rr)))
}

lem le_all_cons_r<t>(r: fix(t, t, bool), xs: list<t>, b: t, ys: list<t>)
    req true;
    ens le_all(r, xs, cons(b, ys)) == (above_all(r, b, xs) && le_all(r, xs, ys));
{
    match xs {
        nil => {}
        cons(h, xs0) => { le_all_cons_r(r, xs0, b, ys); }
    }
}

lem below_all_sub<t>(r: fix(t, t, bool), x: t, ys: list<t>, zs: list<t>)
    req below_all(r, x, zs) && all_in(ys, zs);
    ens below_all(r, x, ys) == true;
{
    match ys {
        nil => {}
        cons(h, ys0) => { below_all_at(r, x, zs, h); below_all_sub(r, x, ys0, zs); }
    }
}

lem le_all_sub<t>(r: fix(t, t, bool), xs: list<t>, ys: list<t>, zs: list<t>)
    req le_all(r, xs, zs) && all_in(ys, zs);
    ens le_all(r, xs, ys) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { below_all_sub(r, h, ys, zs); le_all_sub(r, xs0, ys, zs); }
    }
}

lem le_all_at<t>(r: fix(t, t, bool), xs: list<t>, ys: list<t>, x: t)
    req le_all(r, xs, ys) && pmem(x, xs);
    ens below_all(r, x, ys) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { if h != x { le_all_at(r, xs0, ys, x); } }
    }
}

lem le_all_sub_l<t>(r: fix(t, t, bool), ws: list<t>, xs: list<t>, ys: list<t>)
    req le_all(r, xs, ys) && all_in(ws, xs);
    ens le_all(r, ws, ys) == true;
{
    match ws {
        nil => {}
        cons(h, ws0) => { le_all_at(r, xs, ys, h); le_all_sub_l(r, ws0, xs, ys); }
    }
}

lem sorted_append<t>(r: fix(t, t, bool), xs: list<t>, ys: list<t>)
    req true;
    ens sorted_by(r, append(xs, ys)) == (sorted_by(r, xs) && sorted_by(r, ys) && le_all(r, xs, ys));
{
    match xs {
        nil => {}
        cons(h, xs0) => { below_all_append(r, h, xs0, ys); sorted_append(r, xs0, ys); }
    }
}

lem below_all_trans<t>(r: fix(t, t, bool), vs: list<t>, x: t, y: t, ys: list<t>)
    req order_on(r, vs) && pmem(x, vs) && pmem(y, vs) && all_in(ys, vs) && !r(y, x) && below_all(r, y, ys);
    ens below_all(r, x, ys) == true;
{
    match ys {
        nil => {}
        cons(z, ys0) => { order_trans(r, vs, x, y, z); below_all_trans(r, vs, x, y, ys0); }
    }
}

lem above_all_trans<t>(r: fix(t, t, bool), vs: list<t>, b: t, y: t, ys: list<t>)
    req order_on(r, vs) && pmem(b, vs) && pmem(y, vs) && all_in(ys, vs) && !r(b, y) && above_all(r, y, ys);
    ens above_all(r, b, ys) == true;
{
    match ys {
        nil => {}
        cons(g, ys0) => { order_trans(r, vs, g, y, b); above_all_trans(r, vs, b, y, ys0); }
    }
}

// In a sorted list, no later element is less than the one at i, and no earlier one is greater.
lem sorted_drop_below<t>(r: fix(t, t, bool), xs: list<t>, i: i32)
    req sorted_by(r, xs) && 0 <= i && i < length(xs);
    ens below_all(r, nth(i, xs), drop(i + 1, xs)) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => { if i != 0 { sorted_drop_below(r, xs0, i - 1); } }
    }
}

lem sorted_take_above<t>(r: fix(t, t, bool), xs: list<t>, i: i32)
    req sorted_by(r, xs) && 0 <= i && i < length(xs);
    ens above_all(r, nth(i, xs), take(i, xs)) == true;
{
    match xs {
        nil => {}
        cons(h, xs0) => {
            if i != 0 {
                sorted_take_above(r, xs0, i - 1);
                pmem_nth(xs0, i - 1);
                below_all_at(r, h, xs0, nth(i - 1, xs0));
            }
        }
    }
}

// One step of merge_up, with the comparator's answer c for (y, x): the front stays sorted and not greater than what is left.
lem merge_fwd_step<t>(r: fix(t, t, bool), vs: list<t>, l: list<t>, rr: list<t>, front: list<t>, lf: i32, rf: i32, c: bool)
    req order_on(r, vs) && all_in(l, vs) && all_in(rr, vs) && sorted_by(r, l) && sorted_by(r, rr) &*&
        0 <= lf &*& lf < length(l) &*& 0 <= rf &*& rf < length(rr) &*&
        sorted_by(r, front) && le_all(r, front, append(drop(lf, l), drop(rf, rr))) &*&
        c == r(nth(rf, rr), nth(lf, l));
    ens sorted_by(r, append(front, cons(if c { nth(rf, rr) } else { nth(lf, l) }, nil))) &&
        le_all(r, append(front, cons(if c { nth(rf, rr) } else { nth(lf, l) }, nil)),
               append(drop(if c { lf } else { lf + 1 }, l), drop(if c { rf + 1 } else { rf }, rr)));
{
    let x = nth(lf, l);
    let y = nth(rf, rr);
    drop_n_plus_one(lf, l);
    drop_n_plus_one(rf, rr);
    let dl = drop(lf + 1, l);
    let dr = drop(rf + 1, rr);
    let old = append(cons(x, dl), cons(y, dr));
    pmem_nth(l, lf);
    pmem_nth(rr, rf);
    all_in_at(l, vs, x);
    all_in_at(rr, vs, y);
    all_in_drop(lf + 1, l);
    all_in_trans(dl, l, vs);
    all_in_drop(rf + 1, rr);
    all_in_trans(dr, rr, vs);
    sorted_drop_below(r, l, lf);
    sorted_drop_below(r, rr, rf);
    all_in_self(dl);
    all_in_self(dr);
    if c {
        order_asym(r, vs, x, y);
        below_all_trans(r, vs, y, x, dl);
        let nw = append(cons(x, dl), dr);
        below_all_append(r, y, cons(x, dl), dr);
        all_in_cons(dl, x, dl);
        all_in_cons(dr, y, dr);
        all_in_append_mono(cons(x, dl), dr, cons(x, dl), cons(y, dr));
        le_all_sub(r, front, nw, old);
        pmem_mid(cons(x, dl), y, dr);
        le_all_sub(r, front, cons(y, nil), old);
        sorted_append(r, front, cons(y, nil));
        le_all_append_l(r, front, cons(y, nil), nw);
    } else {
        below_all_trans(r, vs, x, y, dr);
        let nw = append(dl, cons(y, dr));
        below_all_append(r, x, dl, cons(y, dr));
        all_in_cons(dl, x, dl);
        all_in_cons(dr, y, dr);
        all_in_append_mono(dl, cons(y, dr), cons(x, dl), cons(y, dr));
        le_all_sub(r, front, nw, old);
        le_all_sub(r, front, cons(x, nil), old);
        sorted_append(r, front, cons(x, nil));
        le_all_append_l(r, front, cons(x, nil), nw);
    }
}

// One step of merge_down, with nl and nr elements left for the backward pointers and the answer c for (y, x), the last of each.
lem merge_bwd_step<t>(r: fix(t, t, bool), vs: list<t>, l: list<t>, rr: list<t>, back: list<t>, nl: i32, nr: i32, c: bool)
    req order_on(r, vs) && all_in(l, vs) && all_in(rr, vs) && sorted_by(r, l) && sorted_by(r, rr) &*&
        0 < nl &*& nl <= length(l) &*& 0 < nr &*& nr <= length(rr) &*&
        sorted_by(r, back) && le_all(r, append(take(nl, l), take(nr, rr)), back) &&
        all_in(back, append(drop(nl, l), drop(nr, rr))) &*&
        c == r(nth(nr - 1, rr), nth(nl - 1, l));
    ens sorted_by(r, cons(if c { nth(nl - 1, l) } else { nth(nr - 1, rr) }, back)) &&
        le_all(r, append(take(if c { nl - 1 } else { nl }, l), take(if c { nr } else { nr - 1 }, rr)),
               cons(if c { nth(nl - 1, l) } else { nth(nr - 1, rr) }, back)) &&
        all_in(cons(if c { nth(nl - 1, l) } else { nth(nr - 1, rr) }, back),
               append(drop(if c { nl - 1 } else { nl }, l), drop(if c { nr } else { nr - 1 }, rr)));
{
    let x = nth(nl - 1, l);
    let y = nth(nr - 1, rr);
    take_snoc(nl - 1, l);
    take_snoc(nr - 1, rr);
    drop_n_plus_one(nl - 1, l);
    drop_n_plus_one(nr - 1, rr);
    let tl = take(nl - 1, l);
    let tr = take(nr - 1, rr);
    let dl = drop(nl, l);
    let dr = drop(nr, rr);
    let old = append(append(tl, cons(x, nil)), append(tr, cons(y, nil)));
    pmem_nth(l, nl - 1);
    pmem_nth(rr, nr - 1);
    all_in_at(l, vs, x);
    all_in_at(rr, vs, y);
    all_in_take(nl - 1, l);
    all_in_trans(tl, l, vs);
    all_in_take(nr - 1, rr);
    all_in_trans(tr, rr, vs);
    sorted_take_above(r, l, nl - 1);
    sorted_take_above(r, rr, nr - 1);
    all_in_self(dl);
    all_in_self(dr);
    all_in_self(take(nl, l));
    all_in_self(take(nr, rr));
    pmem_append(x, tl, cons(x, nil));
    pmem_append(y, tr, cons(y, nil));
    if c {
        pmem_append(x, take(nl, l), take(nr, rr));
        le_all_at(r, old, back, x);
        all_in_cons(dl, x, dl);
        all_in_append_mono(dl, dr, cons(x, dl), dr);
        all_in_trans(back, append(dl, dr), append(cons(x, dl), dr));
        order_asym(r, vs, x, y);
        above_all_trans(r, vs, x, y, tr);
        above_all_append(r, x, tr, cons(y, nil));
        all_in_take_mono(nl - 1, nl, l);
        all_in_append_mono(tl, take(nr, rr), take(nl, l), take(nr, rr));
        le_all_sub_l(r, append(tl, take(nr, rr)), old, back);
        above_all_append(r, x, tl, take(nr, rr));
        le_all_cons_r(r, append(tl, take(nr, rr)), x, back);
    } else {
        pmem_append(y, take(nl, l), take(nr, rr));
        le_all_at(r, old, back, y);
        all_in_cons(dr, y, dr);
        all_in_append_mono(dl, dr, dl, cons(y, dr));
        all_in_trans(back, append(dl, dr), append(dl, cons(y, dr)));
        pmem_mid(dl, y, dr);
        above_all_trans(r, vs, y, x, tl);
        above_all_append(r, y, tl, cons(x, nil));
        all_in_take_mono(nr - 1, nr, rr);
        all_in_append_mono(take(nl, l), tr, take(nl, l), take(nr, rr));
        le_all_sub_l(r, append(take(nl, l), tr), old, back);
        above_all_append(r, y, take(nl, l), tr);
        le_all_cons_r(r, append(take(nl, l), tr), y, back);
    }
}

// The end of an even merge: the forward pointers have left exactly what the backward ones took.
lem merge_even_done<t>(r: fix(t, t, bool), l: list<t>, rr: list<t>, front: list<t>, back: list<t>, lf: i32, rf: i32)
    req sorted_by(r, front) && le_all(r, front, append(drop(lf, l), drop(rf, rr))) &&
        sorted_by(r, back) && all_in(back, append(drop(lf, l), drop(rf, rr)));
    ens sorted_by(r, append(front, back)) == true;
{
    le_all_sub(r, front, back, append(drop(lf, l), drop(rf, rr)));
    sorted_append(r, front, back);
}

// The end of an odd merge: the middle element o, at index lf of l (left) or rf of rr, and then as for an even merge.
lem merge_odd_done<t>(r: fix(t, t, bool), l: list<t>, rr: list<t>, front: list<t>, back: list<t>, lf: i32, rf: i32, nl: i32, nr: i32, left: bool)
    req sorted_by(r, front) && le_all(r, front, append(drop(lf, l), drop(rf, rr))) &&
        sorted_by(r, back) && le_all(r, append(take(nl, l), take(nr, rr)), back) &&
        all_in(back, append(drop(nl, l), drop(nr, rr))) &*&
        0 <= lf &*& 0 <= rf &*& nl <= length(l) &*& nr <= length(rr) &*&
        if left { lf + 1 == nl &*& rf == nr } else { lf == nl &*& rf + 1 == nr };
    ens sorted_by(r, append(append(front, cons(if left { nth(lf, l) } else { nth(rf, rr) }, nil)), back)) == true;
{
    let o = if left { nth(lf, l) } else { nth(rf, rr) };
    let rem = append(drop(lf, l), drop(rf, rr));
    if left {
        drop_n_plus_one(lf, l);
        pmem_nth(take(nl, l), lf);
        pmem_append(o, take(nl, l), take(nr, rr));
        all_in_drop_mono(lf, nl, l);
        all_in_self(drop(rf, rr));
        all_in_append_mono(drop(nl, l), drop(nr, rr), drop(lf, l), drop(rf, rr));
    } else {
        drop_n_plus_one(rf, rr);
        pmem_nth(take(nr, rr), rf);
        pmem_append(o, take(nl, l), take(nr, rr));
        pmem_mid(drop(lf, l), o, drop(rf + 1, rr));
        all_in_drop_mono(rf, nr, rr);
        all_in_self(drop(lf, l));
        all_in_append_mono(drop(nl, l), drop(nr, rr), drop(lf, l), drop(rf, rr));
    }
    le_all_at(r, append(take(nl, l), take(nr, rr)), back, o);
    all_in_trans(back, append(drop(nl, l), drop(nr, rr)), rem);
    pmem_append(o, drop(lf, l), drop(rf, rr));
    le_all_sub(r, front, cons(o, back), rem);
    sorted_append(r, front, cons(o, back));
    append_assoc(front, cons(o, nil), back);
}

lem order_sub2<t>(r: fix(t, t, bool), vs: list<t>, us: list<t>, ws: list<t>)
    req order_on(r, vs) && all_in(us, vs) && all_in(ws, us);
    ens order_on(r, ws) == true;
{
    all_in_trans(ws, us, vs);
    order_sub_list(r, ws, vs);
}

// half_close after a presort of the first p elements of us, which are some of vs, with the calls c. The order facts stay in here,
// so that the caller's proof has few of them (the prover did not finish the loops after the presort with them).
lem half_close_sorted<F, T>(t: thread_id_t, src: *T, dst: *T, d: usize, p: usize, us: list<T>, vs: list<T>, r: fix(T, T, bool), c: list<answer<F, T>>)
    req src[..p] |-> _ &*& insert_seg::<T>(t, src + p, d - p, drop(p, us)) &*&
        foreach(?ds, own::<T>(t)) &*& array::<T>(dst, p, ds) &*& (dst + p)[..d - p] |-> _ &*& 0 <= p &*& p <= d &*&
        length(us) == d &*& perm(ds, take(p, us)) == true &*& all_in(us, vs) == true &*&
        (!fits(r, c) || !order_on(r, take(p, us)) || sorted_by(r, ds));
    ens half_state::<T>(t, src, dst, p, d, us, r, order_on(r, vs) && fits(r, c));
{
    if order_on(r, vs) {
        all_in_take(p, us);
        order_sub2(r, vs, us, take(p, us));
    }
    half_close(t, src, dst, d, p, us, r, order_on(r, vs) && fits(r, c));
}

// The elements that insert_tail gets in the inner loop are some of us, so some of vs: an order on vs is one on them.
lem insert_order<t>(r: fix(t, t, bool), vs: list<t>, us: list<t>, ds: list<t>, rest: list<t>)
    req perm(append(ds, rest), us) == true &*& all_in(us, vs) == true;
    ens !order_on(r, vs) || order_on(r, append(ds, take(1, rest)));
{
    if order_on(r, vs) {
        let vt = append(ds, take(1, rest));
        all_in_self(append(ds, rest));
        all_in_perm(append(ds, rest), append(ds, rest), us);
        all_in_self(ds);
        all_in_take(1, rest);
        all_in_append_mono(ds, take(1, rest), ds, rest);
        all_in_trans(vt, append(ds, rest), us);
        order_sub2(r, vs, us, vt);
    }
}

@*/

#[inline(always)]
unsafe fn merge_up<T, F: FnMut(&T, &T) -> bool>(
    mut left_src: *const T,
    mut right_src: *const T,
    mut dst: *mut T,
    is_less: &mut F,
) -> (*const T, *const T, *mut T)
/*@
req thread_token(?t) &*& type_interp::<T>() &*& [?q]lifetime_token(?k) &*&
    lifetime_inclusion(k, lft_of_type::<T>()) == true &*& // T outlives k, as Rust requires for a &'k T
    [_]frozen_cell::<T>(k, t, left_src, ?lv) &*& [_]frozen_cell::<T>(k, t, right_src, ?rv) &*&
    pointer_within_limits(left_src + 1) == true &*& pointer_within_limits(right_src + 1) == true &*&
    pointer_within_limits(dst + 1) == true &*&
    *dst |-> _ &*& *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*& type_interp::<T>() &*& [q]lifetime_token(k) &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    result.2 == dst + 1 &*& exists::<bool>(?is_l) &*&
    // The comparator was called once, for (rv, lv), and answered !is_l.
    said::<F, T>(f0, rv, lv, !is_l, f1) == true &*&
    if is_l {
        result.0 == left_src + 1 &*& result.1 == right_src &*& *dst |-> lv
    } else {
        result.0 == left_src &*& result.1 == right_src + 1 &*& *dst |-> rv
    };
@*/
// Only the comparator can panic. Nothing has been written to dst by then, and merge_panicked gives the part of k's token back.
/*@
on_unwind_ens thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*& *dst |-> _ &*&
    merge_lent::<T>(k, q, ?rr, ?rl, ?fr, ?fl) &*& [q/2]lifetime_token(k) &*& [fr]ref_initialized::<T>(rr) &*& [fl]ref_initialized::<T>(rl);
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
        //@ open [?cl]frozen_cell::<T>(k, t, left_src, lv);
        //@ open [?cr]frozen_cell::<T>(k, t, right_src, rv);
        let is_l;
        {
            //@ let_lft 'a = k;
            //@ let rr = precreate_ref(right_src);
            //@ close cell_known::<T>(k, right_src, rv);
            //@ leak cell_known::<T>(k, right_src, rv);
            //@ cell_ref::<T>(k, t, rr);
            //@ let rl = precreate_ref(left_src);
            //@ close cell_known::<T>(k, left_src, lv);
            //@ leak cell_known::<T>(k, left_src, lv);
            //@ cell_ref::<T>(k, t, rl);
            //@ let fr = open_frac_borrow(k, ref_initialized_(rr), q/4);
            //@ open [fr]ref_initialized_::<T>(rr)();
            //@ let fl = open_frac_borrow(k, ref_initialized_(rl), q/4);
            //@ open [fl]ref_initialized_::<T>(rl)();
            //@ close_ref_own::<'a, T>(rr);
            //@ close_ref_own::<'a, T>(rl);
            //@ close_tuple_2_own::<&'a T, &'a T>(t, std_tuple_2_::<&'a T, &'a T> { 0: rr, 1: rl });
            //@ close merge_lent::<T>(k, q, rr, rl, fr, fl);
            is_l = !is_less/*@::<F, (&'a T, &'a T), 'static>@*/(&*right_src, &*left_src);
            //@ open merge_lent::<T>(k, q, rr, rl, fr, fl);
            //@ leak < <F as std::ops::FnOnce<(&'a T, &'a T)>>::Output>.own(_, _);
            //@ close [fr]ref_initialized_::<T>(rr)();
            //@ close_frac_borrow(fr, ref_initialized_(rr));
            //@ close [fl]ref_initialized_::<T>(rl)();
            //@ close_frac_borrow(fl, ref_initialized_(rl));
            //@ assert *is_less |-> ?g;
            //@ if is_l { cell_answer::<'a, F, T>(k, f0, rr, rl, false, g); } else { cell_answer::<'a, F, T>(k, f0, rr, rl, true, g); }
        }
        let src = if is_l { left_src } else { right_src };
        //@ let sv = if is_l { lv } else { rv };
        //@ let fs = open_frac_borrow(k, mk_points_to(src, sv), q/2);
        //@ open [fs]mk_points_to::<T>(src, sv)();
        //@ close [fs]array::<T>(src + 1, 0, nil);
        //@ close [fs]array::<T>(src, 1, cons(sv, nil));
        //@ close array::<T>(dst + 1, 0, nil);
        //@ close array_::<T>(dst + 1, 0, nil);
        //@ close array_::<T>(dst, 1, _);
        ptr::copy_nonoverlapping(src, dst, 1);
        //@ open [fs]array::<T>(src, 1, _);
        //@ open [fs]array::<T>(src + 1, 0, _);
        //@ open array::<T>(dst, 1, _);
        //@ open array::<T>(dst + 1, 0, _);
        //@ close [fs]mk_points_to::<T>(src, sv)();
        //@ close_frac_borrow(fs, mk_points_to(src, sv));
        right_src = right_src.add(!is_l as usize);
        left_src = left_src.add(is_l as usize);
        dst = dst.add(1);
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
req thread_token(?t) &*& type_interp::<T>() &*& [?q]lifetime_token(?k) &*&
    lifetime_inclusion(k, lft_of_type::<T>()) == true &*& // T outlives k, as Rust requires for a &'k T
    [_]frozen_cell::<T>(k, t, left_src, ?lv) &*& [_]frozen_cell::<T>(k, t, right_src, ?rv) &*&
    pointer_within_limits(dst - 1) == true &*& pointer_within_limits(dst + 1) == true &*&
    *dst |-> _ &*& *is_less |-> ?f0 &*& <F>.own(t, f0);
@*/
/*@
ens thread_token(t) &*& type_interp::<T>() &*& [q]lifetime_token(k) &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    result.2 == dst - 1 &*& exists::<bool>(?is_l) &*&
    // The comparator was called once, for (rv, lv), and answered !is_l.
    said::<F, T>(f0, rv, lv, !is_l, f1) == true &*&
    if is_l {
        result.0 == left_src &*& result.1 == ptr_wrapping_sub(right_src, 1) &*& *dst |-> rv
    } else {
        result.0 == ptr_wrapping_sub(left_src, 1) &*& result.1 == right_src &*& *dst |-> lv
    };
@*/
// As for merge_up.
/*@
on_unwind_ens thread_token(t) &*& type_interp::<T>() &*& *is_less |-> ?f1 &*& <F>.own(t, f1) &*& *dst |-> _ &*&
    merge_lent::<T>(k, q, ?rr, ?rl, ?fr, ?fl) &*& [q/2]lifetime_token(k) &*& [fr]ref_initialized::<T>(rr) &*& [fl]ref_initialized::<T>(rl);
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
        //@ open [?cl]frozen_cell::<T>(k, t, left_src, lv);
        //@ open [?cr]frozen_cell::<T>(k, t, right_src, rv);
        let is_l;
        {
            //@ let_lft 'a = k;
            //@ let rr = precreate_ref(right_src);
            //@ close cell_known::<T>(k, right_src, rv);
            //@ leak cell_known::<T>(k, right_src, rv);
            //@ cell_ref::<T>(k, t, rr);
            //@ let rl = precreate_ref(left_src);
            //@ close cell_known::<T>(k, left_src, lv);
            //@ leak cell_known::<T>(k, left_src, lv);
            //@ cell_ref::<T>(k, t, rl);
            //@ let fr = open_frac_borrow(k, ref_initialized_(rr), q/4);
            //@ open [fr]ref_initialized_::<T>(rr)();
            //@ let fl = open_frac_borrow(k, ref_initialized_(rl), q/4);
            //@ open [fl]ref_initialized_::<T>(rl)();
            //@ close_ref_own::<'a, T>(rr);
            //@ close_ref_own::<'a, T>(rl);
            //@ close_tuple_2_own::<&'a T, &'a T>(t, std_tuple_2_::<&'a T, &'a T> { 0: rr, 1: rl });
            //@ close merge_lent::<T>(k, q, rr, rl, fr, fl);
            is_l = !is_less/*@::<F, (&'a T, &'a T), 'static>@*/(&*right_src, &*left_src);
            //@ open merge_lent::<T>(k, q, rr, rl, fr, fl);
            //@ leak < <F as std::ops::FnOnce<(&'a T, &'a T)>>::Output>.own(_, _);
            //@ close [fr]ref_initialized_::<T>(rr)();
            //@ close_frac_borrow(fr, ref_initialized_(rr));
            //@ close [fl]ref_initialized_::<T>(rl)();
            //@ close_frac_borrow(fl, ref_initialized_(rl));
            //@ assert *is_less |-> ?g;
            //@ if is_l { cell_answer::<'a, F, T>(k, f0, rr, rl, false, g); } else { cell_answer::<'a, F, T>(k, f0, rr, rl, true, g); }
        }
        let src = if is_l { right_src } else { left_src };
        //@ let sv = if is_l { rv } else { lv };
        //@ let fs = open_frac_borrow(k, mk_points_to(src, sv), q/2);
        //@ open [fs]mk_points_to::<T>(src, sv)();
        //@ points_to_limits::<T>(src);
        //@ close [fs]array::<T>(src + 1, 0, nil);
        //@ close [fs]array::<T>(src, 1, cons(sv, nil));
        //@ close array::<T>(dst + 1, 0, nil);
        //@ close array_::<T>(dst + 1, 0, nil);
        //@ close array_::<T>(dst, 1, _);
        ptr::copy_nonoverlapping(src, dst, 1);
        //@ open [fs]array::<T>(src, 1, _);
        //@ open [fs]array::<T>(src + 1, 0, _);
        //@ open array::<T>(dst, 1, _);
        //@ open array::<T>(dst + 1, 0, _);
        //@ close [fs]mk_points_to::<T>(src, sv)();
        //@ close_frac_borrow(fs, mk_points_to(src, sv));
        right_src = right_src.wrapping_sub(is_l as usize);
        left_src = left_src.wrapping_sub(!is_l as usize);
        dst = dst.sub(1);
        //@ close exists::<bool>(is_l);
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
// The caller has frozen the elements for a lifetime k (merge_lend), because v is a shared slice: it never has the full permission.
req thread_token(?t) &*& t == currentThread &*& type_interp::<T>() &*& 2 <= v.len() &*&
    v.len() <= usize::MAX &*& // always true; VeriFast's ptr_len carries no usize range fact
    [_]frozen_seg::<T>(?k, t, v as *T, ?vs) &*& length(vs) == v.len() &*& [?q]lifetime_token(k) &*&
    lifetime_inclusion(k, lft_of_type::<T>()) == true &*& // T outlives k, as Rust requires for a &'k T
    dst[..v.len()] |-> _ &*& *is_less |-> ?f0 &*& <F>.own(t, f0) &*&
    exists::<fix(T, T, bool)>(?rel); // any relation, chosen by the caller
@*/
/*@
// On return (the no-panic path) dst holds a permutation of v. The elements' ownership is still with the caller (merge_return).
ens thread_token(t) &*& type_interp::<T>() &*& [q]lifetime_token(k) &*&
    dst[..v.len()] |-> ?ds &*& std::mem::size_of::<T>() <= 0 || perm(ds, vs) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    // cs: the comparator's calls. If rel fits their answers, is an order on these values, and both halves were sorted: dst is sorted.
    // (For a zero-sized T nothing is said here; all its values are equal, see merge_return.)
    exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, f1) == true &*&
    (std::mem::size_of::<T>() <= 0 || !is_Freeze(typeid(T)) || !fits(rel, cs) || !order_on(rel, vs) ||
     !sorted_by(rel, take(v.len() / 2, vs)) || !sorted_by(rel, drop(v.len() / 2, vs)) || sorted_by(rel, ds));
@*/
{
    // It helps to visualize the merge:
    //
    // Initial:
    //
    //  |dst (in dst)
    //  |left               |right
    //  v                   v
    // [xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx]
    //                     ^                   ^
    //                     |left_rev           |right_rev
    //                                         |dst_rev (in dst)
    //
    // After:
    //
    //                      |dst (in dst)
    //        |left         |           |right
    //        v             v           v
    // [xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx]
    //       ^             ^           ^
    //       |left_rev     |           |right_rev
    //                     |dst_rev (in dst)
    //
    // In each iteration one of left or right moves up one position, and one of
    // left_rev or right_rev moves down one position, whereas dst always moves
    // up one position and dst_rev always moves down one position. Assuming
    // the input was sorted and the comparison function is correctly implemented
    // at the end we will have left == left_rev + 1, and right == right_rev + 1,
    // fully consuming the input having written it to dst.

    let len = v.len();
    let src = v.as_ptr();

    let len_div_2 = len / 2;
    //@ div_rem_nonneg(len, 2);
    //@ size_nonneg_(dst, len);
    //@ assert 1 <= len_div_2 &*& 2 * len_div_2 <= len &*& len <= 2 * len_div_2 + 1;

    // SAFETY: The caller has to ensure that len >= 2.
    unsafe {
        intrinsics::assume(len_div_2 != 0); // This can avoid useless code-gen.
    }

    // SAFETY: no matter what the result of the user-provided comparison function
    // is, all 4 read pointers will always be in-bounds. Writing `dst` and `dst_rev`
    // will always be in bounds if the caller guarantees that `dst` is valid for
    // `v.len()` writes.
    unsafe {
        /*@
        {
            frozen_seg_nth(k, t, src, vs, len_div_2);
            open [_]frozen_cell::<T>(k, t, src + len_div_2, nth(len_div_2, vs));
            frozen_seg_nth(k, t, src, vs, len_div_2 - 1);
            open [_]frozen_cell::<T>(k, t, src + (len_div_2 - 1), nth(len_div_2 - 1, vs));
            frozen_seg_nth(k, t, src, vs, len - 1);
            open [_]frozen_cell::<T>(k, t, src + (len - 1), nth(len - 1, vs));
            array__limits_at(dst, len, len - 1);
            array__limits_at(dst, len, len);
        }
        @*/
        //@ let dst0 = dst;
        let mut left = src;
        let mut right = src.add(len_div_2);
        let mut dst = dst;

        let mut left_rev = src.add(len_div_2 - 1);
        let mut right_rev = src.add(len - 1);
        let mut dst_rev = dst.add(len - 1);
        /*@
        {
            ptr_wrapping_sub_in_limits(src + len_div_2, 1);
            ptr_wrapping_sub_in_limits(src + len, 1);
            close array::<T>(dst0, 0, nil);
            close array::<T>(dst0 + len, 0, nil);
            drop_all(len - len_div_2, drop(len_div_2, vs));
            close merge_state::<T>(k, t, src, vs, dst0, len, len_div_2, 0, left, right, left_rev, right_rev,
                                   dst_1, dst_rev, 0, 0, 0, 0, nil, nil);
        }
        @*/
        // The two halves, and when the order part of the contract applies.
        //@ open exists::<fix(T, T, bool)>(rel);
        //@ let mL = take(len_div_2, vs);
        //@ let mR = drop(len_div_2, vs);
        //@ let mn = len - len_div_2;
        //@ let ok = is_Freeze(typeid(T)) && order_on(rel, vs) && sorted_by(rel, mL) && sorted_by(rel, mR);
        //@ all_in_take(len_div_2, vs);
        //@ all_in_drop(len_div_2, vs);
        //@ le_all_nil_r(rel, append(take(len_div_2, mL), take(mn, mR)));
        //@ close exists::<list<answer<F, T>>>(nil);

        for _ in 0..len_div_2 {
            /*@
            req iter |-> ?r &*& r.end == len_div_2 &*& r.start <= len_div_2 &*&
                thread_token(t) &*& type_interp::<T>() &*& [q]lifetime_token(k) &*&
                *is_less |-> ?fi &*& <F>.own(t, fi) &*&
                merge_state::<T>(k, t, src, vs, dst0, len, len_div_2, r.start, left, right, left_rev, right_rev,
                                 dst_1, dst_rev, ?lf, ?rf, ?lb, ?rb, ?front, ?back) &*&
                exists::<list<answer<F, T>>>(?cs) &*& calls::<F, T>(f0, cs, fi) == true &*&
                (!ok || !fits(rel, cs) || merge_sorted_so_far(rel, mL, mR, front, back, lf, rf, len_div_2 - lb, mn - rb));
            ens iter |-> _ &*& thread_token(t) &*& type_interp::<T>() &*& [q]lifetime_token(k) &*&
                *is_less |-> ?fe &*& <F>.own(t, fe) &*&
                merge_state::<T>(k, t, src, vs, dst0, len, len_div_2, len_div_2, left, right, left_rev, right_rev,
                                 dst_1, dst_rev, ?lf2, ?rf2, ?lb2, ?rb2, ?front2, ?back2) &*&
                exists::<list<answer<F, T>>>(?cs2) &*& calls::<F, T>(f0, cs2, fe) == true &*&
                (!ok || !fits(rel, cs2) || merge_sorted_so_far(rel, mL, mR, front2, back2, lf2, rf2, len_div_2 - lb2, mn - rb2));
            @*/
            /*@
            {
                open merge_state::<T>(k, t, src, vs, dst0, len, len_div_2, r.start, left, right, left_rev, right_rev,
                                      dst_1, dst_rev, lf, rf, lb, rb, front, back);                // The four cells (their limits first, then the cells themselves for merge_up/merge_down).
                frozen_seg_nth(k, t, src, vs, lf);
                open [_]frozen_cell::<T>(k, t, src + lf, nth(lf, vs));
                frozen_seg_nth(k, t, src, vs, len_div_2 + rf);
                open [_]frozen_cell::<T>(k, t, src + (len_div_2 + rf), nth(len_div_2 + rf, vs));
                frozen_seg_nth(k, t, src, vs, len_div_2 - 1 - lb);
                open [_]frozen_cell::<T>(k, t, src + (len_div_2 - 1 - lb), nth(len_div_2 - 1 - lb, vs));
                frozen_seg_nth(k, t, src, vs, len - 1 - rb);
                open [_]frozen_cell::<T>(k, t, src + (len - 1 - rb), nth(len - 1 - rb, vs));
                // In the body lb, rb < i + 1 <= mid, so both backward pointers are in bounds.
                ptr_wrapping_sub_in_limits(src + (len_div_2 - lb), 1);
                ptr_wrapping_sub_in_limits(src + (len - rb), 1);
                frozen_seg_nth(k, t, src, vs, lf);
                frozen_seg_nth(k, t, src, vs, len_div_2 + rf);
                frozen_seg_nth(k, t, src, vs, len_div_2 - 1 - lb);
                frozen_seg_nth(k, t, src, vs, len - 1 - rb);
                // Take the first and the last cell of the gap.
                open array_::<T>(dst0 + r.start, len - 2 * r.start, _);
                array__split(dst0 + r.start + 1, len - 2 * r.start - 2);
                open array_::<T>(dst0 + r.start + 1, len - 2 * r.start - 2, ?gvs);
                close array_::<T>(dst0 + r.start + 1, len - 2 * r.start - 2, gvs);
                open array_::<T>(dst0 + r.start + 1 + (len - 2 * r.start - 2), 1, _);
                open array_::<T>(dst0 + r.start + 1 + (len - 2 * r.start - 2) + 1, 0, _);
                if len - 2 * r.start - 2 == 0 {
                    points_to__limits(dst0 + r.start);
                } else {
                    array__limits_at(dst0 + r.start + 1, len - 2 * r.start - 2, len - 2 * r.start - 3);
                }
            }
            @*/
            (left, right, dst) = merge_up(left, right, dst, is_less);
            //@ open exists::<bool>(?u1);
            //@ assert *is_less |-> ?fm;
            (left_rev, right_rev, dst_rev) = merge_down(left_rev, right_rev, dst_rev, is_less);
            //@ open exists::<bool>(?d1);
            //@ assert *is_less |-> ?fe1;
            /*@
            {
                let i = r.start;
                let av = if u1 { nth(lf, vs) } else { nth(len_div_2 + rf, vs) };
                let bv = if d1 { nth(len - 1 - rb, vs) } else { nth(len_div_2 - 1 - lb, vs) };
                // The new front cell joins the front, the new back cell joins the back.
                close array::<T>(dst0 + i + 1, 0, nil);
                close array::<T>(dst0 + i, 1, cons(av, nil));
                array_join(dst0);
                close array::<T>(dst0 + (len - 1 - i), i + 1, cons(bv, back));
                let lf1 = if u1 { lf + 1 } else { lf };
                let rf1 = if u1 { rf } else { rf + 1 };
                let lb1 = if d1 { lb } else { lb + 1 };
                let rb1 = if d1 { rb + 1 } else { rb };
                // The permutation: av joins the consumed list at the left (u1) or right boundary, then bv.
                let l0 = take(len_div_2, vs);
                let r0 = drop(len_div_2, vs);
                let nr = len - len_div_2;
                if u1 {
                    assert nth(lf, l0) == nth(lf, vs);
                    take_snoc(lf, l0);
                    append_assoc(take(lf, l0), cons(av, nil), drop(len_div_2 - lb, l0));
                    perm_ins4_12(front, back, take(lf, l0), drop(len_div_2 - lb, l0), take(rf, r0), drop(nr - rb, r0), av);
                } else {
                    nth_drop(rf, len_div_2, vs);
                    take_snoc(rf, r0);
                    append_assoc(take(rf, r0), cons(av, nil), drop(nr - rb, r0));
                    perm_ins4_34(front, back, take(lf, l0), drop(len_div_2 - lb, l0), take(rf, r0), drop(nr - rb, r0), av);
                }
                let front1 = append(front, cons(av, nil));
                if d1 {
                    nth_drop(nr - rb - 1, len_div_2, vs);
                    drop_n_plus_one(nr - rb - 1, r0);
                    perm_ins4_34(front1, back, take(lf1, l0), drop(len_div_2 - lb, l0), take(rf1, r0), drop(nr - rb, r0), bv);
                } else {
                    assert nth(len_div_2 - 1 - lb, l0) == nth(len_div_2 - 1 - lb, vs);
                    drop_n_plus_one(len_div_2 - lb - 1, l0);
                    perm_ins4_12(front1, back, take(lf1, l0), drop(len_div_2 - lb, l0), take(rf1, r0), drop(nr - rb, r0), bv);
                }
                append_assoc(front1, cons(bv, nil), back);
                close merge_state::<T>(k, t, src, vs, dst0, len, len_div_2, i + 1, left, right, left_rev, right_rev,
                                       dst_1, dst_rev, lf1, rf1, lb1, rb1, front1, cons(bv, back));
                // The two calls, and the order: merge_fwd_step for the front, merge_bwd_step for the back.
                let a1 = answer(fi, nth(len_div_2 + rf, vs), nth(lf, vs), !u1, fm);
                let a2 = answer(fm, nth(len - 1 - rb, vs), nth(len_div_2 - 1 - lb, vs), !d1, fe1);
                open exists::<list<answer<F, T>>>(cs);
                calls_append::<F, T>(f0, cs, fi, cons(a1, cons(a2, nil)), fe1);
                fits_append(rel, cs, cons(a1, cons(a2, nil)));
                let cs1 = append(cs, cons(a1, cons(a2, nil)));
                if ok && fits(rel, cs1) {
                    nth_drop(rf, len_div_2, vs);
                    nth_drop(mn - rb - 1, len_div_2, vs);
                    merge_fwd_step(rel, vs, mL, mR, front, lf, rf, !u1);
                    merge_bwd_step(rel, vs, mL, mR, back, len_div_2 - lb, mn - rb, !d1);
                }
                close exists::<list<answer<F, T>>>(cs1);
            }
            @*/
        }

        let left_end = left_rev.wrapping_add(1);
        let right_end = right_rev.wrapping_add(1);
        // (left_end == src + (mid - lb1) and right_end == src + (len - rb1), by ptr_wrapping_add_sub.)
        /*@
        open merge_state::<T>(k, t, src, vs, dst0, len, len_div_2, len_div_2, left, right, ?lr, ?rr,
                              dst_1, dst_rev, ?lf1, ?rf1, ?lb1, ?rb1, ?front1, ?back1);
        @*/
        //@ close merge_done::<T>(append(front1, back1), vs, len_div_2, len, lf1, lb1, rf1, rb1);
        //@ open exists::<list<answer<F, T>>>(?csf);

        // Odd length, so one element is left unconsumed in the input.
        if !len.is_multiple_of(2) {
            //@ open merge_done::<T>(_, vs, len_div_2, len, ?lfo, ?lbo, ?rfo, ?rbo);
            let left_nonempty = left < left_end;
            let last_src = if left_nonempty { left } else { right };
            /*@
            {
                // Both candidates are in bounds whatever the comparator did: left is at index lfo <= mid,
                // right at index mid + rfo <= 2 * mid == len - 1.
                frozen_seg_nth(k, t, src, vs, lfo);
                frozen_seg_nth(k, t, src, vs, len_div_2 + rfo);
                open [_]frozen_cell::<T>(k, t, src + lfo, nth(lfo, vs));
                open [_]frozen_cell::<T>(k, t, src + (len_div_2 + rfo), nth(len_div_2 + rfo, vs));
            }
            @*/
            //@ let sv = if left_nonempty { nth(lfo, vs) } else { nth(len_div_2 + rfo, vs) };
            //@ let fs = open_frac_borrow(k, mk_points_to(last_src, sv), q/2);
            //@ open [fs]mk_points_to::<T>(last_src, sv)();
            //@ close [fs]array::<T>(last_src + 1, 0, nil);
            //@ close [fs]array::<T>(last_src, 1, cons(sv, nil));
            // len is odd here: otherwise len == 2 * mid and len % 2 == 0.
            // (A branch on the inequality: Redux refutes len < 2 * mid + 1 here, and the other branch then carries
            // len >= 2 * mid + 1 as a fact. It cannot use len % 2 != 0 directly.)
            //@ if len < 2 * len_div_2 + 1 {} else {}
            //@ open array_::<T>(dst_1, 1, _);
            //@ close array_::<T>(dst_1 + 1, 0, nil);
            //@ close array_::<T>(dst_1, 1, _);
            ptr::copy_nonoverlapping(last_src, dst, 1);
            //@ open [fs]array::<T>(last_src, 1, _);
            //@ open [fs]array::<T>(last_src + 1, 0, _);
            //@ close [fs]mk_points_to::<T>(last_src, sv)();
            //@ close_frac_borrow(fs, mk_points_to(last_src, sv));
            left = left.add(left_nonempty as usize);
            right = right.add((!left_nonempty) as usize);
            /*@
            {
                // The middle cell joins the consumed list at the left or the right boundary.
                let l0 = take(len_div_2, vs);
                let r0 = drop(len_div_2, vs);
                let nr = len - len_div_2;
                if left_nonempty {
                    mul_lt_cancel(lfo, len_div_2 - lbo, std::mem::size_of::<T>());
                    assert nth(lfo, l0) == nth(lfo, vs);
                    take_snoc(lfo, l0);
                    append_assoc(take(lfo, l0), cons(sv, nil), drop(len_div_2 - lbo, l0));
                    perm_ins4_12(front1, back1, take(lfo, l0), drop(len_div_2 - lbo, l0), take(rfo, r0), drop(nr - rbo, r0), sv);
                    close merge_done::<T>(append(append(front1, cons(sv, nil)), back1), vs, len_div_2, len, lfo + 1, lbo, rfo, rbo);
                } else {
                    nth_drop(rfo, len_div_2, vs);
                    take_snoc(rfo, r0);
                    append_assoc(take(rfo, r0), cons(sv, nil), drop(nr - rbo, r0));
                    perm_ins4_34(front1, back1, take(lfo, l0), drop(len_div_2 - lbo, l0), take(rfo, r0), drop(nr - rbo, r0), sv);
                    close merge_done::<T>(append(append(front1, cons(sv, nil)), back1), vs, len_div_2, len, lfo, lbo, rfo + 1, rbo);
                }
                // The order, if the final check below passes: then the middle cell was the only one left.
                if ok && fits(rel, csf) &&
                    (if left_nonempty { lfo + 1 == len_div_2 - lbo && rfo == mn - rbo } else { lfo == len_div_2 - lbo && rfo + 1 == mn - rbo }) {
                    if !left_nonempty { nth_drop(rfo, len_div_2, vs); }
                    merge_odd_done(rel, mL, mR, front1, back1, lfo, rfo, len_div_2 - lbo, mn - rbo, left_nonempty);
                }
            }
            @*/
        }

        // We now should have consumed the full input exactly once. This can only fail if the
        // user-provided comparison function fails to implement a strict weak ordering. In that case
        // we panic and never access the inconsistent state in dst.
        if left != left_end || right != right_end {
            panic_on_ord_violation();
        }
        /*@
        {
            // dst: front, the middle cell (odd length) and back are all written.
            // (Even length: the empty middle and the back both start at dst0 + mid, so drop the middle first.)
            // (Split on len < 2 * mid + 1, not len == 2 * mid: the prover cannot get len == 2 * mid from len % 2 == 0.)
            // The permutation: past the check, left == left_end and right == right_end, so if size_of(T) > 0,
            // lf + lb == mid and rf + rb == len - mid: the consumed list is all of v.
            // (For a zero-sized T the check says nothing, but then all values are equal: zst_arrays_eq at the end.)
            open merge_done::<T>(?ds, vs, len_div_2, len, ?lfz, ?lbz, ?rfz, ?rbz);
            if 0 < std::mem::size_of::<T>() {
                mul_cancel(lfz, len_div_2 - lbz, std::mem::size_of::<T>());
                mul_cancel(len_div_2 + rfz, len - rbz, std::mem::size_of::<T>());
                take_drop_join(lfz, take(len_div_2, vs));
                take_drop_join(rfz, drop(len_div_2, vs));
                take_drop_join(len_div_2, vs);
                assert perm(ds, vs) == true;
                // The order, for an even length (for an odd one, see above).
                if ok && fits(rel, csf) && len < 2 * len_div_2 + 1 {
                    merge_even_done(rel, mL, mR, front1, back1, lfz, rfz);
                }
            }
            close exists::<list<answer<F, T>>>(csf);
            if len < 2 * len_div_2 + 1 {
                open array_::<T>(dst0 + len_div_2, 0, _);
                array_join(dst0);
            } else {
                // Odd length; on the even path (len % 2 == 0) this branch is infeasible.
                div_rem_nonneg_unique(len, 2, len_div_2, 1);
                array_join(dst0);
                array_join(dst0);
            }
            // (For a zero-sized T the joins above may have put dst's parts, which are all at dst0, in another order than ds:
            // merge_return, in the caller, deals with that.)
        }
        @*/
    }
}

#[cfg_attr(not(panic = "immediate-abort"), inline(never), cold)]
#[cfg_attr(panic = "immediate-abort", inline)]
fn panic_on_ord_violation() -> !
//@ req thread_token(?t) &*& t == currentThread;
//@ ens false;
// It always panics, and only that.
//@ on_unwind_ens thread_token(t);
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
//@ on_unwind_ens false; // can't panic
{
    // Heuristic that holds true on all tested 64-bit capable architectures.
    size_of::<T>() <= 8 // size_of::<u64>()
}
