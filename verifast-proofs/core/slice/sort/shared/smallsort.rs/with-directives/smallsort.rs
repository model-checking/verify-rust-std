//! This module contains a variety of sort implementations that are optimized for small lengths.

#[cfg(kani)]
use crate::kani;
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
    default fn small_sort_threshold() -> usize {
        // Optimal number of comparisons, and good perf.
        SMALL_SORT_FALLBACK_THRESHOLD
    }

    #[inline(always)]
    #[cfg_attr(
        kani,
        kani::requires(verify::contract_length::<T, F>(verify::Contract::StableDefault, v.len()) &&
            verify::input_in_domain(v, is_less) &&
            (size_of::<T>() == 0 || _scratch.len() <= SMALL_SORT_GENERAL_SCRATCH_LEN))
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(|_| verify::input_in_domain(v, is_less) &&
            verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
    )]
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
    #[cfg_attr(
        kani,
        kani::requires(verify::contract_length::<T, F>(verify::Contract::StableFreeze, v.len()) &&
            (size_of::<T>() == 0 || scratch.len() <= SMALL_SORT_GENERAL_SCRATCH_LEN) && (v.len() < 2 || scratch.len().saturating_sub(16) >= v.len()) &&
            verify::input_in_domain(v, is_less) &&
            verify::stable_scratch_capacity::<T, F>(v.len(), scratch.len()))
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), verify::scratch_frame(scratch, v.len()), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(|_| verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
    )]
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
    #[cfg_attr(
        kani,
        kani::requires(verify::contract_length::<T, F>(verify::Contract::UnstableDefault, v.len()) &&
            verify::input_in_domain(v, is_less))
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(|_| verify::input_in_domain(v, is_less) &&
            verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
    )]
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
    #[cfg_attr(
        kani,
        kani::requires(verify::contract_length::<T, F>(verify::Contract::UnstableFreeze, v.len()) &&
            verify::input_in_domain(v, is_less))
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(|_| verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
    )]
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
    #[cfg_attr(
        kani,
        kani::requires(verify::contract_length::<T, F>(verify::Contract::FreezeDefault, v.len()) &&
            verify::input_in_domain(v, is_less))
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(|_| verify::padding_preserved(v, is_less) &&
            verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
    )]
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
    #[cfg_attr(
        kani,
        kani::requires(verify::contract_length::<T, F>(verify::Contract::FreezeCopy, v.len()) &&
            verify::input_in_domain(v, is_less))
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(|_| verify::padding_preserved(v, is_less) &&
            verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
    )]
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

#[cfg_attr(
    kani,
    kani::requires(verify::contract_length::<T, F>(verify::Contract::Fallback, v.len()) &&
        verify::input_in_domain(v, is_less))
)]
#[cfg_attr(
    kani,
    kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(|_| verify::input_in_domain(v, is_less) &&
        verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
        verify::probe_count(v.as_ptr(), v.len(), is_less) ==
        old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
)]
fn small_sort_fallback<T, F: FnMut(&T, &T) -> bool>(v: &mut [T], is_less: &mut F) {
    if v.len() >= 2 {
        insertion_sort_shift_left(v, 1, is_less);
    }
}

#[cfg_attr(
    kani,
    kani::requires(verify::contract_length::<T, F>(verify::Contract::General, v.len()) &&
        verify::input_in_domain(v, is_less))
)]
#[cfg_attr(
    kani,
    kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(|_| verify::padding_preserved(v, is_less) &&
        verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
        verify::probe_count(v.as_ptr(), v.len(), is_less) ==
        old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
)]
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

#[cfg_attr(
    kani,
    kani::requires(verify::contract_length::<T, F>(verify::Contract::GeneralWithScratch, v.len()) &&
        verify::input_in_domain(v, is_less) &&
        (size_of::<T>() == 0 || scratch.len() <= SMALL_SORT_GENERAL_SCRATCH_LEN) &&
        (v.len() < 2 || scratch.len().saturating_sub(16) >= v.len()) &&
        verify::stable_scratch_capacity::<T, F>(v.len(), scratch.len()))
)]
#[cfg_attr(
    kani,
    kani::modifies(verify::block_frame(v), verify::remainder_frame(v), verify::scratch_frame(scratch, v.len()), (verify::comparator_frame::<T, F>(is_less)))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(|_| verify::padding_preserved(v, is_less) &&
        verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
        verify::probe_count(v.as_ptr(), v.len(), is_less) ==
        old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
)]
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

impl<T> Drop for CopyOnDrop<T> {
    fn drop(&mut self) {
        // SAFETY: `src` must contain `len` initialized elements, and dst must
        // be valid to write `len` elements.
        unsafe {
            ptr::copy_nonoverlapping(self.src, self.dst, self.len);
        }
    }
}

#[cfg_attr(
    kani,
    kani::requires(verify::contract_length::<T, F>(verify::Contract::Network, v.len()) &&
        verify::input_in_domain(v, is_less))
)]
#[cfg_attr(
    kani,
    kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(|_| verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
        verify::probe_count(v.as_ptr(), v.len(), is_less) ==
        old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
)]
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
#[cfg_attr(
    kani,
    kani::requires(verify::contract_length::<T, F>(verify::Contract::SwapPosition, a_pos) &&
        verify::contract_length::<T, F>(verify::Contract::SwapPosition, b_pos) &&
        verify::valid_position(v_base, a_pos) && verify::valid_position(v_base, b_pos))
)]
#[cfg_attr(
    kani,
    kani::modifies((verify::comparator_frame::<T, F>(is_less)), v_base.wrapping_add(a_pos), v_base.wrapping_add(b_pos))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(|_| !verify::orders_values::<T, F>() || verify::pair_values::<T, F>(v_base, a_pos, b_pos) ==
        verify::sorted_pair(old(verify::pair_values::<T, F>(v_base, a_pos, b_pos))))
)]
unsafe fn swap_if_less<T, F>(v_base: *mut T, a_pos: usize, b_pos: usize, is_less: &mut F)
where
    F: FnMut(&T, &T) -> bool,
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
        let should_swap = is_less(&*v_b, &*v_a);

        // This is a branchless version of swap if.
        // The equivalent code with a branch would be:
        //
        // if should_swap {
        //     ptr::swap(v_a, v_b, 1);
        // }

        // The goal is to generate cmov instructions here.
        let v_a_swap = hint::select_unpredictable(should_swap, v_b, v_a);
        let v_b_swap = hint::select_unpredictable(should_swap, v_a, v_b);

        let /*@~mut@*/ v_b_swap_tmp = ManuallyDrop::new(ptr::read(v_b_swap));
        ptr::copy(v_a_swap, v_a, 1);
        ptr::copy_nonoverlapping(&*v_b_swap_tmp, v_b, 1);
    }
}

/// Sorts the first 9 elements of `v` with a fast fixed function.
///
/// Should `is_less` generate substantial amounts of code the compiler can choose to not inline
/// `swap_if_less`. If the code of a sort impl changes so as to call this function in multiple
/// places, `#[inline(never)]` is recommended to keep binary-size in check. The current design of
/// `small_sort_network` makes sure to only call this once.
#[cfg_attr(
    kani,
    kani::requires(verify::contract_length::<T, F>(verify::Contract::Sort9, v.len()) &&
        verify::input_in_domain(v, is_less))
)]
#[cfg_attr(
    kani,
    kani::modifies((verify::comparator_frame::<T, F>(is_less)), v.as_mut_ptr().cast::<[T; 9]>())
)]
#[cfg_attr(
    kani,
    kani::ensures(|_| verify::input_in_domain(v, is_less) &&
        verify::is_sorted::<T, F>(v.as_ptr(), 9) &&
        verify::probe_count(v.as_ptr(), 9, is_less) ==
        old(verify::probe_count(v.as_ptr(), 9, is_less)))
)]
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
#[cfg_attr(
    kani,
    kani::requires(verify::contract_length::<T, F>(verify::Contract::Sort13, v.len()) &&
        verify::input_in_domain(v, is_less))
)]
#[cfg_attr(
    kani,
    kani::modifies((verify::comparator_frame::<T, F>(is_less)), v.as_mut_ptr().cast::<[T; 13]>())
)]
#[cfg_attr(
    kani,
    kani::ensures(|_| verify::input_in_domain(v, is_less) &&
        verify::is_sorted::<T, F>(v.as_ptr(), 13) &&
        verify::probe_count(v.as_ptr(), 13, is_less) ==
        old(verify::probe_count(v.as_ptr(), 13, is_less)))
)]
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

/// Sorts range [begin, tail] assuming [begin, tail) is already sorted.
///
/// # Safety
/// begin < tail and p must be valid and initialized for all begin <= p <= tail.
#[cfg_attr(
    kani,
    kani::requires(verify::valid_tail(begin, tail) &&
        verify::contract_length::<T, F>(verify::Contract::InsertTail, verify::tail_len(begin, tail)) &&
        verify::elements_initialized_and_valid(begin, verify::tail_len(begin, tail)) &&
        verify::is_sorted::<T, F>(begin, verify::tail_len(begin, tail).wrapping_sub(1)))
)]
#[cfg_attr(
    kani,
    kani::modifies(verify::output_frame(begin, verify::tail_len(begin, tail)), (verify::comparator_frame::<T, F>(is_less)))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(|_| verify::elements_initialized_and_valid(begin, verify::tail_len(begin, tail)) &&
        verify::is_sorted::<T, F>(begin, verify::tail_len(begin, tail)) &&
        verify::probe_count(begin, verify::tail_len(begin, tail), is_less) ==
        old(verify::probe_count(begin, verify::tail_len(begin, tail), is_less)))
)]
unsafe fn insert_tail<T, F: FnMut(&T, &T) -> bool>(begin: *mut T, tail: *mut T, is_less: &mut F) {
    // SAFETY: see individual comments.
    unsafe {
        // SAFETY: in-bounds as tail > begin.
        let mut sift = tail.sub(1);
        if !is_less(&*tail, &*sift) {
            return;
        }

        // SAFETY: after this read tail is never read from again, as we only ever
        // read from sift, sift < tail and we only ever decrease sift. Thus this is
        // effectively a move, not a copy. Should a panic occur, or we have found
        // the correct insertion position, gap_guard ensures the element is moved
        // back into the array.
        let /*@~mut@*/ tmp = ManuallyDrop::new(tail.read());
        let mut gap_guard = CopyOnDrop { src: &*tmp, dst: tail, len: 1 };

        loop {
            // SAFETY: we move sift into the gap (which is valid), and point the
            // gap guard destination at sift, ensuring that if a panic occurs the
            // gap is once again filled.
            ptr::copy_nonoverlapping(sift, gap_guard.dst, 1);
            gap_guard.dst = sift;

            if sift == begin {
                break;
            }

            // SAFETY: we checked that sift != begin, thus this is in-bounds.
            sift = sift.sub(1);
            if !is_less(&tmp, &*sift) {
                break;
            }
        }
        ptr::copy_nonoverlapping(gap_guard.src, gap_guard.dst, gap_guard.len);
        mem::forget(gap_guard);
    }
}

/// Sort `v` assuming `v[..offset]` is already sorted.
#[cfg_attr(
    kani,
    kani::requires(verify::contract_length::<T, F>(verify::Contract::Insertion, v.len()) &&
        verify::input_in_domain(v, is_less) &&
        verify::insertion_offset::<T, F>(v.len(), offset) &&
        verify::is_sorted::<T, F>(v.as_ptr(), offset))
)]
#[cfg_attr(
    kani,
    kani::modifies(verify::block_frame(v), verify::remainder_frame(v), (verify::comparator_frame::<T, F>(is_less)))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(|_| verify::input_in_domain(v, is_less) &&
        verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
        verify::probe_count(v.as_ptr(), v.len(), is_less) ==
        old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
)]
pub fn insertion_sort_shift_left<T, F: FnMut(&T, &T) -> bool>(
    v: &mut [T],
    offset: usize,
    is_less: &mut F,
) {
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
        let mut tail = v_base.add(offset);
        while tail != v_end {
            // SAFETY: v_base and tail are both valid pointers to elements, and
            // v_base < tail since we checked offset != 0.
            insert_tail(v_base, tail, is_less);

            // SAFETY: we checked that tail is not yet the one-past-end pointer.
            tail = tail.add(1);
        }
    }
}

/// SAFETY: The caller MUST guarantee that `v_base` is valid for 4 reads and
/// `dst` is valid for 4 writes. The result will be stored in `dst[0..4]`.
#[cfg_attr(
    kani,
    kani::requires(verify::contract_length::<T, F>(verify::Contract::Sort4, 4) &&
        crate::ub_checks::can_dereference(v_base.cast::<[T; 4]>()) &&
        crate::ub_checks::can_write(dst.cast::<[T; 4]>()) &&
        verify::disjoint(v_base, dst, 4) &&
        // SAFETY: The preceding checks establish that v_base points to four initialized elements.
        verify::input_in_domain(unsafe { slice::from_raw_parts(v_base, 4) }, is_less))
)]
#[cfg_attr(
    kani,
    kani::modifies((verify::comparator_frame::<T, F>(is_less)), verify::sort4_source_frame(v_base, is_less), dst.cast::<[T; 4]>())
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(|_| verify::elements_initialized_and_valid(dst, 4) &&
        // SAFETY: The preceding check establishes that dst contains four initialized elements.
        verify::input_in_domain(unsafe { slice::from_raw_parts(dst, 4) }, is_less) &&
        verify::is_sorted::<T, F>(dst, 4) &&
        verify::probe_count(dst, 4, is_less) ==
        old(verify::probe_count(v_base, 4, is_less)))
)]
pub unsafe fn sort4_stable<T, F: FnMut(&T, &T) -> bool>(
    v_base: *const T,
    dst: *mut T,
    is_less: &mut F,
) {
    // By limiting select to picking pointers, we are guaranteed good cmov code-gen
    // regardless of type T's size. Further this only does 5 instead of 6
    // comparisons compared to a stable transposition 4 element sorting-network,
    // and always copies each element exactly once.

    // SAFETY: all pointers have offset at most 3 from v_base and dst, and are
    // thus in-bounds by the precondition.
    unsafe {
        // Stably create two pairs a <= b and c <= d.
        let c1 = is_less(&*v_base.add(1), &*v_base);
        let c2 = is_less(&*v_base.add(3), &*v_base.add(2));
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
        let c3 = is_less(&*c, &*a);
        let c4 = is_less(&*d, &*b);
        let min = hint::select_unpredictable(c3, c, a);
        let max = hint::select_unpredictable(c4, b, d);
        let unknown_left = hint::select_unpredictable(c3, a, hint::select_unpredictable(c4, c, b));
        let unknown_right = hint::select_unpredictable(c4, d, hint::select_unpredictable(c3, b, c));

        // Sort the last two unknown elements.
        let c5 = is_less(&*unknown_right, &*unknown_left);
        let lo = hint::select_unpredictable(c5, unknown_right, unknown_left);
        let hi = hint::select_unpredictable(c5, unknown_left, unknown_right);

        ptr::copy_nonoverlapping(min, dst, 1);
        ptr::copy_nonoverlapping(lo, dst.add(1), 1);
        ptr::copy_nonoverlapping(hi, dst.add(2), 1);
        ptr::copy_nonoverlapping(max, dst.add(3), 1);
    }
}

/// SAFETY: The caller MUST guarantee that `v_base` is valid for 8 reads and
/// writes, `scratch_base` and `dst` MUST be valid for 8 writes. The result will
/// be stored in `dst[0..8]`.
#[cfg_attr(
    kani,
    kani::requires(verify::contract_length::<T, F>(verify::Contract::Sort8, 8) &&
        crate::ub_checks::can_dereference(v_base.cast::<[T; 8]>()) &&
        crate::ub_checks::can_write(dst.cast::<[T; 8]>()) &&
        crate::ub_checks::can_write(scratch_base.cast::<[T; 8]>()) &&
        verify::disjoint(v_base, scratch_base, 8) &&
        verify::disjoint(scratch_base, dst, 8) &&
        // SAFETY: The preceding checks establish that v_base points to eight initialized
        // elements.
        verify::input_in_domain(unsafe { slice::from_raw_parts(v_base, 8) }, is_less))
)]
#[cfg_attr(
    kani,
    kani::modifies((verify::comparator_frame::<T, F>(is_less)), dst.cast::<[T; 8]>(), scratch_base.cast::<[T; 8]>())
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(|_| verify::elements_initialized_and_valid(dst, 8) &&
        // SAFETY: The preceding check establishes that dst contains eight initialized elements.
        verify::input_in_domain(unsafe { slice::from_raw_parts(dst, 8) }, is_less) &&
        verify::is_sorted::<T, F>(dst, 8) &&
        verify::probe_count(dst, 8, is_less) ==
        old(verify::probe_count(v_base, 8, is_less)))
)]
unsafe fn sort8_stable<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v_base: *mut T,
    dst: *mut T,
    scratch_base: *mut T,
    is_less: &mut F,
) {
    // SAFETY: these pointers are all in-bounds by the precondition of our function.
    unsafe {
        sort4_stable(v_base, scratch_base, is_less);
        sort4_stable(v_base.add(4), scratch_base.add(4), is_less);
    }

    // SAFETY: scratch_base[0..8] is now initialized, allowing us to merge back
    // into dst.
    unsafe {
        bidirectional_merge(slice::from_raw_parts(scratch_base, 8), dst, is_less);
    }
}

#[inline(always)]
unsafe fn merge_up<T, F: FnMut(&T, &T) -> bool>(
    mut left_src: *const T,
    mut right_src: *const T,
    mut dst: *mut T,
    is_less: &mut F,
) -> (*const T, *const T, *mut T) {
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
        let is_l = !is_less(&*right_src, &*left_src);
        let src = if is_l { left_src } else { right_src };
        ptr::copy_nonoverlapping(src, dst, 1);
        right_src = right_src.add(!is_l as usize);
        left_src = left_src.add(is_l as usize);
        dst = dst.add(1);
    }

    (left_src, right_src, dst)
}

#[inline(always)]
unsafe fn merge_down<T, F: FnMut(&T, &T) -> bool>(
    mut left_src: *const T,
    mut right_src: *const T,
    mut dst: *mut T,
    is_less: &mut F,
) -> (*const T, *const T, *mut T) {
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
        let is_l = !is_less(&*right_src, &*left_src);
        let src = if is_l { right_src } else { left_src };
        ptr::copy_nonoverlapping(src, dst, 1);
        right_src = right_src.wrapping_sub(is_l as usize);
        left_src = left_src.wrapping_sub(!is_l as usize);
        dst = dst.sub(1);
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
#[cfg_attr(
    kani,
    kani::requires(verify::merge_length::<T, F>(v.len()) &&
        verify::merge_in_domain(v, is_less) &&
        verify::padding_preserved(v, is_less) &&
        verify::sorted_halves::<T, F>(v) &&
        crate::ub_checks::can_write(ptr::slice_from_raw_parts_mut(dst, v.len())) &&
        verify::disjoint(v.as_ptr(), dst, v.len()))
)]
#[cfg_attr(
    kani,
    kani::modifies(verify::output_block_frame(dst, v.len()), verify::output_remainder_frame(dst, v.len()),
        (verify::comparator_frame::<T, F>(is_less)))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(|_| verify::elements_initialized_and_valid(dst, v.len()) &&
        // SAFETY: The preceding check establishes that all v.len() output elements are
        // initialized.
        verify::padding_preserved(unsafe { slice::from_raw_parts(dst, v.len()) }, is_less) &&
        verify::is_sorted::<T, F>(dst, v.len()) &&
        verify::probe_count(dst, v.len(), is_less) ==
        old(verify::probe_count(v.as_ptr(), v.len(), is_less)))
)]
unsafe fn bidirectional_merge<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v: &[T],
    dst: *mut T,
    is_less: &mut F,
) {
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

    // SAFETY: The caller has to ensure that len >= 2.
    unsafe {
        intrinsics::assume(len_div_2 != 0); // This can avoid useless code-gen.
    }

    // SAFETY: no matter what the result of the user-provided comparison function
    // is, all 4 read pointers will always be in-bounds. Writing `dst` and `dst_rev`
    // will always be in bounds if the caller guarantees that `dst` is valid for
    // `v.len()` writes.
    unsafe {
        let mut left = src;
        let mut right = src.add(len_div_2);
        let mut dst = dst;

        let mut left_rev = src.add(len_div_2 - 1);
        let mut right_rev = src.add(len - 1);
        let mut dst_rev = dst.add(len - 1);

        for _ in 0..len_div_2 {
            (left, right, dst) = merge_up(left, right, dst, is_less);
            (left_rev, right_rev, dst_rev) = merge_down(left_rev, right_rev, dst_rev, is_less);
        }

        let left_end = left_rev.wrapping_add(1);
        let right_end = right_rev.wrapping_add(1);

        // Odd length, so one element is left unconsumed in the input.
        if !len.is_multiple_of(2) {
            let left_nonempty = left < left_end;
            let last_src = if left_nonempty { left } else { right };
            ptr::copy_nonoverlapping(last_src, dst, 1);
            left = left.add(left_nonempty as usize);
            right = right.add((!left_nonempty) as usize);
        }

        // We now should have consumed the full input exactly once. This can only fail if the
        // user-provided comparison function fails to implement a strict weak ordering. In that case
        // we panic and never access the inconsistent state in dst.
        if left != left_end || right != right_end {
            panic_on_ord_violation();
        }
    }
}

#[cfg_attr(not(panic = "immediate-abort"), inline(never), cold)]
#[cfg_attr(panic = "immediate-abort", inline)]
fn panic_on_ord_violation() -> ! {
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
pub(crate) const fn has_efficient_in_place_swap<T>() -> bool {
    // Heuristic that holds true on all tested 64-bit capable architectures.
    size_of::<T>() <= 8 // size_of::<u64>()
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    // Use bool `&` and `&=` in predicates to avoid growing short-circuit branches in CBMC DFCC.
    // The three `should_panic` harnesses diverge at the expected panic, so a cover after the call would be dead.
    use super::*;
    use crate::cell::Cell;
    use crate::num::NonZeroU8;
    use crate::sync::atomic::{AtomicU32, Ordering};
    use crate::ub_checks::{can_dereference, can_write, same_allocation};

    // CBMC's built-in MiniSat reduces peak memory for large DFCC formulas on 16 GB CI runners with KANI_JOBS=2.

    // Each ordered harness chooses an arbitrary, fixed probe. Every callee sees the same probe,
    // and counts compare entire values, including fields ignored by the ordering. Only the
    // comparators declared here can be used with the verified write frames.
    #[derive(Clone, Copy, PartialEq, Eq)]
    pub(super) enum ComparatorModel {
        External,
        Unit,
        NonCopyUnit,
        Bool,
        NonZero,
        Bits,
        BitSpike,
        BitTail,
        Tagged,
        TaggedTwoBit,
        Wide,
        Bytes17,
        LargeCopy,
        NonCopy,
        LargeNonCopy,
        Drop,
        Cell,
        MutatingCell,
        LocalBool,
    }

    pub(super) enum Contract {
        StableDefault,
        StableFreeze,
        UnstableDefault,
        UnstableFreeze,
        FreezeDefault,
        FreezeCopy,
        Fallback,
        General,
        GeneralWithScratch,
        Network,
        SwapPosition,
        Sort9,
        Sort13,
        InsertTail,
        Insertion,
        Sort4,
        Sort8,
    }

    pub(super) trait Comparator<T> {
        fn model() -> ComparatorModel;
        fn key(value: &T) -> u8;
        fn swap_tag(value: &T) -> u8;
        fn matches(&self, value: &T) -> bool;
        fn merge_length(len: usize) -> bool;
        fn input_in_domain(v: &[T]) -> bool;
    }

    impl<T, F> Comparator<T> for F {
        default fn model() -> ComparatorModel {
            ComparatorModel::External
        }

        default fn key(_: &T) -> u8 {
            0
        }

        default fn swap_tag(_: &T) -> u8 {
            0
        }

        default fn matches(&self, _: &T) -> bool {
            false
        }

        default fn merge_length(_: usize) -> bool {
            false
        }

        default fn input_in_domain(_: &[T]) -> bool {
            true
        }
    }

    pub(super) fn orders_values<T, F: Comparator<T>>() -> bool {
        !matches!(
            F::model(),
            ComparatorModel::External | ComparatorModel::LocalBool | ComparatorModel::MutatingCell
        )
    }

    // The model is selected by the concrete pair (T, F). Keep these bounds in sync with the
    // proof_for_contract fixtures. A position in SwapPosition is checked for each of a and b.
    pub(super) fn contract_length<T, F: Comparator<T>>(contract: Contract, len: usize) -> bool {
        use ComparatorModel::*;
        use Contract::*;

        match (contract, F::model()) {
            (StableDefault | UnstableDefault, Cell | MutatingCell) => {
                len <= SMALL_SORT_FALLBACK_THRESHOLD
            }
            (StableFreeze | GeneralWithScratch, Bits) => len <= 20,
            (StableFreeze | GeneralWithScratch, BitTail) => {
                matches!(len, 21..=SMALL_SORT_GENERAL_THRESHOLD)
            }
            (StableFreeze | GeneralWithScratch, Unit) => len <= SMALL_SORT_GENERAL_THRESHOLD,
            (
                StableFreeze | UnstableFreeze | FreezeDefault | General | GeneralWithScratch,
                NonCopyUnit,
            ) => len <= SMALL_SORT_GENERAL_THRESHOLD,
            (StableFreeze, Drop) => matches!(len, 2 | 8),
            (UnstableFreeze | FreezeCopy | Network, Bits) => len <= 12,
            (UnstableFreeze | FreezeCopy | Network, BitSpike) => {
                matches!(len, 13..=SMALL_SORT_NETWORK_THRESHOLD)
            }
            (UnstableFreeze | FreezeCopy | Network, Unit) => len < 18,
            (UnstableFreeze, Drop) => matches!(len, 2..=8),
            (FreezeDefault, NonCopy) => len == 8,
            (FreezeDefault, LargeNonCopy) => len <= 7,
            (FreezeCopy, Wide | Bytes17) => len == 16,
            (FreezeCopy, LargeCopy) | (Fallback, MutatingCell) => {
                len <= SMALL_SORT_FALLBACK_THRESHOLD
            }
            (Fallback, Tagged) => len <= 7,
            (Fallback, TaggedTwoBit) => matches!(len, 8..=16),
            (General, Bits) => len <= 7,
            (General, NonCopy) => len == 8,
            (General, Wide | Bytes17) => len == 16,
            (General | GeneralWithScratch, LocalBool) => len <= 8,
            (Network, LocalBool) => len <= SMALL_SORT_NETWORK_THRESHOLD,
            (GeneralWithScratch, Bytes17) => len == 16,
            (GeneralWithScratch, Tagged) => len <= 4,
            (GeneralWithScratch, TaggedTwoBit) => matches!(len, 7..=9 | 12 | 13 | 16..=18),
            (SwapPosition, Unit) => true,
            (SwapPosition, Bits | Tagged | LocalBool) => len < 13,
            (SwapPosition, NonZero | MutatingCell) => len < 4,
            (Sort9, Bits | BitSpike | Unit | LocalBool) => matches!(len, 9..=12),
            (Sort13, BitSpike | Unit | LocalBool) => matches!(len, 13..=17),
            (InsertTail, Unit) => len == 2,
            (InsertTail, Bits | LocalBool) => matches!(len, 2..=17),
            (InsertTail, Tagged) => matches!(len, 2..=9),
            (InsertTail, NonZero) => matches!(len, 2..=8),
            (InsertTail, MutatingCell) => matches!(len, 2..=16),
            (Insertion, Unit) => len >= 1,
            (Insertion, Bits | LocalBool) => matches!(len, 1..=17),
            (Insertion, BitSpike) => matches!(len, 9..=17),
            (Insertion, Tagged) => matches!(len, 1..=7 | 9..=12),
            (Insertion, TaggedTwoBit) => matches!(len, 8..=17),
            (Insertion, NonZero) => matches!(len, 1..=8),
            (Insertion, Cell | MutatingCell) => matches!(len, 1..=16),
            (
                Sort4,
                Bits | Tagged | TaggedTwoBit | Bytes17 | Bool | MutatingCell | LocalBool | Unit
                | NonCopyUnit,
            ) => len == 4,
            (
                Sort8,
                Bits | BitTail | Tagged | TaggedTwoBit | Bool | LocalBool | Unit | NonCopyUnit,
            ) => len == 8,
            _ => false,
        }
    }

    pub(super) fn insertion_offset<T, F: Comparator<T>>(len: usize, offset: usize) -> bool {
        if offset == 0 || offset > len {
            return false;
        }
        match F::model() {
            ComparatorModel::Cell => offset == 1,
            ComparatorModel::MutatingCell | ComparatorModel::NonZero => len <= 6 || offset == 1,
            ComparatorModel::Bits if len <= 6 || (offset == 1 && len <= 16) => true,
            ComparatorModel::Bits | ComparatorModel::LocalBool => match offset {
                1 => len <= 8,
                9 => len <= 12,
                13 => len <= 17,
                _ => false,
            },
            ComparatorModel::BitSpike => (offset == 9 && len <= 12) || (offset == 13 && len >= 13),
            ComparatorModel::Tagged => (offset == 1 && len <= 7) || (offset == 9 && len <= 12),
            ComparatorModel::TaggedTwoBit => (offset == 1 && len <= 16) || offset == 13,
            _ => true,
        }
    }

    pub(super) fn input_in_domain<T, F: Comparator<T>>(v: &[T], _: &F) -> bool {
        F::input_in_domain(v)
    }

    pub(super) fn stable_scratch_capacity<T, F: Comparator<T>>(
        len: usize,
        capacity: usize,
    ) -> bool {
        !matches!(
            F::model(),
            ComparatorModel::Drop
                | ComparatorModel::BitTail
                | ComparatorModel::Tagged
                | ComparatorModel::TaggedTwoBit
        ) || len < 2
            || capacity.checked_sub(16) == Some(len)
    }

    pub(super) fn slice_frame<T>(v: &mut [T]) -> *mut [T] {
        output_frame(v.as_mut_ptr(), v.len())
    }

    pub(super) fn output_frame<T>(base: *mut T, len: usize) -> *mut [T] {
        let len = if size_of::<T>() == 0 { 0 } else { len };
        ptr::slice_from_raw_parts_mut(base, len)
    }

    // These two regions partition the initialized input. Each block produces
    // eight independent values in one fill_with iteration of a verified stub.
    #[repr(transparent)]
    pub(super) struct Block<T>([T; 8]);

    impl<T: kani::Arbitrary> kani::Arbitrary for Block<T> {
        fn any() -> Self {
            // A symbolic slice length can otherwise unwind another loop per block.
            Self([T::any(), T::any(), T::any(), T::any(), T::any(), T::any(), T::any(), T::any()])
        }
    }

    pub(super) fn output_block_frame<T>(base: *mut T, len: usize) -> *mut [Block<T>] {
        output_frame(base.cast::<Block<T>>(), len.wrapping_shr(3))
    }

    pub(super) fn output_remainder_frame<T>(base: *mut T, len: usize) -> *mut [T] {
        output_frame(base.wrapping_add(len & !7), len & 7)
    }

    pub(super) fn block_frame<T>(v: &mut [T]) -> *mut [Block<T>] {
        output_block_frame(v.as_mut_ptr(), v.len())
    }

    pub(super) fn remainder_frame<T>(v: &mut [T]) -> *mut [T] {
        output_remainder_frame(v.as_mut_ptr(), v.len())
    }

    pub(super) fn scratch_frame<T>(
        scratch: &mut [MaybeUninit<T>],
        len: usize,
    ) -> *mut [MaybeUninit<T>] {
        let used = if size_of::<T>() == 0 || len < 2 {
            0
        } else {
            len.wrapping_add(16).min(scratch.len())
        };
        ptr::slice_from_raw_parts_mut(scratch.as_mut_ptr(), used)
    }

    // List before thin `*mut T` / `*mut [T; N]` targets so ZST filtering in Kani 0.68.0 does not shift tuple indices.
    pub(super) fn comparator_frame<T, F: Comparator<T>>(cmp: &mut F) -> *mut bool {
        (cmp as *mut F).cast::<bool>()
    }

    pub(super) fn sort4_source_frame<T, F: Comparator<T>>(src: *const T, _: &F) -> *mut [u8] {
        let bytes = if matches!(F::model(), ComparatorModel::MutatingCell) {
            4 * size_of::<T>()
        } else {
            0
        };
        ptr::slice_from_raw_parts_mut(src.cast_mut().cast::<u8>(), bytes)
    }

    // Repeat statement tokens with the same semicolons as the individual calls.
    macro_rules! repeat {
        (4, { $($step:tt)* }) => {
            $($step)*; $($step)*; $($step)*; $($step)*
        };
        (7, { $($step:tt)* }) => {
            repeat!(4, { $($step)* });
            $($step)*; $($step)*; $($step)*
        };
        (8, $step:tt) => {
            repeat!(4, $step); repeat!(4, $step)
        };
        // Preserve the trailing statement from each nested eight-step expansion.
        (@eight, $step:tt) => {
            repeat!(8, $step);
        };
        (16, $step:tt) => {
            repeat!(@eight, $step); repeat!(@eight, $step)
        };
        (18, { $($step:tt)* }) => {
            repeat!(16, { $($step)* });
            $($step)*; $($step)*
        };
        (32, $step:tt) => {
            repeat!(16, $step); repeat!(16, $step)
        };
    }

    // Non-ZST contract lengths are at most 32. Unroll seven 4-element steps and up to
    // three tail elements so constant lengths fold without loop unwinding in DFCC.
    pub(super) fn is_sorted<T, F: Comparator<T>>(base: *const T, len: usize) -> bool {
        if !orders_values::<T, F>() || size_of::<T>() == 0 || len < 2 {
            return true;
        }
        // SAFETY: The caller provides an initialized prefix, and len is at least two here.
        let mut prev = unsafe { F::key(&*base) };
        let mut sorted = true;
        let mut i = 1usize;
        repeat!(7, {
            if i.wrapping_add(3) < len {
                // SAFETY: i through i + 3 are in the initialized prefix.
                unsafe {
                    let a = F::key(&*base.wrapping_add(i));
                    let b = F::key(&*base.wrapping_add(i.wrapping_add(1)));
                    let c = F::key(&*base.wrapping_add(i.wrapping_add(2)));
                    let d = F::key(&*base.wrapping_add(i.wrapping_add(3)));
                    sorted &= (prev <= a) & (a <= b) & (b <= c) & (c <= d);
                    prev = d;
                }
                i = i.wrapping_add(4);
            }
        });
        if i < len {
            // SAFETY: The guard puts i in the initialized prefix.
            let a = unsafe { F::key(&*base.wrapping_add(i)) };
            sorted &= prev <= a;
            if i.wrapping_add(1) < len {
                // SAFETY: The guard puts i + 1 in the initialized prefix.
                let b = unsafe { F::key(&*base.wrapping_add(i.wrapping_add(1))) };
                sorted &= a <= b;
                if i.wrapping_add(2) < len {
                    // SAFETY: The guard puts i + 2 in the initialized prefix.
                    let c = unsafe { F::key(&*base.wrapping_add(i.wrapping_add(2))) };
                    sorted &= b <= c;
                }
            }
        }
        sorted
    }

    pub(super) fn probe_count<T, F: Comparator<T>>(base: *const T, len: usize, cmp: &F) -> usize {
        if !orders_values::<T, F>() {
            return 0;
        }
        if size_of::<T>() == 0 {
            return len;
        }
        let mut count = 0u8;
        let mut i = 0usize;
        repeat!(8, {
            if i.wrapping_add(3) < len {
                // SAFETY: i through i + 3 are initialized and in bounds.
                unsafe {
                    count = count
                        .wrapping_add(cmp.matches(&*base.wrapping_add(i)) as u8)
                        .wrapping_add(cmp.matches(&*base.wrapping_add(i.wrapping_add(1))) as u8)
                        .wrapping_add(cmp.matches(&*base.wrapping_add(i.wrapping_add(2))) as u8)
                        .wrapping_add(cmp.matches(&*base.wrapping_add(i.wrapping_add(3))) as u8);
                }
                i = i.wrapping_add(4);
            }
        });
        if i < len {
            // SAFETY: The guard puts i in the initialized prefix.
            count = count.wrapping_add(unsafe { cmp.matches(&*base.wrapping_add(i)) } as u8);
        }
        if i.wrapping_add(1) < len {
            count = count.wrapping_add(
                // SAFETY: The guard puts i + 1 in the initialized prefix.
                unsafe { cmp.matches(&*base.wrapping_add(i.wrapping_add(1))) } as u8,
            );
        }
        if i.wrapping_add(2) < len {
            count = count.wrapping_add(
                // SAFETY: The guard puts i + 2 in the initialized prefix.
                unsafe { cmp.matches(&*base.wrapping_add(i.wrapping_add(2))) } as u8,
            );
        }
        count as usize
    }

    // The high byte of each word is the key, the low byte is the tag.
    pub(super) fn pair_values<T, F: Comparator<T>>(base: *const T, a: usize, b: usize) -> u32 {
        if !orders_values::<T, F>() {
            return 0;
        }
        // SAFETY: The swap contract checks that the element at a is initialized and readable.
        let x = unsafe { &*base.wrapping_add(a) };
        // SAFETY: The swap contract checks that the element at b is initialized and readable.
        let y = unsafe { &*base.wrapping_add(b) };
        ((F::key(x) as u32) << 24)
            | ((F::swap_tag(x) as u32) << 16)
            | ((F::key(y) as u32) << 8)
            | (F::swap_tag(y) as u32)
    }

    pub(super) fn sorted_pair(pair: u32) -> u32 {
        let rotated = pair.rotate_left(16);
        if rotated >> 24 < pair >> 24 { rotated } else { pair }
    }

    pub(super) fn sorted_halves<T, F: Comparator<T>>(v: &[T]) -> bool {
        let mid = v.len().wrapping_shr(1);
        is_sorted::<T, F>(v.as_ptr(), mid)
            && is_sorted::<T, F>(v.as_ptr().wrapping_add(mid), v.len().wrapping_sub(mid))
    }

    pub(super) fn merge_length<T, F: Comparator<T>>(len: usize) -> bool {
        len >= 2 && len <= SMALL_SORT_GENERAL_THRESHOLD && F::merge_length(len)
    }

    pub(super) fn merge_in_domain<T, F: Comparator<T>>(v: &[T], _: &F) -> bool {
        if !matches!(F::model(), ComparatorModel::BitSpike | ComparatorModel::BitTail) {
            return true;
        }
        let len = v.len();
        let mid = len.wrapping_shr(1);
        len >= 4
            // SAFETY: For len >= 4, both 1 and mid + 1 index initialized elements of v.
            && unsafe {
                (F::key(&*v.as_ptr().wrapping_add(1)) != 0)
                    & (F::key(&*v.as_ptr().wrapping_add(mid.wrapping_add(1))) != 0)
            }
    }

    pub(super) fn elements_initialized_and_valid<T>(base: *const T, len: usize) -> bool {
        if size_of::<T>() == 0 {
            return len == 0 || can_dereference(base);
        }
        // Kani checks validity ranges for fixed arrays, but a slice alone misses
        // invalid bool and NonZeroU8 values. Check up to four 8-element blocks and the tail.
        let mut i = 0usize;
        repeat!(4, {
            if len.wrapping_sub(i) >= 8 {
                if !can_dereference(base.wrapping_add(i).cast::<[T; 8]>()) {
                    return false;
                }
                i = i.wrapping_add(8);
            }
        });
        if len & 4 != 0 {
            if !can_dereference(base.wrapping_add(i).cast::<[T; 4]>()) {
                return false;
            }
            i = i.wrapping_add(4);
        }
        if len & 2 != 0 {
            if !can_dereference(base.wrapping_add(i).cast::<[T; 2]>()) {
                return false;
            }
            i = i.wrapping_add(2);
        }
        len & 1 == 0 || can_dereference(base.wrapping_add(i))
    }

    pub(super) fn disjoint<T>(a: *const T, b: *const T, n: usize) -> bool {
        size_of::<T>() == 0
            || !same_allocation(a, b)
            || crate::ub_checks::maybe_is_nonoverlapping(a.cast(), b.cast(), size_of::<T>(), n)
    }

    pub(super) fn valid_position<T>(base: *mut T, pos: usize) -> bool {
        let element = base.wrapping_add(pos);
        if size_of::<T>() == 0 {
            return !base.is_null() && base.is_aligned();
        }
        pos <= isize::MAX as usize / size_of::<T>()
            && same_allocation(base, element)
            && can_dereference(element)
            && can_write(element)
    }

    pub(super) fn tail_len<T>(begin: *mut T, tail: *mut T) -> usize {
        if size_of::<T>() == 0 {
            return 2;
        }
        // valid_tail first checks same_allocation(begin, tail) and the element stride.
        // Subtract pointer_offset values within that allocation to keep constant
        // insertion positions constant in the DFCC write set.
        let bytes = kani::mem::pointer_offset(tail).wrapping_sub(kani::mem::pointer_offset(begin));
        match const { size_of::<T>() } {
            1 => bytes.wrapping_add(1),
            2 => bytes.wrapping_shr(1).wrapping_add(1),
            4 => bytes.wrapping_shr(2).wrapping_add(1),
            8 => bytes.wrapping_shr(3).wrapping_add(1),
            16 => bytes.wrapping_shr(4).wrapping_add(1),
            _ => 0,
        }
    }

    pub(super) fn valid_tail<T>(begin: *mut T, tail: *mut T) -> bool {
        const {
            assert!(size_of::<T>() == 0 || size_of::<T>().is_power_of_two());
        }
        if begin.is_null() || !begin.is_aligned() || !tail.is_aligned() {
            return false;
        }
        if size_of::<T>() == 0 {
            return begin == tail;
        }
        same_allocation(begin, tail)
            && tail.addr() > begin.addr()
            && (tail.addr().wrapping_sub(begin.addr()) & size_of::<T>().wrapping_sub(1)) == 0
            && can_write(ptr::slice_from_raw_parts_mut(begin, tail_len(begin, tail)))
    }

    #[derive(Clone, Copy, Eq, PartialEq)]
    #[repr(transparent)]
    struct BitTagged(u8);

    impl BitTagged {
        const MASK: u8 = 0b11;

        const fn from_parts(key: bool, tag: bool) -> Self {
            Self(((key as u8) << 1) | (tag as u8))
        }

        fn key(self) -> bool {
            self.0 & 2 != 0
        }

        fn tag(self) -> bool {
            self.0 & 1 != 0
        }
    }

    impl kani::Arbitrary for BitTagged {
        fn any() -> Self {
            Self(kani::any::<u8>() & Self::MASK)
        }

        fn any_array<const N: usize>() -> [Self; N] {
            samples()
        }
    }

    #[derive(Clone, Copy, Eq)]
    #[repr(C)]
    struct Tagged {
        key: u8,
        tag: u8,
    }

    impl kani::Arbitrary for Tagged {
        fn any() -> Self {
            Self { key: kani::any(), tag: kani::any() }
        }

        fn any_array<const N: usize>() -> [Self; N] {
            samples()
        }
    }

    impl PartialEq for Tagged {
        fn eq(&self, other: &Self) -> bool {
            (self.key == other.key) & (self.tag == other.tag)
        }
    }

    #[derive(Clone, Copy, kani::Arbitrary)]
    #[repr(align(16))]
    struct WideBitTagged(BitTagged);

    fn intact_padding<const N: usize>(bytes: &[u8; N]) -> bool {
        const {
            assert!(N == 15 || N == 84);
        }
        let base = bytes.as_ptr();
        // SAFETY: byte arrays have alignment one. Two overlapping words cover
        // 0..15. Five full blocks and a final overlapping block cover 0..84.
        unsafe {
            if N == 15 {
                let pad = u64::from_ne_bytes([0xA5; 8]);
                return (u64::from_ne_bytes(*base.cast::<[u8; 8]>()) == pad)
                    & (u64::from_ne_bytes(*base.wrapping_add(7).cast::<[u8; 8]>()) == pad);
            }
            let pad = u128::from_ne_bytes([0xA5; 16]);
            (u128::from_ne_bytes(*base.cast::<[u8; 16]>()) == pad)
                & (u128::from_ne_bytes(*base.wrapping_add(16).cast::<[u8; 16]>()) == pad)
                & (u128::from_ne_bytes(*base.wrapping_add(32).cast::<[u8; 16]>()) == pad)
                & (u128::from_ne_bytes(*base.wrapping_add(48).cast::<[u8; 16]>()) == pad)
                & (u128::from_ne_bytes(*base.wrapping_add(64).cast::<[u8; 16]>()) == pad)
                & (u128::from_ne_bytes(*base.wrapping_add(68).cast::<[u8; 16]>()) == pad)
        }
    }

    // On these domains the full value is determined by the two end fields. Check the
    // fixed middle separately on all outputs, independently of the chosen probe.
    pub(super) fn padding_preserved<T, F: Comparator<T>>(v: &[T], _: &F) -> bool {
        use ComparatorModel::*;
        !matches!(F::model(), Bytes17 | LargeCopy | LargeNonCopy | TaggedTwoBit)
            || F::input_in_domain(v)
    }

    macro_rules! padded_bit_tagged {
        ($element:ident, $bytes:literal) => {
            #[derive(Clone, Copy)]
            #[repr(C)]
            struct $element {
                head: BitTagged,
                fixed_pad: [u8; $bytes],
                tail_tag: bool,
            }

            impl kani::Arbitrary for $element {
                fn any() -> Self {
                    Self { head: kani::any(), fixed_pad: kani::any(), tail_tag: kani::any() }
                }

                fn any_array<const N: usize>() -> [Self; N] {
                    samples()
                }
            }

            impl $element {
                fn sample() -> Self {
                    Self { head: kani::any(), fixed_pad: [0xA5; $bytes], tail_tag: kani::any() }
                }
            }
        };
    }

    padded_bit_tagged!(Bytes17BitTagged, 15);
    padded_bit_tagged!(LargeCopyBitTagged, 84);
    #[repr(align(64))]
    struct NonCopyUnit;

    impl kani::Arbitrary for NonCopyUnit {
        fn any() -> Self {
            Self
        }

        fn any_array<const N: usize>() -> [Self; N] {
            [const { Self }; N]
        }
    }
    #[derive(kani::Arbitrary)]
    struct NonCopyBitTagged(BitTagged);
    #[repr(transparent)]
    struct LargeNonCopyBitTagged(LargeCopyBitTagged);

    #[repr(align(4))]
    struct DropCounter {
        id: u8,
        key: u8,
        tag: u8,
    }

    static DROPS: AtomicU32 = AtomicU32::new(0);

    impl Drop for DropCounter {
        fn drop(&mut self) {
            let bit = 1u32 << self.id;
            let seen = DROPS.fetch_or(bit, Ordering::Relaxed);
            kani::internal::check(seen & bit == 0, "each original id is dropped at most once");
        }
    }

    // Every nontrivial Tagged scratch length needs a matching merge proof.
    fn tagged_length(len: usize) -> bool {
        matches!(len, 0..=4 | 7..=9 | 12 | 13 | 16..=18)
    }

    fn tagged_merge_length(len: usize) -> bool {
        len >= 2 && tagged_length(len)
    }

    fn tagged_two_bit_merge_length(len: usize) -> bool {
        matches!(len, 7..=9 | 12 | 13 | 16..=18)
    }

    fn full_merge_length(len: usize) -> bool {
        len >= 2 && len <= SMALL_SORT_GENERAL_THRESHOLD
    }

    fn bit_spike_merge_length(len: usize) -> bool {
        matches!(len, 18..=SMALL_SORT_NETWORK_THRESHOLD)
    }

    fn bit_tail_merge_length(len: usize) -> bool {
        matches!(len, 21..=SMALL_SORT_GENERAL_THRESHOLD)
    }

    fn drop_input(v: &[DropCounter]) -> bool {
        v.iter()
            .enumerate()
            .all(|(i, value)| value.id as usize == i && matches!(value.key, 12 | 219))
    }

    fn wide_input(v: &[WideBitTagged]) -> bool {
        if v.len() != 16 {
            return false;
        }
        let base = v.as_ptr();
        // SAFETY: v.len() == 16, so offsets 0..16 are in bounds.
        unsafe {
            (*base).0.key()
                & !(*base.wrapping_add(1)).0.key()
                & !(*base.wrapping_add(2)).0.key()
                & !(*base.wrapping_add(3)).0.key()
                & !(*base.wrapping_add(4)).0.key()
                & !(*base.wrapping_add(5)).0.key()
                & !(*base.wrapping_add(6)).0.key()
                & !(*base.wrapping_add(7)).0.key()
                & !(*base.wrapping_add(8)).0.key()
                & !(*base.wrapping_add(9)).0.key()
                & !(*base.wrapping_add(10)).0.key()
                & !(*base.wrapping_add(11)).0.key()
                & !(*base.wrapping_add(12)).0.key()
                & !(*base.wrapping_add(13)).0.key()
                & !(*base.wrapping_add(14)).0.key()
                & !(*base.wrapping_add(15)).0.key()
        }
    }

    fn bytes17_merge_length(len: usize) -> bool {
        len == 16
    }

    // The predicates also check the outputs of the restricted models. A fixed
    // probe witnesses equality of full values within each domain.
    fn all_in_domain<T>(v: &[T], test: impl Fn(&T) -> bool) -> bool {
        let mut i = 0usize;
        let mut valid = true;
        while i < v.len() {
            // SAFETY: i is an index of v.
            valid &= test(unsafe { &*v.as_ptr().wrapping_add(i) });
            i = i.wrapping_add(1);
        }
        valid
    }

    fn bytes17_input(v: &[Bytes17BitTagged]) -> bool {
        all_in_domain(v, |x| intact_padding(&x.fixed_pad))
    }

    fn large_copy_input(v: &[LargeCopyBitTagged]) -> bool {
        let mut i = 0usize;
        let mut valid = true;
        let mut zeros = 0u8;
        while i < v.len() {
            // SAFETY: i is an index of v.
            unsafe {
                let elem = &*v.as_ptr().wrapping_add(i);
                valid &= intact_padding(&elem.fixed_pad);
                zeros = zeros.wrapping_add(!elem.head.key() as u8);
            }
            i = i.wrapping_add(1);
        }
        valid && (v.len() <= 12 || zeros <= 1)
    }

    fn large_non_copy_input(v: &[LargeNonCopyBitTagged]) -> bool {
        all_in_domain(v, |x| intact_padding(&x.0.fixed_pad))
    }

    fn tagged_two_bit_input(v: &[Tagged]) -> bool {
        let len = v.len();
        if len > 18 {
            return all_in_domain(v, |x| (x.key < 4) & (x.tag < 2));
        }
        let base = v.as_ptr();
        let mut bad = 0u8;
        let mut i = 0usize;
        repeat!(18, {
            if i < len {
                // SAFETY: i < len is in bounds of v.
                unsafe {
                    let x = &*base.wrapping_add(i);
                    bad |= (x.key & !3) | (x.tag & !1);
                }
                i = i.wrapping_add(1);
            }
        });
        let _ = i;
        bad == 0
    }

    fn cell_input(v: &[Cell<u8>]) -> bool {
        all_in_domain(v, |x| x.get() < 4)
    }

    fn bit_spike_input(v: &[BitTagged]) -> bool {
        let base = v.as_ptr();
        let len = v.len();
        let mut zeros = 0u8;
        let mut i = 0usize;
        repeat!(8, {
            if i.wrapping_add(3) < len {
                // SAFETY: i through i + 3 are in bounds.
                unsafe {
                    zeros = zeros
                        .wrapping_add(!(*base.wrapping_add(i)).key() as u8)
                        .wrapping_add(!(*base.wrapping_add(i.wrapping_add(1))).key() as u8)
                        .wrapping_add(!(*base.wrapping_add(i.wrapping_add(2))).key() as u8)
                        .wrapping_add(!(*base.wrapping_add(i.wrapping_add(3))).key() as u8);
                }
                i = i.wrapping_add(4);
            }
        });
        if i < len {
            // SAFETY: The guard puts i in bounds of v.
            zeros = zeros.wrapping_add(!unsafe { *base.wrapping_add(i) }.key() as u8);
        }
        if i.wrapping_add(1) < len {
            zeros = zeros.wrapping_add(
                // SAFETY: The guard puts i + 1 in bounds of v.
                !unsafe { *base.wrapping_add(i.wrapping_add(1)) }.key() as u8,
            );
        }
        if i.wrapping_add(2) < len {
            zeros = zeros.wrapping_add(
                // SAFETY: The guard puts i + 2 in bounds of v.
                !unsafe { *base.wrapping_add(i.wrapping_add(2)) }.key() as u8,
            );
        }
        zeros <= 1
    }

    fn bit_spike_samples<const N: usize>(len: usize) -> [BitTagged; N] {
        const { assert!(N <= 32) };
        let mut out: [BitTagged; N] = samples();
        let zero_at = length::<0, N>();
        kani::assume(zero_at <= len);
        kani::cover(zero_at == len, "spike zero position reaches slice end");
        let base = out.as_mut_ptr();
        let mut i = 0usize;
        repeat!(32, {
            if i < N {
                // SAFETY: i < N is in bounds of out.
                unsafe {
                    let tag = (*base.wrapping_add(i)).tag();
                    base.wrapping_add(i).write(BitTagged::from_parts(i != zero_at, tag));
                }
                i = i.wrapping_add(1);
            }
        });
        out
    }

    fn bit_tail_input(v: &[BitTagged]) -> bool {
        let base = v.as_ptr().cast::<u8>();
        let len = v.len();
        // SAFETY: BitTagged is repr(transparent) over u8 with alignment 1.
        // The reads cover 0..8 for Sort8 or 0..len for the longer lengths.
        unsafe {
            if len == 8 {
                return u64::from_ne_bytes(*base.cast::<[u8; 8]>()) == u64::from_ne_bytes([2u8; 8]);
            }
            if (17..=SMALL_SORT_GENERAL_THRESHOLD).contains(&len) {
                let expected = u128::from_ne_bytes([2u8; 16]);
                return (u128::from_ne_bytes(*base.cast::<[u8; 16]>()) == expected)
                    & (u128::from_ne_bytes(
                        *base.wrapping_add(len.wrapping_sub(17)).cast::<[u8; 16]>(),
                    ) == expected)
                    & (*base.wrapping_add(len.wrapping_sub(1)) <= BitTagged::MASK);
            }
            false
        }
    }

    fn bit_tail_samples<const N: usize>() -> [BitTagged; N] {
        const { assert!(N >= 1 && N <= 32) };
        let mut out = [BitTagged::from_parts(true, false); N];
        if N >= 17 {
            out[N - 1] = kani::any();
        }
        out
    }

    macro_rules! order {
        // For boolean keys, expose the two inputs directly to constant propagation.
        (@lt Bits, $a:ident, $b:ident) => { !$a.key() & $b.key() };
        (@lt BitSpike, $a:ident, $b:ident) => { !$a.key() & $b.key() };
        (@lt BitTail, $a:ident, $b:ident) => { !$a.key() && $b.key() };
        (@lt Wide, $a:ident, $b:ident) => { !$a.0.key() && $b.0.key() };
        (@lt LargeCopy, $a:ident, $b:ident) => { !$a.head.key() && $b.head.key() };
        (@lt $other:ident, $a:ident, $b:ident) => { Self::key($a) < Self::key($b) };
        (@matches $probe:expr, $value:expr) => { $value == $probe };
        // Comparing existing fields avoids borrowing a new tuple at each position.
        (@matches $probe:expr, $head:expr, $tail:expr) => {
            ($head == $probe.0) & ($tail == $probe.1)
        };
        ($name:ident, $model:ident, $element:ty, $probe:ty, |$x:ident| $key:expr, $value:expr $(, $tail:expr)?
            $(; merge = $merge:path)? $(; input = $input:path)? $(; tag = |$element_arg:ident| $tag:expr)?) => {
            #[repr(C)]
            struct $name {
                state: bool,
                probe: $probe,
            }

            impl $name {
                fn new(probe: $probe) -> Self {
                    Self { state: false, probe }
                }
            }

            impl Comparator<$element> for $name {
                fn model() -> ComparatorModel {
                    ComparatorModel::$model
                }

                fn key($x: &$element) -> u8 {
                    $key
                }

                fn matches(&self, $x: &$element) -> bool {
                    order!(@matches self.probe, $value $(, $tail)?)
                }

                $(fn merge_length(len: usize) -> bool { $merge(len) })?
                $(fn input_in_domain(v: &[$element]) -> bool { $input(v) })?
                $(fn swap_tag($element_arg: &$element) -> u8 { $tag })?
            }

            impl<'a, 'b> FnOnce<(&'a $element, &'b $element)> for $name {
                type Output = bool;

                extern "rust-call" fn call_once(mut self, args: (&'a $element, &'b $element)) -> bool {
                    self.call_mut(args)
                }
            }

            impl<'a, 'b> FnMut<(&'a $element, &'b $element)> for $name {
                extern "rust-call" fn call_mut(&mut self, (a, b): (&'a $element, &'b $element)) -> bool {
                    order!(@lt $model, a, b)
                }
            }
        };
    }

    order!(UnitOrder, Unit, (), (), |x| { let _ = x; 0 }, *x; merge = full_merge_length);
    order!(NonCopyUnitOrder, NonCopyUnit, NonCopyUnit, (), |x| { let _ = x; 0 }, (); merge = full_merge_length);
    order!(BoolOrder, Bool, bool, bool, |x| *x as u8, *x);
    order!(NonZeroOrder, NonZero, NonZeroU8, NonZeroU8, |x| x.get(), *x);
    order!(BitOrder, Bits, BitTagged, BitTagged, |x| x.key() as u8, *x; merge = full_merge_length; tag = |x| x.tag() as u8);
    order!(BitSpikeOrder, BitSpike, BitTagged, BitTagged, |x| x.key() as u8, *x; merge = bit_spike_merge_length; input = bit_spike_input; tag = |x| x.tag() as u8);
    order!(BitTailOrder, BitTail, BitTagged, BitTagged, |x| x.key() as u8, *x; merge = bit_tail_merge_length; input = bit_tail_input; tag = |x| x.tag() as u8);
    order!(TaggedOrder, Tagged, Tagged, Tagged, |x| x.key, *x; merge = tagged_merge_length; tag = |x| x.tag);
    // The longer insertion and general scratch cases use four ordering classes and count both bytes.
    order!(TaggedTwoBitOrder, TaggedTwoBit, Tagged, Tagged, |x| x.key, *x; merge = tagged_two_bit_merge_length; input = tagged_two_bit_input);
    order!(WideOrder, Wide, WideBitTagged, BitTagged, |x| x.0.key() as u8, x.0; input = wide_input);
    order!(Bytes17Order, Bytes17, Bytes17BitTagged, (BitTagged, bool), |x| x.head.key() as u8, x.head, x.tail_tag; merge = bytes17_merge_length; input = bytes17_input);
    order!(LargeCopyOrder, LargeCopy, LargeCopyBitTagged, (BitTagged, bool), |x| x.head.key() as u8, x.head, x.tail_tag; input = large_copy_input);
    order!(NonCopyOrder, NonCopy, NonCopyBitTagged, BitTagged, |x| x.0.key() as u8, x.0);
    order!(LargeNonCopyOrder, LargeNonCopy, LargeNonCopyBitTagged, (BitTagged, bool),
        |x| x.0.head.key() as u8, (x.0.head, x.0.tail_tag); input = large_non_copy_input);
    order!(DropOrder, Drop, DropCounter, (u8, u8, u8), |x| x.key, (x.id, x.key, x.tag); input = drop_input);
    // The low bit distinguishes values with equal keys in the ordered Cell model.
    order!(CellOrder, Cell, Cell<u8>, u8, |x| x.get() >> 1, x.get(); input = cell_input);

    // Each comparison returns an independent arbitrary result. The frame field stays unchanged.
    #[repr(C)]
    struct LocalSafety {
        state: bool,
    }

    impl Comparator<bool> for LocalSafety {
        fn model() -> ComparatorModel {
            ComparatorModel::LocalBool
        }

        fn merge_length(len: usize) -> bool {
            full_merge_length(len)
        }
    }

    impl<'a, 'b, T> FnOnce<(&'a T, &'b T)> for LocalSafety {
        type Output = bool;

        extern "rust-call" fn call_once(mut self, args: (&'a T, &'b T)) -> bool {
            self.call_mut(args)
        }
    }

    impl<'a, 'b, T> FnMut<(&'a T, &'b T)> for LocalSafety {
        extern "rust-call" fn call_mut(&mut self, _: (&'a T, &'b T)) -> bool {
            kani::any()
        }
    }

    #[repr(C)]
    struct MutatingCellSafety {
        state: bool,
    }

    impl Comparator<Cell<u8>> for MutatingCellSafety {
        fn model() -> ComparatorModel {
            ComparatorModel::MutatingCell
        }
    }

    impl<'a, 'b> FnOnce<(&'a Cell<u8>, &'b Cell<u8>)> for MutatingCellSafety {
        type Output = bool;

        extern "rust-call" fn call_once(mut self, args: (&'a Cell<u8>, &'b Cell<u8>)) -> bool {
            self.call_mut(args)
        }
    }

    impl<'a, 'b> FnMut<(&'a Cell<u8>, &'b Cell<u8>)> for MutatingCellSafety {
        extern "rust-call" fn call_mut(&mut self, (a, b): (&'a Cell<u8>, &'b Cell<u8>)) -> bool {
            a.set(kani::any());
            b.set(b.get().wrapping_add(1));
            self.state = !self.state;
            kani::any()
        }
    }

    fn length<const LO: usize, const HI: usize>() -> usize {
        const { assert!(LO <= HI && HI <= 32) };
        let len = if LO == HI {
            LO
        } else {
            let len = kani::any::<u8>() as usize;
            kani::assume(LO <= len && len <= HI);
            len
        };
        kani::cover(LO <= len && len <= HI, "assumed length range is non-empty");
        len
    }

    fn scratch_capacity(len: usize) -> usize {
        let capacity = if len == SMALL_SORT_GENERAL_THRESHOLD {
            SMALL_SORT_GENERAL_SCRATCH_LEN
        } else {
            let capacity = kani::any::<u8>() as usize;
            let minimum = if len < 2 { 0 } else { len.wrapping_add(16) };
            kani::assume(minimum <= capacity && capacity <= SMALL_SORT_GENERAL_SCRATCH_LEN);
            capacity
        };
        kani::cover(
            capacity <= SMALL_SORT_GENERAL_SCRATCH_LEN,
            "assumed scratch capacity range is non-empty",
        );
        capacity
    }

    fn zst_scratch<'a, T>(len: usize) -> &'a mut [MaybeUninit<T>] {
        const {
            assert!(size_of::<T>() == 0);
        }
        let capacity: usize = kani::any();
        let minimum = if len < 2 { 0 } else { len.wrapping_add(16) };
        kani::assume(minimum <= capacity);
        kani::cover(
            capacity > SMALL_SORT_GENERAL_SCRATCH_LEN,
            "assumed zero-sized scratch capacity exceeds stack buffer",
        );
        // SAFETY: `MaybeUninit<T>` is zero-sized, so a properly aligned dangling pointer is
        // valid for reads and writes of any slice length without allocation or address wrap.
        unsafe { slice::from_raw_parts_mut(ptr::NonNull::dangling().as_ptr(), capacity) }
    }

    // Construct independent samples without an initial spare element or a drop guard.
    fn samples_with<T, const N: usize>(mut element: impl FnMut(usize) -> T) -> [T; N] {
        let mut result = MaybeUninit::<[T; N]>::uninit();
        let base = result.as_mut_ptr().cast::<T>();
        let mut i = 0usize;
        while i < N {
            // SAFETY: slots before i are initialized, slot i is in bounds and unwritten.
            unsafe {
                base.wrapping_add(i).write(element(i));
            }
            i = i.wrapping_add(1);
        }
        // SAFETY: each of the N slots was written exactly once.
        unsafe { result.assume_init() }
    }

    fn samples<T: kani::Arbitrary, const N: usize>() -> [T; N] {
        // Arbitrary::any_array also accepts lengths beyond the SmallSort contracts.
        if N > 32 {
            return samples_with(|_| T::any());
        }
        let mut result = MaybeUninit::<[T; N]>::uninit();
        let base = result.as_mut_ptr().cast::<T>();
        // SAFETY: the whole blocks and the 4/2/1 tail partition 0..N. Arrays
        // have the alignment of T. Each slot gets its own independent value.
        unsafe {
            if N >= 8 {
                base.cast::<[T; 8]>().write(kani::any::<Block<T>>().0);
            }
            if N >= 16 {
                base.wrapping_add(8).cast::<[T; 8]>().write(kani::any::<Block<T>>().0);
            }
            if N >= 24 {
                base.wrapping_add(16).cast::<[T; 8]>().write(kani::any::<Block<T>>().0);
            }
            if N >= 32 {
                base.wrapping_add(24).cast::<[T; 8]>().write(kani::any::<Block<T>>().0);
            }
            if N & 4 != 0 {
                base.wrapping_add(N & !7).cast::<[T; 4]>().write([
                    T::any(),
                    T::any(),
                    T::any(),
                    T::any(),
                ]);
            }
            if N & 2 != 0 {
                base.wrapping_add(N & !3).cast::<[T; 2]>().write([T::any(), T::any()]);
            }
            if N & 1 != 0 {
                base.wrapping_add(N & !1).write(T::any());
            }
            result.assume_init()
        }
    }

    fn tagged_two_bit_value() -> Tagged {
        let bits = kani::any::<u8>();
        Tagged { key: bits & 3, tag: (bits & 4 != 0) as u8 }
    }

    fn tagged_two_bit_probe<const KEY: u8>() -> Tagged {
        const {
            assert!(KEY < 4);
        }
        Tagged { key: KEY, tag: kani::any::<u8>() & 1 }
    }

    fn tagged_two_bit_samples<const N: usize>() -> [Tagged; N] {
        const { assert!(N <= 18) };
        let mut out: [Tagged; N] = samples();
        let base = out.as_mut_ptr();
        let mut i = 0usize;
        repeat!(18, {
            if i < N {
                // SAFETY: i < N is in bounds of out.
                unsafe {
                    let slot = &mut *base.wrapping_add(i);
                    slot.key &= 3;
                    slot.tag &= 1;
                }
                i = i.wrapping_add(1);
            }
        });
        let _ = i;
        out
    }

    fn ordered_cell_samples<const N: usize>() -> [Cell<u8>; N] {
        samples_with(|_| Cell::new(kani::any::<u8>() & 3))
    }

    impl kani::Arbitrary for Cell<u8> {
        fn any() -> Self {
            Cell::new(kani::any())
        }
    }

    fn cell_samples<const N: usize>() -> [Cell<u8>; N] {
        samples()
    }

    #[kani::proof_for_contract(<Cell<u8> as StableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::unwind(18)]
    fn dispatch_stable_cell_00_16() {
        let mut v = ordered_cell_samples::<16>();
        let len = length::<0, 16>();
        let mut scratch = [const { MaybeUninit::uninit() }; SMALL_SORT_GENERAL_SCRATCH_LEN];
        <Cell<u8> as StableSmallSortTypeImpl>::small_sort(
            &mut v[..len],
            &mut scratch[..scratch_capacity(0)],
            &mut CellOrder::new(kani::any::<u8>() & 3),
        );
        kani::cover(len == 16, "stable default returns at length 16");
    }

    #[kani::proof_for_contract(<Cell<u8> as UnstableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::unwind(18)]
    fn dispatch_unstable_cell_00_16() {
        let mut v = ordered_cell_samples::<16>();
        let len = length::<0, 16>();
        <Cell<u8> as UnstableSmallSortTypeImpl>::small_sort(
            &mut v[..len],
            &mut CellOrder::new(kani::any::<u8>() & 3),
        );
        kani::cover(len == 16, "unstable default returns at length 16");
    }

    #[kani::proof_for_contract(<Cell<u8> as StableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::unwind(18)]
    fn dispatch_stable_mutating_cell() {
        let len = length::<0, 16>();
        let mut v: [Cell<u8>; 16] = cell_samples();
        let mut scratch = [const { MaybeUninit::uninit() }; SMALL_SORT_GENERAL_SCRATCH_LEN];
        <Cell<u8> as StableSmallSortTypeImpl>::small_sort(
            &mut v[..len],
            &mut scratch[..scratch_capacity(0)],
            &mut MutatingCellSafety { state: kani::any() },
        );
    }

    #[kani::proof_for_contract(<Cell<u8> as UnstableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::unwind(18)]
    fn dispatch_unstable_mutating_cell() {
        let len = length::<0, 16>();
        let mut v: [Cell<u8>; 16] = cell_samples();
        <Cell<u8> as UnstableSmallSortTypeImpl>::small_sort(
            &mut v[..len],
            &mut MutatingCellSafety { state: kani::any() },
        );
    }

    macro_rules! stable_bits {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(stable_bits!($($entry)*);)+
        };
        ($harness:ident, $lo:literal, $hi:literal, $unwind:literal $(, $at:literal)?) => {
            #[kani::proof_for_contract(<BitTagged as StableSmallSortTypeImpl>::small_sort)]
            #[kani::stub_verified(small_sort_general_with_scratch)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut v: [BitTagged; $hi] = samples();
                let mut scratch = [MaybeUninit::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN];
                let len = length::<$lo, $hi>();
                <BitTagged as StableSmallSortTypeImpl>::small_sort(
                    &mut v[..len], &mut scratch[..scratch_capacity(len)], &mut BitOrder::new(kani::any()),
                );
                $(kani::cover(len == $at, "stable Freeze returns at length 32");)?
            }
        };
    }

    stable_bits! {
        (dispatch_stable_bits_00_01, 0, 1, 3),
        (dispatch_stable_bits_02, 2, 2, 20),
        (dispatch_stable_bits_03, 3, 3, 21),
        (dispatch_stable_bits_04, 4, 4, 22),
        (dispatch_stable_bits_05, 5, 5, 23),
        (dispatch_stable_bits_06, 6, 6, 24),
        (dispatch_stable_bits_07, 7, 7, 25),
        (dispatch_stable_bits_08, 8, 8, 26),
        (dispatch_stable_bits_09, 9, 9, 27),
        (dispatch_stable_bits_10, 10, 10, 28),
        (dispatch_stable_bits_11, 11, 11, 29),
        (dispatch_stable_bits_12, 12, 12, 30),
        (dispatch_stable_bits_13, 13, 13, 31),
        (dispatch_stable_bits_14, 14, 14, 32),
        (dispatch_stable_bits_15, 15, 15, 33),
        (dispatch_stable_bits_16, 16, 16, 34),
        (dispatch_stable_bits_17, 17, 17, 35),
        (dispatch_stable_bits_18, 18, 18, 36),
        (dispatch_stable_bits_19, 19, 19, 37),
        (dispatch_stable_bits_20, 20, 20, 38),
    }

    macro_rules! dispatch_stable_tail {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(dispatch_stable_tail!($($entry)*);)+
        };
        ($harness:ident, $n:literal, $unwind:literal $(, $at:literal)?) => {
            #[kani::proof_for_contract(<BitTagged as StableSmallSortTypeImpl>::small_sort)]
            #[kani::stub_verified(small_sort_general_with_scratch)]
            #[kani::solver(z3)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut v = bit_tail_samples::<$n>();
                let tail = v[$n - 1];
                let mut scratch = [MaybeUninit::uninit(); $n + 16];
                <BitTagged as StableSmallSortTypeImpl>::small_sort(
                    &mut v,
                    &mut scratch,
                    &mut BitTailOrder::new(kani::any()),
                );
                kani::cover(
                    !tail.key() && v[0] == tail && v[$n - 1].key(),
                    "tail false key moves from last slot to front",
                );
                $(kani::cover(v.len() == $at, "stable Freeze returns at length 32");)?
            }
        };
    }

    dispatch_stable_tail! {
        (dispatch_stable_tail_21, 21, 38),
        (dispatch_stable_tail_22, 22, 39),
        (dispatch_stable_tail_23, 23, 40),
        (dispatch_stable_tail_24, 24, 41),
        (dispatch_stable_tail_25, 25, 42),
        (dispatch_stable_tail_26, 26, 43),
        (dispatch_stable_tail_27, 27, 44),
        (dispatch_stable_tail_28, 28, 45),
        (dispatch_stable_tail_29, 29, 46),
        (dispatch_stable_tail_30, 30, 47),
        (dispatch_stable_tail_31, 31, 48),
        (dispatch_stable_tail_32, 32, 49, 32),
    }

    #[kani::proof_for_contract(<BitTagged as UnstableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(<BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::solver(minisat)]
    #[kani::unwind(14)]
    fn dispatch_unstable_bits_00_12() {
        let mut v: [BitTagged; 12] = samples();
        let len = length::<0, 12>();
        <BitTagged as UnstableSmallSortTypeImpl>::small_sort(
            &mut v[..len],
            &mut BitOrder::new(kani::any()),
        );
    }

    #[kani::proof_for_contract(<BitTagged as UnstableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(<BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::solver(minisat)]
    #[kani::unwind(34)]
    fn dispatch_unstable_spike_13_32() {
        let len = length::<13, 32>();
        let mut v = bit_spike_samples::<32>(len);
        <BitTagged as UnstableSmallSortTypeImpl>::small_sort(
            &mut v[..len],
            &mut BitSpikeOrder::new(kani::any()),
        );
        kani::cover(len == 32, "unstable Freeze returns at length 32");
    }

    #[kani::proof_for_contract(<BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_network)]
    #[kani::solver(minisat)]
    #[kani::unwind(14)]
    fn dispatch_freeze_copy_bits_00_12() {
        let mut v: [BitTagged; 12] = samples();
        let len = length::<0, 12>();
        <BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
            &mut v[..len],
            &mut BitOrder::new(kani::any()),
        );
    }

    #[kani::proof_for_contract(<BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_network)]
    #[kani::solver(minisat)]
    #[kani::unwind(34)]
    fn dispatch_freeze_copy_spike_13_32() {
        let len = length::<13, 32>();
        let mut v = bit_spike_samples::<32>(len);
        <BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
            &mut v[..len],
            &mut BitSpikeOrder::new(kani::any()),
        );
        kani::cover(len == 32, "Freeze Copy network returns at length 32");
    }

    #[kani::proof_for_contract(<() as StableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_general_with_scratch)]
    #[kani::unwind(19)]
    fn dispatch_stable_unit() {
        let mut v = [(); 32];
        let len = length::<0, 32>();
        <() as StableSmallSortTypeImpl>::small_sort(
            &mut v[..len],
            zst_scratch(len),
            &mut UnitOrder::new(()),
        );
        kani::cover(len == 32, "stable unit sort returns at length 32");
    }

    #[kani::proof_for_contract(<() as UnstableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(<() as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::unwind(19)]
    fn dispatch_unstable_unit() {
        let mut v = [(); 17];
        let len = length::<0, 17>();
        <() as UnstableSmallSortTypeImpl>::small_sort(&mut v[..len], &mut UnitOrder::new(()));
    }

    #[kani::proof_for_contract(<() as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_network)]
    #[kani::unwind(19)]
    fn dispatch_freeze_copy_unit() {
        let mut v = [(); 17];
        let len = length::<0, 17>();
        <() as UnstableSmallSortFreezeTypeImpl>::small_sort(&mut v[..len], &mut UnitOrder::new(()));
    }

    #[kani::proof_for_contract(<NonCopyUnit as StableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_general_with_scratch)]
    #[kani::unwind(3)]
    fn dispatch_stable_non_copy_unit_00_32() {
        let mut v = [const { NonCopyUnit }; SMALL_SORT_GENERAL_THRESHOLD];
        let len = length::<0, 32>();
        <NonCopyUnit as StableSmallSortTypeImpl>::small_sort(
            &mut v[..len],
            zst_scratch(len),
            &mut NonCopyUnitOrder::new(()),
        );
        kani::cover(len == 32, "stable non-Copy ZST sort returns at length 32");
    }

    #[kani::proof_for_contract(<NonCopyUnit as UnstableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(<NonCopyUnit as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::unwind(3)]
    fn dispatch_unstable_non_copy_unit_00_32() {
        let mut v = [const { NonCopyUnit }; SMALL_SORT_GENERAL_THRESHOLD];
        let len = length::<0, 32>();
        <NonCopyUnit as UnstableSmallSortTypeImpl>::small_sort(
            &mut v[..len],
            &mut NonCopyUnitOrder::new(()),
        );
        kani::cover(len == 32, "unstable non-Copy ZST sort returns at length 32");
    }

    #[kani::proof_for_contract(<NonCopyUnit as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_general)]
    #[kani::unwind(3)]
    fn dispatch_freeze_default_non_copy_unit_00_32() {
        let mut v = [const { NonCopyUnit }; SMALL_SORT_GENERAL_THRESHOLD];
        let len = length::<0, 32>();
        <NonCopyUnit as UnstableSmallSortFreezeTypeImpl>::small_sort(
            &mut v[..len],
            &mut NonCopyUnitOrder::new(()),
        );
        kani::cover(len == 32, "Freeze default non-Copy ZST sort returns at length 32");
    }

    fn non_copy_values() -> [NonCopyBitTagged; 8] {
        samples_with(|_| NonCopyBitTagged(kani::any()))
    }

    #[kani::proof_for_contract(small_sort_general)]
    #[kani::solver(minisat)]
    #[kani::unwind(10)]
    fn scratch_general_non_copy() {
        small_sort_general(&mut non_copy_values(), &mut NonCopyOrder::new(kani::any()));
    }

    #[kani::proof_for_contract(<NonCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_general)]
    #[kani::unwind(10)]
    fn dispatch_freeze_default_general() {
        let mut v = non_copy_values();
        <NonCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
            &mut v,
            &mut NonCopyOrder::new(kani::any()),
        );
    }

    #[kani::proof_for_contract(<LargeNonCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::unwind(9)]
    fn dispatch_freeze_default_fallback() {
        let mut v: [LargeNonCopyBitTagged; 7] =
            samples_with(|_| LargeNonCopyBitTagged(LargeCopyBitTagged::sample()));
        let len = length::<0, 7>();
        <LargeNonCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
            &mut v[..len],
            &mut LargeNonCopyOrder::new(kani::any()),
        );
    }

    fn wide_values() -> [WideBitTagged; 16] {
        let one = |first: bool| WideBitTagged(BitTagged::from_parts(first, kani::any()));
        [
            one(true),
            one(false),
            one(false),
            one(false),
            one(false),
            one(false),
            one(false),
            one(false),
            one(false),
            one(false),
            one(false),
            one(false),
            one(false),
            one(false),
            one(false),
            one(false),
        ]
    }

    #[kani::proof_for_contract(small_sort_general)]
    #[kani::solver(z3)]
    #[kani::unwind(18)]
    fn scratch_general_wide() {
        small_sort_general(&mut wide_values(), &mut WideOrder::new(kani::any()));
    }

    #[kani::proof_for_contract(<WideBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_general)]
    #[kani::unwind(18)]
    fn dispatch_freeze_copy_wide() {
        let mut v = wide_values();
        <WideBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
            &mut v,
            &mut WideOrder::new(kani::any()),
        );
    }

    fn bytes17_values() -> [Bytes17BitTagged; 16] {
        samples_with(|_| Bytes17BitTagged::sample())
    }

    #[kani::proof_for_contract(sort4_stable)]
    #[kani::solver(minisat)]
    #[kani::unwind(6)]
    fn leaf_sort4_17() {
        let input: [Bytes17BitTagged; 4] = samples_with(|_| Bytes17BitTagged::sample());
        let mut dst = MaybeUninit::<[Bytes17BitTagged; 4]>::uninit();
        // SAFETY: The input has four initialized elements and dst is a separate four-element
        // buffer.
        unsafe {
            sort4_stable(
                input.as_ptr(),
                dst.as_mut_ptr().cast(),
                &mut Bytes17Order::new(kani::any()),
            )
        };
    }

    #[kani::proof_for_contract(bidirectional_merge)]
    #[kani::solver(minisat)]
    #[kani::unwind(18)]
    fn merge_17_16() {
        let input = bytes17_values();
        let mut dst = MaybeUninit::<[Bytes17BitTagged; 16]>::uninit();
        // SAFETY: The input has length 16 and dst is a separate buffer with room for 16 writes.
        unsafe {
            bidirectional_merge(
                &input,
                dst.as_mut_ptr().cast(),
                &mut Bytes17Order::new(kani::any()),
            )
        };
    }

    #[kani::proof_for_contract(small_sort_general_with_scratch)]
    #[kani::stub_verified(sort4_stable)]
    #[kani::stub_verified(bidirectional_merge)]
    #[kani::solver(minisat)]
    #[kani::unwind(18)]
    fn scratch_17_16() {
        let mut scratch = [MaybeUninit::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN];
        small_sort_general_with_scratch(
            &mut bytes17_values(),
            &mut scratch[..scratch_capacity(16)],
            &mut Bytes17Order::new(kani::any()),
        );
    }

    #[kani::proof_for_contract(small_sort_general)]
    #[kani::stub_verified(small_sort_general_with_scratch)]
    #[kani::solver(minisat)]
    #[kani::unwind(34)]
    fn scratch_general_17() {
        small_sort_general(&mut bytes17_values(), &mut Bytes17Order::new(kani::any()));
    }

    #[kani::proof_for_contract(<Bytes17BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_general)]
    #[kani::unwind(18)]
    fn dispatch_freeze_copy_17() {
        let mut v = bytes17_values();
        <Bytes17BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
            &mut v,
            &mut Bytes17Order::new(kani::any()),
        );
    }

    fn large_copy_samples<const N: usize>(len: usize) -> [LargeCopyBitTagged; N] {
        const { assert!(N <= 16) };
        let pos = length::<0, N>();
        kani::assume(pos <= len);
        let zero_at = if N >= 13 { pos } else { 0 };
        kani::cover(zero_at <= len, "large copy zero position is in range");
        let mut result = MaybeUninit::<[LargeCopyBitTagged; N]>::uninit();
        let base = result.as_mut_ptr().cast::<LargeCopyBitTagged>();
        let mut i = 0usize;
        repeat!(16, {
            if i < N {
                // SAFETY: each slot i < N is written once in bounds.
                unsafe {
                    let sample = if N >= 13 {
                        LargeCopyBitTagged {
                            head: BitTagged::from_parts(i != zero_at, kani::any()),
                            fixed_pad: [0xA5; 84],
                            tail_tag: kani::any(),
                        }
                    } else {
                        LargeCopyBitTagged::sample()
                    };
                    base.wrapping_add(i).write(sample);
                }
                i = i.wrapping_add(1);
            }
        });
        let _ = i;
        // SAFETY: all N slots were initialized above.
        unsafe { result.assume_init() }
    }

    macro_rules! large_copy_fallback {
        ($harness:ident, $case:literal, $unwind:literal) => {
            #[kani::proof_for_contract(<LargeCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
            #[kani::unwind($unwind)]
            fn $harness() {
                const LO: usize = FALLBACK_LENGTHS[$case].0;
                const HI: usize = FALLBACK_LENGTHS[$case].1;
                let mut v: [LargeCopyBitTagged; HI] = samples_with(|_| LargeCopyBitTagged::sample());
                let len = length::<LO, HI>();
                <LargeCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
                    &mut v[..len],
                    &mut LargeCopyOrder::new(kani::any()),
                );
            }
        };
    }

    macro_rules! large_copy_spike_fallback {
        ($harness:ident, $case:literal, $unwind:literal $(, $at:literal)?) => {
            #[kani::proof_for_contract(<LargeCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                const LO: usize = FALLBACK_LENGTHS[$case].0;
                const HI: usize = FALLBACK_LENGTHS[$case].1;
                let len = length::<LO, HI>();
                let mut v: [LargeCopyBitTagged; HI] = large_copy_samples(len);
                <LargeCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
                    &mut v[..len],
                    &mut LargeCopyOrder::new(kani::any()),
                );
                $(kani::cover(len == $at, "large Freeze Copy fallback returns at length 16");)?
            }
        };
    }

    large_copy_fallback!(dispatch_freeze_copy_86_00_07, 0, 9);
    large_copy_fallback!(dispatch_freeze_copy_86_08_10, 1, 12);
    large_copy_fallback!(dispatch_freeze_copy_86_11_12, 2, 14);
    large_copy_spike_fallback!(dispatch_freeze_copy_86_13, 3, 15);
    large_copy_spike_fallback!(dispatch_freeze_copy_86_14, 4, 16);
    large_copy_spike_fallback!(dispatch_freeze_copy_86_15, 5, 17);
    large_copy_spike_fallback!(dispatch_freeze_copy_86_16, 6, 18, 16);

    fn drop_values<const N: usize>() -> [DropCounter; N] {
        samples_with(|i| DropCounter {
            id: i as u8,
            key: if kani::any() { 219 } else { 12 },
            tag: kani::any(),
        })
    }

    fn check_drops(expected_ids: u32) {
        kani::internal::check(
            DROPS.load(Ordering::Relaxed) == expected_ids,
            "exactly the expected ids have been dropped",
        );
    }

    macro_rules! stable_drop_counter {
        ($harness:ident, $len:literal, $unwind:literal) => {
            #[kani::proof_for_contract(<DropCounter as StableSmallSortTypeImpl>::small_sort)]
            #[kani::unwind($unwind)]
            fn $harness() {
                DROPS.store(0, Ordering::Relaxed);
                let mut v: [DropCounter; $len] = drop_values();
                let mut scratch = [const { MaybeUninit::uninit() }; $len + 16];
                <DropCounter as StableSmallSortTypeImpl>::small_sort(
                    &mut v,
                    &mut scratch,
                    &mut DropOrder::new(kani::any()),
                );
                check_drops(0);
                drop(v);
                check_drops((1 << $len) - 1);
            }
        };
    }

    stable_drop_counter!(dispatch_stable_drop_counter_02, 2, 4);
    stable_drop_counter!(dispatch_stable_drop_counter_08, 8, 10);

    // Check the full lifecycle directly, including the postconditions of the sort.
    #[kani::proof]
    #[kani::unwind(18)]
    fn dispatch_stable_drop_counter_16_lifecycle() {
        DROPS.store(0, Ordering::Relaxed);
        let mut v = drop_values::<16>();
        let mut scratch = [const { MaybeUninit::uninit() }; 32];
        let mut cmp = DropOrder::new(kani::any());
        let before = probe_count(v.as_ptr(), v.len(), &cmp);
        <DropCounter as StableSmallSortTypeImpl>::small_sort(&mut v, &mut scratch, &mut cmp);
        check_drops(0);
        assert!(is_sorted::<_, DropOrder>(v.as_ptr(), v.len()));
        assert_eq!(probe_count(v.as_ptr(), v.len(), &cmp), before);
        drop(v);
        check_drops((1 << 16) - 1);
        kani::cover(DROPS.load(Ordering::Relaxed) == (1 << 16) - 1, "all sixteen ids reach drop");
    }

    macro_rules! unstable_drop_counter {
        ($harness:ident, $lo:literal, $hi:literal, $unwind:literal, [$($n:literal),+]) => {
            #[kani::proof_for_contract(<DropCounter as UnstableSmallSortTypeImpl>::small_sort)]
            #[kani::unwind($unwind)]
            fn $harness() {
                DROPS.store(0, Ordering::Relaxed);
                let mut v = drop_values::<$hi>();
                let mut cmp = DropOrder::new(kani::any());
                let len = length::<$lo, $hi>();
                match len {
                    $($n => <DropCounter as UnstableSmallSortTypeImpl>::small_sort(&mut v[..$n], &mut cmp),)+
                    _ => unreachable!(),
                }
                check_drops(0);
                drop(v);
                check_drops((1 << $hi) - 1);
            }
        };
    }

    unstable_drop_counter!(dispatch_unstable_drop_counter_02_04, 2, 4, 6, [2, 3, 4]);
    unstable_drop_counter!(dispatch_unstable_drop_counter_05_06, 5, 6, 8, [5, 6]);
    unstable_drop_counter!(dispatch_unstable_drop_counter_07, 7, 7, 9, [7]);
    unstable_drop_counter!(dispatch_unstable_drop_counter_08, 8, 8, 10, [8]);

    #[kani::proof]
    fn bounds_thresholds() {
        macro_rules! check {
            ($ty:ty, $swap:literal, $stable:literal, $unstable:literal) => {
                assert_eq!(has_efficient_in_place_swap::<$ty>(), $swap);
                assert_eq!(<$ty as StableSmallSortTypeImpl>::small_sort_threshold(), $stable);
                assert_eq!(<$ty as UnstableSmallSortTypeImpl>::small_sort_threshold(), $unstable);
            };
        }
        check!((), true, 32, 32);
        check!(bool, true, 32, 32);
        check!(NonZeroU8, true, 32, 32);
        check!([u8; 2], true, 32, 32);
        check!([u8; 4], true, 32, 32);
        check!([u8; 8], true, 32, 32);
        check!([u8; 9], false, 32, 32);
        check!(WideBitTagged, false, 32, 32);
        check!(Bytes17BitTagged, false, 32, 32);
        check!([u8; 85], false, 32, 32);
        check!([u8; 86], false, 32, 16);
        check!(Cell<u8>, true, 16, 16);
        check!(NonCopyBitTagged, true, 32, 32);
        check!(LargeNonCopyBitTagged, false, 32, 16);
        check!(LargeCopyBitTagged, false, 32, 16);

        #[repr(align(64))]
        #[derive(Clone, Copy)]
        struct Aligned {
            _byte: u8,
        }
        check!(Aligned, false, 32, 32);
        assert_eq!(size_of::<WideBitTagged>(), 16);
        assert_eq!(size_of::<Bytes17BitTagged>(), 17);
        assert_eq!(mem::offset_of!(Bytes17BitTagged, tail_tag), 16);
        assert_eq!(mem::offset_of!(LargeCopyBitTagged, tail_tag), 85);
        assert_eq!(size_of::<LargeCopyBitTagged>(), 86);
        assert_eq!(size_of::<LargeNonCopyBitTagged>(), 86);
        assert_eq!(size_of::<Aligned>(), 64);
        assert_eq!(size_of::<DropCounter>(), 4);
        assert_eq!(<[u8; 85] as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold(), 32);
        assert_eq!(<[u8; 86] as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold(), 16);
        assert_eq!(
            <NonCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold(),
            32
        );
        assert_eq!(
            <LargeNonCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold(),
            16
        );
        kani::cover(
            <[u8; 85] as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold()
                > <[u8; 86] as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold(),
            "the Freeze threshold drops at 86 bytes",
        );
    }

    // The public unstable sort callers filter ZSTs on purpose. See
    // library/core/src/slice/sort/unstable/mod.rs:27-29, 72-74 and rust-lang/rust#165041.
    // At lengths of at least 18, the internal pointer test cannot distinguish the halves.
    // Execute the same dispatch and region reassignment twice to check that the right region
    // has the same pointer and length after each subsequent step.
    fn unit_cycle<F: FnMut(&(), &()) -> bool>(v: &mut [()], cmp: &mut F) -> usize {
        let len = v.len();
        let mid = len / 2;
        let base = v.as_mut_ptr();
        // SAFETY: The first mid elements belong to the original exclusive slice.
        let mut region = unsafe { slice::from_raw_parts_mut(base, mid) };

        for step in 0..3 {
            assert_eq!(region.len(), if step == 0 { mid } else { len - mid });
            let presorted = if region.len() >= 13 {
                sort13_optimal(region, cmp);
                13
            } else if region.len() >= 9 {
                sort9_optimal(region, cmp);
                9
            } else {
                1
            };
            insertion_sort_shift_left(region, presorted, cmp);
            assert_eq!(region.as_ptr(), base);
            // SAFETY: The previous region is no longer used. The suffix from mid to len is in
            // bounds.
            region = unsafe { slice::from_raw_parts_mut(base.add(mid), len - mid) };
            assert_eq!((region.as_ptr(), region.len()), (base as *const (), len - mid));
        }
        region.len()
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn bounds_unit_cycle_18() {
        let right_len = unit_cycle(&mut [(); 18], &mut UnitOrder::new(()));
        kani::cover(right_len == 9, "unit cycle reaches the right half of length nine");
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn bounds_unit_cycle_25() {
        let right_len = unit_cycle(&mut [(); 25], &mut UnitOrder::new(()));
        kani::cover(right_len == 13, "unit cycle reaches the right half of length thirteen");
    }

    #[kani::proof]
    #[kani::unwind(5)]
    fn bounds_unit_cycle_all_lengths() {
        let len = length::<18, 32>();
        let right_len = unit_cycle(&mut [(); 32][..len], &mut LocalSafety { state: false });
        kani::cover(len == 32 && right_len == 16, "unit cycle reaches the maximum length");
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn bounds_external_capture() {
        let mut v: [Cell<u8>; 8] = cell_samples();
        let mut comparisons = 0u8;
        let captured = Cell::new(kani::any::<u8>());
        <Cell<u8> as StableSmallSortTypeImpl>::small_sort(&mut v, &mut [], &mut |a, b| {
            comparisons += 1;
            let value = captured.get();
            a.set(value);
            captured.set(value.wrapping_add(1));
            a.get() < b.get()
        });
        assert!((7..=28).contains(&comparisons));
        kani::cover(comparisons > 7, "the mutating comparator takes more than seven comparisons");
    }

    #[kani::proof]
    #[kani::should_panic]
    #[kani::unwind(4)]
    fn bounds_short_scratch_aborts() {
        let mut v = [false, true];
        small_sort_general_with_scratch(
            &mut v,
            &mut [MaybeUninit::uninit(); 17],
            &mut BoolOrder::new(false),
        );
    }

    #[kani::proof]
    #[kani::should_panic]
    #[kani::unwind(4)]
    fn bounds_invalid_insertion_offset_aborts() {
        let offset = if kani::any() { 0 } else { 2 };
        insertion_sort_shift_left(&mut [false], offset, &mut BoolOrder::new(false));
    }

    const MERGE_LENGTHS: [(usize, usize); 14] = [
        (2, 8),
        (9, 16),
        (17, 18),
        (19, 20),
        (21, 22),
        (23, 24),
        (25, 25),
        (26, 26),
        (27, 27),
        (28, 28),
        (29, 29),
        (30, 30),
        (31, 31),
        (32, 32),
    ];
    const NETWORK_LENGTHS: [(usize, usize); 23] = [
        (0, 2),
        (3, 4),
        (5, 6),
        (7, 8),
        (9, 12),
        (13, 14),
        (15, 16),
        (17, 17),
        (18, 18),
        (19, 19),
        (20, 20),
        (21, 21),
        (22, 22),
        (23, 23),
        (24, 24),
        (25, 25),
        (26, 26),
        (27, 27),
        (28, 28),
        (29, 29),
        (30, 30),
        (31, 31),
        (32, 32),
    ];
    const FALLBACK_LENGTHS: [(usize, usize); 7] =
        [(0, 7), (8, 10), (11, 12), (13, 13), (14, 14), (15, 15), (16, 16)];

    const fn check_partition(ranges: &[(usize, usize)], minimum: usize, maximum: usize) {
        let mut i = 0;
        let mut next = minimum;
        while i < ranges.len() {
            let (lo, hi) = ranges[i];
            assert!(lo == next && hi >= lo && hi <= maximum);
            next = hi + 1;
            i += 1;
        }
        assert!(next == maximum + 1);
    }

    const _: () = {
        check_partition(&MERGE_LENGTHS, 2, 32);
        check_partition(&NETWORK_LENGTHS, 0, 32);
        check_partition(&FALLBACK_LENGTHS, 0, 16);
    };

    fn merge_input<const N: usize>(len: usize) -> [BitTagged; N] {
        const { assert!(N <= 32) };
        // Every sorted half of boolean keys has a prefix of false values.
        let mid = len.wrapping_shr(1);
        let left_zeros = length::<0, 16>();
        let right_zeros = length::<0, 16>();
        kani::assume(left_zeros <= mid && right_zeros <= len.wrapping_sub(mid));
        kani::cover(
            left_zeros == mid && right_zeros == len.wrapping_sub(mid),
            "merge halves reach all-zero sorted inputs",
        );
        let mut out: [BitTagged; N] = samples();
        let base = out.as_mut_ptr();
        let mut i = 0usize;
        repeat!(32, {
            if i < N {
                // SAFETY: i < N is in bounds of out.
                unsafe {
                    let tag = (*base.wrapping_add(i)).tag();
                    let key =
                        if i < mid { i >= left_zeros } else { i.wrapping_sub(mid) >= right_zeros };
                    base.wrapping_add(i).write(BitTagged::from_parts(key, tag));
                }
                i = i.wrapping_add(1);
            }
        });
        let _ = i;
        out
    }

    macro_rules! bit_merge {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(bit_merge!($($entry)*);)+
        };
        ($harness:ident, $case:literal, $unwind:literal $(, $at:literal)?) => {
            #[kani::proof_for_contract(bidirectional_merge)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                const LO: usize = MERGE_LENGTHS[$case].0;
                const HI: usize = MERGE_LENGTHS[$case].1;
                let len = length::<LO, HI>();
                let input = merge_input::<HI>(len);
                let mut dst = MaybeUninit::<[BitTagged; HI]>::uninit();
                // SAFETY: The input has at least two elements and dst is a separate buffer with
                // room for len writes.
                unsafe {
                    bidirectional_merge(&input[..len], dst.as_mut_ptr().cast(), &mut BitOrder::new(kani::any()))
                };
                $(kani::cover(len == $at, "merge returns at length 32");)?
            }
        };
    }

    bit_merge! {
        (merge_bits_02_08, 0, 10),
        (merge_bits_09_16, 1, 18),
        (merge_bits_17_18, 2, 20),
        (merge_bits_19_20, 3, 22),
        (merge_bits_21_22, 4, 24),
        (merge_bits_23_24, 5, 26),
        (merge_bits_25, 6, 27),
        (merge_bits_26, 7, 28),
        (merge_bits_27, 8, 29),
        (merge_bits_28, 9, 30),
        (merge_bits_29, 10, 31),
        (merge_bits_30, 11, 32),
        (merge_bits_31, 12, 33),
        (merge_bits_32, 13, 34, 32),
    }

    fn restricted_merge_input<const N: usize>(len: usize) -> [BitTagged; N] {
        const { assert!(N <= 32) };
        let mid = len.wrapping_shr(1);
        let left_first = kani::any::<bool>();
        let right_first = kani::any::<bool>();
        let mut out: [BitTagged; N] = samples();
        let base = out.as_mut_ptr();
        let mut i = 0usize;
        repeat!(32, {
            if i < N {
                // SAFETY: i < N is in bounds of out.
                unsafe {
                    let tag = (*base.wrapping_add(i)).tag();
                    let key = if i == 0 {
                        left_first
                    } else if i == mid {
                        right_first
                    } else {
                        true
                    };
                    base.wrapping_add(i).write(BitTagged::from_parts(key, tag));
                }
                i = i.wrapping_add(1);
            }
        });
        out
    }

    macro_rules! restricted_bit_merge {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(restricted_bit_merge!($($entry)*);)+
        };
        ($harness:ident, $cmp:ident, $lo:literal, $hi:literal, $unwind:literal) => {
            #[kani::proof_for_contract(bidirectional_merge)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let len = length::<$lo, $hi>();
                let input = restricted_merge_input::<$hi>(len);
                let mut dst = MaybeUninit::<[BitTagged; $hi]>::uninit();
                // SAFETY: The input has at least two elements and dst is a separate buffer with
                // room for len writes.
                unsafe {
                    bidirectional_merge(
                        &input[..len],
                        dst.as_mut_ptr().cast(),
                        &mut $cmp::new(kani::any()),
                    )
                };
            }
        };
    }

    restricted_bit_merge! {
        (merge_spike_18_23, BitSpikeOrder, 18, 23, 25),
        (merge_spike_24_27, BitSpikeOrder, 24, 27, 29),
        (merge_spike_28_31, BitSpikeOrder, 28, 31, 33),
        (merge_spike_32, BitSpikeOrder, 32, 32, 34),
        (merge_tail_21_23, BitTailOrder, 21, 23, 25),
        (merge_tail_24_27, BitTailOrder, 24, 27, 29),
        (merge_tail_28_31, BitTailOrder, 28, 31, 33),
        (merge_tail_32, BitTailOrder, 32, 32, 34),
    }

    macro_rules! tagged_merge {
        ($harness:ident, $lo:literal, $hi:literal, $unwind:literal) => {
            #[kani::proof_for_contract(bidirectional_merge)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let len = length::<$lo, $hi>();
                kani::assume(tagged_merge_length(len));
                let input: [Tagged; $hi] = samples();
                let mut dst = MaybeUninit::<[Tagged; $hi]>::uninit();
                // SAFETY: The input has at least two elements and dst is a separate buffer with
                // room for len writes.
                unsafe {
                    bidirectional_merge(
                        &input[..len],
                        dst.as_mut_ptr().cast(),
                        &mut TaggedOrder::new(kani::any()),
                    )
                };
                kani::cover(len == $hi, "tagged merge length is reachable");
            }
        };
    }

    tagged_merge!(merge_tagged_02_09, 2, 9, 15);
    tagged_merge!(merge_tagged_12_13, 12, 13, 16);
    tagged_merge!(merge_tagged_16_18, 16, 18, 20);

    macro_rules! tagged_two_bit_merge {
        ($harness:ident, $lo:literal, $hi:literal, $unwind:literal) => {
            #[kani::proof_for_contract(bidirectional_merge)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let len = length::<$lo, $hi>();
                kani::assume(tagged_two_bit_merge_length(len));
                let input = tagged_two_bit_samples::<$hi>();
                let mut dst = MaybeUninit::<[Tagged; $hi]>::uninit();
                // SAFETY: The input has at least two elements and dst is a separate buffer with
                // room for len writes.
                unsafe {
                    bidirectional_merge(
                        &input[..len],
                        dst.as_mut_ptr().cast(),
                        &mut TaggedTwoBitOrder::new(tagged_two_bit_value()),
                    )
                };
                kani::cover(len == $hi, "two-bit tagged merge length is reachable");
            }
        };
    }

    tagged_two_bit_merge!(merge_tagged_two_bit_07_13, 7, 13, 16);
    tagged_two_bit_merge!(merge_tagged_two_bit_16_18, 16, 18, 20);

    macro_rules! unordered_merge {
        ($harness:ident, $lo:literal, $hi:literal, $unwind:literal) => {
            #[kani::proof_for_contract(bidirectional_merge)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let input: [bool; $hi] = samples();
                let len = length::<$lo, $hi>();
                let mut dst = MaybeUninit::<[bool; $hi]>::uninit();
                // SAFETY: The input has at least two elements and dst is a separate buffer with
                // room for len writes.
                unsafe {
                    bidirectional_merge(
                        &input[..len],
                        dst.as_mut_ptr().cast(),
                        &mut LocalSafety { state: kani::any() },
                    );
                }
            }
        };
    }

    unordered_merge!(merge_unordered_02_16, 2, 16, 17);
    unordered_merge!(merge_unordered_17_32, 17, 32, 33);

    macro_rules! unit_merge {
        ($harness:ident, $lo:literal, $hi:literal, $unwind:literal) => {
            #[kani::proof_for_contract(bidirectional_merge)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let input = [(); $hi];
                let len = length::<$lo, $hi>();
                let mut dst = MaybeUninit::<[(); $hi]>::uninit();
                // SAFETY: The input has at least two elements. Unit elements occupy no bytes in
                // either array.
                unsafe {
                    bidirectional_merge(
                        &input[..len],
                        dst.as_mut_ptr().cast(),
                        &mut UnitOrder::new(()),
                    )
                };
            }
        };
    }

    unit_merge!(merge_unit_02_16, 2, 16, 10);
    unit_merge!(merge_unit_17_32, 17, 32, 18);

    macro_rules! non_copy_unit_merge {
        ($harness:ident, $lo:literal, $hi:literal, $unwind:literal) => {
            #[kani::proof_for_contract(bidirectional_merge)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let input = [const { NonCopyUnit }; $hi];
                let len = length::<$lo, $hi>();
                let mut dst = MaybeUninit::<[NonCopyUnit; $hi]>::uninit();
                // SAFETY: The input has at least two elements. Zero-sized elements occupy no bytes
                // in either array.
                unsafe {
                    bidirectional_merge(
                        &input[..len],
                        dst.as_mut_ptr().cast(),
                        &mut NonCopyUnitOrder::new(()),
                    )
                };
            }
        };
    }

    non_copy_unit_merge!(merge_non_copy_unit_02_16, 2, 16, 10);
    non_copy_unit_merge!(merge_non_copy_unit_17_32, 17, 32, 18);

    #[kani::proof]
    #[kani::should_panic]
    #[kani::unwind(4)]
    fn bounds_merge_order_violation() {
        let input = [false, true];
        let mut dst = MaybeUninit::<[bool; 2]>::uninit();
        let mut result = true;
        // SAFETY: The input has length two and dst is a separate two-element buffer. The
        // comparator tests the panic path.
        unsafe {
            bidirectional_merge(&input, dst.as_mut_ptr().cast(), &mut |_, _| {
                result = !result;
                result
            })
        };
    }

    // Calling the original function with constant lengths keeps both half-sorts concrete.
    macro_rules! scratch_case {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(scratch_case!($($entry)*);)+
        };
        ($harness:ident, $ty:ty, $cmp:expr, $lo:literal, $hi:literal, $unwind:literal, [$($n:literal),+]
            $(, $at:literal)?) => {
            #[kani::proof_for_contract(small_sort_general_with_scratch)]
            #[kani::stub_verified(sort4_stable)]
            #[kani::stub_verified(sort8_stable)]
            #[kani::stub_verified(insert_tail)]
            #[kani::stub_verified(bidirectional_merge)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut input: [$ty; $hi] = samples();
                let len = length::<$lo, $hi>();
                let mut scratch = [MaybeUninit::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN];
                let capacity = scratch_capacity(len);
                let mut cmp = $cmp;
                match len {
                    $($n => small_sort_general_with_scratch(&mut input[..$n], &mut scratch[..capacity], &mut cmp),)+
                    _ => unreachable!(),
                }
                $(kani::cover(len == $at, "general scratch dispatch or maximum length");)?
            }
        };
    }

    // Each half starts with a sorted run of one, four or eight elements.
    // Expand the remaining insertions directly instead of rewriting the prefix each time.
    macro_rules! scratch_inline_tail_case {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(scratch_inline_tail_case!($($entry)*);)+
        };
        ($harness:ident, $ty:ty, $cmp:expr, $lo:literal, $hi:literal, $unwind:literal, $sort:ident, [$($n:literal),+]
            $(, $at:literal)?) => {
            scratch_inline_tail_case!(
                @impl $harness, $ty, $cmp, $lo, $hi, $unwind, $sort, minisat, [$($n),+] $(, $at)?
            );
        };
        ($harness:ident, $ty:ty, $cmp:expr, $lo:literal, $hi:literal, $unwind:literal, $sort:ident, [$($n:literal),+]
            $(, $at:literal)?; solver = $solver:ident) => {
            scratch_inline_tail_case!(
                @impl $harness, $ty, $cmp, $lo, $hi, $unwind, $sort, $solver, [$($n),+] $(, $at)?
            );
        };
        (@impl $harness:ident, $ty:ty, $cmp:expr, $lo:literal, $hi:literal, $unwind:literal, $sort:ident, $solver:ident, [$($n:literal),+]
            $(, $at:literal)?) => {
            #[kani::proof_for_contract(small_sort_general_with_scratch)]
            #[kani::stub_verified($sort)]
            #[kani::stub_verified(bidirectional_merge)]
            #[kani::solver($solver)]
            #[kani::unwind($unwind)]
            fn $harness() {
                const { assert!($lo >= 7 && ($hi < 16 || $lo >= 16) && size_of::<$ty>() <= 16); }
                let mut input: [$ty; $hi] = samples();
                let len = length::<$lo, $hi>();
                let mut scratch = [MaybeUninit::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN];
                let capacity = scratch_capacity(len);
                let mut cmp = $cmp;
                match len {
                    $($n => small_sort_general_with_scratch(&mut input[..$n], &mut scratch[..capacity], &mut cmp),)+
                    _ => unreachable!(),
                }
                $(kani::cover(len == $at, "general scratch dispatch or maximum length");)?
            }
        };
    }

    scratch_case! {
        (scratch_bits_00_02, BitTagged, BitOrder::new(kani::any()), 0, 2, 4, [0, 1, 2]),
        (scratch_bits_03_04, BitTagged, BitOrder::new(kani::any()), 3, 4, 5, [3, 4]),
        (scratch_bits_05, BitTagged, BitOrder::new(kani::any()), 5, 5, 6, [5]),
        (scratch_bits_06, BitTagged, BitOrder::new(kani::any()), 6, 6, 7, [6]),
    }
    scratch_inline_tail_case! {
        (scratch_bits_07_08, BitTagged, BitOrder::new(kani::any()), 7, 8, 9, sort4_stable, [7, 8], 8),
        (scratch_bits_09, BitTagged, BitOrder::new(kani::any()), 9, 9, 10, sort4_stable, [9]),
        (scratch_bits_10, BitTagged, BitOrder::new(kani::any()), 10, 10, 11, sort4_stable, [10]),
        (scratch_bits_11, BitTagged, BitOrder::new(kani::any()), 11, 11, 12, sort4_stable, [11]),
        (scratch_bits_12, BitTagged, BitOrder::new(kani::any()), 12, 12, 13, sort4_stable, [12]),
        (scratch_bits_13, BitTagged, BitOrder::new(kani::any()), 13, 13, 14, sort4_stable, [13]),
        (scratch_bits_14, BitTagged, BitOrder::new(kani::any()), 14, 14, 15, sort4_stable, [14]),
        (scratch_bits_15, BitTagged, BitOrder::new(kani::any()), 15, 15, 16, sort4_stable, [15]),
        (scratch_bits_16, BitTagged, BitOrder::new(kani::any()), 16, 16, 17, sort8_stable, [16], 16),
        (scratch_bits_17, BitTagged, BitOrder::new(kani::any()), 17, 17, 18, sort8_stable, [17]),
        (scratch_bits_18, BitTagged, BitOrder::new(kani::any()), 18, 18, 19, sort8_stable, [18]),
        (scratch_bits_19_20, BitTagged, BitOrder::new(kani::any()), 19, 20, 21, sort8_stable, [19, 20]),
    }
    macro_rules! scratch_tail_case {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(scratch_tail_case!($($entry)*);)+
        };
        ($harness:ident, $n:literal, $unwind:literal $(, $at:literal)?) => {
            #[kani::proof_for_contract(small_sort_general_with_scratch)]
            #[kani::stub_verified(sort8_stable)]
            #[kani::stub_verified(bidirectional_merge)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut input = bit_tail_samples::<$n>();
                let tail = input[$n - 1];
                let mut scratch = [MaybeUninit::uninit(); $n + 16];
                small_sort_general_with_scratch(
                    &mut input,
                    &mut scratch,
                    &mut BitTailOrder::new(kani::any()),
                );
                kani::cover(
                    !tail.key() && input[0] == tail && input[$n - 1].key(),
                    "tail false key moves from last slot to front",
                );
                $(kani::cover(input.len() == $at, "general scratch dispatch or maximum length");)?
            }
        };
    }

    // The final insertion can shift every preceding element in the longer half.
    scratch_tail_case! {
        (scratch_tail_21, 21, 12),
        (scratch_tail_22, 22, 12),
        (scratch_tail_23, 23, 13),
        (scratch_tail_24, 24, 13),
        (scratch_tail_25, 25, 14),
        (scratch_tail_26, 26, 14),
        (scratch_tail_27, 27, 15),
        (scratch_tail_28, 28, 15),
        (scratch_tail_29, 29, 16),
        (scratch_tail_30, 30, 16),
        (scratch_tail_31, 31, 17),
        (scratch_tail_32, 32, 17, 32),
    }

    #[kani::proof_for_contract(small_sort_general_with_scratch)]
    #[kani::stub_verified(bidirectional_merge)]
    #[kani::solver(minisat)]
    #[kani::unwind(8)]
    fn scratch_tagged_07() {
        let mut input = tagged_two_bit_samples::<7>();
        let len = length::<7, 7>();
        let mut scratch = [MaybeUninit::uninit(); 7 + 16];
        small_sort_general_with_scratch(
            &mut input[..len],
            &mut scratch,
            &mut TaggedTwoBitOrder::new(tagged_two_bit_value()),
        );
    }

    macro_rules! scratch_tagged_two_bit {
        ($harness:ident, $n:literal, $unwind:literal, $sort:ident) => {
            #[kani::proof_for_contract(small_sort_general_with_scratch)]
            #[kani::stub_verified($sort)]
            #[kani::stub_verified(bidirectional_merge)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut input = tagged_two_bit_samples::<$n>();
                let len = length::<$n, $n>();
                let mut scratch = [MaybeUninit::uninit(); $n + 16];
                small_sort_general_with_scratch(
                    &mut input[..len],
                    &mut scratch,
                    &mut TaggedTwoBitOrder::new(tagged_two_bit_value()),
                );
            }
        };
    }

    scratch_case! {
        (scratch_tagged_00_02, Tagged, TaggedOrder::new(kani::any()), 0, 2, 4, [0, 1, 2]),
        (scratch_tagged_03_04, Tagged, TaggedOrder::new(kani::any()), 3, 4, 5, [3, 4]),
    }
    scratch_tagged_two_bit!(scratch_tagged_08, 8, 9, sort4_stable);
    scratch_tagged_two_bit!(scratch_tagged_09, 9, 10, sort4_stable);
    scratch_tagged_two_bit!(scratch_tagged_12, 12, 13, sort4_stable);
    scratch_tagged_two_bit!(scratch_tagged_13, 13, 14, sort4_stable);
    scratch_tagged_two_bit!(scratch_tagged_16, 16, 17, sort8_stable);
    scratch_tagged_two_bit!(scratch_tagged_17, 17, 18, sort8_stable);
    scratch_tagged_two_bit!(scratch_tagged_18, 18, 19, sort8_stable);

    scratch_case! {
        (scratch_unordered_00_02, bool, LocalSafety { state: kani::any() }, 0, 2, 4, [0, 1, 2]),
        (scratch_unordered_03, bool, LocalSafety { state: kani::any() }, 3, 3, 4, [3]),
        (scratch_unordered_04, bool, LocalSafety { state: kani::any() }, 4, 4, 5, [4]),
        (scratch_unordered_05, bool, LocalSafety { state: kani::any() }, 5, 5, 6, [5]),
        (scratch_unordered_06, bool, LocalSafety { state: kani::any() }, 6, 6, 7, [6]),
        (scratch_unordered_07, bool, LocalSafety { state: kani::any() }, 7, 7, 8, [7]),
        (scratch_unordered_08, bool, LocalSafety { state: kani::any() }, 8, 8, 9, [8]),
    }

    macro_rules! unit_scratch {
        ($harness:ident, $lo:literal, $hi:literal, $unwind:literal) => {
            #[kani::proof_for_contract(small_sort_general_with_scratch)]
            #[kani::stub_verified(sort8_stable)]
            #[kani::stub_verified(bidirectional_merge)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut v = [(); $hi];
                let len = length::<$lo, $hi>();
                small_sort_general_with_scratch(
                    &mut v[..len],
                    zst_scratch(len),
                    &mut UnitOrder::new(()),
                );
            }
        };
    }

    unit_scratch!(scratch_unit_00_07, 0, 7, 4);
    unit_scratch!(scratch_unit_08_15, 8, 15, 5);
    unit_scratch!(scratch_unit_16_24, 16, 24, 5);
    unit_scratch!(scratch_unit_25_31, 25, 31, 9);
    unit_scratch!(scratch_unit_32, 32, 32, 9);

    macro_rules! non_copy_unit_scratch {
        ($harness:ident, $lo:literal, $hi:literal, $unwind:literal $(, $at:literal)?) => {
            #[kani::proof_for_contract(small_sort_general_with_scratch)]
            #[kani::stub_verified(sort4_stable)]
            #[kani::stub_verified(sort8_stable)]
            #[kani::stub_verified(bidirectional_merge)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut v = [const { NonCopyUnit }; $hi];
                let len = length::<$lo, $hi>();
                small_sort_general_with_scratch(
                    &mut v[..len],
                    zst_scratch(len),
                    &mut NonCopyUnitOrder::new(()),
                );
                $(kani::cover(len == $at, "non-Copy ZST scratch sort returns at length 32");)?
            }
        };
    }

    non_copy_unit_scratch!(scratch_non_copy_unit_00_07, 0, 7, 4);
    non_copy_unit_scratch!(scratch_non_copy_unit_08_15, 8, 15, 5);
    non_copy_unit_scratch!(scratch_non_copy_unit_16_24, 16, 24, 5);
    non_copy_unit_scratch!(scratch_non_copy_unit_25_32, 25, 32, 9, 32);

    #[kani::proof_for_contract(small_sort_general)]
    #[kani::stub_verified(small_sort_general_with_scratch)]
    #[kani::unwind(3)]
    fn scratch_general_non_copy_unit_00_32() {
        let mut v = [const { NonCopyUnit }; SMALL_SORT_GENERAL_THRESHOLD];
        let len = length::<0, 32>();
        small_sort_general(&mut v[..len], &mut NonCopyUnitOrder::new(()));
        kani::cover(len == 32, "general non-Copy ZST sort returns at length 32");
    }

    macro_rules! general_bits {
        ($harness:ident, $lo:literal, $hi:literal, $unwind:literal) => {
            #[kani::proof_for_contract(small_sort_general)]
            #[kani::stub_verified(small_sort_general_with_scratch)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut v: [BitTagged; $hi] = samples();
                let len = length::<$lo, $hi>();
                small_sort_general(&mut v[..len], &mut BitOrder::new(kani::any()));
            }
        };
    }

    general_bits!(scratch_general_bits_00_03, 0, 3, 21);
    general_bits!(scratch_general_bits_04, 4, 4, 22);
    general_bits!(scratch_general_bits_05, 5, 5, 23);
    general_bits!(scratch_general_bits_06, 6, 6, 24);
    general_bits!(scratch_general_bits_07, 7, 7, 25);

    macro_rules! general_unordered {
        ($harness:ident, $lo:literal, $hi:literal, $unwind:literal) => {
            #[kani::proof_for_contract(small_sort_general)]
            #[kani::stub_verified(small_sort_general_with_scratch)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut v: [bool; $hi] = samples();
                let len = length::<$lo, $hi>();
                small_sort_general(&mut v[..len], &mut LocalSafety { state: kani::any() });
            }
        };
    }

    general_unordered!(scratch_general_unordered_00_02, 0, 2, 20);
    general_unordered!(scratch_general_unordered_03, 3, 3, 21);
    general_unordered!(scratch_general_unordered_04, 4, 4, 22);
    general_unordered!(scratch_general_unordered_05, 5, 5, 23);
    general_unordered!(scratch_general_unordered_06, 6, 6, 24);
    general_unordered!(scratch_general_unordered_07, 7, 7, 25);
    general_unordered!(scratch_general_unordered_08, 8, 8, 26);

    // A symbolic half length can keep the second-region pointer test symbolic across
    // every unwind. Pass each admissible length as a constant, and check the match
    // exhaustively against the partition above.
    macro_rules! network_case {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(network_case!($($entry)*);)+
        };
        ($harness:ident, $ty:ty, $cmp:expr, $case:literal, $unwind:literal, [$($n:literal),+]
            $(, $at:literal => $description:literal)*) => {
            #[kani::proof_for_contract(small_sort_network)]
            #[kani::stub_verified(insertion_sort_shift_left)]
            #[kani::stub_verified(sort9_optimal)]
            #[kani::stub_verified(sort13_optimal)]
            #[kani::stub_verified(bidirectional_merge)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                const LO: usize = NETWORK_LENGTHS[$case].0;
                const HI: usize = NETWORK_LENGTHS[$case].1;
                let mut v: [$ty; HI] = samples();
                let len = length::<LO, HI>();
                let mut cmp = $cmp;
                match len {
                    $($n => small_sort_network(&mut v[..$n], &mut cmp),)+
                    _ => unreachable!(),
                }
                $(kani::cover(len == $at, $description);)*
            }
        };
    }

    network_case! {
        (network_bits_00_02, BitTagged, BitOrder::new(kani::any()), 0, 4, [0, 1, 2]),
        (network_bits_03_04, BitTagged, BitOrder::new(kani::any()), 1, 5, [3, 4]),
        (network_bits_05_06, BitTagged, BitOrder::new(kani::any()), 2, 7, [5, 6]),
        (network_bits_07_08, BitTagged, BitOrder::new(kani::any()), 3, 9, [7, 8]),
    }
    macro_rules! network_spike_case {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(network_spike_case!($($entry)*);)+
        };
        ($harness:ident, $case:literal, $unwind:literal, [$($n:literal),+]
            $(, $at:literal => $description:literal)*) => {
            #[kani::proof_for_contract(small_sort_network)]
            #[kani::stub_verified(insertion_sort_shift_left)]
            #[kani::stub_verified(sort9_optimal)]
            #[kani::stub_verified(sort13_optimal)]
            #[kani::stub_verified(bidirectional_merge)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                const LO: usize = NETWORK_LENGTHS[$case].0;
                const HI: usize = NETWORK_LENGTHS[$case].1;
                let len = length::<LO, HI>();
                let mut v = bit_spike_samples::<HI>(len);
                let mut cmp = BitSpikeOrder::new(kani::any());
                match len {
                    $($n => small_sort_network(&mut v[..$n], &mut cmp),)+
                    _ => unreachable!(),
                }
                $(kani::cover(len == $at, $description);)*
            }
        };
    }

    network_case!(network_bits_09_12, BitTagged, BitOrder::new(kani::any()), 4, 13, [9, 10, 11, 12], 9 => "network reaches its dispatch boundary");
    network_spike_case! {
        (network_spike_13_14, 5, 15, [13, 14], 13 => "network selects sort13 for a single region"),
        (network_spike_15_16, 6, 17, [15, 16]),
        (network_spike_17, 7, 18, [17]),
        (network_spike_18, 8, 19, [18], 18 => "network reaches its dispatch boundary"),
        (network_spike_19, 9, 20, [19]),
        (network_spike_20, 10, 21, [20]),
        (network_spike_21, 11, 22, [21]),
        (network_spike_22, 12, 23, [22]),
        (network_spike_23, 13, 24, [23]),
        (network_spike_24, 14, 25, [24]),
        (network_spike_25, 15, 26, [25]),
        (network_spike_26, 16, 27, [26]),
        (network_spike_27, 17, 28, [27]),
        (network_spike_28, 18, 29, [28]),
        (network_spike_29, 19, 30, [29]),
        (network_spike_30, 20, 31, [30]),
        (network_spike_31, 21, 32, [31]),
        (network_spike_32, 22, 33, [32], 32 => "network returns at length 32"),
    }

    network_case! {
        (network_unordered_00_02, bool, LocalSafety { state: kani::any() }, 0, 4, [0, 1, 2]),
        (network_unordered_03_04, bool, LocalSafety { state: kani::any() }, 1, 5, [3, 4]),
        (network_unordered_05_06, bool, LocalSafety { state: kani::any() }, 2, 7, [5, 6]),
        (network_unordered_07_08, bool, LocalSafety { state: kani::any() }, 3, 9, [7, 8]),
        (network_unordered_09_12, bool, LocalSafety { state: kani::any() }, 4, 13, [9, 10, 11, 12]),
        (network_unordered_13_14, bool, LocalSafety { state: kani::any() }, 5, 15, [13, 14]),
        (network_unordered_15_16, bool, LocalSafety { state: kani::any() }, 6, 17, [15, 16]),
        (network_unordered_17, bool, LocalSafety { state: kani::any() }, 7, 18, [17]),
        (network_unordered_18, bool, LocalSafety { state: kani::any() }, 8, 19, [18]),
        (network_unordered_19, bool, LocalSafety { state: kani::any() }, 9, 20, [19]),
        (network_unordered_20, bool, LocalSafety { state: kani::any() }, 10, 21, [20]),
        (network_unordered_21, bool, LocalSafety { state: kani::any() }, 11, 22, [21]),
        (network_unordered_22, bool, LocalSafety { state: kani::any() }, 12, 23, [22]),
        (network_unordered_23, bool, LocalSafety { state: kani::any() }, 13, 24, [23]),
        (network_unordered_24, bool, LocalSafety { state: kani::any() }, 14, 25, [24]),
        (network_unordered_25, bool, LocalSafety { state: kani::any() }, 15, 26, [25]),
        (network_unordered_26, bool, LocalSafety { state: kani::any() }, 16, 27, [26]),
        (network_unordered_27, bool, LocalSafety { state: kani::any() }, 17, 28, [27]),
        (network_unordered_28, bool, LocalSafety { state: kani::any() }, 18, 29, [28]),
        (network_unordered_29, bool, LocalSafety { state: kani::any() }, 19, 30, [29]),
        (network_unordered_30, bool, LocalSafety { state: kani::any() }, 20, 31, [30]),
        (network_unordered_31, bool, LocalSafety { state: kani::any() }, 21, 32, [31]),
        (network_unordered_32, bool, LocalSafety { state: kani::any() }, 22, 33, [32]),
    }

    #[kani::proof_for_contract(small_sort_network)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::stub_verified(sort9_optimal)]
    #[kani::stub_verified(sort13_optimal)]
    #[kani::stub_verified(bidirectional_merge)]
    // For 0..=17 the first region returns without entering a second iteration.
    #[kani::unwind(2)]
    fn network_unit() {
        let mut v = [(); 17];
        let len = length::<0, 17>();
        small_sort_network(&mut v[..len], &mut UnitOrder::new(()));
    }

    // Only a bounded fixture is used for non-ZST insertion. For (), a usize-sized slice and
    // offset are representable without storing any elements.
    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::unwind(3)]
    fn insertion_unit_unbounded() {
        let len: usize = kani::any();
        let offset: usize = kani::any();
        kani::assume(0 < offset && offset <= len);
        // SAFETY: The dangling pointer is aligned and non-null, and a slice of unit occupies zero
        // bytes.
        let v = unsafe { slice::from_raw_parts_mut(ptr::NonNull::<()>::dangling().as_ptr(), len) };
        insertion_sort_shift_left(v, offset, &mut UnitOrder::new(()));
        kani::cover(len == usize::MAX && offset == len, "unit slice and offset reach usize::MAX");
    }

    macro_rules! short_insertion {
        ($harness:ident, $ty:ty, $samples:ident, $cmp:expr) => {
            #[kani::proof_for_contract(insertion_sort_shift_left)]
            #[kani::unwind(8)]
            fn $harness() {
                let mut v: [$ty; 6] = $samples();
                let len = length::<1, 6>();
                let offset = length::<1, 6>();
                kani::assume(offset <= len);
                insertion_sort_shift_left(&mut v[..len], offset, &mut $cmp);
                kani::cover(
                    len == 6 && offset == 6,
                    "short insertion reaches full length and offset",
                );
            }
        };
    }

    short_insertion!(insertion_nonzero_01_06, NonZeroU8, samples, NonZeroOrder::new(kani::any()));
    short_insertion!(insertion_bits_01_06, BitTagged, samples, BitOrder::new(kani::any()));
    short_insertion!(
        insertion_mutating_cell_01_06,
        Cell<u8>,
        cell_samples,
        MutatingCellSafety { state: kani::any() }
    );

    macro_rules! fixed_insertion {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(fixed_insertion!($($entry)*);)+
        };
        ($harness:ident, $element:ty, $samples:ident, $cmp:expr, $lo:literal, $hi:literal, $offset:literal, $unwind:literal) => {
            #[kani::proof_for_contract(insertion_sort_shift_left)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut v: [$element; $hi] = $samples();
                let len = length::<$lo, $hi>();
                insertion_sort_shift_left(&mut v[..len], $offset, &mut $cmp);
            }
        };
    }

    fixed_insertion! {
        (insertion_nonzero_07_08, NonZeroU8, samples, NonZeroOrder::new(kani::any()), 7, 8, 1, 9),
        (insertion_bits_07_08, BitTagged, samples, BitOrder::new(kani::any()), 7, 8, 1, 9),
        (insertion_bits_09_12, BitTagged, samples, BitOrder::new(kani::any()), 9, 12, 1, 13),
        (insertion_bits_13_14, BitTagged, samples, BitOrder::new(kani::any()), 13, 14, 1, 15),
        (insertion_bits_15_16, BitTagged, samples, BitOrder::new(kani::any()), 15, 16, 1, 17),
        (insertion_bits_from_09, BitTagged, samples, BitOrder::new(kani::any()), 9, 12, 9, 13),
        (insertion_bits_from_13, BitTagged, samples, BitOrder::new(kani::any()), 13, 17, 13, 18),
    }

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::unwind(13)]
    fn insertion_spike_from_09() {
        let len = length::<9, 12>();
        let mut v = bit_spike_samples::<12>(len);
        insertion_sort_shift_left(&mut v[..len], 9, &mut BitSpikeOrder::new(kani::any()));
    }

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::unwind(18)]
    fn insertion_spike_from_13() {
        let len = length::<13, 17>();
        let mut v = bit_spike_samples::<17>(len);
        insertion_sort_shift_left(&mut v[..len], 13, &mut BitSpikeOrder::new(kani::any()));
    }

    fixed_insertion! {
        (
            insertion_mutating_cell_07_08,
            Cell<u8>,
            cell_samples,
            MutatingCellSafety { state: kani::any() },
            7,
            8,
            1,
            9
        ),
        (
            insertion_mutating_cell_09_12,
            Cell<u8>,
            cell_samples,
            MutatingCellSafety { state: kani::any() },
            9,
            12,
            1,
            13
        ),
        (
            insertion_mutating_cell_13_14,
            Cell<u8>,
            cell_samples,
            MutatingCellSafety { state: kani::any() },
            13,
            14,
            1,
            15
        ),
        (
            insertion_mutating_cell_15,
            Cell<u8>,
            cell_samples,
            MutatingCellSafety { state: kani::any() },
            15,
            15,
            1,
            16
        ),
        (
            insertion_mutating_cell_16,
            Cell<u8>,
            cell_samples,
            MutatingCellSafety { state: kani::any() },
            16,
            16,
            1,
            17
        ),
    }

    fixed_insertion! {
        (insertion_tagged_01_07, Tagged, samples, TaggedOrder::new(kani::any()), 1, 7, 1, 8),
        (insertion_tagged_from_09, Tagged, samples, TaggedOrder::new(kani::any()), 9, 12, 9, 13),
    }

    fixed_insertion! {
        (
            insertion_tagged_08_10,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_value()),
            8,
            10,
            1,
            11
        ),
        (
            insertion_tagged_11_12,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_value()),
            11,
            12,
            1,
            13
        ),
        (
            insertion_tagged_13_14,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_value()),
            13,
            14,
            1,
            15
        ),
    }
    // Split the full-value probe by key. Each case includes both possible tags.
    fixed_insertion! {
        (
            insertion_tagged_15_key_0,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_probe::<0>()),
            15,
            15,
            1,
            16
        ),
        (
            insertion_tagged_15_key_1,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_probe::<1>()),
            15,
            15,
            1,
            16
        ),
        (
            insertion_tagged_15_key_2,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_probe::<2>()),
            15,
            15,
            1,
            16
        ),
        (
            insertion_tagged_15_key_3,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_probe::<3>()),
            15,
            15,
            1,
            16
        ),
        (
            insertion_tagged_16_key_0,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_probe::<0>()),
            16,
            16,
            1,
            17
        ),
        (
            insertion_tagged_16_key_1,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_probe::<1>()),
            16,
            16,
            1,
            17
        ),
        (
            insertion_tagged_16_key_2,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_probe::<2>()),
            16,
            16,
            1,
            17
        ),
        (
            insertion_tagged_16_key_3,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_probe::<3>()),
            16,
            16,
            1,
            17
        ),
        (
            insertion_tagged_from_13_to_15,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_value()),
            13,
            15,
            13,
            16
        ),
        (
            insertion_tagged_from_13_to_17,
            Tagged,
            tagged_two_bit_samples,
            TaggedTwoBitOrder::new(tagged_two_bit_value()),
            16,
            17,
            13,
            18
        ),
    }

    fixed_insertion! {
        (insertion_cell_01_08, Cell<u8>, ordered_cell_samples, CellOrder::new(kani::any::<u8>() & 3), 1, 8, 1, 9),
        (
            insertion_cell_09_12,
            Cell<u8>,
            ordered_cell_samples,
            CellOrder::new(kani::any::<u8>() & 3),
            9,
            12,
            1,
            13
        ),
        (
            insertion_cell_13_14,
            Cell<u8>,
            ordered_cell_samples,
            CellOrder::new(kani::any::<u8>() & 3),
            13,
            14,
            1,
            15
        ),
        (insertion_cell_15, Cell<u8>, ordered_cell_samples, CellOrder::new(kani::any::<u8>() & 3), 15, 15, 1, 16),
        (insertion_cell_16, Cell<u8>, ordered_cell_samples, CellOrder::new(kani::any::<u8>() & 3), 16, 16, 1, 17),
    }

    macro_rules! tagged_fallback {
        ($harness:ident, $cmp:ident, $samples:ident, $probe:expr, $lo:literal, $hi:literal, $unwind:literal $(, $at:literal)?) => {
            #[kani::proof_for_contract(small_sort_fallback)]
            #[kani::stub_verified(insertion_sort_shift_left)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut v: [Tagged; $hi] = $samples();
                let len = length::<$lo, $hi>();
                small_sort_fallback(&mut v[..len], &mut $cmp::new($probe));
                $(kani::cover(len == $at, "tagged fallback returns at length 16");)?
            }
        };
    }

    tagged_fallback!(insertion_fallback_tagged_00_07, TaggedOrder, samples, kani::any(), 0, 7, 9);
    tagged_fallback!(
        insertion_fallback_tagged_08_12,
        TaggedTwoBitOrder,
        tagged_two_bit_samples,
        tagged_two_bit_value(),
        8,
        12,
        14
    );
    tagged_fallback!(
        insertion_fallback_tagged_13_16,
        TaggedTwoBitOrder,
        tagged_two_bit_samples,
        tagged_two_bit_value(),
        13,
        16,
        18,
        16
    );

    #[kani::proof_for_contract(small_sort_fallback)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::unwind(17)]
    fn insertion_fallback_cell_safety() {
        let mut v: [Cell<u8>; 16] = cell_samples();
        let len = length::<0, 16>();
        small_sort_fallback(&mut v[..len], &mut MutatingCellSafety { state: kani::any() });
    }

    macro_rules! leaf_insert_tail_case {
        ($name:ident, $ty:ty, $samples:ident, $cmp:expr, $n:literal, $unwind:literal $(, $solver:ident)?) => {
            #[kani::proof_for_contract(insert_tail)]
            $(#[kani::solver($solver)])?
            #[kani::unwind($unwind)]
            fn $name() {
                let mut v: [$ty; $n] = $samples();
                let len = length::<2, $n>();
                let begin = v.as_mut_ptr();
                assert_eq!(tail_len(begin, begin.wrapping_add(len - 1)), len);
                // SAFETY: The initialized array prefix contains both endpoints, with len >= 2.
                unsafe { insert_tail(begin, begin.add(len - 1), &mut $cmp) };
            }
        };
    }

    leaf_insert_tail_case!(
        leaf_insert_tail_bits,
        BitTagged,
        samples,
        BitOrder::new(kani::any()),
        17,
        18,
        minisat
    );

    leaf_insert_tail_case!(
        leaf_insert_tail_tagged,
        Tagged,
        samples,
        TaggedOrder::new(kani::any()),
        9,
        10
    );

    leaf_insert_tail_case!(
        leaf_insert_tail_nonzero,
        NonZeroU8,
        samples,
        NonZeroOrder::new(kani::any()),
        8,
        9
    );

    #[kani::proof_for_contract(insert_tail)]
    #[kani::unwind(4)]
    fn leaf_insert_tail_unit() {
        let mut v = ();
        let begin = &raw mut v;
        // SAFETY: The aligned pointer refers to an initialized unit, which occupies no bytes.
        unsafe { insert_tail(begin, begin, &mut UnitOrder::new(())) };
    }

    leaf_insert_tail_case!(
        leaf_insert_tail_mutating_cell,
        Cell<u8>,
        cell_samples,
        MutatingCellSafety { state: kani::any() },
        16,
        17,
        minisat
    );

    macro_rules! leaf_sort4_case {
        ($name:ident, $input:expr $(=> $ty:ty)?, $buffer:expr, $cmp:expr) => {
            #[kani::proof_for_contract(sort4_stable)]
            #[kani::unwind(6)]
            fn $name() {
                let input $(: $ty)? = $input;
                let mut dst = $buffer;
                // SAFETY: The input has four initialized elements. Dst is separate, aligned
                // storage for four writes.
                unsafe { sort4_stable(input.as_ptr(), dst.as_mut_ptr().cast(), &mut $cmp) };
            }
        };
    }

    leaf_sort4_case!(
        leaf_sort4_bits, samples() => [BitTagged; 4], MaybeUninit::<[BitTagged; 4]>::uninit(),
        BitOrder::new(kani::any())
    );

    #[kani::proof_for_contract(sort4_stable)]
    #[kani::unwind(6)]
    fn leaf_sort4_tagged() {
        let input: [Tagged; 4] = samples();
        let mut dst = MaybeUninit::<[Tagged; 4]>::uninit();
        // SAFETY: The input has four initialized elements and dst is a separate four-element
        // buffer.
        unsafe {
            sort4_stable(
                input.as_ptr(),
                dst.as_mut_ptr().cast(),
                &mut TaggedOrder::new(kani::any()),
            )
        };
        kani::cover(
            input[0].key == input[1].key && input[0].tag != input[1].tag,
            "sort4 receives equal keys with distinct tags",
        );
    }

    leaf_sort4_case!(leaf_sort4_bool, samples() => [bool; 4], [2u8; 4], BoolOrder::new(kani::any()));

    #[kani::proof_for_contract(sort4_stable)]
    #[kani::unwind(6)]
    fn leaf_sort4_mutating_cell() {
        let mut input: [Cell<u8>; 4] = cell_samples();
        let mut dst = MaybeUninit::<[Cell<u8>; 4]>::uninit();
        // SAFETY: The input has four initialized cells with mutable storage, and dst is a
        // separate four-cell buffer.
        unsafe {
            sort4_stable(
                input.as_mut_ptr(),
                dst.as_mut_ptr().cast(),
                &mut MutatingCellSafety { state: kani::any() },
            )
        };
    }

    // The bool fixtures start with an invalid byte in each output slot, so a missed write
    // cannot pass the validity check.
    #[kani::proof]
    #[kani::stub_verified(sort4_stable)]
    #[kani::unwind(6)]
    fn leaf_sort4_replacement_bool() {
        let input: [bool; 4] = samples();
        let mut dst = [2u8; 4];
        let dst = dst.as_mut_ptr().cast::<bool>();
        // SAFETY: The input has four valid bools and the separate byte array has room and
        // alignment for four bool writes.
        unsafe { sort4_stable(input.as_ptr(), dst, &mut BoolOrder::new(kani::any())) };
        assert!(elements_initialized_and_valid(dst, 4));
        // SAFETY: The validity check established four initialized bools in the destination.
        let output = unsafe { slice::from_raw_parts(dst, 4) };
        kani::cover(!output[0] && output[3], "sort4 replacement can return both bool values");
    }

    macro_rules! leaf_sort8_case {
        ($name:ident, $input:expr $(=> $ty:ty)?, $buffer:expr, $cmp:expr, $unwind:literal $(, $stub:ident)*) => {
            #[kani::proof_for_contract(sort8_stable)]
            $(#[kani::stub_verified($stub)])*
            #[kani::unwind($unwind)]
            fn $name() {
                let mut input $(: $ty)? = $input;
                let mut dst = $buffer;
                let mut scratch = $buffer;
                // SAFETY: The input has eight initialized elements. Dst and scratch are
                // separate, aligned buffers for eight writes each.
                unsafe {
                    sort8_stable(
                        input.as_mut_ptr(),
                        dst.as_mut_ptr().cast(),
                        scratch.as_mut_ptr().cast(),
                        &mut $cmp,
                    )
                };
            }
        };
    }

    leaf_sort8_case!(
        leaf_sort8_bits, samples() => [BitTagged; 8], MaybeUninit::<[BitTagged; 8]>::uninit(),
        BitOrder::new(kani::any()), 10, sort4_stable
    );

    leaf_sort4_case!(
        leaf_sort4_tagged_two_bit,
        tagged_two_bit_samples::<4>(),
        MaybeUninit::<[Tagged; 4]>::uninit(),
        TaggedTwoBitOrder::new(tagged_two_bit_value())
    );

    leaf_sort8_case!(
        leaf_sort8_tagged_two_bit,
        tagged_two_bit_samples::<8>(),
        MaybeUninit::<[Tagged; 8]>::uninit(),
        TaggedTwoBitOrder::new(tagged_two_bit_value()),
        10,
        sort4_stable
    );

    leaf_sort8_case!(
        leaf_sort8_tagged, samples() => [Tagged; 8], MaybeUninit::<[Tagged; 8]>::uninit(),
        TaggedOrder::new(kani::any()), 10, sort4_stable
    );

    leaf_sort8_case!(leaf_sort8_bool, samples() => [bool; 8], [2u8; 8], BoolOrder::new(kani::any()), 10);

    #[kani::proof]
    #[kani::stub_verified(sort8_stable)]
    #[kani::unwind(10)]
    fn leaf_sort8_replacement_bool() {
        let mut input: [bool; 8] = samples();
        let mut dst = [2u8; 8];
        let mut scratch = [2u8; 8];
        let dst = dst.as_mut_ptr().cast::<bool>();
        let scratch = scratch.as_mut_ptr().cast::<bool>();
        // SAFETY: The input has eight valid bools. Each separate byte buffer has room and
        // alignment for eight bool writes.
        unsafe { sort8_stable(input.as_mut_ptr(), dst, scratch, &mut BoolOrder::new(kani::any())) };
        assert!(elements_initialized_and_valid(dst, 8));
        assert!(elements_initialized_and_valid(scratch, 8));
        // SAFETY: The validity check established eight initialized bools in the destination.
        let output = unsafe { slice::from_raw_parts(dst, 8) };
        kani::cover(!output[0] && output[7], "sort8 replacement can return both bool values");
    }

    macro_rules! leaf_swap_case {
        ($name:ident, $ty:ty, $samples:ident, $n:literal, $last:literal, $cmp:expr, $unwind:literal) => {
            #[kani::proof_for_contract(swap_if_less)]
            #[kani::unwind($unwind)]
            fn $name() {
                let mut v: [$ty; $n] = $samples();
                let a = length::<0, $last>();
                let b = length::<0, $last>();
                // SAFETY: Both positions index initialized elements of the same exclusive array.
                unsafe { swap_if_less(v.as_mut_ptr(), a, b, &mut $cmp) };
            }
        };
    }

    leaf_swap_case!(leaf_swap_bits, BitTagged, samples, 13, 12, BitOrder::new(kani::any()), 14);

    leaf_swap_case!(leaf_swap_tagged, Tagged, samples, 13, 12, TaggedOrder::new(kani::any()), 14);

    #[kani::proof_for_contract(swap_if_less)]
    #[kani::unwind(5)]
    fn leaf_swap_valid_nonzero() {
        let mut v: [NonZeroU8; 4] = samples();
        let a = length::<0, 3>();
        let b = length::<0, 3>();
        // SAFETY: Both positions index initialized elements of the same exclusive array.
        unsafe { swap_if_less(v.as_mut_ptr(), a, b, &mut NonZeroOrder::new(kani::any())) };
        assert!(elements_initialized_and_valid(v.as_ptr(), v.len()));
    }

    #[kani::proof_for_contract(swap_if_less)]
    fn leaf_swap_unit_unbounded() {
        let mut v = ();
        // SAFETY: The pointer refers to an initialized unit. Every offset has the same address
        // for a zero-sized element.
        unsafe { swap_if_less(&raw mut v, kani::any(), kani::any(), &mut UnitOrder::new(())) };
    }

    leaf_swap_case!(
        leaf_swap_mutating_cell,
        Cell<u8>,
        cell_samples,
        4,
        3,
        MutatingCellSafety { state: kani::any() },
        5
    );

    leaf_swap_case!(
        leaf_swap_unordered,
        bool,
        samples,
        13,
        12,
        LocalSafety { state: kani::any() },
        14
    );

    leaf_insert_tail_case!(
        leaf_insert_tail_unordered,
        bool,
        samples,
        LocalSafety { state: kani::any() },
        17,
        18,
        minisat
    );

    macro_rules! unordered_insertion {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(unordered_insertion!($($entry)*);)+
        };
        ($harness:ident, $lo:literal, $hi:literal, $offset:literal, $unwind:literal) => {
            #[kani::proof_for_contract(insertion_sort_shift_left)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut v: [bool; $hi] = samples();
                let len = length::<$lo, $hi>();
                insertion_sort_shift_left(
                    &mut v[..len],
                    $offset,
                    &mut LocalSafety { state: kani::any() },
                );
            }
        };
    }

    unordered_insertion! {
        (insertion_unordered_01_08, 1, 8, 1, 10),
        (insertion_unordered_09_12, 9, 12, 9, 14),
        (insertion_unordered_13_17, 13, 17, 13, 19),
    }

    leaf_sort4_case!(leaf_sort4_unordered, samples() => [bool; 4], [2u8; 4], LocalSafety { state: kani::any() });

    leaf_sort8_case!(
        leaf_sort8_unordered, samples() => [bool; 8], [2u8; 8], LocalSafety { state: kani::any() },
        10, sort4_stable, bidirectional_merge
    );

    leaf_sort4_case!(
        leaf_sort4_unit,
        [(); 4],
        MaybeUninit::<[(); 4]>::uninit(),
        UnitOrder::new(())
    );

    leaf_sort4_case!(
        leaf_sort4_non_copy_unit,
        [const { NonCopyUnit }; 4],
        MaybeUninit::<[NonCopyUnit; 4]>::uninit(),
        NonCopyUnitOrder::new(())
    );

    leaf_sort8_case!(
        leaf_sort8_unit,
        [(); 8],
        MaybeUninit::<[(); 8]>::uninit(),
        UnitOrder::new(()),
        10
    );

    leaf_sort8_case!(
        leaf_sort8_non_copy_unit,
        [const { NonCopyUnit }; 8],
        MaybeUninit::<[NonCopyUnit; 8]>::uninit(),
        NonCopyUnitOrder::new(()),
        10
    );
    macro_rules! sort_prefix {
        ($harness:ident, $sort:ident, $ty:ty, $cmp:expr, $lo:literal, $hi:literal, $unwind:literal $(, $solver:ident)? $(; $cover:literal)?) => {
            #[kani::proof_for_contract($sort)]
            $(#[kani::solver($solver)])?
            #[kani::unwind($unwind)]
            fn $harness() {
                let mut v: [$ty; $hi] = samples();
                let len = length::<$lo, $hi>();
                $sort(&mut v[..len], &mut $cmp);
                $(kani::cover(len == $lo, $cover);)?
            }
        };
    }

    sort_prefix!(leaf_sort9_bits, sort9_optimal, BitTagged, BitOrder::new(kani::any()), 9, 12, 13, minisat; "network prefix minimum length");
    sort_prefix!(leaf_sort9_unordered, sort9_optimal, bool, LocalSafety { state: kani::any() }, 9, 12, 13, minisat; "network prefix minimum length");
    sort_prefix!(leaf_sort9_unit, sort9_optimal, (), UnitOrder::new(()), 9, 12, 13; "network prefix minimum length");
    sort_prefix!(leaf_sort13_unit, sort13_optimal, (), UnitOrder::new(()), 13, 17, 18; "network prefix minimum length");

    leaf_sort8_case!(
        leaf_sort8_tail,
        bit_tail_samples::<8>(),
        MaybeUninit::<[BitTagged; 8]>::uninit(),
        BitTailOrder::new(kani::any()),
        6
    );

    type UnorderedBitSafety = LocalSafety;

    impl Comparator<BitTagged> for UnorderedBitSafety {
        fn model() -> ComparatorModel {
            ComparatorModel::LocalBool
        }
    }

    macro_rules! sort8_shared_scratch {
        ($(($($entry:tt)*)),+ $(,)?) => {
            $(sort8_shared_scratch!($($entry)*);)+
        };
        ($harness:ident, $ty:ty, $input:expr, $backing:expr, $cmp:expr $(, $stub:ident)?) => {
            #[kani::proof_for_contract(sort8_stable)]
            $(#[kani::stub_verified($stub)])?
            #[kani::unwind(10)]
            fn $harness() {
                let mut input: [$ty; 8] = $input;
                let mut backing = $backing;
                let base = backing.as_mut_ptr().cast::<$ty>();
                let len = length::<16, 32>();
                let (dst_off, scratch_off) = if kani::any() {
                    (0, len)
                } else {
                    (len / 2, len + 8)
                };
                // SAFETY: The input is initialized and separate from backing. The two
                // eight-element regions fit and are disjoint.
                unsafe {
                    sort8_stable(
                        input.as_mut_ptr(),
                        base.add(dst_off),
                        base.add(scratch_off),
                        &mut $cmp,
                    );
                }
            }
        };
    }

    sort8_shared_scratch! {
        (
            leaf_sort8_bits_shared_scratch,
            BitTagged,
            samples(),
            [MaybeUninit::<BitTagged>::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN],
            BitOrder::new(kani::any()),
            sort4_stable
        ),
        (
            leaf_sort8_tail_shared_scratch,
            BitTagged,
            bit_tail_samples::<8>(),
            [MaybeUninit::<BitTagged>::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN],
            BitTailOrder::new(kani::any())
        ),
        (
            leaf_sort8_unordered_shared_scratch,
            BitTagged,
            samples(),
            [MaybeUninit::<BitTagged>::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN],
            UnorderedBitSafety { state: kani::any() }
        ),
        (
            leaf_sort8_tagged_shared_scratch,
            Tagged,
            samples(),
            [MaybeUninit::<Tagged>::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN],
            TaggedOrder::new(kani::any()),
            sort4_stable
        ),
        (
            leaf_sort8_tagged_two_bit_shared_scratch,
            Tagged,
            tagged_two_bit_samples::<8>(),
            [MaybeUninit::<Tagged>::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN],
            TaggedTwoBitOrder::new(tagged_two_bit_value()),
            sort4_stable
        ),
        (
            leaf_sort8_unit_shared_scratch,
            (),
            [(); 8],
            [MaybeUninit::<()>::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN],
            UnitOrder::new(())
        ),
        (
            leaf_sort8_bool_shared_scratch,
            bool,
            samples(),
            [2u8; SMALL_SORT_GENERAL_SCRATCH_LEN],
            BoolOrder::new(kani::any())
        ),
    }

    #[kani::proof_for_contract(sort9_optimal)]
    #[kani::solver(minisat)]
    #[kani::unwind(13)]
    fn leaf_sort9_spike() {
        let len = length::<9, 12>();
        let mut v = bit_spike_samples::<12>(len);
        sort9_optimal(&mut v[..len], &mut BitSpikeOrder::new(kani::any()));
    }

    macro_rules! leaf_sort13_case {
        ($name:ident, $v:ident, { $($setup:tt)* }, $cmp:expr $(, $len:ident)?) => {
            #[kani::proof_for_contract(sort13_optimal)]
            #[kani::solver(z3)]
            #[kani::unwind(1)]
            fn $name() {
                $($setup)*
                leaf_sort13_case!(@run $v, $cmp $(, $len)?);
            }
        };
        (@run $v:ident, $cmp:expr) => {
            sort13_optimal(&mut $v, &mut $cmp)
        };
        (@run $v:ident, $cmp:expr, $len:ident) => {
            let region = match $len {
                14 => &mut $v[..14],
                15 => &mut $v[..15],
                16 => &mut $v[..16],
                17 => &mut $v[..17],
                _ => unreachable!(),
            };
            sort13_optimal(region, &mut $cmp)
        };
    }

    leaf_sort13_case!(
        leaf_sort13_spike_13,
        v,
        {
            let mut v = bit_spike_samples::<13>(13);
        },
        BitSpikeOrder::new(kani::any())
    );

    leaf_sort13_case!(
        leaf_sort13_spike_14_17,
        v,
        {
            let len = length::<14, 17>();
            let mut v = bit_spike_samples::<17>(len);
            let mut cmp = BitSpikeOrder::new(kani::any());
        },
        cmp,
        len
    );

    leaf_sort13_case!(
        leaf_sort13_unordered_13,
        v,
        {
            let mut v: [bool; 13] = samples();
        },
        LocalSafety { state: false }
    );

    leaf_sort13_case!(
        leaf_sort13_unordered_14_17,
        v,
        {
            let mut v: [bool; 17] = samples();
            let len = length::<14, 17>();
            let mut cmp = LocalSafety { state: false };
        },
        cmp,
        len
    );

    #[kani::proof]
    #[kani::unwind(1)]
    fn leaf_sort13_full_bits() {
        let mut v: [BitTagged; 17] = samples();
        let len = length::<13, 17>();
        let mut cmp = BitOrder::new(kani::any());
        let before = probe_count(v.as_ptr(), 13, &cmp);
        sort13_optimal(&mut v[..len], &mut cmp);
        assert!(is_sorted::<_, BitOrder>(v.as_ptr(), 13));
        assert!(probe_count(v.as_ptr(), 13, &cmp) == before);
        kani::cover(
            len == 17 && !v[0].key() && v[12].key(),
            "sort13 reaches length seventeen with mixed keys",
        );
    }

    #[cfg(kani_smallsort_controls)]
    #[kani::proof]
    #[kani::unwind(6)]
    fn negative_control_unsorted_output() {
        let first = BitTagged::from_parts(false, true);
        let second = BitTagged::from_parts(true, false);
        let input = [first, second];
        let output = [second, first];
        let cmp = BitOrder::new(kani::any());
        assert_eq!(probe_count(input.as_ptr(), 2, &cmp), probe_count(output.as_ptr(), 2, &cmp));
        kani::cover(
            cmp.matches(&first) && output[0].key() && !output[1].key(),
            "the selected probe is present in the reversed output",
        );
        kani::internal::check(
            is_sorted::<_, BitOrder>(output.as_ptr(), 2),
            "the output is in key order",
        );
    }

    #[cfg(kani_smallsort_controls)]
    #[kani::proof]
    #[kani::unwind(10)]
    fn negative_control_invalid_bool() {
        let mut dst = [0u8; 8];
        dst[7] = 2 + u8::from(kani::any::<bool>());
        kani::cover(dst[7] == 2, "the eighth bool slot can contain byte 2");
        kani::internal::check(
            elements_initialized_and_valid(dst.as_ptr().cast::<bool>(), 8),
            "all eight bool slots contain valid bytes",
        );
    }

    #[cfg(kani_smallsort_controls)]
    #[kani::proof]
    #[kani::stub_verified(sort4_stable)]
    #[kani::unwind(6)]
    fn negative_control_sort4_overlap() {
        let mut v = [kani::any(), false, true, true];
        let base = v.as_mut_ptr();
        kani::cover(!v[0] && v[3], "mixed bool keys reach the overlapping sort4 call");
        // SAFETY: The pointer has four initialized bools and room for four writes. The control
        // deliberately violates disjointness.
        unsafe { sort4_stable(base, base, &mut BoolOrder::new(false)) };
    }

    #[cfg(kani_smallsort_controls)]
    #[kani::proof]
    #[kani::unwind(6)]
    fn negative_control_tag_multiplicity() {
        let equal_key = kani::any();
        let input = [Tagged { key: equal_key, tag: 0 }, Tagged { key: equal_key, tag: 1 }];
        let output = [input[0], input[0]];
        assert!(is_sorted::<_, TaggedOrder>(output.as_ptr(), 2));
        let cmp = TaggedOrder::new(input[1]);
        kani::cover(
            equal_key == 27 && input[0].tag != input[1].tag && output[0].tag == output[1].tag,
            "equal-key output duplicates one tag and omits the other",
        );
        kani::internal::check(
            probe_count(input.as_ptr(), 2, &cmp) == probe_count(output.as_ptr(), 2, &cmp),
            "each full value retains its multiplicity",
        );
    }

    #[cfg(kani_smallsort_controls)]
    #[kani::proof]
    #[kani::unwind(4)]
    fn negative_control_duplicate_drop() {
        let key = kani::any();
        DROPS.store(0, Ordering::Relaxed);
        drop(DropCounter { id: 0, key, tag: 0 });
        kani::cover(
            key == 0 && DROPS.load(Ordering::Relaxed) == 1,
            "the first drop of id zero is recorded",
        );
        drop(DropCounter { id: 0, key: 0, tag: 0 });
        check_drops(1);
    }

    #[cfg(kani_smallsort_controls)]
    #[kani::proof]
    #[kani::stub_verified(bidirectional_merge)]
    #[kani::unwind(17)]
    fn negative_control_merge_domain() {
        let v = [Tagged { key: kani::any(), tag: 0 }; 15];
        let mut dst = MaybeUninit::<[Tagged; 15]>::uninit();
        kani::cover(
            v[0].key == 0 && !tagged_merge_length(v.len()),
            "a sorted length-15 input reaches the restricted merge call",
        );
        // SAFETY: The input has length 15 and dst is a separate buffer with room for 15 writes.
        // This control violates the modeled length domain.
        unsafe { bidirectional_merge(&v, dst.as_mut_ptr().cast(), &mut TaggedOrder::new(v[0])) };
    }
}
