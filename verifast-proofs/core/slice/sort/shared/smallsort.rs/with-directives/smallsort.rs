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
        kani::requires(
            verify::contract_length::<T, F>(verify::Contract::StableDefault, v.len()) &&
            verify::input_in_domain(v, is_less) &&
            (size_of::<T>() == 0 || _scratch.len() <= SMALL_SORT_GENERAL_SCRATCH_LEN)
        )
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(
            |_| verify::input_in_domain(v, is_less) &&
            verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less))
        )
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
        kani::requires(
            verify::contract_length::<T, F>(verify::Contract::StableFreeze, v.len()) &&
            (size_of::<T>() == 0 || scratch.len() <= SMALL_SORT_GENERAL_SCRATCH_LEN) && (v.len() < 2 || scratch.len().saturating_sub(16) >= v.len()) &&
            verify::input_in_domain(v, is_less) &&
            verify::fixed_prefix_input(verify::Contract::StableFreeze, v, is_less) &&
            verify::stable_scratch_capacity::<T, F>(v.len(), scratch.len())
        )
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), verify::scratch_frame(scratch, v.len()), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(
            |_| verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less))
        )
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
        kani::requires(
            verify::contract_length::<T, F>(verify::Contract::UnstableDefault, v.len()) &&
            verify::input_in_domain(v, is_less)
        )
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(
            |_| verify::input_in_domain(v, is_less) &&
            verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less))
        )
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
        kani::requires(
            verify::contract_length::<T, F>(verify::Contract::UnstableFreeze, v.len()) &&
            verify::input_in_domain(v, is_less)
        )
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(
            |_| verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less))
        )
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
        kani::requires(
            verify::contract_length::<T, F>(verify::Contract::FreezeDefault, v.len()) &&
            verify::input_in_domain(v, is_less)
        )
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(
            |_| verify::padding_preserved(v, is_less) &&
            verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less))
        )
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
        kani::requires(
            verify::contract_length::<T, F>(verify::Contract::FreezeCopy, v.len()) &&
            verify::input_in_domain(v, is_less) &&
            verify::fixed_prefix_input(verify::Contract::FreezeCopy, v, is_less)
        )
    )]
    #[cfg_attr(
        kani,
        kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
    )]
    #[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
    #[cfg_attr(
        kani,
        kani::ensures(
            |_| verify::padding_preserved(v, is_less) &&
            verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
            verify::probe_count(v.as_ptr(), v.len(), is_less) ==
            old(verify::probe_count(v.as_ptr(), v.len(), is_less))
        )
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
    kani::requires(
        verify::contract_length::<T, F>(verify::Contract::Fallback, v.len()) &&
        verify::input_in_domain(v, is_less)
    )
)]
#[cfg_attr(
    kani,
    kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::input_in_domain(v, is_less) &&
        verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
        verify::probe_count(v.as_ptr(), v.len(), is_less) ==
        old(verify::probe_count(v.as_ptr(), v.len(), is_less))
    )
)]
fn small_sort_fallback<T, F: FnMut(&T, &T) -> bool>(v: &mut [T], is_less: &mut F) {
    if v.len() >= 2 {
        insertion_sort_shift_left(v, 1, is_less);
    }
}

#[cfg_attr(
    kani,
    kani::requires(
        verify::contract_length::<T, F>(verify::Contract::General, v.len()) &&
        verify::input_in_domain(v, is_less)
    )
)]
#[cfg_attr(
    kani,
    kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::padding_preserved(v, is_less) &&
        verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
        verify::probe_count(v.as_ptr(), v.len(), is_less) ==
        old(verify::probe_count(v.as_ptr(), v.len(), is_less))
    )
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
    kani::requires(
        verify::contract_length::<T, F>(verify::Contract::GeneralWithScratch, v.len()) &&
        verify::input_in_domain(v, is_less) &&
        verify::fixed_prefix_input(verify::Contract::GeneralWithScratch, v, is_less) &&
        (size_of::<T>() == 0 || scratch.len() <= SMALL_SORT_GENERAL_SCRATCH_LEN) &&
        (v.len() < 2 || scratch.len().saturating_sub(16) >= v.len()) &&
        verify::stable_scratch_capacity::<T, F>(v.len(), scratch.len())
    )
)]
#[cfg_attr(
    kani,
    kani::modifies(
        (verify::comparator_frame::<T, F>(is_less)),
        verify::block_frame(v),
        verify::remainder_frame(v),
        verify::scratch_frame(scratch, v.len())
    )
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::sorted_result(v, is_less, old(verify::scratch_witness(v, is_less)))
    )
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
    kani::requires(
        verify::contract_length::<T, F>(verify::Contract::Network, v.len()) &&
        verify::input_in_domain(v, is_less)
    )
)]
#[cfg_attr(
    kani,
    kani::modifies(verify::slice_frame(v), (verify::comparator_frame::<T, F>(is_less)))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
        verify::probe_count(v.as_ptr(), v.len(), is_less) ==
        old(verify::probe_count(v.as_ptr(), v.len(), is_less))
    )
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
    kani::requires(
        verify::contract_length::<T, F>(verify::Contract::SwapPosition, a_pos) &&
        verify::contract_length::<T, F>(verify::Contract::SwapPosition, b_pos) &&
        verify::valid_position(v_base, a_pos) && verify::valid_position(v_base, b_pos)
    )
)]
#[cfg_attr(
    kani,
    kani::modifies(v_base.wrapping_add(a_pos), v_base.wrapping_add(b_pos))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::valid_position(v_base, a_pos) &&
        verify::valid_position(v_base, b_pos) &&
        (!verify::orders_values::<T, F>() || verify::pair_values::<T, F>(v_base, a_pos, b_pos) ==
        verify::sorted_pair(old(verify::pair_values::<T, F>(v_base, a_pos, b_pos))))
    )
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
    kani::requires(
        verify::contract_length::<T, F>(verify::Contract::Sort9, v.len()) &&
        verify::input_in_domain(v, is_less)
    )
)]
#[cfg_attr(kani, kani::modifies((v.as_mut_ptr().cast::<verify::NetworkPrefix<T, 9>>())))]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::input_in_domain(v, is_less) &&
        verify::is_sorted::<T, F>(v.as_ptr(), 9) &&
        verify::probe_count(v.as_ptr(), 9, is_less) ==
        old(verify::probe_count(v.as_ptr(), 9, is_less))
    )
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
    kani::requires(
        verify::contract_length::<T, F>(verify::Contract::Sort13, v.len()) &&
        verify::input_in_domain(v, is_less)
    )
)]
#[cfg_attr(
    kani,
    // The three arrays cover the same thirteen slots and bound each stub's initialization loop.
    kani::modifies(
        v.as_mut_ptr().cast::<[T; 4]>(),
        v.as_mut_ptr().wrapping_add(4).cast::<[T; 4]>(),
        v.as_mut_ptr().wrapping_add(8).cast::<[T; 5]>()
    )
)]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::input_in_domain(v, is_less) &&
        verify::is_sorted::<T, F>(v.as_ptr(), 13) &&
        verify::probe_count(v.as_ptr(), 13, is_less) ==
        old(verify::probe_count(v.as_ptr(), 13, is_less))
    )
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
    kani::requires(
        verify::valid_tail(begin, tail) &&
        verify::contract_length::<T, F>(verify::Contract::InsertTail, verify::tail_len(begin, tail)) &&
        verify::elements_initialized_and_valid(begin, verify::tail_len(begin, tail)) &&
        verify::tail_in_domain(begin, tail, is_less) &&
        verify::is_sorted::<T, F>(begin, verify::tail_len(begin, tail).wrapping_sub(1))
    )
)]
#[cfg_attr(
    kani,
    kani::modifies(
        (verify::comparator_frame::<T, F>(is_less)),
        verify::output_block_frame(begin, verify::tail_len(begin, tail)),
        verify::output_remainder_frame(begin, verify::tail_len(begin, tail))
    )
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::elements_initialized_and_valid(begin, verify::tail_len(begin, tail)) &&
        verify::tail_in_domain(begin, tail, is_less) &&
        verify::is_sorted::<T, F>(begin, verify::tail_len(begin, tail)) &&
        verify::probe_count(begin, verify::tail_len(begin, tail), is_less) ==
        old(verify::probe_count(begin, verify::tail_len(begin, tail), is_less))
    )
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
    kani::requires(
        verify::contract_length::<T, F>(verify::Contract::Insertion, v.len()) &&
        verify::input_in_domain(v, is_less) &&
        verify::fixed_prefix_input(verify::Contract::Insertion, v, is_less) &&
        verify::insertion_offset::<T, F>(v.len(), offset) &&
        verify::is_sorted::<T, F>(v.as_ptr(), offset)
    )
)]
#[cfg_attr(
    kani,
    kani::modifies(verify::block_frame(v), verify::remainder_frame(v), (verify::comparator_frame::<T, F>(is_less)))
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::input_in_domain(v, is_less) &&
        verify::is_sorted::<T, F>(v.as_ptr(), v.len()) &&
        verify::probe_count(v.as_ptr(), v.len(), is_less) ==
        old(verify::probe_count(v.as_ptr(), v.len(), is_less))
    )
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
    kani::requires(
        verify::contract_length::<T, F>(verify::Contract::Sort4, 4) &&
        crate::ub_checks::can_dereference(v_base.cast::<[T; 4]>()) &&
        crate::ub_checks::can_write(dst.cast::<[T; 4]>()) &&
        verify::disjoint(v_base, dst, 4) &&
        // SAFETY: The preceding checks establish that v_base points to four initialized elements.
        verify::input_in_domain(unsafe { slice::from_raw_parts(v_base, 4) }, is_less)
    )
)]
#[cfg_attr(
    kani,
    kani::modifies((verify::comparator_frame::<T, F>(is_less)), verify::sort4_source_frame(v_base, is_less), dst.cast::<[T; 4]>())
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::elements_initialized_and_valid(dst, 4) &&
        // SAFETY: The preceding check establishes that dst contains four initialized elements.
        verify::input_in_domain(unsafe { slice::from_raw_parts(dst, 4) }, is_less) &&
        verify::is_sorted::<T, F>(dst, 4) &&
        verify::probe_count(dst, 4, is_less) ==
        old(verify::probe_count(v_base, 4, is_less))
    )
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
    kani::requires(
        verify::contract_length::<T, F>(verify::Contract::Sort8, 8) &&
        crate::ub_checks::can_dereference(v_base.cast::<[T; 8]>()) &&
        crate::ub_checks::can_write(dst.cast::<[T; 8]>()) &&
        crate::ub_checks::can_write(scratch_base.cast::<[T; 8]>()) &&
        verify::disjoint(v_base, scratch_base, 8) &&
        verify::disjoint(scratch_base, dst, 8) &&
        // SAFETY: The preceding checks establish that v_base points to eight initialized
        // elements.
        verify::input_in_domain(unsafe { slice::from_raw_parts(v_base, 8) }, is_less)
    )
)]
#[cfg_attr(
    kani,
    kani::modifies(
        (verify::comparator_frame::<T, F>(is_less)),
        (dst.cast::<verify::Sort8Output<T, F>>()),
        (scratch_base.cast::<verify::Sort8Output<T, F>>())
    )
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::elements_initialized_and_valid(dst, 8) &&
        // SAFETY: The preceding check establishes that dst contains eight initialized elements.
        verify::input_in_domain(unsafe { slice::from_raw_parts(dst, 8) }, is_less) &&
        verify::sort8_workspace_in_domain(scratch_base, is_less) &&
        verify::is_sorted::<T, F>(dst, 8) &&
        verify::probe_count(dst, 8, is_less) ==
        old(verify::probe_count(v_base, 8, is_less))
    )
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
    kani::requires(
        verify::merge_length::<T, F>(v.len()) &&
        verify::merge_in_domain(v, is_less) &&
        verify::padding_preserved(v, is_less) &&
        verify::sorted_halves::<T, F>(v) &&
        crate::ub_checks::can_write(ptr::slice_from_raw_parts_mut(dst, v.len())) &&
        verify::disjoint(v.as_ptr(), dst, v.len())
    )
)]
#[cfg_attr(
    kani,
    kani::modifies(
        verify::merge_block_frame(dst, v.len(), is_less),
        verify::merge_full_frame(dst, v.len(), is_less),
        verify::output_remainder_frame(dst, v.len()),
        (verify::comparator_frame::<T, F>(is_less))
    )
)]
#[cfg_attr(kani, kani::panics_only_if(!verify::orders_values::<T, F>()))]
#[cfg_attr(
    kani,
    kani::ensures(
        |_| verify::elements_initialized_and_valid(dst, v.len()) &&
        // SAFETY: The preceding check establishes that all v.len() output elements are
        // initialized.
        verify::sorted_result(
            unsafe { slice::from_raw_parts(dst, v.len()) },
            is_less,
            old(verify::merge_witness(v, is_less))
        )
    )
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
        fn values_in_domain(v: &[T]) -> bool;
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

        default fn values_in_domain(_: &[T]) -> bool {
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
            (StableDefault | UnstableDefault, Cell) => {
                matches!(len, 0..=6 | 8 | SMALL_SORT_FALLBACK_THRESHOLD)
            }
            (StableDefault | UnstableDefault, MutatingCell) => matches!(len, 0..=6 | 8),
            (StableFreeze, Bits) => matches!(len, 0 | 2 | 16 | 17),
            (GeneralWithScratch, Bits) => matches!(len, 0..=2 | 8 | 9 | 16 | 17),
            (StableFreeze | GeneralWithScratch, BitTail) => len == SMALL_SORT_GENERAL_THRESHOLD,
            (StableFreeze | GeneralWithScratch, Unit | NonCopyUnit)
            | (FreezeDefault, NonCopyUnit) => {
                matches!(len, 0..=2 | 8 | 16 | SMALL_SORT_GENERAL_THRESHOLD)
            }
            (StableFreeze, Drop) => matches!(len, 2 | 8),
            (UnstableFreeze | FreezeCopy | Network, Bits) => matches!(len, 0..=2 | 8 | 9 | 12),
            (UnstableFreeze | FreezeCopy | Network, BitSpike) => {
                matches!(len, 13 | 16..=19 | SMALL_SORT_NETWORK_THRESHOLD)
            }
            (Network, Unit) => len < 18,
            (UnstableFreeze, Drop) => matches!(len, 2 | 4 | 8),
            (FreezeDefault, NonCopy) => len == 8,
            (FreezeDefault, LargeNonCopy) => len <= 7,
            (FreezeCopy, Wide | Bytes17) => len == 16,
            (FreezeCopy, LargeCopy) => matches!(len, 0 | 2 | SMALL_SORT_FALLBACK_THRESHOLD),
            (Fallback, Tagged) => len <= 7,
            (General, Bits) => len <= 2,
            (General, Wide) => len == 16,
            (GeneralWithScratch, LocalBool) => matches!(len, 0 | 3 | 8),
            (Network, LocalBool) => {
                matches!(len, 0..=2 | 8 | 9 | 12 | 13 | 16..=19 | SMALL_SORT_NETWORK_THRESHOLD)
            }
            (GeneralWithScratch, Bytes17) => len == 16,
            (GeneralWithScratch, Tagged) => matches!(len, 0 | 2 | 8),
            (SwapPosition, BitSpike) => len < 13,
            // The fixed-network models leave comparator state intact.
            (Sort9, Bits) => matches!(len, 9..=12),
            (Sort9, Unit) => matches!(len, 9..=12),
            (Sort9, BitSpike) => matches!(len, 9 | 10),
            (Sort9, LocalBool) => matches!(len, 9 | 10 | 12),
            (Sort13, BitSpike | LocalBool) => matches!(len, 13 | 16 | 17),
            (Sort13, Unit) => matches!(len, 13..=17),
            (InsertTail, Bits | LocalBool) => matches!(len, 2..=17),
            (InsertTail, Bytes17) => matches!(len, 2..=8),
            (InsertTail, MutatingCell) => matches!(len, 2..=16),
            (InsertTail, LargeCopy) => len == 16,
            (Insertion, Unit) => len >= 1,
            (Insertion, Bits) => matches!(len, 1..=12 | 16),
            (Insertion, LocalBool) => matches!(len, 2 | 8..=10 | 12 | 13 | 16 | 17),
            (Insertion, BitSpike) => matches!(len, 9 | 10 | 13 | 16 | 17),
            (Insertion, Tagged) => matches!(len, 1..=7 | 9..=12),
            (Insertion, Cell | MutatingCell) => matches!(len, 1..=8 | 16),
            (Insertion, LargeCopy) => matches!(len, 1 | 2 | 8 | 16),
            (Sort4, Bits | Tagged | Bytes17 | Bool | MutatingCell | LocalBool) => len == 4,
            (Sort8, Bits | BitTail | Bool | Unit | NonCopyUnit | Wide) => len == 8,
            _ => false,
        }
    }

    pub(super) fn insertion_offset<T, F: Comparator<T>>(len: usize, offset: usize) -> bool {
        use ComparatorModel::*;

        contract_length::<T, F>(Contract::Insertion, len)
            && match F::model() {
                Unit => (1..=len).contains(&offset),
                MutatingCell if len == 16 => offset == 15,
                Cell | MutatingCell | LargeCopy => offset == 1,
                Tagged => offset == if len <= 7 { 1 } else { 9 },
                Bits if len == 16 => offset == 15,
                Bits | LocalBool | BitSpike => {
                    offset
                        == if len >= 13 {
                            13
                        } else if len >= 9 {
                            9
                        } else {
                            1
                        }
                }
                _ => false,
            }
    }

    pub(super) fn input_in_domain<T, F: Comparator<T>>(v: &[T], _: &F) -> bool {
        F::input_in_domain(v)
    }

    pub(super) fn stable_scratch_capacity<T, F: Comparator<T>>(
        len: usize,
        capacity: usize,
    ) -> bool {
        match F::model() {
            ComparatorModel::Bytes17 => capacity == SMALL_SORT_GENERAL_SCRATCH_LEN,
            ComparatorModel::Bits | ComparatorModel::LocalBool => {
                len <= 2
                    || capacity.checked_sub(16) == Some(len)
                    || capacity == SMALL_SORT_GENERAL_SCRATCH_LEN
            }
            ComparatorModel::Drop | ComparatorModel::Tagged => {
                len < 2 || capacity.checked_sub(16) == Some(len)
            }
            _ => true,
        }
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
        default fn any() -> Self {
            // A symbolic slice length can otherwise unwind another loop per block.
            Self([T::any(), T::any(), T::any(), T::any(), T::any(), T::any(), T::any(), T::any()])
        }
    }

    impl kani::Arbitrary for Block<bool> {
        fn any() -> Self {
            // Every bit is independent, so one byte generates all 256 valid blocks.
            let bits = kani::any::<u8>();
            Self([
                bits & 0x01 != 0,
                bits & 0x02 != 0,
                bits & 0x04 != 0,
                bits & 0x08 != 0,
                bits & 0x10 != 0,
                bits & 0x20 != 0,
                bits & 0x40 != 0,
                bits & 0x80 != 0,
            ])
        }
    }

    #[repr(transparent)]
    pub(super) struct Sort8Output<T, F>([T; 8], crate::marker::PhantomData<F>);

    impl<T: kani::Arbitrary, F> kani::Arbitrary for Sort8Output<T, F> {
        default fn any() -> Self {
            Self(kani::any(), crate::marker::PhantomData)
        }
    }

    impl kani::Arbitrary for Sort8Output<BitTagged, BitTailOrder> {
        fn any() -> Self {
            // The BitTail sort8 contract requires eight canonical values in both outputs.
            Self([BitTagged::from_parts(true, false); 8], crate::marker::PhantomData)
        }
    }

    pub(super) fn sort8_workspace_in_domain<T, F: Comparator<T>>(base: *const T, _: &F) -> bool {
        if F::model() != ComparatorModel::BitTail {
            return true;
        }
        can_dereference(base.cast::<[T; 8]>())
            // SAFETY: The preceding check establishes eight readable and valid elements.
            && F::input_in_domain(unsafe { slice::from_raw_parts(base, 8) })
    }

    #[repr(transparent)]
    pub(super) struct NetworkPrefix<T, const N: usize, F = ()>(
        [T; N],
        crate::marker::PhantomData<F>,
    );

    impl<T: kani::Arbitrary, const N: usize, F> kani::Arbitrary for NetworkPrefix<T, N, F> {
        default fn any() -> Self {
            // The fixed prefixes are initialized without a loop when a verified stub writes them.
            Self(samples(), crate::marker::PhantomData)
        }
    }

    impl kani::Arbitrary for NetworkPrefix<BitTagged, SMALL_SORT_NETWORK_THRESHOLD, BitTailOrder> {
        fn any() -> Self {
            // The verified BitTail merge leaves one lower key followed by canonical values.
            let mut values = [BitTagged::from_parts(true, false); SMALL_SORT_NETWORK_THRESHOLD];
            values[0] = BitTagged::from_parts(false, kani::any());
            Self(values, crate::marker::PhantomData)
        }
    }

    pub(super) fn output_block_frame<T>(base: *mut T, len: usize) -> *mut [Block<T>] {
        output_frame(base.cast::<Block<T>>(), len.wrapping_shr(3))
    }

    pub(super) fn output_remainder_frame<T>(base: *mut T, len: usize) -> *mut [T] {
        output_frame(base.wrapping_add(len & !7), len & 7)
    }

    fn uses_full_merge_frame<T, F: Comparator<T>>(len: usize) -> bool {
        matches!(F::model(), ComparatorModel::LocalBool | ComparatorModel::BitTail)
            && len == SMALL_SORT_NETWORK_THRESHOLD
    }

    pub(super) fn merge_block_frame<T, F: Comparator<T>>(
        dst: *mut T,
        len: usize,
        _: &F,
    ) -> *mut [Block<T>] {
        let count = if uses_full_merge_frame::<T, F>(len) { 0 } else { len };
        output_block_frame(dst, count)
    }

    pub(super) fn merge_full_frame<T, F: Comparator<T>>(
        dst: *mut T,
        len: usize,
        _: &F,
    ) -> *mut [NetworkPrefix<T, SMALL_SORT_NETWORK_THRESHOLD, F>] {
        // The verified stub generates the fixed-size output in one assignment.
        output_frame(dst.cast(), usize::from(uses_full_merge_frame::<T, F>(len)))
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
        // The second sort8 workspace spans scratch[25..33] at length 17.
        let used = if size_of::<T>() == 0 || len < 2 {
            0
        } else if size_of::<T>() <= 16 && len >= 16 {
            len.wrapping_add(16)
        } else {
            len
        };
        ptr::slice_from_raw_parts_mut(scratch.as_mut_ptr(), used.min(scratch.len()))
    }

    pub(super) fn scratch_witness<T, F: Comparator<T>>(v: &[T], cmp: &F) -> usize {
        if F::model() == ComparatorModel::BitTail && v.len() == SMALL_SORT_GENERAL_THRESHOLD {
            usize::from(F::swap_tag(&v[SMALL_SORT_GENERAL_THRESHOLD - 1]))
        } else {
            probe_count(v.as_ptr(), v.len(), cmp)
        }
    }

    pub(super) fn sorted_result<T, F: Comparator<T>>(v: &[T], cmp: &F, witness: usize) -> bool {
        if F::model() != ComparatorModel::BitTail {
            return padding_preserved(v, cmp)
                && is_sorted::<T, F>(v.as_ptr(), v.len())
                && probe_count(v.as_ptr(), v.len(), cmp) == witness;
        }
        if v.len() != SMALL_SORT_GENERAL_THRESHOLD || size_of::<T>() != 1 {
            return false;
        }
        // The BitTail comparator has byte elements and the input has one lower key.
        // SAFETY: This model uses initialized BitTagged bytes and both byte arrays fit in v.
        let base = v.as_ptr().cast::<[u8; 16]>();
        let (first, last) =
            unsafe { (u128::from_le_bytes(*base), u128::from_le_bytes(*base.add(1))) };
        let common = u128::from_le_bytes([2; 16]);
        (first == ((common & !0xff) | witness as u128)) & (last == common)
    }

    pub(super) fn merge_witness<T, F: Comparator<T>>(v: &[T], cmp: &F) -> usize {
        match (F::model(), v.len()) {
            (ComparatorModel::BitTail, SMALL_SORT_GENERAL_THRESHOLD) => {
                usize::from(F::swap_tag(&v[SMALL_SORT_GENERAL_THRESHOLD / 2]))
            }
            (ComparatorModel::BitTail, _) => 0,
            _ => probe_count(v.as_ptr(), v.len(), cmp),
        }
    }

    // List before thin `*mut T` / `*mut [T; N]` targets so ZST filtering in Kani 0.68.0 does not shift tuple indices.
    pub(super) fn comparator_frame<T, F: Comparator<T>>(cmp: &mut F) -> *mut [bool] {
        // The mutating Cell model writes its leading state field. The other comparators
        // leave their state unchanged.
        let len = usize::from(matches!(F::model(), ComparatorModel::MutatingCell));
        ptr::slice_from_raw_parts_mut((cmp as *mut F).cast::<bool>(), len)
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
        (32, $step:tt) => {
            repeat!(16, $step); repeat!(16, $step)
        };
    }

    pub(super) fn fixed_prefix_input<T, F: Comparator<T>>(
        contract: Contract,
        v: &[T],
        _: &F,
    ) -> bool {
        let len = match (contract, F::model()) {
            (_, ComparatorModel::Bytes17) => 16,
            (Contract::FreezeCopy | Contract::Insertion, ComparatorModel::LargeCopy)
                if v.len() == 16 =>
            {
                16
            }
            _ => return true,
        };
        if v.len() != len {
            return false;
        }
        let mut matches = true;
        let mut i = 0;
        repeat!(32, {
            if i < len - 1 {
                matches &= F::key(&v[i]) == 1 && F::swap_tag(&v[i]) == 0;
                i += 1;
            }
        });
        matches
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
        if F::model() == ComparatorModel::Wide {
            return F::values_in_domain(v);
        }
        if F::model() == ComparatorModel::BitTail {
            if v.len() != SMALL_SORT_GENERAL_THRESHOLD || size_of::<T>() != 1 {
                return false;
            }
            // SAFETY: This model uses BitTagged bytes and both 16-byte arrays fit in v.
            let base = v.as_ptr().cast::<[u8; 16]>();
            let (left, right) =
                unsafe { (u128::from_le_bytes(*base), u128::from_le_bytes(*base.add(1))) };
            let common = u128::from_le_bytes([2; 16]);
            return (left == common) & (right >> 8 == common >> 8) & ((right & 0xff) < 2);
        }
        if F::model() != ComparatorModel::BitSpike {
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
        // Subtract offsets within one allocation to keep constant insertion positions
        // constant in the DFCC write set. valid_tail checks the quotient against the byte stride.
        let bytes = kani::mem::pointer_offset(tail).wrapping_sub(kani::mem::pointer_offset(begin));
        match const { size_of::<T>() } {
            1 => bytes.wrapping_add(1),
            2 => bytes.wrapping_shr(1).wrapping_add(1),
            4 => bytes.wrapping_shr(2).wrapping_add(1),
            8 => bytes.wrapping_shr(3).wrapping_add(1),
            16 => bytes.wrapping_shr(4).wrapping_add(1),
            // Use narrower arithmetic for the small byte offsets in the bounded harnesses.
            size if bytes <= u16::MAX as usize && size <= u16::MAX as usize => {
                usize::from((bytes as u16) / (size as u16)).wrapping_add(1)
            }
            _ => (bytes / size_of::<T>()).wrapping_add(1),
        }
    }

    pub(super) fn valid_tail<T>(begin: *mut T, tail: *mut T) -> bool {
        if begin.is_null() || !begin.is_aligned() || !tail.is_aligned() {
            return false;
        }
        if size_of::<T>() == 0 {
            return begin == tail;
        }
        if !same_allocation(begin, tail) {
            return false;
        }
        let begin_offset = kani::mem::pointer_offset(begin);
        let tail_offset = kani::mem::pointer_offset(tail);
        let len = tail_len(begin, tail);
        tail_offset > begin_offset
            && len > 1
            && len.wrapping_sub(1).wrapping_mul(size_of::<T>())
                == tail_offset.wrapping_sub(begin_offset)
            && can_write(ptr::slice_from_raw_parts_mut(begin, len))
    }

    pub(super) fn tail_in_domain<T, F: Comparator<T>>(
        begin: *mut T,
        tail: *mut T,
        cmp: &F,
    ) -> bool {
        // SAFETY: The contract checks that the entire input or output is initialized and valid.
        input_in_domain(unsafe { slice::from_raw_parts(begin, tail_len(begin, tail)) }, cmp)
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

    #[derive(Clone, Copy, Eq, PartialEq)]
    #[repr(align(16))]
    struct WideBitTagged(u128);

    impl WideBitTagged {
        fn key(self) -> bool {
            self.0 & 2 != 0
        }
    }

    impl kani::Arbitrary for WideBitTagged {
        fn any() -> Self {
            Self(kani::any::<u128>() & u128::from(BitTagged::MASK))
        }
    }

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

    // Check bits and padding outside the modeled key and tag independently of the probe.
    pub(super) fn padding_preserved<T, F: Comparator<T>>(v: &[T], _: &F) -> bool {
        use ComparatorModel::*;
        match F::model() {
            Wide => F::values_in_domain(v),
            Bytes17 | LargeCopy | LargeNonCopy => F::input_in_domain(v),
            _ => true,
        }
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
                    // The padded models require the fixed middle bytes at each contract boundary.
                    Self::sample()
                }

                fn any_array<const N: usize>() -> [Self; N] {
                    samples()
                }
            }

            impl $element {
                fn sample() -> Self {
                    Self { head: kani::any(), fixed_pad: [0xA5; $bytes], tail_tag: kani::any() }
                }

                fn insertion_samples<const N: usize>(len: usize) -> [Self; N] {
                    let tail = len - 1;
                    // A sorted Boolean-key prefix is determined by its number of zeros.
                    let zeros = length::<0, N>();
                    kani::assume(zeros <= tail);
                    kani::cover(zeros == tail, "the sorted prefix can have only zero keys");
                    samples_with(|i| {
                        let mut value = Self::sample();
                        if i < tail {
                            value.head = BitTagged::from_parts(i >= zeros, value.head.tag());
                        }
                        value
                    })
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

    fn tagged_merge_length(len: usize) -> bool {
        matches!(len, 2..=4 | 8)
    }

    fn full_merge_length(len: usize) -> bool {
        len >= 2 && len <= SMALL_SORT_GENERAL_THRESHOLD
    }

    fn bit_merge_length(len: usize) -> bool {
        matches!(len, 2..=4 | 8 | 9 | 16 | 17 | SMALL_SORT_GENERAL_THRESHOLD)
    }

    fn bit_spike_merge_length(len: usize) -> bool {
        matches!(len, 18 | 19 | SMALL_SORT_NETWORK_THRESHOLD)
    }

    fn bit_tail_merge_length(len: usize) -> bool {
        len == SMALL_SORT_GENERAL_THRESHOLD
    }

    fn drop_input(v: &[DropCounter]) -> bool {
        v.iter()
            .enumerate()
            .all(|(i, value)| value.id as usize == i && matches!(value.key, 12 | 219))
    }

    fn wide_value_domain(v: &[WideBitTagged]) -> bool {
        // Check two elements per step within the wide merge's eight-iteration bound.
        let (pairs, tail) = v.as_chunks::<2>();
        let mask = u128::from(BitTagged::MASK);
        all_in_domain(pairs, |[a, b]| (a.0 | b.0) <= mask) && all_in_domain(tail, |x| x.0 <= mask)
    }

    fn wide_input(v: &[WideBitTagged]) -> bool {
        if v.len() == 8 {
            let first = v[0].0;
            let last = v[7].0;
            return all_in_domain(&v[1..7], |x| x.0 == 0)
                && (first == 0 && (last == 0 || last >> 1 == 1) || first >> 1 == 1 && last == 0);
        }
        if v.len() != 16 {
            return false;
        }
        let base = v.as_ptr();
        // SAFETY: v.len() == 16, so offsets 0..16 are in bounds.
        unsafe {
            ((*base).0 >> 1 == 1)
                & ((*base.wrapping_add(1)).0 == 0)
                & ((*base.wrapping_add(2)).0 == 0)
                & ((*base.wrapping_add(3)).0 == 0)
                & ((*base.wrapping_add(4)).0 == 0)
                & ((*base.wrapping_add(5)).0 == 0)
                & ((*base.wrapping_add(6)).0 == 0)
                & ((*base.wrapping_add(7)).0 == 0)
                & ((*base.wrapping_add(8)).0 == 0)
                & ((*base.wrapping_add(9)).0 == 0)
                & ((*base.wrapping_add(10)).0 == 0)
                & ((*base.wrapping_add(11)).0 == 0)
                & ((*base.wrapping_add(12)).0 == 0)
                & ((*base.wrapping_add(13)).0 == 0)
                & ((*base.wrapping_add(14)).0 == 0)
                & ((*base.wrapping_add(15)).0 == 0)
        }
    }

    fn bytes17_merge_length(len: usize) -> bool {
        len == 16
    }

    fn wide_merge_length(len: usize) -> bool {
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
        all_in_domain(v, |x| intact_padding(&x.fixed_pad))
    }

    fn large_non_copy_input(v: &[LargeNonCopyBitTagged]) -> bool {
        all_in_domain(v, |x| intact_padding(&x.0.fixed_pad))
    }

    fn cell_input(v: &[Cell<u8>]) -> bool {
        if !all_in_domain(v, |x| x.get() < 8) {
            return false;
        }
        if v.len() != 16 {
            return true;
        }
        // The maximum-length fixture admits a single outlier at the tail, or at the
        // front when it already precedes every other key.
        let key = v[1].get() >> 1;
        let first = v[0].get() >> 1;
        let tail = v[15].get() >> 1;
        all_in_domain(&v[1..15], |x| x.get() >> 1 == key)
            && (first == key || first < key && tail == key)
    }

    fn bit_spike_input(v: &[BitTagged]) -> bool {
        let base = v.as_ptr().cast::<u8>();
        let len = v.len();
        let mut zeros = 0u8;
        let mut i = 0usize;
        repeat!(8, {
            if i.wrapping_add(3) < len {
                // SAFETY: BitTagged is transparent over u8 and i through i + 3 are in bounds.
                let keys = unsafe { u32::from_ne_bytes(*base.wrapping_add(i).cast::<[u8; 4]>()) };
                zeros = zeros.wrapping_add((!keys & 0x0202_0202).count_ones() as u8);
                i = i.wrapping_add(4);
            }
        });
        if i < len {
            // SAFETY: The guard puts i in bounds of v.
            zeros = zeros.wrapping_add((unsafe { *base.wrapping_add(i) } & 2 == 0) as u8);
        }
        if i.wrapping_add(1) < len {
            zeros = zeros.wrapping_add(
                // SAFETY: The guard puts i + 1 in bounds of v.
                (unsafe { *base.wrapping_add(i.wrapping_add(1)) } & 2 == 0) as u8,
            );
        }
        if i.wrapping_add(2) < len {
            zeros = zeros.wrapping_add(
                // SAFETY: The guard puts i + 2 in bounds of v.
                (unsafe { *base.wrapping_add(i.wrapping_add(2)) } & 2 == 0) as u8,
            );
        }
        zeros <= 1
    }

    fn bit_tail_input(v: &[BitTagged]) -> bool {
        if v.len() == 8 {
            // SAFETY: BitTagged has byte alignment and v contains all eight bytes.
            let bits = unsafe { u64::from_le_bytes(*v.as_ptr().cast::<[u8; 8]>()) };
            return bits == u64::from_le_bytes([2; 8]);
        }
        if v.len() != SMALL_SORT_GENERAL_THRESHOLD {
            return false;
        }
        let expected = u128::from_le_bytes([2; 16]);
        let base = v.as_ptr().cast::<[u8; 16]>();
        // SAFETY: BitTagged has byte alignment and v contains both 16-byte halves.
        let (first, last) =
            unsafe { (u128::from_le_bytes(*base), u128::from_le_bytes(*base.add(1))) };
        (first == expected) & (last << 8 == expected << 8) & (v[31].0 < 2)
    }

    fn bit_spike_samples<const N: usize>() -> [BitTagged; N] {
        const { assert!(N <= 32) };
        let mut out = [BitTagged::from_parts(true, false); N];
        let tags = kani::any::<u32>();
        // An index past the end represents a slice with no zero key.
        let zero_at = usize::from(kani::any::<u8>());
        let mut i = 0usize;
        repeat!(32, {
            if i < N {
                let tag = (tags >> i) & 1 != 0;
                out[i] = BitTagged::from_parts(i != zero_at, tag);
                i = i.wrapping_add(1);
            }
        });
        out
    }

    macro_rules! order {
        // For boolean keys, expose the two inputs directly to constant propagation.
        (@lt Bits, $a:ident, $b:ident) => { !$a.key() & $b.key() };
        (@lt BitSpike, $a:ident, $b:ident) => { !$a.key() & $b.key() };
        (@lt BitTail, $a:ident, $b:ident) => { !$a.key() & $b.key() };
        (@lt Wide, $a:ident, $b:ident) => { !$a.key() && $b.key() };
        (@lt LargeCopy, $a:ident, $b:ident) => { !$a.head.key() && $b.head.key() };
        (@lt $other:ident, $a:ident, $b:ident) => { Self::key($a) < Self::key($b) };
        (@matches $probe:expr, $value:expr) => { $value == $probe };
        // Comparing existing fields avoids borrowing a new tuple at each position.
        (@matches $probe:expr, $head:expr, $tail:expr) => {
            ($head == $probe.0) & ($tail == $probe.1)
        };
        ($name:ident, $model:ident, $element:ty, $probe:ty, |$x:ident| $key:expr, $value:expr $(, $tail:expr)?
            $(; merge = $merge:path)?
            $(; input = $input:path)?
            $(; values = $values:path)? $(; tag = |$element_arg:ident| $tag:expr)?) => {
            #[derive(Clone, Copy, PartialEq, Eq)]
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
                $(fn values_in_domain(v: &[$element]) -> bool { $values(v) })?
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
    order!(BitOrder, Bits, BitTagged, BitTagged, |x| x.key() as u8, *x; merge = bit_merge_length; tag = |x| x.tag() as u8);
    order!(BitSpikeOrder, BitSpike, BitTagged, BitTagged, |x| x.key() as u8, *x; merge = bit_spike_merge_length; input = bit_spike_input; tag = |x| x.tag() as u8);
    order!(BitTailOrder, BitTail, BitTagged, BitTagged, |x| x.key() as u8, *x;
        merge = bit_tail_merge_length; input = bit_tail_input; tag = |x| x.tag() as u8);
    order!(TaggedOrder, Tagged, Tagged, Tagged, |x| x.key, *x; merge = tagged_merge_length; tag = |x| x.tag);
    order!(WideOrder, Wide, WideBitTagged, WideBitTagged, |x| x.key() as u8, *x;
        merge = wide_merge_length; input = wide_input; values = wide_value_domain);
    order!(Bytes17Order, Bytes17, Bytes17BitTagged, (BitTagged, bool), |x| x.head.key() as u8, x.head, x.tail_tag;
        merge = bytes17_merge_length; input = bytes17_input;
        tag = |x| (x.head.tag() as u8) << 1 | (x.tail_tag as u8));
    order!(LargeCopyOrder, LargeCopy, LargeCopyBitTagged, (BitTagged, bool), |x| x.head.key() as u8, x.head, x.tail_tag;
        input = large_copy_input; tag = |x| (x.head.tag() as u8) << 1 | (x.tail_tag as u8));
    order!(NonCopyOrder, NonCopy, NonCopyBitTagged, BitTagged, |x| x.0.key() as u8, x.0);
    order!(LargeNonCopyOrder, LargeNonCopy, LargeNonCopyBitTagged, (BitTagged, bool),
        |x| x.0.head.key() as u8, (x.0.head, x.0.tail_tag); input = large_non_copy_input);
    order!(DropOrder, Drop, DropCounter, (u8, u8, u8), |x| x.key, (x.id, x.key, x.tag); input = drop_input);
    // The low bit distinguishes values with equal keys in the ordered Cell model.
    order!(CellOrder, Cell, Cell<u8>, u8, |x| x.get() >> 1, x.get(); input = cell_input);

    // Each comparison returns an independent arbitrary result. The frame field stays unchanged.
    #[derive(Clone, Copy, PartialEq, Eq)]
    #[repr(C)]
    struct LocalSafety {
        state: bool,
    }

    impl Comparator<bool> for LocalSafety {
        fn model() -> ComparatorModel {
            ComparatorModel::LocalBool
        }

        fn merge_length(len: usize) -> bool {
            matches!(len, 2 | 3 | 8 | 9 | 12 | 16..=19 | SMALL_SORT_NETWORK_THRESHOLD)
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
            kani::any::<u8>() & 1 != 0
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
            kani::any::<u8>() & 1 != 0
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
        let capacity = if len > 2 {
            if kani::any() { len + 16 } else { SMALL_SORT_GENERAL_SCRATCH_LEN }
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
        let minimum = if len < 2 { 0 } else { len.wrapping_add(16) };
        let capacity = kani::any::<usize>().max(minimum);
        kani::cover(
            capacity > SMALL_SORT_GENERAL_SCRATCH_LEN,
            "zero-sized scratch capacity can exceed the stack buffer",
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

    fn ordered_cell_samples<const N: usize>() -> [Cell<u8>; N] {
        samples_with(|_| Cell::new(kani::any::<u8>() & 7))
    }

    fn cell_fallback_values<const N: usize>() -> [Cell<u8>; N] {
        if N != 16 {
            return ordered_cell_samples();
        }
        let key = kani::any::<u8>() & 3;
        let outlier = kani::any::<u8>() & 3;
        let at_front = kani::any::<bool>() && outlier < key;
        samples_with(|i| {
            let key = match i {
                0 if at_front => outlier,
                15 if !at_front => outlier,
                _ => key,
            };
            Cell::new((key << 1) | (kani::any::<u8>() & 1))
        })
    }

    impl kani::Arbitrary for Cell<u8> {
        fn any() -> Self {
            Cell::new(kani::any())
        }
    }

    fn ordered_cell_cmp() -> CellOrder {
        CellOrder::new(kani::any::<u8>() & 7)
    }

    // Use concrete lengths when DFCC needs fixed write ranges, or a single call when
    // duplicating the target's body grows the verification conditions.
    macro_rules! with_lengths {
        (symbolic [$($n:literal),+ $(,)?] |$len:ident| $body:block) => {{
            let $len = kani::any::<u8>() as usize;
            kani::assume(matches!($len, $($n)|+));
            kani::cover(matches!($len, $($n)|+), "selected length is in the proof domain");
            $body
            $(kani::cover($len == $n, concat!("length ", stringify!($n), " returns"));)+
        }};
        ([$n:literal] |$len:ident| $body:block) => {{
            const $len: usize = $n;
            $body
            kani::cover(true, concat!("length ", stringify!($n), " returns"));
        }};
        ([$($n:literal),+ $(,)?] |$len:ident| $body:block) => {{
            let chosen = kani::any::<u8>() as usize;
            kani::assume(matches!(chosen, $($n)|+));
            kani::cover(matches!(chosen, $($n)|+), "selected length is in the proof domain");
            match chosen {
                $($n => with_lengths!([$n] |$len| $body),)+
                _ => unreachable!(),
            }
        }};
    }

    #[kani::proof_for_contract(<Cell<u8> as StableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::solver(z3)]
    #[kani::unwind(17)]
    fn dispatch_stable_cell() {
        let mut cmp = ordered_cell_cmp();
        with_lengths!(
            [0, 1, 2, 3, 4, 5, 6, 8, 16] | LEN | {
                let mut v = cell_fallback_values::<LEN>();
                <Cell<u8> as StableSmallSortTypeImpl>::small_sort(&mut v, &mut [], &mut cmp);
            }
        );
    }

    #[kani::proof_for_contract(<Cell<u8> as StableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::solver(minisat)]
    #[kani::unwind(9)]
    fn dispatch_stable_mutating_cell() {
        let mut v: [Cell<u8>; 8] = samples();
        let mut cmp = MutatingCellSafety { state: kani::any() };
        with_lengths!(
            symbolic [0, 1, 2, 3, 4, 5, 6, 8] |len| {
                <Cell<u8> as StableSmallSortTypeImpl>::small_sort(
                    &mut v[..len],
                    &mut [],
                    &mut cmp,
                );
            }
        );
    }

    #[kani::proof_for_contract(<Cell<u8> as UnstableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::solver(z3)]
    #[kani::unwind(17)]
    fn dispatch_unstable_cell() {
        let mut cmp = ordered_cell_cmp();
        with_lengths!(
            [0, 1, 2, 3, 4, 5, 6, 8, 16] | LEN | {
                let mut v = cell_fallback_values::<LEN>();
                <Cell<u8> as UnstableSmallSortTypeImpl>::small_sort(&mut v, &mut cmp);
            }
        );
    }

    #[kani::proof_for_contract(<Cell<u8> as UnstableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::solver(z3)]
    #[kani::unwind(9)]
    fn dispatch_unstable_mutating_cell() {
        let mut v: [Cell<u8>; 8] = samples();
        let mut cmp = MutatingCellSafety { state: kani::any() };
        with_lengths!(
            [0, 1, 2, 3, 4, 5, 6, 8] | LEN | {
                <Cell<u8> as UnstableSmallSortTypeImpl>::small_sort(&mut v[..LEN], &mut cmp);
            }
        );
    }

    #[kani::proof_for_contract(<BitTagged as StableSmallSortTypeImpl>::small_sort)]
    #[kani::solver(minisat)]
    #[kani::unwind(4)]
    fn dispatch_stable_bits_short() {
        let mut cmp = BitOrder::new(kani::any());
        with_lengths!(
            [0, 2] | LEN | {
                let mut v: [BitTagged; LEN] = samples();
                let mut scratch = [MaybeUninit::uninit(); if LEN < 2 { 0 } else { LEN + 16 }];
                <BitTagged as StableSmallSortTypeImpl>::small_sort(&mut v, &mut scratch, &mut cmp);
            }
        );
    }

    macro_rules! stable_bits {
        ($name:ident, $unwind:literal, $len:literal) => {
            #[kani::proof_for_contract(<BitTagged as StableSmallSortTypeImpl>::small_sort)]
            #[kani::stub_verified(small_sort_general_with_scratch)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $name() {
                let mut cmp = BitOrder::new(kani::any());
                with_lengths!(
                    [$len] | LEN | {
                        let mut v: [BitTagged; LEN] = samples();
                        let mut scratch = [MaybeUninit::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN];
                        let capacity = scratch_capacity(LEN);
                        <BitTagged as StableSmallSortTypeImpl>::small_sort(
                            &mut v,
                            &mut scratch[..capacity],
                            &mut cmp,
                        );
                        kani::cover(
                            capacity == LEN + 16,
                            "stable dispatch returns at minimum scratch capacity",
                        );
                        kani::cover(
                            capacity == SMALL_SORT_GENERAL_SCRATCH_LEN,
                            "stable dispatch returns at full scratch capacity",
                        );
                    }
                );
            }
        };
    }

    // The verified stub fills the contiguous scratch frame up to len + 16.
    stable_bits!(dispatch_stable_bits_16, 33, 16);
    stable_bits!(dispatch_stable_bits_17, 34, 17);

    #[kani::proof_for_contract(<BitTagged as StableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_general_with_scratch)]
    #[kani::solver(minisat)]
    #[kani::unwind(49)]
    fn dispatch_stable_tail_32() {
        let mut v = bit_tail_values(kani::any());
        let tail = v[31];
        let mut scratch = [MaybeUninit::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN];
        <BitTagged as StableSmallSortTypeImpl>::small_sort(
            &mut v,
            &mut scratch,
            &mut BitTailOrder::new(kani::any()),
        );
        kani::cover(
            !tail.key() && v[0] == tail,
            "stable dispatch can move the last key to the front",
        );
    }

    #[kani::proof_for_contract(<BitTagged as UnstableSmallSortTypeImpl>::small_sort)]
    #[kani::stub_verified(<BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::solver(minisat)]
    #[kani::unwind(14)]
    fn dispatch_unstable_bits() {
        let mut v: [BitTagged; 12] = samples();
        with_lengths!(symbolic [0, 1, 2, 8, 9, 12] |len| {
            <BitTagged as UnstableSmallSortTypeImpl>::small_sort(
                &mut v[..len],
                &mut BitOrder::new(kani::any()),
            );
        });
    }

    #[kani::proof_for_contract(<BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_network)]
    #[kani::solver(minisat)]
    #[kani::unwind(14)]
    fn dispatch_freeze_copy_bits() {
        let mut v: [BitTagged; 12] = samples();
        with_lengths!(symbolic [0, 1, 2, 8, 9, 12] |len| {
            <BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
                &mut v[..len],
                &mut BitOrder::new(kani::any()),
            );
        });
    }

    macro_rules! dispatch_spike {
        ($name:ident, $target:ident, $($callee:tt)+) => {
            #[kani::proof_for_contract(<BitTagged as $target>::small_sort)]
            #[kani::stub_verified($($callee)+)]
            #[kani::solver(minisat)]
            #[kani::unwind(33)]
            fn $name() {
                let mut cmp = BitSpikeOrder::new(kani::any());
                with_lengths!(symbolic [13, 16, 17, 18, 19, 32] |len| {
                    let mut v = bit_spike_samples::<32>();
                    <BitTagged as $target>::small_sort(&mut v[..len], &mut cmp);
                });
            }
        };
    }

    dispatch_spike!(
        dispatch_unstable_spike,
        UnstableSmallSortTypeImpl,
        <BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort
    );
    dispatch_spike!(
        dispatch_freeze_copy_spike,
        UnstableSmallSortFreezeTypeImpl,
        small_sort_network
    );

    macro_rules! dispatch_stable_zst {
        ($name:ident, $ty:ty, $cmp:expr) => {
            #[kani::proof_for_contract(<$ty as StableSmallSortTypeImpl>::small_sort)]
            #[kani::stub_verified(small_sort_general_with_scratch)]
            #[kani::solver(minisat)]
            #[kani::unwind(3)]
            fn $name() {
                let mut v: [$ty; SMALL_SORT_GENERAL_THRESHOLD] = kani::any();
                with_lengths!(symbolic [0, 1, 2, 8, 16, 32] |len| {
                    <$ty as StableSmallSortTypeImpl>::small_sort(
                        &mut v[..len],
                        zst_scratch(len),
                        &mut $cmp,
                    );
                });
            }
        };
    }

    dispatch_stable_zst!(dispatch_stable_unit, (), UnitOrder::new(()));
    dispatch_stable_zst!(dispatch_stable_non_copy_unit, NonCopyUnit, NonCopyUnitOrder::new(()));

    #[kani::proof_for_contract(<NonCopyUnit as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_general_with_scratch)]
    #[kani::solver(minisat)]
    #[kani::unwind(3)]
    fn dispatch_freeze_default_non_copy_unit() {
        let mut v = [const { NonCopyUnit }; SMALL_SORT_GENERAL_THRESHOLD];
        with_lengths!(symbolic [0, 1, 2, 8, 16, 32] |len| {
            <NonCopyUnit as UnstableSmallSortFreezeTypeImpl>::small_sort(
                &mut v[..len],
                &mut NonCopyUnitOrder::new(()),
            );
        });
    }

    #[kani::proof_for_contract(<NonCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::unwind(10)]
    fn dispatch_freeze_default_general() {
        let mut v: [NonCopyBitTagged; 8] = samples_with(|_| NonCopyBitTagged(kani::any()));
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

    fn bytes17_values<const N: usize>() -> [Bytes17BitTagged; N] {
        samples_with(|_| Bytes17BitTagged::sample())
    }

    fn bytes17_scratch_values() -> [Bytes17BitTagged; 16] {
        let common = Bytes17BitTagged {
            head: BitTagged::from_parts(true, false),
            fixed_pad: [0xA5; 15],
            tail_tag: false,
        };
        let mut v = [common; 16];
        v[15] = Bytes17BitTagged::sample();
        v
    }

    fn large_copy_values<const N: usize>() -> [LargeCopyBitTagged; N] {
        if N == 16 {
            let common = LargeCopyBitTagged {
                head: BitTagged::from_parts(true, false),
                fixed_pad: [0xA5; 84],
                tail_tag: false,
            };
            let mut v = [common; N];
            v[15] = LargeCopyBitTagged::sample();
            v
        } else {
            samples_with(|_| LargeCopyBitTagged::sample())
        }
    }

    #[kani::proof_for_contract(<Bytes17BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_general_with_scratch)]
    #[kani::solver(minisat)]
    #[kani::unwind(17)]
    fn dispatch_freeze_copy_17() {
        <Bytes17BitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
            &mut bytes17_scratch_values(),
            &mut Bytes17Order::new(kani::any()),
        );
    }

    #[kani::proof_for_contract(<LargeCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::solver(minisat)]
    #[kani::unwind(17)]
    fn dispatch_freeze_copy_86() {
        let mut cmp = LargeCopyOrder::new(kani::any());
        with_lengths!(
            [0, 2, 16] | LEN | {
                <LargeCopyBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
                    &mut large_copy_values::<LEN>(),
                    &mut cmp,
                );
            }
        );
    }

    fn wide_values() -> [WideBitTagged; 16] {
        let mut v = [WideBitTagged(0); 16];
        v[0] = WideBitTagged(2 | u128::from(kani::any::<bool>()));
        v
    }

    #[kani::proof_for_contract(<WideBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::stub_verified(small_sort_general)]
    #[kani::unwind(18)]
    fn dispatch_freeze_copy_wide() {
        <WideBitTagged as UnstableSmallSortFreezeTypeImpl>::small_sort(
            &mut wide_values(),
            &mut WideOrder::new(kani::any()),
        );
    }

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

    #[kani::proof_for_contract(<DropCounter as StableSmallSortTypeImpl>::small_sort)]
    #[kani::unwind(10)]
    fn dispatch_stable_drop_counter() {
        DROPS.store(0, Ordering::Relaxed);
        let mut cmp = DropOrder::new(kani::any());
        with_lengths!(
            [2, 8] | LEN | {
                let mut v = drop_values::<LEN>();
                let mut scratch = [const { MaybeUninit::uninit() }; LEN + 16];
                <DropCounter as StableSmallSortTypeImpl>::small_sort(
                    &mut v,
                    &mut scratch,
                    &mut cmp,
                );
                check_drops(0);
                drop(v);
                check_drops((1 << LEN) - 1);
            }
        );
    }

    // Check the full lifecycle directly, including the postconditions of the sort.
    fn check_stable_drop_counter_16_lifecycle() {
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

    #[kani::proof_for_contract(<DropCounter as UnstableSmallSortTypeImpl>::small_sort)]
    #[kani::unwind(10)]
    fn dispatch_unstable_drop_counter() {
        DROPS.store(0, Ordering::Relaxed);
        let mut cmp = DropOrder::new(kani::any());
        with_lengths!(
            [2, 4, 8] | LEN | {
                let mut v = drop_values::<LEN>();
                <DropCounter as UnstableSmallSortTypeImpl>::small_sort(&mut v, &mut cmp);
                check_drops(0);
                drop(v);
                check_drops((1 << LEN) - 1);
            }
        );
    }

    #[kani::proof]
    #[kani::stub_verified(<NonCopyUnit as UnstableSmallSortFreezeTypeImpl>::small_sort)]
    #[kani::unwind(18)]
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
        check_tail_stride(&mut [Bytes17BitTagged::sample(); 3]);
        check_tail_stride(&mut [LargeCopyBitTagged::sample(); 3]);

        let mut unit = ();
        let begin = &raw mut unit;
        assert_eq!(tail_len(begin, begin), 2);
        assert!(valid_tail(begin, begin));
        // SAFETY: The aligned pointer refers to an initialized unit, which occupies no bytes.
        unsafe { insert_tail(begin, begin, &mut UnitOrder::new(())) };

        kani::cover(
            <[u8; 85] as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold()
                > <[u8; 86] as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold(),
            "the Freeze threshold drops at 86 bytes",
        );
        bounds_unit_cycle_all_lengths();
        bounds_external_capture();
        check_stable_drop_counter_16_lifecycle();
        check_swap_tagged();
        check_swap_valid_nonzero();
        check_swap_unit_unbounded();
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

    fn check_tail_stride<T>(values: &mut [T; 3]) {
        let begin = values.as_mut_ptr();
        let tail = begin.wrapping_add(2);
        assert_eq!(tail_len(begin, tail), values.len());
        assert!(valid_tail(begin, tail));
        assert_eq!(tail_len(begin, begin.wrapping_add(1)), 2);
        assert!(valid_tail(begin, begin.wrapping_add(1)));

        let partial = begin.cast::<u8>().wrapping_add(size_of::<T>() + 1).cast::<T>();
        assert!(partial.is_aligned());
        assert!(!valid_tail(begin, partial));
    }

    fn bounds_unit_cycle_all_lengths() {
        let len = length::<18, SMALL_SORT_NETWORK_THRESHOLD>();
        let right_len = unit_cycle(&mut [(); 32][..len], &mut LocalSafety { state: false });
        kani::cover(len == 18 && right_len == 9, "unit cycle reaches the first two-region length");
        kani::cover(len == 25 && right_len == 13, "unit cycle reaches a length-thirteen half");
        kani::cover(len == 32 && right_len == 16, "unit cycle reaches the maximum length");

        let mut v = [const { NonCopyUnit }; SMALL_SORT_GENERAL_THRESHOLD];
        <NonCopyUnit as UnstableSmallSortTypeImpl>::small_sort(
            &mut v,
            &mut NonCopyUnitOrder::new(()),
        );
        kani::cover(v.len() == 32, "unstable non-Copy ZST dispatch returns at length 32");
    }

    fn bounds_external_capture() {
        let mut v: [Cell<u8>; 8] = samples();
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

    macro_rules! merge_cases {
        ($name:ident, $ty:ty, $cmp:expr, $solver:ident, $unwind:literal,
            [$($n:literal),+], |$len:ident| $input:expr
        ) => {
            #[kani::proof_for_contract(bidirectional_merge)]
            #[kani::solver($solver)]
            #[kani::unwind($unwind)]
            fn $name() {
                let mut cmp = $cmp;
                with_lengths!([$($n),+] |$len| {
                    let v: [$ty; $len] = $input;
                    let mut dst = MaybeUninit::<[$ty; $len]>::uninit();
                    // SAFETY: The input has at least two elements and dst is a separate buffer
                    // with space for every output element.
                    unsafe { bidirectional_merge(&v, dst.as_mut_ptr().cast(), &mut cmp) };
                });
            }
        };
    }

    merge_cases!(
        merge_bits,
        BitTagged,
        BitOrder::new(kani::any()),
        minisat,
        9,
        [2, 3, 4, 8, 9, 16, 17],
        |LEN| merge_input::<LEN>(LEN)
    );
    merge_cases!(merge_bits_32, BitTagged, BitOrder::new(kani::any()), cadical, 17, [32], |LEN| {
        merge_input::<LEN>(LEN)
    });
    merge_cases!(
        merge_spike_18_19,
        BitTagged,
        BitSpikeOrder::new(kani::any()),
        minisat,
        10,
        [18, 19],
        |LEN| restricted_merge_input::<LEN>(LEN)
    );
    merge_cases!(
        merge_spike_32,
        BitTagged,
        BitSpikeOrder::new(kani::any()),
        minisat,
        17,
        [32],
        |LEN| restricted_merge_input::<LEN>(LEN)
    );
    #[kani::proof_for_contract(bidirectional_merge)]
    #[kani::solver(cadical)]
    #[kani::unwind(17)]
    fn merge_bit_tail() {
        let mut v = [BitTagged::from_parts(true, false); SMALL_SORT_GENERAL_THRESHOLD];
        let middle = SMALL_SORT_GENERAL_THRESHOLD / 2;
        v[middle] = BitTagged::from_parts(false, kani::any());
        let mut dst = [MaybeUninit::<BitTagged>::uninit(); SMALL_SORT_GENERAL_THRESHOLD];
        // SAFETY: Both halves are sorted, and the separate buffer holds every output element.
        unsafe {
            bidirectional_merge(&v, dst.as_mut_ptr().cast(), &mut BitTailOrder::new(kani::any()));
        }
        // SAFETY: The merge initialized the first destination element.
        let first = unsafe { dst[0].assume_init() };
        kani::cover(first == v[middle], "the 32-element merge moves the low key");
    }

    merge_cases!(
        merge_tagged,
        Tagged,
        TaggedOrder::new(kani::any()),
        cadical,
        5,
        [2, 3, 4, 8],
        |LEN| samples()
    );
    #[kani::proof_for_contract(bidirectional_merge)]
    #[kani::solver(minisat)]
    #[kani::unwind(10)]
    fn merge_unordered() {
        let v: [bool; 19] = samples();
        let mut dst = MaybeUninit::<[bool; 19]>::uninit();
        let mut cmp = LocalSafety { state: kani::any() };
        with_lengths!(symbolic [2, 3, 8, 9, 12, 16, 17, 18, 19] |len| {
            // SAFETY: The input has at least two elements and the separate output holds 19.
            unsafe { bidirectional_merge(&v[..len], dst.as_mut_ptr().cast(), &mut cmp) };
        });
    }
    merge_cases!(
        merge_unordered_32,
        bool,
        LocalSafety { state: kani::any() },
        minisat,
        17,
        [32],
        |LEN| samples()
    );
    merge_cases!(
        merge_17_16,
        Bytes17BitTagged,
        Bytes17Order::new(kani::any()),
        minisat,
        17,
        [16],
        |LEN| bytes17_values::<LEN>()
    );
    merge_cases!(merge_wide, WideBitTagged, WideOrder::new(kani::any()), minisat, 9, [16], |LEN| {
        let outside_domain = [WideBitTagged(4); LEN];
        let cmp = WideOrder::new(WideBitTagged(0));
        assert!(!merge_in_domain(&outside_domain, &cmp));
        assert!(!padding_preserved(&outside_domain, &cmp));
        samples()
    });

    macro_rules! merge_zst {
        ($name:ident, $ty:ty, $cmp:expr) => {
            #[kani::proof_for_contract(bidirectional_merge)]
            #[kani::unwind(17)]
            fn $name() {
                let input: [$ty; SMALL_SORT_GENERAL_THRESHOLD] = kani::any();
                let mut dst = MaybeUninit::<[$ty; SMALL_SORT_GENERAL_THRESHOLD]>::uninit();
                let len = length::<2, SMALL_SORT_GENERAL_THRESHOLD>();
                // SAFETY: The input has at least two elements, and the elements of both
                // arrays occupy zero bytes.
                unsafe { bidirectional_merge(&input[..len], dst.as_mut_ptr().cast(), &mut $cmp) };
                kani::cover(len == SMALL_SORT_GENERAL_THRESHOLD, "ZST merge reaches length 32");
            }
        };
    }

    merge_zst!(merge_unit, (), UnitOrder::new(()));
    merge_zst!(merge_non_copy_unit, NonCopyUnit, NonCopyUnitOrder::new(()));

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

    macro_rules! scratch_cases {
        ($name:ident, $ty:ty, $cmp:expr, $max:literal, $solver:ident, $unwind:literal, [$($n:literal),+]
            $(, $stub:ident)*
        ) => {
            #[kani::proof_for_contract(small_sort_general_with_scratch)]
            $(#[kani::stub_verified($stub)])*
            #[kani::solver($solver)]
            #[kani::unwind($unwind)]
            fn $name() {
                let mut v: [$ty; $max] = samples();
                let mut scratch = [MaybeUninit::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN];
                let mut cmp = $cmp;
                with_lengths!([$($n),+] |LEN| {
                    small_sort_general_with_scratch(
                        &mut v[..LEN],
                        &mut scratch[..scratch_capacity(LEN)],
                        &mut cmp,
                    );
                });
            }
        };
    }

    #[kani::proof_for_contract(small_sort_general_with_scratch)]
    #[kani::stub_verified(sort4_stable)]
    #[kani::stub_verified(bidirectional_merge)]
    #[kani::solver(minisat)]
    #[kani::unwind(6)]
    fn scratch_bits_short() {
        let mut cmp = BitOrder::new(kani::any());
        with_lengths!(
            [0, 1, 2, 8, 9] | LEN | {
                let mut v: [BitTagged; LEN] = samples();
                let mut scratch = [MaybeUninit::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN];
                small_sort_general_with_scratch(
                    &mut v,
                    &mut scratch[..scratch_capacity(LEN)],
                    &mut cmp,
                );
            }
        );
    }
    scratch_cases!(
        scratch_bits_16_17,
        BitTagged,
        BitOrder::new(kani::any()),
        17,
        minisat,
        10,
        [16, 17],
        sort8_stable,
        insert_tail,
        bidirectional_merge
    );
    const fn bit_tail_values(tag: bool) -> [BitTagged; SMALL_SORT_GENERAL_THRESHOLD] {
        let mut v = [BitTagged::from_parts(true, false); SMALL_SORT_GENERAL_THRESHOLD];
        v[SMALL_SORT_GENERAL_THRESHOLD - 1] = BitTagged::from_parts(false, tag);
        v
    }

    #[kani::proof_for_contract(small_sort_general_with_scratch)]
    #[kani::stub_verified(sort8_stable)]
    #[kani::stub_verified(bidirectional_merge)]
    #[kani::solver(minisat)]
    #[kani::unwind(17)]
    fn scratch_tail_32() {
        let mut v = bit_tail_values(kani::any());
        let tail = v[31];
        let mut backing = MaybeUninit::<[BitTagged; SMALL_SORT_GENERAL_SCRATCH_LEN]>::uninit();
        // SAFETY: The backing array provides a contiguous range of MaybeUninit slots.
        let scratch = unsafe {
            slice::from_raw_parts_mut(backing.as_mut_ptr().cast(), SMALL_SORT_GENERAL_SCRATCH_LEN)
        };
        small_sort_general_with_scratch(&mut v, scratch, &mut BitTailOrder::new(kani::any()));
        kani::cover(v[0] == tail && v[31].key(), "the last key can move to the front");
    }
    scratch_cases!(
        scratch_unordered,
        bool,
        LocalSafety { state: kani::any() },
        8,
        minisat,
        5,
        [0, 3, 8],
        sort4_stable,
        insert_tail,
        bidirectional_merge
    );

    #[kani::proof_for_contract(small_sort_general_with_scratch)]
    #[kani::stub_verified(sort4_stable)]
    #[kani::stub_verified(bidirectional_merge)]
    #[kani::solver(minisat)]
    #[kani::unwind(5)]
    fn scratch_tagged() {
        let mut v: [Tagged; 8] = samples();
        let mut cmp = TaggedOrder::new(kani::any());
        with_lengths!(
            [0, 2, 8] | LEN | {
                let mut scratch = [MaybeUninit::uninit(); LEN + 16];
                small_sort_general_with_scratch(&mut v[..LEN], &mut scratch, &mut cmp);
            }
        );
    }

    #[kani::proof_for_contract(small_sort_general_with_scratch)]
    #[kani::stub_verified(bidirectional_merge)]
    #[kani::solver(minisat)]
    #[kani::unwind(17)]
    fn scratch_17_16() {
        let mut v = bytes17_scratch_values();
        let tail = v[15].head;
        let mut scratch = [MaybeUninit::uninit(); SMALL_SORT_GENERAL_SCRATCH_LEN];
        small_sort_general_with_scratch(&mut v, &mut scratch, &mut Bytes17Order::new(kani::any()));
        kani::cover(!tail.key() && !v[0].head.key(), "the 17-byte tail can move to the front");
    }

    macro_rules! scratch_zst {
        ($name:ident, $ty:ty, $unit:expr, $cmp:expr, $unwind:literal; $($lengths:tt)+) => {
            #[kani::proof_for_contract(small_sort_general_with_scratch)]
            #[kani::stub_verified(sort8_stable)]
            #[kani::stub_verified(bidirectional_merge)]
            #[kani::solver(minisat)]
            #[kani::unwind($unwind)]
            fn $name() {
                let mut v: [$ty; SMALL_SORT_GENERAL_THRESHOLD] =
                    [const { $unit }; SMALL_SORT_GENERAL_THRESHOLD];
                with_lengths!($($lengths)+ |LEN| {
                    small_sort_general_with_scratch(&mut v[..LEN], zst_scratch(LEN), &mut $cmp);
                });
            }
        };
    }

    scratch_zst!(scratch_unit_short, (), (), UnitOrder::new(()), 3; symbolic [0, 1, 2, 8, 16]);
    scratch_zst!(scratch_unit, (), (), UnitOrder::new(()), 9; [32]);
    scratch_zst!(
        scratch_non_copy_unit_short,
        NonCopyUnit,
        NonCopyUnit,
        NonCopyUnitOrder::new(()),
        3;
        symbolic [0, 1, 2, 8, 16]
    );
    scratch_zst!(
        scratch_non_copy_unit,
        NonCopyUnit,
        NonCopyUnit,
        NonCopyUnitOrder::new(()),
        9;
        [32]
    );

    #[kani::proof_for_contract(small_sort_general)]
    #[kani::solver(minisat)]
    #[kani::unwind(4)]
    fn scratch_general_bits() {
        let mut v: [BitTagged; 2] = samples();
        let len = length::<0, 2>();
        small_sort_general(&mut v[..len], &mut BitOrder::new(kani::any()));
        kani::cover(len == 2, "the general wrapper reaches its first merge");
    }

    #[kani::proof_for_contract(small_sort_general)]
    #[kani::stub_verified(sort8_stable)]
    #[kani::stub_verified(bidirectional_merge)]
    #[kani::solver(minisat)]
    #[kani::unwind(9)]
    fn scratch_general_wide() {
        let mut v = wide_values();
        let first = v[0];
        small_sort_general(&mut v, &mut WideOrder::new(kani::any()));
        kani::cover(v[15] == first && first.0 == 3, "the tagged wide value moves to the end");
    }

    macro_rules! network_cases {
        ($name:ident, $ty:ty, $cmp:expr, $solver:ident, $unwind:literal,
            [$($n:literal),+], |$len:ident| $input:expr
        ) => {
            #[kani::proof_for_contract(small_sort_network)]
            #[kani::stub_verified(insertion_sort_shift_left)]
            #[kani::stub_verified(sort9_optimal)]
            #[kani::stub_verified(sort13_optimal)]
            #[kani::stub_verified(bidirectional_merge)]
            #[kani::solver($solver)]
            #[kani::unwind($unwind)]
            fn $name() {
                let mut cmp = $cmp;
                with_lengths!([$($n),+] |$len| {
                    let mut v: [$ty; $len] = $input;
                    small_sort_network(&mut v, &mut cmp);
                });
            }
        };
    }

    network_cases!(
        network_bits,
        BitTagged,
        BitOrder::new(kani::any()),
        minisat,
        8,
        [0, 1, 2, 8, 9, 12],
        |LEN| samples()
    );
    network_cases!(
        network_spike,
        BitTagged,
        BitSpikeOrder::new(kani::any()),
        minisat,
        8,
        [13, 16, 17],
        |LEN| bit_spike_samples::<LEN>()
    );
    network_cases!(
        network_spike_two_halves,
        BitTagged,
        BitSpikeOrder::new(kani::any()),
        minisat,
        8,
        [18, 19],
        |LEN| bit_spike_samples::<LEN>()
    );
    network_cases!(
        network_spike_32,
        BitTagged,
        BitSpikeOrder::new(kani::any()),
        minisat,
        8,
        [32],
        |LEN| bit_spike_samples::<LEN>()
    );
    network_cases!(
        network_unordered_short,
        bool,
        LocalSafety { state: kani::any() },
        minisat,
        8,
        [0, 1, 2, 8, 9, 12],
        |LEN| samples()
    );
    network_cases!(
        network_unordered_13_17,
        bool,
        LocalSafety { state: kani::any() },
        minisat,
        8,
        [13, 16, 17],
        |LEN| samples()
    );
    network_cases!(
        network_unordered_18_19,
        bool,
        LocalSafety { state: kani::any() },
        minisat,
        6,
        [18, 19],
        |LEN| samples()
    );
    network_cases!(
        network_unordered_32,
        bool,
        LocalSafety { state: kani::any() },
        cadical,
        6,
        [32],
        |LEN| samples()
    );

    #[kani::proof_for_contract(small_sort_network)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::stub_verified(sort9_optimal)]
    #[kani::stub_verified(sort13_optimal)]
    #[kani::unwind(2)]
    fn network_unit() {
        let mut v = [(); 17];
        let len = length::<0, 17>();
        small_sort_network(&mut v[..len], &mut UnitOrder::new(()));
        kani::cover(len == 17, "the ZST network reaches the single-region ceiling");
    }

    // For (), a usize-sized slice and offset are representable without storing elements.
    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::unwind(3)]
    fn insertion_unit_unbounded() {
        let len: usize = kani::any();
        let offset: usize = kani::any();
        kani::assume(0 < offset && offset <= len);
        // SAFETY: The pointer is aligned and non-null and a slice of unit occupies zero bytes.
        let v = unsafe { slice::from_raw_parts_mut(ptr::NonNull::<()>::dangling().as_ptr(), len) };
        insertion_sort_shift_left(v, offset, &mut UnitOrder::new(()));
        kani::cover(len == usize::MAX && offset == len, "unit slice and offset reach usize::MAX");
    }

    macro_rules! insertion_from_one {
        ($name:ident, $ty:ty, $cmp:expr, $input:expr) => {
            #[kani::proof_for_contract(insertion_sort_shift_left)]
            #[kani::solver(minisat)]
            #[kani::unwind(9)]
            fn $name() {
                let len = length::<1, 8>();
                let mut v: [$ty; 8] = $input;
                insertion_sort_shift_left(&mut v[..len], 1, &mut $cmp);
                kani::cover(len == 8, "insertion from one reaches length eight");
            }
        };
    }

    insertion_from_one!(insertion_cell, Cell<u8>, ordered_cell_cmp(), ordered_cell_samples());
    insertion_from_one!(
        insertion_mutating_cell,
        Cell<u8>,
        MutatingCellSafety { state: kani::any() },
        samples()
    );

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::solver(minisat)]
    #[kani::unwind(17)]
    fn insertion_cell_16() {
        let mut v = cell_fallback_values::<16>();
        insertion_sort_shift_left(&mut v, 1, &mut ordered_cell_cmp());
    }

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::stub_verified(insert_tail)]
    #[kani::solver(minisat)]
    #[kani::unwind(9)]
    fn insertion_mutating_cell_16() {
        let mut v: [Cell<u8>; 16] = samples();
        let mut cmp = MutatingCellSafety { state: kani::any() };
        insertion_sort_shift_left(&mut v, 15, &mut cmp);
    }

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::solver(minisat)]
    #[kani::unwind(9)]
    fn insertion_large_copy() {
        let mut v = large_copy_values::<8>();
        let mut cmp = LargeCopyOrder::new(kani::any());
        with_lengths!(symbolic [1, 2, 8] |len| {
            insertion_sort_shift_left(&mut v[..len], 1, &mut cmp);
        });
    }

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::solver(minisat)]
    #[kani::unwind(17)]
    fn insertion_large_copy_16() {
        let mut v = large_copy_values::<16>();
        let tail = v[15].head;
        insertion_sort_shift_left(&mut v, 1, &mut LargeCopyOrder::new(kani::any()));
        kani::cover(!tail.key() && !v[0].head.key(), "the 86-byte tail can move to the front");
    }

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::solver(minisat)]
    #[kani::unwind(12)]
    fn insertion_bits() {
        let mut cmp = BitOrder::new(kani::any());
        if kani::any() {
            let mut v: [BitTagged; 8] = samples();
            let len = length::<1, 8>();
            insertion_sort_shift_left(&mut v[..len], 1, &mut cmp);
            kani::cover(len == 8, "insertion from one reaches length eight");
        } else {
            let mut v: [BitTagged; 12] = samples();
            let len = length::<9, 12>();
            insertion_sort_shift_left(&mut v[..len], 9, &mut cmp);
            kani::cover(len == 12, "insertion from nine reaches length twelve");
        }
    }

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::stub_verified(insert_tail)]
    #[kani::solver(minisat)]
    #[kani::unwind(9)]
    fn insertion_bits_16() {
        let mut v: [BitTagged; 16] = samples();
        let tail = v[15];
        insertion_sort_shift_left(&mut v, 15, &mut BitOrder::new(kani::any()));
        kani::cover(!tail.key() && !v[0].key() && v[15].key(), "the last insertion can move left");
    }

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::solver(minisat)]
    #[kani::unwind(17)]
    fn insertion_spike() {
        let mut cmp = BitSpikeOrder::new(kani::any());
        with_lengths!(
            [9, 10, 13, 16, 17] | LEN | {
                let mut v = bit_spike_samples::<LEN>();
                insertion_sort_shift_left(&mut v, if LEN >= 13 { 13 } else { 9 }, &mut cmp);
            }
        );
    }

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::solver(minisat)]
    #[kani::unwind(12)]
    fn insertion_unordered() {
        let mut cmp = LocalSafety { state: kani::any() };
        if kani::any() {
            let mut v: [bool; 8] = samples();
            with_lengths!(symbolic [2, 8] |len| {
                insertion_sort_shift_left(&mut v[..len], 1, &mut cmp);
            });
        } else {
            let mut v: [bool; 12] = samples();
            with_lengths!(symbolic [9, 10, 12] |len| {
                insertion_sort_shift_left(&mut v[..len], 9, &mut cmp);
            });
        }
    }

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::solver(minisat)]
    #[kani::unwind(17)]
    fn insertion_unordered_from_13() {
        let mut v: [bool; 17] = samples();
        let mut cmp = LocalSafety { state: kani::any() };
        with_lengths!(symbolic [13, 16, 17] |len| {
            insertion_sort_shift_left(&mut v[..len], 13, &mut cmp);
        });
    }

    #[kani::proof_for_contract(insertion_sort_shift_left)]
    #[kani::unwind(12)]
    fn insertion_tagged() {
        let mut cmp = TaggedOrder::new(kani::any());
        if kani::any() {
            let mut v: [Tagged; 7] = samples();
            let len = length::<1, 7>();
            insertion_sort_shift_left(&mut v[..len], 1, &mut cmp);
        } else {
            let mut v: [Tagged; 12] = samples();
            let len = length::<9, 12>();
            insertion_sort_shift_left(&mut v[..len], 9, &mut cmp);
        }
    }

    #[kani::proof_for_contract(small_sort_fallback)]
    #[kani::stub_verified(insertion_sort_shift_left)]
    #[kani::unwind(8)]
    fn insertion_fallback_tagged() {
        let mut v: [Tagged; 7] = samples();
        let len = length::<0, 7>();
        small_sort_fallback(&mut v[..len], &mut TaggedOrder::new(kani::any()));
    }

    macro_rules! leaf_insert_tail_case {
        ($name:ident, $ty:ty, $n:literal, |$len:ident| $input:expr, $cmp:expr,
            $solver:ident, $unwind:literal
        ) => {
            #[kani::proof_for_contract(insert_tail)]
            #[kani::solver($solver)]
            #[kani::unwind($unwind)]
            fn $name() {
                let $len = length::<2, $n>();
                let mut v: [$ty; $n] = $input;
                let begin = v.as_mut_ptr();
                let tail = begin.wrapping_add($len - 1);
                assert_eq!(tail_len(begin, tail), $len);
                // SAFETY: The initialized prefix has at least two elements and contains both
                // endpoints.
                unsafe { insert_tail(begin, tail, &mut $cmp) };
                kani::cover($len == $n, "insert_tail returns at the longest modeled length");
            }
        };
    }

    leaf_insert_tail_case!(
        leaf_insert_tail_bits,
        BitTagged,
        17,
        |len| samples(),
        BitOrder::new(kani::any()),
        minisat,
        17
    );
    leaf_insert_tail_case!(
        leaf_insert_tail_mutating_cell,
        Cell<u8>,
        16,
        |len| samples(),
        MutatingCellSafety { state: kani::any() },
        minisat,
        17
    );
    leaf_insert_tail_case!(
        leaf_insert_tail_unordered,
        bool,
        17,
        |len| samples(),
        LocalSafety { state: kani::any() },
        minisat,
        17
    );
    leaf_insert_tail_case!(
        leaf_insert_tail_17,
        Bytes17BitTagged,
        8,
        |len| Bytes17BitTagged::insertion_samples(len),
        Bytes17Order::new(kani::any()),
        cadical,
        9
    );
    #[kani::proof_for_contract(insert_tail)]
    #[kani::solver(minisat)]
    #[kani::unwind(17)]
    fn leaf_insert_tail_large_copy() {
        let mut v = LargeCopyBitTagged::insertion_samples::<16>(16);
        let tail_moves_to_front = v[0].head.key() && !v[15].head.key();
        let begin = v.as_mut_ptr();
        let tail = begin.wrapping_add(15);
        assert_eq!(tail_len(begin, tail), 16);
        // SAFETY: The sixteen initialized elements include both endpoints.
        unsafe { insert_tail(begin, tail, &mut LargeCopyOrder::new(kani::any())) };
        kani::cover(
            tail_moves_to_front && !v[0].head.key(),
            "the 86-byte tail can shift across the entire prefix",
        );
    }

    macro_rules! leaf_sort4_case {
        ($name:ident, $ty:ty, $input:expr, $buffer:expr, $cmp:expr) => {
            #[kani::proof_for_contract(sort4_stable)]
            #[kani::unwind(5)]
            fn $name() {
                let mut input: [$ty; 4] = $input;
                let mut dst = $buffer;
                // SAFETY: The input has four initialized elements. Dst is separate, aligned
                // storage for four writes.
                unsafe { sort4_stable(input.as_mut_ptr(), dst.as_mut_ptr().cast(), &mut $cmp) };
            }
        };
    }

    leaf_sort4_case!(
        leaf_sort4_bits,
        BitTagged,
        samples(),
        MaybeUninit::<[BitTagged; 4]>::uninit(),
        BitOrder::new(kani::any())
    );
    leaf_sort4_case!(leaf_sort4_bool, bool, samples(), [2u8; 4], BoolOrder::new(kani::any()));
    leaf_sort4_case!(
        leaf_sort4_unordered,
        bool,
        samples(),
        [2u8; 4],
        LocalSafety { state: kani::any() }
    );
    leaf_sort4_case!(
        leaf_sort4_mutating_cell,
        Cell<u8>,
        samples(),
        MaybeUninit::<[Cell<u8>; 4]>::uninit(),
        MutatingCellSafety { state: kani::any() }
    );
    leaf_sort4_case!(
        leaf_sort4_17,
        Bytes17BitTagged,
        bytes17_values(),
        MaybeUninit::<[Bytes17BitTagged; 4]>::uninit(),
        Bytes17Order::new(kani::any())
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

    macro_rules! sort8_case {
        ($name:ident, $ty:ty, $input:expr, $initial:expr, $cmp:expr $(, $stub:ident)*) => {
            #[kani::proof_for_contract(sort8_stable)]
            $(#[kani::stub_verified($stub)])*
            #[kani::unwind(6)]
            fn $name() {
                let mut input: [$ty; 8] = $input;
                let mut separate_dst = [const { $initial }; 8];
                let mut separate_scratch = [const { $initial }; 8];
                let mut backing = [const { $initial }; SMALL_SORT_GENERAL_SCRATCH_LEN];
                let shared = kani::any::<bool>();
                let (dst, scratch) = if shared {
                    let len = length::<16, SMALL_SORT_GENERAL_THRESHOLD>();
                    let (dst_off, scratch_off) = if kani::any() { (0, len) } else { (len / 2, len + 8) };
                    let base = backing.as_mut_ptr().cast::<$ty>();
                    (base.wrapping_add(dst_off), base.wrapping_add(scratch_off))
                } else {
                    (separate_dst.as_mut_ptr().cast::<$ty>(), separate_scratch.as_mut_ptr().cast::<$ty>())
                };
                // SAFETY: The input is separate from the two disjoint, aligned output regions.
                // Each region has room for eight writes in either layout.
                unsafe { sort8_stable(input.as_mut_ptr(), dst, scratch, &mut $cmp) };
                kani::cover(shared, "sort8 returns with shared scratch backing");
                kani::cover(!shared, "sort8 returns with separate scratch backing");
            }
        };
    }

    sort8_case!(
        leaf_sort8_bits,
        BitTagged,
        samples(),
        MaybeUninit::<BitTagged>::uninit(),
        BitOrder::new(kani::any()),
        sort4_stable,
        bidirectional_merge
    );
    sort8_case!(leaf_sort8_bool, bool, samples(), 2u8, BoolOrder::new(kani::any()), sort4_stable);
    sort8_case!(leaf_sort8_unit, (), [(); 8], MaybeUninit::<()>::uninit(), UnitOrder::new(()));
    sort8_case!(
        leaf_sort8_non_copy_unit,
        NonCopyUnit,
        [const { NonCopyUnit }; 8],
        MaybeUninit::<NonCopyUnit>::uninit(),
        NonCopyUnitOrder::new(())
    );
    #[kani::proof_for_contract(sort8_stable)]
    #[kani::solver(minisat)]
    #[kani::unwind(9)]
    fn leaf_sort8_wide() {
        let mut input = [WideBitTagged(0); 8];
        if kani::any() {
            let i = if kani::any() { 0 } else { 7 };
            input[i] = WideBitTagged(2 | u128::from(kani::any::<bool>()));
        }
        let mut backing = [MaybeUninit::<WideBitTagged>::uninit(); 32];
        let offset = if kani::any() { 0 } else { 8 };
        let base = backing.as_mut_ptr().cast::<WideBitTagged>();
        // SAFETY: Each eight-element output range is in backing. Input and both
        // output ranges are disjoint.
        unsafe {
            sort8_stable(
                input.as_mut_ptr(),
                base.add(offset),
                base.add(offset + 16),
                &mut WideOrder::new(kani::any()),
            );
        }
    }

    sort8_case!(
        leaf_sort8_tail,
        BitTagged,
        [BitTagged::from_parts(true, false); 8],
        MaybeUninit::<BitTagged>::uninit(),
        BitTailOrder::new(kani::any())
    );

    // Starting with invalid bool representations makes a missed stub write observable.
    fn check_bool_replacement() {
        let mut input: [bool; 8] = samples();
        let mut dst4 = [2u8; 4];
        let mut dst8 = [2u8; 8];
        let mut scratch = [2u8; 8];
        let mut cmp = BoolOrder::new(kani::any());
        let dst4 = dst4.as_mut_ptr().cast::<bool>();
        let dst8 = dst8.as_mut_ptr().cast::<bool>();
        let scratch = scratch.as_mut_ptr().cast::<bool>();
        // SAFETY: The input contains eight valid bools and each separate output region is
        // writable and aligned for its respective number of bools.
        unsafe {
            sort4_stable(input.as_ptr(), dst4, &mut cmp);
            sort8_stable(input.as_mut_ptr(), dst8, scratch, &mut cmp);
        }
        assert!(elements_initialized_and_valid(dst4, 4));
        assert!(elements_initialized_and_valid(dst8, 8));
        assert!(elements_initialized_and_valid(scratch, 8));
        // SAFETY: The validity checks establish that all output elements are initialized bools.
        unsafe {
            kani::cover(!*dst4 && *dst4.add(3), "sort4 replacement returns both bool values");
            kani::cover(!*dst8 && *dst8.add(7), "sort8 replacement returns both bool values");
        }
    }

    macro_rules! leaf_swap_case {
        ($name:ident, $ty:ty, $cmp:expr) => {
            #[kani::proof_for_contract(swap_if_less)]
            #[kani::unwind(1)]
            fn $name() {
                let mut v: [$ty; 13] = samples();
                let a = length::<0, 12>();
                let b = length::<0, 12>();
                // SAFETY: Both indices are in bounds of the initialized array.
                unsafe { swap_if_less(v.as_mut_ptr(), a, b, &mut $cmp) };
            }
        };
    }

    leaf_swap_case!(leaf_swap_spike, BitTagged, BitSpikeOrder::new(kani::any()));

    fn check_swap_pair<T, F, const N: usize>(v: &mut [T; N], a: usize, b: usize, cmp: &mut F)
    where
        T: Copy + Eq,
        F: Comparator<T> + FnMut(&T, &T) -> bool + Copy + Eq,
    {
        let original = *v;
        let original_cmp = *cmp;
        let base = v.as_mut_ptr();
        assert!(a < N && b < N);
        let pair = pair_values::<T, F>(base, a, b);
        // SAFETY: Both indices are in bounds and the whole array is initialized.
        unsafe { swap_if_less(base, a, b, cmp) };
        assert!(*cmp == original_cmp);
        assert_eq!(pair_values::<T, F>(base, a, b), sorted_pair(pair));
        for i in 0..v.len() {
            assert!(i == a || i == b || v[i] == original[i]);
        }
    }

    fn check_swap_tagged() {
        let mut v: [Tagged; 13] = samples();
        let a = length::<0, 12>();
        let b = length::<0, 12>();
        check_swap_pair(&mut v, a, b, &mut TaggedOrder::new(kani::any()));
    }

    fn check_swap_valid_nonzero() {
        let mut v: [NonZeroU8; 4] = samples();
        let a = length::<0, 3>();
        let b = length::<0, 3>();
        let mut cmp = NonZeroOrder::new(kani::any());
        check_swap_pair(&mut v, a, b, &mut cmp);
        let base = v.as_mut_ptr();
        // SAFETY: The two-element insertion range is in bounds.
        unsafe { insert_tail(base, base.add(1), &mut cmp) };
        assert!(elements_initialized_and_valid(v.as_ptr(), v.len()));
    }

    fn check_swap_unit_unbounded() {
        let mut v = ();
        let mut cmp = UnitOrder::new(());
        // SAFETY: The pointer refers to an initialized unit. Every offset has the same address
        // for a zero-sized element.
        unsafe { swap_if_less(&raw mut v, kani::any(), kani::any(), &mut cmp) };
        assert!(cmp == UnitOrder::new(()));
    }

    macro_rules! sort_prefix_case {
        ($name:ident, $sort:ident, $ty:ty, $cmp:expr, $max:literal,
            [$($n:literal),+], |$len:ident| $input:expr
        ) => {
            #[kani::proof_for_contract($sort)]
            #[kani::solver(minisat)]
            #[kani::unwind(1)]
            fn $name() {
                with_lengths!(symbolic [$($n),+] |$len| {
                    let mut v: [$ty; $max] = $input;
                    $sort(&mut v[..$len], &mut $cmp);
                });
            }
        };
    }

    #[kani::proof_for_contract(sort9_optimal)]
    #[kani::unwind(1)]
    fn leaf_sort9_unit() {
        let mut v = [(); 12];
        let len = length::<9, 12>();
        sort9_optimal(&mut v[..len], &mut UnitOrder::new(()));
        kani::cover(len == 12, "the ZST sort9 reaches length 12");
    }

    #[kani::proof_for_contract(sort13_optimal)]
    #[kani::unwind(1)]
    fn leaf_sort13_unit() {
        let mut v = [(); 17];
        let len = length::<13, 17>();
        sort13_optimal(&mut v[..len], &mut UnitOrder::new(()));
        kani::cover(len == 17, "the ZST sort13 reaches length 17");
    }

    sort_prefix_case!(
        leaf_sort9_bits,
        sort9_optimal,
        BitTagged,
        BitOrder::new(kani::any()),
        12,
        [9, 10, 11, 12],
        |len| samples()
    );
    sort_prefix_case!(
        leaf_sort9_spike,
        sort9_optimal,
        BitTagged,
        BitSpikeOrder::new(kani::any()),
        10,
        [9, 10],
        |len| bit_spike_samples()
    );
    sort_prefix_case!(
        leaf_sort9_unordered,
        sort9_optimal,
        bool,
        LocalSafety { state: kani::any() },
        12,
        [9, 10, 12],
        |len| samples()
    );
    fn sort13_region<T>(v: &mut [T; 17], len: usize) -> &mut [T] {
        assert!(matches!(len, 13 | 16 | 17));
        // SAFETY: v covers all modeled region lengths and the borrow is exclusive.
        unsafe { slice::from_raw_parts_mut(v.as_mut_ptr(), len) }
    }

    fn sort13_length() -> usize {
        if kani::any() { 13 } else { 16 + usize::from(kani::any::<bool>()) }
    }

    #[kani::proof_for_contract(sort13_optimal)]
    #[kani::stub_verified(swap_if_less)]
    #[kani::solver(z3)]
    #[kani::unwind(1)]
    fn leaf_sort13_spike() {
        let len = sort13_length();
        let mut v = bit_spike_samples::<17>();
        sort13_optimal(sort13_region(&mut v, len), &mut BitSpikeOrder::new(kani::any()));
        kani::cover(len == 17 && !v[0].key(), "sort13 moves a zero key to the front");
    }

    #[kani::proof_for_contract(sort13_optimal)]
    #[kani::solver(z3)]
    #[kani::unwind(1)]
    fn leaf_sort13_unordered() {
        let bits = kani::any::<u32>();
        let mut v = [false; 17];
        let mut i = 0;
        repeat!(32, {
            if i < v.len() {
                v[i] = (bits >> i) & 1 != 0;
                i += 1;
            }
        });
        let len = sort13_length();
        sort13_optimal(sort13_region(&mut v, len), &mut LocalSafety { state: kani::any() });
        kani::cover(len == 17, "the unordered sort13 reaches length 17");
    }

    #[kani::proof]
    #[kani::stub_verified(sort4_stable)]
    #[kani::stub_verified(sort8_stable)]
    #[kani::unwind(9)]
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
        check_bool_replacement();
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
