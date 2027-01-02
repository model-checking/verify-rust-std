use core::clone::TrivialClone;
use core::iter::TrustedLen;
use core::slice;

use super::{IntoIter, Vec};
use crate::alloc::Allocator;

// Specialization trait used for Vec::extend
pub(super) trait SpecExtend<T, I> {
    fn spec_extend(&mut self, iter: I);
}

impl<T, I, A: Allocator> SpecExtend<T, I> for Vec<T, A>
where
    I: Iterator<Item = T>,
{
    default fn spec_extend(&mut self, iter: I) {
        self.extend_desugared(iter)
    }
}

impl<T, I, A: Allocator> SpecExtend<T, I> for Vec<T, A>
where
    I: TrustedLen<Item = T>,
{
    default fn spec_extend(&mut self, iterator: I) {
        self.extend_trusted(iterator)
    }
}

impl<T, A1: Allocator, A2: Allocator> SpecExtend<T, IntoIter<T, A2>> for Vec<T, A1> {
    fn spec_extend(&mut self, iterator: IntoIter<T, A2>) {
        unsafe { append_into_iter__VeriFast_wrapper(self, iterator) }
    }
}

pub(super) unsafe fn append_into_iter__VeriFast_wrapper<T, A1: Allocator, A2: Allocator>(
    target: &mut Vec<T, A1>,
    iterator: IntoIter<T, A2>,
) {
    let mut input = iterator;
    // ignore-tidy-undocumented-unsafe
    unsafe {
        target.append_elements({
            let slice;
            {
                slice = input.as_slice() as *const [T];
            }
            slice
        });
    }
    input.forget_remaining_elements_and_dealloc();
}

impl<'a, T: 'a, I, A: Allocator> SpecExtend<&'a T, I> for Vec<T, A>
where
    I: Iterator<Item = &'a T>,
    T: Clone,
{
    default fn spec_extend(&mut self, iterator: I) {
        self.spec_extend(iterator.cloned())
    }
}

impl<'a, T: 'a, A: Allocator> SpecExtend<&'a T, slice::Iter<'a, T>> for Vec<T, A>
where
    T: TrivialClone,
{
    fn spec_extend(&mut self, iterator: slice::Iter<'a, T>) {
        let slice = trivial_clone_source__VeriFast_wrapper(iterator);
        unsafe { append_shared_slice__VeriFast_wrapper(self, slice) }
    }
}

pub(super) unsafe fn append_shared_slice__VeriFast_wrapper<'a, T, A: Allocator>(
    target: &mut Vec<T, A>,
    slice: &'a [T],
) {
    // ignore-tidy-undocumented-unsafe
    unsafe { target.append_elements(slice) };
}

pub(super) fn trivial_clone_source__VeriFast_wrapper<'a, T: TrivialClone>(iterator: slice::Iter<'a, T>) -> &'a [T] {
    iterator.as_slice()
}

#[cfg(kani)]
mod verify {
    use core::kani;
    use core::mem::SizedTypeProperties;
    use core::num::NonZero;

    use super::*;
    use crate::alloc::Global;
    use crate::vec::into_iter::verify::{
        AlignedZst, AllocState, Elem, LargeElem, Marker, OverAlloc, PaddedNiche, TrivialCloneElem,
        Window, marked, marked_vec,
    };

    fn destination<T: Elem>(src: Window, marker: Marker) -> (Window, Marker) {
        let dst = Window::arbitrary::<T>();
        // Normal-return path: combined length fits in `usize`. The complementary
        // ZST overflow branch (`src.len() > usize::MAX - dst.old_len`) is verified
        // separately by `check_spec_extend_{into_iter,slice}_zst_overflow` (`should_panic`).
        kani::assume(src.len() <= usize::MAX.wrapping_sub(dst.old_len));
        let other = Marker::arbitrary::<T>(dst.old_len);
        if !T::IS_ZST && src.len() != 0 && dst.old_len != 0 {
            kani::assume(marker.value != other.value);
        }
        (dst, other)
    }

    fn check_append<T: Elem, A: Allocator>(
        dst: &Vec<T, A>,
        base: *const T,
        dest: Window,
        dest_mark: Marker,
        source: Window,
        source_mark: Marker,
    ) {
        let total = dest.old_len.wrapping_add(source.len());
        assert!(dst.len() == total && dst.capacity() >= total);
        let grows = total > dest.cap;
        if !grows {
            assert!(dst.as_ptr() == base && dst.capacity() == dest.cap);
        }
        let data = dst.as_ptr();
        if dest.old_len != 0 {
            // SAFETY: The destination marker is inside the checked initialized prefix.
            let element = unsafe { &*data.add(dest_mark.index) };
            assert!(element.marker() == dest_mark.value);
        }
        if source.len() != 0 {
            let index = dest.old_len.wrapping_add(source_mark.index);
            // SAFETY: The length check includes the entire appended range.
            let element = unsafe { &*data.add(index) };
            assert!(element.marker() == source_mark.value);
        }
    }

    fn cover_append<T: Elem>(dest: Window, source: Window) {
        let total = dest.old_len.wrapping_add(source.len());
        let grows = total > dest.cap;
        // Restrict the call sites too, since Kani also checks their reachability.
        let small = dest.small_witness::<T>()
            && source.small_witness::<T>()
            // The grown capacity is max(total, 2 * cap, minimum capacity).
            && (!grows || (dest.cap <= 8 && total <= 16));
        if small {
            kani::cover(
                !grows && source.len() != 0 && dest.old_len != 0,
                "appends to a nonempty vector without reservation",
            );
            kani::cover(
                if T::IS_ZST { total == usize::MAX } else { grows && dest.old_len != 0 },
                "grows the existing allocation or fills ZST length space",
            );
        }
    }

    fn cover_move<T: Elem>(dest: Window, source: Window) {
        let total = dest.old_len.wrapping_add(source.len());
        let grows = total > dest.cap;
        let small = source.small_witness::<T>()
            && dest.small_witness::<T>()
            && (!grows || (dest.cap <= 8 && total <= 16));
        if small {
            kani::cover(
                !grows && source.len() != 0 && dest.old_len != 0,
                "moves into a nonempty destination without growing",
            );
            kani::cover(
                if T::IS_ZST {
                    total == usize::MAX
                } else {
                    grows && dest.old_len != 0 && source.len() != 0
                },
                "grows the destination or fills ZST length space",
            );
            kani::cover(
                source.front > 0 && source.back() < source.old_len && source.len() != 0,
                "moves the source after both ends advance",
            );
        }
    }

    fn move_elements<T: Elem, A1: Allocator, A2: Allocator>(
        dst_alloc: A1,
        src_alloc: A2,
    ) -> (bool, bool) {
        let source = Window::arbitrary::<T>();
        let source_mark = Marker::arbitrary::<T>(source.len());
        let (dest, dest_mark) = destination::<T>(source, source_mark);
        cover_move::<T>(dest, source);
        let input = marked::<T, _>(source, source_mark, src_alloc);
        let mut dst = marked_vec::<T, _>(dest.cap, dest.old_len, dest_mark, dst_alloc);
        let base = dst.as_ptr();
        dst.spec_extend(input);

        check_append(&dst, base, dest, dest_mark, source, source_mark);
        let dest_allocated = !T::IS_ZST && dst.capacity() != 0;
        drop(dst);
        (dest_allocated, !T::IS_ZST && source.cap != 0)
    }

    #[kani::proof]
    fn check_spec_extend_into_iter_dst_alloc() {
        let state = AllocState::default();
        let (allocated, _) = move_elements::<NonZero<u8>, _, _>(state.allocator(), OverAlloc);
        state.check(allocated);
    }

    #[kani::proof]
    fn check_spec_extend_into_iter_src_alloc() {
        let state = AllocState::default();
        let (_, allocated) = move_elements::<NonZero<u8>, _, _>(OverAlloc, state.allocator());
        state.check(allocated);
    }

    #[kani::proof]
    fn check_spec_extend_into_iter_aligned_zst() {
        move_elements::<AlignedZst, _, _>(Global, Global);
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_spec_extend_into_iter_zst_overflow() {
        let source = Window::arbitrary::<AlignedZst>();
        let dest = Window::arbitrary::<AlignedZst>();
        kani::assume(source.len() > usize::MAX.wrapping_sub(dest.old_len));
        let source_mark = Marker::arbitrary::<AlignedZst>(source.len());
        let dest_mark = Marker::arbitrary::<AlignedZst>(dest.old_len);
        let input = marked::<AlignedZst, _>(source, source_mark, Global);
        let mut dst = marked_vec::<AlignedZst, _>(dest.cap, dest.old_len, dest_mark, Global);
        dst.spec_extend(input);
    }

    fn clone_slice<T: Elem + TrivialClone>() {
        let source = Window::arbitrary::<T>();
        let source_mark = Marker::arbitrary::<T>(source.len());
        let (dest, dest_mark) = destination::<T>(source, source_mark);
        cover_append::<T>(dest, source);
        let input = marked::<T, _>(source, source_mark, Global);
        let mut dst = marked_vec::<T, _>(dest.cap, dest.old_len, dest_mark, Global);
        let base = dst.as_ptr();

        dst.extend_from_slice(input.as_slice());

        check_append(&dst, base, dest, dest_mark, source, source_mark);
        if source.len() != 0 {
            // SAFETY: The borrowed source still owns the initialized marker slot.
            let element = unsafe { &*input.ptr.as_ptr().add(source_mark.index) };
            assert!(element.marker() == source_mark.value);
        }
        drop(dst);
        drop(input);
    }

    macro_rules! slices {
        ($($name:ident: $ty:ty),+ $(,)?) => {$(
            #[kani::proof]
            fn $name() {
                clone_slice::<$ty>();
            }
        )+};
    }

    slices! {
        check_spec_extend_slice_trivial_clone: TrivialCloneElem,
        check_spec_extend_slice_nonzero: NonZero<u8>,
        check_spec_extend_slice_padded: PaddedNiche,
        check_spec_extend_slice_large: LargeElem,
        check_spec_extend_slice_unit: (),
        check_spec_extend_slice_aligned_zst: AlignedZst,
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_spec_extend_slice_zst_overflow() {
        let source = Window::arbitrary::<AlignedZst>();
        let dest = Window::arbitrary::<AlignedZst>();
        kani::assume(source.len() > usize::MAX.wrapping_sub(dest.old_len));
        let source_mark = Marker::arbitrary::<AlignedZst>(source.len());
        let dest_mark = Marker::arbitrary::<AlignedZst>(dest.old_len);
        let input = marked::<AlignedZst, _>(source, source_mark, Global);
        let mut dst = marked_vec::<AlignedZst, _>(dest.cap, dest.old_len, dest_mark, Global);
        dst.extend_from_slice(input.as_slice());
    }
}
