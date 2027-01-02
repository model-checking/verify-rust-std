use core::mem::ManuallyDrop;
use core::ptr;

use super::{IntoIter, SpecExtend, SpecFromIterNested, Vec};

/// Specialization trait used for Vec::from_iter
///
/// ## The delegation graph:
///
/// ```text
/// +-------------+
/// |FromIterator |
/// +-+-----------+
///   |
///   v
/// +-+---------------------------------+  +---------------------+
/// |SpecFromIter                    +---->+SpecFromIterNested   |
/// |where I:                        |  |  |where I:             |
/// |  Iterator (default)------------+  |  |  Iterator (default) |
/// |  vec::IntoIter                 |  |  |  TrustedLen         |
/// |  InPlaceCollect--(fallback to)-+  |  +---------------------+
/// +-----------------------------------+
/// ```
pub(super) trait SpecFromIter<T, I> {
    fn from_iter(iter: I) -> Self;
}

impl<T, I> SpecFromIter<T, I> for Vec<T>
where
    I: Iterator<Item = T>,
{
    default fn from_iter(iterator: I) -> Self {
        SpecFromIterNested::from_iter(iterator)
    }
}

impl<T> SpecFromIter<T, IntoIter<T>> for Vec<T> {
    fn from_iter(iterator: IntoIter<T>) -> Self {
        // A common case is passing a vector into a function which immediately
        // re-collects into a vector. We can short circuit this if the IntoIter
        // has not been advanced at all.
        // When it has been advanced We can also reuse the memory and move the data to the front.
        // But we only do so when the resulting Vec wouldn't have more unused capacity
        // than creating it through the generic FromIterator implementation would. That limitation
        // is not strictly necessary as Vec's allocation behavior is intentionally unspecified.
        // But it is a conservative choice.
        let has_advanced = iterator.buf != iterator.ptr;
        if !has_advanced || iterator.len() >= iterator.cap / 2 {
            let it = ManuallyDrop::new(iterator);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                if has_advanced {
                    ptr::copy(it.ptr.as_ptr(), it.buf.as_ptr(), it.len());
                }
                return Vec::from_parts(it.buf, it.len(), it.cap);
            }
        }

        let mut vec = Vec::new();
        // must delegate to spec_extend() since extend() itself delegates
        // to spec_from for empty Vecs
        vec.spec_extend(iterator);
        vec
    }
}

#[cfg(kani)]
mod verify {
    use core::kani;
    use core::mem::SizedTypeProperties;
    use core::num::NonZero;

    use super::*;
    use crate::alloc::Global;
    use crate::vec::into_iter::verify::{
        AlignedZst, Elem, LargeElem, Marker, NonPow2, PaddedNiche, Window, marked,
    };

    // Verifies the direct-reuse (`!has_advanced`) path of `SpecFromIter<T, IntoIter<T>>`.
    // The `has_advanced` `ptr::copy` (`memmove`) and `spec_extend` fallback paths are
    // verified polymorphically and unboundedly in `verifast-proofs/alloc/vec/into_iter.rs/`.
    fn collect_unadvanced<T: Elem>() {
        let mut window = Window::arbitrary::<T>();
        if !T::IS_ZST {
            window.front = 0;
        }
        let len = window.len();
        if window.small_witness::<T>() {
            kani::cover(len != 0, "collects a nonempty unadvanced iterator");
            kani::cover(len == 0, "collects an empty unadvanced iterator");
        }
        let marker = Marker::arbitrary::<T>(len);
        let input = marked::<T, _>(window, marker, Global);
        assert!(input.buf == input.ptr);
        let base = input.buf;
        let vec: Vec<T> = input.collect();
        assert!(vec.len() == len && vec.capacity() == window.cap);
        assert!(vec.as_ptr() == base.as_ptr());

        if len != 0 {
            // SAFETY: The checked output length includes the initialized marker slot.
            let element = unsafe { &*vec.as_ptr().add(marker.index) };
            assert!(element.marker() == marker.value);
        }
        drop(vec);
    }

    macro_rules! cases {
        ($($name:ident: $ty:ty),+ $(,)?) => {$(
            #[kani::proof]
            fn $name() {
                collect_unadvanced::<$ty>();
            }
        )+};
    }

    cases! {
        check_from_iter_u8: u8,
        check_from_iter_nonpow2: NonPow2,
        check_from_iter_nonzero: NonZero<u8>,
        check_from_iter_padded: PaddedNiche,
        check_from_iter_large: LargeElem,
        check_from_iter_unit: (),
        check_from_iter_aligned_zst: AlignedZst,
    }
}
