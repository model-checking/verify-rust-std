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
        let mut input = iterator;
        let has_advanced = input.buf.as_ptr() != input.ptr.as_ptr();
        if !has_advanced || {
            let remaining = input.len();
            let allocated = input.cap;
            remaining >= allocated / 2
        } {
            let mut it = ManuallyDrop::new(input);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                if has_advanced {
                    let src = it.ptr.as_ptr();
                    let dst = it.buf.as_ptr();
                    let n = it.len();
                    ptr::copy(src, dst, n);
                }
                let buf = it.buf;
                let len = it.len();
                let capacity = it.cap;
                return Vec::from_parts(buf, len, capacity);
            }
        }

        let mut vec = Vec::new();
        // must delegate to spec_extend() since extend() itself delegates
        // to spec_from for empty Vecs
        unsafe { super::spec_extend::append_into_iter__VeriFast_wrapper(&mut vec, input) };
        vec
    }
}
