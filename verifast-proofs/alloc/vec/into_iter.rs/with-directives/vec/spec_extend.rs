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
