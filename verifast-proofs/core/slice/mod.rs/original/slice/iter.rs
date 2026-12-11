use crate::marker::PhantomData;
use crate::num::NonZero;

#[stable(feature = "rust1", since = "1.0.0")]
pub struct Iter<'a, T: 'a> {
    slice: &'a [T],
    idx: usize,
    back: usize,
}
impl<'a, T> Iter<'a, T> {
    pub(super) const fn new(slice: &'a [T]) -> Self {
        Self { slice, idx: 0, back: slice.len() }
    }
}
#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for Iter<'a, T> {
    type Item = &'a T;
    fn next(&mut self) -> Option<&'a T> {
        if self.idx < self.back {
            let item = &self.slice[self.idx];
            self.idx += 1;
            Some(item)
        } else {
            None
        }
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.back - self.idx;
        (rem, Some(rem))
    }
}
#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> DoubleEndedIterator for Iter<'a, T> {
    fn next_back(&mut self) -> Option<&'a T> {
        if self.idx < self.back {
            self.back -= 1;
            Some(&self.slice[self.back])
        } else {
            None
        }
    }
}
#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> ExactSizeIterator for Iter<'a, T> {}

#[stable(feature = "rust1", since = "1.0.0")]
pub struct IterMut<'a, T: 'a>(PhantomData<&'a mut [T]>);
impl<'a, T> IterMut<'a, T> {
    pub(super) const fn new(_: &'a mut [T]) -> Self { Self(PhantomData) }
}

macro_rules! stub_iter {
    ($name:ident, $($t:tt)*) => {
        #[stable(feature = "rust1", since = "1.0.0")]
        pub struct $name<'a, T: 'a>(PhantomData<&'a [T]>);
        impl<'a, T> $name<'a, T> {
            pub(super) const fn new($($t)*) -> Self { Self(PhantomData) }
        }
    };
}
stub_iter!(Windows, _: &'a [T], _: NonZero<usize>);
#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T> Iterator for Windows<'a, T> {
    type Item = &'a [T];
    fn next(&mut self) -> Option<&'a [T]> { None }
}
stub_iter!(Chunks, _: &'a [T], _: usize);
stub_iter!(ChunksMut, _: &'a mut [T], _: usize);
stub_iter!(ChunksExact, _: &'a [T], _: usize);
stub_iter!(ChunksExactMut, _: &'a mut [T], _: usize);
stub_iter!(RChunks, _: &'a [T], _: usize);
stub_iter!(RChunksMut, _: &'a mut [T], _: usize);
stub_iter!(RChunksExact, _: &'a [T], _: usize);
stub_iter!(RChunksExactMut, _: &'a mut [T], _: usize);

#[stable(feature = "array_windows", since = "1.94.0")]
pub struct ArrayWindows<'a, T: 'a, const N: usize>(PhantomData<&'a [T]>);
impl<'a, T, const N: usize> ArrayWindows<'a, T, N> {
    pub(super) const fn new(_: &'a [T]) -> Self { Self(PhantomData) }
}
#[stable(feature = "array_windows", since = "1.94.0")]
impl<'a, T, const N: usize> Iterator for ArrayWindows<'a, T, N> {
    type Item = &'a [T; N];
    fn next(&mut self) -> Option<&'a [T; N]> { None }
}

macro_rules! stub_pred_iter {
    ($name:ident, $($t:tt)*) => {
        #[stable(feature = "rust1", since = "1.0.0")]
        pub struct $name<'a, T: 'a, P>(PhantomData<(&'a [T], P)>);
        impl<'a, T, P> $name<'a, T, P> {
            pub(super) fn new($($t)*) -> Self { Self(PhantomData) }
        }
    };
}
stub_pred_iter!(Split, _: &'a [T], _: P);
stub_pred_iter!(SplitMut, _: &'a mut [T], _: P);
stub_pred_iter!(RSplit, _: &'a [T], _: P);
stub_pred_iter!(RSplitMut, _: &'a mut [T], _: P);
stub_pred_iter!(SplitInclusive, _: &'a [T], _: P);
stub_pred_iter!(SplitInclusiveMut, _: &'a mut [T], _: P);
stub_pred_iter!(SplitN, _: Split<'a, T, P>, _: usize);
stub_pred_iter!(SplitNMut, _: SplitMut<'a, T, P>, _: usize);
stub_pred_iter!(RSplitN, _: RSplit<'a, T, P>, _: usize);
stub_pred_iter!(RSplitNMut, _: RSplitMut<'a, T, P>, _: usize);

#[stable(feature = "slice_group_by", since = "1.77.0")]
pub struct ChunkBy<'a, T: 'a, P>(PhantomData<&'a [T]>, P);
impl<'a, T, P> ChunkBy<'a, T, P> {
    pub(super) const fn new(_: &'a [T], p: P) -> Self { Self(PhantomData, p) }
}
#[stable(feature = "slice_group_by", since = "1.77.0")]
pub struct ChunkByMut<'a, T: 'a, P>(PhantomData<&'a mut [T]>, P);
impl<'a, T, P> ChunkByMut<'a, T, P> {
    pub(super) const fn new(_: &'a mut [T], p: P) -> Self { Self(PhantomData, p) }
}
