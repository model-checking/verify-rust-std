use super::{Iterator, SpecFold, TrustedLen, Zip};
use core::ops::Range;

impl Iterator for Range<u128> {
    type Item = u128;

    fn next(&mut self) -> Option<u128> { core::iter::Iterator::next(self) }
    fn size_hint(&self) -> (usize, Option<usize>) { core::iter::Iterator::size_hint(self) }
    fn nth(&mut self, n: usize) -> Option<u128> { core::iter::Iterator::nth(self, n) }
    fn fold<Acc, F: FnMut(Acc, u128) -> Acc>(self, init: Acc, f: F) -> Acc {
        core::iter::Iterator::fold(self, init, f)
    }
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> u128 {
        self.start + idx as u128
    }
}

// The local Iterator forwards next and size_hint to the same TrustedLen implementation.
unsafe impl TrustedLen for Range<u128> where Range<u128>: core::iter::TrustedLen {}

// None represents exactly usize::MAX + 1 remaining elements. Some(n) represents n.
fn remaining_count(remaining: Option<usize>) -> u128 {
    match remaining {
        None => usize::MAX as u128 + 1,
        Some(n) => n as u128,
    }
}

impl Iterator for Option<usize> {
    type Item = u128;

    fn next(&mut self) -> Option<u128> {
        let n = match *self {
            None => usize::MAX,
            Some(n) => n.checked_sub(1)?,
        };
        *self = Some(n);
        Some(n as u128)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.unwrap_or(usize::MAX), *self)
    }

    fn nth(&mut self, n: usize) -> Option<u128> {
        let len = remaining_count(*self);
        let remaining = len.checked_sub(n as u128 + 1);
        *self = Some(remaining.unwrap_or(0) as usize);
        remaining
    }

    fn fold<Acc, F: FnMut(Acc, u128) -> Acc>(self, init: Acc, f: F) -> Acc {
        let len = remaining_count(self);
        core::iter::Iterator::fold(core::iter::Iterator::rev(0..len), init, f)
    }

    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> u128 {
        let len = remaining_count(*self);
        len - 1 - idx as u128
    }
}

// A successful next decrements this exact length by one. Some(0) stays exhausted.
unsafe impl TrustedLen for Option<usize> {}

fn finite<F: FnMut(u128, (u128, u128)) -> u128>(f: F) -> u128
//@ req thread_token(?t) &*& t == currentThread &*& <F>.own(t, f);
//@ ens thread_token(t) &*& <u128>.own(t, result);
{
    let zip = Zip { a: Some(3usize), b: Some(5usize), index: 0, len: 0 };
    //@ produce_type_interp::<u128>();
    //@ produce_type_interp::<usize>();
    //@ close usize_own(t, 3);
    //@ close usize_own(t, 5);
    //@ close std::option::Option_own::<usize>(t, zip.a);
    //@ close std::option::Option_own::<usize>(t, zip.b);
    //@ leak type_interp::<usize>();
    //@ close u128_own(t, 0);
    //@ close iter::adapters::zip::Zip_own::<std::option::Option<usize>, std::option::Option<usize>>(t, zip);
    //@ leak type_interp::<u128>();
    SpecFold::spec_fold(zip, 0, f)
}

fn multi_batch<F: FnMut(u128, (u128, u128)) -> u128>(f: F) -> u128
//@ req thread_token(?t) &*& t == currentThread &*& <F>.own(t, f);
//@ ens thread_token(t) &*& <u128>.own(t, result);
{
    let zip = Zip { a: None::<usize>, b: None::<usize>, index: 0, len: 0 };
    //@ produce_type_interp::<u128>();
    //@ close std::option::Option_own::<usize>(t, zip.a);
    //@ close std::option::Option_own::<usize>(t, zip.b);
    //@ close u128_own(t, 0);
    //@ close iter::adapters::zip::Zip_own::<std::option::Option<usize>, std::option::Option<usize>>(t, zip);
    //@ leak type_interp::<u128>();
    SpecFold::spec_fold(zip, 0, f)
}

#[cfg(test)]
fn count_pair(n: u128, _: (u128, u128)) -> u128 { n.wrapping_add(1) }

#[cfg(test)]
#[inline(never)]
fn public_range_fold() -> u128 {
    Iterator::fold(Zip::new(0..3u128, 0..5u128), 0, count_pair)
}

#[cfg(test)]
#[test]
fn public_fold_count() {
    assert_eq!(public_range_fold(), 3);
    assert_eq!(Iterator::fold(Zip::new(0..0u128, 0..5u128), 0, count_pair), 0);
}

#[cfg(test)]
#[test]
fn finite_count() {
    assert_eq!(finite(count_pair), 3);
}

#[cfg(test)]
#[test]
fn none_to_some_boundary() {
    let n = usize::MAX as u128 + 1;
    let mut edge = 0..n;
    assert_eq!(Iterator::size_hint(&edge), (usize::MAX, None));
    assert_eq!(Iterator::next(&mut edge), Some(0));
    assert_eq!(Iterator::size_hint(&edge), (usize::MAX, Some(usize::MAX)));
    let mut empty = Some(0usize);
    assert_eq!(Iterator::size_hint(&empty), (0, Some(0)));
    assert_eq!(Iterator::next(&mut empty), None);
    let mut countdown = None::<usize>;
    assert_eq!(Iterator::size_hint(&countdown), (usize::MAX, None));
    assert_eq!(Iterator::next(&mut countdown), Some(usize::MAX as u128));
    assert_eq!(Iterator::size_hint(&countdown), (usize::MAX, Some(usize::MAX)));
}

#[cfg(test)]
#[test]
fn multi_batch_count() {
    assert_eq!(multi_batch(count_pair), usize::MAX as u128 + 1);
}
