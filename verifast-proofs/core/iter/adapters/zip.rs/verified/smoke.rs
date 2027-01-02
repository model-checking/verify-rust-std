use core::iter::Iterator as CoreIterator;
use core::ops::Range;

use super::{Iterator, SpecFold, TrustedLen, Zip};
//@ use std::option::*;

impl Iterator for Range<u128> {
    type Item = u128;

    fn next(&mut self) -> Option<u128> {
        CoreIterator::next(self)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        CoreIterator::size_hint(self)
    }

    fn nth(&mut self, n: usize) -> Option<u128> {
        CoreIterator::nth(self, n)
    }

    fn fold<Acc, F: FnMut(Acc, u128) -> Acc>(self, init: Acc, f: F) -> Acc {
        CoreIterator::fold(self, init, f)
    }

    /// # Safety
    ///
    /// Caller must ensure `idx < self.size_hint().0`.
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> u128 {
        self.start + idx as u128
    }
}

// SAFETY: The local `Iterator` impl delegates `next` and `size_hint` directly to
// `core::iter::Iterator` on `Range<u128>`, which satisfies `core::iter::TrustedLen`.
unsafe impl TrustedLen for Range<u128> where Range<u128>: core::iter::TrustedLen {}

// `None` represents exactly `usize::MAX + 1` remaining elements; `Some(n)` represents `n`.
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
        CoreIterator::fold(CoreIterator::rev(0..len), init, f)
    }

    /// # Safety
    ///
    /// Caller must ensure `idx < remaining_count(*self)`.
    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> u128 {
        let len = remaining_count(*self);
        len - 1 - idx as u128
    }
}

// SAFETY: `size_hint` reports `(n, Some(n))` for `Some(n)` and `(usize::MAX, None)` for `None`
// (`usize::MAX + 1` remaining items); each `next` call decrements the exact remaining count by one,
// and `Some(0)` stays exhausted.
unsafe impl TrustedLen for Option<usize> {}

/*@
lem own_countdown_zip(t: thread_id_t, zip: Zip<std::option::Option<usize>, std::option::Option<usize>>)
    nonghost_callers_only
    req true;
    ens <Zip<std::option::Option<usize>, std::option::Option<usize>>>.own(t, zip) &*&
        <u128>.own(t, 0);
{
    produce_type_interp::<usize>();
    match zip.a {
        Option::None => {}
        Option::Some(n) => { close usize_own(t, n); }
    }
    match zip.b {
        Option::None => {}
        Option::Some(n) => { close usize_own(t, n); }
    }
    close std::option::Option_own::<usize>(t, zip.a);
    close std::option::Option_own::<usize>(t, zip.b);
    leak type_interp::<usize>();
    produce_type_interp::<u128>();
    close u128_own(t, 0);
    close iter::adapters::zip::Zip_own::<std::option::Option<usize>, std::option::Option<usize>>(t, zip);
    leak type_interp::<u128>();
}
@*/

fn finite<F: FnMut(u128, (u128, u128)) -> u128>(f: F) -> u128
//@ req thread_token(?t) &*& t == currentThread &*& <F>.own(t, f);
//@ ens thread_token(t) &*& <u128>.own(t, result);
{
    let zip = Zip {
        a: Some(3usize),
        b: Some(5usize),
        index: 0,
        len: 0,
    };
    //@ own_countdown_zip(t, zip);
    SpecFold::spec_fold(zip, 0, f)
}

fn multi_batch<F: FnMut(u128, (u128, u128)) -> u128>(f: F) -> u128
//@ req thread_token(?t) &*& t == currentThread &*& <F>.own(t, f);
//@ ens thread_token(t) &*& <u128>.own(t, result);
{
    let zip = Zip {
        a: None::<usize>,
        b: None::<usize>,
        index: 0,
        len: 0,
    };
    //@ own_countdown_zip(t, zip);
    SpecFold::spec_fold(zip, 0, f)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn count_pair(n: u128, _: (u128, u128)) -> u128 {
        n.wrapping_add(1)
    }

    // Prevent `-O` from constant-folding across the specialized `Iterator::fold` dispatch.
    #[inline(never)]
    fn public_range_fold() -> u128 {
        Iterator::fold(Zip::new(0..3u128, 0..5u128), 0, count_pair)
    }

    #[test]
    fn public_fold_count() {
        assert_eq!(public_range_fold(), 3);
        assert_eq!(
            Iterator::fold(Zip::new(0..0u128, 0..5u128), 0, count_pair),
            0
        );
    }

    #[test]
    fn finite_count() {
        assert_eq!(finite(count_pair), 3);
    }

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
        assert_eq!(
            Iterator::size_hint(&countdown),
            (usize::MAX, Some(usize::MAX))
        );
    }

    #[test]
    fn multi_batch_count() {
        assert_eq!(multi_batch(count_pair), usize::MAX as u128 + 1);
    }
}
