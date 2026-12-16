#[cfg(all(kani, ch10_proofs))]
use core::kani;
use core::ptr;

use super::{Drain, Vec};
use crate::alloc::{Allocator, Global};

/// A splicing iterator for `Vec`.
///
/// This struct is created by [`Vec::splice()`].
/// See its documentation for more.
///
/// # Example
///
/// ```
/// let mut v = vec![0, 1, 2];
/// let new = [7, 8];
/// let iter: std::vec::Splice<'_, _> = v.splice(1.., new);
/// ```
#[derive(Debug)]
#[stable(feature = "vec_splice", since = "1.21.0")]
pub struct Splice<
    'a,
    I: Iterator + 'a,
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")] A: Allocator + 'a = Global,
> {
    pub(super) drain: Drain<'a, I::Item, A>,
    pub(super) replace_with: I,
}

#[stable(feature = "vec_splice", since = "1.21.0")]
impl<I: Iterator, A: Allocator> Iterator for Splice<'_, I, A> {
    type Item = I::Item;

    fn next(&mut self) -> Option<Self::Item> {
        self.drain.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.drain.size_hint()
    }
}

#[stable(feature = "vec_splice", since = "1.21.0")]
impl<I: Iterator, A: Allocator> DoubleEndedIterator for Splice<'_, I, A> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.drain.next_back()
    }
}

#[stable(feature = "vec_splice", since = "1.21.0")]
impl<I: Iterator, A: Allocator> ExactSizeIterator for Splice<'_, I, A> {}

// See also: [`crate::collections::vec_deque::Splice`].
#[stable(feature = "vec_splice", since = "1.21.0")]
impl<I: Iterator, A: Allocator> Drop for Splice<'_, I, A> {
    #[cfg_attr(all(kani, ch10_proofs), kani::requires(
        unsafe {
            let v = &*self.drain.vec.as_ptr();
            let rem = kani::mem::iter_remaining(&self.replace_with);
            v.len <= self.drain.tail_start
                && self.drain.tail_start <= v.capacity()
                && self.drain.tail_len <= v.capacity() - self.drain.tail_start
                && (rem <= self.drain.tail_start - v.len
                    || rem - (self.drain.tail_start - v.len)
                        <= v.capacity() - (self.drain.tail_start + self.drain.tail_len))
        }
    ))]
    #[cfg_attr(all(kani, ch10_proofs), kani::modifies(
        &mut self.drain.iter,
        &mut self.drain.tail_start,
        unsafe { &mut (*self.drain.vec.as_ptr()).len },
        &mut self.replace_with,
        unsafe {
            let v = &mut *self.drain.vec.as_ptr();
            core::ptr::slice_from_raw_parts_mut(v.as_mut_ptr(), v.capacity())
        }
    ))]
    #[cfg_attr(all(kani, ch10_proofs), kani::ensures(|_| {
        let v = unsafe { &*self.drain.vec.as_ptr() };
        let init_len = old(unsafe { (*self.drain.vec.as_ptr()).len });
        let init_rem = old(kani::mem::iter_remaining(&self.replace_with));
        let empty = [].iter();
        kani::mem::iter_valid_step(&self.drain.iter, &empty)
            && v.len == init_len + init_rem
            && v.len <= v.capacity()
            && (self.drain.tail_len == 0 || v.len <= self.drain.tail_start)
            && self.drain.tail_start <= v.capacity()
            && self.drain.tail_len <= v.capacity() - self.drain.tail_start
    }))]
    fn drop(&mut self) {
        #[cfg_attr(all(kani, ch10_proofs), kani::loop_modifies(&self.drain.iter))]
        #[cfg_attr(all(kani, ch10_proofs), kani::loop_invariant(true))]
        self.drain.by_ref().for_each(drop);
        // At this point draining is done and the only remaining tasks are splicing
        // and moving things into the final place.
        // Which means we can replace the slice::Iter with pointers that won't point to deallocated
        // memory, so that Drain::drop is still allowed to call iter.len(), otherwise it would break
        // the ptr.offset_from_unsigned contract.
        self.drain.iter = [].iter();

        // ignore-tidy-undocumented-unsafe
        unsafe {
            if self.drain.tail_len == 0 {
                self.drain.vec.as_mut().extend(self.replace_with.by_ref());
                return;
            }

            // First fill the range left by drain().
            if !self.drain.fill(&mut self.replace_with) {
                return;
            }

            // There may be more elements. Use the lower bound as an estimate.
            // FIXME: Is the upper bound a better guess? Or something else?
            let (lower_bound, _upper_bound) = self.replace_with.size_hint();
            if lower_bound > 0 {
                self.drain.move_tail(lower_bound);
                if !self.drain.fill(&mut self.replace_with) {
                    return;
                }
            }

            // Collect any remaining elements.
            // This is a zero-length vector which does not allocate if `lower_bound` was exact.
            let mut collected = self.replace_with.by_ref().collect::<Vec<I::Item>>().into_iter();
            // Now we have an exact count.
            if collected.len() > 0 {
                self.drain.move_tail(collected.len());
                let filled = self.drain.fill(&mut collected);
                debug_assert!(filled);
                debug_assert_eq!(collected.len(), 0);
            }
        }
        // Let `Drain::drop` move the tail back if necessary and restore `vec.len`.
    }
}

#[cfg(all(kani, ch10_proofs))]
struct KaniRawCopy<T>(core::mem::ManuallyDrop<T>);

#[cfg(all(kani, ch10_proofs))]
impl<T> Clone for KaniRawCopy<T> {
    fn clone(&self) -> Self {
        KaniRawCopy(core::mem::ManuallyDrop::new(unsafe { core::ptr::read(&*self.0) }))
    }
}

/// Private helper methods for `Splice::drop`
impl<T, A: Allocator> Drain<'_, T, A> {
    /// The range from `self.vec.len` to `self.tail_start` contains elements
    /// that have been moved out.
    /// Fill that range as much as possible with new elements from the `replace_with` iterator.
    /// Returns `true` if we filled the entire range. (`replace_with.next()` didn’t return `None`.)
    #[cfg_attr(all(kani, ch10_proofs), kani::requires(
        unsafe {
            let v = &*self.vec.as_ptr();
            v.len <= self.tail_start && self.tail_start <= v.capacity()
        }
    ))]
    #[cfg_attr(all(kani, ch10_proofs), kani::modifies(
        unsafe { &mut (*self.vec.as_ptr()).len },
        replace_with,
        unsafe {
            let v = &mut *self.vec.as_ptr();
            core::ptr::slice_from_raw_parts_mut(v.as_mut_ptr(), v.capacity())
        }
    ))]
    #[cfg_attr(all(kani, ch10_proofs), kani::ensures(|res: &bool| {
        let init_len = old(unsafe { (*self.vec.as_ptr()).len });
        let init_rem = old(kani::mem::iter_remaining(replace_with));
        let init_rw = &old(KaniRawCopy(core::mem::ManuallyDrop::new(unsafe {
            core::ptr::read(replace_with as *const I)
        })));
        let cur_len = unsafe { (*self.vec.as_ptr()).len };
        let cur_rem = kani::mem::iter_remaining(replace_with);
        cur_len >= init_len
            && cur_len <= self.tail_start
            && cur_rem <= init_rem
            && cur_len - init_len == init_rem - cur_rem
            && kani::mem::iter_valid_step(replace_with, &*init_rw.0)
            && if *res { cur_len == self.tail_start } else { cur_rem == 0 }
    }))]
    unsafe fn fill<I: Iterator<Item = T>>(&mut self, replace_with: &mut I) -> bool {
        // SAFETY: Pointer is valid.
        let vec = unsafe { self.vec.as_mut() };
        let range_start = vec.len;
        let range_end = self.tail_start;
        // The elements in this range are not initialized so we avoid creating a slice.
        #[cfg(all(kani, ch10_proofs))]
        let kani_init_rem = kani::mem::iter_remaining(replace_with);
        #[cfg(all(kani, ch10_proofs))]
        let kani_init_rw =
            core::mem::ManuallyDrop::new(unsafe { core::ptr::read(replace_with as *const I) });
        #[cfg(all(kani, ch10_proofs))]
        let kani_cap = vec.capacity();

        #[cfg_attr(all(kani, ch10_proofs), kani::loop_modifies(
            &vec.len,
            &mut *replace_with,
            kani::mem::object_whole(vec.as_ptr(), kani_cap > 0)
        ))]
        #[cfg_attr(all(kani, ch10_proofs), kani::loop_invariant(
            vec.len == range_start + kani::index
                && kani::mem::iter_remaining(replace_with) <= kani_init_rem
                && kani::index == kani_init_rem - kani::mem::iter_remaining(replace_with)
                && kani::mem::iter_valid_step(replace_with, &*kani_init_rw)
        ))]
        for idx in range_start..range_end {
            #[cfg(all(kani, ch10_proofs))]
            kani::mem::iter_rebind_provenance(replace_with, &*kani_init_rw);
            let Some(new_item) = replace_with.next() else {
                return false;
            };
            // ignore-tidy-undocumented-unsafe
            unsafe { vec.as_mut_ptr().add(idx).write(new_item) };
            vec.len += 1;
        }
        true
    }

    /// Makes room for inserting more elements before the tail.
    #[cfg_attr(all(kani, ch10_proofs), kani::requires(
        unsafe {
            let v = &*self.vec.as_ptr();
            self.tail_start <= v.capacity()
                && self.tail_len <= v.capacity() - self.tail_start
                && additional <= v.capacity() - (self.tail_start + self.tail_len)
        }
    ))]
    #[cfg_attr(all(kani, ch10_proofs), kani::modifies(
        &mut self.tail_start,
        unsafe {
            let v = &mut *self.vec.as_ptr();
            core::ptr::slice_from_raw_parts_mut(v.as_mut_ptr(), v.capacity())
        }
    ))]
    #[cfg_attr(all(kani, ch10_proofs), kani::ensures(|_| {
        self.tail_start == old(self.tail_start) + additional
    }))]
    unsafe fn move_tail(&mut self, additional: usize) {
        // SAFETY: Pointer is valid.
        let vec = unsafe { self.vec.as_mut() };
        let len = self.tail_start + self.tail_len;
        vec.buf.reserve(len, additional);

        let new_tail_start = self.tail_start + additional;
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let src = vec.as_ptr().add(self.tail_start);
            let dst = vec.as_mut_ptr().add(new_tail_start);
            ptr::copy(src, dst, self.tail_len);
        }
        self.tail_start = new_tail_start;
    }
}

#[cfg(all(kani, ch10_proofs))]
#[unstable(feature = "kani", issue = "none")]
mod verify_splice {
    use core::kani;

    use super::*;

    const MAX_ALLOC: usize = 1usize << 47;

    fn any_zero_vec(max_cap: usize) -> Vec<u8> {
        let cap: usize = kani::any_where(|c: &usize| *c <= max_cap);
        let len: usize = kani::any_where(|l: &usize| *l <= cap);
        let mut v = if cap == 0 {
            Vec::new()
        } else {
            let layout = crate::alloc::Layout::array::<u8>(cap).unwrap();
            let raw = unsafe { crate::alloc::alloc_zeroed(layout) };
            kani::assume(!raw.is_null());
            unsafe { Vec::from_raw_parts(raw, 0, cap) }
        };
        unsafe { v.set_len(len) };
        v
    }

    #[kani::proof_for_contract(Drain::fill)]
    #[kani::solver(kissat)]
    pub fn verify_drain_fill_bytes_contract() {
        let mut v = any_zero_vec(MAX_ALLOC / 2);
        let repl = any_zero_vec(MAX_ALLOC / 2);
        let len = v.len();
        let start: usize = kani::any_where(|a: &usize| *a <= len);
        let end: usize = kani::any_where(|b: &usize| *b >= start && *b <= len);
        let mut drain = v.drain(start..end);
        drain.iter = [].iter();
        let repl_str = unsafe { core::str::from_utf8_unchecked(&repl) };
        let mut bytes = repl_str.bytes();
        unsafe {
            let _ = drain.fill(&mut bytes);
        }
        drop(drain);
    }

    #[kani::proof_for_contract(Drain::fill)]
    #[kani::solver(kissat)]
    pub fn verify_drain_fill_into_iter_contract() {
        let mut v = any_zero_vec(MAX_ALLOC / 2);
        let repl = any_zero_vec(MAX_ALLOC / 2);
        let len = v.len();
        let start: usize = kani::any_where(|a: &usize| *a <= len);
        let end: usize = kani::any_where(|b: &usize| *b >= start && *b <= len);
        let mut drain = v.drain(start..end);
        drain.iter = [].iter();
        let mut iter = repl.into_iter();
        unsafe {
            let _ = drain.fill(&mut iter);
        }
        drop(drain);
    }

    #[kani::proof_for_contract(Drain::move_tail)]
    #[kani::solver(kissat)]
    pub fn verify_drain_move_tail_contract() {
        let mut v = any_zero_vec(MAX_ALLOC / 2);
        let len = v.len();
        let start: usize = kani::any_where(|a: &usize| *a <= len);
        let end: usize = kani::any_where(|b: &usize| *b >= start && *b <= len);
        let additional: usize = kani::any_where(|a: &usize| *a <= v.capacity() - len);
        let mut drain = v.drain(start..end);
        drain.iter = [].iter();
        unsafe {
            drain.move_tail(additional);
        }
        drop(drain);
    }

    #[kani::proof_for_contract(crate::raw_vec::RawVec::reserve)]
    #[kani::solver(kissat)]
    pub fn verify_raw_vec_reserve_noop_contract() {
        let mut v = any_zero_vec(MAX_ALLOC / 2);
        let len = v.len();
        let additional: usize = kani::any_where(|a: &usize| *a <= v.capacity() - len);
        v.buf.reserve(len, additional);
    }

    #[kani::proof_for_contract(<Splice<'_, core::str::Bytes<'_>> as core::ops::Drop>::drop)]
    #[kani::stub_verified(Drain::fill)]
    #[kani::stub_verified(Drain::move_tail)]
    #[kani::stub_verified(crate::raw_vec::RawVec::reserve)]
    #[kani::solver(kissat)]
    pub fn verify_splice_drop_bytes_contract() {
        let mut v = any_zero_vec(MAX_ALLOC / 2);
        let repl = any_zero_vec(MAX_ALLOC / 2);
        let len = v.len();
        let start: usize = kani::any_where(|a: &usize| *a <= len);
        let end: usize = kani::any_where(|b: &usize| *b >= start && *b <= len);
        let removed = end - start;
        let rl = repl.len();
        kani::assume(rl <= removed || rl - removed <= v.capacity() - len);
        let repl_str = unsafe { core::str::from_utf8_unchecked(&repl) };
        let sp = v.splice(start..end, repl_str.bytes());
        drop(sp);
    }
}
