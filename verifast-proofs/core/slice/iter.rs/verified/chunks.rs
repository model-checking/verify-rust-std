// Only the non-phantom fields appear in chunks.rsspec. The window excludes
// the remainder of an exact iterator. Its borrow stays in the caller frame.
use super::*;
use crate::core::marker::PhantomData;
use vf_core_deps::{mem, slice::*};

pub struct ChunksMut<'a, T: 'a> {
    v: *mut [T],
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

impl<'a, T: crate::core::marker::Sized> ChunksMut<'a, T> {

    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a mut [T]
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*&
            vf_core_deps::region(vf_core_deps::data(x.v), x.v.len()) == true &*&
            [_]vf_core_deps::live_alloc('a, vf_core_deps::data(x.v), x.v.len()) &*&
            idx < chunks(x.v.len(), x.chunk_size, false) &*&
            chunk_borrow('a, currentThread, x.v, x.chunk_size, false, idx);
    @*/
    /*@
        ens *self |-> x &*& [q]lifetime_token('a) &*&
            piece('a, currentThread, x.v, x.chunk_size, false, idx, result);
    @*/
    {
        //@ open chunk_borrow::<T>('a, currentThread, x.v, x.chunk_size, false, idx);
        //@ chunk_bounds(x.v.len(), x.chunk_size, idx, false, false);
        //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, chunk_start(x.v.len(), x.chunk_size, idx, false));
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), chunk_start(x.v.len(), x.chunk_size, idx, false), chunk_end(x.v.len(), x.chunk_size, idx, false)-chunk_start(x.v.len(), x.chunk_size, idx, false));
        let view = {
            let start = idx * self.chunk_size;
            unsafe {
                let len = cmp::min(self.v.len().unchecked_sub(start), self.chunk_size);
                from_raw_parts_mut(self.v.as_mut_ptr().add(start), len)
            }
        };
        //@ cells_to_slice('a, currentThread, view);
        //@ close piece::<T>('a, currentThread, x.v, x.chunk_size, false, idx, view);
        view
    }

    unsafe fn len<'b>(&'b self) -> usize
    /*@
        req [?f](*self |-> ?x) &*& 0 < x.chunk_size &*& 0 <= x.v.len() &*& x.v.len() <= usize::MAX &*&
            ref_initialized(self);
    @*/
    /*@
        ens [f](*self |-> x) &*& ref_initialized(self) &*& result == ceil_chunks(x.v.len(), x.chunk_size);
    @*/
    {
        //@ let k = begin_lifetime();
        //@ close ref_initialized_::<std::ChunksMut<'a, T>>(self)();
        //@ borrow(k, ref_initialized_(self));
        //@ full_borrow_into_frac(k, ref_initialized_(self));
        let length = self.size_hint/*@::<'a,T,'b>@*/().0;
        //@ end_lifetime(k);
        //@ borrow_end(k, ref_initialized_(self));
        //@ open ref_initialized_::<std::ChunksMut<'a, T>>(self)();
        length
    }

    unsafe fn next<'b>(&'b mut self) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& window('a, currentThread, x.v);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, false, false, 0, false, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        if self.v.is_empty() {
            //@ close window::<T>('a, currentThread, x.v);
            //@ close step::<T>('a, currentThread, x.v, x.chunk_size, false, false, 0, false, x.v, vf_core_deps::Option::None);
            None
        } else {
            //@ let j = 0;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, false, false);
            //@ let lo = chunk_start(x.v.len(), x.chunk_size, j, false);
            //@ let hi = chunk_end(x.v.len(), x.chunk_size, j, false);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, hi);
            let sz = cmp::min(self.v.len(), self.chunk_size);
            let (head, tail) = unsafe { self.v.split_at_mut(sz) };
            self.v = tail;
            //@ close window::<T>('a, currentThread, x.v);
            //@ assert (*self).v |-> ?remaining;
            //@ partition_step('a, currentThread, x.v, x.chunk_size, false, false, 0, false, remaining, head, lo, hi);
            Some(unsafe { &mut *head })
        }
    }

    unsafe fn next_back<'b>(&'b mut self) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& back_input('a, currentThread, x.v, x.chunk_size, false, false, ?whole);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& [q]lifetime_token('a) &*&
            back_result('a, currentThread, x.v, x.chunk_size, false, false, whole, y.v, result);
    @*/
    {
        //@ open back_input::<T>('a, currentThread, x.v, x.chunk_size, false, false, whole);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        if self.v.is_empty() {
            //@ close window::<T>('a, currentThread, x.v);
            //@ close step::<T>('a, currentThread, x.v, x.chunk_size, false, false, 0, true, x.v, vf_core_deps::Option::None);
            //@ close back_result::<T>('a, currentThread, x.v, x.chunk_size, false, false, whole, x.v, vf_core_deps::Option::None);
            None
        } else {
            //@ let j = chunks(x.v.len(), x.chunk_size, false)-1;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, false, false);
            //@ let lo = chunk_start(x.v.len(), x.chunk_size, j, false);
            //@ let hi = chunk_end(x.v.len(), x.chunk_size, j, false);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, lo);
            let remainder = self.v.len() % self.chunk_size;
            let sz = if remainder != 0 {
                remainder
            } else {
                self.chunk_size
            };
            let len = self.v.len();
            let (head, tail) = unsafe { self.v.split_at_mut_unchecked(len - sz) };
            self.v = head;
            //@ close back_input::<T>('a, currentThread, x.v, x.chunk_size, false, false, whole);
            //@ assert (*self).v |-> ?remaining;
            //@ finish_back('a, currentThread, x.v, x.chunk_size, false, false, whole, remaining, tail, lo, hi);
            Some(unsafe { &mut *tail })
        }
    }

    unsafe fn nth<'b>(&'b mut self, n: usize) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& window('a, currentThread, x.v);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, false, false, n, false, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        //@ partial_index(x.v.len(), x.chunk_size, n);
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            //@ let j = n;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, false, false);
            //@ let lo = chunk_start(x.v.len(), x.chunk_size, j, false);
            //@ let hi = chunk_end(x.v.len(), x.chunk_size, j, false);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, lo);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), lo, x.v.len()-lo);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), lo, hi-lo);
            let (_, rest) = unsafe { self.v.split_at_mut(start) };
            let (chunk, rest) = unsafe { rest.split_at_mut(self.chunk_size.min(rest.len())) };
            self.v = rest;
            //@ close window::<T>('a, currentThread, x.v);
            //@ assert (*self).v |-> ?remaining;
            //@ partition_step('a, currentThread, x.v, x.chunk_size, false, false, n, false, remaining, chunk, lo, hi);
            Some(unsafe { &mut *chunk })
        } else {
            self.v = empty::<T>();
            //@ assert (*self).v |-> ?emptyV;
            //@ finish_empty_step('a, currentThread, x.v, x.chunk_size, false, false, n, false, emptyV);
            None
        }
    }

    unsafe fn nth_back<'b>(&'b mut self, n: usize) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& window('a, currentThread, x.v);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, false, false, n, true, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ let r = precreate_ref(self);
        //@ init_ref_readonly(r, 1/2);
        let len = self.len/*@::<'a,T,'b>@*/();
        //@ end_ref_readonly(r);
        if n < len {
            //@ let j = len-1-n;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, false, false);
            let start = (len - 1 - n) * self.chunk_size;
            let end = match start.checked_add(self.chunk_size) {
                Some(res) => cmp::min(self.v.len(), res),
                None => self.v.len(),
            };
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, end);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, start);
            let (temp, _tail) = unsafe { self.v.split_at_mut(end) };
            let (head, nth_back) = unsafe { temp.split_at_mut(start) };
            self.v = head;
            //@ close window::<T>('a, currentThread, x.v);
            //@ assert (*self).v |-> ?remaining;
            //@ partition_step('a, currentThread, x.v, x.chunk_size, false, false, n, true, remaining, nth_back, start, end);
            Some(unsafe { &mut *nth_back })
        } else {
            self.v = empty::<T>();
            //@ assert (*self).v |-> ?emptyV;
            //@ finish_empty_step('a, currentThread, x.v, x.chunk_size, false, false, n, true, emptyV);
            None
        }
    }

    unsafe fn size_hint<'b>(&'b self) -> (usize, Option<usize>)
    /*@
        req [?f](*self).v |-> ?v &*& [f](*self).chunk_size |-> ?s &*& s > 0 &*& 0 <= v.len() &*&
            v.len() <= usize::MAX;
    @*/
    /*@
        ens [f](*self).v |-> v &*& [f](*self).chunk_size |-> s &*&
            result.1 == vf_core_deps::Option::Some(result.0) &*& result.0 == ceil_chunks(v.len(), s);
    @*/
    {
        //@ chunk_counts(v.len(), s);
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }
}

pub struct RChunksMut<'a, T: 'a> {
    v: *mut [T],
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

impl<'a, T: crate::core::marker::Sized> RChunksMut<'a, T> {

    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a mut [T]
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*&
            vf_core_deps::region(vf_core_deps::data(x.v), x.v.len()) == true &*&
            [_]vf_core_deps::live_alloc('a, vf_core_deps::data(x.v), x.v.len()) &*&
            idx < chunks(x.v.len(), x.chunk_size, false) &*&
            chunk_borrow('a, currentThread, x.v, x.chunk_size, true, idx);
    @*/
    /*@
        ens *self |-> x &*& [q]lifetime_token('a) &*&
            piece('a, currentThread, x.v, x.chunk_size, true, idx, result);
    @*/
    {
        //@ open chunk_borrow::<T>('a, currentThread, x.v, x.chunk_size, true, idx);
        //@ chunk_bounds(x.v.len(), x.chunk_size, idx, true, false);
        //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, chunk_start(x.v.len(), x.chunk_size, idx, true));
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), chunk_start(x.v.len(), x.chunk_size, idx, true), chunk_end(x.v.len(), x.chunk_size, idx, true)-chunk_start(x.v.len(), x.chunk_size, idx, true));
        let view = {
            let end = self.v.len() - idx * self.chunk_size;
            let start = end.saturating_sub(self.chunk_size);
            unsafe { from_raw_parts_mut(self.v.as_mut_ptr().add(start), end - start) }
        };
        //@ cells_to_slice('a, currentThread, view);
        //@ close piece::<T>('a, currentThread, x.v, x.chunk_size, true, idx, view);
        view
    }

    unsafe fn last(self) -> Option<&'a mut [T]>
    /*@
        req window('a, currentThread, self.v) &*& 0 < self.chunk_size &*& [?q]lifetime_token('a);
    @*/
    /*@
        ens [q]lifetime_token('a) &*&
            if self.v.len() == 0 { result == vf_core_deps::Option::None } else { result == vf_core_deps::Option::Some(?y) &*&
            piece('a, currentThread, self.v, self.chunk_size, true, ceil_chunks(self.v.len(), self.chunk_size)-1, y) };
    @*/
    {
        //@ open window::<T>('a, currentThread, self.v);
        //@ let p = vf_core_deps::data(self.v);
        //@ let l = self.v.len();
        //@ let s = self.chunk_size;
        //@ chunk_counts(l, s);
        //@ subregion(p, l, 0, 0);
        if self.v.is_empty() {
            //@ leak full_borrow('a, vf_core_deps::cells(currentThread, p, l));
            None
        } else {
            let rem = self.v.len() % self.chunk_size;
            let end = if rem == 0 { self.chunk_size } else { rem };
            //@ let i = ceil_chunks(l, s)-1;
            //@ chunk_bounds(l, s, i, true, false);
            //@ select_chunk('a, currentThread, p, l, 0, end, false);
            //@ leak full_borrow('a, vf_core_deps::cells(currentThread, p+end, l-end));
            let answer = unsafe { &mut *self.v.get_unchecked_mut(0..end) };
            //@ cells_to_slice('a, currentThread, answer);
            //@ close piece::<T>('a, currentThread, self.v, s, true, i, answer);
            Some(answer)
        }
    }

    unsafe fn len<'b>(&'b self) -> usize
    /*@
        req [?f](*self |-> ?x) &*& 0 < x.chunk_size &*& 0 <= x.v.len() &*& x.v.len() <= usize::MAX &*&
            ref_initialized(self);
    @*/
    /*@
        ens [f](*self |-> x) &*& ref_initialized(self) &*& result == ceil_chunks(x.v.len(), x.chunk_size);
    @*/
    {
        //@ let k = begin_lifetime();
        //@ close ref_initialized_::<std::RChunksMut<'a, T>>(self)();
        //@ borrow(k, ref_initialized_(self));
        //@ full_borrow_into_frac(k, ref_initialized_(self));
        let length = self.size_hint/*@::<'a,T,'b>@*/().0;
        //@ end_lifetime(k);
        //@ borrow_end(k, ref_initialized_(self));
        //@ open ref_initialized_::<std::RChunksMut<'a, T>>(self)();
        length
    }

    unsafe fn next<'b>(&'b mut self) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& window('a, currentThread, x.v);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, true, false, 0, false, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        if self.v.is_empty() {
            //@ close window::<T>('a, currentThread, x.v);
            //@ close step::<T>('a, currentThread, x.v, x.chunk_size, true, false, 0, false, x.v, vf_core_deps::Option::None);
            None
        } else {
            //@ let j = 0;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, true, false);
            //@ let lo = chunk_start(x.v.len(), x.chunk_size, j, true);
            //@ let hi = chunk_end(x.v.len(), x.chunk_size, j, true);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, lo);
            let idx = self.v.len().saturating_sub(self.chunk_size);
            let (rest, chunk) = unsafe { self.v.split_at_mut_unchecked(idx) };
            self.v = rest;
            //@ close window::<T>('a, currentThread, x.v);
            //@ assert (*self).v |-> ?remaining;
            //@ partition_step('a, currentThread, x.v, x.chunk_size, true, false, 0, false, remaining, chunk, lo, hi);
            Some(unsafe { &mut *chunk })
        }
    }

    unsafe fn next_back<'b>(&'b mut self) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& back_input('a, currentThread, x.v, x.chunk_size, true, false, ?whole);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& [q]lifetime_token('a) &*&
            back_result('a, currentThread, x.v, x.chunk_size, true, false, whole, y.v, result);
    @*/
    {
        //@ open back_input::<T>('a, currentThread, x.v, x.chunk_size, true, false, whole);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        if self.v.is_empty() {
            //@ close window::<T>('a, currentThread, x.v);
            //@ close step::<T>('a, currentThread, x.v, x.chunk_size, true, false, 0, true, x.v, vf_core_deps::Option::None);
            //@ close back_result::<T>('a, currentThread, x.v, x.chunk_size, true, false, whole, x.v, vf_core_deps::Option::None);
            None
        } else {
            //@ let j = chunks(x.v.len(), x.chunk_size, false)-1;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, true, false);
            //@ let lo = chunk_start(x.v.len(), x.chunk_size, j, true);
            //@ let hi = chunk_end(x.v.len(), x.chunk_size, j, true);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, hi);
            let remainder = self.v.len() % self.chunk_size;
            let sz = if remainder != 0 {
                remainder
            } else {
                self.chunk_size
            };
            let (head, tail) = unsafe { self.v.split_at_mut_unchecked(sz) };
            self.v = tail;
            //@ close back_input::<T>('a, currentThread, x.v, x.chunk_size, true, false, whole);
            //@ assert (*self).v |-> ?remaining;
            //@ finish_back('a, currentThread, x.v, x.chunk_size, true, false, whole, remaining, head, lo, hi);
            Some(unsafe { &mut *head })
        }
    }

    unsafe fn nth<'b>(&'b mut self, n: usize) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& window('a, currentThread, x.v);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, true, false, n, false, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        //@ partial_index(x.v.len(), x.chunk_size, n);
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            //@ let j = n;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, true, false);
            //@ let lo = chunk_start(x.v.len(), x.chunk_size, j, true);
            //@ let hi = chunk_end(x.v.len(), x.chunk_size, j, true);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, hi);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, lo);
            let end = self.v.len() - end;
            let (rest, _) = unsafe { self.v.split_at_mut(end) };
            let (rest, chunk) = unsafe { rest.split_at_mut(end.saturating_sub(self.chunk_size)) };
            self.v = rest;
            //@ close window::<T>('a, currentThread, x.v);
            //@ assert (*self).v |-> ?remaining;
            //@ subregion(vf_core_deps::data(x.v), x.v.len(), lo, hi-lo);
            //@ partition_step('a, currentThread, x.v, x.chunk_size, true, false, n, false, remaining, chunk, lo, hi);
            Some(unsafe { &mut *chunk })
        } else {
            self.v = empty::<T>();
            //@ assert (*self).v |-> ?emptyV;
            //@ finish_empty_step('a, currentThread, x.v, x.chunk_size, true, false, n, false, emptyV);
            None
        }
    }

    unsafe fn nth_back<'b>(&'b mut self, n: usize) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& window('a, currentThread, x.v);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, true, false, n, true, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ let r = precreate_ref(self);
        //@ init_ref_readonly(r, 1/2);
        let len = self.len/*@::<'a,T,'b>@*/();
        //@ end_ref_readonly(r);
        if n < len {
            //@ let j = len-1-n;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, true, false);
            let offset_from_end = (len - 1 - n) * self.chunk_size;
            let end = self.v.len() - offset_from_end;
            let start = end.saturating_sub(self.chunk_size);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, end);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, start);
            let (tmp, tail) = unsafe { self.v.split_at_mut(end) };
            let (_, nth_back) = unsafe { tmp.split_at_mut(start) };
            self.v = tail;
            //@ close window::<T>('a, currentThread, x.v);
            //@ assert (*self).v |-> ?remaining;
            //@ partition_step('a, currentThread, x.v, x.chunk_size, true, false, n, true, remaining, nth_back, start, end);
            Some(unsafe { &mut *nth_back })
        } else {
            self.v = empty::<T>();
            //@ assert (*self).v |-> ?emptyV;
            //@ finish_empty_step('a, currentThread, x.v, x.chunk_size, true, false, n, true, emptyV);
            None
        }
    }

    unsafe fn size_hint<'b>(&'b self) -> (usize, Option<usize>)
    /*@
        req [?f](*self).v |-> ?v &*& [f](*self).chunk_size |-> ?s &*& s > 0 &*& 0 <= v.len() &*&
            v.len() <= usize::MAX;
    @*/
    /*@
        ens [f](*self).v |-> v &*& [f](*self).chunk_size |-> s &*&
            result.1 == vf_core_deps::Option::Some(result.0) &*& result.0 == ceil_chunks(v.len(), s);
    @*/
    {
        //@ chunk_counts(v.len(), s);
        if self.v.is_empty() {
            (0, Some(0))
        } else {
            let n = self.v.len().div_ceil(self.chunk_size);
            (n, Some(n))
        }
    }
}

pub struct ChunksExactMut<'a, T: 'a> {
    v: *mut [T],
    rem: &'a mut [T],
    chunk_size: usize,
    _marker: PhantomData<&'a mut T>,
}

impl<'a, T: crate::core::marker::Sized> ChunksExactMut<'a, T> {
    // Reassemble the field after a write through the captured slot.
    //@ pred vf_slot<'a, T>(s: *std::ChunksExactMut<'a, T>, v: *[T]) = (*s).v |-> v;

    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a mut [T]
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*&
            vf_core_deps::region(vf_core_deps::data(x.v), x.v.len()) == true &*&
            [_]vf_core_deps::live_alloc('a, vf_core_deps::data(x.v), x.v.len()) &*&
            idx < chunks(x.v.len(), x.chunk_size, true) &*&
            chunk_borrow('a, currentThread, x.v, x.chunk_size, false, idx);
    @*/
    /*@
        ens *self |-> x &*& [q]lifetime_token('a) &*&
            piece('a, currentThread, x.v, x.chunk_size, false, idx, result);
    @*/
    {
        //@ open chunk_borrow::<T>('a, currentThread, x.v, x.chunk_size, false, idx);
        //@ chunk_bounds(x.v.len(), x.chunk_size, idx, false, true);
        //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, chunk_start(x.v.len(), x.chunk_size, idx, false));
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), chunk_start(x.v.len(), x.chunk_size, idx, false), chunk_end(x.v.len(), x.chunk_size, idx, false)-chunk_start(x.v.len(), x.chunk_size, idx, false));
        let view = {
            let start = idx * self.chunk_size;
            unsafe { from_raw_parts_mut(self.v.as_mut_ptr().add(start), self.chunk_size) }
        };
        //@ cells_to_slice('a, currentThread, view);
        //@ close piece::<T>('a, currentThread, x.v, x.chunk_size, false, idx, view);
        view
    }

    unsafe fn len<'b>(&'b self) -> usize
    /*@
        req [?f](*self |-> ?x) &*& 0 < x.chunk_size &*& 0 <= x.v.len() &*& x.v.len() <= usize::MAX &*&
            ref_initialized(self);
    @*/
    /*@
        ens [f](*self |-> x) &*& ref_initialized(self) &*& result == x.v.len()/x.chunk_size;
    @*/
    {
        //@ let k = begin_lifetime();
        //@ close ref_initialized_::<std::ChunksExactMut<'a, T>>(self)();
        //@ borrow(k, ref_initialized_(self));
        //@ full_borrow_into_frac(k, ref_initialized_(self));
        let length = self.size_hint/*@::<'a,T,'b>@*/().0;
        //@ end_lifetime(k);
        //@ borrow_end(k, ref_initialized_(self));
        //@ open ref_initialized_::<std::ChunksExactMut<'a, T>>(self)();
        length
    }

    unsafe fn new(slice: &'a mut [T], chunk_size: usize) -> Self
    /*@
        req 0 < chunk_size &*& vf_core_deps::region(vf_core_deps::data(slice), slice.len()) == true &*&
            [?q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(currentThread, slice));
    @*/
    /*@
        ens [q]lifetime_token('a) &*& result.chunk_size == chunk_size &*&
            result.rem.len() == slice.len()%chunk_size &*&
            vf_core_deps::data(result.rem) == vf_core_deps::data(slice)+(slice.len()-slice.len()%chunk_size) &*&
            full_borrow('a, <[T]>.full_borrow_content(currentThread, result.rem)) &*&
            result.v.len() == slice.len()-slice.len()%chunk_size &*& result.v.len()%chunk_size == 0 &*&
            vf_core_deps::data(result.v) == vf_core_deps::data(slice)+0 &*& window('a, currentThread, result.v);
    @*/
    {
        //@ slice_to_cells('a, currentThread, slice);
        //@ chunk_counts(slice.len(), chunk_size);
        //@ mul_mono_l(0, slice.len()/chunk_size, chunk_size);
        //@ div_rem_nonneg_unique(slice.len()-slice.len()%chunk_size, chunk_size, slice.len()/chunk_size, 0);
        let rem = slice.len() % chunk_size;
        let fst_len = slice.len() - rem;
        let (fst, snd) = unsafe { slice.split_at_mut_unchecked(fst_len) };
        //@ split_cells('a, currentThread, vf_core_deps::data(slice), slice.len(), fst_len);
        //@ live_subregion('a, vf_core_deps::data(slice), slice.len(), 0, fst_len);
        //@ subregion(vf_core_deps::data(slice), slice.len(), fst_len, slice.len()-fst_len);
        //@ cells_to_slice('a, currentThread, snd);
        //@ close window::<T>('a, currentThread, fst);
        Self {
            v: fst,
            rem: snd,
            chunk_size,
            _marker: PhantomData,
        }
    }

    unsafe fn next<'b>(&'b mut self) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& x.v.len()%x.chunk_size == 0 &*&
            window('a, currentThread, x.v) &*& pointer_within_limits(&(*self).v) == true;
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& y.rem == x.rem &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, false, true, 0, false, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        let pair = unsafe { &mut *self.v }.split_at_mut_checked(self.chunk_size);
        let v = &mut self.v;
        match pair {
            Some(parts) => {
                let (chunk, rest) = parts;
                *v = rest;
                //@ close vf_slot::<'a, T>(self, rest);
                //@ open vf_slot::<'a, T>(self, rest);
                //@ close window::<T>('a, currentThread, x.v);
                //@ partition_step('a, currentThread, x.v, x.chunk_size, false, true, 0, false, rest, chunk, 0, x.chunk_size);
                Some(chunk)
            }
            None => {
                //@ div_rem_nonneg_unique(x.v.len(), x.chunk_size, 0, x.v.len());
                //@ close window::<T>('a, currentThread, x.v);
                //@ close step::<T>('a, currentThread, x.v, x.chunk_size, false, true, 0, false, x.v, vf_core_deps::Option::None);
                None
            }
        }
    }

    unsafe fn next_back<'b>(&'b mut self) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& x.v.len()%x.chunk_size == 0 &*&
            back_input('a, currentThread, x.v, x.chunk_size, false, true, ?whole);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& y.rem == x.rem &*& [q]lifetime_token('a) &*&
            back_result('a, currentThread, x.v, x.chunk_size, false, true, whole, y.v, result);
    @*/
    {
        //@ open back_input::<T>('a, currentThread, x.v, x.chunk_size, false, true, whole);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        if self.v.len() < self.chunk_size {
            //@ div_rem_nonneg_unique(x.v.len(), x.chunk_size, 0, x.v.len());
            //@ close window::<T>('a, currentThread, x.v);
            //@ close step::<T>('a, currentThread, x.v, x.chunk_size, false, true, 0, true, x.v, vf_core_deps::Option::None);
            //@ close back_result::<T>('a, currentThread, x.v, x.chunk_size, false, true, whole, x.v, vf_core_deps::Option::None);
            None
        } else {
            //@ let j = chunks(x.v.len(), x.chunk_size, true)-1;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, false, true);
            //@ let lo = chunk_start(x.v.len(), x.chunk_size, j, false);
            //@ let hi = chunk_end(x.v.len(), x.chunk_size, j, false);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, lo);
            let (head, tail) = unsafe { self.v.split_at_mut(self.v.len() - self.chunk_size) };
            self.v = head;
            //@ close back_input::<T>('a, currentThread, x.v, x.chunk_size, false, true, whole);
            //@ assert (*self).v |-> ?remaining;
            //@ finish_back('a, currentThread, x.v, x.chunk_size, false, true, whole, remaining, tail, lo, hi);
            Some(unsafe { &mut *tail })
        }
    }

    unsafe fn nth<'b>(&'b mut self, n: usize) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& x.v.len()%x.chunk_size == 0 &*&
            window('a, currentThread, x.v) &*& pointer_within_limits(&(*self).v) == true;
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& y.rem == x.rem &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, false, true, n, false, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        //@ partial_index(x.v.len(), x.chunk_size, n);
        //@ mul_mono_l(0, x.v.len()/x.chunk_size, x.chunk_size);
        if let Some(start) = n.checked_mul(self.chunk_size)
            && start < self.v.len()
        {
            //@ let j = n;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, false, true);
            //@ let lo = chunk_start(x.v.len(), x.chunk_size, j, false);
            //@ let hi = chunk_end(x.v.len(), x.chunk_size, j, false);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, lo);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), lo, x.v.len()-lo);
            self.v = unsafe { self.v.split_at_mut(start).1 };
            //@ split_cells('a, currentThread, vf_core_deps::data(x.v), x.v.len(), lo);
            //@ leak full_borrow('a, vf_core_deps::cells(currentThread, vf_core_deps::data(x.v), lo));
            //@ assert (*self).v |-> ?tail;
            //@ close window::<T>('a, currentThread, tail);
            //@ div_rem_nonneg_unique(tail.len(), x.chunk_size, x.v.len()/x.chunk_size-n, 0);
            //@ subregion(vf_core_deps::data(x.v), x.v.len(), lo, hi-lo);
            //@ subregion(vf_core_deps::data(tail), tail.len(), 0, 0);
            let answer = self.next/*@::<'a,T,'b>@*/();
            //@ assert *self |-> ?next;
            //@ open step::<T>('a, currentThread, tail, x.chunk_size, false, true, 0, false, next.v, answer);
            //@ assert answer == vf_core_deps::Option::Some(?returned);
            //@ open piece::<T>('a, currentThread, tail, x.chunk_size, false, 0, returned);
            //@ close piece::<T>('a, currentThread, x.v, x.chunk_size, false, n, returned);
            //@ close step::<T>('a, currentThread, x.v, x.chunk_size, false, true, n, false, next.v, answer);
            answer
        } else {
            self.v = empty::<T>();
            //@ assert (*self).v |-> ?emptyV;
            //@ finish_empty_step('a, currentThread, x.v, x.chunk_size, false, true, n, false, emptyV);
            None
        }
    }

    unsafe fn nth_back<'b>(&'b mut self, n: usize) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& x.v.len()%x.chunk_size == 0 &*&
            window('a, currentThread, x.v) &*& pointer_within_limits(&(*self).v) == true;
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& y.rem == x.rem &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, false, true, n, true, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ let r = precreate_ref(self);
        //@ init_ref_readonly(r, 1/2);
        let len = self.len/*@::<'a,T,'b>@*/();
        //@ end_ref_readonly(r);
        if n < len {
            //@ let j = len-1-n;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, false, true);
            let start = (len - 1 - n) * self.chunk_size;
            let end = start + self.chunk_size;
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, end);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, start);
            let (temp, _tail) =
                unsafe { mem::replace(&mut self.v, empty::<T>()).split_at_mut(end) };
            let (head, nth_back) = unsafe { temp.split_at_mut(start) };
            //@ assert (*self).v |-> ?emptied;
            //@ close vf_slot::<'a, T>(self, emptied);
            //@ open vf_slot::<'a, T>(self, emptied);
            self.v = head;
            //@ close window::<T>('a, currentThread, x.v);
            //@ assert (*self).v |-> ?remaining;
            //@ partition_step('a, currentThread, x.v, x.chunk_size, false, true, n, true, remaining, nth_back, start, end);
            Some(unsafe { &mut *nth_back })
        } else {
            self.v = empty::<T>();
            //@ assert (*self).v |-> ?emptyV;
            //@ finish_empty_step('a, currentThread, x.v, x.chunk_size, false, true, n, true, emptyV);
            None
        }
    }

    unsafe fn size_hint<'b>(&'b self) -> (usize, Option<usize>)
    /*@
        req [?f](*self).v |-> ?v &*& [f](*self).chunk_size |-> ?s &*& s > 0 &*& 0 <= v.len() &*&
            v.len() <= usize::MAX;
    @*/
    /*@
        ens [f](*self).v |-> v &*& [f](*self).chunk_size |-> s &*&
            result.1 == vf_core_deps::Option::Some(result.0) &*& result.0 == v.len()/s;
    @*/
    {
        //@ chunk_counts(v.len(), s);
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }
}

pub struct RChunksExactMut<'a, T: 'a> {
    v: *mut [T],
    rem: &'a mut [T],
    chunk_size: usize,
}

impl<'a, T: crate::core::marker::Sized> RChunksExactMut<'a, T> {

    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a mut [T]
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*&
            vf_core_deps::region(vf_core_deps::data(x.v), x.v.len()) == true &*&
            [_]vf_core_deps::live_alloc('a, vf_core_deps::data(x.v), x.v.len()) &*&
            idx < chunks(x.v.len(), x.chunk_size, true) &*&
            chunk_borrow('a, currentThread, x.v, x.chunk_size, true, idx);
    @*/
    /*@
        ens *self |-> x &*& [q]lifetime_token('a) &*&
            piece('a, currentThread, x.v, x.chunk_size, true, idx, result);
    @*/
    {
        //@ open chunk_borrow::<T>('a, currentThread, x.v, x.chunk_size, true, idx);
        //@ chunk_bounds(x.v.len(), x.chunk_size, idx, true, true);
        //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, chunk_start(x.v.len(), x.chunk_size, idx, true));
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), chunk_start(x.v.len(), x.chunk_size, idx, true), chunk_end(x.v.len(), x.chunk_size, idx, true)-chunk_start(x.v.len(), x.chunk_size, idx, true));
        let view = {
            let end = self.v.len() - idx * self.chunk_size;
            let start = end - self.chunk_size;
            unsafe { from_raw_parts_mut(self.v.as_mut_ptr().add(start), self.chunk_size) }
        };
        //@ cells_to_slice('a, currentThread, view);
        //@ close piece::<T>('a, currentThread, x.v, x.chunk_size, true, idx, view);
        view
    }

    unsafe fn len<'b>(&'b self) -> usize
    /*@
        req [?f](*self |-> ?x) &*& 0 < x.chunk_size &*& 0 <= x.v.len() &*& x.v.len() <= usize::MAX &*&
            ref_initialized(self);
    @*/
    /*@
        ens [f](*self |-> x) &*& ref_initialized(self) &*& result == x.v.len()/x.chunk_size;
    @*/
    {
        //@ let k = begin_lifetime();
        //@ close ref_initialized_::<std::RChunksExactMut<'a, T>>(self)();
        //@ borrow(k, ref_initialized_(self));
        //@ full_borrow_into_frac(k, ref_initialized_(self));
        let length = self.size_hint/*@::<'a,T,'b>@*/().0;
        //@ end_lifetime(k);
        //@ borrow_end(k, ref_initialized_(self));
        //@ open ref_initialized_::<std::RChunksExactMut<'a, T>>(self)();
        length
    }

    unsafe fn new(slice: &'a mut [T], chunk_size: usize) -> Self
    /*@
        req 0 < chunk_size &*& vf_core_deps::region(vf_core_deps::data(slice), slice.len()) == true &*&
            [?q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(currentThread, slice));
    @*/
    /*@
        ens [q]lifetime_token('a) &*& result.chunk_size == chunk_size &*&
            result.rem.len() == slice.len()%chunk_size &*&
            vf_core_deps::data(result.rem) == vf_core_deps::data(slice)+0 &*&
            full_borrow('a, <[T]>.full_borrow_content(currentThread, result.rem)) &*&
            result.v.len() == slice.len()-slice.len()%chunk_size &*& result.v.len()%chunk_size == 0 &*&
            vf_core_deps::data(result.v) == vf_core_deps::data(slice)+slice.len()%chunk_size &*&
            window('a, currentThread, result.v);
    @*/
    {
        //@ slice_to_cells('a, currentThread, slice);
        //@ chunk_counts(slice.len(), chunk_size);
        //@ mul_mono_l(0, slice.len()/chunk_size, chunk_size);
        //@ div_rem_nonneg_unique(slice.len()-slice.len()%chunk_size, chunk_size, slice.len()/chunk_size, 0);
        let rem = slice.len() % chunk_size;
        let (fst, snd) = unsafe { slice.split_at_mut_unchecked(rem) };
        //@ split_cells('a, currentThread, vf_core_deps::data(slice), slice.len(), rem);
        //@ subregion(vf_core_deps::data(slice), slice.len(), 0, rem);
        //@ live_subregion('a, vf_core_deps::data(slice), slice.len(), rem, slice.len()-rem);
        //@ cells_to_slice('a, currentThread, fst);
        //@ close window::<T>('a, currentThread, snd);
        Self {
            v: snd,
            rem: fst,
            chunk_size,
        }
    }

    unsafe fn next<'b>(&'b mut self) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& x.v.len()%x.chunk_size == 0 &*&
            window('a, currentThread, x.v);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& y.rem == x.rem &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, true, true, 0, false, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        if self.v.len() < self.chunk_size {
            //@ div_rem_nonneg_unique(x.v.len(), x.chunk_size, 0, x.v.len());
            //@ close window::<T>('a, currentThread, x.v);
            //@ close step::<T>('a, currentThread, x.v, x.chunk_size, true, true, 0, false, x.v, vf_core_deps::Option::None);
            None
        } else {
            //@ let j = 0;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, true, true);
            //@ let lo = chunk_start(x.v.len(), x.chunk_size, j, true);
            //@ let hi = chunk_end(x.v.len(), x.chunk_size, j, true);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, lo);
            let len = self.v.len();
            let (head, tail) = unsafe { self.v.split_at_mut(len - self.chunk_size) };
            self.v = head;
            //@ close window::<T>('a, currentThread, x.v);
            //@ assert (*self).v |-> ?remaining;
            //@ partition_step('a, currentThread, x.v, x.chunk_size, true, true, 0, false, remaining, tail, lo, hi);
            Some(unsafe { &mut *tail })
        }
    }

    unsafe fn next_back<'b>(&'b mut self) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& x.v.len()%x.chunk_size == 0 &*&
            back_input('a, currentThread, x.v, x.chunk_size, true, true, ?whole);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& y.rem == x.rem &*& [q]lifetime_token('a) &*&
            back_result('a, currentThread, x.v, x.chunk_size, true, true, whole, y.v, result);
    @*/
    {
        //@ open back_input::<T>('a, currentThread, x.v, x.chunk_size, true, true, whole);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        if self.v.len() < self.chunk_size {
            //@ div_rem_nonneg_unique(x.v.len(), x.chunk_size, 0, x.v.len());
            //@ close window::<T>('a, currentThread, x.v);
            //@ close step::<T>('a, currentThread, x.v, x.chunk_size, true, true, 0, true, x.v, vf_core_deps::Option::None);
            //@ close back_result::<T>('a, currentThread, x.v, x.chunk_size, true, true, whole, x.v, vf_core_deps::Option::None);
            None
        } else {
            //@ let j = chunks(x.v.len(), x.chunk_size, true)-1;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, true, true);
            //@ let lo = chunk_start(x.v.len(), x.chunk_size, j, true);
            //@ let hi = chunk_end(x.v.len(), x.chunk_size, j, true);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, hi);
            let (head, tail) = unsafe { self.v.split_at_mut(self.chunk_size) };
            self.v = tail;
            //@ close back_input::<T>('a, currentThread, x.v, x.chunk_size, true, true, whole);
            //@ assert (*self).v |-> ?remaining;
            //@ finish_back('a, currentThread, x.v, x.chunk_size, true, true, whole, remaining, head, lo, hi);
            Some(unsafe { &mut *head })
        }
    }

    unsafe fn nth<'b>(&'b mut self, n: usize) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& x.v.len()%x.chunk_size == 0 &*&
            window('a, currentThread, x.v);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& y.rem == x.rem &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, true, true, n, false, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ subregion(vf_core_deps::data(x.v), x.v.len(), 0, 0);
        //@ partial_index(x.v.len(), x.chunk_size, n);
        //@ mul_mono_l(0, x.v.len()/x.chunk_size, x.chunk_size);
        if let Some(end) = n.checked_mul(self.chunk_size)
            && end < self.v.len()
        {
            //@ let j = n;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, true, true);
            //@ let lo = chunk_start(x.v.len(), x.chunk_size, j, true);
            //@ let hi = chunk_end(x.v.len(), x.chunk_size, j, true);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, hi);
            let idx = self.v.len() - end;
            let (fst, _) = unsafe { self.v.split_at_mut(idx) };
            self.v = fst;
            //@ split_cells('a, currentThread, vf_core_deps::data(x.v), x.v.len(), hi);
            //@ leak full_borrow('a, vf_core_deps::cells(currentThread, vf_core_deps::data(x.v)+hi, x.v.len()-hi));
            //@ assert (*self).v |-> ?tail;
            //@ close window::<T>('a, currentThread, tail);
            //@ div_rem_nonneg_unique(tail.len(), x.chunk_size, x.v.len()/x.chunk_size-n, 0);
            //@ subregion(vf_core_deps::data(x.v), x.v.len(), lo, hi-lo);
            //@ subregion(vf_core_deps::data(tail), tail.len(), 0, 0);
            let answer = self.next/*@::<'a,T,'b>@*/();
            //@ assert *self |-> ?next;
            //@ open step::<T>('a, currentThread, tail, x.chunk_size, true, true, 0, false, next.v, answer);
            //@ assert answer == vf_core_deps::Option::Some(?returned);
            //@ open piece::<T>('a, currentThread, tail, x.chunk_size, true, 0, returned);
            //@ close piece::<T>('a, currentThread, x.v, x.chunk_size, true, n, returned);
            //@ close step::<T>('a, currentThread, x.v, x.chunk_size, true, true, n, false, next.v, answer);
            answer
        } else {
            self.v = empty::<T>();
            //@ assert (*self).v |-> ?emptyV;
            //@ finish_empty_step('a, currentThread, x.v, x.chunk_size, true, true, n, false, emptyV);
            None
        }
    }

    unsafe fn nth_back<'b>(&'b mut self, n: usize) -> Option<&'a mut [T]>
    /*@
        req *self |-> ?x &*& 0 < x.chunk_size &*& [?q]lifetime_token('a) &*& x.v.len()%x.chunk_size == 0 &*&
            window('a, currentThread, x.v);
    @*/
    /*@
        ens *self |-> ?y &*& y.chunk_size == x.chunk_size &*& y.rem == x.rem &*& [q]lifetime_token('a) &*&
            step('a, currentThread, x.v, x.chunk_size, true, true, n, true, y.v, result);
    @*/
    {
        //@ open window::<T>('a, currentThread, x.v);
        //@ chunk_counts(x.v.len(), x.chunk_size);
        //@ let r = precreate_ref(self);
        //@ init_ref_readonly(r, 1/2);
        let len = self.len/*@::<'a,T,'b>@*/();
        //@ end_ref_readonly(r);
        if n < len {
            //@ let j = len-1-n;
            //@ chunk_bounds(x.v.len(), x.chunk_size, j, true, true);
            let offset = (len - n) * self.chunk_size;
            let start = self.v.len() - offset;
            let end = start + self.chunk_size;
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, end);
            //@ live_subregion('a, vf_core_deps::data(x.v), x.v.len(), 0, start);
            let (tmp, tail) = unsafe { self.v.split_at_mut(end) };
            let (_, nth_back) = unsafe { tmp.split_at_mut(start) };
            self.v = tail;
            //@ close window::<T>('a, currentThread, x.v);
            //@ assert (*self).v |-> ?remaining;
            //@ partition_step('a, currentThread, x.v, x.chunk_size, true, true, n, true, remaining, nth_back, start, end);
            Some(unsafe { &mut *nth_back })
        } else {
            self.v = empty::<T>();
            //@ assert (*self).v |-> ?emptyV;
            //@ finish_empty_step('a, currentThread, x.v, x.chunk_size, true, true, n, true, emptyV);
            None
        }
    }

    unsafe fn size_hint<'b>(&'b self) -> (usize, Option<usize>)
    /*@
        req [?f](*self).v |-> ?v &*& [f](*self).chunk_size |-> ?s &*& s > 0 &*& 0 <= v.len() &*&
            v.len() <= usize::MAX;
    @*/
    /*@
        ens [f](*self).v |-> v &*& [f](*self).chunk_size |-> s &*&
            result.1 == vf_core_deps::Option::Some(result.0) &*& result.0 == v.len()/s;
    @*/
    {
        //@ chunk_counts(v.len(), s);
        let n = self.v.len() / self.chunk_size;
        (n, Some(n))
    }
}
