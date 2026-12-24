// Contract entry points for both iterator! expansions. The static Rust type of
// the shared view is distinct from the lifetime of the permission returned.
// A nonzero span selects the inner ens, which also returns the lifetime
// token. The default ens handles zero bytes without a token for the offset.
use super::*;
use crate::core::marker::PhantomData;
use crate::core::mem::{self, SizedTypeProperties};
use vf_core_deps::num::NonZero;
use vf_core_deps::{
    ptr::{NonNull, without_provenance, without_provenance_mut},
    slice::*,
};

pub struct Iter<'a, T: 'a> {
    ptr: NonNull<T>,
    end_or_len: *const T,
    _marker: PhantomData<&'a T>,
}

impl<'a, T: crate::core::marker::Sized> Iter<'a, T> {

    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a T
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [_]vf_core_deps::live_alloc('a, a.pointer, m) &*&
            [?q]lifetime_token('a) &*& type_interp::<T>() &*& idx < m &*&
            [_](<T>.share('a, currentThread, a.pointer+idx));
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*& b == a &*& z == e &*&
            cursor(a.pointer, e, m) &*& type_interp::<T>() &*& ref_origin(result) == ref_origin(a.pointer+idx) &*&
            [_](<T>.share('a, currentThread, result));
    @*/
    {
        //@ open cursor(a.pointer, e, m);
        //@ live_subregion('a, a.pointer, m, 0, idx);
        //@ close cursor(a.pointer, e, m);
        //@ let x = precreate_ref(a.pointer+idx);
        //@ init_ref_share('a, currentThread, x);
        //@ open_frac_borrow('a, ref_initialized_(x), q/2);
        //@ open [?ff]ref_initialized_::<T>(x)();
        let output = unsafe { &*self.ptr.as_ptr().add(idx) };
        //@ close [ff]ref_initialized_::<T>(x)();
        //@ close_frac_borrow(ff, ref_initialized_(x));
        output
    }

    unsafe fn advance_back_by<'b>(&'b mut self, n: usize) -> Result<(), NonZero<usize>>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [?q]lifetime_token('a) &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            [_]array_share('a, currentThread, a.pointer, m);
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*&
            cursor(b.pointer, z, ?r) &*& r == (if n < m { m-n } else { 0 }) &*& b.pointer == a.pointer &*&
            [_]array_share('a, currentThread, b.pointer, r) &*&
            if n <= m { result == vf_core_deps::Result::Ok(?u) } else { result == vf_core_deps::Result::Err(vf_core_deps::num::NonZero::<usize> { value: n-m }) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::share_live_alloc('a, currentThread, a.pointer, m);
        //@ subregion(a.pointer, m, 0, 0);
        let advance = cmp::min(
            {
                {
                    #![allow(unused_unsafe)]
                    if T::IS_ZST {
                        let len = self.end_or_len.addr();
                        len
                    } else {
                        let end =
                            unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                        { unsafe { end.offset_from_unsigned(self.ptr) } }
                    }
                }
            },
            n,
        );
        //@ live_subregion('a, a.pointer, m, m-advance, advance);
        unsafe {
            self.pre_dec_end/*@::<'a,T,'b>@*/(advance)
        };
        //@ let u = advance;
        //@ slice_shared('a, currentThread, a.pointer, m, 0, m-u);
        NonZero::new(n - advance).map_or(Ok(()), Err)
    }

    unsafe fn advance_by<'b>(&'b mut self, n: usize) -> Result<(), NonZero<usize>>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [?q]lifetime_token('a) &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            [_]array_share('a, currentThread, a.pointer, m);
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*&
            cursor(b.pointer, z, ?r) &*& r == (if n < m { m-n } else { 0 }) &*& b.pointer == a.pointer+(m-r) &*&
            [_]array_share('a, currentThread, b.pointer, r) &*&
            if n <= m { result == vf_core_deps::Result::Ok(?u) } else { result == vf_core_deps::Result::Err(vf_core_deps::num::NonZero::<usize> { value: n-m }) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::share_live_alloc('a, currentThread, a.pointer, m);
        //@ subregion(a.pointer, m, 0, 0);
        let advance = cmp::min(
            {
                {
                    #![allow(unused_unsafe)]
                    if T::IS_ZST {
                        let len = self.end_or_len.addr();
                        len
                    } else {
                        let end =
                            unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                        { unsafe { end.offset_from_unsigned(self.ptr) } }
                    }
                }
            },
            n,
        );
        //@ live_subregion('a, a.pointer, m, 0, advance);
        unsafe {
            self.post_inc_start/*@::<'a,T,'b>@*/(advance)
        };
        //@ let u = advance;
        //@ slice_shared('a, currentThread, a.pointer, m, u, m-u);
        NonZero::new(n - advance).map_or(Ok(()), Err)
    }

    unsafe fn as_slice<'b>(&'b self) -> &'a [T]
    /*@
        req [?f](*self).ptr |-> ?a &*& [f](*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*&
            [?q]lifetime_token('a) &*& [_]array_share('a, currentThread, a.pointer, n) &*&
            [?r]lifetime_token('b) &*& [_]frac_borrow('b, ref_initialized_(self));
    @*/
    /*@
        ens [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*&
            [q]lifetime_token('a) &*& [r]lifetime_token('b) &*& vf_core_deps::data(result) == a.pointer &*&
            result.len() == n &*& [_](<[T]>.share('a, currentThread, result));
    @*/
    {
        self.make_slice/*@::<'a,T,'b>@*/()
    }

    unsafe fn count(self) -> usize
    /*@
        req cursor(self.ptr.pointer, self.end_or_len, ?n) &*&
            if n * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, self.ptr.pointer, n) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*& result == n
            } else { true };
    @*/
    /*@
        ens result == n;
    @*/
    {
        //@ inspect(self.ptr.pointer, self.end_or_len, n);
        //@ open cursor(self.ptr.pointer, self.end_or_len, n);
        {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    { unsafe { end.offset_from_unsigned(self.ptr) } }
                }
            }
        }
    }

    unsafe fn is_empty(&self) -> bool
    /*@
        req [?f](*self).ptr |-> ?a &*& [f](*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*&
            pointer_within_limits(&(*self).ptr) == true &*&
            if n * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, a.pointer, n) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*&
                    [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*&
                    result == (n == 0)
            } else { true };
    @*/
    /*@
        ens [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*&
            result == (n == 0);
    @*/
    {
        //@ inspect(a.pointer, e, n);
        {
            #![allow(unused_unsafe)]
            if T::IS_ZST {
                let len = self.end_or_len.addr();
                len == 0
            } else {
                let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                //@ let p1 = precreate_ref(&(*self).ptr);
                //@ init_ref_readonly(p1, 1/2);
                //@ subregion(a.pointer, n, 0, 0);
                //@ subregion(a.pointer, n, n, 0);
                //@ vf_core_deps::compare_ptr(a, vf_core_deps::ptr::NonNull::<T> { pointer: e });
                let empty = self.ptr == end;
                //@ end_ref_readonly(p1);
                empty
            }
        }
    }

    unsafe fn len(&self) -> usize
    /*@
        req [?f](*self).ptr |-> ?a &*& [f](*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*&
            if n * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, a.pointer, n) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*&
                    [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*& result == n
            } else { true };
    @*/
    /*@
        ens [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*& result == n;
    @*/
    {
        //@ inspect(a.pointer, e, n);
        {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    { unsafe { end.offset_from_unsigned(self.ptr) } }
                }
            }
        }
    }

    unsafe fn make_slice<'b>(&'b self) -> &'a [T]
    /*@
        req [?f](*self).ptr |-> ?a &*& [f](*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*&
            [?q]lifetime_token('a) &*& [_]array_share('a, currentThread, a.pointer, n);
    @*/
    /*@
        ens [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*&
            [q]lifetime_token('a) &*& vf_core_deps::data(result) == a.pointer &*& result.len() == n &*&
            [_](<[T]>.share('a, currentThread, result));
    @*/
    {
        let view = {
            //@ inspect(a.pointer, e, n);
            //@ vf_core_deps::share_live_alloc('a, currentThread, a.pointer, n);
            unsafe {
                from_raw_parts(self.ptr.as_ptr(), {
                    {
                        #![allow(unused_unsafe)]
                        if T::IS_ZST {
                            let len = self.end_or_len.addr();
                            len
                        } else {
                            let end =
                                unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                            { unsafe { end.offset_from_unsigned(self.ptr) } }
                        }
                    }
                })
            }
        };
        //@ assert [?g]array_share('a, currentThread, a.pointer, n);
        //@ close [g]slice_share::<T>()('a, currentThread, view);
        view
    }

    unsafe fn new(slice: &'a [T]) -> Self
    /*@
        req [?q]lifetime_token('a) &*& [_](<[T]>.share('a, currentThread, slice)) &*&
            vf_core_deps::region(vf_core_deps::data(slice), slice.len()) == true;
    @*/
    /*@
        ens [q]lifetime_token('a) &*& [_]array_share('a, currentThread, vf_core_deps::data(slice), slice.len()) &*&
            [_]vf_core_deps::live_alloc('a, vf_core_deps::data(slice), slice.len()) &*&
            result.ptr.pointer == vf_core_deps::data(slice) &*&
            cursor(result.ptr.pointer, result.end_or_len, slice.len());
    @*/
    {
        let view = {
            let len = slice.len();
            let ptr: NonNull<T> = NonNull::from_ref(slice).cast();
            //@ open [_]slice_share::<T>()('a, currentThread, slice);
            //@ vf_core_deps::share_live_alloc('a, currentThread, vf_core_deps::data(slice), slice.len());
            unsafe {
                let end_or_len = if T::IS_ZST {
                    without_provenance(len)
                } else {
                    ptr.as_ptr().add(len)
                };
                Self {
                    ptr,
                    end_or_len,
                    _marker: PhantomData,
                }
            }
        };
        //@ close cursor(view.ptr.pointer, view.end_or_len, slice.len());
        view
    }

    unsafe fn next(&mut self) -> Option<&'a T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*& type_interp::<T>() &*&
            [?q]lifetime_token('a) &*& [_]array_share('a, currentThread, a.pointer, m);
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& type_interp::<T>() &*& [q]lifetime_token('a) &*&
            if m == 0 { b.pointer == a.pointer &*& z == e &*& cursor(a.pointer, e, m) &*&
            [_]array_share('a, currentThread, a.pointer, m) &*&
            result == vf_core_deps::Option::None } else { b.pointer == a.pointer+1 &*& cursor(b.pointer, z, m-1) &*&
            [_]array_share('a, currentThread, b.pointer, m-1) &*& result == vf_core_deps::Option::Some(?out) &*&
            ref_origin(out) == ref_origin(a.pointer) &*& [_](<T>.share('a, currentThread, out)) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::share_live_alloc('a, currentThread, a.pointer, m);
        let ptr = self.ptr;
        let end_or_len = self.end_or_len;
        unsafe {
            if T::IS_ZST {
                let len = end_or_len.addr();
                if len == 0 {
                    return None;
                }
                self.end_or_len = without_provenance_mut(len.unchecked_sub(1));
            } else {
                //@ subregion(a.pointer, m, 0, 0);
                //@ subregion(a.pointer, m, m, 0);
                //@ vf_core_deps::compare_ptr(a, vf_core_deps::ptr::NonNull::<T> { pointer: e });
                if ptr == crate::intrinsics::transmute::<*const T, NonNull<T>>(end_or_len) {
                    return None;
                }
                //@ live_subregion('a, a.pointer, m, 0, 1);
                self.ptr = ptr.add(1);
            }
            //@ open cursor(a.pointer, e, m);
            //@ subregion(a.pointer, m, 0, 1);
            //@ subregion(a.pointer, m, 1, m-1);
            //@ assert (*self).ptr |-> ?newPtr;
            //@ assert (*self).end_or_len |-> ?newEnd;
            //@ close cursor(newPtr.pointer, newEnd, m-1);
            //@ open [_]array_share('a, currentThread, a.pointer, m);
            //@ let fresh = precreate_ref(a.pointer);
            //@ init_ref_share('a, currentThread, fresh);
            //@ open_frac_borrow('a, ref_initialized_(fresh), q/2);
            //@ open [?ff]ref_initialized_::<T>(fresh)();
            let answer = Some({ ptr }.as_ref());
            //@ close [ff]ref_initialized_::<T>(fresh)();
            //@ close_frac_borrow(ff, ref_initialized_(fresh));
            answer
        }
    }

    unsafe fn next_back<'b>(&'b mut self) -> Option<&'a T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*& type_interp::<T>() &*&
            [?q]lifetime_token('a) &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            [_]array_share('a, currentThread, a.pointer, m) &*& pointer_within_limits(&(*self).ptr) == true;
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& type_interp::<T>() &*& [q]lifetime_token('a) &*&
            if m <= 0 { b.pointer == a.pointer &*& cursor(b.pointer, z, 0) &*&
            [_]array_share('a, currentThread, b.pointer, 0) &*&
            result == vf_core_deps::Option::None } else { b.pointer == a.pointer &*& cursor(b.pointer, z, m-1) &*&
            [_]array_share('a, currentThread, b.pointer, m-1) &*& result == vf_core_deps::Option::Some(?out) &*&
            ref_origin(out) == ref_origin(a.pointer+(m-1)) &*& [_](<T>.share('a, currentThread, out)) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::share_live_alloc('a, currentThread, a.pointer, m);
        //@ let slot = &(*self).end_or_len;
        //@ subregion(a.pointer, m, 0, 0);
        //@ subregion(a.pointer, m, m, 0);
        unsafe {
            if {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len == 0
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    //@ let r = precreate_ref(&(*self).ptr);
                    //@ init_ref_readonly(r, 1/2);
                    //@ vf_core_deps::compare_ptr(a, vf_core_deps::ptr::NonNull::<T> { pointer: e });
                    let empty = self.ptr == end;
                    //@ end_ref_readonly(r);
                    empty
                }
            } {
                None
            } else {
                //@ slice_shared('a, currentThread, a.pointer, m, 0, m-1);
                //@ slice_shared('a, currentThread, a.pointer, m, (m-1), 1);
                //@ open [_]array_share('a, currentThread, a.pointer+(m-1), 1);
                //@ let fresh = precreate_ref(a.pointer+(m-1));
                //@ init_ref_share('a, currentThread, fresh);
                //@ open_frac_borrow('a, ref_initialized_(fresh), q/2);
                //@ open [?ff]ref_initialized_::<T>(fresh)();
                let answer = Some(self.next_back_unchecked/*@::<'a,T,'b>@*/());
                //@ close [ff]ref_initialized_::<T>(fresh)();
                //@ close_frac_borrow(ff, ref_initialized_(fresh));
                answer
            }
        }
    }

    unsafe fn next_back_unchecked<'b>(&'b mut self) -> &'a T
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [_]vf_core_deps::live_alloc('a, a.pointer, m) &*&
            [?q]lifetime_token('a) &*& 0 < m &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            [_](<T>.share('a, currentThread, a.pointer+(m-1))) &*& ref_precreated_token(a.pointer+(m-1), ?r) &*&
            [?g]ref_initialized(r) &*& [_](<T>.share('a, currentThread, r));
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*&
            b.pointer == a.pointer &*& cursor(a.pointer, z, m-1) &*& result == r &*&
            [_](<T>.share('a, currentThread, result)) &*& [g]ref_initialized(result);
    @*/
    {
        //@ open cursor(a.pointer, e, m);
        //@ live_subregion('a, a.pointer, m, m-1, 1);
        //@ close cursor(a.pointer, e, m);
        unsafe {
            self.pre_dec_end/*@::<'a,T,'b>@*/(1).as_ref()
        }
    }

    unsafe fn nth<'b>(&'b mut self, n: usize) -> Option<&'a T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*& type_interp::<T>() &*&
            [?q]lifetime_token('a) &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            [_]array_share('a, currentThread, a.pointer, m);
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& type_interp::<T>() &*& [q]lifetime_token('a) &*&
            if m <= n { b.pointer == a.pointer+m &*& cursor(b.pointer, z, 0) &*&
            [_]array_share('a, currentThread, b.pointer, 0) &*&
            result == vf_core_deps::Option::None } else { b.pointer == a.pointer+(n+1) &*&
            cursor(b.pointer, z, m-n-1) &*& [_]array_share('a, currentThread, b.pointer, m-n-1) &*&
            result == vf_core_deps::Option::Some(?out) &*& ref_origin(out) == ref_origin(a.pointer+n) &*&
            [_](<T>.share('a, currentThread, out)) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::share_live_alloc('a, currentThread, a.pointer, m);
        //@ let slot = &(*self).end_or_len;
        //@ subregion(a.pointer, m, 0, 0);
        //@ subregion(a.pointer, m, m, 0);
        if n >= {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    { unsafe { end.offset_from_unsigned(self.ptr) } }
                }
            }
        } {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    //@ vf_core_deps::open_length(slot, m);
                    let len = unsafe { &mut *(&raw mut self.end_or_len).cast::<usize>() };
                    *len = 0;
                    //@ vf_core_deps::close_length(slot);
                } else {
                    //@ vf_core_deps::open_end(slot, e);
                    let end = unsafe { &mut *(&raw mut self.end_or_len).cast::<NonNull<T>>() };
                    self.ptr = *end;
                    //@ vf_core_deps::close_end(slot);
                }
            };
            //@ open cursor(a.pointer, e, m);
            //@ assert (*self).ptr |-> ?after;
            //@ assert (*self).end_or_len |-> ?last;
            //@ close cursor(after.pointer, last, 0);
            //@ slice_shared('a, currentThread, a.pointer, m, m, 0);
            return None;
        }
        unsafe {
            //@ live_subregion('a, a.pointer, m, 0, n);
            self.post_inc_start/*@::<'a,T,'b>@*/(n);
            //@ live_subregion('a, a.pointer, m, n, 1);
            //@ slice_shared('a, currentThread, a.pointer, m, (n+1), m-n-1);
            //@ slice_shared('a, currentThread, a.pointer, m, n, 1);
            //@ open [_]array_share('a, currentThread, a.pointer+n, 1);
            //@ let fresh = precreate_ref(a.pointer+n);
            //@ init_ref_share('a, currentThread, fresh);
            //@ open_frac_borrow('a, ref_initialized_(fresh), q/2);
            //@ open [?ff]ref_initialized_::<T>(fresh)();
            let answer = Some(self.post_inc_start/*@::<'a,T,'b>@*/(1).as_ref());
            //@ close [ff]ref_initialized_::<T>(fresh)();
            //@ close_frac_borrow(ff, ref_initialized_(fresh));
            answer
        }
    }

    unsafe fn nth_back<'b>(&'b mut self, n: usize) -> Option<&'a T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*& type_interp::<T>() &*&
            [?q]lifetime_token('a) &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            [_]array_share('a, currentThread, a.pointer, m);
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& type_interp::<T>() &*& [q]lifetime_token('a) &*&
            if m <= n { b.pointer == a.pointer &*& cursor(b.pointer, z, 0) &*&
            [_]array_share('a, currentThread, b.pointer, 0) &*&
            result == vf_core_deps::Option::None } else { b.pointer == a.pointer &*& cursor(b.pointer, z, m-n-1) &*&
            [_]array_share('a, currentThread, b.pointer, m-n-1) &*& result == vf_core_deps::Option::Some(?out) &*&
            ref_origin(out) == ref_origin(a.pointer+(m-n-1)) &*& [_](<T>.share('a, currentThread, out)) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::share_live_alloc('a, currentThread, a.pointer, m);
        //@ let slot = &(*self).end_or_len;
        //@ subregion(a.pointer, m, 0, 0);
        //@ subregion(a.pointer, m, m, 0);
        if n >= {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    { unsafe { end.offset_from_unsigned(self.ptr) } }
                }
            }
        } {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    //@ vf_core_deps::open_length(slot, m);
                    let len = unsafe { &mut *(&raw mut self.end_or_len).cast::<usize>() };
                    *len = 0;
                    //@ vf_core_deps::close_length(slot);
                } else {
                    //@ vf_core_deps::open_end(slot, e);
                    let end = unsafe { &mut *(&raw mut self.end_or_len).cast::<NonNull<T>>() };
                    *end = self.ptr;
                    //@ vf_core_deps::close_end(slot);
                }
            };
            //@ open cursor(a.pointer, e, m);
            //@ assert (*self).ptr |-> ?after;
            //@ assert (*self).end_or_len |-> ?last;
            //@ close cursor(after.pointer, last, 0);
            //@ slice_shared('a, currentThread, a.pointer, m, 0, 0);
            return None;
        }
        unsafe {
            //@ live_subregion('a, a.pointer, m, m-n, n);
            self.pre_dec_end/*@::<'a,T,'b>@*/(n);
            //@ live_subregion('a, a.pointer, m, 0, m-n);
            //@ slice_shared('a, currentThread, a.pointer, m, 0, m-n-1);
            //@ slice_shared('a, currentThread, a.pointer, m, (m-n-1), 1);
            //@ open [_]array_share('a, currentThread, a.pointer+(m-n-1), 1);
            //@ let fresh = precreate_ref(a.pointer+(m-n-1));
            //@ init_ref_share('a, currentThread, fresh);
            //@ open_frac_borrow('a, ref_initialized_(fresh), q/2);
            //@ open [?ff]ref_initialized_::<T>(fresh)();
            let answer = Some(self.next_back_unchecked/*@::<'a,T,'b>@*/());
            //@ close [ff]ref_initialized_::<T>(fresh)();
            //@ close_frac_borrow(ff, ref_initialized_(fresh));
            answer
        }
    }

    unsafe fn post_inc_start<'b>(&'b mut self, offset: usize) -> NonNull<T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*& offset <= n &*&
            pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            if offset * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, a.pointer, offset) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*&
                    (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& b.pointer == a.pointer + offset &*&
                    cursor(b.pointer, z, n-offset) &*& result.pointer == a.pointer
            } else { true };
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& b.pointer == a.pointer + offset &*&
            cursor(b.pointer, z, n-offset) &*& result.pointer == a.pointer;
    @*/
    {
        //@ open cursor(a.pointer, e, n);
        //@ let slot = &(*self).end_or_len;
        //@ subregion(a.pointer, n, 0, offset);
        //@ subregion(a.pointer, n, offset, n-offset);
        //@ subregion(a.pointer, n, 0, n-offset);
        //@ subregion(a.pointer, n, n-offset, offset);
        //@ subregion(a.pointer, n, n-offset, 0);
        //@ subregion(a.pointer, n, n, 0);
        let old = self.ptr;
        unsafe {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    //@ assert std::mem::size_of::<T>() == 0;
                    //@ assert a.pointer+offset == a.pointer;
                    //@ vf_core_deps::open_length(slot, n);
                    let len = unsafe { &mut *(&raw mut self.end_or_len).cast::<usize>() };
                    *len = crate::intrinsics::unchecked_sub(*len, offset);
                    //@ vf_core_deps::close_length(slot);
                } else {
                    //@ vf_core_deps::open_end(slot, e);
                    let _end = unsafe { &mut *(&raw mut self.end_or_len).cast::<NonNull<T>>() };
                    self.ptr = self.ptr.add(offset);
                    //@ vf_core_deps::close_end(slot);
                }
            };
        }
        //@ assert (*self).ptr |-> ?newPtr;
        //@ assert (*self).end_or_len |-> ?newEnd;
        //@ close cursor(newPtr.pointer, newEnd, n-offset);
        old
    }

    unsafe fn pre_dec_end<'b>(&'b mut self, offset: usize) -> NonNull<T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*& offset <= n &*&
            pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            if offset * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, a.pointer+(n-offset), offset) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*&
                    (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& b.pointer == a.pointer &*&
                    cursor(b.pointer, z, n-offset) &*& result.pointer == a.pointer + (n-offset)
            } else { true };
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& b.pointer == a.pointer &*&
            cursor(b.pointer, z, n-offset) &*& result.pointer == a.pointer + (n-offset);
    @*/
    {
        //@ open cursor(a.pointer, e, n);
        //@ let slot = &(*self).end_or_len;
        //@ subregion(a.pointer, n, 0, offset);
        //@ subregion(a.pointer, n, offset, n-offset);
        //@ subregion(a.pointer, n, 0, n-offset);
        //@ subregion(a.pointer, n, n-offset, offset);
        //@ subregion(a.pointer, n, n-offset, 0);
        //@ subregion(a.pointer, n, n, 0);
        let answer = {
            #![allow(unused_unsafe)]
            if T::IS_ZST {
                //@ assert std::mem::size_of::<T>() == 0;
                //@ assert a.pointer+offset == a.pointer;
                //@ vf_core_deps::open_length(slot, n);
                let len = unsafe { &mut *(&raw mut self.end_or_len).cast::<usize>() };
                unsafe {
                    *len = crate::intrinsics::unchecked_sub(*len, offset);
                    //@ vf_core_deps::close_length(slot);
                    self.ptr
                }
            } else {
                //@ vf_core_deps::open_end(slot, e);
                let end = unsafe { &mut *(&raw mut self.end_or_len).cast::<NonNull<T>>() };
                unsafe {
                    *end = end.sub(offset);
                    let saved = *end;
                    //@ vf_core_deps::close_end(slot);
                    saved
                }
            }
        };
        //@ assert (*self).ptr |-> ?newPtr;
        //@ assert (*self).end_or_len |-> ?newEnd;
        //@ close cursor(newPtr.pointer, newEnd, n-offset);
        answer
    }

    unsafe fn size_hint(&self) -> (usize, Option<usize>)
    /*@
        req [?f](*self).ptr |-> ?a &*& [f](*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*&
            if n * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, a.pointer, n) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*&
                    [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*&
                    result.0 == n &*& result.1 == vf_core_deps::Option::Some(n)
            } else { true };
    @*/
    /*@
        ens [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*& result.0 == n &*&
            result.1 == vf_core_deps::Option::Some(n);
    @*/
    {
        //@ inspect(a.pointer, e, n);
        let exact = {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    { unsafe { end.offset_from_unsigned(self.ptr) } }
                }
            }
        };
        (exact, Some(exact))
    }
}

pub struct IterMut<'a, T: 'a> {
    ptr: NonNull<T>,
    end_or_len: *mut T,
    _marker: PhantomData<&'a mut T>,
}

impl<'a, T: crate::core::marker::Sized> IterMut<'a, T> {

    unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a mut T
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [_]vf_core_deps::live_alloc('a, a.pointer, m) &*&
            [?q]lifetime_token('a) &*& idx < m &*&
            full_borrow('a, <T>.full_borrow_content(currentThread, a.pointer+idx));
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*& b == a &*& z == e &*&
            cursor(a.pointer, e, m) &*& result == a.pointer+idx &*&
            full_borrow('a, <T>.full_borrow_content(currentThread, result));
    @*/
    {
        //@ open cursor(a.pointer, e, m);
        //@ live_subregion('a, a.pointer, m, 0, idx);
        //@ close cursor(a.pointer, e, m);
        unsafe { &mut *self.ptr.as_ptr().add(idx) }
    }

    unsafe fn advance_back_by<'b>(&'b mut self, n: usize) -> Result<(), NonZero<usize>>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [?q]lifetime_token('a) &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            full_borrow('a, vf_core_deps::cells(currentThread, a.pointer, m));
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*&
            cursor(b.pointer, z, ?r) &*& r == (if n < m { m-n } else { 0 }) &*& b.pointer == a.pointer &*&
            full_borrow('a, vf_core_deps::cells(currentThread, b.pointer, r)) &*&
            if n <= m { result == vf_core_deps::Result::Ok(?u) } else { result == vf_core_deps::Result::Err(vf_core_deps::num::NonZero::<usize> { value: n-m }) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::borrow_live_alloc('a, currentThread, a.pointer, m);
        //@ subregion(a.pointer, m, 0, 0);
        let advance = cmp::min(
            {
                {
                    #![allow(unused_unsafe)]
                    if T::IS_ZST {
                        let len = self.end_or_len.addr();
                        len
                    } else {
                        let end =
                            unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                        { unsafe { end.offset_from_unsigned(self.ptr) } }
                    }
                }
            },
            n,
        );
        //@ live_subregion('a, a.pointer, m, m-advance, advance);
        unsafe {
            self.pre_dec_end/*@::<'a,T,'b>@*/(advance)
        };
        //@ let u = advance;
        //@ split_cells('a, currentThread, a.pointer, m, m-u);
        //@ leak full_borrow('a, vf_core_deps::cells(currentThread, a.pointer+(m-u), u));
        NonZero::new(n - advance).map_or(Ok(()), Err)
    }

    unsafe fn advance_by<'b>(&'b mut self, n: usize) -> Result<(), NonZero<usize>>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [?q]lifetime_token('a) &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            full_borrow('a, vf_core_deps::cells(currentThread, a.pointer, m));
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*&
            cursor(b.pointer, z, ?r) &*& r == (if n < m { m-n } else { 0 }) &*& b.pointer == a.pointer+(m-r) &*&
            full_borrow('a, vf_core_deps::cells(currentThread, b.pointer, r)) &*&
            if n <= m { result == vf_core_deps::Result::Ok(?u) } else { result == vf_core_deps::Result::Err(vf_core_deps::num::NonZero::<usize> { value: n-m }) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::borrow_live_alloc('a, currentThread, a.pointer, m);
        //@ subregion(a.pointer, m, 0, 0);
        let advance = cmp::min(
            {
                {
                    #![allow(unused_unsafe)]
                    if T::IS_ZST {
                        let len = self.end_or_len.addr();
                        len
                    } else {
                        let end =
                            unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                        { unsafe { end.offset_from_unsigned(self.ptr) } }
                    }
                }
            },
            n,
        );
        //@ live_subregion('a, a.pointer, m, 0, advance);
        unsafe {
            self.post_inc_start/*@::<'a,T,'b>@*/(advance)
        };
        //@ let u = advance;
        //@ split_cells('a, currentThread, a.pointer, m, u);
        //@ leak full_borrow('a, vf_core_deps::cells(currentThread, a.pointer+0, u));
        NonZero::new(n - advance).map_or(Ok(()), Err)
    }

    unsafe fn as_mut_slice<'b>(&'b mut self) -> &'b mut [T]
    /*@
        req [?f](*self).ptr |-> ?a &*& [f](*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*&
            [?qa]lifetime_token('a) &*& [?q]lifetime_token('b) &*& lifetime_inclusion('b, 'a) == true &*&
            full_borrow('a, vf_core_deps::cells(currentThread, a.pointer, n));
    @*/
    /*@
        ens [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*&
            [qa]lifetime_token('a) &*& [q]lifetime_token('b) &*&
            end_reborrow_token('b, 'a, vf_core_deps::cells(currentThread, a.pointer, n)) &*&
            vf_core_deps::data(result) == a.pointer &*& result.len() == n &*&
            full_borrow('b, <[T]>.full_borrow_content(currentThread, result));
    @*/
    {
        let view = {
            //@ inspect(a.pointer, e, n);
            //@ vf_core_deps::borrow_live_alloc('a, currentThread, a.pointer, n);
            //@ reborrow('b, 'a, vf_core_deps::cells(currentThread, a.pointer, n));
            unsafe {
                from_raw_parts_mut(self.ptr.as_ptr(), {
                    {
                        #![allow(unused_unsafe)]
                        if T::IS_ZST {
                            let len = self.end_or_len.addr();
                            len
                        } else {
                            let end =
                                unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                            { unsafe { end.offset_from_unsigned(self.ptr) } }
                        }
                    }
                })
            }
        };
        //@ cells_to_slice('b, currentThread, view);
        view
    }

    // The signature names the backing lifetime. Callers get a share only
    // for the lifetime of their borrow of the cursor.
    unsafe fn make_slice<'b>(&'b self) -> &'a [T]
    /*@
        req [?f](*self).ptr |-> ?a &*& [f](*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*&
            [_]vf_core_deps::live_alloc('a, a.pointer, n) &*&
            [?qa]lifetime_token('a) &*& [?q]lifetime_token('b) &*& [_]array_share('b, currentThread, a.pointer, n) &*&
            lifetime_inclusion('b, 'a) == true;
    @*/
    /*@
        ens [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*&
            [qa]lifetime_token('a) &*& [q]lifetime_token('b) &*&
            vf_core_deps::data(result) == a.pointer &*& result.len() == n &*&
            [_](<[T]>.share('b, currentThread, result));
    @*/
    {
        let view = {
            //@ inspect(a.pointer, e, n);
            unsafe {
                from_raw_parts(self.ptr.as_ptr(), {
                    {
                        #![allow(unused_unsafe)]
                        if T::IS_ZST {
                            let len = self.end_or_len.addr();
                            len
                        } else {
                            let end =
                                unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                            { unsafe { end.offset_from_unsigned(self.ptr) } }
                        }
                    }
                })
            }
        };
        //@ assert [?g]array_share('b, currentThread, a.pointer, n);
        //@ close [g]slice_share::<T>()('b, currentThread, view);
        view
    }

    unsafe fn as_slice<'b>(&'b self) -> &'b [T]
    /*@
        req [?f](*self).ptr |-> ?a &*& [f](*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*&
            [?qa]lifetime_token('a) &*& [?q]lifetime_token('b) &*& lifetime_inclusion('b, 'a) == true &*&
            type_interp::<T>() &*&
            full_borrow('a, vf_core_deps::cells(currentThread, a.pointer, n)) &*&
            [_]frac_borrow('b, ref_initialized_(self));
    @*/
    /*@
        ens [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*&
            [qa]lifetime_token('a) &*& [q]lifetime_token('b) &*& type_interp::<T>() &*&
            end_reborrow_token('b, 'a, vf_core_deps::cells(currentThread, a.pointer, n)) &*&
            vf_core_deps::data(result) == a.pointer &*& result.len() == n &*&
            [_](<[T]>.share('b, currentThread, result));
    @*/
    {
        //@ open cursor(a.pointer, e, n);
        //@ vf_core_deps::borrow_live_alloc('a, currentThread, a.pointer, n);
        //@ close cursor(a.pointer, e, n);
        //@ reborrow('b, 'a, vf_core_deps::cells(currentThread, a.pointer, n));
        //@ share_cells('b, currentThread, a.pointer, n);
        self.make_slice/*@::<'a,T,'b>@*/()
    }

    unsafe fn count(self) -> usize
    /*@
        req cursor(self.ptr.pointer, self.end_or_len, ?n) &*&
            if n * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, self.ptr.pointer, n) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*& result == n
            } else { true };
    @*/
    /*@
        ens result == n;
    @*/
    {
        //@ inspect(self.ptr.pointer, self.end_or_len, n);
        //@ open cursor(self.ptr.pointer, self.end_or_len, n);
        {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    { unsafe { end.offset_from_unsigned(self.ptr) } }
                }
            }
        }
    }

    unsafe fn into_slice(self) -> &'a mut [T]
    /*@
        req cursor(self.ptr.pointer, self.end_or_len, ?n) &*& [?q]lifetime_token('a) &*&
            full_borrow('a, vf_core_deps::cells(currentThread, self.ptr.pointer, n));
    @*/
    /*@
        ens [q]lifetime_token('a) &*& vf_core_deps::data(result) == self.ptr.pointer &*& result.len() == n &*&
            full_borrow('a, <[T]>.full_borrow_content(currentThread, result));
    @*/
    {
        let view = {
            //@ inspect(self.ptr.pointer, self.end_or_len, n);
            //@ vf_core_deps::borrow_live_alloc('a, currentThread, self.ptr.pointer, n);
            //@ open cursor(self.ptr.pointer, self.end_or_len, n);
            unsafe {
                from_raw_parts_mut(self.ptr.as_ptr(), {
                    {
                        #![allow(unused_unsafe)]
                        if T::IS_ZST {
                            let len = self.end_or_len.addr();
                            len
                        } else {
                            let end =
                                unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                            { unsafe { end.offset_from_unsigned(self.ptr) } }
                        }
                    }
                })
            }
        };
        //@ cells_to_slice('a, currentThread, view);
        view
    }

    unsafe fn is_empty(&self) -> bool
    /*@
        req [?f](*self).ptr |-> ?a &*& [f](*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*&
            pointer_within_limits(&(*self).ptr) == true &*&
            if n * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, a.pointer, n) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*&
                    [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*&
                    result == (n == 0)
            } else { true };
    @*/
    /*@
        ens [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*&
            result == (n == 0);
    @*/
    {
        //@ inspect(a.pointer, e, n);
        {
            #![allow(unused_unsafe)]
            if T::IS_ZST {
                let len = self.end_or_len.addr();
                len == 0
            } else {
                let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                //@ let p1 = precreate_ref(&(*self).ptr);
                //@ init_ref_readonly(p1, 1/2);
                //@ subregion(a.pointer, n, 0, 0);
                //@ subregion(a.pointer, n, n, 0);
                //@ vf_core_deps::compare_ptr(a, vf_core_deps::ptr::NonNull::<T> { pointer: e });
                let empty = self.ptr == end;
                //@ end_ref_readonly(p1);
                empty
            }
        }
    }

    unsafe fn len(&self) -> usize
    /*@
        req [?f](*self).ptr |-> ?a &*& [f](*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*&
            if n * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, a.pointer, n) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*&
                    [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*& result == n
            } else { true };
    @*/
    /*@
        ens [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*& result == n;
    @*/
    {
        //@ inspect(a.pointer, e, n);
        {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    { unsafe { end.offset_from_unsigned(self.ptr) } }
                }
            }
        }
    }

    unsafe fn new(slice: &'a mut [T]) -> Self
    /*@
        req [?q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(currentThread, slice)) &*&
            vf_core_deps::region(vf_core_deps::data(slice), slice.len()) == true;
    @*/
    /*@
        ens [q]lifetime_token('a) &*&
            full_borrow('a, vf_core_deps::cells(currentThread, vf_core_deps::data(slice), slice.len())) &*&
            [_]vf_core_deps::live_alloc('a, vf_core_deps::data(slice), slice.len()) &*&
            result.ptr.pointer == vf_core_deps::data(slice) &*&
            cursor(result.ptr.pointer, result.end_or_len, slice.len());
    @*/
    {
        let view = {
            let len = slice.len();
            let ptr: NonNull<T> = NonNull::from_mut(slice).cast();
            //@ slice_to_cells('a, currentThread, slice);
            unsafe {
                let end_or_len = if T::IS_ZST {
                    without_provenance_mut(len)
                } else {
                    ptr.as_ptr().add(len)
                };
                Self {
                    ptr,
                    end_or_len,
                    _marker: PhantomData,
                }
            }
        };
        //@ close cursor(view.ptr.pointer, view.end_or_len, slice.len());
        view
    }

    unsafe fn next(&mut self) -> Option<&'a mut T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [?q]lifetime_token('a) &*& full_borrow('a, vf_core_deps::cells(currentThread, a.pointer, m));
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*&
            if m == 0 { b.pointer == a.pointer &*& z == e &*& cursor(a.pointer, e, m) &*&
            full_borrow('a, vf_core_deps::cells(currentThread, a.pointer, m)) &*&
            result == vf_core_deps::Option::None } else { b.pointer == a.pointer+1 &*& cursor(b.pointer, z, m-1) &*&
            full_borrow('a, vf_core_deps::cells(currentThread, b.pointer, m-1)) &*&
            result == vf_core_deps::Option::Some(a.pointer) &*&
            full_borrow('a, <T>.full_borrow_content(currentThread, a.pointer)) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::borrow_live_alloc('a, currentThread, a.pointer, m);
        let ptr = self.ptr;
        let end_or_len = self.end_or_len;
        unsafe {
            if T::IS_ZST {
                let len = end_or_len.addr();
                if len == 0 {
                    return None;
                }
                self.end_or_len = without_provenance_mut(len.unchecked_sub(1));
            } else {
                //@ subregion(a.pointer, m, 0, 0);
                //@ subregion(a.pointer, m, m, 0);
                //@ vf_core_deps::compare_ptr(a, vf_core_deps::ptr::NonNull::<T> { pointer: e });
                if ptr == crate::intrinsics::transmute::<*mut T, NonNull<T>>(end_or_len) {
                    return None;
                }
                //@ live_subregion('a, a.pointer, m, 0, 1);
                self.ptr = ptr.add(1);
            }
            //@ open cursor(a.pointer, e, m);
            //@ subregion(a.pointer, m, 0, 1);
            //@ subregion(a.pointer, m, 1, m-1);
            //@ assert (*self).ptr |-> ?newPtr;
            //@ assert newPtr.pointer == a.pointer+1;
            //@ assert (*self).end_or_len |-> ?newEnd;
            //@ close cursor(newPtr.pointer, newEnd, m-1);
            //@ split_cells('a, currentThread, a.pointer, m, 1);
            //@ one_cell('a, currentThread, a.pointer);
            Some({ ptr }.as_mut())
        }
    }

    unsafe fn next_back<'b>(&'b mut self) -> Option<&'a mut T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [?q]lifetime_token('a) &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            full_borrow('a, vf_core_deps::cells(currentThread, a.pointer, m)) &*&
            pointer_within_limits(&(*self).ptr) == true;
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*&
            if m <= 0 { b.pointer == a.pointer &*& cursor(b.pointer, z, 0) &*&
            full_borrow('a, vf_core_deps::cells(currentThread, b.pointer, 0)) &*&
            result == vf_core_deps::Option::None } else { b.pointer == a.pointer &*& cursor(b.pointer, z, m-1) &*&
            full_borrow('a, vf_core_deps::cells(currentThread, b.pointer, m-1)) &*&
            result == vf_core_deps::Option::Some(a.pointer+(m-1)) &*&
            full_borrow('a, <T>.full_borrow_content(currentThread, a.pointer+(m-1))) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::borrow_live_alloc('a, currentThread, a.pointer, m);
        //@ let slot = &(*self).end_or_len;
        //@ subregion(a.pointer, m, 0, 0);
        //@ subregion(a.pointer, m, m, 0);
        unsafe {
            if {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len == 0
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    //@ let r = precreate_ref(&(*self).ptr);
                    //@ init_ref_readonly(r, 1/2);
                    //@ vf_core_deps::compare_ptr(a, vf_core_deps::ptr::NonNull::<T> { pointer: e });
                    let empty = self.ptr == end;
                    //@ end_ref_readonly(r);
                    empty
                }
            } {
                None
            } else {
                //@ split_cells('a, currentThread, a.pointer, m, (m-1));
                //@ split_cells('a, currentThread, a.pointer+(m-1), m-(m-1), 1);
                //@ one_cell('a, currentThread, a.pointer+(m-1));
                //@ leak full_borrow('a, vf_core_deps::cells(currentThread, a.pointer+((m-1)+1), 0));
                Some(self.next_back_unchecked/*@::<'a,T,'b>@*/())
            }
        }
    }

    unsafe fn next_back_unchecked<'b>(&'b mut self) -> &'a mut T
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [_]vf_core_deps::live_alloc('a, a.pointer, m) &*&
            [?q]lifetime_token('a) &*& 0 < m &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            full_borrow('a, <T>.full_borrow_content(currentThread, a.pointer+(m-1)));
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*&
            b.pointer == a.pointer &*& cursor(a.pointer, z, m-1) &*& result == a.pointer+(m-1) &*&
            full_borrow('a, <T>.full_borrow_content(currentThread, result));
    @*/
    {
        //@ open cursor(a.pointer, e, m);
        //@ live_subregion('a, a.pointer, m, m-1, 1);
        //@ close cursor(a.pointer, e, m);
        unsafe {
            self.pre_dec_end/*@::<'a,T,'b>@*/(1).as_mut()
        }
    }

    unsafe fn nth<'b>(&'b mut self, n: usize) -> Option<&'a mut T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [?q]lifetime_token('a) &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            full_borrow('a, vf_core_deps::cells(currentThread, a.pointer, m));
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*&
            if m <= n { b.pointer == a.pointer+m &*& cursor(b.pointer, z, 0) &*&
            full_borrow('a, vf_core_deps::cells(currentThread, b.pointer, 0)) &*&
            result == vf_core_deps::Option::None } else { b.pointer == a.pointer+(n+1) &*&
            cursor(b.pointer, z, m-n-1) &*&
            full_borrow('a, vf_core_deps::cells(currentThread, b.pointer, m-n-1)) &*&
            result == vf_core_deps::Option::Some(a.pointer+n) &*&
            full_borrow('a, <T>.full_borrow_content(currentThread, a.pointer+n)) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::borrow_live_alloc('a, currentThread, a.pointer, m);
        //@ let slot = &(*self).end_or_len;
        //@ subregion(a.pointer, m, 0, 0);
        //@ subregion(a.pointer, m, m, 0);
        if n >= {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    { unsafe { end.offset_from_unsigned(self.ptr) } }
                }
            }
        } {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    //@ vf_core_deps::open_length(slot, m);
                    let len = unsafe { &mut *(&raw mut self.end_or_len).cast::<usize>() };
                    *len = 0;
                    //@ vf_core_deps::close_length(slot);
                } else {
                    //@ vf_core_deps::open_end(slot, e);
                    let end = unsafe { &mut *(&raw mut self.end_or_len).cast::<NonNull<T>>() };
                    self.ptr = *end;
                    //@ vf_core_deps::close_end(slot);
                }
            };
            //@ open cursor(a.pointer, e, m);
            //@ assert (*self).ptr |-> ?after;
            //@ assert (*self).end_or_len |-> ?last;
            //@ close cursor(after.pointer, last, 0);
            //@ split_cells('a, currentThread, a.pointer, m, m);
            //@ leak full_borrow('a, vf_core_deps::cells(currentThread, a.pointer, m));
            return None;
        }
        unsafe {
            //@ live_subregion('a, a.pointer, m, 0, n);
            self.post_inc_start/*@::<'a,T,'b>@*/(n);
            //@ live_subregion('a, a.pointer, m, n, 1);
            //@ split_cells('a, currentThread, a.pointer, m, n);
            //@ split_cells('a, currentThread, a.pointer+n, m-n, 1);
            //@ one_cell('a, currentThread, a.pointer+n);
            //@ leak full_borrow('a, vf_core_deps::cells(currentThread, a.pointer, n));
            Some(self.post_inc_start/*@::<'a,T,'b>@*/(1).as_mut())
        }
    }

    unsafe fn nth_back<'b>(&'b mut self, n: usize) -> Option<&'a mut T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?m) &*&
            [?q]lifetime_token('a) &*& pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            full_borrow('a, vf_core_deps::cells(currentThread, a.pointer, m));
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& [q]lifetime_token('a) &*&
            if m <= n { b.pointer == a.pointer &*& cursor(b.pointer, z, 0) &*&
            full_borrow('a, vf_core_deps::cells(currentThread, b.pointer, 0)) &*&
            result == vf_core_deps::Option::None } else { b.pointer == a.pointer &*& cursor(b.pointer, z, m-n-1) &*&
            full_borrow('a, vf_core_deps::cells(currentThread, b.pointer, m-n-1)) &*&
            result == vf_core_deps::Option::Some(a.pointer+(m-n-1)) &*&
            full_borrow('a, <T>.full_borrow_content(currentThread, a.pointer+(m-n-1))) };
    @*/
    {
        //@ inspect(a.pointer, e, m);
        //@ vf_core_deps::borrow_live_alloc('a, currentThread, a.pointer, m);
        //@ let slot = &(*self).end_or_len;
        //@ subregion(a.pointer, m, 0, 0);
        //@ subregion(a.pointer, m, m, 0);
        if n >= {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    { unsafe { end.offset_from_unsigned(self.ptr) } }
                }
            }
        } {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    //@ vf_core_deps::open_length(slot, m);
                    let len = unsafe { &mut *(&raw mut self.end_or_len).cast::<usize>() };
                    *len = 0;
                    //@ vf_core_deps::close_length(slot);
                } else {
                    //@ vf_core_deps::open_end(slot, e);
                    let end = unsafe { &mut *(&raw mut self.end_or_len).cast::<NonNull<T>>() };
                    *end = self.ptr;
                    //@ vf_core_deps::close_end(slot);
                }
            };
            //@ open cursor(a.pointer, e, m);
            //@ assert (*self).ptr |-> ?after;
            //@ assert (*self).end_or_len |-> ?last;
            //@ close cursor(after.pointer, last, 0);
            //@ split_cells('a, currentThread, a.pointer, m, 0);
            //@ leak full_borrow('a, vf_core_deps::cells(currentThread, a.pointer+0, m));
            return None;
        }
        unsafe {
            //@ live_subregion('a, a.pointer, m, m-n, n);
            self.pre_dec_end/*@::<'a,T,'b>@*/(n);
            //@ live_subregion('a, a.pointer, m, 0, m-n);
            //@ split_cells('a, currentThread, a.pointer, m, (m-n-1));
            //@ split_cells('a, currentThread, a.pointer+(m-n-1), m-(m-n-1), 1);
            //@ one_cell('a, currentThread, a.pointer+(m-n-1));
            //@ leak full_borrow('a, vf_core_deps::cells(currentThread, a.pointer+((m-n-1)+1), n));
            Some(self.next_back_unchecked/*@::<'a,T,'b>@*/())
        }
    }

    unsafe fn post_inc_start<'b>(&'b mut self, offset: usize) -> NonNull<T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*& offset <= n &*&
            pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            if offset * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, a.pointer, offset) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*&
                    (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& b.pointer == a.pointer + offset &*&
                    cursor(b.pointer, z, n-offset) &*& result.pointer == a.pointer
            } else { true };
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& b.pointer == a.pointer + offset &*&
            cursor(b.pointer, z, n-offset) &*& result.pointer == a.pointer;
    @*/
    {
        //@ open cursor(a.pointer, e, n);
        //@ let slot = &(*self).end_or_len;
        //@ subregion(a.pointer, n, 0, offset);
        //@ subregion(a.pointer, n, offset, n-offset);
        //@ subregion(a.pointer, n, 0, n-offset);
        //@ subregion(a.pointer, n, n-offset, offset);
        //@ subregion(a.pointer, n, n-offset, 0);
        //@ subregion(a.pointer, n, n, 0);
        let old = self.ptr;
        unsafe {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    //@ assert std::mem::size_of::<T>() == 0;
                    //@ assert a.pointer+offset == a.pointer;
                    //@ vf_core_deps::open_length(slot, n);
                    let len = unsafe { &mut *(&raw mut self.end_or_len).cast::<usize>() };
                    *len = crate::intrinsics::unchecked_sub(*len, offset);
                    //@ vf_core_deps::close_length(slot);
                } else {
                    //@ vf_core_deps::open_end(slot, e);
                    let _end = unsafe { &mut *(&raw mut self.end_or_len).cast::<NonNull<T>>() };
                    self.ptr = self.ptr.add(offset);
                    //@ vf_core_deps::close_end(slot);
                }
            };
        }
        //@ assert (*self).ptr |-> ?newPtr;
        //@ assert (*self).end_or_len |-> ?newEnd;
        //@ close cursor(newPtr.pointer, newEnd, n-offset);
        old
    }

    unsafe fn pre_dec_end<'b>(&'b mut self, offset: usize) -> NonNull<T>
    /*@
        req (*self).ptr |-> ?a &*& (*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*& offset <= n &*&
            pointer_within_limits(&(*self).end_or_len) == true &*&
            &(*self).end_or_len as usize % std::mem::align_of::<usize>() == 0 &*&
            if offset * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, a.pointer+(n-offset), offset) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*&
                    (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& b.pointer == a.pointer &*&
                    cursor(b.pointer, z, n-offset) &*& result.pointer == a.pointer + (n-offset)
            } else { true };
    @*/
    /*@
        ens (*self).ptr |-> ?b &*& (*self).end_or_len |-> ?z &*& b.pointer == a.pointer &*&
            cursor(b.pointer, z, n-offset) &*& result.pointer == a.pointer + (n-offset);
    @*/
    {
        //@ open cursor(a.pointer, e, n);
        //@ let slot = &(*self).end_or_len;
        //@ subregion(a.pointer, n, 0, offset);
        //@ subregion(a.pointer, n, offset, n-offset);
        //@ subregion(a.pointer, n, 0, n-offset);
        //@ subregion(a.pointer, n, n-offset, offset);
        //@ subregion(a.pointer, n, n-offset, 0);
        //@ subregion(a.pointer, n, n, 0);
        let answer = {
            #![allow(unused_unsafe)]
            if T::IS_ZST {
                //@ assert std::mem::size_of::<T>() == 0;
                //@ assert a.pointer+offset == a.pointer;
                //@ vf_core_deps::open_length(slot, n);
                let len = unsafe { &mut *(&raw mut self.end_or_len).cast::<usize>() };
                unsafe {
                    *len = crate::intrinsics::unchecked_sub(*len, offset);
                    //@ vf_core_deps::close_length(slot);
                    self.ptr
                }
            } else {
                //@ vf_core_deps::open_end(slot, e);
                let end = unsafe { &mut *(&raw mut self.end_or_len).cast::<NonNull<T>>() };
                unsafe {
                    *end = end.sub(offset);
                    let saved = *end;
                    //@ vf_core_deps::close_end(slot);
                    saved
                }
            }
        };
        //@ assert (*self).ptr |-> ?newPtr;
        //@ assert (*self).end_or_len |-> ?newEnd;
        //@ close cursor(newPtr.pointer, newEnd, n-offset);
        answer
    }

    unsafe fn size_hint(&self) -> (usize, Option<usize>)
    /*@
        req [?f](*self).ptr |-> ?a &*& [f](*self).end_or_len |-> ?e &*& cursor(a.pointer, e, ?n) &*&
            if n * std::mem::size_of::<T>() != 0 {
                [_]vf_core_deps::live_alloc('a, a.pointer, n) &*& [?q]lifetime_token('a) &*&
                ens [q]lifetime_token('a) &*&
                    [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*&
                    result.0 == n &*& result.1 == vf_core_deps::Option::Some(n)
            } else { true };
    @*/
    /*@
        ens [f](*self).ptr |-> a &*& [f](*self).end_or_len |-> e &*& cursor(a.pointer, e, n) &*& result.0 == n &*&
            result.1 == vf_core_deps::Option::Some(n);
    @*/
    {
        //@ inspect(a.pointer, e, n);
        let exact = {
            {
                #![allow(unused_unsafe)]
                if T::IS_ZST {
                    let len = self.end_or_len.addr();
                    len
                } else {
                    let end = unsafe { mem::transmute::<*const T, NonNull<T>>(self.end_or_len) };
                    { unsafe { end.offset_from_unsigned(self.ptr) } }
                }
            }
        };
        (exact, Some(exact))
    }
}
