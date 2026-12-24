// G242: the lifetimes for which a trait is implemented. The impl that runs at a call of `<T as Tr<'b>>::get` is checked against the
// contract of `Tr::get` for 'b only, so the call must not be checked for another lifetime.

pub unsafe trait Tr<'a>: Sized {
    unsafe fn get(x: u8) -> *const u8;
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& [_]frac_borrow('a, u8_full_borrow_content(t, result));

    unsafe fn get_default(x: u8) -> *const u8
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& [_]frac_borrow('a, u8_full_borrow_content(t, result));
    { Self::get(x) }
}

pub unsafe trait TrTy<X>: Sized {
    unsafe fn make(x: u8) -> X;
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& <X>.own(t, result);
}

// 1. A where-clause
unsafe fn where_ok<'b, T: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{ T::get(0) }

unsafe fn where_ghost_ok<'b, T: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{ T::get/*@::<T, 'b>@*/(0) }

unsafe fn where_static<'b, T: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result)); //~should_fail
{ T::get(0) }

unsafe fn where_ghost_static<'b, T: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result));
{ T::get/*@::<T, 'static>@*/(0) } //~should_fail

unsafe fn where_ghost_other<'b, 'c, T: Tr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('c, u8_full_borrow_content(t, result));
{ T::get/*@::<T, 'c>@*/(0) } //~should_fail

// 2. 'static really is the lifetime.
unsafe fn static_ok<T: Tr<'static>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result));
{ T::get(0) }

// 3. A supertrait
pub unsafe trait Sub<'x>: Tr<'x> {}

unsafe fn super_ok<'b, T: Sub<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{ T::get(0) }

// 4. Implemented for every lifetime: ghost code may choose.
unsafe fn every_ok<'b, T: for<'x> Tr<'x>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{ T::get/*@::<T, 'b>@*/(0) }

// 5. Two where-clauses that differ in lifetimes only
unsafe fn two<'b, 'c, T: Tr<'b> + Tr<'c>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('c, u8_full_borrow_content(t, result));
{ <T as Tr<'b>>::get/*@::<T, 'c>@*/(0) } //~should_fail

// 6. The lifetime is inside a type argument.
unsafe fn type_ok<'b, T: TrTy<&'b u8>>() -> &'b u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <&'b u8>.own(t, result);
{ T::make(0) }

unsafe fn type_ghost_static<'b, T: TrTy<&'b u8>>()
//@ req thread_token(?t);
//@ ens thread_token(t);
{
    T::make/*@::<T, &'static u8>@*/(0); //~should_fail
}

// 7. An impl that ties the trait's lifetime to that of the self type
pub struct E<'s> { r: &'s u8 }

unsafe impl<'s> Tr<'s> for E<'s> {
    unsafe fn get(x: u8) -> *const u8
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& [_]frac_borrow('s, u8_full_borrow_content(t, result));
    {
        loop {
            //@ inv true;
        }
    }
}

// The call is routed to the impl's fn, which is verified for every lifetime.
unsafe fn impl_tied_ok<'b>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{ <E<'b> as Tr<'b>>::get/*@::<'b>@*/(0) }

// A call of the trait's fn: ghost code may choose the lifetime, but it must be the same one for both.
unsafe fn impl_tied_default_ok<'b>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{ <E<'b> as Tr<'b>>::get_default/*@::<_, 'b>@*/(0) }

unsafe fn impl_tied<'b>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result));
{ <E<'b> as Tr<'b>>::get_default/*@::<E<'b>, 'static>@*/(0) } //~should_fail

// 8. An impl for every lifetime
pub struct F { x: u8 }

unsafe impl<'s> Tr<'s> for F {
    unsafe fn get(x: u8) -> *const u8
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& [_]frac_borrow('s, u8_full_borrow_content(t, result));
    {
        loop {
            //@ inv true;
        }
    }
}

unsafe fn impl_every_ok<'b>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('b, u8_full_borrow_content(t, result));
{ <F as Tr<'_>>::get_default/*@::<F, 'b>@*/(0) }

// 9. A bound of an associated type
pub trait HasTr<'h> { type Y: Tr<'h>; }

unsafe fn assoc<'b, T: HasTr<'b>>() -> *const u8
//@ req thread_token(?t);
//@ ens thread_token(t) &*& [_]frac_borrow('static, u8_full_borrow_content(t, result));
{ <T::Y as Tr<'b>>::get(0) } //~should_fail

fn main() {}
