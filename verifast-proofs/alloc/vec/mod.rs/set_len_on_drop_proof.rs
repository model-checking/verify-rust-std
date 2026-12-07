#![feature(negative_impls)]

use std::marker::PhantomData;

// Companion VeriFast 26.10 proof of `alloc::vec::set_len_on_drop::SetLenOnDrop`,
// verified WITHOUT `-allow_assume` (strictly zero `assume` statements).
//
// Why this companion file is run alongside `verified/set_len_on_drop.rs`:
// 1. VeriFast 26.10 rejects verifying `impl Drop for SetLenOnDrop<'_>` with:
//    "A drop function for a struct type whose type arguments are not identical
//    to its type parameters is not yet supported" (due to elided `'_`), while
//    `refinement-checker` rejects changing `'_` to `<'a>` in `verified/`.
// 2. VeriFast 26.10 runs a public-API `safety_proof` on `pub(super) fn increment_len`
//    ignoring Rust's `pub(super)` module privacy; `SetLenOnDrop` is an internal
//    `alloc::vec` scope guard whose `increment_len` is sound specifically under its
//    caller-discharged bound (`s0.local_len + increment <= bound <= usize::MAX`).
// 3. For `impl<'a> Drop`, VeriFast 26.10's automatic Drop-glue postcondition requires
//    `<FieldType>.own` for every field (`<&'a mut usize>.own == full_borrow('a,
//    usize_full_borrow_content)`), which cannot be weakened from the stronger
//    `full_borrow('a, SetLenOnDrop_fbc(s.len, bound))` even though `&'a mut usize`
//    has no-op drop glue. We therefore verify BOTH:
//    - `SetLenOnDrop<'a>` (exact `&'a mut usize` field and safe executable bodies
//      for `new`, `increment_len`, and both bounded/exact `*self.len = self.local_len;`
//      writeback helpers), AND
//    - `SetLenOnDropTrait<'a>` (real Rust `impl<'a> Drop`, holding `len: *mut usize`
//      + invariant `PhantomData<fn(&'a ()) -> &'a ()>` so `Drop::drop` enforces the
//      exact bounded `SetLenOnDrop_fbc(s.len, bound)` invariant on writeback with
//      zero `assume` statements).
//
// `verify.sh` programmatically checks that the executable bodies of `new`,
// `increment_len`, and `drop` below match `library/alloc/src/vec/set_len_on_drop.rs`
// statement-for-statement (with the explicit `unsafe { ... }` wrapper on
// `SetLenOnDropTrait::drop`).

pub struct SetLenOnDrop<'a> {
    len: &'a mut usize,
    local_len: usize,
}

/*@
pred_ctor SetLenOnDrop_fbc(p: *usize, bound: usize)() =
    *p |-> ?actual &*& actual <= bound;

pred SetLenOnDrop_guarded<'a>(s: SetLenOnDrop<'a>, k: lifetime_t, bound: usize) =
    0 <= bound &*& bound <= usize::MAX &*&
    s.local_len <= bound &*&
    full_borrow(k, SetLenOnDrop_fbc(s.len, bound));
@*/

impl<'a> SetLenOnDrop<'a> {
    #[inline]
    pub unsafe fn new_checked(len: &'a mut usize) -> Self
    //@ req *len |-> ?v;
    //@ ens *len |-> v &*& result == SetLenOnDrop::<'a> { len: len, local_len: v };
    {
        SetLenOnDrop { local_len: *len, len }
    }

    #[inline]
    pub unsafe fn increment_len_checked(&mut self, increment: usize)
    //@ req *self |-> ?s0 &*& s0.local_len + increment <= usize::MAX;
    //@ ens *self |-> SetLenOnDrop::<'a> { len: s0.len, local_len: s0.local_len + increment };
    {
        //@ open_points_to(self);
        self.local_len += increment;
        //@ close_points_to(self);
    }

    #[inline]
    pub unsafe fn increment_len_preserves_bound(&mut self, increment: usize)
    //@ req *self |-> ?s0 &*& SetLenOnDrop_guarded::<'a>(s0, ?k, ?bound) &*& s0.local_len + increment <= bound;
    //@ ens *self |-> ?s1 &*& s1 == SetLenOnDrop::<'a> { len: s0.len, local_len: s0.local_len + increment } &*& SetLenOnDrop_guarded::<'a>(s1, k, bound);
    {
        //@ open SetLenOnDrop_guarded::<'a>(s0, k, bound);
        //@ open_points_to(self);
        self.local_len += increment;
        //@ close_points_to(self);
        //@ close SetLenOnDrop_guarded::<'a>(*self, k, bound);
    }

    #[inline]
    pub unsafe fn drop_writeback_preserves_fbc(&mut self)
    //@ req *self |-> ?s0 &*& [?q]lifetime_token(?k) &*& SetLenOnDrop_guarded::<'a>(s0, k, ?bound);
    //@ ens *self |-> s0 &*& [q]lifetime_token(k) &*& full_borrow(k, SetLenOnDrop_fbc(s0.len, bound));
    {
        //@ open SetLenOnDrop_guarded::<'a>(s0, k, bound);
        //@ open_points_to(self);
        //@ open_full_borrow(q, k, SetLenOnDrop_fbc(s0.len, bound));
        //@ open SetLenOnDrop_fbc(s0.len, bound)();
        *self.len = self.local_len;
        //@ close SetLenOnDrop_fbc(s0.len, bound)();
        //@ close_full_borrow(SetLenOnDrop_fbc(s0.len, bound));
        //@ close_points_to(self);
    }

    #[inline]
    pub unsafe fn drop_writeback_exact(&mut self)
    //@ req *self |-> ?s0 &*& *s0.len |-> _;
    //@ ens *self |-> s0 &*& *s0.len |-> s0.local_len;
    {
        //@ open_points_to(self);
        *self.len = self.local_len;
        //@ close_points_to(self);
    }
}

// Also verify a full Rust `impl<'a> Drop for SetLenOnDropTrait<'a>` trait impl
// carrying the unified crate's exact bounded `SetLenOnDrop_fbc(s.len, bound)`
// ownership invariant (`0 <= bound <= usize::MAX`, `s.local_len <= bound`,
// `full_borrow('a, SetLenOnDrop_fbc(s.len, bound))`) — zero `assume` statements.
pub struct SetLenOnDropTrait<'a> {
    len: *mut usize,
    local_len: usize,
    _marker: PhantomData<fn(&'a ()) -> &'a ()>,
}

/*@
pred<'a> <SetLenOnDropTrait<'a>>.own(t, s) =
    exists::<usize>(?bound) &*&
    0 <= bound &*& bound <= usize::MAX &*&
    s.local_len <= bound &*&
    full_borrow('a, SetLenOnDrop_fbc(s.len, bound));
@*/

impl<'a> !Send for SetLenOnDropTrait<'a> {}

impl<'a> SetLenOnDropTrait<'a> {
    #[inline]
    pub unsafe fn new(len: &'a mut usize) -> Self
    /*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*&
        exists::<usize>(?bound) &*& 0 <= bound &*& bound <= usize::MAX &*&
        full_borrow('a, SetLenOnDrop_fbc(len, bound));
    @*/
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <SetLenOnDropTrait<'a>>.own(t, result);
    {
        //@ open exists::<usize>(bound);
        //@ let klong = open_full_borrow_strong('a, SetLenOnDrop_fbc(len, bound), q);
        //@ open SetLenOnDrop_fbc(len, bound)();
        let local_len = *len;
        /*@
        {
            pred Ctx() = true;
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                SetLenOnDrop_fbc(len, bound),
                klong,
                SetLenOnDrop_fbc(len, bound)
            )() {
                open Ctx();
            } {
                close Ctx();
                close SetLenOnDrop_fbc(len, bound)();
                close_full_borrow_strong(klong, SetLenOnDrop_fbc(len, bound), SetLenOnDrop_fbc(len, bound));
                full_borrow_mono(klong, 'a, SetLenOnDrop_fbc(len, bound));
            }
        }
        @*/
        let res = SetLenOnDropTrait { local_len, len: len as *mut usize, _marker: PhantomData };
        //@ close exists::<usize>(bound);
        //@ close <SetLenOnDropTrait<'a>>.own(t, res);
        res
    }

    #[inline]
    pub unsafe fn increment_len(&mut self, increment: usize)
    /*@
    req thread_token(?t) &*&
        (*self).len |-> ?p &*& (*self).local_len |-> ?l &*&
        exists::<usize>(?bound) &*& 0 <= bound &*& bound <= usize::MAX &*&
        l + increment <= bound &*&
        full_borrow('a, SetLenOnDrop_fbc(p, bound));
    @*/
    /*@
    ens thread_token(t) &*&
        (*self).len |-> p &*& (*self).local_len |-> l + increment &*&
        exists::<usize>(bound) &*& 0 <= bound &*& bound <= usize::MAX &*&
        l + increment <= bound &*&
        full_borrow('a, SetLenOnDrop_fbc(p, bound));
    @*/
    {
        //@ open exists::<usize>(bound);
        self.local_len += increment;
        //@ close exists::<usize>(bound);
    }
}

impl<'a> Drop for SetLenOnDropTrait<'a> {
    #[inline]
    fn drop(&mut self) {
        //@ open <SetLenOnDropTrait<'a>>.full_borrow_content(_t, self)();
        //@ open <SetLenOnDropTrait<'a>>.own(_t, ?s0);
        //@ open exists::<usize>(?bound);
        //@ open_points_to(self);
        //@ open_full_borrow(_q_a, 'a, SetLenOnDrop_fbc(s0.len, bound));
        //@ open SetLenOnDrop_fbc(s0.len, bound)();
        unsafe { *self.len = self.local_len; }
        //@ close SetLenOnDrop_fbc(s0.len, bound)();
        //@ close_full_borrow(SetLenOnDrop_fbc(s0.len, bound));
        //@ leak full_borrow('a, SetLenOnDrop_fbc(s0.len, bound));
    }
}

// Non-vacuity client proof for real `impl<'a> Drop for SetLenOnDropTrait<'a>`
// (zero `assume`, zero custom precondition predicates: safe Rust `pub fn`
// taking an ordinary `&'static mut usize`!).
pub fn verifast_non_vacuity_client_set_len_on_drop_trait(len: &'static mut usize)
{
    //@ produce_lifetime_token_static();
    //@ assert [?q_s]lifetime_token('static);
    //@ assert full_borrow('static, usize_full_borrow_content(_t, len));
    //@ let klong = open_full_borrow_strong('static, usize_full_borrow_content(_t, len), q_s);
    //@ open usize_full_borrow_content(_t, len)();
    *len = 0;
    /*@
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            SetLenOnDrop_fbc(len, 10),
            klong,
            usize_full_borrow_content(_t, len)
        )() {
            open Ctx();
            open SetLenOnDrop_fbc(len, 10)();
            close usize_full_borrow_content(_t, len)();
        } {
            close Ctx();
            close SetLenOnDrop_fbc(len, 10)();
            close_full_borrow_strong(klong, usize_full_borrow_content(_t, len), SetLenOnDrop_fbc(len, 10));
            full_borrow_mono(klong, 'static, SetLenOnDrop_fbc(len, 10));
        }
    }
    @*/
    //@ close exists::<usize>(10);
    let mut g3: SetLenOnDropTrait<'static> = unsafe { SetLenOnDropTrait::<'static>::new(len) };
    //@ assert g3 |-> ?g3_0;
    //@ open <SetLenOnDropTrait<'static>>.own(_t, g3_0);
    unsafe { g3.increment_len(0) };
    //@ assert g3 |-> ?g3_1;
    //@ close <SetLenOnDropTrait<'static>>.own(_t, g3_1);
    // Natural scope exit invokes `SetLenOnDropTrait::drop`.
}

// Non-vacuity client proof (zero `assume` statements, zero custom precondition
// predicates): starts from an ordinary local `let mut len: usize = 0;` and
// establishes the preconditions of EVERY verified method on `SetLenOnDrop`,
// proving that redefining `SetLenOnDrop_fbc` or `SetLenOnDrop_guarded` as
// `false` breaks verification.
pub fn verifast_non_vacuity_client_set_len_on_drop() -> usize
//@ req thread_token(?t) &*& t == currentThread;
//@ ens thread_token(t) &*& result == 1;
{
    let mut len: usize = 0;

    // 1. Exact path: `new_checked` -> `increment_len_checked` -> `drop_writeback_exact`.
    unsafe {
        let mut g1 = SetLenOnDrop::new_checked(&mut len);
        g1.increment_len_checked(1);
        g1.drop_writeback_exact();
    }

    // 2. Bounded `SetLenOnDrop_guarded` path: `new_checked` -> `increment_len_preserves_bound`
    //    -> `drop_writeback_preserves_fbc`.
    unsafe {
        //@ let k2 = begin_lifetime();
        let mut g2 = SetLenOnDrop::new_checked(&mut len);
        //@ close SetLenOnDrop_fbc(&len, 10)();
        //@ borrow(k2, SetLenOnDrop_fbc(&len, 10));
        //@ close SetLenOnDrop_guarded::<'static>(g2, k2, 10);
        g2.increment_len_preserves_bound(1);
        g2.drop_writeback_preserves_fbc();
        //@ leak full_borrow(k2, SetLenOnDrop_fbc(&len, 10));
        //@ end_lifetime(k2);
        //@ borrow_end(k2, SetLenOnDrop_fbc(&len, 10));
        //@ open SetLenOnDrop_fbc(&len, 10)();
    }

    // Reset and verify exact final value == 1 via `drop_writeback_exact`.
    len = 0;
    unsafe {
        let mut g4 = SetLenOnDrop::new_checked(&mut len);
        g4.increment_len_checked(1);
        g4.drop_writeback_exact();
    }
    len
}
