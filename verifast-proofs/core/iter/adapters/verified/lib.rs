#![no_core]
#![allow(
    internal_features,
    incomplete_features,
    unused_imports,
    dead_code,
    unused_variables,
    unused_mut,
    non_camel_case_types,
    unreachable_code,
    unreachable_patterns,
    deprecated,
    unstable_features,
    unused_unsafe
)]
#![feature(
    no_core,
    prelude_import,
    core_intrinsics,
    staged_api,
    rustc_attrs,
    specialization,
    trusted_len,
    trusted_random_access,
    trusted_step,
    trusted_fused,
    inplace_iteration,
    try_trait_v2,
    iter_next_chunk,
    iter_array_chunks,
    iter_map_windows,
    maybe_uninit_array_assume_init,
    array_try_from_fn,
    exact_size_is_empty,
    iter_advance_by,
    sized_type_properties,
    never_type,
    new_range_api,
    offset_of_enum,
    try_blocks,
    const_trait_impl,
    const_iter,
    step_trait,
    ptr_as_uninit,
    slice_ptr_get,
    ub_checks,
    maybe_uninit_slice,
    array_into_iter_constructors,
    maybe_uninit_uninit_array_transpose,
    cast_maybe_uninit,
    ptr_cast_slice,
    panic_internals,
    try_trait_v2_residual
)]
#![allow(ineffective_unstable_trait_impl)]

extern crate core as std;
extern crate self as core;
extern crate safety;

/*@
pred_ctor Array_own<T, N>()(t: thread_id_t, v: [T; N]) =
    foreach(Array_elems::<T, N>(v), own::<T>(t));
type_pred_def for<T, N> <[T; N]>.own = Array_own::<T, N>;

pred_ctor Array_share<T, N>()(k: lifetime_t, t: thread_id_t, l: *[T; N]) =
    array_share::<T>(k, t, l as *T, int_of_const(typeid(N)));
type_pred_def for<T, N> <[T; N]>.share = Array_share::<T, N>;

pred_ctor Array_full_borrow_content<T, N>(t: thread_id_t, l: *[T; N])() =
    *l |-> ?v &*& Array_own::<T, N>()(t, v);
type_pred_def for<T, N> <[T; N]>.full_borrow_content = Array_full_borrow_content::<T, N>;
@*/

pub(crate) mod prelude {
    pub use std::clone::Clone;
    pub use std::cmp::{Eq, Ord, PartialEq, PartialOrd};
    pub use std::convert::{AsMut, AsRef, From, Into, TryFrom, TryInto};
    pub use std::default::Default;
    pub use std::marker::{Copy, Send, Sized, Sync, Unpin};
    pub use std::mem::drop;
    pub use std::ops::{Drop, Fn, FnMut, FnOnce};
    pub use std::option::Option::{self, None, Some};
    pub use std::result::Result::{self, Err, Ok};
    pub use std::{
        assert, assert_eq, cfg, debug_assert, debug_assert_eq, panic, todo, unreachable,
    };
    pub use std::prelude::rust_2024::{derive, Debug, Hash};
    pub use crate::iter::{DoubleEndedIterator, ExactSizeIterator, IntoIterator, Iterator};
}

#[prelude_import]
#[allow(unused)]
use prelude::*;

pub use std::clone;
pub use std::cmp;
pub use std::convert;
pub use std::default;
pub use std::fmt;
pub use std::hash;
pub use std::hint;
pub use std::intrinsics;
pub use std::marker;
pub mod mem {
    pub use std::mem::*;

    #[inline]
    pub(crate) const fn forget<T>(t: T)
    //@ req true;
    //@ ens true;
    //@ on_unwind_ens false;
    {
        let _ = std::mem::ManuallyDrop::new(t);
    }
}
pub use std::num;
pub use std::option;
pub use std::pin;
pub use std::ptr;
pub use std::result;
pub use std::slice;

pub mod ub_checks {
    #[unstable(feature = "ub_checks", issue = "none")]
    pub trait Invariant {
        fn is_safe(&self) -> bool;
    }
}

pub mod ops {
    pub use std::ops::{
        Add, AddAssign, BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, BitXorAssign, Bound,
        Deref, DerefMut, Div, DivAssign, Drop, Fn, FnMut, FnOnce, FromResidual, Index, IndexMut,
        Mul, MulAssign, Neg, Not, Range, RangeBounds, RangeFrom, RangeFull, RangeInclusive,
        RangeTo, RangeToInclusive, Rem, RemAssign, Residual, Shl, ShlAssign, Shr, ShrAssign, Sub,
        SubAssign, Try,
    };

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum ControlFlow<B, C = ()> {
        Continue(C),
        Break(B),
    }

    /*@
    fix cf_is_continue(r: ControlFlow<(), ()>) -> bool {
        match r {
            ControlFlow::Continue(c) => true,
            ControlFlow::Break(b) => false,
        }
    }
    @*/

    impl<B, C> ControlFlow<B, C> {
        #[inline]
        pub fn break_value(self) -> Option<B> {
            match self {
                ControlFlow::Continue(..) => None,
                ControlFlow::Break(x) => Some(x),
            }
        }

        #[inline]
        pub fn from_try(r: B) -> Self
        where
            B: Try<Output = C>,
        {
            match r.branch() {
                std::ops::ControlFlow::Continue(c) => ControlFlow::Continue(c),
                std::ops::ControlFlow::Break(b) => {
                    ControlFlow::Break(FromResidual::from_residual(b))
                }
            }
        }

        #[inline]
        pub fn into_try(self) -> B
        where
            B: Try<Output = C>,
        {
            match self {
                ControlFlow::Continue(c) => B::from_output(c),
                ControlFlow::Break(b) => b,
            }
        }
    }

    impl<B, C> FromResidual<ControlFlow<B, !>> for ControlFlow<B, C> {
        #[inline]
        fn from_residual(residual: ControlFlow<B, !>) -> Self {
            match residual {
                ControlFlow::Break(b) => ControlFlow::Break(b),
                ControlFlow::Continue(never) => match never {},
            }
        }
    }

    impl<B, C> Residual<C> for ControlFlow<B, !> {
        type TryType = ControlFlow<B, C>;
    }

    impl<B, C> Try for ControlFlow<B, C> {
        type Output = C;
        type Residual = ControlFlow<B, !>;

        #[inline]
        fn from_output(output: C) -> Self {
            ControlFlow::Continue(output)
        }

        #[inline]
        fn branch(self) -> std::ops::ControlFlow<Self::Residual, Self::Output> {
            match self {
                ControlFlow::Continue(c) => std::ops::ControlFlow::Continue(c),
                ControlFlow::Break(b) => std::ops::ControlFlow::Break(ControlFlow::Break(b)),
            }
        }
    }

    pub(crate) struct NeverShortCircuit<T>(pub T);

    pub(crate) enum NeverShortCircuitResidual {}

    impl<T> NeverShortCircuit<T> {
        #[inline]
        pub fn wrap_mut_2<A, B>(mut f: impl FnMut(A, B) -> T) -> impl FnMut(A, B) -> Self {
            move |a, b| NeverShortCircuit(f(a, b))
        }
    }

    impl<T> FromResidual<NeverShortCircuitResidual> for NeverShortCircuit<T> {
        #[inline]
        fn from_residual(never: NeverShortCircuitResidual) -> Self {
            match never {}
        }
    }

    impl<T> Residual<T> for NeverShortCircuitResidual {
        type TryType = NeverShortCircuit<T>;
    }

    impl<T> Try for NeverShortCircuit<T> {
        type Output = T;
        type Residual = NeverShortCircuitResidual;

        #[inline]
        fn from_output(output: T) -> Self {
            NeverShortCircuit(output)
        }

        #[inline]
        fn branch(self) -> std::ops::ControlFlow<Self::Residual, Self::Output> {
            std::ops::ControlFlow::Continue(self.0)
        }
    }
}

pub mod range {
    use crate::ops::Range;

    #[derive(Clone, Debug)]
    pub struct RangeIter<T>(pub Range<T>);
}

pub mod array {
    use crate::fmt;
    use crate::mem::{ManuallyDrop, MaybeUninit};
    use crate::ops::Range;
    use crate::ptr;

    pub use std::array::from_fn;

    #[derive(Debug)]
    pub struct IntoIter<T, const N: usize> {
        data: [MaybeUninit<T>; N],
        alive: Range<usize>,
    }

    /*@
    pred<T, N> <IntoIter<T, N>>.own(t, s) =
        0 <= s.alive.start &*& s.alive.start <= s.alive.end &*& s.alive.end <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX &*&
        foreach(take(s.alive.end - s.alive.start, drop(s.alive.start, Array_elems::<std::mem::MaybeUninit<T>, N>(s.data))), std::mem::maybe_uninit_init_own::<T>(t));

    lem maybe_uninit_foreach_mono<T0, T1>(xs: list<std::mem::MaybeUninit<T0>>, t: thread_id_t)
        req foreach(xs, std::mem::maybe_uninit_init_own::<T0>(t)) &*& type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true;
        ens foreach(std::mem::map_upcast::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>>(xs), std::mem::maybe_uninit_init_own::<T1>(t)) &*& type_interp::<T0>() &*& type_interp::<T1>();
    {
        open foreach(xs, std::mem::maybe_uninit_init_own::<T0>(t));
        match xs {
            nil => {
                close foreach(nil, std::mem::maybe_uninit_init_own::<T1>(t));
            }
            cons(x, xs0) => {
                open std::mem::maybe_uninit_init_own::<T0>(t)(x);
                std::mem::upcast_MaybeUninit_inner::<T0, T1>(x);
                match x.inner() {
                    none => {}
                    some(v) => {
                        own_mono::<T0, T1>(t, v);
                    }
                }
                close std::mem::maybe_uninit_init_own::<T1>(t)(upcast::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>>(x));
                maybe_uninit_foreach_mono::<T0, T1>(xs0, t);
                close foreach(cons(upcast::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>>(x), std::mem::map_upcast::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>>(xs0)), std::mem::maybe_uninit_init_own::<T1>(t));
            }
        }
    }

    lem maybe_uninit_foreach_send<T>(xs: list<std::mem::MaybeUninit<T>>, t0: thread_id_t, t1: thread_id_t)
        req foreach(xs, std::mem::maybe_uninit_init_own::<T>(t0)) &*& type_interp::<T>() &*& is_Send(typeid(T)) == true;
        ens foreach(xs, std::mem::maybe_uninit_init_own::<T>(t1)) &*& type_interp::<T>();
    {
        open foreach(xs, std::mem::maybe_uninit_init_own::<T>(t0));
        match xs {
            nil => {
                close foreach(nil, std::mem::maybe_uninit_init_own::<T>(t1));
            }
            cons(x, xs0) => {
                open std::mem::maybe_uninit_init_own::<T>(t0)(x);
                match x.inner() {
                    none => {}
                    some(v) => {
                        Send::send::<T>(t0, t1, v);
                    }
                }
                close std::mem::maybe_uninit_init_own::<T>(t1)(x);
                maybe_uninit_foreach_send::<T>(xs0, t0, t1);
                close foreach(cons(x, xs0), std::mem::maybe_uninit_init_own::<T>(t1));
            }
        }
    }

    lem map_upcast_drop_comm<T0, T1>(xs: list<std::mem::MaybeUninit<T0>>, n: i32)
        req 0 <= n;
        ens drop(n, std::mem::map_upcast::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>>(xs)) == std::mem::map_upcast::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>>(drop(n, xs));
    {
        match xs {
            nil => {}
            cons(x, xs0) => {
                if n > 0 {
                    map_upcast_drop_comm::<T0, T1>(xs0, n - 1);
                }
            }
        }
    }

    lem map_upcast_take_comm<T0, T1>(xs: list<std::mem::MaybeUninit<T0>>, n: i32)
        req 0 <= n;
        ens take(n, std::mem::map_upcast::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>>(xs)) == std::mem::map_upcast::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>>(take(n, xs));
    {
        match xs {
            nil => {}
            cons(x, xs0) => {
                if n > 0 {
                    map_upcast_take_comm::<T0, T1>(xs0, n - 1);
                }
            }
        }
    }

    lem IntoIter_own_mono<T0, T1, N: ?Sized>()
        req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<N>() &*& IntoIter_own::<T0, N>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
        ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<N>() &*& IntoIter_own::<T1, N>(t, IntoIter::<T1, N> { data: upcast(v.data), alive: upcast(v.alive) });
    {
        open IntoIter_own::<T0, N>(t, v);
        std::marker::upcast_refl::<std::ops::Range<usize>>(v.alive);
        std::mem::is_subtype_of_MaybeUninit::<T0, T1>();
        std::mem::upcast_Array::<std::mem::MaybeUninit<T0>, std::mem::MaybeUninit<T1>, N>(v.data);
        map_upcast_drop_comm::<T0, T1>(Array_elems::<std::mem::MaybeUninit<T0>, N>(v.data), v.alive.start);
        map_upcast_take_comm::<T0, T1>(drop(v.alive.start, Array_elems::<std::mem::MaybeUninit<T0>, N>(v.data)), v.alive.end - v.alive.start);
        maybe_uninit_foreach_mono::<T0, T1>(take(v.alive.end - v.alive.start, drop(v.alive.start, Array_elems::<std::mem::MaybeUninit<T0>, N>(v.data))), t);
        close IntoIter_own::<T1, N>(t, IntoIter::<T1, N> { data: upcast(v.data), alive: upcast(v.alive) });
    }

    lem IntoIter_send<T, N: ?Sized>(t1: thread_id_t)
        req type_interp::<T>() &*& type_interp::<N>() &*& is_Send(typeid(IntoIter<T, N>)) == true &*& IntoIter_own::<T, N>(?t0, ?v);
        ens type_interp::<T>() &*& type_interp::<N>() &*& IntoIter_own::<T, N>(t1, v);
    {
        open IntoIter_own::<T, N>(t0, v);
        std::mem::is_Send_Array::<std::mem::MaybeUninit<T>, N>();
        std::mem::is_Send_MaybeUninit::<T>();
        maybe_uninit_foreach_send::<T>(take(v.alive.end - v.alive.start, drop(v.alive.start, Array_elems::<std::mem::MaybeUninit<T>, N>(v.data))), t0, t1);
        close IntoIter_own::<T, N>(t1, v);
    }

    lem open_array_mu_init<T>(p: *std::mem::MaybeUninit<T>, n: i32, t: thread_id_t)
        req p[..n] |-> ?ms &*& 0 <= n &*& foreach(ms, std::mem::maybe_uninit_init_own::<T>(t));
        ens (p as *T)[..n] |-> ?vs &*& foreach(vs, own::<T>(t));
    {
        open array(p, n, ms);
        open foreach(ms, std::mem::maybe_uninit_init_own::<T>(t));
        if n == 0 {
            close array(p as *T, 0, nil);
            close foreach(nil, own::<T>(t));
        } else {
            open std::mem::maybe_uninit_init_own::<T>(t)(head(ms));
            std::mem::open_MaybeUninit::<T>(p);
            match head(ms).inner() {
                none => {}
                some(v) => {
                    close own::<T>(t)(v);
                    open_array_mu_init::<T>(p + 1, n - 1, t);
                    assert ((p + 1) as *T)[..n - 1] |-> ?vs0;
                    close array(p as *T, n, cons(v, vs0));
                    close foreach(cons(v, vs0), own::<T>(t));
                }
            }
        }
    }

    lem close_array_mu_init<T>(p: *std::mem::MaybeUninit<T>, n: i32, t: thread_id_t)
        req (p as *T)[..n] |-> ?vs &*& 0 <= n &*& foreach(vs, own::<T>(t));
        ens p[..n] |-> ?ms &*& foreach(ms, std::mem::maybe_uninit_init_own::<T>(t));
    {
        open array(p as *T, n, vs);
        open foreach(vs, own::<T>(t));
        if n == 0 {
            close array(p, 0, nil);
            close foreach(nil, std::mem::maybe_uninit_init_own::<T>(t));
        } else {
            open own::<T>(t)(head(vs));
            std::mem::close_MaybeUninit::<T>(p);
            close std::mem::maybe_uninit_init_own::<T>(t)(std::mem::MaybeUninit::new(head(vs)));
            close_array_mu_init::<T>(p + 1, n - 1, t);
            assert (p + 1)[..n - 1] |-> ?ms0;
            close array(p, n, cons(std::mem::MaybeUninit::new(head(vs)), ms0));
            close foreach(cons(std::mem::MaybeUninit::new(head(vs)), ms0), std::mem::maybe_uninit_init_own::<T>(t));
        }
    }

    lem take_append_len<T>(b: list<T>, c: list<T>)
        req true;
        ens take(length(b), append(b, c)) == b;
    {
        match b {
            nil => {}
            cons(hb, tb) => {
                take_append_len::<T>(tb, c);
            }
        }
    }

    lem take_drop_append_mid<T>(a: list<T>, b: list<T>, c: list<T>)
        req true;
        ens take(length(b), drop(length(a), append(a, append(b, c)))) == b;
    {
        match a {
            nil => {
                take_append_len::<T>(b, c);
            }
            cons(ha, ta) => {
                take_drop_append_mid::<T>(ta, b, c);
            }
        }
    }

    pred IntoIter_slice_borrowed<T, N>(t: thread_id_t, p: *IntoIter<T, N>, sl: *[T]) =
        (*p).alive |-> ?al &*& 0 <= al.start &*& al.start <= al.end &*& al.end <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX
        &*& sl as *T == ((&(*p).data as *std::mem::MaybeUninit<T>) + al.start) as *T
        &*& sl.len() == al.end - al.start
        &*& (&(*p).data as *std::mem::MaybeUninit<T>)[..al.start] |-> ?pre
        &*& ((&(*p).data as *std::mem::MaybeUninit<T>) + al.start + (al.end - al.start))[..int_of_const(typeid(N)) - al.end] |-> ?suf
        &*& struct_IntoIter_padding::<T, N>(p);

    lem IntoIter_slice_unborrow<T, N>(t: thread_id_t, p: *IntoIter<T, N>, sl: *[T])
        req IntoIter_slice_borrowed::<T, N>(t, p, sl) &*& (sl as *T)[..sl.len()] |-> ?vs &*& foreach(vs, own::<T>(t));
        ens *p |-> ?s1 &*& <IntoIter<T, N>>.own(t, s1);
    {
        open IntoIter_slice_borrowed::<T, N>(t, p, sl);
        assert (*p).alive |-> ?al;
        assert (&(*p).data as *std::mem::MaybeUninit<T>)[..al.start] |-> ?pre;
        assert ((&(*p).data as *std::mem::MaybeUninit<T>) + al.start + (al.end - al.start))[..int_of_const(typeid(N)) - al.end] |-> ?suf;
        close_array_mu_init::<T>((&(*p).data as *std::mem::MaybeUninit<T>) + al.start, al.end - al.start, t);
        assert ((&(*p).data as *std::mem::MaybeUninit<T>) + al.start)[..al.end - al.start] |-> ?mid;
        array_join::<std::mem::MaybeUninit<T>>((&(*p).data as *std::mem::MaybeUninit<T>) + al.start);
        array_join::<std::mem::MaybeUninit<T>>(&(*p).data as *std::mem::MaybeUninit<T>);
        array_to_Array::<std::mem::MaybeUninit<T>, N>(&(*p).data);
        std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit<T>, N>(append(pre, append(mid, suf)));
        take_drop_append_mid::<std::mem::MaybeUninit<T>>(pre, mid, suf);
        close_points_to(p);
        close <IntoIter<T, N>>.own(t, *p);
    }
    @*/

    impl<T, const N: usize> IntoIter<T, N> {
        #[inline]
        pub unsafe fn new_unchecked(array: [MaybeUninit<T>; N], alive: Range<usize>) -> Self
        //@ req thread_token(?t) &*& 0 <= alive.start &*& alive.start <= alive.end &*& alive.end <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX &*& foreach(take(alive.end - alive.start, drop(alive.start, Array_elems::<std::mem::MaybeUninit<T>, N>(array))), std::mem::maybe_uninit_init_own::<T>(t));
        //@ ens thread_token(t) &*& <array::IntoIter<T, N>>.own(t, result);
        //@ on_unwind_ens thread_token(t);
        {
            let res = Self { data: array, alive };
            //@ close <array::IntoIter<T, N>>.own(t, res);
            res
        }

        #[inline]
        pub fn as_mut_slice(&mut self) -> &mut [T]
        //@ req thread_token(?t) &*& *self |-> ?s0 &*& <IntoIter<T, N>>.own(t, s0);
        //@ ens thread_token(t) &*& IntoIter_slice_borrowed::<T, N>(t, self, result) &*& (result as *T)[..result.len()] |-> ?vs &*& foreach(vs, own::<T>(t));
        //@ on_unwind_ens false;
        /*@
        safety_proof {
            assert [?q_a]lifetime_token(?k_a);
            let klong = open_full_borrow_strong(k_a, <IntoIter<T, N>>.full_borrow_content(_t, self), q_a);
            open_full_borrow_content::<IntoIter<T, N>>(_t, self);
            let result = call();
            close slice_full_borrow_content::<T>(_t, result)();
            {
                pred Ctx() = IntoIter_slice_borrowed::<T, N>(_t, self, result);
                close Ctx();
                produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, slice_full_borrow_content::<T>(_t, result), klong, <IntoIter<T, N>>.full_borrow_content(_t, self))() {
                    open Ctx();
                    open slice_full_borrow_content::<T>(_t, result)();
                    IntoIter_slice_unborrow::<T, N>(_t, self, result);
                    close_full_borrow_content::<IntoIter<T, N>>(_t, self);
                } {
                    close_full_borrow_strong(klong, <IntoIter<T, N>>.full_borrow_content(_t, self), slice_full_borrow_content::<T>(_t, result));
                }
            }
            full_borrow_mono(klong, k_a, slice_full_borrow_content::<T>(_t, result));
        }
        @*/
        {
            //@ open <IntoIter<T, N>>.own(t, s0);
            //@ open_points_to(self);
            //@ Array_to_array::<std::mem::MaybeUninit<T>, N>(&(*self).data);
            //@ array_split::<std::mem::MaybeUninit<T>>(&(*self).data as *std::mem::MaybeUninit<T>, s0.alive.start);
            //@ array_split::<std::mem::MaybeUninit<T>>((&(*self).data as *std::mem::MaybeUninit<T>) + s0.alive.start, s0.alive.end - s0.alive.start);
            //@ open_array_mu_init::<T>((&(*self).data as *std::mem::MaybeUninit<T>) + s0.alive.start, s0.alive.end - s0.alive.start, t);
            unsafe {
                let len = self.alive.end - self.alive.start;
                let ptr = self.data.as_mut_ptr().add(self.alive.start) as *mut T;
                let sl = &mut *crate::ptr::slice_from_raw_parts_mut(ptr, len);
                //@ close IntoIter_slice_borrowed::<T, N>(t, self, sl);
                sl
            }
        }
    }

    impl<T, const N: usize> Default for IntoIter<T, N> {
        fn default() -> Self {
            Self { data: [const { MaybeUninit::uninit() }; N], alive: 0..0 }
        }
    }

    impl<T: Clone, const N: usize> Clone for IntoIter<T, N> {
        fn clone(&self) -> Self {
            let mut data = [const { MaybeUninit::uninit() }; N];
            let mut i = self.alive.start;
            while i < self.alive.end {
                unsafe {
                    data[i].write(self.data[i].assume_init_ref().clone());
                }
                i += 1;
            }
            Self { data, alive: self.alive.start..self.alive.end }
        }
    }

    impl<T, const N: usize> Drop for IntoIter<T, N> {
        fn drop(&mut self) {
            let mut i = self.alive.start;
            while i < self.alive.end {
                unsafe {
                    ptr::drop_in_place(self.data[i].as_mut_ptr());
                }
                i += 1;
            }
        }
    }

    /*@
    fix upper_bound_step_some(u0: i32, b1: option<i32>) -> bool {
        match b1 {
            none => false,
            some(u1) => 0 < u0 && 0 <= u1 && u1 <= u0 - 1,
        }
    }

    fix upper_bound_step(b0: option<i32>, b1: option<i32>) -> bool {
        match b0 {
            none => true,
            some(u0) => upper_bound_step_some(u0, b1),
        }
    }

    fix upper_bound_inv_some(u0: i32, bi: option<i32>, i: i32) -> bool {
        match bi {
            none => false,
            some(ui) => ui <= u0 - i && (i == 0 || 0 <= ui),
        }
    }

    fix upper_bound_inv(b0: option<i32>, bi: option<i32>, i: i32) -> bool {
        match b0 {
            none => true,
            some(u0) => upper_bound_inv_some(u0, bi, i),
        }
    }

    fix upper_bound_chunk_res<T, E>(b0: option<i32>, n: i32, r: std::result::Result<T, E>) -> bool {
        match b0 {
            none => true,
            some(u0) => u0 >= n || std::result::is_err(r),
        }
    }

    lem upper_bound_inv_init(b0: option<i32>)
        req true;
        ens upper_bound_inv(b0, b0, 0) == true;
    {
        match b0 { none => {} some(u0) => {} }
    }

    lem upper_bound_inv_step(b0: option<i32>, bi: option<i32>, b1: option<i32>, i: i32)
        req upper_bound_inv(b0, bi, i) == true &*& upper_bound_step(bi, b1) == true;
        ens upper_bound_inv(b0, b1, i + 1) == true;
    {
        match b0 {
            none => {}
            some(u0) => {
                match bi {
                    none => {}
                    some(ui) => {
                        match b1 {
                            none => {}
                            some(u1) => {}
                        }
                    }
                }
            }
        }
    }

    lem upper_bound_inv_done_ok<T, E>(b0: option<i32>, bi: option<i32>, n: i32, r: std::result::Result<T, E>)
        req 0 < n &*& upper_bound_inv(b0, bi, n) == true;
        ens upper_bound_chunk_res(b0, n, r) == true;
    {
        match b0 {
            none => {}
            some(u0) => {
                match bi { none => {} some(ui) => {} }
            }
        }
    }

    lem upper_bound_chunk_err<T, E>(b0: option<i32>, n: i32, e: E)
        req true;
        ens upper_bound_chunk_res::<T, E>(b0, n, std::result::Result::Err(e)) == true;
    {
        match b0 { none => {} some(u0) => {} }
    }

    lem take_update_at_arr<T>(xs: list<T>, k: i32, v: T)
        req 0 <= k &*& k < length(xs);
        ens take(k, append(take(k, xs), cons(v, drop(k + 1, xs)))) == take(k, xs)
            &*& take(k + 1, append(take(k, xs), cons(v, drop(k + 1, xs)))) == append(take(k, xs), cons(v, nil))
            &*& length(append(take(k, xs), cons(v, drop(k + 1, xs)))) == length(xs);
    {
        match xs {
            nil => {}
            cons(h, t) => {
                if k == 0 {
                } else {
                    take_update_at_arr::<T>(t, k - 1, v);
                }
            }
        }
    }

    lem take_all_eq_arr<T>(xs: list<T>, n: i32)
        req length(xs) == n;
        ens take(n, xs) == xs;
    {
        match xs {
            nil => {}
            cons(h, t) => {
                take_all_eq_arr::<T>(t, n - 1);
            }
        }
    }
    @*/

    pub(crate) fn iter_next_chunk<T, const N: usize>(
        iter: &mut impl crate::iter::Iterator<Item = T>,
    ) -> Result<[T; N], IntoIter<T, N>> {
        iter_next_chunk_inner(iter)
    }

    pub(crate) fn iter_next_chunk_inner<I: crate::iter::Iterator<Item = T>, T, const N: usize>(
        iter: &mut I,
    ) -> Result<[T; N], IntoIter<T, N>>
    //@ req thread_token(?t) &*& 0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX &*& *iter |-> ?s0 &*& <I>.own(t, s0);
    //@ ens thread_token(t) &*& *iter |-> ?s1 &*& <I>.own(t, s1) &*& <std::result::Result<[T; N], IntoIter<T, N>>>.own(t, result) &*& upper_bound_chunk_res(<I>.iter_upper_bound(s0), int_of_const(typeid(N)), result) == true;
    //@ on_unwind_ens thread_token(t) &*& *iter |-> ?s1 &*& <I>.own(t, s1);
    {
        let mut array = [const { MaybeUninit::uninit() }; N];
        //@ Array_to_array::<std::mem::MaybeUninit<T>, N>(&array);
        //@ close foreach(nil, std::mem::maybe_uninit_init_own::<T>(t));
        //@ upper_bound_inv_init(<I>.iter_upper_bound(s0));
        let mut i = 0;
        loop {
            /*@
            inv thread_token(t)
                &*& *iter |-> ?si &*& <I>.own(t, si)
                &*& (&array as *std::mem::MaybeUninit<T>)[..int_of_const(typeid(N))] |-> ?elems
                &*& 0 <= i &*& i <= int_of_const(typeid(N))
                &*& foreach(take(i, elems), std::mem::maybe_uninit_init_own::<T>(t))
                &*& upper_bound_inv(<I>.iter_upper_bound(s0), <I>.iter_upper_bound(si), i) == true;
            @*/
            if !(i < N) {
                break;
            }
            //@ close iter::next_pre::<I>(t, si, iter::next_plain);
            let opt = iter.next();
            //@ open iter::next_post::<I, T>(t, si, _, iter::next_plain, opt);
            //@ open <std::option::Option<T>>.own(t, opt);
            match opt {
                Some(x) => {
                    //@ assert *iter |-> ?s_next;
                    //@ upper_bound_inv_step(<I>.iter_upper_bound(s0), <I>.iter_upper_bound(si), <I>.iter_upper_bound(s_next), i);
                    unsafe { array.get_unchecked_mut(i) }.write(x);
                    /*@ {
                    close array((&array as *std::mem::MaybeUninit<T>) + i, int_of_const(typeid(N)) - i, cons(std::mem::MaybeUninit::new(x), drop(i + 1, elems)));
                    array_join(&array as *std::mem::MaybeUninit<T>);
                    take_update_at_arr::<std::mem::MaybeUninit<T>>(elems, i, std::mem::MaybeUninit::new(x));
                    close std::mem::maybe_uninit_init_own::<T>(t)(std::mem::MaybeUninit::new(x));
                    close foreach(nil, std::mem::maybe_uninit_init_own::<T>(t));
                    close foreach(cons(std::mem::MaybeUninit::new(x), nil), std::mem::maybe_uninit_init_own::<T>(t));
                    foreach_append(take(i, elems), cons(std::mem::MaybeUninit::new(x), nil));
                    } @*/
                    i += 1;
                }
                None => break,
            }
        }
        if i < N {
            //@ assert (&array as *std::mem::MaybeUninit<T>)[..int_of_const(typeid(N))] |-> ?elems_e;
            //@ array_to_Array::<std::mem::MaybeUninit<T>, N>(&array);
            //@ std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit<T>, N>(elems_e);
            let it = unsafe { IntoIter::new_unchecked(array, 0..i) };
            //@ upper_bound_chunk_err::<[T; N], IntoIter<T, N>>(<I>.iter_upper_bound(s0), int_of_const(typeid(N)), it);
            //@ close <std::result::Result<[T; N], IntoIter<T, N>>>.own(t, std::result::Result::Err(it));
            return Err(it);
        }
        //@ assert *iter |-> ?s_end;
        //@ assert (&array as *std::mem::MaybeUninit<T>)[..int_of_const(typeid(N))] |-> ?elems_f;
        //@ take_all_eq_arr::<std::mem::MaybeUninit<T>>(elems_f, int_of_const(typeid(N)));
        //@ array_to_Array::<std::mem::MaybeUninit<T>, N>(&array);
        //@ std::mem::Array_elems_Array_of_elems::<std::mem::MaybeUninit<T>, N>(elems_f);
        let res_arr = unsafe { MaybeUninit::array_assume_init(array) };
        //@ upper_bound_inv_done_ok::<[T; N], IntoIter<T, N>>(<I>.iter_upper_bound(s0), <I>.iter_upper_bound(s_end), int_of_const(typeid(N)), std::result::Result::Ok(res_arr));
        //@ close Array_own::<T, N>()(t, res_arr);
        //@ close <std::result::Result<[T; N], IntoIter<T, N>>>.own(t, std::result::Result::Ok(res_arr));
        Ok(res_arr)
    }
}

pub mod iter {
    use crate::array;
    use crate::num::NonZero;
    use crate::ops::{ControlFlow, NeverShortCircuit, Range, Try};

    macro_rules! impl_fold_via_try_fold {
        (fold -> try_fold) => {
            impl_fold_via_try_fold! { @internal fold -> try_fold }
        };
        (rfold -> try_rfold) => {
            impl_fold_via_try_fold! { @internal rfold -> try_rfold }
        };
        (spec_fold -> spec_try_fold) => {
            impl_fold_via_try_fold! { @internal spec_fold -> spec_try_fold }
        };
        (spec_rfold -> spec_try_rfold) => {
            impl_fold_via_try_fold! { @internal spec_rfold -> spec_try_rfold }
        };
        (@internal $fold:ident -> $try_fold:ident) => {
            #[inline]
            fn $fold<AAA, FFF>(mut self, init: AAA, fold: FFF) -> AAA
            where
                FFF: FnMut(AAA, Self::Item) -> AAA,
            {
                use crate::ops::NeverShortCircuit;

                self.$try_fold(init, NeverShortCircuit::wrap_mut_2(fold)).0
            }
        };
    }

    /*@
    fix tra_size<I>(it: I) -> usize { std::iter::tra_size(it) }
    fix iter_size_hint<I>(it: I) -> (usize, std::option::Option<usize>) { std::iter::iter_size_hint(it) }

    pred tra_slot<I>(t: thread_id_t, id: usize, idx: i32) =
        std::iter::tra_slot::<I>(t, id, idx);

    pred tra_slots<I>(t: thread_id_t, id: usize, lo: i32, hi: i32) =
        if lo < hi {
            tra_slot::<I>(t, id, lo) &*& tra_slots::<I>(t, id, lo + 1, hi)
        } else {
            true
        };

    lem tra_slots_from_std<I>(t: thread_id_t, id: usize, lo: i32, hi: i32)
        req std::iter::tra_slots::<I>(t, id, lo, hi) &*& lo <= hi;
        ens tra_slots::<I>(t, id, lo, hi);
    {
        if lo == hi {
            open std::iter::tra_slots::<I>(t, id, lo, hi);
            close tra_slots::<I>(t, id, lo, hi);
        } else {
            open std::iter::tra_slots::<I>(t, id, lo, hi);
            close tra_slot::<I>(t, id, lo);
            tra_slots_from_std::<I>(t, id, lo + 1, hi);
            close tra_slots::<I>(t, id, lo, hi);
        }
    }

    lem open_tra_own<I>(t: thread_id_t, it: I)
        req [_]std::iter::trusted_random_access::<I>() &*& <I>.own(t, it);
        ens std::iter::tra_active::<I>(t, it, ?id, tra_size(it))
            &*& 0 <= tra_size(it) &*& tra_size(it) <= usize::MAX
            &*& tra_slots::<I>(t, id, 0, tra_size(it));
    {
        std::iter::open_tra_own::<I>(t, it);
        assert std::iter::tra_active::<I>(t, it, ?id, _);
        tra_slots_from_std::<I>(t, id, 0, tra_size(it));
    }

    lem tra_slots_split_last<I>(t: thread_id_t, id: usize, lo: i32, hi: i32)
        req tra_slots::<I>(t, id, lo, hi) &*& lo < hi;
        ens tra_slots::<I>(t, id, lo, hi - 1) &*& tra_slot::<I>(t, id, hi - 1);
    {
        open tra_slots::<I>(t, id, lo, hi);
        if lo + 1 == hi {
            open tra_slots::<I>(t, id, hi, hi);
            close tra_slots::<I>(t, id, lo, lo);
        } else {
            tra_slots_split_last::<I>(t, id, lo + 1, hi);
            close tra_slots::<I>(t, id, lo, hi - 1);
        }
    }

    lem tra_slots_split_at<I>(t: thread_id_t, id: usize, lo: i32, mid: i32, hi: i32)
        req tra_slots::<I>(t, id, lo, hi) &*& lo <= mid &*& mid <= hi;
        ens tra_slots::<I>(t, id, lo, mid) &*& tra_slots::<I>(t, id, mid, hi);
    {
        if lo == mid {
            close tra_slots::<I>(t, id, lo, lo);
        } else {
            open tra_slots::<I>(t, id, lo, hi);
            tra_slots_split_at::<I>(t, id, lo + 1, mid, hi);
            close tra_slots::<I>(t, id, lo, mid);
        }
    }

    lem tra_slots_discard<I>(t: thread_id_t, id: usize, lo: i32, hi: i32)
        req tra_slots::<I>(t, id, lo, hi) &*& lo <= hi;
        ens true;
    {
        if lo == hi {
            open tra_slots::<I>(t, id, lo, hi);
        } else {
            open tra_slots::<I>(t, id, lo, hi);
            open tra_slot::<I>(t, id, lo);
            std::iter::tra_slot_discard::<I>(t, id, lo);
            tra_slots_discard::<I>(t, id, lo + 1, hi);
        }
    }

    lem tra_slots_send<I>(t0: thread_id_t, t1: thread_id_t, id: usize, lo: i32, hi: i32)
        req tra_slots::<I>(t0, id, lo, hi) &*& lo <= hi;
        ens tra_slots::<I>(t1, id, lo, hi);
    {
        if lo == hi {
            open tra_slots::<I>(t0, id, lo, hi);
            close tra_slots::<I>(t1, id, lo, hi);
        } else {
            open tra_slots::<I>(t0, id, lo, hi);
            open tra_slot::<I>(t0, id, lo);
            std::iter::tra_slot_send::<I>(t0, t1, id, lo);
            close tra_slot::<I>(t1, id, lo);
            tra_slots_send::<I>(t0, t1, id, lo + 1, hi);
            close tra_slots::<I>(t1, id, lo, hi);
        }
    }

    lem tra_slots_mono<I0, I1>(t: thread_id_t, id: usize, lo: i32, hi: i32)
        req tra_slots::<I0>(t, id, lo, hi) &*& is_subtype_of::<I0, I1>() == true &*& lo <= hi;
        ens tra_slots::<I1>(t, id, lo, hi);
    {
        if lo == hi {
            open tra_slots::<I0>(t, id, lo, hi);
            close tra_slots::<I1>(t, id, lo, hi);
        } else {
            open tra_slots::<I0>(t, id, lo, hi);
            open tra_slot::<I0>(t, id, lo);
            std::iter::tra_slot_mono::<I0, I1>(t, id, lo);
            close tra_slot::<I1>(t, id, lo);
            tra_slots_mono::<I0, I1>(t, id, lo + 1, hi);
            close tra_slots::<I1>(t, id, lo, hi);
        }
    }

    // Modes of `Iterator::next`. `next_plain` is the safe use. `next_counted(n)` takes the iterator as a
    // `<I>.trusted_len_owned` token with `n >= 1` (see `std_extra.rsspec`); by the `TrustedLen` contract the
    // call returns `Some` and leaves a token for `n - 1`.
    inductive next_mode = next_plain | next_counted(i32);

    // For matching on a `next_mode` outside this module.
    fix next_mode_counted(m: next_mode) -> bool { match m { next_plain => false, next_counted(n) => true } }
    fix next_mode_count(m: next_mode) -> i32 { match m { next_plain => 0, next_counted(n) => n } }

    pred next_pre<I>(t: thread_id_t, s0: I, m: next_mode) =
        match m {
            next_plain => <I>.own(t, s0),
            next_counted(n) => <I>.trusted_len_owned(t, s0, n) &*& 1 <= n
        };

    pred next_post<I, T>(t: thread_id_t, s0: I, s1: I, m: next_mode, r: std::option::Option<T>) =
        match m {
            next_plain =>
                <I>.own(t, s1) &*&
                match r {
                    Option::None => true,
                    Option::Some(v) => array::upper_bound_step(<I>.iter_upper_bound(s0), <I>.iter_upper_bound(s1)) == true
                },
            next_counted(n) =>
                <I>.trusted_len_owned(t, s1, n - 1) &*&
                match r {
                    Option::None => false,
                    Option::Some(v) => true
                }
        };

    pred next_back_pre<I>(t: thread_id_t, s: I, is_tra: bool, id: usize, sz: usize) =
        if !is_tra {
            <I>.own(t, s)
        } else {
            std::iter::tra_active::<I>(t, s, id, sz) &*& 0 < sz &*& sz <= usize::MAX &*& tra_slot::<I>(t, id, sz - 1)
        };

    pred next_back_post<I>(t: thread_id_t, s: I, is_tra: bool, id: usize, sz: usize) =
        if !is_tra {
            <I>.own(t, s)
        } else {
            std::iter::tra_active::<I>(t, s, id, sz - 1)
        };
    @*/

    pub trait Iterator {
        type Item;

        fn next(&mut self) -> Option<Self::Item>;
        //@ req thread_token(?t) &*& *self |-> ?s0 &*& iter::next_pre::<Self>(t, s0, ?m);
        //@ ens thread_token(t) &*& *self |-> ?s1 &*& iter::next_post::<Self, <Self as iter::Iterator>::Item>(t, s0, s1, m, result) &*& <std::option::Option< <Self as iter::Iterator>::Item>>.own(t, result);
        //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1);
        /*@
        safety_proof {
            close iter::next_pre::<Self>(_t, _v0_self, iter::next_plain);
            let result = call();
            open iter::next_post::<Self, <Self as iter::Iterator>::Item>(_t, _v0_self, _, iter::next_plain, result);
        }
        @*/

        fn size_hint(&self) -> (usize, Option<usize>);
        //@ req thread_token(?t) &*& [_](<Self>.share(?k, t, self)) &*& [?q]lifetime_token(k);
        //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& [_](<Self>.size_hint_post(k, t, ref_origin(self), result)) &*& 0 <= result.0 &*& result.0 <= usize::MAX &*& <(usize, std::option::Option<usize>)>.own(t, result);
        //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);

        fn count(self) -> usize
        where
            Self: Sized,
        {
            self.fold(0, |count, _| count + 1)
        }

        fn last(self) -> Option<Self::Item>
        where
            Self: Sized,
        {
            self.fold(None, |_, x| Some(x))
        }

        fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>>
        //@ req thread_token(?t) &*& *self |-> ?s0 &*& <Self>.own(t, s0) &*& 0 <= n &*& n <= usize::MAX;
        //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
        //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1);
        {
            let r = 0..n;
            let mut r_iter = std::iter::IntoIterator::into_iter(r);
            loop {
                //@ inv r_iter |-> ?r_iter_ &*& 0 <= r_iter_.start &*& r_iter_.start <= r_iter_.end &*& r_iter_.end == n &*& thread_token(t) &*& *self |-> ?si &*& <Self>.own(t, si);
                let r_iter_ref = &mut r_iter;
                match std::iter::Iterator::next(r_iter_ref) {
                    None => break,
                    Some(i) => {
                        //@ close iter::next_pre::<Self>(t, si, iter::next_plain);
                        let opt = self.next();
                        //@ open iter::next_post::<Self, <Self as iter::Iterator>::Item>(t, si, _, iter::next_plain, opt);
                        //@ open <std::option::Option< <Self as iter::Iterator>::Item>>.own(t, opt);
                        if let Some(v) = opt {
                            std::mem::drop(v);
                        } else {
                            let rem = unsafe { NonZero::new_unchecked(n - i) };
                            //@ std::num::close_NonZero_usize_own(t, rem);
                            let res = Err(rem);
                            //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, res);
                            return res;
                        }
                    }
                }
            }
            let ok = Ok(());
            //@ close_tuple_0_own(t);
            //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, ok);
            ok
        }

        fn nth(&mut self, n: usize) -> Option<Self::Item> {
            self.advance_by(n).ok()?;
            self.next()
        }

        fn by_ref<'a>(&'a mut self) -> &'a mut Self
        where
            Self: Sized,
        //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <&'a mut Self>.own(t, self);
        //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <&'a mut Self>.own(t, result);
        //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
        {
            self
        }

        fn map<B, F>(self, f: F) -> adapters::map::Map<Self, F>
        where
            Self: Sized,
            F: FnMut(Self::Item) -> B,
        {
            adapters::map::Map::new(self, f)
        }

        fn take(self, n: usize) -> adapters::take::Take<Self>
        where
            Self: Sized,
        //@ req thread_token(?t) &*& <Self>.own(t, self) &*& 0 <= n &*& n <= usize::MAX;
        //@ ens thread_token(t) &*& <iter::adapters::take::Take<Self>>.own(t, result) &*& result.n == n;
        //@ on_unwind_ens thread_token(t);
        {
            adapters::take::Take::new(self, n)
        }

        fn copied<'a, T: 'a>(self) -> adapters::copied::Copied<Self>
        where
            Self: Sized + Iterator<Item = &'a T>,
            T: Copy,
        {
            adapters::copied::Copied::new(self)
        }

        fn rev(self) -> Rev<Self>
        where
            Self: Sized + DoubleEndedIterator,
        //@ req thread_token(?t) &*& <Self>.own(t, self);
        //@ ens thread_token(t) &*& <iter::Rev<Self>>.own(t, result);
        //@ on_unwind_ens thread_token(t);
        {
            let res = Rev { iter: self };
            //@ close <iter::Rev<Self>>.own(t, res);
            res
        }

        // Note: `0 < int_of_const(typeid(N))` documents the live upstream Rust stdlib UB
        // in `Filter::next_chunk_dropless::<0>` and `FilterMap::next_chunk::<0>`
        // (https://github.com/rust-lang/rust/issues/153803). `Copied::spec_next_chunk`
        // is verified separately for all `N >= 0` including `N == 0`.
        fn next_chunk<const N: usize>(
            &mut self,
        ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>>
        where
            Self: Sized,
        //@ req thread_token(?t) &*& 0 < int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= usize::MAX &*& *self |-> ?s0 &*& <Self>.own(t, s0);
        //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::result::Result<[<Self as iter::Iterator>::Item; N], array::IntoIter< <Self as iter::Iterator>::Item, N>>>.own(t, result) &*& array::upper_bound_chunk_res(<Self>.iter_upper_bound(s0), int_of_const(typeid(N)), result) == true;
        //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1);
        {
            array::iter_next_chunk_inner(self)
        }

        fn try_fold<B, F, R>(&mut self, init: B, mut f: F) -> R
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> R,
            R: Try<Output = B>,
        {
            let mut accum = init;
            while let Some(x) = self.next() {
                accum = f(accum, x)?;
            }
            try { accum }
        }

        // Higher-order short-circuiting specification for `Iterator::try_for_each`.
        // Caveats (TRUSTED-BASE.md §6 items 2 and 11): it assumes that the iterator does not invoke `f` again after
        // `f` returns a break value (a custom `Iterator::try_for_each` override that does triggers UB in core's
        // `Filter`/`FilterMap`), and it is sound only when `is_cont` is the continue test of `R::branch` (it is
        // `ops::cf_is_continue` with `R = ops::ControlFlow<(), ()>` at both uses; `verify.sh` pins them).
        fn try_for_each<F, R>(&mut self, mut f: F) -> R
        where
            Self: Sized,
            F: FnMut(Self::Item) -> R,
            R: Try<Output = ()>,
        //@ req thread_token(?t) &*& *self |-> ?s0 &*& <Self>.own(t, s0) &*& [_]std::iter::is_TryForEachFn::<'static, F, <Self as iter::Iterator>::Item, R>(?cl_fn, ?is_cont, ?loop_inv, ?brk) &*& std::verifast::closure_fn::<F>(f, cl_fn) &*& loop_inv(t, f);
        //@ ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& if is_cont(result) { exists::<F>(?f1) &*& loop_inv(t, f1) } else { exists::<F>(?f1) &*& brk(t, f1, result) };
        //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& <Self>.own(t, s1);
        {
            //@ let k_ad = begin_lifetime();
            //@ close_full_borrow_content::<Self>(t, self);
            //@ borrow(k_ad, <Self>.full_borrow_content(t, self));
            let mut adapter = StdIterAdapter(self as *mut Self);
            //@ close <StdIterAdapter<Self>>.own(t, StdIterAdapter::<Self> { 0: self });
            let r = try_for_each_adapter::<StdIterAdapter<Self>, Self, F, R>(&mut adapter, f);
            //@ leak <StdIterAdapter<Self>>.own(t, _);
            //@ end_lifetime(k_ad);
            //@ borrow_end(k_ad, <Self>.full_borrow_content(t, self));
            //@ open_full_borrow_content::<Self>(t, self);
            r
        }

        fn fold<B, F>(mut self, init: B, mut f: F) -> B
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> B,
        {
            let mut accum = init;
            while let Some(x) = self.next() {
                accum = f(accum, x);
            }
            accum
        }

        fn for_each<F>(self, mut f: F)
        where
            Self: Sized,
            F: FnMut(Self::Item),
        {
            self.fold((), move |(), x| f(x))
        }

        fn find<P>(&mut self, mut predicate: P) -> Option<Self::Item>
        where
            Self: Sized,
            P: FnMut(&Self::Item) -> bool,
        {
            while let Some(x) = self.next() {
                if predicate(&x) {
                    return Some(x);
                }
            }
            None
        }

        fn find_map<B, F>(&mut self, mut f: F) -> Option<B>
        where
            Self: Sized,
            F: FnMut(Self::Item) -> Option<B>,
        {
            while let Some(x) = self.next() {
                if let Some(y) = f(x) {
                    return Some(y);
                }
            }
            None
        }

        fn sum(self) -> usize
        where
            Self: Sized + Iterator<Item = usize>,
        {
            self.fold(0, |a, b| a + b)
        }

        unsafe fn __iterator_get_unchecked(&mut self, _idx: usize) -> Self::Item
        where
            Self: TrustedRandomAccessNoCoerce,
        //@ req thread_token(?t) &*& *self |-> ?s0 &*& std::iter::tra_active::<Self>(t, s0, ?id, ?sz) &*& 0 <= _idx &*& _idx < sz &*& sz <= usize::MAX &*& tra_slot::<Self>(t, id, _idx);
        //@ ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<Self>(t, s1, id, sz) &*& < <Self as iter::Iterator>::Item>.own(t, result);
        //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& std::iter::tra_active::<Self>(t, s1, id, sz);
        {
            unreachable!("Always specialized");
        }
    }

    impl<I: Iterator + ?Sized> Iterator for &mut I {
        type Item = I::Item;
        fn next(&mut self) -> Option<I::Item> {
            (**self).next()
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            (**self).size_hint()
        }
    }

    pub trait DoubleEndedIterator: Iterator {
        fn next_back(&mut self) -> Option<Self::Item>;
        //@ req thread_token(?t) &*& *self |-> ?s0 &*& iter::next_back_pre::<Self>(t, s0, ?is_tra, ?id, ?sz);
        //@ ens thread_token(t) &*& *self |-> ?s1 &*& iter::next_back_post::<Self>(t, s1, is_tra, id, sz) &*& <std::option::Option< <Self as iter::Iterator>::Item>>.own(t, result);
        //@ on_unwind_ens thread_token(t) &*& *self |-> ?s1 &*& iter::next_back_post::<Self>(t, s1, is_tra, id, sz);
        /*@
        safety_proof {
            close iter::next_back_pre::<Self>(_t, _v0_self, false, 0, 0);
            let result = call();
            open iter::next_back_post::<Self>(_t, _, false, 0, 0);
        }
        @*/

        fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
            for i in 0..n {
                if self.next_back().is_none() {
                    return Err(unsafe { NonZero::new_unchecked(n - i) });
                }
            }
            Ok(())
        }

        fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
            self.advance_back_by(n).ok()?;
            self.next_back()
        }

        fn try_rfold<B, F, R>(&mut self, init: B, mut f: F) -> R
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> R,
            R: Try<Output = B>,
        {
            let mut accum = init;
            while let Some(x) = self.next_back() {
                accum = f(accum, x)?;
            }
            try { accum }
        }

        fn rfold<B, F>(mut self, init: B, mut f: F) -> B
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> B,
        {
            let mut accum = init;
            while let Some(x) = self.next_back() {
                accum = f(accum, x);
            }
            accum
        }

        fn rfind<P>(&mut self, mut predicate: P) -> Option<Self::Item>
        where
            Self: Sized,
            P: FnMut(&Self::Item) -> bool,
        {
            while let Some(x) = self.next_back() {
                if predicate(&x) {
                    return Some(x);
                }
            }
            None
        }

        fn next_chunk_back<const N: usize>(
            &mut self,
        ) -> Result<[Self::Item; N], array::IntoIter<Self::Item, N>>
        where
            Self: Sized,
        {
            let mut res = array::iter_next_chunk(&mut self.by_ref().rev())?;
            res.reverse();
            Ok(res)
        }
    }

    impl<I: DoubleEndedIterator + ?Sized> DoubleEndedIterator for &mut I {
        fn next_back(&mut self) -> Option<I::Item> {
            (**self).next_back()
        }
    }

    pub trait ExactSizeIterator: Iterator + Sized {
        fn len(&self) -> usize
        //@ req thread_token(?t) &*& [_](<Self>.share(?k, t, self)) &*& [_]frac_borrow(k, ref_initialized_(self)) &*& [?q]lifetime_token(k);
        //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& [_](<Self>.size_hint_post(k, t, ref_origin(self), ?h)) &*& result == h.0 &*& 0 <= result &*& result <= usize::MAX;
        //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);
        {
            let sh = self.size_hint();
            //@ std::marker::open_tuple_2_own::<usize, std::option::Option<usize>>(t, sh);
            let (lower, upper) = sh;
            //@ open <std::option::Option<usize>>.own(t, upper);
            match upper {
                Some(u) => {
                    if u == lower {
                        lower
                    } else {
                        panic!("ExactSizeIterator::len mismatch")
                    }
                }
                None => panic!("ExactSizeIterator::len mismatch"),
            }
        }

        fn is_empty(&self) -> bool {
            self.len() == 0
        }
    }

    impl<I: ExactSizeIterator> ExactSizeIterator for &mut I {
        fn len(&self) -> usize {
            (**self).len()
        }
    }

    pub trait FusedIterator: Iterator {}

    pub trait IntoIterator {
        type Item;
        type IntoIter: Iterator<Item = Self::Item>;
        fn into_iter(self) -> Self::IntoIter;
    }

    impl<I: Iterator> IntoIterator for I {
        type Item = I::Item;
        type IntoIter = I;
        fn into_iter(self) -> I {
            self
        }
    }

    #[rustc_specialization_trait]
    #[unstable(feature = "trusted_len", issue = "37572")]
    pub unsafe trait TrustedLen: Iterator {}

    #[rustc_specialization_trait]
    #[unstable(issue = "none", feature = "trusted_fused")]
    pub unsafe trait TrustedFused {}

    #[unstable(issue = "none", feature = "inplace_iteration")]
    pub unsafe trait SourceIter {
        type Source;
        unsafe fn as_inner(&mut self) -> &mut Self::Source;
    }

    #[unstable(issue = "none", feature = "inplace_iteration")]
    pub unsafe trait InPlaceIterable {
        const EXPAND_BY: Option<NonZero<usize>>;
        const MERGE_BY: Option<NonZero<usize>>;
    }

    pub(crate) struct StdIterAdapter<I>(*mut I);

    /*@
    pred<I> <StdIterAdapter<I>>.own(t, s) = full_borrow(?k, <I>.full_borrow_content(t, s.0));
    @*/

    impl<I: Iterator> std::iter::Iterator for StdIterAdapter<I> {
        type Item = I::Item;

        #[inline]
        fn next(&mut self) -> Option<Self::Item> {
            unsafe { (&mut *self.0).next() }
        }
    }

    #[inline]
    fn try_for_each_adapter<A, I, F, R>(adapter: &mut A, f: F) -> R
    where
        I: Iterator,
        A: std::iter::Iterator<Item = I::Item>,
        F: FnMut(I::Item) -> R,
        R: Try<Output = ()>,
    //@ req thread_token(?t) &*& *adapter |-> ?a0 &*& <A>.own(t, a0) &*& [_]std::iter::is_TryForEachFn::<'static, F, <I as iter::Iterator>::Item, R>(?cl_fn, ?is_cont, ?loop_inv, ?brk) &*& std::verifast::closure_fn::<F>(f, cl_fn) &*& loop_inv(t, f);
    //@ ens thread_token(t) &*& *adapter |-> ?a1 &*& <A>.own(t, a1) &*& if is_cont(result) { exists::<F>(?f1) &*& loop_inv(t, f1) } else { exists::<F>(?f1) &*& brk(t, f1, result) };
    //@ on_unwind_ens thread_token(t) &*& *adapter |-> ?a1 &*& <A>.own(t, a1);
    {
        std::iter::Iterator::try_for_each(adapter, f)
    }

    pub struct Rev<T> {
        iter: T,
    }

    /*@
    pred<T> <Rev<T>>.own(t, s) = <T>.own(t, s.iter);

    lem Rev_drop<T>()
        req Rev_own::<T>(?t, ?s);
        ens <T>.own(t, s.iter);
    {
        open Rev_own::<T>(t, s);
    }

    lem Rev_own_mono<T0, T1>()
        req type_interp::<T0>() &*& type_interp::<T1>() &*& Rev_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
        ens type_interp::<T0>() &*& type_interp::<T1>() &*& Rev_own::<T1>(t, Rev::<T1> { iter: upcast(v.iter) });
    {
        open Rev_own::<T0>(t, v);
        own_mono::<T0, T1>(t, v.iter);
        close Rev_own::<T1>(t, Rev::<T1> { iter: upcast(v.iter) });
    }

    lem Rev_send<T>(t1: thread_id_t)
        req type_interp::<T>() &*& is_Send(typeid(Rev<T>)) == true &*& Rev_own::<T>(?t0, ?v);
        ens type_interp::<T>() &*& Rev_own::<T>(t1, v);
    {
        open Rev_own::<T>(t0, v);
        Send::send::<T>(t0, t1, v.iter);
        close Rev_own::<T>(t1, v);
    }
    @*/

    impl<I: DoubleEndedIterator> Iterator for Rev<I> {
        type Item = I::Item;
        fn next(&mut self) -> Option<I::Item> {
            self.iter.next_back()
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            self.iter.size_hint()
        }
    }

    impl<I: DoubleEndedIterator> DoubleEndedIterator for Rev<I> {
        fn next_back(&mut self) -> Option<I::Item> {
            self.iter.next()
        }
    }

    impl<I: DoubleEndedIterator + ExactSizeIterator> ExactSizeIterator for Rev<I> {
        fn len(&self) -> usize {
            self.iter.len()
        }
    }

    pub struct FromFn<F>(F);

    pub fn from_fn<T, F: FnMut() -> Option<T>>(f: F) -> FromFn<F> {
        FromFn(f)
    }

    impl<T, F: FnMut() -> Option<T>> Iterator for FromFn<F> {
        type Item = T;
        fn next(&mut self) -> Option<T> {
            (self.0)()
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            (0, None)
        }
    }

    pub struct Repeat<A>(A);

    impl<A: Clone> Iterator for Repeat<A> {
        type Item = A;
        fn next(&mut self) -> Option<A> {
            Some(self.0.clone())
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            (usize::MAX, None)
        }
    }

    pub struct RepeatWith<F>(F);

    impl<A, F: FnMut() -> A> Iterator for RepeatWith<F> {
        type Item = A;
        fn next(&mut self) -> Option<A> {
            Some((self.0)())
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            (usize::MAX, None)
        }
    }

    impl<'a, T> Iterator for crate::slice::Iter<'a, T> {
        type Item = &'a T;
        fn next(&mut self) -> Option<&'a T> {
            std::iter::Iterator::next(self)
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            std::iter::Iterator::size_hint(self)
        }
        fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
            std::iter::Iterator::advance_by(self, n)
        }
    }

    impl<'a, T> DoubleEndedIterator for crate::slice::Iter<'a, T> {
        fn next_back(&mut self) -> Option<&'a T> {
            std::iter::DoubleEndedIterator::next_back(self)
        }
    }

    impl<'a, T> ExactSizeIterator for crate::slice::Iter<'a, T> {
        fn len(&self) -> usize {
            std::iter::ExactSizeIterator::len(self)
        }
    }

    unsafe impl<'a, T> TrustedLen for crate::slice::Iter<'a, T> {}

    macro_rules! impl_range_iter {
        ($($t:ty)*) => ($(
            impl Iterator for Range<$t> {
                type Item = $t;
                fn next(&mut self) -> Option<$t> {
                    if self.start < self.end {
                        let v = self.start;
                        self.start += 1;
                        Some(v)
                    } else {
                        None
                    }
                }
                fn size_hint(&self) -> (usize, Option<usize>) {
                    let len = self.end.saturating_sub(self.start) as usize;
                    (len, Some(len))
                }
            }
            impl DoubleEndedIterator for Range<$t> {
                fn next_back(&mut self) -> Option<$t> {
                    if self.start < self.end {
                        self.end -= 1;
                        Some(self.end)
                    } else {
                        None
                    }
                }
            }
            impl ExactSizeIterator for Range<$t> {
                fn len(&self) -> usize {
                    self.end.saturating_sub(self.start) as usize
                }
            }
            impl Iterator for crate::range::RangeIter<$t> {
                type Item = $t;
                fn next(&mut self) -> Option<$t> {
                    self.0.next()
                }
                fn size_hint(&self) -> (usize, Option<usize>) {
                    self.0.size_hint()
                }
            }
            impl DoubleEndedIterator for crate::range::RangeIter<$t> {
                fn next_back(&mut self) -> Option<$t> {
                    self.0.next_back()
                }
            }
            impl ExactSizeIterator for crate::range::RangeIter<$t> {
                fn len(&self) -> usize {
                    self.0.len()
                }
            }
        )*)
    }

    impl_range_iter!(u8 u16 u32 u64 usize);

    pub mod adapters {
        pub mod array_chunks;
        pub mod cloned;
        pub mod copied;
        pub mod enumerate;
        pub mod filter;
        pub mod filter_map;
        pub mod fuse;
        pub mod map;
        pub mod map_windows;
        pub mod skip;
        pub mod step_by;
        pub mod take;
        pub mod zip;

        pub use super::SourceIter;
        pub use zip::{TrustedRandomAccess, TrustedRandomAccessNoCoerce};
    }

    pub use adapters::{TrustedRandomAccess, TrustedRandomAccessNoCoerce};
}
