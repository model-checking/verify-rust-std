#![no_core]
#![rustc_coherence_is_core]
#![allow(
    internal_features,
    dead_code,
    unused_imports,
    unused_variables,
    unused_mut,
    unused_features,
    unreachable_pub,
    missing_docs,
    missing_debug_implementations,
    deprecated
)]
#![feature(
    no_core,
    staged_api,
    rustc_attrs,
    prelude_import,
    negative_impls,
    const_trait_impl,
    const_default,
    const_cmp,
    const_iter,
    const_option_ops,
    const_result_trait_fn,
    const_clone,
    trivial_clone,
    sized_type_properties,
    nonnull_provenance,
    ptr_metadata,
    ptr_cast_array,
    slice_internals,
    slice_ptr_get,
    raw_slice_split,
    slice_index_methods,
    slice_range,
    slice_from_ptr_range,
    trusted_len,
    trusted_random_access,
    trusted_fused,
    inplace_iteration,
    exact_size_is_empty,
    iter_advance_by,
    iter_next_chunk,
    iter_collect_into,
    try_trait_v2,
    core_intrinsics,
    intrinsics,
    ub_checks,
    cfg_ub_checks,
    unboxed_closures,
    fn_traits,
    min_specialization,
    specialization,
    never_type,
    array_into_iter_constructors,
    derive_const,
    stmt_expr_attributes,
    proc_macro_hygiene,
    doc_cfg,
    doc_notable_trait,
    allow_internal_unsafe,
    allow_internal_unstable,
    marker_trait_attr,
    with_negative_coherence,
    strict_provenance_lints,
    maybe_uninit_array_assume_init,
    panic_internals
)]
#![stable(feature = "rust1", since = "1.0.0")]

#[stable(feature = "rust1", since = "1.0.0")]
extern crate core;

#[stable(feature = "rust1", since = "1.0.0")]
pub use core::{cmp, fmt, hint, marker, mem, num, ops, option, ptr, result};

#[stable(feature = "rust1", since = "1.0.0")]
pub mod intrinsics {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::intrinsics::{
        abort, align_of, align_of_val, arith_offset, assume, black_box, caller_location,
        cold_path, compare_bytes, const_eval_select, copy, copy_nonoverlapping, ctlz_nonzero,
        cttz_nonzero, likely, needs_drop, ptr_offset_from, ptr_offset_from_unsigned,
        select_unpredictable, size_of, size_of_val, transmute, transmute_unchecked, type_id,
        type_name, unlikely, unreachable, write_bytes,
    };

    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
    pub const unsafe fn unchecked_sub(x: usize, y: usize) -> usize
    //@ req x >= y;
    //@ ens result == x - y;
    //@ on_unwind_ens false;
    {
        x - y
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod iter {
    use crate::num::NonZero;
    use crate::option::Option;
    use crate::result::Result;
    //@ use std::{open_tuple_2_own, close_tuple_2_own};
    //@ use std::option::{Option::None, Option::Some};

    #[stable(feature = "rust1", since = "1.0.0")]
    pub trait Iterator {
        #[stable(feature = "rust1", since = "1.0.0")]
        type Item;

        #[stable(feature = "rust1", since = "1.0.0")]
        fn next(&mut self) -> Option<Self::Item>;

        #[unstable(feature = "iter_next_chunk", issue = "none")]
        fn next_chunk<const N: usize>(
            &mut self,
        ) -> Result<[Self::Item; N], crate::array::IntoIter<Self::Item, N>>
        where
            Self: Sized,
        {
            crate::array::iter_next_chunk(self)
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn size_hint(&self) -> (usize, Option<usize>);
        //@ req thread_token(?t) &*& [_](<Self>.share(?k, t, self)) &*& [?q]lifetime_token(k);
        //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& [_](<Self>.size_hint_post(k, t, self, result));
        //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);

        #[stable(feature = "rust1", since = "1.0.0")]
        fn count(self) -> usize
        where
            Self: Sized,
        {
            0
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn last(mut self) -> Option<Self::Item>
        where
            Self: Sized,
        {
            let mut last = Option::None;
            while let Option::Some(x) = self.next() {
                last = Option::Some(x);
            }
            last
        }

        #[unstable(feature = "iter_advance_by", issue = "none")]
        fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
            for i in 0..n {
                if self.next().is_none() {
                    return Result::Err(NonZero::new(n - i).unwrap());
                }
            }
            Result::Ok(())
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn nth(&mut self, n: usize) -> Option<Self::Item> {
            self.advance_by(n).ok()?;
            self.next()
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn fold<B, F>(mut self, mut init: B, mut f: F) -> B
        where
            Self: Sized,
            F: FnMut(B, Self::Item) -> B,
        {
            while let Option::Some(x) = self.next() {
                init = f(init, x);
            }
            init
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn for_each<F>(mut self, mut f: F)
        where
            Self: Sized,
            F: FnMut(Self::Item),
        {
            while let Option::Some(x) = self.next() {
                f(x);
            }
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn all<F>(&mut self, mut f: F) -> bool
        where
            Self: Sized,
            F: FnMut(Self::Item) -> bool,
        {
            while let Option::Some(x) = self.next() {
                if !f(x) {
                    return false;
                }
            }
            true
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn any<F>(&mut self, mut f: F) -> bool
        where
            Self: Sized,
            F: FnMut(Self::Item) -> bool,
        {
            while let Option::Some(x) = self.next() {
                if f(x) {
                    return true;
                }
            }
            false
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn find<P>(&mut self, mut predicate: P) -> Option<Self::Item>
        where
            Self: Sized,
            P: FnMut(&Self::Item) -> bool,
        {
            while let Option::Some(x) = self.next() {
                if predicate(&x) {
                    return Option::Some(x);
                }
            }
            Option::None
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn find_map<B, F>(&mut self, mut f: F) -> Option<B>
        where
            Self: Sized,
            F: FnMut(Self::Item) -> Option<B>,
        {
            while let Option::Some(x) = self.next() {
                if let Option::Some(y) = f(x) {
                    return Option::Some(y);
                }
            }
            Option::None
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn position<P>(&mut self, mut predicate: P) -> Option<usize>
        where
            Self: Sized,
            P: FnMut(Self::Item) -> bool,
        {
            let mut i = 0;
            while let Option::Some(x) = self.next() {
                if predicate(x) {
                    return Option::Some(i);
                }
                i += 1;
            }
            Option::None
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn rposition<P>(&mut self, mut predicate: P) -> Option<usize>
        where
            P: FnMut(Self::Item) -> bool,
            Self: Sized + ExactSizeIterator + DoubleEndedIterator,
        {
            let mut i = self.len();
            while let Option::Some(x) = self.next_back() {
                i -= 1;
                if predicate(x) {
                    return Option::Some(i);
                }
            }
            Option::None
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn is_sorted_by<F>(self, _compare: F) -> bool
        where
            Self: Sized,
            F: FnMut(&Self::Item, &Self::Item) -> bool,
        {
            true
        }

        #[unstable(feature = "trusted_random_access", issue = "none")]
        unsafe fn __iterator_get_unchecked(&mut self, _idx: usize) -> Self::Item
        where
            Self: TrustedRandomAccessNoCoerce,
        {
            loop {}
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub trait IntoIterator {
        #[stable(feature = "rust1", since = "1.0.0")]
        type Item;
        #[stable(feature = "rust1", since = "1.0.0")]
        type IntoIter: Iterator<Item = Self::Item>;
        #[stable(feature = "rust1", since = "1.0.0")]
        fn into_iter(self) -> Self::IntoIter;
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub trait DoubleEndedIterator: Iterator {
        #[stable(feature = "rust1", since = "1.0.0")]
        fn next_back(&mut self) -> Option<Self::Item>;

        #[unstable(feature = "iter_advance_by", issue = "none")]
        fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
            for i in 0..n {
                if self.next_back().is_none() {
                    return Result::Err(NonZero::new(n - i).unwrap());
                }
            }
            Result::Ok(())
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        fn nth_back(&mut self, n: usize) -> Option<Self::Item> {
            self.advance_back_by(n).ok()?;
            self.next_back()
        }
    }

    /*@
    pred opt_ref_init<T>(p: *T, has_ri: bool, f: real) =
        if has_ri { [f]ref_initialized(p) } else { f == 0 };

    pred opt_ref_init_cleanup<T>(k: lifetime_t, q: real, has_ri: bool, p: *T) =
        if has_ri { true } else { [?f_sr]ref_initialized(p) &*& close_frac_borrow_token(f_sr, ref_initialized_(p), q, k) &*& [_]frac_borrow(k, ref_initialized_(p)) };

    pred opt_size_hint_post<T>(k: lifetime_t, t: thread_id_t, p: *T, has_ri: bool, r: (usize, std::option::Option<usize>)) =
        if has_ri { [_](<T>.size_hint_post(k, t, p, r)) } else { true };
    @*/

    #[stable(feature = "rust1", since = "1.0.0")]
    pub trait ExactSizeIterator: Iterator + Sized {
        #[stable(feature = "rust1", since = "1.0.0")]
        fn len(&self) -> usize
        where
            Self: Sized,
        //@ req thread_token(?t) &*& [_](<Self>.share(?k, t, self)) &*& [?q]lifetime_token(k) &*& opt_ref_init::<Self>(self, ?has_ri, ?f_ri);
        //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& opt_ref_init::<Self>(self, has_ri, f_ri) &*& opt_size_hint_post::<Self>(k, t, self, has_ri, std_tuple_2_::<usize, std::option::Option<usize>> { 0: result, 1: std::option::Option::Some(result) });
        //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k) &*& opt_ref_init::<Self>(self, has_ri, f_ri);
        /*@
        safety_proof {
            close opt_ref_init::<Self>(self, false, 0);
            let r = call();
            open opt_ref_init::<Self>(self, false, 0);
            open opt_size_hint_post::<Self>(_, _t, self, false, _);
            close usize_own(_t, r);
        }
        @*/
        {
            //@ open opt_ref_init::<Self>(self, has_ri, f_ri);
            /*@
            if has_ri {
                reborrow_ref_::<Self>(self);
            } else {
                produce_type_interp::<Self>();
                let self_ref = precreate_ref(self);
                init_ref_share::<Self>(k, t, self_ref);
                leak type_interp::<Self>();
                open_frac_borrow(k, ref_initialized_(self_ref), q/2);
                open [?f_sr]ref_initialized_::<Self>(self_ref)();
                close opt_ref_init_cleanup::<Self>(k, q/2, false, self_ref);
            }
            @*/
            //@ assert ref_precreated_token(self, ?target_ref);
            //@ if !has_ri { open opt_ref_init_cleanup::<Self>(k, q/2, false, target_ref); }
            let (lower, upper) = Iterator::size_hint(unsafe { &*(self as *const Self) });
            /*@
            if !has_ri {
                assert [?f_sr2]ref_initialized::<Self>(target_ref);
                close [f_sr2]ref_initialized_::<Self>(target_ref)();
                close_frac_borrow(f_sr2, ref_initialized_(target_ref));
            }
            @*/
            //@ close opt_ref_init::<Self>(self, has_ri, f_ri);
            //@ std::open_tuple_2_own::<usize, std::option::Option<usize>>(t, std_tuple_2_::<usize, std::option::Option<usize>> { 0: lower, 1: upper });
            //@ open usize_own(t, lower);
            //@ open <std::option::Option<usize>>.own(t, upper);
            /*@
            {
                match upper {
                    Option::Some(u_g) => { open usize_own(t, u_g); }
                    Option::None => {}
                }
            }
            @*/
            let res = match upper {
                Option::Some(u) => {
                    if u == lower {
                        lower
                    } else {
                        core::panicking::panic("ExactSizeIterator::len mismatch")
                    }
                }
                Option::None => core::panicking::panic("ExactSizeIterator::len mismatch"),
            };
            //@ close opt_size_hint_post::<Self>(k, t, self, has_ri, std_tuple_2_::<usize, std::option::Option<usize>> { 0: res, 1: std::option::Option::Some(res) });
            res
        }

        #[unstable(feature = "exact_size_is_empty", issue = "none")]
        fn is_empty(&self) -> bool {
            self.len() == 0
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub trait FusedIterator: Iterator {}

    #[unstable(feature = "trusted_len", issue = "37572")]
    pub unsafe trait TrustedLen: Iterator {}

    #[unstable(feature = "trusted_random_access", issue = "none")]
    pub unsafe trait TrustedRandomAccess: TrustedRandomAccessNoCoerce {}

    #[unstable(feature = "trusted_random_access", issue = "none")]
    pub unsafe trait TrustedRandomAccessNoCoerce: Sized {
        #[unstable(feature = "trusted_random_access", issue = "none")]
        const MAY_HAVE_SIDE_EFFECT: bool;
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod array {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::array::*;
    #[unstable(feature = "iter_next_chunk", issue = "none")]
    pub fn iter_next_chunk<T, const N: usize>(
        _iter: &mut impl crate::iter::Iterator<Item = T>,
    ) -> core::result::Result<[T; N], core::array::IntoIter<T, N>> {
        loop {}
    }
}

#[unstable(feature = "ub_checks", issue = "none")]
pub mod ub_checks {
    #[unstable(feature = "ub_checks", issue = "none")]
    pub trait Invariant {
        fn is_safe(&self) -> bool {
            true
        }
    }
    #[unstable(feature = "ub_checks", issue = "none")]
    impl<T: ?Sized> Invariant for &T {}
    #[unstable(feature = "ub_checks", issue = "none")]
    impl<T: ?Sized> Invariant for &mut T {}
    #[unstable(feature = "ub_checks", issue = "none")]
    pub fn same_allocation<T: ?Sized>(_a: *const T, _b: *const T) -> bool {
        true
    }
    #[unstable(feature = "ub_checks", issue = "none")]
    pub fn can_dereference<T: ?Sized>(_p: *const T) -> bool {
        true
    }
    #[unstable(feature = "ub_checks", issue = "none")]
    pub fn can_write<T: ?Sized>(_p: *mut T) -> bool {
        true
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod prelude {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::prelude::v1::{
        AsMut, AsRef, Clone, Copy, Debug, Default, Drop, Eq, Fn, FnMut, FnOnce, From, Hash, Into,
        None, Ok, Err, Option, Ord, PartialEq, PartialOrd, Result, Send, Sized, Some, Sync, Unpin,
        align_of, align_of_val, assert, assert_eq, assert_ne, cfg, cfg_select, column,
        compile_error, concat, debug_assert, debug_assert_eq, debug_assert_ne, derive,
        derive_const, drop, file, format_args, include, include_bytes, include_str, line, matches,
        module_path, option_env, panic, size_of, size_of_val, stringify, todo, unimplemented,
        unreachable, write, writeln,
    };
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::prelude::rust_2024::{FromIterator, Future, IntoFuture, TryFrom, TryInto};
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use crate::iter::{DoubleEndedIterator, ExactSizeIterator, IntoIterator, Iterator};
}

#[prelude_import]
#[stable(feature = "rust1", since = "1.0.0")]
pub use prelude::*;

#[stable(feature = "rust1", since = "1.0.0")]
pub mod slice {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::slice::{from_raw_parts, from_raw_parts_mut};

    #[stable(feature = "rust1", since = "1.0.0")]
    pub mod iter;

    #[stable(feature = "rust1", since = "1.0.0")]
    impl<T> [T] {
        #[stable(feature = "rust1", since = "1.0.0")]
        #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
        pub const fn iter<'a>(&'a self) -> iter::Iter<'a, T>
        //@ req thread_token(?t) &*& [_](<[T]>.share('a, t, self));
        //@ ens thread_token(t) &*& Iter_own_len::<'a, T>(t, result, self.len());
        //@ on_unwind_ens false;
        /*@
        safety_proof {
            let result = call();
            open Iter_own_len::<'a, T>(_t, result, self.len());
            close_Iter_own_with_len::<'a, T>(_t, result, self.len());
        }
        @*/
        {
            iter::Iter::new/*@::<'a, T>@*/(self)
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        #[rustc_const_stable(feature = "rust1", since = "1.0.0")]
        pub const fn iter_mut(&mut self) -> iter::IterMut<'_, T> {
            iter::IterMut::new(self)
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    impl<'a, T> crate::iter::Iterator for core::slice::Windows<'a, T> {
        type Item = &'a [T];
        fn next(&mut self) -> Option<&'a [T]> {
            core::iter::Iterator::next(self)
        }
        fn size_hint(&self) -> (usize, Option<usize>) {
            core::iter::Iterator::size_hint(self)
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    impl<'a, T> crate::iter::DoubleEndedIterator for core::slice::Windows<'a, T> {
        fn next_back(&mut self) -> Option<&'a [T]> {
            core::iter::DoubleEndedIterator::next_back(self)
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    impl<'a, T, const N: usize> crate::iter::IntoIterator for &'a [T; N] {
        type Item = &'a T;
        type IntoIter = iter::Iter<'a, T>;
        fn into_iter(self) -> iter::Iter<'a, T> {
            self.as_slice().iter()
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    impl<'a, T, const N: usize> crate::iter::IntoIterator for &'a mut [T; N] {
        type Item = &'a mut T;
        type IntoIter = iter::IterMut<'a, T>;
        fn into_iter(self) -> iter::IterMut<'a, T> {
            self.as_mut_slice().iter_mut()
        }
    }
}
