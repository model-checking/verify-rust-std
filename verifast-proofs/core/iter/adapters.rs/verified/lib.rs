// Crate root for verifying the `__iterator_get_unchecked` functions of library/core/src/iter/adapters (Challenge 16).
// The files iter/adapters/{skip,enumerate,copied,cloned,fuse,map}.rs are copied unchanged. Everything in this file is
// SCAFFOLDING: it supplies the `crate::` items those files use, as re-exports of core's. The module `zip` holds only
// upstream's `try_get_unchecked` and `SpecTrustedRandomAccess` (iter/adapters/zip.rs), with upstream's bodies.

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unused_imports)]
#![allow(unused_features)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(core_intrinsics)]
#![feature(trusted_len)]
#![feature(trusted_random_access)]
#![feature(trusted_fused)]
#![feature(trusted_step)]
#![feature(inplace_iteration)]
#![feature(try_trait_v2)]
#![feature(iter_advance_by)]
#![feature(iter_next_chunk)]
#![feature(exact_size_is_empty)]
#![feature(min_specialization)]
#![feature(sized_type_properties)]
#![feature(maybe_uninit_uninit_array_transpose)]
#![feature(array_into_iter_constructors)]
#![feature(const_trait_impl)]
#![feature(const_default)]
#![feature(const_destruct)]
#![feature(try_blocks)]
#![feature(try_trait_v2_residual)]
#![feature(step_trait)]
#![feature(maybe_uninit_array_assume_init)]
#![stable(feature = "rust1", since = "1.0.0")]

/// core::array, with a stand-in for its crate-private `iter_next_chunk` (out of scope).
mod array {
    pub use core::array::*;
    pub(crate) fn iter_next_chunk<T, const N: usize>(
        iter: &mut impl Iterator<Item = T>,
    ) -> Result<[T; N], IntoIter<T, N>> {
        iter.next_chunk()
    }
}
mod cmp { pub use core::cmp::*; }
mod fmt { pub use core::fmt::*; }
mod intrinsics { pub use core::intrinsics::*; }
mod mem { pub use core::mem::*; }
mod num { pub use core::num::*; }
mod ptr { pub use core::ptr::*; }
mod slice { pub use core::slice::*; }

/// core::range, with a stand-in for `RangeIter`, whose field step_by.rs reads (core-private there). Out of scope.
mod range {
    pub use core::range::*;
    pub use self::stand_in::RangeIter;

    mod stand_in {
        use core::iter::Step;
        use core::ops::Range;

        #[derive(Clone, Debug)]
        pub struct RangeIter<A>(pub(crate) Range<A>);

        impl<A: Step> Iterator for RangeIter<A> {
            type Item = A;
            fn next(&mut self) -> Option<A> {
                self.0.next()
            }
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.0.size_hint()
            }
        }

        impl<A: Step> DoubleEndedIterator for RangeIter<A> {
            fn next_back(&mut self) -> Option<A> {
                self.0.next_back()
            }
        }

        impl<A: Step> ExactSizeIterator for RangeIter<A> where Range<A>: ExactSizeIterator {}
    }
}

/// The trait `Invariant` of this repository's core (ub_checks.rs), which the toolchain's core does not have.
mod ub_checks {
    #[unstable(feature = "ub_checks", issue = "none")]
    pub trait Invariant {
        /// Specify the type's safety invariants
        fn is_safe(&self) -> bool;
    }
}

/// core::ops, with stand-ins for its crate-private items: `ControlFlow` with `from_try` and `into_try`, and
/// `NeverShortCircuit` (ops/control_flow.rs, ops/try_trait.rs; the same bodies, without `const`).
mod ops {
    pub use core::ops::*;
    pub use self::stand_ins::{ControlFlow, NeverShortCircuit};

    mod stand_ins {
        use core::ops::{FromResidual, Residual, Try};

        pub enum ControlFlow<B, C = ()> {
            Continue(C),
            Break(B),
        }

        impl<B, C> Try for ControlFlow<B, C> {
            type Output = C;
            type Residual = ControlFlow<B, !>;
            fn from_output(output: Self::Output) -> Self {
                ControlFlow::Continue(output)
            }
            fn branch(self) -> core::ops::ControlFlow<Self::Residual, Self::Output> {
                match self {
                    ControlFlow::Continue(c) => core::ops::ControlFlow::Continue(c),
                    ControlFlow::Break(b) => core::ops::ControlFlow::Break(ControlFlow::Break(b)),
                }
            }
        }

        impl<B, C> FromResidual<ControlFlow<B, !>> for ControlFlow<B, C> {
            fn from_residual(residual: ControlFlow<B, !>) -> Self {
                match residual {
                    ControlFlow::Break(b) => ControlFlow::Break(b),
                }
            }
        }

        impl<B, C> Residual<C> for ControlFlow<B, !> {
            type TryType = ControlFlow<B, C>;
        }

        impl<R: Try> ControlFlow<R, R::Output> {
            pub(crate) fn from_try(r: R) -> Self {
                match R::branch(r) {
                    core::ops::ControlFlow::Continue(v) => ControlFlow::Continue(v),
                    core::ops::ControlFlow::Break(v) => ControlFlow::Break(R::from_residual(v)),
                }
            }

            pub(crate) fn into_try(self) -> R {
                match self {
                    ControlFlow::Continue(v) => R::from_output(v),
                    ControlFlow::Break(v) => v,
                }
            }
        }

        #[repr(transparent)]
        pub struct NeverShortCircuit<T>(pub T);

        impl<T> NeverShortCircuit<T> {
            pub(crate) fn wrap_mut_1<A, F>(mut f: F) -> impl FnMut(A) -> Self
            where
                F: FnMut(A) -> T,
            {
                move |a| NeverShortCircuit(f(a))
            }

            pub(crate) fn wrap_mut_2<A, B, F>(mut f: F) -> impl FnMut(A, B) -> Self
            where
                F: FnMut(A, B) -> T,
            {
                move |a, b| NeverShortCircuit(f(a, b))
            }
        }

        pub enum NeverShortCircuitResidual {}

        impl<T> Try for NeverShortCircuit<T> {
            type Output = T;
            type Residual = NeverShortCircuitResidual;
            fn branch(self) -> core::ops::ControlFlow<NeverShortCircuitResidual, T> {
                core::ops::ControlFlow::Continue(self.0)
            }
            fn from_output(x: T) -> Self {
                NeverShortCircuit(x)
            }
        }

        impl<T> FromResidual for NeverShortCircuit<T> {
            fn from_residual(never: NeverShortCircuitResidual) -> Self {
                match never {}
            }
        }

        impl<T> Residual<T> for NeverShortCircuitResidual {
            type TryType = NeverShortCircuit<T>;
        }
    }
}

// From iter/mod.rs, upstream's text.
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

mod iter {
    pub use core::iter::{
        FusedIterator, InPlaceIterable, TrustedFused, TrustedLen, TrustedRandomAccess,
        TrustedRandomAccessNoCoerce, TrustedStep, from_fn,
    };

    pub mod adapters {
        pub use core::iter::{SourceIter, TrustedRandomAccess, TrustedRandomAccessNoCoerce};

        // From iter/adapters/zip.rs: upstream's text.
        pub mod zip {
            use core::iter::TrustedRandomAccessNoCoerce;

            /*@

            // The right to call `__iterator_get_unchecked(idx)` once on the iterator at `it`: the conditions of
            // TrustedRandomAccess (zip.rs) for that call, among them `idx < it.size()` and, if the iterator is not Clone,
            // no earlier call with the same `idx`. Nothing is known about it here: no lemma makes or splits one, so a
            // function can only pass on what its caller gave it.
            pred tra_index<I>(it: *I, idx: usize);

            // The rights for the indices `from`, `from + 1`, ..., `to - 1`.
            pred tra_indices<I>(it: *I, from: usize, to: usize) =
                if to <= from { true } else { tra_index::<I>(it, from) &*& tra_indices::<I>(it, from + 1, to) };

            @*/

            pub(in crate::iter::adapters) unsafe fn try_get_unchecked<I>(it: &mut I, idx: usize) -> I::Item
            where
                I: Iterator,
            //@ req thread_token(?t) &*& *it |-> ?v0 &*& tra_index::<I>(it, idx);
            //@ ens thread_token(t) &*& *it |-> ?v1 &*& < <I as std::iter::Iterator>::Item>.own(t, result);
            //@ on_unwind_ens thread_token(t) &*& *it |-> ?v1;
            {
                // SAFETY: the caller must uphold the contract for
                // `Iterator::__iterator_get_unchecked`.
                unsafe { it.try_get_unchecked(idx) }
            }

            unsafe trait SpecTrustedRandomAccess: Iterator {
                /// If `Self: TrustedRandomAccess`, it must be safe to call
                /// `Iterator::__iterator_get_unchecked(self, index)`.
                unsafe fn try_get_unchecked(&mut self, index: usize) -> Self::Item;
                //@ req thread_token(?t) &*& *self |-> ?v0 &*& tra_index::<Self>(self, index);
                //@ ens thread_token(t) &*& *self |-> ?v1 &*& < <Self as std::iter::Iterator>::Item>.own(t, result);
                //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1;
            }

            unsafe impl<I: Iterator> SpecTrustedRandomAccess for I {
                default unsafe fn try_get_unchecked(&mut self, _: usize) -> Self::Item
                //@ req thread_token(?t) &*& *self |-> ?v0 &*& tra_index::<I>(self, ?index);
                //@ ens thread_token(t) &*& *self |-> ?v1 &*& < <I as std::iter::Iterator>::Item>.own(t, result);
                //@ on_unwind_ens thread_token(t) &*& *self |-> ?v1;
                {
                    //@ leak tra_index::<I>(self, index);
                    panic!("Should only be called on TrustedRandomAccess iterators");
                }
            }

            unsafe impl<I: Iterator + TrustedRandomAccessNoCoerce> SpecTrustedRandomAccess for I {
                #[inline]
                unsafe fn try_get_unchecked(&mut self, index: usize) -> Self::Item {
                    // SAFETY: the caller must uphold the contract for
                    // `Iterator::__iterator_get_unchecked`.
                    unsafe { self.__iterator_get_unchecked(index) }
                }
            }
        }

        pub mod cloned;
        pub mod copied;
        pub mod enumerate;
        pub mod fuse;
        pub mod map;
        pub mod skip;
        pub mod step_by;
    }
}
