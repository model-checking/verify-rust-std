#![no_std]
#![allow(incomplete_features, internal_features, dead_code)]
#![feature(inplace_iteration, proc_macro_hygiene, rustc_attrs)]
#![feature(specialization, staged_api, stmt_expr_attributes, trusted_fused)]
#![cfg_attr(zip_smoke, feature(trusted_len))]
#![stable(feature = "rust1", since = "1.0.0")]

use core::{cmp, fmt, num};

mod iter {
    pub use core::iter::{InPlaceIterable, SourceIter, TrustedFused};

    // The sysroot Iterator uses its own TrustedRandomAccessNoCoerce in this method.
    // Use the corresponding iterator interfaces with the marker defined by this copy.
    pub trait Iterator {
        type Item;
        fn next(&mut self) -> Option<Self::Item>;
        fn size_hint(&self) -> (usize, Option<usize>);
        fn nth(&mut self, n: usize) -> Option<Self::Item>;
        fn fold<Acc, F: FnMut(Acc, Self::Item) -> Acc>(self, init: Acc, f: F) -> Acc;
        unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item
        where
            Self: adapters::zip::TrustedRandomAccessNoCoerce;
    }

    pub trait IntoIterator {
        type Item;
        type IntoIter: Iterator<Item = Self::Item>;
        fn into_iter(self) -> Self::IntoIter;
    }

    pub trait DoubleEndedIterator: Iterator {
        fn next_back(&mut self) -> Option<Self::Item>;
    }

    pub trait ExactSizeIterator: Iterator {
        fn len(&self) -> usize {
            self.size_hint().0
        }
    }

    pub trait FusedIterator: Iterator {}

    // Mirrors `core::iter::TrustedLen` for the local `Iterator` copy so that
    // `Zip<A, B>`'s `SpecFold` specialization resolves to this crate's closed marker.
    #[unstable(feature = "trusted_len", issue = "37572")]
    pub unsafe trait TrustedLen: Iterator {}

    pub mod adapters {
        pub mod zip {
            use super::super::{DoubleEndedIterator, ExactSizeIterator, IntoIterator, Iterator};
            include!("zip.rs");
            #[cfg(zip_smoke)]
            mod smoke {
                include!("smoke.rs");
            }
        }
    }
}
