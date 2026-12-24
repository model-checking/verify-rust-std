#![no_std]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![allow(dead_code)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(allocator_api)]
#![feature(allocator_ext)]
#![feature(lang_items)]
#![feature(specialization)]
#![feature(extend_one)]
#![feature(extend_one_unchecked)]
#![feature(trusted_len)]
#![feature(pattern)]
#![feature(slice_range)]
#![feature(char_internals)]
#![feature(const_trait_impl)]
#![feature(const_default)]
#![feature(const_clone)]
#![feature(const_cmp)]
#![feature(const_convert)]
#![feature(derive_const)]
#![feature(ascii_char)]
#![feature(ascii_char_variants)]
#![feature(fmt_internals)]
#![feature(formatting_options)]
#![feature(str_internals)]
#![feature(slice_internals)]
#![feature(std_internals)]
#![feature(try_with_capacity)]
#![feature(slice_index_methods)]
#![feature(cast_maybe_uninit)]
#![feature(ptr_cast_array)]
#![feature(iter_advance_by)]
#![feature(deref_pure_trait)]
#![feature(unsize)]
#![feature(unsized_fn_params)]
#![feature(string_replace_in_place)]
#![stable(feature = "rust1", since = "1.0.0")]

// Challenge 10 proof crate. `string` is library/alloc/src/string.rs unchanged. It is compiled against a
// private 09-25 sysroot whose alloc has no `String` lang item (see README). The rest of this file is the
// harness stand-in T0 (listed in README.md): alloc's own `ToOwned`, `Cow`, `fmt::format` and
// `str::into_string` name alloc's `String`, so this crate supplies versions that name this crate's `String`.
// None of it is verified (-skip_specless_fns); the design follows PR #725 (v3risec).

extern crate alloc as std;

#[stable(feature = "rust1", since = "1.0.0")]
pub use std::alloc as alloc;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::boxed as boxed;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::collections as collections;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::slice as slice;
#[stable(feature = "rust1", since = "1.0.0")]
pub use std::vec as vec;

// T0a. `ToOwned` and `Cow` as in alloc/src/borrow.rs, reduced to what string.rs uses.
#[stable(feature = "rust1", since = "1.0.0")]
pub mod borrow {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::borrow::{Borrow, BorrowMut};

    #[stable(feature = "rust1", since = "1.0.0")]
    pub trait ToOwned {
        #[stable(feature = "rust1", since = "1.0.0")]
        type Owned: Borrow<Self>;

        #[stable(feature = "rust1", since = "1.0.0")]
        fn to_owned(&self) -> Self::Owned;
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    pub enum Cow<'a, B: ?Sized + 'a>
    where
        B: ToOwned,
    {
        #[stable(feature = "rust1", since = "1.0.0")]
        Borrowed(#[stable(feature = "rust1", since = "1.0.0")] &'a B),
        #[stable(feature = "rust1", since = "1.0.0")]
        Owned(#[stable(feature = "rust1", since = "1.0.0")] <B as ToOwned>::Owned),
    }

    impl<B: ?Sized + ToOwned> Cow<'_, B> {
        #[stable(feature = "rust1", since = "1.0.0")]
        pub fn into_owned(self) -> <B as ToOwned>::Owned {
            match self {
                Cow::Borrowed(borrowed) => borrowed.to_owned(),
                Cow::Owned(owned) => owned,
            }
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    impl<B: ?Sized + ToOwned> core::ops::Deref for Cow<'_, B>
    where
        B::Owned: Borrow<B>,
    {
        type Target = B;

        fn deref(&self) -> &B {
            match *self {
                Cow::Borrowed(borrowed) => borrowed,
                Cow::Owned(ref owned) => owned.borrow(),
            }
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    impl Borrow<str> for crate::string::String {
        fn borrow(&self) -> &str {
            &self[..]
        }
    }

    #[stable(feature = "rust1", since = "1.0.0")]
    impl ToOwned for str {
        type Owned = crate::string::String;

        fn to_owned(&self) -> crate::string::String {
            unsafe { crate::string::String::from_utf8_unchecked(self.as_bytes().to_vec()) }
        }
    }
}

// T0b. `fmt::format`, building this crate's `String`.
#[stable(feature = "rust1", since = "1.0.0")]
pub mod fmt {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::fmt::*;

    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn format(args: Arguments<'_>) -> crate::string::String {
        let mut output = crate::string::String::new();
        let _ = output.write_fmt(args);
        output
    }
}

// T0c. `str`: core's items, alloc's `from_boxed_utf8_unchecked`, and `into_string` returning this crate's `String`.
#[stable(feature = "rust1", since = "1.0.0")]
pub mod str {
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use core::str::*;
    #[stable(feature = "rust1", since = "1.0.0")]
    pub use std::str::from_boxed_utf8_unchecked;

    impl str {
        #[rustc_allow_incoherent_impl]
        #[stable(feature = "rust1", since = "1.0.0")]
        pub fn into_string(self: crate::boxed::Box<Self>) -> crate::string::String {
            let slice = crate::boxed::Box::<[u8]>::from(self);
            unsafe { crate::string::String::from_utf8_unchecked(slice.into_vec()) }
        }
    }
}

pub mod string;
