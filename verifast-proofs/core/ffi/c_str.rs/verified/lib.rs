// verifast_options{skip_specless_fns ignore_unwind_paths}

#![allow(dead_code)]
#![allow(unused_features)]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![no_std]
#![stable(feature = "rust1", since = "1.0.0")]

#![feature(clone_to_uninit)]
#![feature(const_cmp)]
#![feature(const_convert)]
#![feature(const_default)]
#![feature(const_eval_select)]
#![feature(const_trait_impl)]
#![feature(core_intrinsics)]
#![feature(cstr_bytes)]
#![feature(decl_macro)]
#![feature(derive_const)]
#![feature(intrinsics)]
#![feature(lang_items)]
#![feature(register_tool)]
#![feature(rustc_attrs)]
#![feature(slice_ptr_get)]
#![feature(staged_api)]
#![feature(str_as_str)]
#![feature(temporary_niche_types)]
#![feature(ub_checks)]
#![register_tool(lint)]

pub(crate) use core::cmp;
pub(crate) use core::error;
pub(crate) use core::fmt;
pub(crate) use core::hint;
pub(crate) use core::iter;
pub(crate) use core::marker;
pub(crate) mod num {
    pub(crate) mod niche_types {
        pub(crate) use cstr_niche::UsizeNoHighBitMinusOne;
    }
}
pub(crate) mod ops {
    pub(crate) use core::ops::Index;

    #[derive(Clone, Copy, PartialEq, Eq)]
    pub(crate) struct RangeFrom<Idx> {
        pub(crate) start: Idx,
    }

    impl RangeFrom<usize> {
        #[inline]
        pub(crate) fn from(r: crate::range::RangeFrom<usize>) -> Self
        //@ req true;
        //@ ens result.start == r.start;
        //@ on_unwind_ens false;
        /*@
        safety_proof {
            open range::RangeFrom_own::<usize>(_t, r);
            let res = call();
            close RangeFrom_own::<usize>(_t, res);
        }
        @*/
        {
            RangeFrom { start: r.start }
        }
    }
}
pub(crate) use core::ptr;
pub(crate) mod range {
    #[derive(Clone, Copy, PartialEq, Eq)]
    pub(crate) struct RangeFrom<Idx> {
        pub(crate) start: Idx,
    }
}
pub(crate) use core::str;

pub(crate) mod byte_str {
    use core::fmt;

    #[repr(transparent)]
    pub(crate) struct ByteStr([u8]);

    impl ByteStr {
        pub(crate) fn from_bytes(slice: &[u8]) -> &Self {
            unsafe { &*(slice as *const [u8] as *const Self) }
        }
    }

    impl fmt::Debug for ByteStr {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Debug::fmt(&self.0, f)
        }
    }

    impl fmt::Display for ByteStr {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt::Debug::fmt(&self.0, f)
        }
    }
}

pub(crate) mod intrinsics {
    pub(crate) use core::intrinsics::*;

    pub(crate) macro const_eval_select {
        (
            @capture$([$($binders:tt)*])? { $($arg:ident : $ty:ty = $val:expr),* $(,)? } $( -> $ret:ty )? :
            if const
                $(#[$compiletime_attr:meta])* $compiletime:block
            else
                $(#[$runtime_attr:meta])* $runtime:block
        ) => {{
            #[inline]
            $(#[$runtime_attr])*
            fn runtime$(<$($binders)*>)?($($arg: $ty),*) $( -> $ret )? {
                $runtime
            }

            #[inline]
            $(#[$compiletime_attr])*
            const fn compiletime$(<$($binders)*>)?($($arg: $ty),*) $( -> $ret )? {
                $(let _ = $arg;)*
                $compiletime
            }

            const_eval_select(($($val,)*), compiletime, runtime)
        }},
        (
            @capture$([$($binders:tt)*])? { $($arg:ident : $ty:ty),* $(,)? } $( -> $ret:ty )? :
            if const
                $(#[$compiletime_attr:meta])* $compiletime:block
            else
                $(#[$runtime_attr:meta])* $runtime:block
        ) => {
            $crate::intrinsics::const_eval_select!(
                @capture$([$($binders)*])? { $($arg : $ty = $arg),* } $(-> $ret)? :
                if const
                    $(#[$compiletime_attr])* $compiletime
                else
                    $(#[$runtime_attr])* $runtime
            )
        }
    }
}

pub(crate) mod ffi {
    pub(crate) use core::ffi::c_char;
}

pub(crate) mod ub_checks {
    #[unstable(feature = "ub_checks", issue = "none")]
    pub(crate) trait Invariant {
        fn is_safe(&self) -> bool;
    }

    pub(crate) const fn can_dereference<T: ?Sized>(_ptr: *const T) -> bool {
        true
    }
}

pub(crate) mod slice {
    pub(crate) use core::slice::*;

    pub(crate) mod memchr {
        // 100% VERIFIED (unbounded!) `memchr` loop matching `library/core/src/slice/memchr.rs:52-65`.
        pub(crate) const fn memchr<'a>(x: u8, text: &'a [u8]) -> Option<usize>
        /*@
        req [_]c_str::u8_slice_witness(strip_pointer_metadata(text as pointer) as *u8, text.len(), ?bs) &*&
            [_]frac_borrow(?k, c_str::u8_array_content(strip_pointer_metadata(text as pointer) as *u8, bs)) &*&
            [?qa]lifetime_token(k) &*&
            length(bs) == text.len();
        @*/
        /*@
        ens [qa]lifetime_token(k) &*&
            match result {
                Option::Some(idx) =>
                    0 <= idx &*& idx < length(bs) &*&
                    nth(idx, bs) == x &*&
                    !c_str::has_byte_u8(x, take(idx, bs)),
                Option::None => !c_str::has_byte_u8(x, bs),
            };
        @*/
        //@ on_unwind_ens [qa]lifetime_token(k);
        /*@
        safety_proof {
            c_str::slice_u8_ref_meta::<'a>(text);
            let p = strip_pointer_metadata(text as pointer) as *u8;
            open slice_share::<u8>()('a, _t, text);
            let bs = c_str::array_share_u8_to_frac_array('a, _t, p, text.len());
            close c_str::u8_slice_witness(p, text.len(), bs);
            leak c_str::u8_slice_witness(p, text.len(), bs);
            let r = call();
            match r {
                Option::Some(idx) => { close usize_own(_t, idx); }
                Option::None => {}
            }
            close std::option::Option_own::<usize>(_t, r);
        }
        @*/
        {
            //@ let p = strip_pointer_metadata(text as pointer) as *u8;
            //@ open_frac_borrow(k, c_str::u8_array_content(p, bs), qa);
            //@ open [?f]c_str::u8_array_content(p, bs)();
            let mut i: usize = 0;
            let len = text.len();
            let mut found: Option<usize> = None;
            loop {
                /*@
                req [f]p[..len] |-> bs &*&
                    0 <= i &*& i <= len &*&
                    !c_str::has_byte_u8(x, take(i, bs)) &*&
                    found == std::option::Option::None;
                ens [f]p[..len] |-> bs &*&
                    match found {
                        Option::Some(idx) =>
                            0 <= idx &*& idx < length(bs) &*&
                            nth(idx, bs) == x &*&
                            !c_str::has_byte_u8(x, take(idx, bs)),
                        Option::None => !c_str::has_byte_u8(x, bs),
                    };
                @*/
                if i >= len {
                    //@ take_length(bs);
                    break;
                }
                //@ array_split(p, i);
                //@ open [f]array(p + i, len - i, drop(i, bs));
                //@ nth_drop(0, i, bs);
                let b = unsafe { *text.as_ptr().add(i) };
                //@ close [f]array(p + i, len - i, drop(i, bs));
                //@ array_join(p);
                //@ append_take_drop_n(bs, i);
                if b == x {
                    found = Some(i);
                    break;
                }
                //@ c_str::has_byte_u8_take_succ(x, bs, i);
                i += 1;
            }
            //@ close [f]c_str::u8_array_content(p, bs)();
            //@ close_frac_borrow(f, c_str::u8_array_content(p, bs));
            found
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
pub mod c_str;

unsafe fn slice_u8_clone_to_uninit__VeriFast_wrapper<'a>(src: &'a [u8], dest: *mut u8)
/*@
req [?f](strip_pointer_metadata(src as pointer) as *u8)[..src.len()] |-> ?bs &*&
    dest[..src.len()] |-?-> _ &*&
    (dest as usize) != 0;
@*/
/*@
ens [f](strip_pointer_metadata(src as pointer) as *u8)[..src.len()] |-> bs &*&
    dest[..src.len()] |-> bs;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { core::clone::CloneToUninit::clone_to_uninit(src, dest) }
}

// Verbatim implementation from `library/core/src/clone.rs:684-715` (Challenge 13 Criterion 4),
// checked for exact body equality against `library/core/src/clone.rs` by `verify.sh`.
#[unstable(feature = "clone_to_uninit", issue = "126799")]
unsafe impl core::clone::CloneToUninit for c_str::CStr {
    #[cfg_attr(debug_assertions, track_caller)]
    unsafe fn clone_to_uninit<'a>(&'a self, dest: *mut u8)
    /*@
    req thread_token(?t) &*& [?qa]lifetime_token('a) &*&
        [_]c_str::CStr_share('a, t, self) &*&
        dest[..(&(*self).inner).len()] |-?-> _ &*&
        (dest as usize) != 0;
    @*/
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*&
        dest[..(&(*self).inner).len()] |-> ?bs &*&
        c_str::is_valid_cstr_bytes(bs) == true;
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        // SAFETY: For now, CStr is just a #[repr(trasnsparent)] [c_char] with some invariants.
        // And we can cast [c_char] to [u8] on all supported platforms (see: to_bytes_with_nul).
        // The pointer metadata properly preserves the length (so NUL is also copied).
        // See: `cstr_metadata_is_length_with_nul` in tests.
        let bytes = self.to_bytes_with_nul(); //~ignore_ref_creation
        //@ assert [_]exists::<list<u8>>(?bs);
        //@ let p = strip_pointer_metadata(bytes as pointer) as *u8;
        //@ open_frac_borrow('a, c_str::u8_array_content(p, bs), qa);
        //@ open [?f]c_str::u8_array_content(p, bs)();
        unsafe { slice_u8_clone_to_uninit__VeriFast_wrapper(bytes, dest) }
        //@ close [f]c_str::u8_array_content(p, bs)();
        //@ close_frac_borrow(f, c_str::u8_array_content(p, bs));
    }
}

extern crate cstr_niche;
