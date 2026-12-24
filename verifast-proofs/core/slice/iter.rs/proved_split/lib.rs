// verifast_options{skip_specless_fns}

// The proof of the contract of `<[T]>::split_at_mut_checked` in ../proved_split.rsspec. The function below is the library's
// (library/core/src/slice/mod.rs, its attributes, signature and body), with ghost lines added; verify.sh checks that, with the ghost
// lines removed, it is the library's text, and that its contract is the one in ../proved_split.rsspec, line for line. It calls
// `split_at_mut_unchecked`, whose contract is the other one in ../proved_split.rsspec (passed with -extern_spec).

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unexpected_cfgs)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![rustc_coherence_is_core]
#![stable(feature = "rust1", since = "1.0.0")]

//@ use std::option::Option;

/*@

lem close_slice_mut_pair_option_own<'a, T>(t: thread_id_t, o: std::option::Option<(&'a mut [T], &'a mut [T])>)
    req match o {
            Option::None => true,
            Option::Some(r) => full_borrow('a, <[T]>.full_borrow_content(t, r.0)) &*& full_borrow('a, <[T]>.full_borrow_content(t, r.1))
        };
    ens <std::option::Option<(&'a mut [T], &'a mut [T])>>.own(t, o);
{
    match o {
        Option::None => {}
        Option::Some(r) => {
            close_ref_mut_own::<'a, [T]>(t, r.0);
            close_ref_mut_own::<'a, [T]>(t, r.1);
            close_tuple_2_own::<&'a mut [T], &'a mut [T]>(t, r);
        }
    }
    close std::option::Option_own::<(&'a mut [T], &'a mut [T])>(t, o);
}

@*/

mod slice {
    impl<T> [T] {
    #[stable(feature = "split_at_checked", since = "1.80.0")]
    #[rustc_const_stable(feature = "const_slice_split_at_mut", since = "1.83.0")]
    #[inline]
    #[must_use]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn split_at_mut_checked(&mut self, mid: usize) -> Option<(&mut [T], &mut [T])>
        //@ req thread_token(?t) &*& full_borrow(?k, <[T]>.full_borrow_content(t, self)) &*& [?q]lifetime_token(k);
        /*@
        ens thread_token(t) &*& [q]lifetime_token(k) &*&
            match result {
                Option::None => self.len() < mid &*& full_borrow(k, <[T]>.full_borrow_content(t, self)),
                Option::Some(r) =>
                    mid <= self.len() &*& full_borrow(k, <[T]>.full_borrow_content(t, r.0)) &*& full_borrow(k, <[T]>.full_borrow_content(t, r.1)) &*&
                    r.0.len() == mid &*& r.1.len() == self.len() - mid
            };
        @*/
        //@ on_unwind_ens false;
        /*@
        safety_proof {
            let outcome = call();
            match outcome {
                returning(result) => {
                    match result {
                        Option::None => { leak full_borrow(_, _); }
                        Option::Some(r) => {}
                    }
                    close_slice_mut_pair_option_own(_t, result);
                }
                unwinding => {}
            }
        }
        @*/
    {
        //@ open_full_borrow(q, k, <[T]>.full_borrow_content(t, self));
        //@ open slice_full_borrow_content::<T>(t, self)();
        if mid <= self.len() {
            //@ close slice_full_borrow_content::<T>(t, self)();
            //@ close_full_borrow(<[T]>.full_borrow_content(t, self));
            // SAFETY: `[ptr; mid]` and `[mid; len]` are inside `self`, which
            // fulfills the requirements of `split_at_unchecked`.
            Some(unsafe { self.split_at_mut_unchecked(mid) })
        } else {
            //@ close slice_full_borrow_content::<T>(t, self)();
            //@ close_full_borrow(<[T]>.full_borrow_content(t, self));
            None
        }
    }
    }
}
