use core::clone::TrivialClone;
#[cfg(kani)]
use core::kani;
use core::{mem, ptr};

use crate::alloc::Allocator;
use crate::vec::{SetLenOnDrop, Vec};

pub(super) trait SpecExtendWith<T> {
    /// Extend the vector by `n` clones of value.
    fn spec_extend_with(&mut self, n: usize, value: T);
}

fn clone__VeriFast_wrapper<T: Clone>(val: &T) -> T
//@ req thread_token(?t) &*& [_](<T>.share(?k, t, val)) &*& [?q]lifetime_token(k);
//@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <T>.own(t, result);
//@ assume_correct
{
    val.clone()
}

// Bridges `SetLenOnDrop::increment_len(1)` (`pub(super)`) without triggering a
// synthetic public-API `safety_proof` on arbitrary external callers. The exact
// body (`self.local_len += increment;`) and its bound-preserving writeback
// contract are independently verified with zero `assume` statements in
// `set_len_on_drop_proof.rs` (checked in `verify.sh` without `-allow_assume`).
unsafe fn set_len_on_drop_increment_one__VeriFast_wrapper<'a>(guard: &mut SetLenOnDrop<'a>)
//@ req *guard |-> ?s0 &*& s0.local_len + 1 <= usize::MAX;
//@ ens *guard |-> vec::set_len_on_drop::SetLenOnDrop::<'a> { len: s0.len, local_len: s0.local_len + 1 };
//@ assume_correct
{
    guard.increment_len(1);
}

impl<T: Clone, A: Allocator> SpecExtendWith<T> for Vec<T, A> {
    default fn spec_extend_with(&mut self, n: usize, /*@~mut@*/ value: T)
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?self0 &*& <vec::Vec<T, A>>.own(t, self0) &*& <T>.own(t, value);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <vec::Vec<T, A>>.own(t, self1);
    {
        //@ assert lifetime_token(?flft);
        //@ open <vec::Vec<T, A>>.own(t, self0);
        self.reserve(n);
        //@ size_align::<T>();
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        //@ vec::Vec_inv2();
        //@ assert vec::Vec(t, ?self1, ?alloc_id, ?base, ?cap, ?len0);
        //@ assert array_at_lft(alloc_id.lft, base, len0, ?elems0);
        //@ array_at_lft__inv();
        //@ array_at_lft__split(base + len0, n);
        //@ array_at_lft__inv();

        // SAFETY: Since `reserve` guarantees `self.len() + n` <= `capacity`, this
        // pointer is always within bounds, and valid for writes for the next `n` items.
        let mut ptr = unsafe {
            let base_ptr = self.as_mut_ptr();
            //@ let k_len = begin_lifetime();
            //@ vec::share_Vec(k_len, self);
            //@ let self_ref = precreate_ref(self);
            //@ vec::init_ref_Vec_(self_ref);
            //@ open_frac_borrow(k_len, ref_initialized_(self_ref), 1/4);
            //@ open [?f1]ref_initialized_::<vec::Vec<T, A>>(self_ref)();
            //@ vec::Vec_share__inv();
            //@ open vec::Vec_share_(k_len, t, self_ref, alloc_id, base, cap, len0);
            //@ open_frac_borrow(k_len, vec::Vec_frac_borrow_content(self_ref, len0), 1/8);
            //@ open [?flen]vec::Vec_frac_borrow_content::<T, A>(self_ref, len0)();
            let cur_len = self.len();
            //@ close [flen]vec::Vec_frac_borrow_content::<T, A>(self_ref, len0)();
            //@ close_frac_borrow(flen, vec::Vec_frac_borrow_content(self_ref, len0));
            //@ close [f1]ref_initialized_::<vec::Vec<T, A>>(self_ref)();
            //@ close_frac_borrow(f1, ref_initialized_(self_ref));
            //@ end_lifetime(k_len);
            //@ vec::end_share_Vec(self);
            //@ mul_mono_l(cur_len, cap, std::mem::size_of::<T>());
            base_ptr.add(cur_len)
        };
        // Use SetLenOnDrop to work around bug where compiler
        // might not realize the store through `ptr` through self.set_len()
        // don't alias.
        //@ open vec::Vec(t, *self, alloc_id, base, cap, len0);
        //@ open_points_to(self);
        //@ let k_guard = begin_lifetime();
        {
            let mut local_len = SetLenOnDrop::new(&mut self.len);
            //@ assert local_len |-> ?ll_init &*& ll_init.local_len == len0;
            //@ let len_ref = ll_init.len;

            // Write all elements except the last one
            let mut iter = (1..n).into_iter();
            loop {
                /*@
                inv thread_token(t) &*& lifetime_token(flft) &*&
                    iter |-> ?it_cur &*& it_cur.end == n &*&
                    (if n == 0 { it_cur.start == 1 } else { 1 <= it_cur.start && it_cur.start <= n }) &*&
                    ptr == base + len0 + (it_cur.start - 1) &*&
                    local_len |-> ?ll_cur &*& ll_cur.len == len_ref &*& ll_cur.local_len == len0 + (it_cur.start - 1) &*&
                    *len_ref |-> len0 &*&
                    array_at_lft(alloc_id.lft, base, len0 + (it_cur.start - 1), ?elems_cur) &*&
                    foreach(elems_cur, own::<T>(t)) &*&
                    array_at_lft_(alloc_id.lft, base + len0 + (it_cur.start - 1), n - (it_cur.start - 1), _) &*&
                    value |-> ?val_cur &*& <T>.own(t, val_cur);
                @*/
                let iter_ref = &mut iter;
                match core::iter::Iterator::next(iter_ref) {
                    None => break,
                    Some(_) => {
                        //@ let k_val = begin_lifetime();
                        //@ close_full_borrow_content::<T>(t, &value);
                        //@ borrow(k_val, <T>.full_borrow_content(t, &value));
                        //@ produce_type_interp::<T>();
                        //@ share_full_borrow::<T>(k_val, t, &value);
                        //@ let val_ref = precreate_ref(&value);
                        //@ init_ref_share::<T>(k_val, t, val_ref);
                        //@ leak type_interp::<T>();
                        //@ open_frac_borrow(k_val, ref_initialized_(val_ref), 1/2);
                        //@ open [?fval]ref_initialized_::<T>(val_ref)();
                        let cloned = clone__VeriFast_wrapper(&value);
                        //@ close [fval]ref_initialized_::<T>(val_ref)();
                        //@ close_frac_borrow(fval, ref_initialized_(val_ref));
                        //@ end_lifetime(k_val);
                        //@ borrow_end(k_val, <T>.full_borrow_content(t, &value));
                        //@ open_full_borrow_content::<T>(t, &value);

                        //@ open array_at_lft_(alloc_id.lft, base + len0 + (it_cur.start - 1), n - (it_cur.start - 1), _);
                        //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
                        //@ let q_lft = lifetime_token_trade(flft, 1/2, alloc_id.lft);
                        //@ open_points_to_at_lft_(ptr, q_lft);
                        unsafe { ptr::write(ptr, cloned) };
                        //@ close_points_to_at_lft(ptr);
                        //@ lifetime_token_trade_back(q_lft, alloc_id.lft);
                        //@ vec::array_at_lft_snoc::<T>(alloc_id.lft, base, len0 + (it_cur.start - 1));
                        //@ close own::<T>(t)(cloned);
                        //@ close foreach([], own::<T>(t));
                        //@ close foreach([cloned], own::<T>(t));
                        //@ foreach_append(elems_cur, [cloned]);
                        //@ mul_mono_l(len0 + it_cur.start, cap, std::mem::size_of::<T>());
                        ptr = unsafe { ptr.add(1) };
                        unsafe { set_len_on_drop_increment_one__VeriFast_wrapper(&mut local_len) };
                    }
                }
            }

            if n > 0 {
                //@ open array_at_lft_(alloc_id.lft, base + len0 + (n - 1), 1, _);
                //@ open array_at_lft_(alloc_id.lft, base + len0 + n, 0, _);
                //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
                //@ let q_lft = lifetime_token_trade(flft, 1/2, alloc_id.lft);
                //@ open_points_to_at_lft_(ptr, q_lft);
                unsafe { ptr::write(ptr, value) };
                //@ close_points_to_at_lft(ptr);
                //@ lifetime_token_trade_back(q_lft, alloc_id.lft);
                //@ vec::array_at_lft_snoc::<T>(alloc_id.lft, base, len0 + (n - 1));
                //@ close own::<T>(t)(val_cur);
                //@ close foreach([], own::<T>(t));
                //@ close foreach([val_cur], own::<T>(t));
                //@ foreach_append(elems_cur, [val_cur]);
                unsafe { set_len_on_drop_increment_one__VeriFast_wrapper(&mut local_len) };
            } else {
                //@ open array_at_lft_(alloc_id.lft, base + len0, 0, _);
            }

            // Package SetLenOnDrop_own before natural scope drop of `local_len`.
            //@ close vec::set_len_on_drop::SetLenOnDrop_fbc(len_ref, len0 + n)();
            //@ borrow(k_guard, vec::set_len_on_drop::SetLenOnDrop_fbc(len_ref, len0 + n));
            //@ close exists::<pair<lifetime_t, usize>>(pair(k_guard, len0 + n));
            //@ close <vec::set_len_on_drop::SetLenOnDrop<'static>>.own(t, *(&local_len));
        }
        //@ end_lifetime(k_guard);
        //@ borrow_end(k_guard, vec::set_len_on_drop::SetLenOnDrop_fbc(&(*self).len, len0 + n));
        //@ open vec::set_len_on_drop::SetLenOnDrop_fbc(&(*self).len, len0 + n)();
        //@ assert (*self).len |-> ?final_len;
        //@ assert array_at_lft(alloc_id.lft, base, len0 + n, ?all_elems);
        //@ array_at_lft_split(base, final_len);
        //@ vec::foreach_take_own::<T>(t, all_elems, final_len);
        //@ { pred SavedInit() = array_at_lft(alloc_id.lft, base, final_len, take(final_len, all_elems)); close SavedInit(); array_at_lft_to_array_at_lft_(base + final_len); array_at_lft__join(base + final_len); open SavedInit(); }
        //@ close_points_to(self);
        //@ close vec::Vec(t, *self, alloc_id, base, cap, final_len);
        //@ close <vec::Vec<T, A>>.own(t, *self);
    }
}

impl<T: TrivialClone, A: Allocator> SpecExtendWith<T> for Vec<T, A> {
    fn spec_extend_with(&mut self, n: usize, value: T) {
        // The `n == 0` check is already being inserted by the loop canonicalization pass,
        // so this costs nothing.
        // https://llvm.org/docs/LoopTerminology.html#more-canonical-loops
        if n == 0 {
            // three things:
            // `self.reserve(0)` does not need to be run, since reserving space for 0 elements
            // is a no-op. since the `value` argument did not have anywhere to be moved to, it is
            // dropped here. with this branch present here, we can elide the write through self.len,
            // since `self.len += 0` would be a no-op.
            return;
        }

        self.reserve(n);

        // SAFETY: Since `reserve` guarantees `self.len() + n` <= `capacity`, this
        // pointer is always within bounds, and valid for writes for the next `n` items.
        let ptr = unsafe { self.as_mut_ptr().add(self.len()) };

        let mut i = 0;
        // Write all the elements by copying `value`.
        // We use an incrementing index here instead of incrementing pointer because the former
        // has been observed to have less register pressure in the loop initialization.
        // https://llvm.org/docs/Vectorizers.html#inductions
        #[cfg_attr(
            all(kani, not(no_global_oom_handling)),
            kani::loop_invariant(
                i <= n
                    && (mem::size_of::<T>() == 0
                        || unsafe { crate::vec::verify_ch23::EW_ACTIVE != 1 }
                        || unsafe { crate::vec::verify_ch23::EW_TARGET >= i }
                        || unsafe {
                            *((ptr.wrapping_add(crate::vec::verify_ch23::EW_TARGET) as *const u8)
                                .wrapping_add(crate::vec::verify_ch23::EW_BYTE_OFF))
                                == *(((&raw const value) as *const u8)
                                    .wrapping_add(crate::vec::verify_ch23::EW_BYTE_OFF))
                        })
            )
        )]
        #[cfg_attr(all(kani, no_global_oom_handling), kani::loop_invariant(i <= n))]
        #[cfg_attr(kani, kani::loop_modifies(&i, ptr::slice_from_raw_parts_mut(ptr, n)))]
        while i < n {
            // SAFETY: `TrivialClone` indicates that copying `value` is equivalent to
            // calling `Clone::clone` for `T`. As per the safety comment for `ptr`, this pointer
            // is within bounds, won't wrap around while `i < n`, and valid for writes. The values
            // do not overlap since `value` is stored as a function argument, and the target is
            // in the Vec.
            unsafe { ptr.add(i).copy_from_nonoverlapping(&value, 1) };

            // Because above is infallible, we don't need to worry about setting the len
            // in this loop, and instead we just increment the loop induction variable.
            i += 1;
        }

        // Above, `n` items have been infallibly copied into the vector
        self.len += n;

        // The reason we did not treat the last position in the vector specially by doing
        // `n - 1` copies and semantically moving `value` into it is that we are forced to do `n`
        // copies of the value no matter what, and it's better to do it in the above loop than
        // by manually writing since it can be vectorized.
        // Then, `value` was never semantically moved into the vec, only copied from,
        // so we forget it here to prevent the Drop.
        mem::forget(value);
    }
}
