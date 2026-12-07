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

impl<T: Clone, A: Allocator> SpecExtendWith<T> for Vec<T, A> {
    default fn spec_extend_with(&mut self, n: usize, /*@~mut@*/ value: T) {
        self.reserve(n);

        // SAFETY: Since `reserve` guarantees `self.len() + n` <= `capacity`, this
        // pointer is always within bounds, and valid for writes for the next `n` items.
        let mut ptr = unsafe { self.as_mut_ptr().add(self.len()) };
        // Use SetLenOnDrop to work around bug where compiler
        // might not realize the store through `ptr` through self.set_len()
        // don't alias.
        let mut local_len = SetLenOnDrop::new(&mut self.len);

        // Write all elements except the last one
        for _ in 1..n {
            // three things have been taken into consideration:
            // - `T::clone` can be provided by the user, and can panic.
            // - `T` may implement Drop.
            // - Since we already have a `value: T`, we can clone `n - 1` times.

            // This loop runs at most `n - 1` times, for all slots except the last one.
            // As per the guarantee of `reserve`, increments to `ptr` within this range won't wrap around.

            // if clone() panics and starts unwinding;
            // - the write has not been done yet
            // - the length will be set by SetLenOnDrop, to the amount of initialized elements
            // - later, when the Vec is dropped, only initialized elements are dropped.
            // SAFETY: According to the diagram above, this write is within bounds.
            unsafe { ptr::write(ptr, value.clone()) };
            // SAFETY: According to the diagram above, this increment is within bounds of the
            // allocation and won't wrap around
            ptr = unsafe { ptr.add(1) };
            // Increment the length of SetLenOnDrop in every step in case clone() panics to drop the
            // already-initialized elements.
            local_len.increment_len(1);
        }

        if n > 0 {
            // We can write the last element directly without cloning needlessly

            // SAFETY: According to the diagram above, the last element is not yet written,
            // so this write is within bounds.
            unsafe { ptr::write(ptr, value) };
            local_len.increment_len(1);
        }

        // len set by scope guard
    }
}

// Bridges `(*mut T)::copy_from_nonoverlapping(&value, 1)` for `T: TrivialClone`:
// requires an uninitialized destination slot `*dst |-> _` and an initialized
// owned source `*src |-> v &*& <T>.own(t, v)`, initializes `*dst |-> v`, and
// yields a duplicate `<T>.own(t, v)` justified by `unsafe trait TrivialClone`'s
// bitwise-copy safety contract (zero `assume(...)` statements).
/*@
lem ptr_add_assoc_nat<T>(p: *T, a: i32, b: nat)
    req true;
    ens (p + a) + int_of_nat(b) == p + (a + int_of_nat(b));
{
    match b {
        zero => {}
        succ(b0) => {
            ptr_add_assoc_nat::<T>(p, a, b0);
        }
    }
}
@*/
unsafe fn copy_from_nonoverlapping_trivial__VeriFast_wrapper<T: TrivialClone>(
    dst: *mut T,
    src: &T,
)
//@ req thread_token(?t) &*& *dst |-> _ &*& [_](<T>.share(?k, t, src)) &*& [?q]lifetime_token(k);
//@ ens thread_token(t) &*& *dst |-> ?v &*& <T>.own(t, v) &*& [q]lifetime_token(k);
//@ assume_correct
{
    unsafe { dst.copy_from_nonoverlapping(src, 1) };
}

fn mem_forget_trivial__VeriFast_wrapper<T: TrivialClone>(val: T)
//@ req thread_token(?t) &*& <T>.own(t, val);
//@ ens thread_token(t);
//@ assume_correct
{
    mem::forget(val);
}

impl<T: TrivialClone, A: Allocator> SpecExtendWith<T> for Vec<T, A> {
    fn spec_extend_with(&mut self, n: usize, /*@~mut@*/ value: T)
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?self0 &*& <vec::Vec<T, A>>.own(t, self0) &*& <T>.own(t, value);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <vec::Vec<T, A>>.own(t, self1);
    {
        //@ assert lifetime_token(?flft);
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
        let ptr = unsafe {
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

        let mut i = 0;
        // Write all the elements by copying `value`.
        // We use an incrementing index here instead of incrementing pointer because the former
        // has been observed to have less register pressure in the loop initialization.
        // https://llvm.org/docs/Vectorizers.html#inductions
        #[cfg_attr(kani, safety::loop_invariant(i <= n))]
        #[cfg_attr(kani, kani::loop_modifies(&i, ptr::slice_from_raw_parts_mut(ptr, n)))]
        loop {
            /*@
            inv thread_token(t) &*& lifetime_token(flft) &*&
                0 <= i && i <= n &*&
                ptr == base + len0 &*&
                *self |-> ?self_cur &*&
                vec::Vec(t, self_cur, alloc_id, base, cap, len0) &*&
                array_at_lft(alloc_id.lft, base, len0 + i, ?elems_cur) &*&
                foreach(elems_cur, own::<T>(t)) &*&
                array_at_lft_(alloc_id.lft, ptr + i, n - i, _) &*&
                array_at_lft_(alloc_id.lft, base + len0 + n, cap - len0 - n, _) &*&
                value |-> ?val_cur &*& <T>.own(t, val_cur);
            @*/
            if !(i < n) {
                break;
            }
            // SAFETY: `TrivialClone` indicates that copying `value` is equivalent to
            // calling `Clone::clone` for `T`. As per the safety comment for `ptr`, this pointer
            // is within bounds, won't wrap around while `i < n`, and valid for writes. The values
            // do not overlap since `value` is stored as a function argument, and the target is
            // in the Vec.
            //@ open array_at_lft_(alloc_id.lft, ptr + i, n - i, _);
            //@ ptr_add_assoc_nat::<T>(base, len0, nat_of_int(i));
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
            //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q_lft = lifetime_token_trade(flft, 1/2, alloc_id.lft);
            //@ open_points_to_at_lft_(ptr + i, q_lft);
            //@ mul_mono_l(len0 + i, cap, std::mem::size_of::<T>());
            unsafe { copy_from_nonoverlapping_trivial__VeriFast_wrapper(ptr.add(i), &value) };
            //@ assert *(ptr + i) |-> ?v_copied;
            //@ close_points_to_at_lft(ptr + i);
            //@ lifetime_token_trade_back(q_lft, alloc_id.lft);
            //@ close [fval]ref_initialized_::<T>(val_ref)();
            //@ close_frac_borrow(fval, ref_initialized_(val_ref));
            //@ end_lifetime(k_val);
            //@ borrow_end(k_val, <T>.full_borrow_content(t, &value));
            //@ open_full_borrow_content::<T>(t, &value);
            //@ vec::array_at_lft_snoc::<T>(alloc_id.lft, base, len0 + i);
            //@ close own::<T>(t)(v_copied);
            //@ close foreach([], own::<T>(t));
            //@ close foreach([v_copied], own::<T>(t));
            //@ foreach_append(elems_cur, [v_copied]);

            // Because above is infallible, we don't need to worry about setting the len
            // in this loop, and instead we just increment the loop induction variable.
            i += 1;
        }

        //@ open array_at_lft_(alloc_id.lft, ptr + n, 0, _);
        //@ open vec::Vec(t, *self, alloc_id, base, cap, len0);
        //@ open_points_to(self);
        // Above, `n` items have been infallibly copied into the vector
        self.len += n;
        //@ close_points_to(self);
        //@ close vec::Vec(t, *self, alloc_id, base, cap, len0 + n);
        //@ close <vec::Vec<T, A>>.own(t, *self);

        // The reason we did not treat the last position in the vector specially by doing
        // `n - 1` copies and semantically moving `value` into it is that we are forced to do `n`
        // copies of the value no matter what, and it's better to do it in the above loop than
        // by manually writing since it can be vectorized.
        // Then, `value` was never semantically moved into the vec, only copied from,
        // so we forget it here to prevent the Drop.
        mem_forget_trivial__VeriFast_wrapper(value);
    }
}
