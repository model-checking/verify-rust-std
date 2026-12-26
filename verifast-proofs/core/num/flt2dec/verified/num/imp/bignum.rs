//! Custom arbitrary-precision number (bignum) implementation.
//!
//! This is designed to avoid the heap allocation at expense of stack memory.
//! The most used bignum type, `Big32x40` and  `Big64x20` you can choose, is limited by 32 × 40 = 1,280 bits
//! and will take at most 160 bytes of stack memory. This is more than enough
//! for round-tripping all possible finite `f64` values.
//!
//! In principle it is possible to have multiple bignum types for different
//! inputs, but we don't do so to avoid the code bloat. Each bignum is still
//! tracked for the actual usages, so it normally doesn't matter.

// This module is only for dec2flt and flt2dec, and only public because of coretests.
// It is not intended to ever be stabilized.
#![doc(hidden)]
#![unstable(
    feature = "core_private_bignum",
    reason = "internal routines only exposed for testing",
    issue = "none"
)]
#![macro_use]

/// Arithmetic operations required by bignums.
pub trait FullOps: Sized {
    /// Returns `(carry', v')` such that `carry' * 2^W + v' = self * other + other2 + carry`,
    /// where `W` is the number of bits in `Self`.
    fn full_mul_add(self, other: Self, other2: Self, carry: Self) -> (Self /* carry */, Self);
    //@ req thread_token(?t) &*& t == currentThread &*& <Self>.own(t, self) &*& <Self>.own(t, other) &*& <Self>.own(t, other2) &*& <Self>.own(t, carry);
    //@ ens thread_token(t) &*& <(Self, Self)>.own(t, result);
    //@ on_unwind_ens thread_token(t);

    /// Returns `(quo, rem)` such that `borrow * 2^W + self = quo * other + rem`
    /// and `0 <= rem < other`, where `W` is the number of bits in `Self`.
    fn full_div_rem(self, other: Self, borrow: Self)
    -> (Self /* quotient */, Self /* remainder */);
    //@ req thread_token(?t) &*& t == currentThread &*& <Self>.own(t, self) &*& <Self>.own(t, other) &*& <Self>.own(t, borrow);
    //@ ens thread_token(t) &*& <(Self, Self)>.own(t, result);
    //@ on_unwind_ens thread_token(t);
}

/*@

// The value of the Rust cast `x as u8` / `x as u64`, written as VeriFast evaluates it (TruncatingExpr in verifast1.ml).
// Definitions only, no trusted text.
fix wrap_u8(x: i32) -> i32 {
    if 0 <= x && x <= 255 { x }
    else if 256 <= x && x <= 511 { x - 256 }
    else if -256 <= x && x <= -1 { x + 256 }
    else { truncate_unsigned(x, 8) }
}

fix wrap_u16(x: i32) -> i32 {
    if 0 <= x && x <= 65535 { x }
    else if 65536 <= x && x <= 131071 { x - 65536 }
    else if -65536 <= x && x <= -1 { x + 65536 }
    else { truncate_unsigned(x, 16) }
}

fix wrap_u32(x: i32) -> i32 {
    if 0 <= x && x <= 4294967295 { x }
    else if 4294967296 <= x && x <= 8589934591 { x - 4294967296 }
    else if -4294967296 <= x && x <= -1 { x + 4294967296 }
    else { truncate_unsigned(x, 32) }
}

fix wrap_u64(x: i32) -> i32 {
    if 0 <= x && x <= 18446744073709551615 { x }
    else if 18446744073709551616 <= x && x <= 36893488147419103231 { x - 18446744073709551616 }
    else if -18446744073709551616 <= x && x <= -1 { x + 18446744073709551616 }
    else { truncate_unsigned(x, 64) }
}

// Drops the ownership of a pair of digits (integers own nothing). `witness` only fixes T.
lem leak_pair_own<T>(t: thread_id_t, witness: T)
    req <(T, T)>.own(t, ?v);
    ens true;
{
    leak <(T, T)>.own(t, v);
}

// For digits() and is_zero (see the comment before big64_rest below): each digit of an array that is borrowed for k is shared for k.
pred_ctor digits_at<T>(p: *T, n: i32)(;) = p[..n] |-> ?_;

// The share of a slice (a predicate of its own, so that the macro's text, written for both digit types, can name it).
pred slice_shared<T>(k: lifetime_t, t: thread_id_t, s: *[T]) = [_](<[T]>.share)(k, t, s);

// xs only bounds the recursion (its length is n).
lem digits_share_u64<X>(k: lifetime_t, t: thread_id_t, p: *u64, n: i32, xs: list<X>)
    req [_]frac_borrow(k, digits_at::<u64>(p, n)) &*& n == length(xs);
    ens [_]array_share::<u64>(k, t, p, n);
{
    match xs {
        nil => {
            close array_share::<u64>(k, t, p, 0);
            leak array_share::<u64>(k, t, p, 0);
        }
        cons(x0, xs0) => {
            produce_lem_ptr_chunk implies_frac(digits_at::<u64>(p, n), sep_(u64_full_borrow_content(t, p), digits_at::<u64>(p + 1, n - 1)))() {
                open [?f]digits_at::<u64>(p, n)();
                open [f]array::<u64>(p, n, _);
                close [f]u64_full_borrow_content(t, p)();
                close [f]digits_at::<u64>(p + 1, n - 1)();
                close [f]sep_(u64_full_borrow_content(t, p), digits_at::<u64>(p + 1, n - 1))();
            } {
                produce_lem_ptr_chunk implies_frac(sep_(u64_full_borrow_content(t, p), digits_at::<u64>(p + 1, n - 1)), digits_at::<u64>(p, n))() {
                    open [?f]sep_(u64_full_borrow_content(t, p), digits_at::<u64>(p + 1, n - 1))();
                    open [f]u64_full_borrow_content(t, p)();
                    points_to_limits(p);
                    open [f]digits_at::<u64>(p + 1, n - 1)();
                    close [f]array::<u64>(p, n, _);
                    close [f]digits_at::<u64>(p, n)();
                } {
                    frac_borrow_implies(k, digits_at::<u64>(p, n), sep_(u64_full_borrow_content(t, p), digits_at::<u64>(p + 1, n - 1)));
                }
            }
            frac_borrow_split(k, u64_full_borrow_content(t, p), digits_at::<u64>(p + 1, n - 1));
            close u64_share(k, t, p);
            leak u64_share(k, t, p);
            digits_share_u64(k, t, p + 1, n - 1, xs0);
            close array_share::<u64>(k, t, p, n);
            leak array_share::<u64>(k, t, p, n);
        }
    }
}

// The same for u8 (Big8x3).
lem digits_share_u8<X>(k: lifetime_t, t: thread_id_t, p: *u8, n: i32, xs: list<X>)
    req [_]frac_borrow(k, digits_at::<u8>(p, n)) &*& n == length(xs);
    ens [_]array_share::<u8>(k, t, p, n);
{
    match xs {
        nil => {
            close array_share::<u8>(k, t, p, 0);
            leak array_share::<u8>(k, t, p, 0);
        }
        cons(x0, xs0) => {
            produce_lem_ptr_chunk implies_frac(digits_at::<u8>(p, n), sep_(u8_full_borrow_content(t, p), digits_at::<u8>(p + 1, n - 1)))() {
                open [?f]digits_at::<u8>(p, n)();
                open [f]array::<u8>(p, n, _);
                close [f]u8_full_borrow_content(t, p)();
                close [f]digits_at::<u8>(p + 1, n - 1)();
                close [f]sep_(u8_full_borrow_content(t, p), digits_at::<u8>(p + 1, n - 1))();
            } {
                produce_lem_ptr_chunk implies_frac(sep_(u8_full_borrow_content(t, p), digits_at::<u8>(p + 1, n - 1)), digits_at::<u8>(p, n))() {
                    open [?f]sep_(u8_full_borrow_content(t, p), digits_at::<u8>(p + 1, n - 1))();
                    open [f]u8_full_borrow_content(t, p)();
                    points_to_limits(p);
                    open [f]digits_at::<u8>(p + 1, n - 1)();
                    close [f]array::<u8>(p, n, _);
                    close [f]digits_at::<u8>(p, n)();
                } {
                    frac_borrow_implies(k, digits_at::<u8>(p, n), sep_(u8_full_borrow_content(t, p), digits_at::<u8>(p + 1, n - 1)));
                }
            }
            frac_borrow_split(k, u8_full_borrow_content(t, p), digits_at::<u8>(p + 1, n - 1));
            close u8_share(k, t, p);
            leak u8_share(k, t, p);
            digits_share_u8(k, t, p + 1, n - 1, xs0);
            close array_share::<u8>(k, t, p, n);
            leak array_share::<u8>(k, t, p, n);
        }
    }
}


@*/

macro_rules! impl_full_ops {
    ($($ty:ty: add($addfn:path), mul/div($bigty:ident);)*) => (
        $(
            impl FullOps for $ty {
                fn full_mul_add(self, other: $ty, other2: $ty, carry: $ty) -> ($ty, $ty)
                //@ req thread_token(?t);
                //@ ens thread_token(t) &*& <(Self, Self)>.own(t, result);
                // `carrying_mul_add` cannot panic.
                //@ on_unwind_ens false;
                {
                    // This cannot overflow;
                    // the output is between `0` and `2^nbits * (2^nbits - 1)`.
                    let (lo, hi) = self.carrying_mul_add(other, other2, carry);
                    /*@
                    if typeid(Self) == typeid(u8) {
                        close u8_own(t, hi as u8);
                        close u8_own(t, lo as u8);
                        close_tuple_2_own::<u8, u8>(t, std_tuple_2_::<u8, u8> { 0: hi as u8, 1: lo as u8 });
                    } else if typeid(Self) == typeid(u16) {
                        close u16_own(t, hi as u16);
                        close u16_own(t, lo as u16);
                        close_tuple_2_own::<u16, u16>(t, std_tuple_2_::<u16, u16> { 0: hi as u16, 1: lo as u16 });
                    } else if typeid(Self) == typeid(u32) {
                        close u32_own(t, hi as u32);
                        close u32_own(t, lo as u32);
                        close_tuple_2_own::<u32, u32>(t, std_tuple_2_::<u32, u32> { 0: hi as u32, 1: lo as u32 });
                    } else {
                        close u64_own(t, hi as u64);
                        close u64_own(t, lo as u64);
                        close_tuple_2_own::<u64, u64>(t, std_tuple_2_::<u64, u64> { 0: hi as u64, 1: lo as u64 });
                    }
                    @*/
                    (hi, lo)
                }

                fn full_div_rem(self, other: $ty, borrow: $ty) -> ($ty, $ty)
                //@ req thread_token(?t);
                //@ ens thread_token(t) &*& <(Self, Self)>.own(t, result);
                // It panics only on a division by zero (with debug assertions off).
                //@ on_unwind_ens thread_token(t) &*& other == 0;
                {
                    debug_assert!(borrow < other);
                    // This cannot overflow; the output is between `0` and `other * (2^nbits - 1)`.
                    let lhs = ((borrow as $bigty) << <$ty>::BITS) | (self as $bigty);
                    let rhs = other as $bigty;
                    /*@
                    if rhs != 0 {
                        // The value of a Rust `as` cast to u8 / u64, as VeriFast states it (TruncatingExpr in verifast1.ml).
                        let q = lhs / rhs;
                        let r = lhs % rhs;
                        if typeid(Self) == typeid(u8) {
                            let q1 = num::imp::bignum::wrap_u8(q);
                            let r1 = num::imp::bignum::wrap_u8(r);
                            close u8_own(t, q1 as u8);
                            close u8_own(t, r1 as u8);
                            close_tuple_2_own::<u8, u8>(t, std_tuple_2_::<u8, u8> { 0: q1 as u8, 1: r1 as u8 });
                        } else if typeid(Self) == typeid(u16) {
                            let q1 = num::imp::bignum::wrap_u16(q);
                            let r1 = num::imp::bignum::wrap_u16(r);
                            close u16_own(t, q1 as u16);
                            close u16_own(t, r1 as u16);
                            close_tuple_2_own::<u16, u16>(t, std_tuple_2_::<u16, u16> { 0: q1 as u16, 1: r1 as u16 });
                        } else if typeid(Self) == typeid(u32) {
                            let q1 = num::imp::bignum::wrap_u32(q);
                            let r1 = num::imp::bignum::wrap_u32(r);
                            close u32_own(t, q1 as u32);
                            close u32_own(t, r1 as u32);
                            close_tuple_2_own::<u32, u32>(t, std_tuple_2_::<u32, u32> { 0: q1 as u32, 1: r1 as u32 });
                        } else {
                            let q1 = num::imp::bignum::wrap_u64(q);
                            let r1 = num::imp::bignum::wrap_u64(r);
                            close u64_own(t, q1 as u64);
                            close u64_own(t, r1 as u64);
                            close_tuple_2_own::<u64, u64>(t, std_tuple_2_::<u64, u64> { 0: q1 as u64, 1: r1 as u64 });
                        }
                    }
                    @*/
                    ((lhs / rhs) as $ty, (lhs % rhs) as $ty)
                }
            }
        )*
    )
}

impl_full_ops! {
    u8:  add(intrinsics::u8_add_with_overflow),  mul/div(u16);
    u16: add(intrinsics::u16_add_with_overflow), mul/div(u32);
    u32: add(intrinsics::u32_add_with_overflow), mul/div(u64);
    u64: add(intrinsics::u64_add_with_overflow), mul/div(u128);
}

/// Table of powers of 5 representable in digits. Specifically, the largest {u8, u16, u32, u64} value
/// that's a power of five, plus the corresponding exponent. Used in `mul_pow5`.
const SMALL_POW5: [(u64, usize); 4] =
    [(125, 3), (15625, 6), (1_220_703_125, 13), (7_450_580_596_923_828_125, 27)];

macro_rules! define_bignum {
    ($name:ident: type=$ty:ty, n=$n:expr) => {
        /// Stack-allocated arbitrary-precision (up to certain limit) integer.
        ///
        /// This is backed by a fixed-size array of given type ("digit").
        /// While the array is not very large (normally some hundred bytes),
        /// copying it recklessly may result in the performance hit.
        /// Thus this is intentionally not `Copy`.
        ///
        /// All operations available to bignums panic in the case of overflows.
        /// The caller is responsible to use large enough bignum types.
        pub struct $name {
            /// One plus the offset to the maximum "digit" in use.
            /// This does not decrease, so be aware of the computation order.
            /// `base[size..]` should be zero.
            size: usize,
            /// Digits. `[a, b, c, ...]` represents `a + b*2^W + c*2^(2W) + ...`
            /// where `W` is the number of bits in the digit type.
            base: [$ty; $n],
        }

        impl $name {
            /// Makes a bignum from one digit.
            pub fn from_small(v: $ty) -> $name
            //@ req thread_token(?t);
            //@ ens thread_token(t) &*& <Self>.own(t, result);
            //@ on_unwind_ens false;
            //@ safety_proof { call(); }
            {
                let mut base = [0; $n];
                base[0] = v;
                $name { size: 1, base }
            }

            /// Makes a bignum from `u64` value.
            pub fn from_u64(mut v: u64) -> $name
            //@ req thread_token(?t);
            //@ ens thread_token(t) &*& <Self>.own(t, result);
            //@ on_unwind_ens thread_token(t);
            //@ safety_proof { call(); }
            {
                let mut base = [0; $n];
                let mut sz = 0;
                //@ array_to_Array(&base);
                //@ Array_to_array(&base);
                //@ assert [1]array(?P, ?N, _);
                while v > 0 {
                    /*@
                    req array(P, N, _);
                    ens array(P, N, _);
                    on_unwind_ens array(P, N, _);
                    @*/
                    //@ produce_limits(sz);
                    //@ if sz < N { array_split(P, sz); open array(P + sz, N - sz, _); }
                    base[sz] = v as $ty;
                    //@ if sz < N { close array(P + sz, N - sz, _); array_join(P); }
                    v = v.unbounded_shr(<$ty>::BITS);
                    sz += 1;
                }
                $name { size: sz, base }
            }

            /// Returns the internal digits as a slice `[a, b, c, ...]` such that the numeric
            /// value is `a + b * 2^W + c * 2^(2W) + ...` where `W` is the number of bits in
            /// the digit type.
            pub fn digits<'a>(&'a self) -> &'a [$ty]
            //@ req thread_token(?t) &*& [_](<Self>.share(?ka, t, self)) &*& [?q]lifetime_token(ka);
            // As the contract of a safe function with this signature (the safety proof shows it), and, for `mul_digits`, the digits of
            // the result still open for reading (the read token closes them again).
            /*@
            ens thread_token(t) &*& [q/2]lifetime_token(ka) &*& 0 <= result.len() &*& result.len() <= isize::MAX &*&
                [?f]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(result), result.len(), ?vs) &*&
                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    [_](<[u64]>.share(ka, t, result as *[u64])) &*&
                    num::imp::bignum::u64_digits_out(ka, t, num::imp::bignum::slice_ptr(result) as *u64, result.len(), f, q/2, true)
                } else {
                    [_](<[u8]>.share(ka, t, result as *[u8])) &*&
                    num::imp::bignum::u8_digits_out(ka, t, num::imp::bignum::slice_ptr(result) as *u8, result.len(), f, q/2, true)
                };
            @*/
            // It panics only when the size is more than the number of digits (the index); the on_unwind block ends the loans.
            /*@
            on_unwind_ens thread_token(t) &*& [q/2]lifetime_token(ka) &*&
                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    num::imp::bignum::u64_digits_out(ka, t, num::imp::bignum::digits_ptr(&(*self).base) as *u64, 0, 1, q/2, false)
                } else {
                    num::imp::bignum::u8_digits_out(ka, t, num::imp::bignum::digits_ptr(&(*self).base) as *u8, 0, 1, q/2, false)
                };
            @*/
            /*@
            safety_proof {
                let o = call();
                match o {
                    returning(r) => {
                        if num::imp::bignum::digits_count(&(*self).base) == 20 {
                            open num::imp::bignum::u64_digits_out('a, _t, _, _, _, _, true);
                            num::imp::bignum::u64_read_end('a, _t, num::imp::bignum::slice_ptr(r) as *u64, r.len());
                        } else {
                            open num::imp::bignum::u8_digits_out('a, _t, _, _, _, _, true);
                            num::imp::bignum::u8_read_end('a, _t, num::imp::bignum::slice_ptr(r) as *u8, r.len());
                        }
                    }
                    unwinding => {
                        if num::imp::bignum::digits_count(&(*self).base) == 20 {
                            open num::imp::bignum::u64_digits_out('a, _t, _, _, _, _, false);
                        } else {
                            open num::imp::bignum::u8_digits_out('a, _t, _, _, _, _, false);
                        }
                    }
                }
            }
            @*/
            {
                /*@
                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    num::imp::bignum::big64_digits_begin(ka, t, self as *num::imp::bignum::Big64x20, q);
                } else {
                    num::imp::bignum::big8_digits_begin(ka, t, self as *num::imp::bignum::tests::Big8x3, q);
                }
                @*/
                // After a panic (self.size > N): the loans of digits_begin end.
                /*@
                on_unwind {
                    if num::imp::bignum::digits_count(&(*self).base) == 20 {
                        num::imp::bignum::big64_digits_abort(ka, t, self as *num::imp::bignum::Big64x20);
                        close num::imp::bignum::u64_digits_out(ka, t, num::imp::bignum::digits_ptr(&(*self).base) as *u64, 0, 1, q/2, false);
                    } else {
                        num::imp::bignum::big8_digits_abort(ka, t, self as *num::imp::bignum::tests::Big8x3);
                        close num::imp::bignum::u8_digits_out(ka, t, num::imp::bignum::digits_ptr(&(*self).base) as *u8, 0, 1, q/2, false);
                    }
                }
                @*/
                let r = &self.base[..self.size];
                /*@
                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    num::imp::bignum::big64_digits_end(ka, t, self as *num::imp::bignum::Big64x20);
                    close slice_share::<u64>()(ka, t, r as *[u64]);
                    leak slice_share::<u64>()(ka, t, r as *[u64]);
                    num::imp::bignum::shared_slice_elems(ka, t, r as *[u64]);
                    let g = num::imp::bignum::u64_read_begin(ka, t, num::imp::bignum::slice_ptr(r) as *u64, r.len(), q/2);
                    close num::imp::bignum::u64_digits_out(ka, t, num::imp::bignum::slice_ptr(r) as *u64, r.len(), g, q/2, true);
                } else {
                    num::imp::bignum::big8_digits_end(ka, t, self as *num::imp::bignum::tests::Big8x3);
                    close slice_share::<u8>()(ka, t, r as *[u8]);
                    leak slice_share::<u8>()(ka, t, r as *[u8]);
                    num::imp::bignum::shared_slice_elems(ka, t, r as *[u8]);
                    let g = num::imp::bignum::u8_read_begin(ka, t, num::imp::bignum::slice_ptr(r) as *u8, r.len(), q/2);
                    close num::imp::bignum::u8_digits_out(ka, t, num::imp::bignum::slice_ptr(r) as *u8, r.len(), g, q/2, true);
                }
                @*/
                r
            }

            /// Returns the `i`-th bit where bit 0 is the least significant one.
            /// In other words, the bit with weight `2^i`.
            pub fn get_bit(&self, i: usize) -> u8 {
                let digitbits = <$ty>::BITS as usize;
                let d = i / digitbits;
                let b = i % digitbits;
                ((self.base[d] >> b) & 1) as u8
            }

            /// Returns `true` if the bignum is zero.
            pub fn is_zero<'a>(&'a self) -> bool
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_](<Self>.share('a, t, self));
            //@ ens thread_token(t) &*& [q]lifetime_token('a);
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
            {
                // `self.digits()` passes a new shared reference ps (create_ref), shared for 'a as self is (as in partial_cmp).
                //@ lifetime_token_inv('a);
                //@ let ps = precreate_ref(self);
                //@ produce_type_interp::<Self>();
                //@ init_ref_share::<Self>('a, t, ps);
                //@ leak type_interp::<Self>();
                //@ let fs = open_frac_borrow('a, ref_initialized_(ps), q/4);
                //@ open [fs]ref_initialized_::<Self>(ps)();
                // `.iter()` on the digits, shared for 'a (iter_own_from_share), and `.all(..)`, while this function holds 'a.
                // After a panic (in `digits`, or in `all`) the reference's borrow is closed again.
                /*@
                on_unwind {
                    if num::imp::bignum::digits_count(&(*self).base) == 20 {
                        open num::imp::bignum::u64_digits_out('a, t, _, _, _, _, false);
                    } else {
                        open num::imp::bignum::u8_digits_out('a, t, _, _, _, _, false);
                    }
                    close [fs]ref_initialized_::<Self>(ps)();
                    close_frac_borrow(fs, ref_initialized_(ps));
                }
                @*/
                let d = self.digits/*@::<'a>@*/();
                // digits' contract (the one mul_digits needs) leaves the digits open for reading: the read token closes them
                // again and gives back its part of 'a's token; the share of the result is the slice_shared that `.iter()` asks for.
                /*@
                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    open num::imp::bignum::u64_digits_out('a, t, _, _, _, _, true);
                    num::imp::bignum::u64_read_end('a, t, num::imp::bignum::slice_ptr(d) as *u64, d.len());
                    close num::imp::bignum::slice_shared::<u64>('a, t, d as *[u64]);
                    leak num::imp::bignum::slice_shared::<u64>('a, t, d as *[u64]);
                } else {
                    open num::imp::bignum::u8_digits_out('a, t, _, _, _, _, true);
                    num::imp::bignum::u8_read_end('a, t, num::imp::bignum::slice_ptr(d) as *u8, d.len());
                    close num::imp::bignum::slice_shared::<u8>('a, t, d as *[u8]);
                    leak num::imp::bignum::slice_shared::<u8>('a, t, d as *[u8]);
                }
                @*/
                //@ num::imp::bignum::digits_slice_alive('a, t, d, q/4);
                let mut it = d.iter/*@::<_, 'a>@*/();
                //@ num::imp::bignum::digits_iter_own(t, it);
                //@ close_closure_own::<{closure 0}>(t);
                //@ std::iter::closure_is_verified::<{closure 0}>();
                //@ on_unwind { close [fs]ref_initialized_::<Self>(ps)(); close_frac_borrow(fs, ref_initialized_(ps)); }
                let r = it.all/*@::<'a, _, std_closure_<{closure 0}>, 'static>@*/(|&v| v == 0);
                //@ close [fs]ref_initialized_::<Self>(ps)();
                //@ close_frac_borrow(fs, ref_initialized_(ps));
                r
            }

            /// Returns the number of bits necessary to represent this value. Note that zero
            /// is considered to need 0 bits.
            pub fn bit_length(&self) -> usize {
                let digitbits = <$ty>::BITS as usize;
                let digits = self.digits();
                // Find the most significant non-zero digit.
                let msd = digits.iter().rposition(|&x| x != 0);
                match msd {
                    Some(msd) => msd * digitbits + digits[msd].ilog2() as usize + 1,
                    // There are no non-zero digits, i.e., the number is zero.
                    _ => 0,
                }
            }

            /// Adds `other` to itself and returns its own mutable reference.
            pub fn add<'a, 'b>(&'a mut self, other: &'b $name) -> &'a mut $name
            //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& full_borrow('a, <Self>.full_borrow_content(t, self)) &*& [?qb]lifetime_token('b) &*& [_](<Self>.share('b, t, other));
            //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& full_borrow('a, <Self>.full_borrow_content(t, result));
            //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
            //@ safety_proof { call(); }
            {
                use crate::{cmp, iter};

                // self's digits: the whole borrow is open for the call. other's: a fraction of its share, lent to the
                // reference `&other.base` (base_lend, as in `Ord::cmp`).
                //@ lifetime_token_inv('b);
                //@ open_full_borrow(qa, 'a, <Self>.full_borrow_content(t, self));
                //@ open <Self>.full_borrow_content(t, self)();
                //@ open <Self>.share('b, t, other);
                //@ let go = open_frac_borrow('b, <Self>.full_borrow_content(t, other), qb/2);
                //@ open [go]<Self>.full_borrow_content(t, other)();
                //@ Array_to_array(&(*self).base);
                //@ assert [1]array(?P, ?N, ?vs0);
                //@ open array(P, N, vs0);
                //@ points_to_limits(P);
                //@ open points_to(P, ?v0);
                //@ to_u8s_(P);
                //@ from_u8s_(P);
                //@ close points_to(P, v0);
                //@ close array(P, N, vs0);
                let mut sz = cmp::max(self.size, other.size);
                //@ let Q = num::imp::bignum::base_lend(&(*other).base, sz);
                //@ assert num::imp::bignum::base_lent(&(*other).base, _, Q, sz, ?ws0, go);
                // The zip gets half of the first sz digits of self (the index of the whole array the other half); the first
                // iteration puts them together (the `if` in the loop's `req`).
                /*@
                if sz == 0 {
                    close array(P, 0, nil);
                    close array(P, 0, nil);
                } else if sz <= N {
                    close [1/2]std::slice::elems_or_empty(P, N, vs0);
                    array_split(P, sz);
                    open [1/2]std::slice::elems_or_empty(P, N, vs0);
                    close array(P, 0, nil);
                }
                @*/
                //@ close [go/4]array(Q, 0, nil);
                let mut carry = false;
                // (The two indexes on lines of their own: each can panic, and each has its on_unwind block.) After a panic of
                // one of them (sz > N): the digits are put together again, the borrow of *self is closed and given up, and
                // other's fraction goes back to its share. In the first, the reference to other's digits is not made yet.
                /*@
                on_unwind {
                    leak ref_precreated_token(&(*other).base, _);
                    open [go/4]array(Q, 0, _);
                    if sz == 0 {
                        open array(P, 0, _);
                        open array(P, 0, _);
                    } else if sz <= N {
                        open array(P, 0, _);
                        close [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_join(P);
                        open [1/2]std::slice::elems_or_empty(P, N, vs0);
                    }
                    array_to_Array(&(*self).base);
                    close <Self>.full_borrow_content(t, self)();
                    close_full_borrow(<Self>.full_borrow_content(t, self));
                    leak full_borrow('a, _);
                    if sz <= N { close std::slice::elems_alive(Q, sz, std::slice::ReadAccess(go/4, take(sz, ws0))); }
                    num::imp::bignum::base_unlend_any(&(*other).base);
                    close [go]<Self>.full_borrow_content(t, other)();
                    close_frac_borrow(go, <Self>.full_borrow_content(t, other));
                }
                @*/
                let digits = &mut self.base[..sz];
                /*@
                on_unwind {
                    open [go/4]array(Q, 0, _);
                    if sz == 0 {
                        open array(P, 0, _);
                        open array(P, 0, _);
                    } else if sz <= N {
                        open array(P, 0, _);
                        close [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_join(P);
                        open [1/2]std::slice::elems_or_empty(P, N, vs0);
                    }
                    array_to_Array(&(*self).base);
                    close <Self>.full_borrow_content(t, self)();
                    close_full_borrow(<Self>.full_borrow_content(t, self));
                    leak full_borrow('a, _);
                    if sz <= N { close std::slice::elems_alive(Q, sz, std::slice::ReadAccess(go/4, take(sz, ws0))); }
                    num::imp::bignum::base_unlend_any(&(*other).base);
                    close [go]<Self>.full_borrow_content(t, other)();
                    close_frac_borrow(go, <Self>.full_borrow_content(t, other));
                }
                @*/
                let other_digits = &other.base[..sz];
                for (a, b) in iter::zip(digits, other_digits) {
                    /*@
                    req thread_token(t) &*& iter |-> ?z &*& 0 <= std::iter::Zip_len(z) &*& std::iter::Zip_len(z) <= sz &*& sz <= N &*&
                        std::iter::Zip_a(z) == P + (sz - std::iter::Zip_len(z)) &*& std::iter::Zip_b(z) == Q + (sz - std::iter::Zip_len(z)) &*&
                        (if std::iter::Zip_len(z) == sz && sz != 0 {
                            [1/2]P[..N] |-> vs0 &*& [1/2]P[..sz] |-> take(sz, vs0) &*& [1/2](P + sz)[..N - sz] |-> drop(sz, vs0) &*& P[..0] |-> ?_
                        } else {
                            P[..sz - std::iter::Zip_len(z)] |-> ?_ &*& (P + (sz - std::iter::Zip_len(z)))[..std::iter::Zip_len(z)] |-> ?_ &*&
                            (P + sz)[..N - sz] |-> ?_
                        }) &*&
                        [go/4]Q[..sz - std::iter::Zip_len(z)] |-> ?w1 &*& [go/4](Q + (sz - std::iter::Zip_len(z)))[..std::iter::Zip_len(z)] |-> ?w2 &*&
                        append(w1, w2) == take(sz, ws0);
                    ens thread_token(t) &*& iter |-> ?_ &*& P[..sz] |-> ?_ &*& (P + sz)[..0] |-> ?_ &*& (P + sz)[..N - sz] |-> ?_ &*&
                        [go/4]Q[..sz] |-> ?w1e &*& [go/4](Q + sz)[..0] |-> ?w2e &*& append(w1e, w2e) == take(sz, ws0);
                    @*/
                    //@ let len = std::iter::Zip_len(z);
                    //@ let k = sz - len;
                    /*@
                    if len == sz {
                        open array(P, 0, _);
                        close [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_join(P);
                        open [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_split(P, sz);
                        close array(P, 0, nil);
                    }
                    @*/
                    // (At k == 0 the empty prefixes are at the same address as the rest: they are set aside first.)
                    //@ if k == 0 { open array(P, 0, _); open [go/4]array(Q, 0, _); }
                    //@ array_split(P + k, 1);
                    //@ open array(P + k, 1, _);
                    //@ array_split(Q + k, 1);
                    //@ open [go/4]array(Q + k, 1, _);
                    //@ if k == 0 { close array(P, 0, nil); close [go/4]array(Q, 0, nil); }
                    let (v, c) = (*a).carrying_add(*b, carry);
                    *a = v;
                    carry = c;
                    //@ close array(P + k, 1, _);
                    //@ array_join(P);
                    //@ close [go/4]array(Q + k, 1, _);
                    //@ assert [go/4]array(Q + k, 1, ?wh) &*& [go/4]array(Q + k + 1, len - 1, ?wt);
                    //@ append_assoc(w1, wh, wt);
                    //@ array_join(Q);
                }
                //@ assert [go/4]array(Q, sz, ?w1f) &*& [go/4]array(Q + sz, 0, ?w2f);
                //@ open [go/4]array(Q + sz, 0, w2f);
                //@ open array(P + sz, 0, _);
                /*@
                if sz < N {
                    open array(P + sz, N - sz, _);
                }
                @*/
                if carry {
                    // After a panic (sz == N: the index is out of range): as above, with the digits whole.
                    /*@
                    on_unwind {
                        if sz < N { close array(P + sz, N - sz, _); }
                        if sz == 0 { open array(P, 0, _); } else { array_join(P); }
                        array_to_Array(&(*self).base);
                        close <Self>.full_borrow_content(t, self)();
                        close_full_borrow(<Self>.full_borrow_content(t, self));
                        leak full_borrow('a, _);
                        close std::slice::elems_alive(Q, sz, std::slice::ReadAccess(go/4, take(sz, ws0)));
                        num::imp::bignum::base_unlend(&(*other).base);
                        close [go]<Self>.full_borrow_content(t, other)();
                        close_frac_borrow(go, <Self>.full_borrow_content(t, other));
                    }
                    @*/
                    self.base[sz] = 1;
                    sz += 1;
                }
                //@ let sz0 = if carry { sz - 1 } else { sz };
                //@ if sz0 < N { close array(P + sz0, N - sz0, _); }
                //@ if sz0 == 0 { open array(P, 0, _); } else { array_join(P); }
                //@ array_to_Array(&(*self).base);
                self.size = sz;
                //@ close <Self>.full_borrow_content(t, self)();
                //@ close_full_borrow(<Self>.full_borrow_content(t, self));
                //@ close std::slice::elems_alive(Q, sz0, std::slice::ReadAccess(go/4, take(sz0, ws0)));
                //@ num::imp::bignum::base_unlend(&(*other).base);
                //@ close [go]<Self>.full_borrow_content(t, other)();
                //@ close_frac_borrow(go, <Self>.full_borrow_content(t, other));
                self
            }

            pub fn add_small(&mut self, other: $ty) -> &mut $name {
                let (v, mut carry) = self.base[0].carrying_add(other, false);
                self.base[0] = v;
                let mut i = 1;
                while carry {
                    let (v, c) = self.base[i].carrying_add(0, carry);
                    self.base[i] = v;
                    carry = c;
                    i += 1;
                }
                if i > self.size {
                    self.size = i;
                }
                self
            }

            /// Subtracts `other` from itself and returns its own mutable reference.
            pub fn sub<'a, 'b>(&'a mut self, other: &'b $name) -> &'a mut $name
            //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& full_borrow('a, <Self>.full_borrow_content(t, self)) &*& [?qb]lifetime_token('b) &*& [_](<Self>.share('b, t, other));
            //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& full_borrow('a, <Self>.full_borrow_content(t, result));
            //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
            //@ safety_proof { call(); }
            {
                use crate::{cmp, iter};

                // As in `add`, with `!*b` and `assert!(noborrow)` (which can panic) at the end.
                //@ lifetime_token_inv('b);
                //@ open_full_borrow(qa, 'a, <Self>.full_borrow_content(t, self));
                //@ open <Self>.full_borrow_content(t, self)();
                //@ open <Self>.share('b, t, other);
                //@ let go = open_frac_borrow('b, <Self>.full_borrow_content(t, other), qb/2);
                //@ open [go]<Self>.full_borrow_content(t, other)();
                //@ Array_to_array(&(*self).base);
                //@ assert [1]array(?P, ?N, ?vs0);
                //@ open array(P, N, vs0);
                //@ points_to_limits(P);
                //@ open points_to(P, ?v0);
                //@ to_u8s_(P);
                //@ from_u8s_(P);
                //@ close points_to(P, v0);
                //@ close array(P, N, vs0);
                let sz = cmp::max(self.size, other.size);
                //@ let Q = num::imp::bignum::base_lend(&(*other).base, sz);
                //@ assert num::imp::bignum::base_lent(&(*other).base, _, Q, sz, ?ws0, go);
                /*@
                if sz == 0 {
                    close array(P, 0, nil);
                    close array(P, 0, nil);
                } else if sz <= N {
                    close [1/2]std::slice::elems_or_empty(P, N, vs0);
                    array_split(P, sz);
                    open [1/2]std::slice::elems_or_empty(P, N, vs0);
                    close array(P, 0, nil);
                }
                @*/
                //@ close [go/4]array(Q, 0, nil);
                let mut noborrow = true;
                // (The two indexes on lines of their own, as in `add`.)
                /*@
                on_unwind {
                    leak ref_precreated_token(&(*other).base, _);
                    open [go/4]array(Q, 0, _);
                    if sz == 0 {
                        open array(P, 0, _);
                        open array(P, 0, _);
                    } else if sz <= N {
                        open array(P, 0, _);
                        close [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_join(P);
                        open [1/2]std::slice::elems_or_empty(P, N, vs0);
                    }
                    array_to_Array(&(*self).base);
                    close <Self>.full_borrow_content(t, self)();
                    close_full_borrow(<Self>.full_borrow_content(t, self));
                    leak full_borrow('a, _);
                    if sz <= N { close std::slice::elems_alive(Q, sz, std::slice::ReadAccess(go/4, take(sz, ws0))); }
                    num::imp::bignum::base_unlend_any(&(*other).base);
                    close [go]<Self>.full_borrow_content(t, other)();
                    close_frac_borrow(go, <Self>.full_borrow_content(t, other));
                }
                @*/
                let digits = &mut self.base[..sz];
                /*@
                on_unwind {
                    open [go/4]array(Q, 0, _);
                    if sz == 0 {
                        open array(P, 0, _);
                        open array(P, 0, _);
                    } else if sz <= N {
                        open array(P, 0, _);
                        close [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_join(P);
                        open [1/2]std::slice::elems_or_empty(P, N, vs0);
                    }
                    array_to_Array(&(*self).base);
                    close <Self>.full_borrow_content(t, self)();
                    close_full_borrow(<Self>.full_borrow_content(t, self));
                    leak full_borrow('a, _);
                    if sz <= N { close std::slice::elems_alive(Q, sz, std::slice::ReadAccess(go/4, take(sz, ws0))); }
                    num::imp::bignum::base_unlend_any(&(*other).base);
                    close [go]<Self>.full_borrow_content(t, other)();
                    close_frac_borrow(go, <Self>.full_borrow_content(t, other));
                }
                @*/
                let other_digits = &other.base[..sz];
                for (a, b) in iter::zip(digits, other_digits) {
                    /*@
                    req thread_token(t) &*& iter |-> ?z &*& 0 <= std::iter::Zip_len(z) &*& std::iter::Zip_len(z) <= sz &*& sz <= N &*&
                        std::iter::Zip_a(z) == P + (sz - std::iter::Zip_len(z)) &*& std::iter::Zip_b(z) == Q + (sz - std::iter::Zip_len(z)) &*&
                        (if std::iter::Zip_len(z) == sz && sz != 0 {
                            [1/2]P[..N] |-> vs0 &*& [1/2]P[..sz] |-> take(sz, vs0) &*& [1/2](P + sz)[..N - sz] |-> drop(sz, vs0) &*& P[..0] |-> ?_
                        } else {
                            P[..sz - std::iter::Zip_len(z)] |-> ?_ &*& (P + (sz - std::iter::Zip_len(z)))[..std::iter::Zip_len(z)] |-> ?_ &*&
                            (P + sz)[..N - sz] |-> ?_
                        }) &*&
                        [go/4]Q[..sz - std::iter::Zip_len(z)] |-> ?w1 &*& [go/4](Q + (sz - std::iter::Zip_len(z)))[..std::iter::Zip_len(z)] |-> ?w2 &*&
                        append(w1, w2) == take(sz, ws0);
                    ens thread_token(t) &*& iter |-> ?_ &*& P[..sz] |-> ?_ &*& (P + sz)[..0] |-> ?_ &*& (P + sz)[..N - sz] |-> ?_ &*&
                        [go/4]Q[..sz] |-> ?w1e &*& [go/4](Q + sz)[..0] |-> ?w2e &*& append(w1e, w2e) == take(sz, ws0);
                    @*/
                    //@ let len = std::iter::Zip_len(z);
                    //@ let k = sz - len;
                    /*@
                    if len == sz {
                        open array(P, 0, _);
                        close [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_join(P);
                        open [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_split(P, sz);
                        close array(P, 0, nil);
                    }
                    @*/
                    //@ if k == 0 { open array(P, 0, _); open [go/4]array(Q, 0, _); }
                    //@ array_split(P + k, 1);
                    //@ open array(P + k, 1, _);
                    //@ array_split(Q + k, 1);
                    //@ open [go/4]array(Q + k, 1, _);
                    //@ if k == 0 { close array(P, 0, nil); close [go/4]array(Q, 0, nil); }
                    let (v, c) = (*a).carrying_add(!*b, noborrow);
                    *a = v;
                    noborrow = c;
                    //@ close array(P + k, 1, _);
                    //@ array_join(P);
                    //@ close [go/4]array(Q + k, 1, _);
                    //@ assert [go/4]array(Q + k, 1, ?wh) &*& [go/4]array(Q + k + 1, len - 1, ?wt);
                    //@ append_assoc(w1, wh, wt);
                    //@ array_join(Q);
                }
                //@ assert [go/4]array(Q, sz, ?w1f) &*& [go/4]array(Q + sz, 0, ?w2f);
                //@ open [go/4]array(Q + sz, 0, w2f);
                //@ open array(P + sz, 0, _);
                //@ if sz == 0 { open array(P, 0, _); } else { array_join(P); }
                //@ array_to_Array(&(*self).base);
                //@ close std::slice::elems_alive(Q, sz, std::slice::ReadAccess(go/4, take(sz, ws0)));
                //@ num::imp::bignum::base_unlend(&(*other).base);
                //@ close [go]<Self>.full_borrow_content(t, other)();
                //@ close_frac_borrow(go, <Self>.full_borrow_content(t, other));
                /*@
                on_unwind {
                    close <Self>.full_borrow_content(t, self)();
                    close_full_borrow(<Self>.full_borrow_content(t, self));
                    leak full_borrow('a, _);
                }
                @*/
                assert!(noborrow);
                self.size = sz;
                //@ close <Self>.full_borrow_content(t, self)();
                //@ close_full_borrow(<Self>.full_borrow_content(t, self));
                self
            }

            /// Multiplies itself by a digit-sized `other` and returns its own
            /// mutable reference.
            pub fn mul_small(&mut self, other: $ty) -> &mut $name
            //@ req thread_token(?t) &*& full_borrow(?k, <Self>.full_borrow_content(t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& full_borrow(k, <Self>.full_borrow_content(t, result)) &*& [q]lifetime_token(k) &*& result == self;
            // After a panic (`&mut self.base[..sz]` or `self.base[sz]`, the two places that can panic) the borrow of *self is still open:
            // VeriFast runs no ghost code after a panic. So this gives back what is open: half of the lifetime token is outside the borrow,
            // the other half waits in the close token. The digits are in one of three forms, by the size. The safety proof closes the
            // borrow again (see big_unwound_close below for callers).
            /*@
            on_unwind_ens thread_token(t) &*& [q/2]lifetime_token(k) &*& close_full_borrow_token(<Self>.full_borrow_content(t, self), q/2, k) &*&
                (*self).size |-> ?s &*&
                (if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    num::imp::bignum::struct_Big64x20_padding(self as *num::imp::bignum::Big64x20)
                } else {
                    num::imp::bignum::tests::struct_Big8x3_padding(self as *num::imp::bignum::tests::Big8x3)
                }) &*&
                if s == 0 {
                    num::imp::bignum::digits_ptr(&(*self).base)[..num::imp::bignum::digits_count(&(*self).base)] |-> ?_ &*&
                    num::imp::bignum::digits_ptr(&(*self).base)[..0] |-> ?_ &*& num::imp::bignum::digits_ptr(&(*self).base)[..0] |-> ?_
                } else if s <= num::imp::bignum::digits_count(&(*self).base) {
                    [1/2]num::imp::bignum::digits_ptr(&(*self).base)[..num::imp::bignum::digits_count(&(*self).base)] |-> ?vs &*&
                    [1/2]num::imp::bignum::digits_ptr(&(*self).base)[..s] |-> take(s, vs) &*&
                    [1/2](num::imp::bignum::digits_ptr(&(*self).base) + s)[..num::imp::bignum::digits_count(&(*self).base) - s] |-> drop(s, vs)
                } else {
                    num::imp::bignum::digits_ptr(&(*self).base)[..num::imp::bignum::digits_count(&(*self).base)] |-> ?_
                };
            @*/
            /*@
            safety_proof {
                assert [?q0]lifetime_token(?k0);
                call();
                assert [?q1]lifetime_token(k0);
                if q1 != q0 {
                    // After a panic: close the borrow.
                    assert (*self).size |-> ?s;
                    let D = num::imp::bignum::digits_ptr(&(*self).base);
                    let C = num::imp::bignum::digits_count(&(*self).base);
                    if s == 0 {
                        open array(D, 0, _);
                        open array(D, 0, _);
                    } else if s <= C {
                        array_join(D);
                    }
                    array_to_Array(&(*self).base);
                    close <Self>.full_borrow_content(_t, self)();
                    close_full_borrow(<Self>.full_borrow_content(_t, self));
                    leak full_borrow(_, _);
                }
            }
            @*/
            {
                //@ open_full_borrow(q/2, k, <Self>.full_borrow_content(t, self));
                //@ open <Self>.full_borrow_content(t, self)();
                //@ Array_to_array(&(*self).base);
                //@ assert [1]array(?P, ?N, ?vs0);
                //@ open array(P, N, vs0);
                //@ points_to_limits(P);
                //@ open points_to(P, ?v0);
                //@ to_u8s_(P);
                //@ from_u8s_(P);
                //@ close points_to(P, v0);
                //@ close array(P, N, vs0);
                let mut sz = self.size;
                /*@
                if sz == 0 {
                    close array(P, 0, nil);
                    close array(P, 0, nil);
                } else if sz <= N {
                    close [1/2]std::slice::elems_or_empty(P, N, vs0);
                    array_split(P, sz);
                    open [1/2]std::slice::elems_or_empty(P, N, vs0);
                }
                @*/
                let mut carry = 0;
                for a in &mut self.base[..sz] {
                    /*@
                    req iter |-> ?it &*& 0 <= std::slice::IterMut_len(it) &*& std::slice::IterMut_len(it) <= sz &*& sz <= N &*&
                        std::slice::IterMut_ptr(it) == P + (sz - std::slice::IterMut_len(it)) &*&
                        if std::slice::IterMut_len(it) == sz && sz != 0 {
                            [1/2]P[..N] |-> vs0 &*& [1/2]P[..sz] |-> take(sz, vs0) &*& [1/2](P + sz)[..N - sz] |-> drop(sz, vs0)
                        } else {
                            P[..sz - std::slice::IterMut_len(it)] |-> ?_ &*& (std::slice::IterMut_ptr(it))[..std::slice::IterMut_len(it)] |-> ?_ &*&
                            (P + sz)[..N - sz] |-> ?_
                        };
                    ens iter |-> ?_ &*& P[..sz] |-> ?_ &*& (P + sz)[..N - sz] |-> ?_ &*& (P + sz)[..0] |-> ?_;
                    @*/
                    /*@
                    if std::slice::IterMut_len(it) == sz {
                        close [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_join(P);
                        open [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_split(P, sz);
                    }
                    @*/
                    //@ open array(std::slice::IterMut_ptr(it), std::slice::IterMut_len(it), _);
                    let (v, c) = (*a).carrying_mul(other, carry);
                    *a = v;
                    carry = c;
                    //@ close array(std::slice::IterMut_ptr(it) + 1, 0, nil);
                    //@ close array(std::slice::IterMut_ptr(it), 1, _);
                    //@ if std::slice::IterMut_len(it) != sz { array_join(P); }
                }
                /*@
                if sz == 0 {
                    open array(P, 0, _);
                    open array(P, 0, _);
                } else {
                    open array(P + sz, 0, _);
                    array_join(P);
                }
                @*/
                if carry > 0 {
                    // If sz == N, `self.base[sz]` panics with the digits whole; on_unwind_ens's second form takes them for s == N.
                    //@ if sz < N { array_split(P, sz); open array(P + sz, N - sz, _); }
                    self.base[sz] = carry;
                    //@ close array(P + sz, N - sz, _);
                    //@ if sz == 0 { open array(P, 0, _); } else { array_join(P); }
                    sz += 1;
                }
                //@ array_to_Array(&(*self).base);
                self.size = sz;
                //@ close <Self>.full_borrow_content(t, self)();
                //@ close_full_borrow(<Self>.full_borrow_content(t, self));
                self
            }

            /// Multiplies itself by `2^bits` and returns its own mutable reference.
            pub fn mul_pow2(&mut self, bits: usize) -> &mut $name
            //@ req thread_token(?t) &*& full_borrow(?k, <Self>.full_borrow_content(t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& full_borrow(k, <Self>.full_borrow_content(t, result)) &*& [q]lifetime_token(k) &*& result == self;
            // After a panic (`assert!(digits < $n)` or an index out of the digits) the borrow of *self is open, as in mul_small; here
            // the digits are always whole.
            /*@
            on_unwind_ens thread_token(t) &*& [q/2]lifetime_token(k) &*& close_full_borrow_token(<Self>.full_borrow_content(t, self), q/2, k) &*&
                (*self).size |-> ?_ &*&
                (if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    num::imp::bignum::struct_Big64x20_padding(self as *num::imp::bignum::Big64x20)
                } else {
                    num::imp::bignum::tests::struct_Big8x3_padding(self as *num::imp::bignum::tests::Big8x3)
                }) &*&
                num::imp::bignum::digits_ptr(&(*self).base)[..num::imp::bignum::digits_count(&(*self).base)] |-> ?_;
            @*/
            /*@
            safety_proof {
                assert [?q0]lifetime_token(?k0);
                call();
                assert [?q1]lifetime_token(k0);
                if q1 != q0 {
                    // After a panic: close the borrow.
                    array_to_Array(&(*self).base);
                    close <Self>.full_borrow_content(_t, self)();
                    close_full_borrow(<Self>.full_borrow_content(_t, self));
                    leak full_borrow(_, _);
                }
            }
            @*/
            {
                //@ open_full_borrow(q/2, k, <Self>.full_borrow_content(t, self));
                //@ open <Self>.full_borrow_content(t, self)();
                //@ Array_to_array(&(*self).base);
                //@ assert [1]array(?P, ?N, ?vs0);
                let digitbits = <$ty>::BITS as usize;
                let digits = bits / digitbits;
                //@ div_rem_nonneg(bits, digitbits);
                let bits = bits % digitbits;
                //@ assert 0 <= digits;

                assert!(digits < $n);
                debug_assert!(self.base[$n - digits..].iter().all(|&v| v == 0));
                debug_assert!(bits == 0 || (self.base[$n - digits - 1] >> (digitbits - bits)) == 0);

                // shift by `digits * digitbits` bits
                for i in (0..self.size).rev() {
                    /*@
                    req iter.iter |-> ?_ &*& array(P, N, ?_);
                    ens iter.iter |-> ?_ &*& array(P, N, ?_);
                    on_unwind_ens iter.iter |-> ?_ &*& array(P, N, ?_);
                    @*/
                    //@ produce_limits(i);
                    //@ if i + digits < N { array_split(P, i + digits); open array(P + i + digits, N - i - digits, _); }
                    //@ if digits == 0 {} else {}
                    self.base[i + digits] = self.base[i];
                    //@ if i + digits < N { close array(P + i + digits, N - i - digits, _); array_join(P); }
                }
                for i in 0..digits {
                    /*@
                    req iter_1 |-> ?_ &*& P[..N] |-> ?_;
                    ens iter_1 |-> ?_ &*& P[..N] |-> ?_;
                    on_unwind_ens iter_1 |-> ?_ &*& P[..N] |-> ?_;
                    @*/
                    //@ produce_limits(i_1);
                    //@ if i_1 < N { array_split(P, i_1); open array(P + i_1, N - i_1, _); }
                    self.base[i] = 0;
                    //@ if i_1 < N { close array(P + i_1, N - i_1, _); array_join(P); }
                }

                // shift by `bits` bits
                let mut sz = self.size + digits;
                if bits > 0 {
                    let last = sz;
                    let overflow = self.base[last - 1] >> (digitbits - bits);
                    if overflow > 0 {
                        //@ produce_limits(last);
                        //@ if last < N { array_split(P, last); open array(P + last, N - last, _); }
                        self.base[last] = overflow;
                        //@ if last < N { close array(P + last, N - last, _); array_join(P); }
                        sz += 1;
                    }
                    for i in (digits + 1..last).rev() {
                        /*@
                        req iter_2.iter |-> ?r &*& r.start == digits + 1 &*& P[..N] |-> ?_;
                        ens iter_2.iter |-> ?_ &*& P[..N] |-> ?_;
                        on_unwind_ens iter_2.iter |-> ?_ &*& P[..N] |-> ?_;
                        @*/
                        //@ produce_limits(i_2);
                        //@ if i_2 < N { array_split(P, i_2); open array(P + i_2, N - i_2, _); }
                        self.base[i] =
                            (self.base[i] << bits) | (self.base[i - 1] >> (digitbits - bits));
                        //@ if i_2 < N { close array(P + i_2, N - i_2, _); array_join(P); }
                    }
                    //@ produce_limits(digits);
                    //@ if digits < N { array_split(P, digits); open array(P + digits, N - digits, _); }
                    self.base[digits] <<= bits;
                    //@ if digits < N { close array(P + digits, N - digits, _); array_join(P); }
                    // self.base[..digits] is zero, no need to shift
                }

                //@ array_to_Array(&(*self).base);
                self.size = sz;
                //@ close <Self>.full_borrow_content(t, self)();
                //@ close_full_borrow(<Self>.full_borrow_content(t, self));
                self
            }

            /// Multiplies itself by `5^e` and returns its own mutable reference.
            pub fn mul_pow5(&mut self, mut e: usize) -> &mut $name {
                use crate::num::imp::bignum::SMALL_POW5;

                // There are exactly n trailing zeros on 2^n, and the only relevant digit sizes
                // are consecutive powers of two, so this is well suited index for the table.
                let table_index = size_of::<$ty>().trailing_zeros() as usize;
                let (small_power, small_e) = SMALL_POW5[table_index];
                let small_power = small_power as $ty;

                // Multiply with the largest single-digit power as long as possible ...
                while e >= small_e {
                    self.mul_small(small_power);
                    e -= small_e;
                }

                // ... then finish off the remainder.
                let mut rest_power = 1;
                for _ in 0..e {
                    rest_power *= 5;
                }
                self.mul_small(rest_power);

                self
            }

            /// Multiplies itself by a number described by `other[0] + other[1] * 2^W +
            /// other[2] * 2^(2W) + ...` (where `W` is the number of bits in the digit type)
            /// and returns its own mutable reference.
            pub fn mul_digits<'a, 'b>(&'a mut self, other: &'b [$ty]) -> &'a mut $name
            /*@
            req thread_token(?t) &*& t == currentThread &*& full_borrow(?k0, <Self>.full_borrow_content(t, self)) &*& [?qa]lifetime_token(k0) &*&
                0 <= other.len() &*& other.len() <= isize::MAX &*&
                [?fo]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(other), other.len(), ?vo);
            @*/
            /*@
            ens thread_token(t) &*& full_borrow(k0, <Self>.full_borrow_content(t, result)) &*& [qa]lifetime_token(k0) &*& result == self &*&
                [fo]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(other), other.len(), vo);
            @*/
            // After a panic (in `digits`, when the size is more than the number of digits, or an index in mul_inner): the borrow of
            // *self is closed again and given up (on_unwind blocks), and other's elements are back.
            //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(k0) &*& [fo]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(other), other.len(), vo);
            /*@
            safety_proof {
                // `other` is shared for 'b: its elements are read through one fractured borrow (as in mul_inner's safety proof).
                assert [?qb]lifetime_token('b);
                num::imp::bignum::shared_slice_elems('b, _t, other);
                let O = num::imp::bignum::slice_ptr(other);
                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    num::imp::bignum::u64_read_begin('b, _t, O as *u64, other.len(), qb);
                } else {
                    num::imp::bignum::u8_read_begin('b, _t, O as *u8, other.len(), qb);
                }
                call();
                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    num::imp::bignum::u64_read_end('b, _t, O as *u64, other.len());
                } else {
                    num::imp::bignum::u8_read_end('b, _t, O as *u8, other.len());
                }
            }
            @*/
            {
                // the internal routine. works best when aa.len() <= bb.len().
                fn mul_inner(ret: &mut [$ty; $n], aa: &[$ty], bb: &[$ty]) -> usize
                /*@
                req thread_token(?t) &*& t == currentThread &*& *ret |-> ?r0 &*& 0 <= aa.len() &*& aa.len() <= isize::MAX &*& 0 <= bb.len() &*& bb.len() <= isize::MAX &*&
                    [?fa]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(aa), aa.len(), ?va) &*&
                    [?fb]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(bb), bb.len(), ?vb);
                @*/
                /*@
                ens thread_token(t) &*& *ret |-> ?r1 &*&
                    [fa]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(aa), aa.len(), va) &*&
                    [fb]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(bb), bb.len(), vb);
                @*/
                // After a panic (an index of ret out of range, or full_mul_add): ret's digits, and each slice's elements in the form
                // in which the loops hold them (slice_read_unwound puts them together).
                /*@
                on_unwind_ens thread_token(t) &*&
                    num::imp::bignum::digits_ptr(ret)[..num::imp::bignum::digits_count(ret)] |-> ?_ &*&
                    std::slice::slice_alive(num::imp::bignum::slice_ptr(aa), aa.len(), std::slice::SliceRead(fa/2, va)) &*&
                    [fa/2]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(aa), ?cu, ?w1u) &*&
                    [fa/2]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(aa) + cu, aa.len() - cu, ?w2u) &*&
                    append(w1u, w2u) == va &*& 0 <= cu &*& cu <= aa.len() &*&
                    std::slice::slice_alive(num::imp::bignum::slice_ptr(bb), bb.len(), std::slice::SliceRead(fb/2, vb)) &*&
                    [fb/2]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(bb), ?du, ?u1u) &*&
                    [fb/2]std::slice::elems_or_empty(num::imp::bignum::slice_ptr(bb) + du, bb.len() - du, ?u2u) &*&
                    append(u1u, u2u) == vb &*& 0 <= du &*& du <= bb.len();
                @*/
                /*@
                safety_proof {
                    // The slices are shared: their elements are read through a fractured borrow each (one for each lifetime).
                    // (Their lifetimes are not named in the signature, which is the original's: they are found from the shares.)
                    let kx = num::imp::bignum::shared_slice_lifetime(_t, aa);
                    let ky = num::imp::bignum::shared_slice_lifetime(_t, bb);
                    assert [?qx]lifetime_token(kx) &*& [?qy]lifetime_token(ky);
                    num::imp::bignum::shared_slice_elems(kx, _t, aa);
                    num::imp::bignum::shared_slice_elems(ky, _t, bb);
                    let A = num::imp::bignum::slice_ptr(aa);
                    let B = num::imp::bignum::slice_ptr(bb);
                    // (`call()` has to be a statement of the proof itself, so the digit type is told apart twice.)
                    if num::imp::bignum::digits_count(ret) == 20 {
                        leak (<[u64; 20]>.own)(_t, _);
                        num::imp::bignum::u64_read_begin(kx, _t, A as *u64, aa.len(), qx);
                        num::imp::bignum::u64_read_begin(ky, _t, B as *u64, bb.len(), qy);
                    } else {
                        leak (<[u8; 3]>.own)(_t, _);
                        num::imp::bignum::u8_read_begin(kx, _t, A as *u8, aa.len(), qx);
                        num::imp::bignum::u8_read_begin(ky, _t, B as *u8, bb.len(), qy);
                    }
                    let o = call();
                    match o {
                        returning(r) => {}
                        unwinding => {
                            num::imp::bignum::slice_read_unwound(A, aa.len());
                            num::imp::bignum::slice_read_unwound(B, bb.len());
                            array_to_Array(ret);
                        }
                    }
                    if num::imp::bignum::digits_count(ret) == 20 {
                        num::imp::bignum::u64_array_own(_t, ret as *[u64; 20]);
                        num::imp::bignum::u64_read_end(kx, _t, A as *u64, aa.len());
                        num::imp::bignum::u64_read_end(ky, _t, B as *u64, bb.len());
                    } else {
                        num::imp::bignum::u8_array_own(_t, ret as *[u8; 3]);
                        num::imp::bignum::u8_read_end(kx, _t, A as *u8, aa.len());
                        num::imp::bignum::u8_read_end(ky, _t, B as *u8, bb.len());
                    }
                }
                @*/
                {
                    use crate::num::imp::bignum::FullOps;

                    //@ let A = num::imp::bignum::slice_ptr(aa);
                    //@ let B = num::imp::bignum::slice_ptr(bb);
                    //@ Array_to_array(ret);
                    //@ let R = num::imp::bignum::digits_ptr(ret);
                    //@ let N = num::imp::bignum::digits_count(ret);
                    let mut retsz = 0;
                    // `aa.iter()` asks for evidence that the elements are there: half of the caller's part, given back after the loop.
                    //@ num::imp::bignum::elems_or_empty_length(A, aa.len());
                    //@ num::imp::bignum::elems_or_empty_length(B, bb.len());
                    //@ close std::slice::slice_alive(A, aa.len(), std::slice::SliceRead(fa/2, va));
                    //@ close [fa/2]std::slice::elems_or_empty(A, 0, nil);
                    for (i, &a) in aa.iter().enumerate() {
                        /*@
                        req thread_token(t) &*& iter |-> ?e &*& R[..N] |-> ?_ &*& [fb]std::slice::elems_or_empty(B, bb.len(), vb) &*&
                            num::imp::bignum::slice_ptr(std::iter::Enumerate_iter(e).as_slice()) == A + std::iter::Enumerate_count(e) &*&
                            std::iter::Enumerate_iter(e).as_slice().len() == aa.len() - std::iter::Enumerate_count(e) &*&
                            0 <= std::iter::Enumerate_count(e) &*& std::iter::Enumerate_count(e) <= aa.len() &*&
                            [fa/2]std::slice::elems_or_empty(A, std::iter::Enumerate_count(e), ?w1) &*&
                            [fa/2]std::slice::elems_or_empty(A + std::iter::Enumerate_count(e), aa.len() - std::iter::Enumerate_count(e), ?w2) &*&
                            append(w1, w2) == va &*& length(w2) == aa.len() - std::iter::Enumerate_count(e) &*& length(vb) == bb.len();
                        ens thread_token(t) &*& iter |-> ?_ &*& R[..N] |-> ?_ &*& [fb]std::slice::elems_or_empty(B, bb.len(), vb) &*&
                            [fa/2]std::slice::elems_or_empty(A, aa.len(), ?w1e) &*& [fa/2]std::slice::elems_or_empty(A + aa.len(), 0, ?w2e) &*&
                            append(w1e, w2e) == va;
                        // After a panic (an index of ret, or full_mul_add, whose trait contract allows one): ret's digits; aa's and
                        // bb's elements in two parts each, bb's with the part lent to its iterator (mul_inner_unwound puts them together).
                        on_unwind_ens thread_token(t) &*& iter |-> ?_ &*& R[..N] |-> ?_ &*&
                            std::slice::slice_alive(B, bb.len(), std::slice::SliceRead(fb/2, vb)) &*&
                            [fb/2]std::slice::elems_or_empty(B, ?du, ?u1u) &*& [fb/2]std::slice::elems_or_empty(B + du, bb.len() - du, ?u2u) &*&
                            append(u1u, u2u) == vb &*& 0 <= du &*& du <= bb.len() &*&
                            [fa/2]std::slice::elems_or_empty(A, ?cu, ?w1u) &*& [fa/2]std::slice::elems_or_empty(A + cu, aa.len() - cu, ?w2u) &*&
                            append(w1u, w2u) == va &*& 0 <= cu &*& cu <= aa.len();
                        @*/
                        //@ let c0 = std::iter::Enumerate_count(e);
                        //@ match w2 { nil => {} cons(h0, t0) => {} }
                        //@ num::imp::bignum::elems_snoc(A, c0);
                        //@ append_assoc(w1, cons(head(w2), nil), tail(w2));
                        if a == 0 {
                            continue;
                        }
                        let mut sz = bb.len();
                        let mut carry = 0;
                        //@ close std::slice::slice_alive(B, bb.len(), std::slice::SliceRead(fb/2, vb));
                        //@ close [fb/2]std::slice::elems_or_empty(B, 0, nil);
                        for (j, &b) in bb.iter().enumerate() {
                            /*@
                            req thread_token(t) &*& iter_1 |-> ?e1 &*& R[..N] |-> ?_ &*&
                                num::imp::bignum::slice_ptr(std::iter::Enumerate_iter(e1).as_slice()) == B + std::iter::Enumerate_count(e1) &*&
                                std::iter::Enumerate_iter(e1).as_slice().len() == bb.len() - std::iter::Enumerate_count(e1) &*&
                                0 <= std::iter::Enumerate_count(e1) &*& std::iter::Enumerate_count(e1) <= bb.len() &*&
                                [fb/2]std::slice::elems_or_empty(B, std::iter::Enumerate_count(e1), ?u1) &*&
                                [fb/2]std::slice::elems_or_empty(B + std::iter::Enumerate_count(e1), bb.len() - std::iter::Enumerate_count(e1), ?u2) &*&
                                append(u1, u2) == vb &*& length(u2) == bb.len() - std::iter::Enumerate_count(e1);
                            ens thread_token(t) &*& iter_1 |-> ?_ &*& R[..N] |-> ?_ &*&
                                [fb/2]std::slice::elems_or_empty(B, bb.len(), ?u1e) &*& [fb/2]std::slice::elems_or_empty(B + bb.len(), 0, ?u2e) &*&
                                append(u1e, u2e) == vb;
                            on_unwind_ens thread_token(t) &*& iter_1 |-> ?_ &*& R[..N] |-> ?_ &*&
                                [fb/2]std::slice::elems_or_empty(B, ?du, ?u1u) &*& [fb/2]std::slice::elems_or_empty(B + du, bb.len() - du, ?u2u) &*&
                                append(u1u, u2u) == vb &*& 0 <= du &*& du <= bb.len();
                            @*/
                            //@ let d0 = std::iter::Enumerate_count(e1);
                            //@ match u2 { nil => {} cons(h1, t1) => {} }
                            //@ num::imp::bignum::elems_snoc(B, d0);
                            //@ append_assoc(u1, cons(head(u2), nil), tail(u2));
                            // (The index on a line of its own: it and the call can both panic, in different states.)
                            let r = ret[i + j];
                            /*@
                            if N == 20 {
                                close u64_own(t, a as u64);
                                close u64_own(t, b as u64);
                                close u64_own(t, r as u64);
                                close u64_own(t, carry as u64);
                            } else {
                                close u8_own(t, a as u8);
                                close u8_own(t, b as u8);
                                close u8_own(t, r as u8);
                                close u8_own(t, carry as u8);
                            }
                            @*/
                            let (c, v) = a.full_mul_add(b, r, carry);
                            //@ num::imp::bignum::leak_pair_own(t, a);
                            //@ if i + j < N { array_split(R, i + j); open array(R + (i + j), N - (i + j), _); }
                            ret[i + j] = v;
                            //@ close array(R + (i + j), N - (i + j), _);
                            //@ array_join(R);
                            carry = c;
                        }
                        // (bb's elements are put together after `ret[i + sz]`, which can panic: on_unwind_ens has them in two parts.)
                        if carry > 0 {
                            //@ if i + sz < N { array_split(R, i + sz); open array(R + (i + sz), N - (i + sz), _); }
                            ret[i + sz] = carry;
                            //@ close array(R + (i + sz), N - (i + sz), _);
                            //@ array_join(R);
                            sz += 1;
                        }
                        //@ open [fb/2]std::slice::elems_or_empty(B + bb.len(), 0, u2e);
                        //@ append_nil(u1e);
                        //@ open std::slice::slice_alive(B, bb.len(), _);
                        if retsz < i + sz {
                            retsz = i + sz;
                        }
                    }
                    //@ open [fa/2]std::slice::elems_or_empty(A + aa.len(), 0, w2e);
                    //@ append_nil(w1e);
                    //@ open std::slice::slice_alive(A, aa.len(), _);
                    //@ array_to_Array(ret);
                    retsz
                }

                //@ open_full_borrow(qa, k0, <Self>.full_borrow_content(t, self));
                /*@
                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    num::imp::bignum::Big64x20_fbc_open(t, self as *num::imp::bignum::Big64x20);
                } else {
                    num::imp::bignum::tests::Big8x3_fbc_open(t, self as *num::imp::bignum::tests::Big8x3);
                }
                @*/
                let mut ret = [0; $n];
                //@ array_to_Array(&ret);
                // `self.digits()` reborrows *self: it is lent for k to a new shared reference.
                //@ let k = begin_lifetime();
                /*@
                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    num::imp::bignum::lend_big64(k, t, self as *num::imp::bignum::Big64x20);
                } else {
                    num::imp::bignum::lend_big8(k, t, self as *num::imp::bignum::tests::Big8x3);
                }
                @*/
                //@ open_points_to(self);
                // After a panic of `digits` (its on_unwind_ens: the token of k is back) or of mul_inner (its on_unwind_ens: the
                // elements of both slices in parts, put together by slice_read_unwound; the digits' slice is found by its form): the
                // loan of *self ends, the borrow of *self is closed again and given up, and other's elements go back (on_unwind_ens).
                // (The two calls on lines of their own: they can both panic, in different states.)
                let retsz = if self.size < other.len() {
                        /*@
                        on_unwind {
                            close_points_to(self, 1/2);
                            if num::imp::bignum::digits_count(&(*self).base) == 20 {
                                open num::imp::bignum::u64_digits_out(k, t, ?D, ?dn, _, _, ?ok);
                                if ok {
                                    num::imp::bignum::slice_read_unwound(num::imp::bignum::slice_ptr(other), other.len());
                                    num::imp::bignum::slice_read_unwound_any::<u64>();
                                    num::imp::bignum::u64_read_end(k, t, D, dn);
                                } else {
                                    Array_to_array(&ret);
                                }
                                end_lifetime(k);
                                num::imp::bignum::unlend_big64(k, self as *num::imp::bignum::Big64x20);
                                num::imp::bignum::Big64x20_fbc_close(t, self as *num::imp::bignum::Big64x20);
                            } else {
                                open num::imp::bignum::u8_digits_out(k, t, ?D, ?dn, _, _, ?ok);
                                if ok {
                                    num::imp::bignum::slice_read_unwound(num::imp::bignum::slice_ptr(other), other.len());
                                    num::imp::bignum::slice_read_unwound_any::<u8>();
                                    num::imp::bignum::u8_read_end(k, t, D, dn);
                                } else {
                                    Array_to_array(&ret);
                                }
                                end_lifetime(k);
                                num::imp::bignum::unlend_big8(k, self as *num::imp::bignum::tests::Big8x3);
                                num::imp::bignum::tests::Big8x3_fbc_close(t, self as *num::imp::bignum::tests::Big8x3);
                            }
                            close_full_borrow(<Self>.full_borrow_content(t, self));
                            leak full_borrow(k0, _);
                        }
                        @*/
                        mul_inner(&mut ret, &{
                            /*@
                            on_unwind {
                                close_points_to(self, 1/2);
                                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                                    open num::imp::bignum::u64_digits_out(k, t, _, _, _, _, false);
                                    end_lifetime(k);
                                    num::imp::bignum::unlend_big64(k, self as *num::imp::bignum::Big64x20);
                                    num::imp::bignum::Big64x20_fbc_close(t, self as *num::imp::bignum::Big64x20);
                                } else {
                                    open num::imp::bignum::u8_digits_out(k, t, _, _, _, _, false);
                                    end_lifetime(k);
                                    num::imp::bignum::unlend_big8(k, self as *num::imp::bignum::tests::Big8x3);
                                    num::imp::bignum::tests::Big8x3_fbc_close(t, self as *num::imp::bignum::tests::Big8x3);
                                }
                                close_full_borrow(<Self>.full_borrow_content(t, self));
                                leak full_borrow(k0, _);
                                Array_to_array(&ret);
                            }
                            @*/
                            self.digits()
                        }, other)
                    } else {
                        /*@
                        on_unwind {
                            close_points_to(self, 1/2);
                            if num::imp::bignum::digits_count(&(*self).base) == 20 {
                                open num::imp::bignum::u64_digits_out(k, t, ?D, ?dn, _, _, ?ok);
                                if ok {
                                    num::imp::bignum::slice_read_unwound(num::imp::bignum::slice_ptr(other), other.len());
                                    num::imp::bignum::slice_read_unwound_any::<u64>();
                                    num::imp::bignum::u64_read_end(k, t, D, dn);
                                } else {
                                    Array_to_array(&ret);
                                }
                                end_lifetime(k);
                                num::imp::bignum::unlend_big64(k, self as *num::imp::bignum::Big64x20);
                                num::imp::bignum::Big64x20_fbc_close(t, self as *num::imp::bignum::Big64x20);
                            } else {
                                open num::imp::bignum::u8_digits_out(k, t, ?D, ?dn, _, _, ?ok);
                                if ok {
                                    num::imp::bignum::slice_read_unwound(num::imp::bignum::slice_ptr(other), other.len());
                                    num::imp::bignum::slice_read_unwound_any::<u8>();
                                    num::imp::bignum::u8_read_end(k, t, D, dn);
                                } else {
                                    Array_to_array(&ret);
                                }
                                end_lifetime(k);
                                num::imp::bignum::unlend_big8(k, self as *num::imp::bignum::tests::Big8x3);
                                num::imp::bignum::tests::Big8x3_fbc_close(t, self as *num::imp::bignum::tests::Big8x3);
                            }
                            close_full_borrow(<Self>.full_borrow_content(t, self));
                            leak full_borrow(k0, _);
                        }
                        @*/
                        mul_inner(&mut ret, other, &{
                            /*@
                            on_unwind {
                                close_points_to(self, 1/2);
                                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                                    open num::imp::bignum::u64_digits_out(k, t, _, _, _, _, false);
                                    end_lifetime(k);
                                    num::imp::bignum::unlend_big64(k, self as *num::imp::bignum::Big64x20);
                                    num::imp::bignum::Big64x20_fbc_close(t, self as *num::imp::bignum::Big64x20);
                                } else {
                                    open num::imp::bignum::u8_digits_out(k, t, _, _, _, _, false);
                                    end_lifetime(k);
                                    num::imp::bignum::unlend_big8(k, self as *num::imp::bignum::tests::Big8x3);
                                    num::imp::bignum::tests::Big8x3_fbc_close(t, self as *num::imp::bignum::tests::Big8x3);
                                }
                                close_full_borrow(<Self>.full_borrow_content(t, self));
                                leak full_borrow(k0, _);
                                Array_to_array(&ret);
                            }
                            @*/
                            self.digits()
                        })
                };
                //@ close_points_to(self, 1/2);
                /*@
                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    open num::imp::bignum::u64_digits_out(k, t, ?p, ?n, _, _, true);
                    num::imp::bignum::u64_read_end(k, t, p, n);
                    end_lifetime(k);
                    num::imp::bignum::unlend_big64(k, self as *num::imp::bignum::Big64x20);
                } else {
                    open num::imp::bignum::u8_digits_out(k, t, ?p, ?n, _, _, true);
                    num::imp::bignum::u8_read_end(k, t, p, n);
                    end_lifetime(k);
                    num::imp::bignum::unlend_big8(k, self as *num::imp::bignum::tests::Big8x3);
                }
                @*/
                //@ open_points_to(self);
                self.base = ret;
                self.size = retsz;
                //@ close_points_to(self);
                /*@
                if num::imp::bignum::digits_count(&(*self).base) == 20 {
                    num::imp::bignum::Big64x20_fbc_close(t, self as *num::imp::bignum::Big64x20);
                } else {
                    num::imp::bignum::tests::Big8x3_fbc_close(t, self as *num::imp::bignum::tests::Big8x3);
                }
                @*/
                //@ close_full_borrow(<Self>.full_borrow_content(t, self));
                //@ Array_to_array(&ret);
                self
            }

            /// Divides itself by a digit-sized `other` and returns its own
            /// mutable reference *and* the remainder.
            pub fn div_rem_small(&mut self, other: $ty) -> (&mut $name, $ty)
            //@ req thread_token(?t) &*& t == currentThread &*& full_borrow(?k, <Self>.full_borrow_content(t, self)) &*& [?qk]lifetime_token(k);
            //@ ens thread_token(t) &*& full_borrow(k, <Self>.full_borrow_content(t, result.0)) &*& [qk]lifetime_token(k) &*& result.0 == self;
            // After a panic (`assert!(other > 0)` or `&mut self.base[..sz]`), an on_unwind block closes the borrow of *self again
            // and gives it up: the lifetime token is back. `full_div_rem` panics only when `other == 0`, which the assert! rules out.
            //@ on_unwind_ens thread_token(t) &*& [qk]lifetime_token(k);
            /*@
            safety_proof {
                let o = call();
                match o {
                    returning(result) => {
                        close_ref_mut_own(_t, result.0);
                        close u64_own(_t, result.1 as u64);
                        close u8_own(_t, result.1 as u8);
                        close_tuple_2_own(_t, result);
                    }
                    unwinding => {}
                }
            }
            @*/
            {
                use crate::num::imp::bignum::FullOps;

                //@ on_unwind { leak full_borrow(k, _); }
                assert!(other > 0);

                //@ open_full_borrow(qk, k, <Self>.full_borrow_content(t, self));
                //@ open <Self>.full_borrow_content(t, self)();
                //@ Array_to_array(&(*self).base);
                //@ assert [1]array(?P, ?N, ?vs0);
                //@ open array(P, N, vs0);
                //@ points_to_limits(P);
                //@ open points_to(P, ?v0);
                //@ to_u8s_(P);
                //@ from_u8s_(P);
                //@ close points_to(P, v0);
                //@ close array(P, N, vs0);
                let sz = self.size;
                /*@
                if sz == 0 {
                    close array(P, 0, nil);
                    close array(P, 0, nil);
                } else if sz <= N {
                    close [1/2]std::slice::elems_or_empty(P, N, vs0);
                    array_split(P, sz);
                    open [1/2]std::slice::elems_or_empty(P, N, vs0);
                    open [1/2]array(P + sz, N - sz, ?rest);
                    close [1/2]array(P + sz, N - sz, rest);
                }
                @*/
                //@ if sz <= N { close array(P + sz, 0, nil); }
                let mut borrow = 0;
                // (The range index on a line of its own: it is the place that can panic here, and the on_unwind block is for it.)
                /*@
                on_unwind {
                    if sz == 0 {
                        open array(P, 0, _);
                        open array(P, 0, _);
                        open array(P, 0, _);
                    } else if sz <= N {
                        open array(P + sz, 0, _);
                        array_join(P);
                    }
                    array_to_Array(&(*self).base);
                    close <Self>.full_borrow_content(t, self)();
                    close_full_borrow(<Self>.full_borrow_content(t, self));
                    leak full_borrow(k, _);
                }
                @*/
                let digits = &mut self.base[..sz];
                for a in digits.iter_mut().rev() {
                    /*@
                    req thread_token(t) &*& iter.iter |-> ?it &*& 0 <= std::slice::IterMut_len(it) &*& std::slice::IterMut_len(it) <= sz &*& sz <= N &*&
                        std::slice::IterMut_ptr(it) == P &*&
                        if std::slice::IterMut_len(it) == sz && sz != 0 {
                            [1/2]P[..N] |-> vs0 &*& [1/2]P[..sz] |-> take(sz, vs0) &*& [1/2](P + sz)[..N - sz] |-> drop(sz, vs0) &*& (P + sz)[..0] |-> ?_
                        } else {
                            P[..std::slice::IterMut_len(it)] |-> ?_ &*& (P + std::slice::IterMut_len(it))[..sz - std::slice::IterMut_len(it)] |-> ?_ &*&
                            (P + sz)[..N - sz] |-> ?_
                        } &*&
                        close_full_borrow_token(<Self>.full_borrow_content(t, self), qk, k) &*& (*self).size |-> sz &*&
                        (if num::imp::bignum::digits_count(&(*self).base) == 20 {
                            num::imp::bignum::struct_Big64x20_padding(self as *num::imp::bignum::Big64x20)
                        } else {
                            num::imp::bignum::tests::struct_Big8x3_padding(self as *num::imp::bignum::tests::Big8x3)
                        });
                    ens thread_token(t) &*& iter.iter |-> ?_ &*& P[..0] |-> ?_ &*& P[..sz] |-> ?_ &*& (P + sz)[..N - sz] |-> ?_ &*&
                        close_full_borrow_token(<Self>.full_borrow_content(t, self), qk, k) &*& (*self).size |-> sz &*&
                        (if num::imp::bignum::digits_count(&(*self).base) == 20 {
                            num::imp::bignum::struct_Big64x20_padding(self as *num::imp::bignum::Big64x20)
                        } else {
                            num::imp::bignum::tests::struct_Big8x3_padding(self as *num::imp::bignum::tests::Big8x3)
                        });
                    // After a panic in full_div_rem (the trait's contract allows one): the on_unwind block below puts the digits
                    // together again and closes the borrow; it is given up, and the lifetime token is back.
                    on_unwind_ens thread_token(t) &*& iter.iter |-> ?_ &*& [qk]lifetime_token(k);
                    @*/
                    /*@
                    if std::slice::IterMut_len(it) == sz {
                        close [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_join(P);
                        open [1/2]std::slice::elems_or_empty(P, N, vs0);
                        array_split(P, sz);
                    }
                    @*/
                    //@ let len = std::slice::IterMut_len(it);
                    //@ array_split(P, len - 1);
                    //@ open array(P + (len - 1), 1, _);
                    //@ assert *(P + (len - 1)) |-> ?cur;
                    // The digits are u64 in Big64x20 (20 of them) and u8 in Big8x3 (3); an integer owns nothing.
                    /*@
                    if N == 20 {
                        close u64_own(t, cur as u64);
                        close u64_own(t, other as u64);
                        close u64_own(t, borrow as u64);
                    } else {
                        close u8_own(t, cur as u8);
                        close u8_own(t, other as u8);
                        close u8_own(t, borrow as u8);
                    }
                    @*/
                    /*@
                    on_unwind {
                        close array(P + (len - 1), 1, _);
                        array_join(P + (len - 1));
                        array_join(P);
                        array_join(P);
                        array_to_Array(&(*self).base);
                        close <Self>.full_borrow_content(t, self)();
                        close_full_borrow(<Self>.full_borrow_content(t, self));
                        leak full_borrow(k, _);
                    }
                    @*/
                    let (q, r) = (*a).full_div_rem(other, borrow);
                    //@ num::imp::bignum::leak_pair_own(t, q);
                    *a = q;
                    borrow = r;
                    //@ close array(P + (len - 1), 1, _);
                    //@ array_join(P + (len - 1));
                }
                //@ open array(P, 0, _);
                //@ if sz == 0 { open array(P, 0, _); } else { array_join(P); }
                //@ array_to_Array(&(*self).base);
                //@ close <Self>.full_borrow_content(t, self)();
                //@ close_full_borrow(<Self>.full_borrow_content(t, self));
                (self, borrow)
            }
        }

        impl crate::cmp::PartialEq for $name {
            fn eq(&self, other: &$name) -> bool {
                self.base[..] == other.base[..]
            }
        }

        impl crate::cmp::Eq for $name {}

        impl crate::cmp::PartialOrd for $name {
            fn partial_cmp<'a, 'b>(&'a self, other: &'b $name) -> crate::option::Option<crate::cmp::Ordering>
            //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<Self>.share('a, t, self)) &*& [?qb]lifetime_token('b) &*& [_](<Self>.share('b, t, other));
            //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& <std::option::Option<std::cmp::Ordering>>.own(t, result);
            //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b);
            {
                // `self.cmp(other)` passes new shared references (create_ref), shared for 'a and 'b as self and other are. `cmp`
                // reads a fraction of each and lends a part of the digits to its iterators; base_unlend gives that back.
                //@ lifetime_token_inv('a);
                //@ lifetime_token_inv('b);
                //@ let ps = precreate_ref(self);
                //@ let po = precreate_ref(other);
                //@ produce_type_interp::<Self>();
                //@ init_ref_share::<Self>('a, t, ps);
                //@ init_ref_share::<Self>('b, t, po);
                //@ leak type_interp::<Self>();
                //@ let fs = open_frac_borrow('a, ref_initialized_(ps), qa/4);
                //@ open [fs]ref_initialized_::<Self>(ps)();
                //@ let fo = open_frac_borrow('b, ref_initialized_(po), qb/4);
                //@ open [fo]ref_initialized_::<Self>(po)();
                //@ open <Self>.share('a, t, ps);
                //@ open <Self>.share('b, t, po);
                //@ let gs = open_frac_borrow('a, <Self>.full_borrow_content(t, ps), qa/4);
                //@ let go = open_frac_borrow('b, <Self>.full_borrow_content(t, po), qb/4);
                //@ open [gs]<Self>.full_borrow_content(t, ps)();
                //@ open [go]<Self>.full_borrow_content(t, po)();
                /*@
                on_unwind {
                    num::imp::bignum::base_unlend_any(&(*ps).base);
                    num::imp::bignum::base_unlend_any(&(*po).base);
                    open num::imp::bignum::cmp_site(&(*po).base, _, ?second);
                    if !second { leak ref_precreated_token(_, _); }
                    close [gs]<Self>.full_borrow_content(t, ps)();
                    close [go]<Self>.full_borrow_content(t, po)();
                    close_frac_borrow(gs, <Self>.full_borrow_content(t, ps));
                    close_frac_borrow(go, <Self>.full_borrow_content(t, po));
                    close [fs]ref_initialized_::<Self>(ps)();
                    close_frac_borrow(fs, ref_initialized_(ps));
                    close [fo]ref_initialized_::<Self>(po)();
                    close_frac_borrow(fo, ref_initialized_(po));
                }
                @*/
                let r = self.cmp(other);
                //@ num::imp::bignum::base_unlend(&(*ps).base);
                //@ num::imp::bignum::base_unlend(&(*po).base);
                //@ close [gs]<Self>.full_borrow_content(t, ps)();
                //@ close [go]<Self>.full_borrow_content(t, po)();
                //@ close_frac_borrow(gs, <Self>.full_borrow_content(t, ps));
                //@ close_frac_borrow(go, <Self>.full_borrow_content(t, po));
                //@ close [fs]ref_initialized_::<Self>(ps)();
                //@ close_frac_borrow(fs, ref_initialized_(ps));
                //@ close [fo]ref_initialized_::<Self>(po)();
                //@ close_frac_borrow(fo, ref_initialized_(po));
                //@ close std::cmp::Ordering_own(t, r);
                //@ close std::option::Option_own::<std::cmp::Ordering>(t, std::option::Option::Some(r));
                crate::option::Option::Some(r)
            }
        }

        impl crate::cmp::Ord for $name {
            fn cmp(&self, other: &$name) -> crate::cmp::Ordering
            /*@
            req [?fs](*self).size |-> ?ss &*& [fs](*self).base |-> ?bs &*& [?fo](*other).size |-> ?so &*& [fo](*other).base |-> ?bo &*&
                0 < fs &*& 0 < fo;
            @*/
            /*@
            ens [fs](*self).size |-> ss &*& [fo](*other).size |-> so &*&
                num::imp::bignum::base_lent(&(*self).base, ?rs, ?P, ?n, ?vs, fs) &*& [1/2]ref_initialized(rs) &*& [fs/4]P[..length(vs)] |-> vs &*& n <= length(vs) &*&
                std::slice::elems_alive(P, n, std::slice::ReadAccess(fs/4, take(n, vs))) &*&
                num::imp::bignum::base_lent(&(*other).base, ?ro, ?Q, n, ?ws, fo) &*& [1/2]ref_initialized(ro) &*& [fo/4]Q[..length(ws)] |-> ws &*& n <= length(ws) &*&
                std::slice::elems_alive(Q, n, std::slice::ReadAccess(fo/4, take(n, ws)));
            @*/
            // After a panic (`self.base[..sz]` or `other.base[..sz]`, when sz > N): as after a return, except that sz <= N is not known,
            // and so the iterators' parts are there only if sz <= N. base_unlend_any gives both fractions back after either.
            /*@
            on_unwind_ens [fs](*self).size |-> ss &*& [fo](*other).size |-> so &*&
                num::imp::bignum::base_lent(&(*self).base, ?rs, ?P, ?n, ?vs, fs) &*& [1/2]ref_initialized(rs) &*& [fs/4]P[..length(vs)] |-> vs &*&
                (if n <= length(vs) { std::slice::elems_alive(P, n, std::slice::ReadAccess(fs/4, take(n, vs))) } else { true }) &*&
                num::imp::bignum::base_lent(&(*other).base, ?ro, ?Q, n, ?ws, fo) &*& [1/2]ref_initialized(ro) &*& [fo/4]Q[..length(ws)] |-> ws &*&
                (if n <= length(ws) { std::slice::elems_alive(Q, n, std::slice::ReadAccess(fo/4, take(n, ws))) } else { true }) &*&
                num::imp::bignum::cmp_site(&(*other).base, _, _);
            @*/
            /*@
            safety_proof {
                assert [_](<Self>.share(?ks, _t, self)) &*& [_](<Self>.share(?ko, _t, other));
                assert [?qs]lifetime_token(ks);
                open <Self>.share(ks, _t, self);
                open <Self>.share(ko, _t, other);
                let gs = open_frac_borrow(ks, <Self>.full_borrow_content(_t, self), qs/2);
                assert [?qo]lifetime_token(ko);
                let go = open_frac_borrow(ko, <Self>.full_borrow_content(_t, other), qo/2);
                open [gs]<Self>.full_borrow_content(_t, self)();
                open [go]<Self>.full_borrow_content(_t, other)();
                // The `match` on the outcome (T3) serves both runs.
                let outcome = call();
                match outcome {
                    returning(result) => { close std::cmp::Ordering_own(_t, result); }
                    unwinding => {
                        open num::imp::bignum::cmp_site(&(*other).base, _, ?second);
                        if !second { leak ref_precreated_token(_, _); }
                    }
                }
                num::imp::bignum::base_unlend_any(&(*self).base);
                num::imp::bignum::base_unlend_any(&(*other).base);
                close [gs]<Self>.full_borrow_content(_t, self)();
                close [go]<Self>.full_borrow_content(_t, other)();
                close_frac_borrow(gs, <Self>.full_borrow_content(_t, self));
                close_frac_borrow(go, <Self>.full_borrow_content(_t, other));
            }
            @*/
            {
                use crate::cmp::max;
                let sz = max(self.size, other.size);
                //@ let P = num::imp::bignum::base_lend(&(*self).base, sz);
                //@ let Q = num::imp::bignum::base_lend(&(*other).base, sz);
                // The iterators' parts are set aside before the two indexes, which panic if sz > N, so that both panics leave the
                // same state.
                /*@
                if sz <= num::imp::bignum::digits_count(&(*self).base) {
                    close std::slice::elems_alive(P, sz, std::slice::ReadAccess(fs/4, take(sz, Array_elems(bs))));
                    close std::slice::elems_alive(Q, sz, std::slice::ReadAccess(fo/4, take(sz, Array_elems(bo))));
                }
                @*/
                //@ assert ref_precreated_token(&(*other).base, ?ro0);
                //@ close num::imp::bignum::cmp_site(&(*other).base, ro0, false);
                let lhs_digits = &self.base[..sz];
                //@ num::imp::bignum::slice_alive_lend(P, sz);
                let lhs = lhs_digits.iter().cloned().rev();
                //@ num::imp::bignum::slice_alive_unlend(P, sz);
                //@ open num::imp::bignum::cmp_site(&(*other).base, ro0, false);
                //@ close num::imp::bignum::cmp_site(&(*other).base, ro0, true);
                let rhs_digits = &other.base[..sz];
                //@ num::imp::bignum::slice_alive_lend(Q, sz);
                let rhs = rhs_digits.iter().cloned().rev();
                //@ num::imp::bignum::slice_alive_unlend(Q, sz);
                //@ open num::imp::bignum::cmp_site(&(*other).base, ro0, true);
                lhs.cmp(rhs)
            }
        }

        impl crate::clone::Clone for $name {
            fn clone(&self) -> Self
            //@ req thread_token(?t) &*& [_](<Self>.share)(?k, t, self) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <Self>.own(t, result);
            //@ on_unwind_ens false;
            //@ safety_proof { call(); }
            {
                //@ open <Self>.share(k, t, self);
                //@ let f = open_frac_borrow(k, <Self>.full_borrow_content(t, self), q);
                //@ open [f]<Self>.full_borrow_content(t, self)();
                //@ Array_to_array(&(*self).base);
                let r = Self { size: self.size, base: self.base };
                //@ array_to_Array(&(*self).base);
                //@ close [f]<Self>.full_borrow_content(t, self)();
                //@ close_frac_borrow(f, <Self>.full_borrow_content(t, self));
                r
            }
        }

        impl crate::clone::UseCloned for $name {}

        impl crate::fmt::Debug for $name {
            fn fmt(&self, f: &mut crate::fmt::Formatter<'_>) -> crate::fmt::Result {
                let sz = if self.size < 1 { 1 } else { self.size };
                let digitlen = <$ty>::BITS as usize / 4;

                write!(f, "{:#x}", self.base[sz - 1])?;
                for &v in self.base[..sz - 1].iter().rev() {
                    write!(f, "_{:01$x}", v, digitlen)?;
                }
                crate::result::Result::Ok(())
            }
        }
    };
}

/// the digit type for `Big32x40`
pub type Digit32 = u32;

#[cfg(any(target_pointer_width = "16", target_pointer_width = "32"))]
define_bignum!(Big32x40: type=Digit32, n=40);

/// The digit type for `Big64x20`.
pub type Digit64 = u64;

#[cfg(target_pointer_width = "64")]
define_bignum!(Big64x20: type=Digit64, n=20);

#[cfg(any(target_pointer_width = "16", target_pointer_width = "32"))]
pub type Big = Big32x40;
#[cfg(target_pointer_width = "64")]
pub type Big = Big64x20;

#[cfg(any(target_pointer_width = "16", target_pointer_width = "32"))]
pub type Digit = Digit32;
#[cfg(target_pointer_width = "64")]
pub type Digit = Digit64;

// this one is used for testing only.
#[doc(hidden)]
pub mod tests {
    define_bignum!(Big8x3: type=u8, n=3);

// Not used by the proofs. Defined because -trust_fn wants the interpretation of every struct.
/*@

pred <Big8x3>.own(t, v;) = true;
pred <Big8x3>.share(k, t, l) = [_]frac_borrow(k, Big8x3_full_borrow_content(t, l));

lem Big8x3_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Big8x3)
    req lifetime_inclusion(k1, k) == true &*& [_]Big8x3_share(k, t, l);
    ens [_]Big8x3_share(k1, t, l);
{
    open Big8x3_share(k, t, l);
    frac_borrow_mono(k, k1, Big8x3_full_borrow_content(t, l));
    close Big8x3_share(k1, t, l);
    leak Big8x3_share(k1, t, l);
}

lem Big8x3_share_full(k: lifetime_t, t: thread_id_t, l: *Big8x3)
    req atomic_mask(MaskTop) &*& full_borrow(k, Big8x3_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]Big8x3_share(k, t, l) &*& [q]lifetime_token(k);
{
    full_borrow_into_frac_m(k, Big8x3_full_borrow_content(t, l));
    close Big8x3_share(k, t, l);
    leak Big8x3_share(k, t, l);
}

lem Big8x3_fbc_open(t: thread_id_t, l: *Big8x3)
    req [?f]Big8x3_full_borrow_content(t, l)();
    ens [f](*l |-> ?v);
{
    open [f]Big8x3_full_borrow_content(t, l)();
    Array_to_array(&(*l).base);
    close_points_to(l, f);
}

lem Big8x3_fbc_close(t: thread_id_t, l: *Big8x3)
    req [?f](*l |-> ?v);
    ens [f]Big8x3_full_borrow_content(t, l)();
{
    open_points_to(l);
    array_to_Array(&(*l).base);
    close [f]Big8x3_full_borrow_content(t, l)();
}

lem init_ref_Big8x3(p: *Big8x3)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Big8x3_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Big8x3_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open Big8x3_share(k, t, x);
    open_frac_borrow_for_init_ref_lemma(Big8x3_full_borrow_content(t, x), q);
    assert [?fr]Big8x3_full_borrow_content(t, x)();
    Big8x3_fbc_open(t, x);
    init_ref_readonly(p, 1/2);
    assert [fr/2](*x |-> ?v);
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> v);
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<Big8x3>(Ctx, fr, Big8x3_full_borrow_content(t, p), p, Big8x3_full_borrow_content(t, x))() {
            open Ctx();
            Big8x3_fbc_open(t, p);
            end_ref_readonly(p);
            Big8x3_fbc_close(t, x);
        } {
            close Ctx();
            Big8x3_fbc_close(t, p);
            close_frac_borrow_for_init_ref_lemma::<Big8x3>();
        }
    }
    close Big8x3_share(k, t, p);
    leak Big8x3_share(k, t, p);
}

lem Big8x3_sync(t1: thread_id_t)
    req [_]Big8x3_share(?k, ?t, ?l);
    ens [_]Big8x3_share(k, t1, l);
{
    open Big8x3_share(k, t, l);
    produce_lem_ptr_chunk implies_frac(Big8x3_full_borrow_content(t, l), Big8x3_full_borrow_content(t1, l))() {
        Big8x3_fbc_open(t, l);
        Big8x3_fbc_close(t1, l);
    } {
        produce_lem_ptr_chunk implies_frac(Big8x3_full_borrow_content(t1, l), Big8x3_full_borrow_content(t, l))() {
            Big8x3_fbc_open(t1, l);
            Big8x3_fbc_close(t, l);
        } {
            frac_borrow_implies(k, Big8x3_full_borrow_content(t, l), Big8x3_full_borrow_content(t1, l));
        }
    }
    close Big8x3_share(k, t1, l);
    leak Big8x3_share(k, t1, l);
}

// For `digits` of a Big8x3: as for Big64x20 (num::imp::bignum::big64_digits_begin and the lemmas before it), word for word.
pred_ctor big8_rest(x: *Big8x3)(;) = (*x).size |-> ?_ &*& struct_Big8x3_padding(x);

lem big8_fbc_sep(t: thread_id_t, x: *Big8x3)
    req [?f]Big8x3_full_borrow_content(t, x)();
    ens [f]sep_(big8_rest(x), num::imp::bignum::u8_elems(&(*x).base as *u8, 3))();
{
    open [f]Big8x3_full_borrow_content(t, x)();
    Array_to_array(&(*x).base);
    close [f]big8_rest(x)();
    close [f]num::imp::bignum::u8_elems(&(*x).base as *u8, 3)();
    close [f]sep_(big8_rest(x), num::imp::bignum::u8_elems(&(*x).base as *u8, 3))();
}

lem big8_sep_fbc(t: thread_id_t, x: *Big8x3)
    req [?f]sep_(big8_rest(x), num::imp::bignum::u8_elems(&(*x).base as *u8, 3))();
    ens [f]Big8x3_full_borrow_content(t, x)();
{
    open [f]sep_(big8_rest(x), num::imp::bignum::u8_elems(&(*x).base as *u8, 3))();
    open [f]big8_rest(x)();
    open [f]num::imp::bignum::u8_elems(&(*x).base as *u8, 3)();
    array_to_Array(&(*x).base);
    close [f]Big8x3_full_borrow_content(t, x)();
}

lem big8_base_share(k: lifetime_t, t: thread_id_t, x: *Big8x3)
    req [_]frac_borrow(k, Big8x3_full_borrow_content(t, x));
    ens [_]frac_borrow(k, num::imp::bignum::u8_elems(&(*x).base as *u8, 3));
{
    produce_lem_ptr_chunk implies_frac(Big8x3_full_borrow_content(t, x), sep_(big8_rest(x), num::imp::bignum::u8_elems(&(*x).base as *u8, 3)))() {
        big8_fbc_sep(t, x);
    } {
        produce_lem_ptr_chunk implies_frac(sep_(big8_rest(x), num::imp::bignum::u8_elems(&(*x).base as *u8, 3)), Big8x3_full_borrow_content(t, x))() {
            big8_sep_fbc(t, x);
        } {
            frac_borrow_implies(k, Big8x3_full_borrow_content(t, x), sep_(big8_rest(x), num::imp::bignum::u8_elems(&(*x).base as *u8, 3)));
        }
    }
    frac_borrow_split(k, big8_rest(x), num::imp::bignum::u8_elems(&(*x).base as *u8, 3));
}

// (big8_digits_begin and big8_digits_end are at the end of num::imp::bignum: they use the u8 lemmas there.)

@*/
}

// The big numbers of Dragon are plain data (a length and digits). These are the structural predicates, which lets
// VeriFast use the generated contracts of the big-number functions (they have no unsafe code).

/*@

pred <Big64x20>.own(t, v;) = true;
pred <Big64x20>.share(k, t, l) = [_]frac_borrow(k, Big64x20_full_borrow_content(t, l));

lem Big64x20_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Big64x20)
    req lifetime_inclusion(k1, k) == true &*& [_]Big64x20_share(k, t, l);
    ens [_]Big64x20_share(k1, t, l);
{
    open Big64x20_share(k, t, l);
    frac_borrow_mono(k, k1, Big64x20_full_borrow_content(t, l));
    close Big64x20_share(k1, t, l);
    leak Big64x20_share(k1, t, l);
}

lem Big64x20_share_full(k: lifetime_t, t: thread_id_t, l: *Big64x20)
    req atomic_mask(MaskTop) &*& full_borrow(k, Big64x20_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]Big64x20_share(k, t, l) &*& [q]lifetime_token(k);
{
    full_borrow_into_frac_m(k, Big64x20_full_borrow_content(t, l));
    close Big64x20_share(k, t, l);
    leak Big64x20_share(k, t, l);
}

lem Big64x20_fbc_open(t: thread_id_t, l: *Big64x20)
    req [?f]Big64x20_full_borrow_content(t, l)();
    ens [f](*l |-> ?v);
{
    open [f]Big64x20_full_borrow_content(t, l)();
    Array_to_array(&(*l).base);
    close_points_to(l, f);
}

lem Big64x20_fbc_close(t: thread_id_t, l: *Big64x20)
    req [?f](*l |-> ?v);
    ens [f]Big64x20_full_borrow_content(t, l)();
{
    open_points_to(l);
    array_to_Array(&(*l).base);
    close [f]Big64x20_full_borrow_content(t, l)();
}

lem init_ref_Big64x20(p: *Big64x20)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Big64x20_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Big64x20_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open Big64x20_share(k, t, x);
    open_frac_borrow_for_init_ref_lemma(Big64x20_full_borrow_content(t, x), q);
    assert [?fr]Big64x20_full_borrow_content(t, x)();
    Big64x20_fbc_open(t, x);
    init_ref_readonly(p, 1/2);
    assert [fr/2](*x |-> ?v);
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> v);
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<Big64x20>(Ctx, fr, Big64x20_full_borrow_content(t, p), p, Big64x20_full_borrow_content(t, x))() {
            open Ctx();
            Big64x20_fbc_open(t, p);
            end_ref_readonly(p);
            Big64x20_fbc_close(t, x);
        } {
            close Ctx();
            Big64x20_fbc_close(t, p);
            close_frac_borrow_for_init_ref_lemma::<Big64x20>();
        }
    }
    close Big64x20_share(k, t, p);
    leak Big64x20_share(k, t, p);
}

lem Big64x20_sync(t1: thread_id_t)
    req [_]Big64x20_share(?k, ?t, ?l);
    ens [_]Big64x20_share(k, t1, l);
{
    open Big64x20_share(k, t, l);
    produce_lem_ptr_chunk implies_frac(Big64x20_full_borrow_content(t, l), Big64x20_full_borrow_content(t1, l))() {
        Big64x20_fbc_open(t, l);
        Big64x20_fbc_close(t1, l);
    } {
        produce_lem_ptr_chunk implies_frac(Big64x20_full_borrow_content(t1, l), Big64x20_full_borrow_content(t, l))() {
            Big64x20_fbc_open(t1, l);
            Big64x20_fbc_close(t, l);
        } {
            frac_borrow_implies(k, Big64x20_full_borrow_content(t, l), Big64x20_full_borrow_content(t1, l));
        }
    }
    close Big64x20_share(k, t1, l);
    leak Big64x20_share(k, t1, l);
}

// The digits of a big number as an array chunk, for both digit types (the text of a contract in define_bignum! is shared by both).
fix digits_ptr<T, N>(x: *[T; N]) -> *T { x as *T }
fix digits_count<T, N>(x: *[T; N]) -> i32 { int_of_const(typeid(N)) }

// The address of the first element of a slice, for both digit types (as digits_ptr).
fix slice_ptr<T>(s: *[T]) -> *T { s as *T }

// For `mul_digits`: the n elements at p, as one precise predicate, so that a shared slice of digits can be read through one
// fractured borrow. Proved from the shares of the elements (frac_borrow_sep joins them, frac_borrow_implies renames them).
pred_ctor u64_elems(p: *u64, n: i32)(;) = p[..n] |-> ?_;

// The lifetime for which a slice is shared (for a parameter whose lifetime the signature does not name).
lem shared_slice_lifetime<T>(t: thread_id_t, s: *[T]) -> lifetime_t
    req [_](<[T]>.share)(?k, t, s);
    ens [_](<[T]>.share)(k, t, s) &*& result == k;
{
    return k;
}

// A shared slice reference, as its generated contract gives it: its pointer is valid and each element is shared.
lem shared_slice_elems<T>(k: lifetime_t, t: thread_id_t, s: *[T])
    req [_](<[T]>.share)(k, t, s);
    ens [_]array_share::<T>(k, t, slice_ptr(s), s.len()) &*& slice_ptr_valid::<T>(slice_ptr(s), s.len()) == true &*& 0 <= s.len();
{
    open slice_share::<T>()(k, t, s);
    std::slice::array_share_length_nonneg::<T>(k, t, slice_ptr(s), s.len());
}

lem elems_or_empty_length<T>(p: *T, n: i32)
    req [?f]std::slice::elems_or_empty::<T>(p, n, ?vs) &*& 0 <= n;
    ens [f]std::slice::elems_or_empty::<T>(p, n, vs) &*& length(vs) == n;
{
    open [f]std::slice::elems_or_empty::<T>(p, n, vs);
    close [f]std::slice::elems_or_empty::<T>(p, n, vs);
}

// The c elements at p and the n - c after them are the n elements at p.
lem elems_join<T>(p: *T, c: i32, n: i32)
    req [?f]std::slice::elems_or_empty::<T>(p, c, ?w1) &*& [f]std::slice::elems_or_empty::<T>(p + c, n - c, ?w2) &*& 0 <= c &*& c <= n;
    ens [f]std::slice::elems_or_empty::<T>(p, n, append(w1, w2));
{
    open [f]std::slice::elems_or_empty::<T>(p, c, w1);
    open [f]std::slice::elems_or_empty::<T>(p + c, n - c, w2);
    if c == 0 {
        close [f]std::slice::elems_or_empty::<T>(p, n, w2);
    } else if c == n {
        append_nil(w1);
        close [f]std::slice::elems_or_empty::<T>(p, n, w1);
    } else {
        array_join(p);
        close [f]std::slice::elems_or_empty::<T>(p, n, append(w1, w2));
    }
}

// What mul_inner's on_unwind_ens gives for one of its slices (half lent to an iterator, half in two parts): the caller's part again.
lem slice_read_unwound<T>(p: *T, n: i32)
    req std::slice::slice_alive::<T>(p, n, std::slice::SliceRead(?h, ?vs)) &*&
        [h]std::slice::elems_or_empty::<T>(p, ?c, ?w1) &*& [h]std::slice::elems_or_empty::<T>(p + c, n - c, ?w2) &*&
        append(w1, w2) == vs &*& 0 <= c &*& c <= n;
    ens [2*h]std::slice::elems_or_empty::<T>(p, n, vs);
{
    elems_join(p, c, n);
    open std::slice::slice_alive::<T>(p, n, _);
}

// The same, for the one slice_alive chunk left (of element type T), found by its form.
lem slice_read_unwound_any<T>()
    req std::slice::slice_alive::<T>(?p, ?n, std::slice::SliceRead(?h, ?vs)) &*&
        [h]std::slice::elems_or_empty::<T>(p, ?c, ?w1) &*& [h]std::slice::elems_or_empty::<T>(p + c, n - c, ?w2) &*&
        append(w1, w2) == vs &*& 0 <= c &*& c <= n;
    ens [2*h]std::slice::elems_or_empty::<T>(p, n, vs);
{
    slice_read_unwound(p, n);
}

// One more element read, at the end of the c elements at p.
lem elems_snoc<T>(p: *T, c: i32)
    req [?f]std::slice::elems_or_empty::<T>(p, c, ?w1) &*& [f](*(p + c) |-> ?x) &*& 0 <= c;
    ens [f]std::slice::elems_or_empty::<T>(p, c + 1, append(w1, cons(x, nil)));
{
    open [f]std::slice::elems_or_empty::<T>(p, c, w1);
    points_to_limits(p + c);
    close [f]array::<T>(p + c + 1, 0, nil);
    close [f]array::<T>(p + c, 1, cons(x, nil));
    if c != 0 { array_join(p); }
    close [f]std::slice::elems_or_empty::<T>(p, c + 1, append(w1, cons(x, nil)));
}

lem u64_fbc_elems1(t: thread_id_t, p: *u64)
    req [?f]u64_full_borrow_content(t, p)();
    ens [f]u64_elems(p, 1)();
{
    open [f]u64_full_borrow_content(t, p)();
    assert [f](*p |-> ?v);
    points_to_limits(p);
    close [f]array::<u64>(p + 1, 0, nil);
    close [f]array::<u64>(p, 1, cons(v, nil));
    close [f]u64_elems(p, 1)();
}

lem u64_elems1_fbc(t: thread_id_t, p: *u64)
    req [?f]u64_elems(p, 1)();
    ens [f]u64_full_borrow_content(t, p)();
{
    open [f]u64_elems(p, 1)();
    open [f]array::<u64>(p, 1, _);
    open [f]array::<u64>(p + 1, 0, _);
    close [f]u64_full_borrow_content(t, p)();
}

lem u64_sep_elems(t: thread_id_t, p: *u64, n: i32)
    req [?f]sep_(u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1))() &*& 1 < n;
    ens [f]u64_elems(p, n)();
{
    open [f]sep_(u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1))();
    open [f]u64_full_borrow_content(t, p)();
    open [f]u64_elems(p + 1, n - 1)();
    assert [f](*p |-> ?v) &*& [f]array::<u64>(p + 1, n - 1, ?vs);
    points_to_limits(p);
    close [f]array::<u64>(p, n, cons(v, vs));
    close [f]u64_elems(p, n)();
}

lem u64_elems_sep(t: thread_id_t, p: *u64, n: i32)
    req [?f]u64_elems(p, n)() &*& 1 < n;
    ens [f]sep_(u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1))();
{
    open [f]u64_elems(p, n)();
    open [f]array::<u64>(p, n, _);
    close [f]u64_full_borrow_content(t, p)();
    close [f]u64_elems(p + 1, n - 1)();
    close [f]sep_(u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1))();
}

// The n > 0 elements of a shared array of u64s, as one fractured borrow.
lem u64_elems_borrow(k: lifetime_t, t: thread_id_t, p: *u64, n: i32)
    req [_]array_share::<u64>(k, t, p, n) &*& 0 < n;
    ens [_]frac_borrow(k, u64_elems(p, n));
{
    open array_share::<u64>(k, t, p, n);
    open u64_share(k, t, p);
    if n == 1 {
        produce_lem_ptr_chunk implies_frac(u64_full_borrow_content(t, p), u64_elems(p, 1))() {
            u64_fbc_elems1(t, p);
        } {
            produce_lem_ptr_chunk implies_frac(u64_elems(p, 1), u64_full_borrow_content(t, p))() {
                u64_elems1_fbc(t, p);
            } {
                frac_borrow_implies(k, u64_full_borrow_content(t, p), u64_elems(p, 1));
            }
        }
    } else {
        u64_elems_borrow(k, t, p + 1, n - 1);
        frac_borrow_sep(k, u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1));
        produce_lem_ptr_chunk implies_frac(sep_(u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1)), u64_elems(p, n))() {
            u64_sep_elems(t, p, n);
        } {
            produce_lem_ptr_chunk implies_frac(u64_elems(p, n), sep_(u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1)))() {
                u64_elems_sep(t, p, n);
            } {
                frac_borrow_implies(k, sep_(u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1)), u64_elems(p, n));
            }
        }
    }
}

// Reading the n elements of a shared array of u64s for a while: a part of them, and the token that gives it back.
pred u64_read_token(k: lifetime_t, t: thread_id_t, p: *u64, n: i32, g: real, q: real) =
    0 <= n &*& if n == 0 { [q]lifetime_token(k) } else { close_frac_borrow_token(g, u64_elems(p, n), q, k) };

lem u64_read_begin(k: lifetime_t, t: thread_id_t, p: *u64, n: i32, q: real) -> real
    nonghost_callers_only
    req [_]array_share::<u64>(k, t, p, n) &*& [q]lifetime_token(k) &*& 0 <= n;
    ens [result]std::slice::elems_or_empty::<u64>(p, n, ?vs) &*& u64_read_token(k, t, p, n, result, q) &*& 0 < result;
{
    if n == 0 {
        close std::slice::elems_or_empty::<u64>(p, 0, nil);
        close u64_read_token(k, t, p, n, 1, q);
        return 1;
    } else {
        u64_elems_borrow(k, t, p, n);
        let g = open_frac_borrow(k, u64_elems(p, n), q);
        open [g]u64_elems(p, n)();
        assert [g]array::<u64>(p, n, ?vs);
        close [g]std::slice::elems_or_empty::<u64>(p, n, vs);
        close u64_read_token(k, t, p, n, g, q);
        return g;
    }
}

lem u64_read_end(k: lifetime_t, t: thread_id_t, p: *u64, n: i32)
    nonghost_callers_only
    req u64_read_token(k, t, p, n, ?g, ?q) &*& [g]std::slice::elems_or_empty::<u64>(p, n, ?vs);
    ens [q]lifetime_token(k);
{
    open u64_read_token(k, t, p, n, g, q);
    open [g]std::slice::elems_or_empty::<u64>(p, n, vs);
    if n == 0 {
    } else {
        close [g]u64_elems(p, n)();
        close_frac_borrow(g, u64_elems(p, n));
    }
}

// The converse of u64_elems_borrow: one fractured borrow of n > 0 u64s gives a share of each.
// (l is any list of length n: it makes the recursion decrease.)
lem u64_elems_shares(k: lifetime_t, t: thread_id_t, p: *u64, n: i32, l: list<u64>)
    req [_]frac_borrow(k, u64_elems(p, n)) &*& 0 < n &*& length(l) == n;
    ens array_share::<u64>(k, t, p, n);
{
    match l { nil => {} cons(l0, l1) => {
    if n == 1 {
        produce_lem_ptr_chunk implies_frac(u64_elems(p, 1), u64_full_borrow_content(t, p))() {
            u64_elems1_fbc(t, p);
        } {
            produce_lem_ptr_chunk implies_frac(u64_full_borrow_content(t, p), u64_elems(p, 1))() {
                u64_fbc_elems1(t, p);
            } {
                frac_borrow_implies(k, u64_elems(p, 1), u64_full_borrow_content(t, p));
            }
        }
        close array_share::<u64>(k, t, p + 1, 0);
        leak array_share::<u64>(k, t, p + 1, 0);
    } else {
        produce_lem_ptr_chunk implies_frac(u64_elems(p, n), sep_(u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1)))() {
            u64_elems_sep(t, p, n);
        } {
            produce_lem_ptr_chunk implies_frac(sep_(u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1)), u64_elems(p, n))() {
                u64_sep_elems(t, p, n);
            } {
                frac_borrow_implies(k, u64_elems(p, n), sep_(u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1)));
            }
        }
        frac_borrow_split(k, u64_full_borrow_content(t, p), u64_elems(p + 1, n - 1));
        u64_elems_shares(k, t, p + 1, n - 1, l1);
        leak array_share::<u64>(k, t, p + 1, n - 1);
    }
    close u64_share(k, t, p);
    leak u64_share(k, t, p);
    close array_share::<u64>(k, t, p, n);
    } }
}

// The first m of n shared elements are shared.
lem array_share_take<T>(k: lifetime_t, t: thread_id_t, p: *T, n: i32, m: i32)
    req [_]array_share::<T>(k, t, p, n) &*& 0 <= m &*& m <= n;
    ens array_share::<T>(k, t, p, m);
{
    if m == 0 {
        close array_share::<T>(k, t, p, 0);
    } else {
        open array_share::<T>(k, t, p, n);
        array_share_take::<T>(k, t, p + 1, n - 1, m - 1);
        leak array_share::<T>(k, t, p + 1, m - 1);
        close array_share::<T>(k, t, p, m);
    }
}

// For `digits` of a Big64x20: its size and padding, and its digits, as two parts of its full_borrow_content.
pred_ctor big64_rest(x: *Big64x20)(;) = (*x).size |-> ?_ &*& struct_Big64x20_padding(x);

lem big64_fbc_sep(t: thread_id_t, x: *Big64x20)
    req [?f]Big64x20_full_borrow_content(t, x)();
    ens [f]sep_(big64_rest(x), u64_elems(&(*x).base as *u64, 20))();
{
    open [f]Big64x20_full_borrow_content(t, x)();
    Array_to_array(&(*x).base);
    close [f]big64_rest(x)();
    close [f]u64_elems(&(*x).base as *u64, 20)();
    close [f]sep_(big64_rest(x), u64_elems(&(*x).base as *u64, 20))();
}

lem big64_sep_fbc(t: thread_id_t, x: *Big64x20)
    req [?f]sep_(big64_rest(x), u64_elems(&(*x).base as *u64, 20))();
    ens [f]Big64x20_full_borrow_content(t, x)();
{
    open [f]sep_(big64_rest(x), u64_elems(&(*x).base as *u64, 20))();
    open [f]big64_rest(x)();
    open [f]u64_elems(&(*x).base as *u64, 20)();
    array_to_Array(&(*x).base);
    close [f]Big64x20_full_borrow_content(t, x)();
}

// The digits of a shared Big64x20 are shared, as an array.
lem big64_base_share(k: lifetime_t, t: thread_id_t, x: *Big64x20)
    req [_]frac_borrow(k, Big64x20_full_borrow_content(t, x));
    ens [_]frac_borrow(k, u64_elems(&(*x).base as *u64, 20));
{
    produce_lem_ptr_chunk implies_frac(Big64x20_full_borrow_content(t, x), sep_(big64_rest(x), u64_elems(&(*x).base as *u64, 20)))() {
        big64_fbc_sep(t, x);
    } {
        produce_lem_ptr_chunk implies_frac(sep_(big64_rest(x), u64_elems(&(*x).base as *u64, 20)), Big64x20_full_borrow_content(t, x))() {
            big64_sep_fbc(t, x);
        } {
            frac_borrow_implies(k, Big64x20_full_borrow_content(t, x), sep_(big64_rest(x), u64_elems(&(*x).base as *u64, 20)));
        }
    }
    frac_borrow_split(k, big64_rest(x), u64_elems(&(*x).base as *u64, 20));
}

// `&self.base[..self.size]` in `digits`, for a Big64x20 shared for k. The reference r to the digits is set up from the share of the
// digits (init_ref_share), so that it is shared for k too. For the indexing, it lends: a part of r's digits (through r's share), a part
// of r's ref_initialized, and a part of *x's size (through x's share). digits_end takes them back, and gives the share of the first s
// digits at r, with the token.
pred big64_digits_lent(k: lifetime_t, t: thread_id_t, x: *Big64x20, r: *[u64; 20], s: usize, q: real, f1: real, f2: real, f3: real) =
    close_frac_borrow_token(f1, ref_initialized_(r), q/4, k) &*&
    close_frac_borrow_token(f2, u64_elems(r as *u64, 20), q/4, k) &*&
    close_frac_borrow_token(f3, Big64x20_full_borrow_content(t, x), q/4, k) &*&
    [f3]struct_Big64x20_padding(x) &*&
    [_]array_share::<u64>(k, t, r as *u64, 20) &*& slice_ptr_valid::<u64>(r as *u64, 20) == true;

lem big64_digits_begin(k: lifetime_t, t: thread_id_t, x: *Big64x20, q: real)
    nonghost_callers_only
    req [_]Big64x20_share(k, t, x) &*& [q]lifetime_token(k);
    ens [q/4]lifetime_token(k) &*& ref_precreated_token(&(*x).base, ?r) &*& [?f1]ref_initialized(r) &*&
        [?f2](r as *u64)[..20] |-> ?vs &*& slice_ptr_valid::<u64>(r as *u64, 20) == true &*&
        [?f3](*x).size |-> ?s &*& [f3](*x).base |-> ?b &*& big64_digits_lent(k, t, x, r, s, q, f1, f2, f3);
{
    open Big64x20_share(k, t, x);
    big64_base_share(k, t, x);
    // The pointer facts of the share of an array: from the digits themselves, read once.
    let g0 = open_frac_borrow(k, u64_elems(&(*x).base as *u64, 20), q/4);
    open [g0]u64_elems(&(*x).base as *u64, 20)();
    let P = &(*x).base as *u64;
    open [g0]array::<u64>(P, 20, ?vs0);
    points_to_limits(P);
    open [g0]points_to(P, ?v0);
    to_u8s_(P);
    from_u8s_(P);
    close [g0]points_to(P, v0);
    close [g0]array::<u64>(P, 20, vs0);
    close [g0]u64_elems(&(*x).base as *u64, 20)();
    close_frac_borrow(g0, u64_elems(&(*x).base as *u64, 20));
    u64_elems_shares(k, t, &(*x).base as *u64, 20, vs0);
    close Array_share::<u64, 20>()(k, t, &(*x).base);
    leak Array_share::<u64, 20>()(k, t, &(*x).base);
    let r = precreate_ref(&(*x).base);
    produce_type_interp::<[u64; 20]>();
    init_ref_share::<[u64; 20]>(k, t, r);
    leak type_interp::<[u64; 20]>();
    open Array_share::<u64, 20>()(k, t, r);
    let f1 = open_frac_borrow(k, ref_initialized_(r), q/4);
    open [f1]ref_initialized_::<[u64; 20]>(r)();
    u64_elems_borrow(k, t, r as *u64, 20);
    let f2 = open_frac_borrow(k, u64_elems(r as *u64, 20), q/4);
    open [f2]u64_elems(r as *u64, 20)();
    let f3 = open_frac_borrow(k, Big64x20_full_borrow_content(t, x), q/4);
    open [f3]Big64x20_full_borrow_content(t, x)();
    assert [f3](*x).size |-> ?s;
    close big64_digits_lent(k, t, x, r, s, q, f1, f2, f3);
}

// After a panic of `&self.base[..self.size]` (size > 20): the loans end, and the token is back.
lem big64_digits_abort(k: lifetime_t, t: thread_id_t, x: *Big64x20)
    nonghost_callers_only
    req big64_digits_lent(k, t, x, ?r, ?s, ?q, ?f1, ?f2, ?f3) &*& [f1]ref_initialized(r) &*& [f2](r as *u64)[..20] |-> ?vs &*&
        [f3](*x).size |-> s &*& [f3](*x).base |-> ?b &*& [q/4]lifetime_token(k);
    ens [q]lifetime_token(k);
{
    open big64_digits_lent(k, t, x, r, s, q, f1, f2, f3);
    close [f1]ref_initialized_::<[u64; 20]>(r)();
    close_frac_borrow(f1, ref_initialized_(r));
    close [f2]u64_elems(r as *u64, 20)();
    close_frac_borrow(f2, u64_elems(r as *u64, 20));
    close [f3]Big64x20_full_borrow_content(t, x)();
    close_frac_borrow(f3, Big64x20_full_borrow_content(t, x));
}

lem big64_digits_end(k: lifetime_t, t: thread_id_t, x: *Big64x20)
    nonghost_callers_only
    req big64_digits_lent(k, t, x, ?r, ?s, ?q, ?f1, ?f2, ?f3) &*& [f1]ref_initialized(r) &*& [f2](r as *u64)[..20] |-> ?vs &*&
        [f3](*x).size |-> s &*& [f3](*x).base |-> ?b &*& [q/4]lifetime_token(k) &*& s <= 20;
    ens [q]lifetime_token(k) &*& array_share::<u64>(k, t, r as *u64, s) &*& slice_ptr_valid::<u64>(r as *u64, s) == true;
{
    open big64_digits_lent(k, t, x, r, s, q, f1, f2, f3);
    close [f1]ref_initialized_::<[u64; 20]>(r)();
    close_frac_borrow(f1, ref_initialized_(r));
    close [f2]u64_elems(r as *u64, 20)();
    close_frac_borrow(f2, u64_elems(r as *u64, 20));
    close [f3]Big64x20_full_borrow_content(t, x)();
    close_frac_borrow(f3, Big64x20_full_borrow_content(t, x));
    array_share_take::<u64>(k, t, r as *u64, 20, s);
}

// What `digits` gives besides the share of its result, after a return (ok: the read token of the digits) or a panic (the rest of
// the token). One form for both, so that the caller's on_unwind block, which runs after either a panic of `digits` or one of the
// next call on the same line, can tell which happened.
pred u64_digits_out(k: lifetime_t, t: thread_id_t, p: *u64, n: i32, f: real, q: real, ok: bool) =
    if ok { u64_read_token(k, t, p, n, f, q) } else { [q]lifetime_token(k) };

// Owning an array of u64s is owning each element, which says nothing.
lem u64s_own(t: thread_id_t, vs: list<u64>)
    req true;
    ens foreach(vs, own::<u64>(t));
{
    match vs {
        nil => { close foreach(nil, own::<u64>(t)); }
        cons(v, vs0) => {
            u64s_own(t, vs0);
            close u64_own(t, v);
            close own::<u64>(t)(v);
            close foreach(vs, own::<u64>(t));
        }
    }
}

lem u64_array_own(t: thread_id_t, p: *[u64; 20])
    req [?f](*p |-> ?v);
    ens [f](*p |-> v) &*& (<[u64; 20]>.own)(t, v);
{
    u64s_own(t, Array_elems(v));
    close Array_own::<u64, 20>()(t, v);
}

// The same for u8 (the digits of the test-only Big8x3), word for word.
pred_ctor u8_elems(p: *u8, n: i32)(;) = p[..n] |-> ?_;

lem u8_fbc_elems1(t: thread_id_t, p: *u8)
    req [?f]u8_full_borrow_content(t, p)();
    ens [f]u8_elems(p, 1)();
{
    open [f]u8_full_borrow_content(t, p)();
    assert [f](*p |-> ?v);
    points_to_limits(p);
    close [f]array::<u8>(p + 1, 0, nil);
    close [f]array::<u8>(p, 1, cons(v, nil));
    close [f]u8_elems(p, 1)();
}

lem u8_elems1_fbc(t: thread_id_t, p: *u8)
    req [?f]u8_elems(p, 1)();
    ens [f]u8_full_borrow_content(t, p)();
{
    open [f]u8_elems(p, 1)();
    open [f]array::<u8>(p, 1, _);
    open [f]array::<u8>(p + 1, 0, _);
    close [f]u8_full_borrow_content(t, p)();
}

lem u8_sep_elems(t: thread_id_t, p: *u8, n: i32)
    req [?f]sep_(u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1))() &*& 1 < n;
    ens [f]u8_elems(p, n)();
{
    open [f]sep_(u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1))();
    open [f]u8_full_borrow_content(t, p)();
    open [f]u8_elems(p + 1, n - 1)();
    assert [f](*p |-> ?v) &*& [f]array::<u8>(p + 1, n - 1, ?vs);
    points_to_limits(p);
    close [f]array::<u8>(p, n, cons(v, vs));
    close [f]u8_elems(p, n)();
}

lem u8_elems_sep(t: thread_id_t, p: *u8, n: i32)
    req [?f]u8_elems(p, n)() &*& 1 < n;
    ens [f]sep_(u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1))();
{
    open [f]u8_elems(p, n)();
    open [f]array::<u8>(p, n, _);
    close [f]u8_full_borrow_content(t, p)();
    close [f]u8_elems(p + 1, n - 1)();
    close [f]sep_(u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1))();
}

lem u8_elems_borrow(k: lifetime_t, t: thread_id_t, p: *u8, n: i32)
    req [_]array_share::<u8>(k, t, p, n) &*& 0 < n;
    ens [_]frac_borrow(k, u8_elems(p, n));
{
    open array_share::<u8>(k, t, p, n);
    open u8_share(k, t, p);
    if n == 1 {
        produce_lem_ptr_chunk implies_frac(u8_full_borrow_content(t, p), u8_elems(p, 1))() {
            u8_fbc_elems1(t, p);
        } {
            produce_lem_ptr_chunk implies_frac(u8_elems(p, 1), u8_full_borrow_content(t, p))() {
                u8_elems1_fbc(t, p);
            } {
                frac_borrow_implies(k, u8_full_borrow_content(t, p), u8_elems(p, 1));
            }
        }
    } else {
        u8_elems_borrow(k, t, p + 1, n - 1);
        frac_borrow_sep(k, u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1));
        produce_lem_ptr_chunk implies_frac(sep_(u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1)), u8_elems(p, n))() {
            u8_sep_elems(t, p, n);
        } {
            produce_lem_ptr_chunk implies_frac(u8_elems(p, n), sep_(u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1)))() {
                u8_elems_sep(t, p, n);
            } {
                frac_borrow_implies(k, sep_(u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1)), u8_elems(p, n));
            }
        }
    }
}

lem u8_elems_shares(k: lifetime_t, t: thread_id_t, p: *u8, n: i32, l: list<u8>)
    req [_]frac_borrow(k, u8_elems(p, n)) &*& 0 < n &*& length(l) == n;
    ens array_share::<u8>(k, t, p, n);
{
    match l { nil => {} cons(l0, l1) => {
    if n == 1 {
        produce_lem_ptr_chunk implies_frac(u8_elems(p, 1), u8_full_borrow_content(t, p))() {
            u8_elems1_fbc(t, p);
        } {
            produce_lem_ptr_chunk implies_frac(u8_full_borrow_content(t, p), u8_elems(p, 1))() {
                u8_fbc_elems1(t, p);
            } {
                frac_borrow_implies(k, u8_elems(p, 1), u8_full_borrow_content(t, p));
            }
        }
        close array_share::<u8>(k, t, p + 1, 0);
        leak array_share::<u8>(k, t, p + 1, 0);
    } else {
        produce_lem_ptr_chunk implies_frac(u8_elems(p, n), sep_(u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1)))() {
            u8_elems_sep(t, p, n);
        } {
            produce_lem_ptr_chunk implies_frac(sep_(u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1)), u8_elems(p, n))() {
                u8_sep_elems(t, p, n);
            } {
                frac_borrow_implies(k, u8_elems(p, n), sep_(u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1)));
            }
        }
        frac_borrow_split(k, u8_full_borrow_content(t, p), u8_elems(p + 1, n - 1));
        u8_elems_shares(k, t, p + 1, n - 1, l1);
        leak array_share::<u8>(k, t, p + 1, n - 1);
    }
    close u8_share(k, t, p);
    leak u8_share(k, t, p);
    close array_share::<u8>(k, t, p, n);
    } }
}

pred u8_read_token(k: lifetime_t, t: thread_id_t, p: *u8, n: i32, g: real, q: real) =
    0 <= n &*& if n == 0 { [q]lifetime_token(k) } else { close_frac_borrow_token(g, u8_elems(p, n), q, k) };

lem u8_read_begin(k: lifetime_t, t: thread_id_t, p: *u8, n: i32, q: real) -> real
    nonghost_callers_only
    req [_]array_share::<u8>(k, t, p, n) &*& [q]lifetime_token(k) &*& 0 <= n;
    ens [result]std::slice::elems_or_empty::<u8>(p, n, ?vs) &*& u8_read_token(k, t, p, n, result, q) &*& 0 < result;
{
    if n == 0 {
        close std::slice::elems_or_empty::<u8>(p, 0, nil);
        close u8_read_token(k, t, p, n, 1, q);
        return 1;
    } else {
        u8_elems_borrow(k, t, p, n);
        let g = open_frac_borrow(k, u8_elems(p, n), q);
        open [g]u8_elems(p, n)();
        assert [g]array::<u8>(p, n, ?vs);
        close [g]std::slice::elems_or_empty::<u8>(p, n, vs);
        close u8_read_token(k, t, p, n, g, q);
        return g;
    }
}

lem u8_read_end(k: lifetime_t, t: thread_id_t, p: *u8, n: i32)
    nonghost_callers_only
    req u8_read_token(k, t, p, n, ?g, ?q) &*& [g]std::slice::elems_or_empty::<u8>(p, n, ?vs);
    ens [q]lifetime_token(k);
{
    open u8_read_token(k, t, p, n, g, q);
    open [g]std::slice::elems_or_empty::<u8>(p, n, vs);
    if n == 0 {
    } else {
        close [g]u8_elems(p, n)();
        close_frac_borrow(g, u8_elems(p, n));
    }
}

pred u8_digits_out(k: lifetime_t, t: thread_id_t, p: *u8, n: i32, f: real, q: real, ok: bool) =
    if ok { u8_read_token(k, t, p, n, f, q) } else { [q]lifetime_token(k) };

lem u8s_own(t: thread_id_t, vs: list<u8>)
    req true;
    ens foreach(vs, own::<u8>(t));
{
    match vs {
        nil => { close foreach(nil, own::<u8>(t)); }
        cons(v, vs0) => {
            u8s_own(t, vs0);
            close u8_own(t, v);
            close own::<u8>(t)(v);
            close foreach(vs, own::<u8>(t));
        }
    }
}

lem u8_array_own(t: thread_id_t, p: *[u8; 3])
    req [?f](*p |-> ?v);
    ens [f](*p |-> v) &*& (<[u8; 3]>.own)(t, v);
{
    u8s_own(t, Array_elems(v));
    close Array_own::<u8, 3>()(t, v);
}

// `self.digits()` in `mul_digits`: *x (which mul_digits holds whole) is lent for k to a new shared reference r, as lend_Big in
// lib.rs does, except that the half of *x that stays is given out, so that mul_digits can read `self.size`.
pred big64_lent(k: lifetime_t, t: thread_id_t, x: *Big64x20, r: *Big64x20) =
    borrow_end_token(k, scaledp(1/2, Big64x20_full_borrow_content(t, r))) &*&
    [1/2]ref_initialized(r) &*&
    ref_readonly_end_token(r, x, 1/2);

lem lend_big64(k: lifetime_t, t: thread_id_t, x: *Big64x20)
    nonghost_callers_only
    req *x |-> ?v;
    ens [1/2](*x |-> v) &*& ref_precreated_token(x, ?r) &*& [1/2]ref_initialized(r) &*& [_]Big64x20_share(k, t, r) &*& big64_lent(k, t, x, r);
{
    let r = precreate_ref(x);
    init_ref_readonly(r, 1/2);
    Big64x20_fbc_close(t, r);
    close scaledp(1/2, Big64x20_full_borrow_content(t, r))();
    borrow(k, scaledp(1/2, Big64x20_full_borrow_content(t, r)));
    full_borrow_into_frac(k, scaledp(1/2, Big64x20_full_borrow_content(t, r)));
    frac_borrow_implies_scaled(k, 1/2, Big64x20_full_borrow_content(t, r));
    close Big64x20_share(k, t, r);
    leak Big64x20_share(k, t, r);
    close big64_lent(k, t, x, r);
}

lem unlend_big64(k: lifetime_t, x: *Big64x20)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& big64_lent(k, ?t, x, ?r) &*& [1/2]ref_initialized(r) &*& [1/2](*x |-> ?v);
    ens *x |-> v;
{
    open big64_lent(k, t, x, r);
    borrow_end(k, scaledp(1/2, Big64x20_full_borrow_content(t, r)));
    open scaledp(1/2, Big64x20_full_borrow_content(t, r))();
    Big64x20_fbc_open(t, r);
    end_ref_readonly(r);
}

// The same for a Big8x3.
pred big8_lent(k: lifetime_t, t: thread_id_t, x: *num::imp::bignum::tests::Big8x3, r: *num::imp::bignum::tests::Big8x3) =
    borrow_end_token(k, scaledp(1/2, num::imp::bignum::tests::Big8x3_full_borrow_content(t, r))) &*&
    [1/2]ref_initialized(r) &*&
    ref_readonly_end_token(r, x, 1/2);

lem lend_big8(k: lifetime_t, t: thread_id_t, x: *num::imp::bignum::tests::Big8x3)
    nonghost_callers_only
    req *x |-> ?v;
    ens [1/2](*x |-> v) &*& ref_precreated_token(x, ?r) &*& [1/2]ref_initialized(r) &*& [_]num::imp::bignum::tests::Big8x3_share(k, t, r) &*& big8_lent(k, t, x, r);
{
    let r = precreate_ref(x);
    init_ref_readonly(r, 1/2);
    num::imp::bignum::tests::Big8x3_fbc_close(t, r);
    close scaledp(1/2, num::imp::bignum::tests::Big8x3_full_borrow_content(t, r))();
    borrow(k, scaledp(1/2, num::imp::bignum::tests::Big8x3_full_borrow_content(t, r)));
    full_borrow_into_frac(k, scaledp(1/2, num::imp::bignum::tests::Big8x3_full_borrow_content(t, r)));
    frac_borrow_implies_scaled(k, 1/2, num::imp::bignum::tests::Big8x3_full_borrow_content(t, r));
    close num::imp::bignum::tests::Big8x3_share(k, t, r);
    leak num::imp::bignum::tests::Big8x3_share(k, t, r);
    close big8_lent(k, t, x, r);
}

lem unlend_big8(k: lifetime_t, x: *num::imp::bignum::tests::Big8x3)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& big8_lent(k, ?t, x, ?r) &*& [1/2]ref_initialized(r) &*& [1/2](*x |-> ?v);
    ens *x |-> v;
{
    open big8_lent(k, t, x, r);
    borrow_end(k, scaledp(1/2, num::imp::bignum::tests::Big8x3_full_borrow_content(t, r)));
    open scaledp(1/2, num::imp::bignum::tests::Big8x3_full_borrow_content(t, r))();
    num::imp::bignum::tests::Big8x3_fbc_open(t, r);
    end_ref_readonly(r);
}

// `digits` of a Big8x3: as big64_digits_begin and big64_digits_end, word for word.
pred big8_digits_lent(k: lifetime_t, t: thread_id_t, x: *num::imp::bignum::tests::Big8x3, r: *[u8; 3], s: usize, q: real, f1: real, f2: real, f3: real) =
    close_frac_borrow_token(f1, ref_initialized_(r), q/4, k) &*&
    close_frac_borrow_token(f2, u8_elems(r as *u8, 3), q/4, k) &*&
    close_frac_borrow_token(f3, num::imp::bignum::tests::Big8x3_full_borrow_content(t, x), q/4, k) &*&
    [f3]num::imp::bignum::tests::struct_Big8x3_padding(x) &*&
    [_]array_share::<u8>(k, t, r as *u8, 3) &*& slice_ptr_valid::<u8>(r as *u8, 3) == true;

lem big8_digits_begin(k: lifetime_t, t: thread_id_t, x: *num::imp::bignum::tests::Big8x3, q: real)
    nonghost_callers_only
    req [_]num::imp::bignum::tests::Big8x3_share(k, t, x) &*& [q]lifetime_token(k);
    ens [q/4]lifetime_token(k) &*& ref_precreated_token(&(*x).base, ?r) &*& [?f1]ref_initialized(r) &*&
        [?f2](r as *u8)[..3] |-> ?vs &*& slice_ptr_valid::<u8>(r as *u8, 3) == true &*&
        [?f3](*x).size |-> ?s &*& [f3](*x).base |-> ?b &*& big8_digits_lent(k, t, x, r, s, q, f1, f2, f3);
{
    open num::imp::bignum::tests::Big8x3_share(k, t, x);
    num::imp::bignum::tests::big8_base_share(k, t, x);
    let g0 = open_frac_borrow(k, u8_elems(&(*x).base as *u8, 3), q/4);
    open [g0]u8_elems(&(*x).base as *u8, 3)();
    let P = &(*x).base as *u8;
    open [g0]array::<u8>(P, 3, ?vs0);
    points_to_limits(P);
    open [g0]points_to(P, ?v0);
    to_u8s_(P);
    from_u8s_(P);
    close [g0]points_to(P, v0);
    close [g0]array::<u8>(P, 3, vs0);
    close [g0]u8_elems(&(*x).base as *u8, 3)();
    close_frac_borrow(g0, u8_elems(&(*x).base as *u8, 3));
    u8_elems_shares(k, t, &(*x).base as *u8, 3, vs0);
    close Array_share::<u8, 3>()(k, t, &(*x).base);
    leak Array_share::<u8, 3>()(k, t, &(*x).base);
    let r = precreate_ref(&(*x).base);
    produce_type_interp::<[u8; 3]>();
    init_ref_share::<[u8; 3]>(k, t, r);
    leak type_interp::<[u8; 3]>();
    open Array_share::<u8, 3>()(k, t, r);
    let f1 = open_frac_borrow(k, ref_initialized_(r), q/4);
    open [f1]ref_initialized_::<[u8; 3]>(r)();
    u8_elems_borrow(k, t, r as *u8, 3);
    let f2 = open_frac_borrow(k, u8_elems(r as *u8, 3), q/4);
    open [f2]u8_elems(r as *u8, 3)();
    let f3 = open_frac_borrow(k, num::imp::bignum::tests::Big8x3_full_borrow_content(t, x), q/4);
    open [f3]num::imp::bignum::tests::Big8x3_full_borrow_content(t, x)();
    assert [f3](*x).size |-> ?s;
    close big8_digits_lent(k, t, x, r, s, q, f1, f2, f3);
}

lem big8_digits_abort(k: lifetime_t, t: thread_id_t, x: *num::imp::bignum::tests::Big8x3)
    nonghost_callers_only
    req big8_digits_lent(k, t, x, ?r, ?s, ?q, ?f1, ?f2, ?f3) &*& [f1]ref_initialized(r) &*& [f2](r as *u8)[..3] |-> ?vs &*&
        [f3](*x).size |-> s &*& [f3](*x).base |-> ?b &*& [q/4]lifetime_token(k);
    ens [q]lifetime_token(k);
{
    open big8_digits_lent(k, t, x, r, s, q, f1, f2, f3);
    close [f1]ref_initialized_::<[u8; 3]>(r)();
    close_frac_borrow(f1, ref_initialized_(r));
    close [f2]u8_elems(r as *u8, 3)();
    close_frac_borrow(f2, u8_elems(r as *u8, 3));
    close [f3]num::imp::bignum::tests::Big8x3_full_borrow_content(t, x)();
    close_frac_borrow(f3, num::imp::bignum::tests::Big8x3_full_borrow_content(t, x));
}

lem big8_digits_end(k: lifetime_t, t: thread_id_t, x: *num::imp::bignum::tests::Big8x3)
    nonghost_callers_only
    req big8_digits_lent(k, t, x, ?r, ?s, ?q, ?f1, ?f2, ?f3) &*& [f1]ref_initialized(r) &*& [f2](r as *u8)[..3] |-> ?vs &*&
        [f3](*x).size |-> s &*& [f3](*x).base |-> ?b &*& [q/4]lifetime_token(k) &*& s <= 3;
    ens [q]lifetime_token(k) &*& array_share::<u8>(k, t, r as *u8, s) &*& slice_ptr_valid::<u8>(r as *u8, s) == true;
{
    open big8_digits_lent(k, t, x, r, s, q, f1, f2, f3);
    close [f1]ref_initialized_::<[u8; 3]>(r)();
    close_frac_borrow(f1, ref_initialized_(r));
    close [f2]u8_elems(r as *u8, 3)();
    close_frac_borrow(f2, u8_elems(r as *u8, 3));
    close [f3]num::imp::bignum::tests::Big8x3_full_borrow_content(t, x)();
    close_frac_borrow(f3, num::imp::bignum::tests::Big8x3_full_borrow_content(t, x));
    array_share_take::<u8>(k, t, r as *u8, 3, s);
}

// For callers of Big64x20::mul_small: what its on_unwind_ens gives back closes the borrow again, with the whole token. (No ghost code
// runs after a panic, so a caller can only use this where it gets control back with the outcome, e.g. in a safety proof.)
lem big_unwound_close(t: thread_id_t, x: *Big64x20, k: lifetime_t, q: real)
    nonghost_callers_only
    req [q/2]lifetime_token(k) &*& close_full_borrow_token(Big64x20_full_borrow_content(t, x), q/2, k) &*&
        (*x).size |-> ?s &*& struct_Big64x20_padding(x) &*&
        if s == 0 {
            digits_ptr(&(*x).base)[..digits_count(&(*x).base)] |-> ?_ &*& digits_ptr(&(*x).base)[..0] |-> ?_ &*& digits_ptr(&(*x).base)[..0] |-> ?_
        } else if s <= digits_count(&(*x).base) {
            [1/2]digits_ptr(&(*x).base)[..digits_count(&(*x).base)] |-> ?vs &*& [1/2]digits_ptr(&(*x).base)[..s] |-> take(s, vs) &*&
            [1/2](digits_ptr(&(*x).base) + s)[..digits_count(&(*x).base) - s] |-> drop(s, vs)
        } else {
            digits_ptr(&(*x).base)[..digits_count(&(*x).base)] |-> ?_
        };
    ens full_borrow(k, Big64x20_full_borrow_content(t, x)) &*& [q]lifetime_token(k);
{
    let D = digits_ptr(&(*x).base);
    if s == 0 {
        open array(D, 0, _);
        open array(D, 0, _);
    } else if s <= 20 {
        array_join(D);
    }
    array_to_Array(&(*x).base);
    close Big64x20_full_borrow_content(t, x)();
    close_full_borrow(Big64x20_full_borrow_content(t, x));
}

// `&self.base[..n]` in `Ord::cmp`: a shared reference r to the digits, made from half of the caller's fraction f. A quarter goes
// to the indexing (whole array) and, if n is within the array, a quarter of the first n digits goes to the iterator (elems_alive).
// What is left is kept here, and base_unlend gives the caller's fraction back.
pred base_lent<T, N>(x: *[T; N], r: *[T; N], P: *T, n: i32, vs: list<T>, f: real) =
    ref_readonly_end_token(r, x, f/2) &*& [1/2]ref_initialized(r) &*& P == r as *T &*& [f/2](*x |-> ?b) &*& vs == Array_elems(b) &*&
    length(vs) == int_of_const(typeid(N)) &*& 0 < int_of_const(typeid(N)) &*&
    if n <= int_of_const(typeid(N)) { [f/4](P + n)[..int_of_const(typeid(N)) - n] |-> drop(n, vs) } else { [f/4]P[..int_of_const(typeid(N))] |-> vs };

lem base_lend<T, N>(x: *[T; N], n: i32) -> *T
    nonghost_callers_only
    req [?f](*x |-> ?b) &*& 0 <= n &*& 0 < int_of_const(typeid(N));
    ens ref_precreated_token(x, ?r) &*& [1/2]ref_initialized(r) &*& result == r as *T &*& base_lent(x, r, result, n, Array_elems(b), f) &*&
        [f/4]result[..int_of_const(typeid(N))] |-> Array_elems(b) &*&
        slice_ptr_valid::<T>(result, int_of_const(typeid(N))) == true &*&
        if n <= int_of_const(typeid(N)) { [f/4]result[..n] |-> take(n, Array_elems(b)) } else { true };
{
    let r = precreate_ref(x);
    init_ref_readonly(r, 1/2);
    Array_to_array(r);
    let P = r as *T;
    let len = int_of_const(typeid(N));
    let vs = Array_elems(b);
    open [?g]array(P, len, vs);
    points_to_limits(P);
    open [g]points_to(P, ?v0);
    to_u8s_(P);
    from_u8s_(P);
    close [g]points_to(P, v0);
    close [g]array(P, len, vs);
    if n <= len {
        close [f/4]std::slice::elems_or_empty(P, len, vs);
        array_split(P, n);
        open [f/4]std::slice::elems_or_empty(P, len, vs);
    } else {
        close [f/4]std::slice::elems_or_empty(P, len, vs);
        open [f/4]std::slice::elems_or_empty(P, len, vs);
    }
    close base_lent(x, r, P, n, vs, f);
    return P;
}

lem base_unlend<T, N>(x: *[T; N])
    nonghost_callers_only
    req base_lent(x, ?r, ?P, ?n, ?vs, ?f) &*& [1/2]ref_initialized(r) &*& [f/4]P[..length(vs)] |-> vs &*& n <= length(vs) &*&
        std::slice::elems_alive::<T>(P, n, std::slice::ReadAccess(f/4, take(n, vs)));
    ens [f](*x |-> Array_of_elems(vs));
{
    open base_lent(x, r, P, n, vs, f);
    open std::slice::elems_alive::<T>(P, n, std::slice::ReadAccess(f/4, take(n, vs)));
    array_join(P);
    array_to_Array(r);
    end_ref_readonly(r);
}

// Ord::cmp after a panic: in the first index (second == false), the reference to other's digits is not made yet.
pred cmp_site<T, N>(x: *[T; N], r: *[T; N], second: bool) = if second { true } else { ref_precreated_token(x, r) };

// `x[..n].iter()` (G338): iter() asks for evidence that the n elements at P are alive. Half of the iterator's read permission is
// lent as that evidence, and given back.
lem slice_alive_lend<T>(P: *T, n: i32)
    req std::slice::elems_alive::<T>(P, n, std::slice::ReadAccess(?f, ?vs));
    ens std::slice::elems_alive::<T>(P, n, std::slice::ReadAccess(f/2, vs)) &*& std::slice::slice_alive::<T>(P, n, std::slice::SliceRead(f/2, vs));
{
    open std::slice::elems_alive::<T>(P, n, _);
    match vs { nil => {} cons(v0, vs0) => {} }
    close [f/2]std::slice::elems_or_empty::<T>(P, n, vs);
    close std::slice::slice_alive::<T>(P, n, std::slice::SliceRead(f/2, vs));
    close std::slice::elems_alive::<T>(P, n, std::slice::ReadAccess(f/2, vs));
}

lem slice_alive_unlend<T>(P: *T, n: i32)
    req std::slice::elems_alive::<T>(P, n, std::slice::ReadAccess(?f, ?vs)) &*& std::slice::slice_alive::<T>(P, n, std::slice::SliceRead(f, vs));
    ens std::slice::elems_alive::<T>(P, n, std::slice::ReadAccess(2 * f, vs));
{
    open std::slice::elems_alive::<T>(P, n, _);
    open std::slice::slice_alive::<T>(P, n, _);
    open std::slice::elems_or_empty::<T>(P, n, _);
    if n <= 0 { close [f]array::<T>(P, 0, nil); }
    close std::slice::elems_alive::<T>(P, n, std::slice::ReadAccess(2 * f, vs));
}

// As base_unlend, also after a panic of `&x[..n]` with n > N (then no part went to an iterator).
lem base_unlend_any<T, N>(x: *[T; N])
    nonghost_callers_only
    req base_lent(x, ?r, ?P, ?n, ?vs, ?f) &*& [1/2]ref_initialized(r) &*& [f/4]P[..length(vs)] |-> vs &*&
        if n <= length(vs) { std::slice::elems_alive::<T>(P, n, std::slice::ReadAccess(f/4, take(n, vs))) } else { true };
    ens [f](*x |-> Array_of_elems(vs));
{
    if n <= length(vs) {
        base_unlend(x);
    } else {
        open base_lent(x, r, P, n, vs, f);
        array_to_Array(r);
        end_ref_readonly(r);
    }
}

// `is_zero` (Ch28, closures) takes the digits from `digits` (whose contract, above, is the one that `mul_digits` needs) and
// calls `iter` and `all` on their share. No trusted text: only lemmas proved here from the definitions in VeriFast's spec files.

// The digits' pointer is valid for N elements (as base_lend shows for its reference).
lem base_ptr_valid<T, N>(x: *[T; N])
    req [?f](*x |-> ?b) &*& 0 < int_of_const(typeid(N));
    ens [f](*x |-> b) &*& slice_ptr_valid::<T>(x as *T, int_of_const(typeid(N))) == true;
{
    Array_to_array(x);
    let P = x as *T;
    let len = int_of_const(typeid(N));
    let vs = Array_elems(b);
    open [?g]array(P, len, vs);
    points_to_limits(P);
    open [g]points_to(P, ?v0);
    to_u8s_(P);
    from_u8s_(P);
    close [g]points_to(P, v0);
    close [g]array(P, len, vs);
    array_to_Array(x);
}

// `&self.base` in `digits`: a new shared reference r to the digits, shared for k as they are (init_ref_share).
lem base_share_ref<T, N>(k: lifetime_t, t: thread_id_t, x: *[T; N]) -> *[T; N]
    nonghost_callers_only
    req [_]array_share::<T>(k, t, x as *T, int_of_const(typeid(N))) &*& slice_ptr_valid::<T>(x as *T, int_of_const(typeid(N))) == true &*&
        [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& ref_precreated_token(x, result) &*& [_]array_share::<T>(k, t, result as *T, int_of_const(typeid(N))) &*&
        slice_ptr_valid::<T>(result as *T, int_of_const(typeid(N))) == true &*& [_]frac_borrow(k, ref_initialized_(result));
{
    assert [?fa]array_share::<T>(k, t, x as *T, int_of_const(typeid(N)));
    close [fa]Array_share::<T, N>()(k, t, x);
    leak [fa]Array_share::<T, N>()(k, t, x);
    let r = precreate_ref(x);
    produce_type_interp::<[T; N]>();
    init_ref_share::<[T; N]>(k, t, r);
    leak type_interp::<[T; N]>();
    open [?fb]Array_share::<T, N>()(k, t, r);
    return r;
}

// The reference r is initialized while k is alive; opened around the call that passes it.
lem base_ref_open<T, N>(k: lifetime_t, r: *[T; N], q: real) -> real
    nonghost_callers_only
    req [_]frac_borrow(k, ref_initialized_::<[T; N]>(r)) &*& [q]lifetime_token(k);
    ens [result]ref_initialized::<[T; N]>(r) &*& close_frac_borrow_token(result, ref_initialized_::<[T; N]>(r), q, k);
{
    let f = open_frac_borrow(k, ref_initialized_::<[T; N]>(r), q);
    open [f]ref_initialized_::<[T; N]>(r)();
    return f;
}

lem base_ref_close<T, N>(r: *[T; N], f: real)
    nonghost_callers_only
    req [f]ref_initialized::<[T; N]>(r) &*& close_frac_borrow_token(f, ref_initialized_::<[T; N]>(r), ?q, ?k);
    ens [q]lifetime_token(k);
{
    close [f]ref_initialized_::<[T; N]>(r)();
    close_frac_borrow(f, ref_initialized_::<[T; N]>(r));
}

// Read access to the digits of a shared Big64x20 while k is alive: lib.rs's lend_bytes, for u64.
pred digits64_lent(k: lifetime_t, t: thread_id_t, p: *u64, n: i32, vs: list<u64>, f: real, q: real) =
    match vs {
        nil => n == 0 &*& [q]lifetime_token(k),
        cons(v, vs0) =>
            close_frac_borrow_token(?f1, u64_full_borrow_content(t, p), q/2, k) &*& f < f1 &*& [f1 - f](*p |-> v) &*&
            digits64_lent(k, t, p + 1, n - 1, vs0, ?f2, q/2) &*& f < f2 &*& [f2 - f](p + 1)[..n - 1] |-> vs0
    };

lem digit64_fraction_pos(p: *u64)
    req [?f](*p |-> ?v);
    ens [f](*p |-> v) &*& 0 < f;
{}

lem lend_digits64(k: lifetime_t, t: thread_id_t, p: *u64, n: usize, q: real)
    nonghost_callers_only
    req [_]array_share::<u64>(k, t, p, n) &*& [q]lifetime_token(k) &*& 0 <= n &*& pointer_within_limits(p) == true;
    ens [_]array_share::<u64>(k, t, p, n) &*& [?f]p[..n] |-> ?vs &*& 0 < f &*& digits64_lent(k, t, p, n, vs, f, q);
{
    if n == 0 {
        close array::<u64>(p, 0, nil);
        close digits64_lent(k, t, p, 0, nil, 1, q);
    } else {
        open array_share::<u64>(k, t, p, n);
        open u64_share(k, t, p);
        let f1 = open_frac_borrow(k, u64_full_borrow_content(t, p), q/2);
        open [f1]u64_full_borrow_content(t, p)();
        digit64_fraction_pos(p);
        points_to_limits(p);
        assert [f1](*p |-> ?v);
        lend_digits64(k, t, p + 1, n - 1, q/2);
        assert [?f2](p + 1)[..n - 1] |-> ?vs0 &*& digits64_lent(k, t, p + 1, n - 1, vs0, f2, q/2);
        let f = if f1 < f2 { f1/2 } else { f2/2 };
        close [f]array::<u64>(p, n, cons(v, vs0));
        close digits64_lent(k, t, p, n, cons(v, vs0), f, q);
        close array_share::<u64>(k, t, p, n);
        leak array_share::<u64>(k, t, p, n);
    }
}

lem end_lend_digits64(p: *u64)
    nonghost_callers_only
    req digits64_lent(?k, ?t, p, ?n, ?vs, ?f, ?q) &*& [f]p[..n] |-> vs;
    ens [q]lifetime_token(k);
{
    open digits64_lent(k, t, p, n, vs, f, q);
    open [f]array::<u64>(p, n, vs);
    match vs {
        nil => {}
        cons(v, vs0) => {
            assert close_frac_borrow_token(?f1, u64_full_borrow_content(t, p), q/2, k);
            end_lend_digits64(p + 1);
            close [f1]u64_full_borrow_content(t, p)();
            close_frac_borrow(f1, u64_full_borrow_content(t, p));
        }
    }
}

// lib.rs's slice_ptr_valid_prefix and array_share_split, word for word (a lemma can call only lemmas that precede it, and the
// crate root's come after this module's).
lem digits_ptr_valid_prefix<T>(p: *T, n: usize, m: usize)
    req slice_ptr_valid::<T>(p, n) == true &*& 0 <= m &*& m <= n;
    ens slice_ptr_valid::<T>(p, m) == true;
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(m, n, std::mem::size_of::<T>());
    mul_mono_l(0, m, std::mem::size_of::<T>());
}

lem digits_share_split<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, i: usize)
    req [_]array_share::<T>(k, t, p, n) &*& 0 <= i &*& i <= n;
    ens [_]array_share::<T>(k, t, p, i) &*& [_]array_share::<T>(k, t, p + i, n - i);
{
    if i == 0 {
        close array_share::<T>(k, t, p, 0);
        leak array_share::<T>(k, t, p, 0);
    } else {
        open array_share::<T>(k, t, p, n);
        digits_share_split(k, t, p + 1, n - 1, i - 1);
        close array_share::<T>(k, t, p, i);
        leak array_share::<T>(k, t, p, i);
    }
}

// The result of `&self.base[..size]`: its first `size` digits, shared for k.
lem close_slice_shared<T, N>(k: lifetime_t, t: thread_id_t, r: *[T; N], d: *[T])
    req [_]array_share::<T>(k, t, r as *T, int_of_const(typeid(N))) &*& slice_ptr_valid::<T>(r as *T, int_of_const(typeid(N))) == true &*&
        strip_pointer_metadata(d as pointer) as *T == r as *T &*& 0 <= d.len() &*& d.len() <= int_of_const(typeid(N));
    ens [_]slice_shared::<T>(k, t, d);
{
    digits_share_split(k, t, r as *T, int_of_const(typeid(N)), d.len());
    digits_ptr_valid_prefix::<T>(r as *T, int_of_const(typeid(N)), d.len());
    assert [?fa]array_share::<T>(k, t, r as *T, d.len());
    close [fa]slice_share::<T>()(k, t, d);
    leak [fa]slice_share::<T>()(k, t, d);
    close slice_shared::<T>(k, t, d);
    leak slice_shared::<T>(k, t, d);
}

// The evidence that `d.iter()` asks for (G338): d's share for k and a part of k's token.
lem digits_slice_alive<T>(k: lifetime_t, t: thread_id_t, d: *[T], q: real)
    req [_]slice_shared::<T>(k, t, d) &*& [q]lifetime_token(k) &*& 0 < q;
    ens std::slice::slice_alive::<T>(d as *T, d.len(), std::slice::SliceShared(k, t, q)) &*& [_]slice_shared::<T>(k, t, d);
{
    open slice_shared::<T>(k, t, d);
    close std::slice::slice_alive::<T>(d as *T, d.len(), std::slice::SliceShared(k, t, q));
    close slice_shared::<T>(k, t, d);
    leak slice_shared::<T>(k, t, d);
}

// After `d.iter()`: the iterator is owned (iter_own_from_share, proved in lib.rsspec), as `all` asks; k's token part comes back.
lem digits_iter_own<'a, T>(t: thread_id_t, it: std::slice::Iter<'a, T>)
    req [_]slice_shared::<T>('a, t, it.as_slice()) &*& std::slice::slice_alive::<T>(?p, ?n, std::slice::SliceShared('a, t, ?q));
    ens <std::slice::Iter<'a, T>>.own(t, it) &*& [q]lifetime_token('a);
{
    open std::slice::slice_alive::<T>(p, n, _);
    open slice_shared::<T>('a, t, it.as_slice());
    std::slice::iter_own_from_share::<'a, T>(it);
}

@*/
