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

@*/

macro_rules! impl_full_ops {
    ($($ty:ty: add($addfn:path), mul/div($bigty:ident);)*) => (
        $(
            impl FullOps for $ty {
                fn full_mul_add(self, other: $ty, other2: $ty, carry: $ty) -> ($ty, $ty) {
                    // This cannot overflow;
                    // the output is between `0` and `2^nbits * (2^nbits - 1)`.
                    let (lo, hi) = self.carrying_mul_add(other, other2, carry);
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
            pub fn digits(&self) -> &[$ty] {
                &self.base[..self.size]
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
            pub fn is_zero(&self) -> bool {
                self.digits().iter().all(|&v| v == 0)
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
            //@ ens thread_token(t) &*& full_borrow(k, <Self>.full_borrow_content(t, result)) &*& [q]lifetime_token(k);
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
            //@ ens thread_token(t) &*& full_borrow(k, <Self>.full_borrow_content(t, result)) &*& [q]lifetime_token(k);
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
            pub fn mul_digits<'a>(&'a mut self, other: &[$ty]) -> &'a mut $name {
                // the internal routine. works best when aa.len() <= bb.len().
                fn mul_inner(ret: &mut [$ty; $n], aa: &[$ty], bb: &[$ty]) -> usize {
                    use crate::num::imp::bignum::FullOps;

                    let mut retsz = 0;
                    for (i, &a) in aa.iter().enumerate() {
                        if a == 0 {
                            continue;
                        }
                        let mut sz = bb.len();
                        let mut carry = 0;
                        for (j, &b) in bb.iter().enumerate() {
                            let (c, v) = a.full_mul_add(b, ret[i + j], carry);
                            ret[i + j] = v;
                            carry = c;
                        }
                        if carry > 0 {
                            ret[i + sz] = carry;
                            sz += 1;
                        }
                        if retsz < i + sz {
                            retsz = i + sz;
                        }
                    }
                    retsz
                }

                let mut ret = [0; $n];
                let retsz = if self.size < other.len() {
                    mul_inner(&mut ret, &self.digits(), other)
                } else {
                    mul_inner(&mut ret, other, &self.digits())
                };
                self.base = ret;
                self.size = retsz;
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

@*/
