//! This file contains auxiliary definitions for Flux

#![allow(unused_imports)]


use crate::clone;
use crate::cmp;
use crate::hash;
use crate::iter;
use crate::num;
use crate::slice;
use crate::str;
use crate::time;


/// List of properties tracked for the result of primitive bitwise operations.
/// See the following link for more information on how extensible properties for primitive operations work:
/// <https://flux-rs.github.io/flux/guide/specifications.html#extensible-properties-for-primitive-ops>
#[flux::defs {
    fn char_to_int(x:char) -> int {
        cast(x)
    }

    property ShiftRightByFour[>>](x, y) {
        16 * [>>](x, 4) == x
    }

    property MaskLess[&](x, y) {
        [&](x, y) <= x && [&](x, y) <= y
    }

    property MaskNonNeg[&](x, y) {
        (0 <= x && 0 <= y) => 0 <= [&](x, y)
    }

    property Mask7[&](x, y) {
        (0 <= x && y == 7) => [&](x, y) == x % 8
    }

    property ShiftLeft[<<](n, k) {
        0 < k => n <= [<<](n, k)
    }

    fn is_ascii_uppercase(n: int) -> bool {
        cast('A') <= n && n <= cast('Z')
    }

    fn is_ascii_lowercase(n: int) -> bool {
        cast('a') <= n && n <= cast('z')
    }

    fn to_ascii_uppercase(n: int) -> int {
        n - (cast(is_ascii_lowercase(n)) * 32)
    }

    fn to_ascii_lowercase(n: int) -> int {
        n + (cast(is_ascii_uppercase(n)) * 32)
    }

    property BitXor0[^](x, y) {
        (y == 0) => [^](x, y) == x
    }

    property BitXor32[^](x, y) {
        (is_ascii_lowercase(x) && y == 32) => [^](x, y) == x - 32
    }

    property BitOr0[|](x, y) {
        (y == 0) => [|](x, y) == x
    }

    property BitOr32[|](x, y) {
        (is_ascii_uppercase(x) && y == 32) => [|](x, y) == x + 32
    }

    // Permitted assumptions from Challenge #21 (doc/src/challenges/0021-str-pattern-pt2.md:46-49).
    // Intentionally UNINTERPRETED so removing `ceil_char_boundary`/`floor_char_boundary` fails verification.
    fn str_len(s: str) -> int;
    fn str_is_char_boundary(s: str, i: int) -> bool;
    fn str_slice_from(s: str, start: int) -> str;
    fn str_slice_to(s: str, end: int) -> str;
    fn char_len_utf8(c: char) -> int;

    qualifier SipWriteBound(i: int, left: int, length: int) { i + left <= length }
    qualifier SipWriteMod(i: int, needed: int) { (i - needed) % 8 == 0 }

}]
#[flux::specs {
    mod hash {
        mod sip {
            struct Hasher {
              k0: u64,
              k1: u64,
              length: usize, // how many bytes we've processed
              state: State,  // hash State
              tail: u64,     // unprocessed bytes le
              ntail: usize{v: v <= 8}, // how many bytes in tail are valid
              _marker: PhantomData<S>,
            }

            impl hash::Hasher for Hasher {
                fn write(self: &mut Self, msg: &[u8]) ensures self: Self; // mut-ref-unfolding
            }
        }

        impl BuildHasherDefault {
            #[trusted(reason="https://github.com/flux-rs/flux/issues/1185")]
            fn new() -> Self;
        }

        impl clone::Clone for BuildHasherDefault {
            #[trusted(reason="https://github.com/flux-rs/flux/issues/1185")]
            fn clone(self: &Self) -> Self;
        }
    }

    mod num {
        mod niche_types {
            // The `define_valid_range_type!` macro can no longer build this
            // bound itself (upstream replaced its `$low`/`$high` literals with
            // a single pattern), so the range precondition for the only niche
            // type Flux actually reasons about is declared here instead.
            impl Nanoseconds {
                fn new_unchecked(val: u32{0 <= val && val <= 999999999}) -> Self[{val: val}];
            }
        }
    }

    mod hash {
        mod sip {
            fn u8to64_le(buf: &[u8][@n], start: usize, len: usize) -> u64
            requires 0 <= start && 0 <= len && len < 8 && start + len <= n;
        }
    }

    mod clone {
        impl clone::Clone for bool {
            fn clone(self: &bool[@x]) -> bool[x];
        }
        impl clone::Clone for u8 {
            fn clone(self: &u8[@x]) -> u8[x];
        }
        impl clone::Clone for u64 {
            fn clone(self: &u64[@x]) -> u64[x];
        }
        impl clone::Clone for usize {
            fn clone(self: &usize[@x]) -> usize[x];
        }
    }

    mod cmp {
        impl cmp::Ord for usize {
            #[reft]
            fn min_res(a: int, b: int, res: int) -> bool { res == (if a < b { a } else { b }) }
            #[reft]
            fn max_res(a: int, b: int, res: int) -> bool { res == (if a > b { a } else { b }) }
            fn min(self: usize[@a], other: usize[@b]) -> usize[if a < b { a } else { b }];
            fn max(self: usize[@a], other: usize[@b]) -> usize[if a > b { a } else { b }];
        }
    }

    mod iter {
        mod range {
            impl iter::range::Step for usize {
                #[reft]
                fn step_forward(start: int, count: int) -> int { start + count }
                #[reft]
                fn size(lo: int, hi: int) -> int { hi - lo }
            }
        }
    }

    mod slice {
        mod memchr {
            fn memchr(needle: u8, haystack: &[u8][@n]) -> Option<usize{i: 0 <= i && i < n}>;
            fn memrchr(needle: u8, haystack: &[u8][@n]) -> Option<usize{i: 0 <= i && i < n}>;
        }
    }

    mod time {
        impl fmt::Debug for Duration {
            #[trusted(reason="modular arithmetic invariant inside nested fmt_decimal")]
            fn fmt(self: &Self, f: &mut fmt::Formatter) -> fmt::Result;
        }
    }

    mod str {
        mod pattern {
            impl clone::Clone for EmptyNeedle {
                fn clone(self: &EmptyNeedle[@x]) -> EmptyNeedle[x];
            }
            impl clone::Clone for ByteNeedle {
                fn clone(self: &ByteNeedle[@x]) -> ByteNeedle[x];
            }
            impl clone::Clone for TwoWaySearcher {
                fn clone(self: &TwoWaySearcher[@x]) -> TwoWaySearcher[x];
            }
            impl clone::Clone for StrSearcherImpl {
                fn clone(self: &StrSearcherImpl[@x]) -> StrSearcherImpl[x];
            }
        }
    }
}]
const _: () = {};
