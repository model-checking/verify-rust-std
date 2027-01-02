//! This file contains auxiliary definitions for Flux


#[allow(unused_imports)]
use crate::cmp;
use crate::hash;
use crate::num;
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

    fn min(a: int, b: int) -> int {
        if a < b { a } else { b }
    }

    fn max(a: int, b: int) -> int {
        if a > b { a } else { b }
    }

    fn wrap_once(v: int, lo: int, hi: int) -> int {
        if v > hi { v - (hi - lo + 1) } else if v < lo { v + (hi - lo + 1) } else { v }
    }

    fn is_char_boundary(s: str, i: int) -> bool;
    fn str_slice_from(s: str, pos: int) -> str;
    fn str_slice_to(s: str, end: int) -> str;
    fn char_len_utf8(c: char) -> int;

    fn default_step_forward<T>(start: T, count: int) -> T;
    fn default_step_backward<T>(start: T, count: int) -> T;
    fn default_step_size<T>(lo: T, hi: T) -> int;

    fn valid_str_range(h: str, a: int, b: int) -> bool {
        0 <= a && a <= b && b <= str_len(h)
            && is_char_boundary(h, a)
            && is_char_boundary(h, b)
    }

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

            #[trusted(reason = "pre-existing core/src/hash/sip.rs outside Ch 21 (get_unchecked precondition now enforced by slice::get_unchecked spec)")]
            fn u8to64_le(buf: &[u8], start: usize, len: usize) -> u64;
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

    mod time {
        impl fmt::Debug for Duration {
            #[trusted(reason="modular arithmetic invariant inside nested fmt_decimal")]
            fn fmt(self: &Self, f: &mut fmt::Formatter) -> fmt::Result;
        }
    }

    mod cmp {
        impl Ord for usize {
            #[reft]
            fn min_res(a: int, b: int, res: int) -> bool { res == if a < b { a } else { b } }
            #[reft]
            fn max_res(a: int, b: int, res: int) -> bool { res == if a > b { a } else { b } }
        }
    }
}]
const _: () = {};
