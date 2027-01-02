//! This file contains auxiliary definitions for Flux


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

    // True iff `i` is a valid UTF-8 character boundary in `s` (0 <= i <= str_len(s)
    // and either `i == str_len(s)` or byte `s[i]` is not a UTF-8 continuation byte).
    fn is_char_boundary(s: str, i: int) -> bool;

    // Logical subslice `s[a..b]` of a valid UTF-8 string `s` on char boundaries.
    fn str_slice(s: str, a: int, b: int) -> str;

    // Exact UTF-8 encoded byte length of a Unicode Scalar Value `c` (1..=4).
    fn char_len_utf8(c: char) -> int {
        if char_to_int(c) < 128 {
            1
        } else if char_to_int(c) < 2048 {
            2
        } else if char_to_int(c) < 65536 {
            3
        } else {
            4
        }
    }

    // Challenge 20 Assumption 3 (also proved in Kani & Marrow ZFC):
    // Every valid `&str` has non-negative byte length with UTF-8 boundaries at `0` and `str_len(s)`.
    // (Encoded directly in `str::len` postcondition for quantifier-free SMT solving.)

    // UTF-8 self-synchronizing subslice boundary preservation (proved unboundedly in Kani):
    // A char boundary at offset `k` in `s[a..b]` is a char boundary at `pos == a + k` in `s`.
    // Using an explicit `pos` parameter avoids arithmetic expressions in Z3's e-matching trigger,
    // so the same axiom fires uniformly for both `CharSearcher::next` and `CharSearcher::next_back`.
    local axiom StrSliceBoundary(s: str, a: int, b: int, k: int, pos: int) {
        (0 <= a && a <= b && b <= str_len(s)
            && is_char_boundary(s, a) && is_char_boundary(s, b)
            && 0 <= k && k <= b - a
            && pos == a + k
            && is_char_boundary(str_slice(s, a, b), k))
        => is_char_boundary(s, pos)
    }

    // Higher-order loop qualifiers for Searcher/ReverseSearcher default methods.
    local qualifier SearcherValid(x: int, valid: int -> bool) { valid(x) }
    local qualifier SearcherStrEq(x: int, f: int -> str, x0: int) { f(x) == f(x0) }
    local qualifier SearcherIntEq(x: int, f: int -> int, x0: int) { f(x) == f(x0) }
    local qualifier SearcherIntGe(x: int, f: int -> int, x0: int) { f(x0) <= f(x) }
    local qualifier SearcherIntLe(x: int, f: int -> int, x0: int) { f(x) <= f(x0) }
    local qualifier SearcherSpan(x: int, f: int -> int, g: int -> int) { f(x) <= g(x) }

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

            #[trusted(reason = "pre-existing hash::sip helper outside Ch 20 scope (div_euclid/cmp::min unrefined)")]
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
}]
const _: () = {};
