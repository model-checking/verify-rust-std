//! This file contains auxiliary definitions for Flux


use crate::clone;
use crate::hash;
use crate::num;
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

    // ---- Byte-level model of `&str` ----
    // Every `&str` is the window `[str_off(s), str_off(s) + str_len(s))` of a base buffer `str_base(s)`. Its bytes
    // are an uninterpreted function of the base and the absolute index, so a sub-string shares the bytes of its parent.
    // The index of a `&str` names that window, not the text: no spec of this crate derives `s == t` from equal contents
    // (`flux-alloc`, which `core` does not use, reads the index of a `String` as its text: do not mix the two).
    fn str_len(s: str) -> int;
    fn str_base(s: str) -> str;
    fn str_off(s: str) -> int;
    fn base_byte(b: str, i: int) -> int;

    fn is_cont_byte(b: int) -> bool { 128 <= b && b < 192 }

    // `i` is a char boundary of the window `[o, o + l)` of `b`: the same definition as `str::is_char_boundary`.
    fn win_bnd(b: str, o: int, l: int, i: int) -> bool {
        0 <= i && i <= l && (i == 0 || i == l || !is_cont_byte(base_byte(b, o + i)))
    }
    fn str_is_char_boundary(s: str, i: int) -> bool { win_bnd(str_base(s), str_off(s), str_len(s), i) }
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

    mod clone {
        impl clone::Clone for usize {
            fn clone(self: &usize[@x]) -> usize[x];
        }
    }

    mod str {
        mod iter {
            impl clone::Clone for Chars {
                fn clone(self: &Chars[@x]) -> Chars[x];
            }
            impl clone::Clone for CharIndices {
                fn clone(self: &CharIndices[@x]) -> CharIndices[x];
            }
        }
        mod pattern {
            impl clone::Clone for CharSearcher {
                #[trusted(reason="opaque type; the Kani harness `str::pattern::verify::char_searcher::check_clone` proves this contract")]
                fn clone(self: &CharSearcher[@x]) -> CharSearcher[x];
            }
            impl fmt::Debug for CharSearcher {
                #[trusted(reason="opaque type; it only reads the fields to print them, and this spec claims nothing")]
                fn fmt(self: &Self, f: &mut fmt::Formatter) -> fmt::Result;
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
