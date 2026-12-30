//! This file contains auxiliary definitions for Flux

// Flux resolves the detached module specifications through these imports.
#[allow(unused_imports)]
use crate::{cmp, hash, iter, num, ops, option, range, slice, str, time};

/// List of properties tracked for the result of primitive bitwise operations.
/// See the following link for more information on how extensible properties for primitive operations work:
/// <https://flux-rs.github.io/flux/guide/specifications.html#extensible-properties-for-primitive-ops>
#[flux::defs {
    fn char_to_int(x:char) -> int {
        cast(x)
    }

    fn utf8_len(s: str) -> int;

    fn char_utf8_len(c: char) -> int {
        if cast(c) < 128 { 1 }
        else { if cast(c) < 2048 { 2 } else { if cast(c) < 65536 { 3 } else { 4 } } }
    }

    property MaskLess[&](x, y) {
        0 <= x && 0 <= y => [&](x, y) <= x && [&](x, y) <= y
    }

    property ShiftRightByFour[>>](x, y) {
        y == 4 && 0 <= x => 16 * [>>](x, y) <= x && x < 16 * [>>](x, y) + 16
    }

    property MaskSeven[&](x, y) {
        0 <= x && y == 7 => [&](x, y) == x % 8
    }

    local qualifier SipWordAligned(cursor: int, start: int) {
        (cursor - start) % 8 == 0
    }

    local qualifier SipTailFits(cursor: int, tail: int, len: int) {
        cursor + tail <= len
    }

    local qualifier SuffixPeriodFits(left: int, period: int, right: int) {
        left + period <= right
    }

    // Numeric part of the scan invariant. The byte slices carry their lengths.
    fn two_way_period(m: int, c: int, d: int, p: int, r: int, t: int, long: bool) -> bool {
        2 <= m && 0 <= c && c < m && 0 <= d && d <= m && 1 <= p && p <= m &&
        (if long {
            0 < c && d == c && p == (if c >= m - c { c } else { m - c }) + 1 &&
            r == usize::MAX && t == usize::MAX
        } else {
            c + p <= m &&
            (r == 0 || r == m - p) && (t == p || t == m)
        })
    }

    local qualifier ForwardCache(r: int, m: int, p: int, long: bool) {
        if long { r == usize::MAX } else { r == 0 || r == m - p }
    }

    local qualifier BackwardCache(t: int, m: int, p: int, long: bool) {
        if long { t == usize::MAX } else { t == p || t == m }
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

}]
#[flux::specs {
    mod cmp {
        trait Ord {
            #[reft]
            fn min_result(a: Self, b: Self, result: Self) -> bool { true }
            #[reft]
            fn max_result(a: Self, b: Self, result: Self) -> bool { true }
        }

        impl Ord for usize {
            #[reft]
            fn min_result(a: int, b: int, result: int) -> bool {
                result == if a <= b { a } else { b }
            }
            #[reft]
            fn max_result(a: int, b: int, result: int) -> bool {
                result == if a >= b { a } else { b }
            }
        }

        fn min<T>(v1: T[@a], v2: T[@b]) -> T{v: <T as Ord>::min_result(a, b, v)} where T: Ord;
        fn max<T>(v1: T[@a], v2: T[@b]) -> T{v: <T as Ord>::max_result(a, b, v)} where T: Ord;
    }

    mod iter {
        mod adapters {
            mod rev {
                #[refined_by(inner: T)]
                struct Rev<T> {
                    iter: T[inner],
                }

                impl iter::traits::iterator::Iterator for Rev {
                    fn next(self: &mut Self[@r])
                        -> Option<<I as Iterator>::Item{x: <I as DoubleEndedIterator>::back_item(r.inner, x)}>
                        ensures self: Self{after: <I as DoubleEndedIterator>::back_step(r.inner, after.inner)};
                }
            }
        }

        mod traits {
            mod double_ended {
                trait DoubleEndedIterator {
                    #[reft]
                    fn back_item(state: Self, item: Self::Item) -> bool { true }
                    #[reft]
                    fn back_step(before: Self, after: Self) -> bool { true }

                    fn next_back(self: &mut Self[@s])
                        -> Option<Self::Item{x: <Self as DoubleEndedIterator>::back_item(s, x)}>
                        ensures self: Self{after: <Self as DoubleEndedIterator>::back_step(s, after)};
                }
            }

            mod iterator {
                trait Iterator {
                    fn rev(Self[@s]) -> Rev<Self>[s];
                }
            }
        }

        trait Step {
            #[reft]
            fn ordered(a: Self, b: Self) -> bool { true }
            #[reft]
            fn in_range(value: Self, start: Self, end: Self) -> bool { true }
        }

        impl Step for usize {
            #[reft]
            fn ordered(a: int, b: int) -> bool { a <= b }
            #[reft]
            fn in_range(value: int, start: int, end: int) -> bool { start <= value && value < end }
        }
    }

    mod hash {
        mod sip {
            fn u8to64_le(buf: &[u8][@n], start: usize[@s], len: usize[@l]) -> u64
                requires l < 8 && s + l <= n;

            struct Hasher {
              k0: u64,
              k1: u64,
              length: usize, // how many bytes we've processed
              state: State,  // hash State
              tail: u64,     // unprocessed bytes le
              ntail: usize{v: v <= 8}, // how many bytes in tail are valid
              _marker: PhantomData<S>,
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

    mod ops {
        mod range {
            #[refined_by(start: Idx, end: Idx)]
            struct Range<Idx> {
                start: Idx[start],
                end: Idx[end],
            }

            #[refined_by(start: Idx)]
            struct RangeFrom<Idx> {
                start: Idx[start],
            }

            #[refined_by(end: Idx)]
            struct RangeTo<Idx> {
                end: Idx[end],
            }

            #[refined_by(start: Idx, end: Idx, exhausted: bool)]
            struct RangeInclusive<Idx> {
                start: Idx[start],
                end: Idx[end],
                exhausted: bool[exhausted],
            }

            impl RangeInclusive {
                fn new(Idx[@start], Idx[@end]) -> Self[start, end, false];
            }

            #[refined_by(end: Idx)]
            struct RangeToInclusive<Idx> {
                end: Idx[end],
            }

            impl iter::traits::iterator::Iterator for Range {
                fn next(self: &mut Self[@r])
                    -> Option<A{x: <A as Step>::in_range(x, r.start, r.end)}>
                    ensures self: Self{after: <A as Step>::ordered(r.start, after.start) && after.end == r.end};
            }

            impl iter::traits::double_ended::DoubleEndedIterator for Range {
                #[reft]
                fn back_item(r: Self, x: A) -> bool { <A as Step>::in_range(x, r.start, r.end) }
                #[reft]
                fn back_step(before: Self, after: Self) -> bool {
                    before.start == after.start && <A as Step>::ordered(after.end, before.end)
                }

                fn next_back(self: &mut Self[@r])
                    -> Option<A{x: <A as Step>::in_range(x, r.start, r.end)}>
                    ensures self: Self{after: after.start == r.start && <A as Step>::ordered(after.end, r.end)};
            }
        }
    }

    mod option {
        #[refined_by(is_some: bool)]
        enum Option<T> {
            None -> Option<T>[false],
            Some(T) -> Option<T>[true],
        }
    }

    mod range {
        #[refined_by(start: Idx, end: Idx)]
        struct Range<Idx> {
            start: Idx[start],
            end: Idx[end],
        }

        #[refined_by(start: Idx)]
        struct RangeFrom<Idx> {
            start: Idx[start],
        }

        #[refined_by(start: Idx, last: Idx)]
        struct RangeInclusive<Idx> {
            start: Idx[start],
            last: Idx[last],
        }

        #[refined_by(last: Idx)]
        struct RangeToInclusive<Idx> {
            last: Idx[last],
        }
    }

    mod slice {
        mod index {
            trait SliceIndex {
                #[reft]
                fn in_bounds(index: Self, len: int) -> bool { false }
                #[reft]
                fn get_is_some(index: Self, len: int) -> bool { true }
                #[reft]
                fn index_output(index: Self, len: int, out: Self::Output) -> bool { true }
            }

            impl SliceIndex for usize {
                #[reft]
                fn in_bounds(index: int, len: int) -> bool { 0 <= index && index < len }
                #[reft]
                fn get_is_some(index: int, len: int) -> bool { 0 <= index && index < len }
            }
        }

        mod memchr {
            fn memchr(u8, &[u8][@n]) -> Option<usize{i: i < n}>;
            fn memrchr(u8, &[u8][@n]) -> Option<usize{i: i < n}>;
        }
    }

    mod str {
        mod traits {
            impl ops::index::Index for str {
                fn index(&str[@s], I[@i])
                    -> &I::Output{out: <I as SliceIndex<str>>::index_output(i, crate::flux_info::utf8_len(s), out)}
                    requires <I as SliceIndex<str>>::in_bounds(i, crate::flux_info::utf8_len(s));
            }
        }
        mod iter {
            #[opaque]
            #[refined_by(remaining: int)]
            #[invariant(0 <= remaining && remaining <= isize::MAX)]
            struct Chars;

            impl iter::traits::iterator::Iterator for Chars {
                fn next(self: &mut Self[@n])
                    -> Option<char{c: crate::flux_info::char_utf8_len(c) <= n}>[n > 0]
                    ensures self: Self{after: 0 <= after && after <= n};
            }

            impl iter::traits::double_ended::DoubleEndedIterator for Chars {
                fn next_back(self: &mut Self[@n])
                    -> Option<char{c: crate::flux_info::char_utf8_len(c) <= n}>[n > 0]
                    ensures self: Self{after: 0 <= after && after <= n};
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
