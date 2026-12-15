//! The string Pattern API.
//!
//! The Pattern API provides a generic mechanism for using different pattern
//! types when searching through a string.
//!
//! For more details, see the traits [`Pattern`], [`Searcher`],
//! [`ReverseSearcher`], and [`DoubleEndedSearcher`].
//!
//! Although this API is unstable, it is exposed via stable APIs on the
//! [`str`] type.
//!
//! # Examples
//!
//! [`Pattern`] is [implemented][pattern-impls] in the stable API for
//! [`&str`][`str`], [`char`], slices of [`char`], and functions and closures
//! implementing `FnMut(char) -> bool`.
//!
//! ```
//! let s = "Can you find a needle in a haystack?";
//!
//! // &str pattern
//! assert_eq!(s.find("you"), Some(4));
//! // char pattern
//! assert_eq!(s.find('n'), Some(2));
//! // array of chars pattern
//! assert_eq!(s.find(&['a', 'e', 'i', 'o', 'u']), Some(1));
//! // slice of chars pattern
//! assert_eq!(s.find(&['a', 'e', 'i', 'o', 'u'][..]), Some(1));
//! // closure pattern
//! assert_eq!(s.find(|c: char| c.is_ascii_punctuation()), Some(35));
//! ```
//!
//! [pattern-impls]: Pattern#implementors

#![unstable(
    feature = "pattern",
    reason = "API not fully fleshed out and ready to be stabilized",
    issue = "27721"
)]

// Must match the `cfg` on `small_slice_eq`, the only user of these attributes.
#[cfg(any(
    all(target_arch = "x86_64", any(kani, target_feature = "sse2")),
    all(target_arch = "loongarch64", target_feature = "lsx"),
    all(target_arch = "aarch64", target_feature = "neon")
))]
use safety::{loop_invariant, requires};

use crate::cmp::Ordering;
use crate::convert::TryInto as _;
#[cfg(kani)]
use crate::kani;
use crate::slice::memchr;
use crate::{cmp, fmt};

// Reused, source-bound word-state mathematics from our normalized proof.
/*@

fix ext_lex_less(xs: list<u8>, ys: list<u8>, inverted: bool) -> bool {
    match xs {
        nil => ys != nil,
        cons(x, xt) => match ys {
            nil => false,
            cons(y, yt) => if x == y { ext_lex_less(xt, yt, inverted) }
                          else { if inverted { x > y } else { x < y } }
        }
    }
}

fix ext_strict_less(xs: list<u8>, ys: list<u8>, inverted: bool) -> bool {
    match xs {
        nil => false,
        cons(x, xt) => match ys {
            nil => false,
            cons(y, yt) => if x == y { ext_strict_less(xt, yt, inverted) }
                          else { if inverted { x > y } else { x < y } }
        }
    }
}

fix ext_all_suffixes_le(xs: list<u8>, candidate: list<u8>, inverted: bool) -> bool {
    match xs {
        nil => true,
        cons(x, xt) => !ext_lex_less(candidate, xs, inverted) &&
                       ext_all_suffixes_le(xt, candidate, inverted)
    }
}

fix ext_first_mismatch(xs: list<u8>, ys: list<u8>) -> i32 {
    match xs {
        nil => 0,
        cons(x, xt) => match ys {
            nil => 0,
            cons(y, yt) => if x == y { 1 + ext_first_mismatch(xt, yt) } else { 0 }
        }
    }
}

fix ext_prefix(xs: list<u8>, ys: list<u8>) -> bool {
    match xs {
        nil => true,
        cons(x, xt) => match ys {
            nil => false,
            cons(y, yt) => x == y && ext_prefix(xt, yt)
        }
    }
}

lem ext_positive(index: i32)
    req 0 <= index &*& index != 0;
    ens 1 <= index;
{}

lem ext_drop_append(xs: list<u8>, ys: list<u8>, count: i32)
    req 0 <= count &*& count <= length(xs);
    ens drop(count, append(xs, ys)) == append(drop(count, xs), ys);
{
    match xs {
        nil => {}
        cons(x, xt) => {
            if count != 0 {
                ext_positive(count);
                ext_drop_append(xt, ys, count - 1);
            }
        }
    }
}

lem ext_longer_lex_less_is_strict(xs: list<u8>, ys: list<u8>, inverted: bool)
    req length(xs) >= length(ys) &*& ext_lex_less(xs, ys, inverted) == true;
    ens ext_strict_less(xs, ys, inverted) == true;
{
    match xs {
        nil => { match ys { nil => {} cons(y, yt) => {} } }
        cons(x, xt) => { match ys {
            nil => {}
            cons(y, yt) => {
                if x == y {
                    ext_longer_lex_less_is_strict(xt, yt, inverted);
                }
            }
        } }
    }
}

lem ext_shorter_not_less_forces_strict_reverse(xs: list<u8>, ys: list<u8>, inverted: bool)
    req length(xs) > length(ys) &*& ext_lex_less(ys, xs, inverted) == false;
    ens ext_strict_less(xs, ys, inverted) == true;
{
    match xs {
        nil => {}
        cons(x, xt) => { match ys {
            nil => {}
            cons(y, yt) => {
                if x == y {
                    ext_shorter_not_less_forces_strict_reverse(xt, yt, inverted);
                }
            }
        } }
    }
}

lem ext_strict_less_survives_append(xs: list<u8>, ys: list<u8>, x_tail: list<u8>, y_tail: list<u8>, inverted: bool)
    req ext_strict_less(xs, ys, inverted) == true;
    ens ext_strict_less(append(xs, x_tail), append(ys, y_tail), inverted) == true &*&
        ext_lex_less(append(xs, x_tail), append(ys, y_tail), inverted) == true;
{
    match xs {
        nil => {}
        cons(x, xt) => { match ys {
            nil => {}
            cons(y, yt) => {
                if x == y {
                    ext_strict_less_survives_append(xt, yt, x_tail, y_tail, inverted);
                }
            }
        } }
    }
}

lem ext_suffix_bound_at(xs: list<u8>, candidate: list<u8>, index: i32, inverted: bool)
    req ext_all_suffixes_le(xs, candidate, inverted) == true &*&
        0 <= index &*& index < length(xs);
    ens ext_lex_less(candidate, drop(index, xs), inverted) == false;
{
    match xs {
        nil => {}
        cons(x, xt) => {
            if index != 0 {
                ext_positive(index);
                ext_suffix_bound_at(xt, candidate, index - 1, inverted);
            }
        }
    }
}

lem ext_maximal_suffix_index_monotone(word: list<u8>, added: list<u8>, old_cut: i32, new_cut: i32, inverted: bool)
    req 0 <= old_cut &*& old_cut < length(word) &*&
        0 <= new_cut &*& new_cut < length(append(word, added)) &*&
        ext_all_suffixes_le(word, drop(old_cut, word), inverted) == true &*&
        ext_all_suffixes_le(append(word, added), drop(new_cut, append(word, added)), inverted) == true;
    ens old_cut <= new_cut;
{
    if new_cut < old_cut {
        ext_suffix_bound_at(word, drop(old_cut, word), new_cut, inverted);
        length_drop(old_cut, word);
        length_drop(new_cut, word);
        ext_shorter_not_less_forces_strict_reverse(drop(new_cut, word), drop(old_cut, word), inverted);
        ext_strict_less_survives_append(drop(new_cut, word), drop(old_cut, word), added, added, inverted);
        ext_drop_append(word, added, new_cut);
        ext_drop_append(word, added, old_cut);
        length_append(word, added);
        ext_suffix_bound_at(append(word, added), drop(new_cut, append(word, added)), old_cut, inverted);
    }
}

lem ext_lex_less_nonprefix_is_strict(xs: list<u8>, ys: list<u8>, inverted: bool)
    req ext_lex_less(xs, ys, inverted) == true &*& ext_prefix(xs, ys) == false;
    ens ext_strict_less(xs, ys, inverted) == true;
{
    match xs {
        nil => {}
        cons(x, xt) => {
            match ys {
                nil => {}
                cons(y, yt) => {
                    if x == y {
                        ext_lex_less_nonprefix_is_strict(xt, yt, inverted);
                    }
                }
            }
        }
    }
}

lem ext_strict_witness(xs: list<u8>, ys: list<u8>, inverted: bool)
    req ext_strict_less(xs, ys, inverted) == true;
    ens 0 <= ext_first_mismatch(xs, ys) &*&
        ext_first_mismatch(xs, ys) < length(xs) &*&
        ext_first_mismatch(xs, ys) < length(ys) &*&
        take(ext_first_mismatch(xs, ys), xs) == take(ext_first_mismatch(xs, ys), ys) &*&
        (if inverted { nth(ext_first_mismatch(xs, ys), xs) > nth(ext_first_mismatch(xs, ys), ys) }
                     else { nth(ext_first_mismatch(xs, ys), xs) < nth(ext_first_mismatch(xs, ys), ys) });
{
    match xs {
        nil => {}
        cons(x, xt) => {
            match ys {
                nil => {}
                cons(y, yt) => {
                    if x == y {
                        ext_strict_witness(xt, yt, inverted);
                    }
                }
            }
        }
    }
}

lem ext_root_shift_witness(root: list<u8>, shift: i32, inverted: bool)
    req 1 <= shift &*& shift < length(root) &*&
        ext_lex_less(drop(shift, root), root, inverted) == true &*&
        ext_prefix(drop(shift, root), root) == false;
    ens 0 <= ext_first_mismatch(drop(shift, root), root) &*&
        ext_first_mismatch(drop(shift, root), root) < length(root) - shift &*&
        take(ext_first_mismatch(drop(shift, root), root), drop(shift, root)) ==
            take(ext_first_mismatch(drop(shift, root), root), root) &*&
        (if inverted {
            nth(ext_first_mismatch(drop(shift, root), root), drop(shift, root)) >
                nth(ext_first_mismatch(drop(shift, root), root), root)
        } else {
            nth(ext_first_mismatch(drop(shift, root), root), drop(shift, root)) <
                nth(ext_first_mismatch(drop(shift, root), root), root)
        });
{
    ext_lex_less_nonprefix_is_strict(drop(shift, root), root, inverted);
    ext_strict_witness(drop(shift, root), root, inverted);
    length_drop(shift, root);
}

@*/

// Standalone periodic finite-word representation over bytes.
/*@

fix pw_periodic(root: list<u8>, word: list<u8>, base: i32) -> bool {
    match word {
        nil => true,
        cons(x, xt) => x == nth(base % length(root), root) &&
                       pw_periodic(root, xt, base + 1)
    }
}

fix pw_strict_suffixes(root: list<u8>, suffix: list<u8>, inverted: bool) -> bool {
    match suffix {
        nil => true,
        cons(x, xt) => ext_strict_less(suffix, root, inverted) &&
                       pw_strict_suffixes(root, xt, inverted)
    }
}

fix pw_is_period(word: list<u8>, period: i32) -> bool {
    0 < period && period <= length(word) &&
        drop(period, word) == take(length(word) - period, word)
}

fix pw_no_periods_in_range(word: list<u8>, counters: list<u8>, first: i32) -> bool {
    match counters {
        nil => true,
        cons(x, xt) => !pw_is_period(word, first) &&
                       pw_no_periods_in_range(word, xt, first + 1)
    }
}

lem pw_mod_small(value: i32, period: i32)
    req 0 <= value &*& value < period;
    ens value % period == value;
{
    div_rem_nonneg_unique(value, period, 0, value);
}

lem pw_mod_successor(value: i32, period: i32)
    req 0 <= value &*& 1 <= period;
    ens (value + 1) % period ==
        (if value % period + 1 == period { 0 } else { value % period + 1 });
{
    div_rem_nonneg(value, period);
    if value % period + 1 == period {
        div_rem_nonneg_unique(value + 1, period, value / period + 1, 0);
    } else {
        div_rem_nonneg_unique(value + 1, period, value / period, value % period + 1);
    }
}

lem pw_nth_drop(xs: list<u8>, skipped: i32, index: i32)
    req 0 <= skipped &*& 0 <= index &*& skipped + index < length(xs);
    ens nth(index, drop(skipped, xs)) == nth(skipped + index, xs);
{
    match xs {
        nil => {}
        cons(x, xt) => {
            if skipped != 0 {
                ext_positive(skipped);
                pw_nth_drop(xt, skipped - 1, index);
            }
        }
    }
}

lem pw_take_earlier(xs: list<u8>, count: i32, earlier: i32)
    req 0 <= earlier &*& earlier <= count &*& count <= length(xs);
    ens take(earlier, take(count, xs)) == take(earlier, xs);
{
    match xs {
        nil => {}
        cons(x, xt) => {
            if earlier != 0 {
                ext_positive(earlier);
                ext_positive(count);
                pw_take_earlier(xt, count - 1, earlier - 1);
            }
        }
    }
}

lem pw_periodic_drop(root: list<u8>, word: list<u8>, base: i32, skipped: i32)
    req pw_periodic(root, word, base) == true &*& 0 <= skipped &*& skipped <= length(word);
    ens pw_periodic(root, drop(skipped, word), base + skipped) == true;
{
    match word {
        nil => {}
        cons(x, xt) => {
            if skipped != 0 {
                ext_positive(skipped);
                pw_periodic_drop(root, xt, base + 1, skipped - 1);
            }
        }
    }
}

lem pw_periodic_nth(root: list<u8>, word: list<u8>, base: i32, index: i32)
    req pw_periodic(root, word, base) == true &*& 0 <= index &*& index < length(word);
    ens nth(index, word) == nth((base + index) % length(root), root);
{
    match word {
        nil => {}
        cons(x, xt) => {
            if index != 0 {
                ext_positive(index);
                pw_periodic_nth(root, xt, base + 1, index - 1);
            }
        }
    }
}

lem pw_periodic_append(root: list<u8>, word: list<u8>, base: i32, added: u8)
    req pw_periodic(root, word, base) == true &*&
        added == nth((base + length(word)) % length(root), root);
    ens pw_periodic(root, append(word, cons(added, nil)), base) == true;
{
    match word {
        nil => {}
        cons(x, xt) => {
            pw_periodic_append(root, xt, base + 1, added);
        }
    }
}

lem pw_periodic_segment(root: list<u8>, word: list<u8>, base: i32, count: i32)
    req 1 <= length(root) &*& 0 <= base &*& 0 <= count &*& count <= length(word) &*&
        base % length(root) + count <= length(root) &*&
        pw_periodic(root, word, base) == true;
    ens take(count, word) == take(count, drop(base % length(root), root));
{
    match word {
        nil => {}
        cons(x, xt) => {
            div_rem_nonneg(base, length(root));
            if count != 0 {
                ext_positive(count);
                drop_n_plus_one(base % length(root), root);
                if count > 1 {
                    pw_mod_successor(base, length(root));
                    pw_periodic_segment(root, xt, base + 1, count - 1);
                }
            }
        }
    }
}

lem pw_same_phase_prefix(root: list<u8>, shorter: list<u8>, longer: list<u8>, short_base: i32, long_base: i32)
    req 1 <= length(root) &*& 0 <= short_base &*& 0 <= long_base &*&
        short_base % length(root) == long_base % length(root) &*&
        length(shorter) <= length(longer) &*&
        pw_periodic(root, shorter, short_base) == true &*&
        pw_periodic(root, longer, long_base) == true;
    ens shorter == take(length(shorter), longer);
{
    match shorter {
        nil => {}
        cons(x, xt) => {
            match longer {
                nil => {}
                cons(y, yt) => {
                    pw_mod_successor(short_base, length(root));
                    pw_mod_successor(long_base, length(root));
                    pw_same_phase_prefix(root, xt, yt, short_base + 1, long_base + 1);
                }
            }
        }
    }
}

lem pw_strict_suffix_at(root: list<u8>, suffix: list<u8>, index: i32, inverted: bool)
    req pw_strict_suffixes(root, suffix, inverted) == true &*&
        0 <= index &*& index < length(suffix);
    ens ext_strict_less(drop(index, suffix), root, inverted) == true;
{
    match suffix {
        nil => {}
        cons(x, xt) => {
            if index != 0 {
                ext_positive(index);
                pw_strict_suffix_at(root, xt, index - 1, inverted);
            }
        }
    }
}

lem pw_root_strict_at(root: list<u8>, shift: i32, inverted: bool)
    req 1 <= shift &*& shift < length(root) &*&
        pw_strict_suffixes(root, tail(root), inverted) == true;
    ens ext_strict_less(drop(shift, root), root, inverted) == true;
{
    match root {
        nil => {}
        cons(x, xt) => {
            pw_strict_suffix_at(root, xt, shift - 1, inverted);
        }
    }
}

lem pw_strict_from_witness(xs: list<u8>, ys: list<u8>, witness: i32, inverted: bool)
    req 0 <= witness &*& witness < length(xs) &*& witness < length(ys) &*&
        take(witness, xs) == take(witness, ys) &*&
        (if inverted { nth(witness, xs) > nth(witness, ys) }
                     else { nth(witness, xs) < nth(witness, ys) });
    ens ext_strict_less(xs, ys, inverted) == true;
{
    match xs {
        nil => {}
        cons(x, xt) => {
            match ys {
                nil => {}
                cons(y, yt) => {
                    if witness != 0 {
                        ext_positive(witness);
                        pw_strict_from_witness(xt, yt, witness - 1, inverted);
                    }
                }
            }
        }
    }
}

lem pw_strict_excludes_reverse(xs: list<u8>, ys: list<u8>, inverted: bool)
    req ext_strict_less(xs, ys, inverted) == true;
    ens ext_lex_less(ys, xs, inverted) == false;
{
    match xs {
        nil => {}
        cons(x, xt) => {
            match ys {
                nil => {}
                cons(y, yt) => {
                    if x == y {
                        pw_strict_excludes_reverse(xt, yt, inverted);
                    }
                }
            }
        }
    }
}

lem pw_not_less_than_prefix(xs: list<u8>, count: i32, inverted: bool)
    req 0 <= count &*& count <= length(xs);
    ens ext_lex_less(xs, take(count, xs), inverted) == false;
{
    match xs {
        nil => {}
        cons(x, xt) => {
            if count != 0 {
                ext_positive(count);
                pw_not_less_than_prefix(xt, count - 1, inverted);
            }
        }
    }
}

lem pw_periodic_suffix_comparison(root: list<u8>, word: list<u8>, shift: i32, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        0 <= shift &*& shift < length(word) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true;
    ens ext_lex_less(word, drop(shift, word), inverted) == false;
{
    let phase = shift % length(root);
    let suffix = drop(shift, word);
    div_rem_nonneg(shift, length(root));
    pw_mod_small(0, length(root));
    pw_periodic_drop(root, word, 0, shift);
    length_drop(shift, word);
    if phase == 0 {
        pw_same_phase_prefix(root, suffix, word, shift, 0);
        pw_not_less_than_prefix(word, length(suffix), inverted);
    } else {
        ext_positive(phase);
        pw_root_strict_at(root, phase, inverted);
        ext_strict_witness(drop(phase, root), root, inverted);
        let witness = ext_first_mismatch(drop(phase, root), root);
        length_drop(phase, root);
        if witness < length(suffix) {
            pw_periodic_segment(root, word, 0, witness + 1);
            pw_periodic_segment(root, suffix, shift, witness + 1);
            pw_take_earlier(word, witness + 1, witness);
            pw_take_earlier(root, witness + 1, witness);
            pw_take_earlier(suffix, witness + 1, witness);
            pw_take_earlier(drop(phase, root), witness + 1, witness);
            nth_take(witness, witness + 1, word);
            nth_take(witness, witness + 1, root);
            nth_take(witness, witness + 1, suffix);
            nth_take(witness, witness + 1, drop(phase, root));
            pw_strict_from_witness(suffix, word, witness, inverted);
            pw_strict_excludes_reverse(suffix, word, inverted);
        } else {
            pw_periodic_segment(root, word, 0, length(suffix));
            pw_periodic_segment(root, suffix, shift, length(suffix));
            pw_take_earlier(root, witness, length(suffix));
            pw_take_earlier(drop(phase, root), witness, length(suffix));
            take_length(suffix);
            pw_not_less_than_prefix(word, length(suffix), inverted);
        }
    }
}

lem pw_selfmax_suffixes(root: list<u8>, word: list<u8>, suffix: list<u8>, shift: i32, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        0 <= shift &*& shift <= length(word) &*& suffix == drop(shift, word) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true;
    ens ext_all_suffixes_le(suffix, word, inverted) == true;
{
    match suffix {
        nil => {}
        cons(x, xt) => {
            length_drop(shift, word);
            pw_periodic_suffix_comparison(root, word, shift, inverted);
            drop_n_plus_one(shift, word);
            pw_selfmax_suffixes(root, word, xt, shift + 1, inverted);
        }
    }
}

lem pw_periodic_full_period(root: list<u8>, word: list<u8>)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        pw_periodic(root, word, 0) == true;
    ens pw_is_period(word, length(root)) == true;
{
    div_rem_nonneg_unique(length(root), length(root), 1, 0);
    pw_mod_small(0, length(root));
    pw_periodic_drop(root, word, 0, length(root));
    pw_same_phase_prefix(root, drop(length(root), word), word, length(root), 0);
    length_drop(length(root), word);
}

lem pw_no_small_period(root: list<u8>, word: list<u8>, period: i32, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        1 <= period &*& period < length(root) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true;
    ens pw_is_period(word, period) == false;
{
    if pw_is_period(word, period) {
        pw_root_strict_at(root, period, inverted);
        ext_strict_witness(drop(period, root), root, inverted);
        let witness = ext_first_mismatch(drop(period, root), root);
        length_drop(period, root);
        pw_mod_small(0, length(root));
        pw_periodic_segment(root, word, 0, length(root));
        pw_nth_drop(root, period, witness);
        pw_nth_drop(word, period, witness);
    }
}

lem pw_no_small_periods_range(root: list<u8>, word: list<u8>, counters: list<u8>, first: i32, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        1 <= first &*& first + length(counters) <= length(root) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true;
    ens pw_no_periods_in_range(word, counters, first) == true;
{
    match counters {
        nil => {}
        cons(x, xt) => {
            pw_no_small_period(root, word, first, inverted);
            pw_no_small_periods_range(root, word, xt, first + 1, inverted);
        }
    }
}

lem pw_represented_word_properties(root: list<u8>, word: list<u8>, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true;
    ens ext_all_suffixes_le(word, word, inverted) == true &*&
        pw_is_period(word, length(root)) == true &*&
        pw_no_periods_in_range(word, tail(root), 1) == true;
{
    match root {
        nil => {}
        cons(x, xt) => {
            pw_selfmax_suffixes(root, word, word, 0, inverted);
            pw_periodic_full_period(root, word);
            pw_no_small_periods_range(root, word, xt, 1, inverted);
        }
    }
}

lem pw_equal_append_case(root: list<u8>, word: list<u8>, added: u8, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true &*&
        added == nth(length(word) % length(root), root);
    ens pw_periodic(root, append(word, cons(added, nil)), 0) == true &*&
        ext_all_suffixes_le(append(word, cons(added, nil)), append(word, cons(added, nil)), inverted) == true &*&
        pw_is_period(append(word, cons(added, nil)), length(root)) == true &*&
        pw_no_periods_in_range(append(word, cons(added, nil)), tail(root), 1) == true;
{
    pw_periodic_append(root, word, 0, added);
    length_append(word, cons(added, nil));
    pw_represented_word_properties(root, append(word, cons(added, nil)), inverted);
}

lem pw_mod_add_no_wrap(value: i32, added: i32, period: i32)
    req 0 <= value &*& 0 <= added &*& 1 <= period &*& value % period + added < period;
    ens (value + added) % period == value % period + added;
{
    div_rem_nonneg(value, period);
    div_rem_nonneg_unique(value + added, period, value / period, value % period + added);
}

lem pw_mod_add_zero_phase(value: i32, added: i32, period: i32)
    req 0 <= value &*& 0 <= added &*& 1 <= period &*& value % period == 0;
    ens (value + added) % period == added % period;
{
    div_rem_nonneg(value, period);
    div_rem_nonneg(added, period);
    div_rem_nonneg_unique(value + added, period, value / period + added / period, added % period);
}

lem pw_take_append_left(xs: list<u8>, ys: list<u8>, count: i32)
    req 0 <= count &*& count <= length(xs);
    ens take(count, append(xs, ys)) == take(count, xs);
{
    match xs {
        nil => {}
        cons(x, xt) => {
            if count != 0 {
                ext_positive(count);
                pw_take_append_left(xt, ys, count - 1);
            }
        }
    }
}

lem pw_append_below_next_prefix_symbol(word: list<u8>, prefix: list<u8>, added: u8, inverted: bool)
    req length(prefix) < length(word) &*& prefix == take(length(prefix), word) &*&
        (if inverted { added > nth(length(prefix), word) }
                     else { added < nth(length(prefix), word) });
    ens ext_strict_less(append(prefix, cons(added, nil)), append(word, cons(added, nil)), inverted) == true;
{
    pw_take_append_left(word, cons(added, nil), length(prefix));
    pw_take_append_left(prefix, cons(added, nil), length(prefix));
    nth_append_r(prefix, cons(added, nil), 0);
    nth_append(word, cons(added, nil), length(prefix));
    length_append(word, cons(added, nil));
    length_append(prefix, cons(added, nil));
    pw_strict_from_witness(append(prefix, cons(added, nil)), append(word, cons(added, nil)), length(prefix), inverted);
}

lem pw_strict_periodic_suffix_with_fitting_witness(root: list<u8>, word: list<u8>, shift: i32, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        1 <= shift &*& shift < length(word) &*& shift % length(root) != 0 &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true &*&
        ext_first_mismatch(drop(shift % length(root), root), root) < length(word) - shift;
    ens ext_strict_less(drop(shift, word), word, inverted) == true;
{
    let phase = shift % length(root);
    let suffix = drop(shift, word);
    div_rem_nonneg(shift, length(root));
    ext_positive(phase);
    pw_mod_small(0, length(root));
    pw_periodic_drop(root, word, 0, shift);
    length_drop(shift, word);
    pw_root_strict_at(root, phase, inverted);
    ext_strict_witness(drop(phase, root), root, inverted);
    let witness = ext_first_mismatch(drop(phase, root), root);
    length_drop(phase, root);
    pw_periodic_segment(root, word, 0, witness + 1);
    pw_periodic_segment(root, suffix, shift, witness + 1);
    pw_take_earlier(word, witness + 1, witness);
    pw_take_earlier(root, witness + 1, witness);
    pw_take_earlier(suffix, witness + 1, witness);
    pw_take_earlier(drop(phase, root), witness + 1, witness);
    nth_take(witness, witness + 1, word);
    nth_take(witness, witness + 1, root);
    nth_take(witness, witness + 1, suffix);
    nth_take(witness, witness + 1, drop(phase, root));
    pw_strict_from_witness(suffix, word, witness, inverted);
}

lem pw_smaller_append_suffix(root: list<u8>, word: list<u8>, added: u8, shift: i32, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        1 <= shift &*& shift <= length(word) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true &*&
        (if inverted { added > nth(length(word) % length(root), root) }
                     else { added < nth(length(word) % length(root), root) });
    ens ext_strict_less(drop(shift, append(word, cons(added, nil))), append(word, cons(added, nil)), inverted) == true;
{
    let phase = shift % length(root);
    let suffix = drop(shift, word);
    let ell = length(word) - shift;
    div_rem_nonneg(shift, length(root));
    pw_mod_small(0, length(root));
    pw_periodic_drop(root, word, 0, shift);
    length_drop(shift, word);
    ext_drop_append(word, cons(added, nil), shift);
    if phase == 0 {
        pw_same_phase_prefix(root, suffix, word, shift, 0);
        pw_mod_add_zero_phase(shift, ell, length(root));
        pw_periodic_nth(root, word, 0, ell);
        pw_append_below_next_prefix_symbol(word, suffix, added, inverted);
    } else {
        ext_positive(phase);
        pw_root_strict_at(root, phase, inverted);
        ext_strict_witness(drop(phase, root), root, inverted);
        let witness = ext_first_mismatch(drop(phase, root), root);
        length_drop(phase, root);
        if witness < ell {
            pw_strict_periodic_suffix_with_fitting_witness(root, word, shift, inverted);
            ext_strict_less_survives_append(suffix, word, cons(added, nil), cons(added, nil), inverted);
        } else {
            pw_periodic_segment(root, word, 0, ell);
            pw_periodic_segment(root, suffix, shift, ell);
            pw_take_earlier(root, witness, ell);
            pw_take_earlier(drop(phase, root), witness, ell);
            take_length(suffix);
            pw_mod_add_no_wrap(shift, ell, length(root));
            pw_mod_small(ell, length(root));
            pw_periodic_nth(root, word, 0, ell);
            pw_nth_drop(root, phase, ell);
            if ell != witness {
                nth_take(ell, witness, root);
                nth_take(ell, witness, drop(phase, root));
            }
            pw_append_below_next_prefix_symbol(word, suffix, added, inverted);
        }
    }
}

lem pw_smaller_append_all_suffixes(root: list<u8>, word: list<u8>, added: u8, suffix: list<u8>, shift: i32, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        1 <= shift &*& shift <= length(word) + 1 &*&
        suffix == drop(shift, append(word, cons(added, nil))) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true &*&
        (if inverted { added > nth(length(word) % length(root), root) }
                     else { added < nth(length(word) % length(root), root) });
    ens pw_strict_suffixes(append(word, cons(added, nil)), suffix, inverted) == true;
{
    match suffix {
        nil => {}
        cons(x, xt) => {
            length_append(word, cons(added, nil));
            length_drop(shift, append(word, cons(added, nil)));
            pw_smaller_append_suffix(root, word, added, shift, inverted);
            drop_n_plus_one(shift, append(word, cons(added, nil)));
            pw_smaller_append_all_suffixes(root, word, added, xt, shift + 1, inverted);
        }
    }
}

lem pw_self_root_periodic(root: list<u8>, suffix: list<u8>, base: i32)
    req 1 <= length(root) &*& 0 <= base &*& base <= length(root) &*&
        suffix == drop(base, root);
    ens pw_periodic(root, suffix, base) == true;
{
    match suffix {
        nil => {}
        cons(x, xt) => {
            length_drop(base, root);
            pw_mod_small(base, length(root));
            drop_n_plus_one(base, root);
            pw_self_root_periodic(root, xt, base + 1);
        }
    }
}

lem pw_smaller_append_case(root: list<u8>, word: list<u8>, added: u8, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true &*&
        (if inverted { added > nth(length(word) % length(root), root) }
                     else { added < nth(length(word) % length(root), root) });
    ens pw_strict_suffixes(append(word, cons(added, nil)), tail(append(word, cons(added, nil))), inverted) == true &*&
        pw_periodic(append(word, cons(added, nil)), append(word, cons(added, nil)), 0) == true &*&
        ext_all_suffixes_le(append(word, cons(added, nil)), append(word, cons(added, nil)), inverted) == true &*&
        pw_is_period(append(word, cons(added, nil)), length(word) + 1) == true &*&
        pw_no_periods_in_range(append(word, cons(added, nil)), tail(append(word, cons(added, nil))), 1) == true;
{
    match word {
        nil => {}
        cons(x, xt) => {
            let extended = append(word, cons(added, nil));
            pw_smaller_append_all_suffixes(root, word, added, tail(extended), 1, inverted);
            length_append(word, cons(added, nil));
            pw_self_root_periodic(extended, extended, 0);
            pw_represented_word_properties(extended, extended, inverted);
        }
    }
}

lem pw_period_boundary(value: i32, period: i32)
    req 1 <= period &*& period <= value;
    ens 0 < value - value % period &*& value - value % period <= value &*&
        (value - value % period) % period == 0 &*&
        0 <= value % period &*& value % period < period;
{
    div_rem_nonneg(value, period);
    div_rem_nonneg_unique(value - value % period, period, value / period, 0);
}

lem pw_append_above_next_prefix_symbol(word: list<u8>, prefix: list<u8>, added: u8, inverted: bool)
    req length(prefix) < length(word) &*& prefix == take(length(prefix), word) &*&
        (if inverted { added < nth(length(prefix), word) }
                     else { added > nth(length(prefix), word) });
    ens ext_strict_less(append(word, cons(added, nil)), append(prefix, cons(added, nil)), inverted) == true;
{
    pw_take_append_left(word, cons(added, nil), length(prefix));
    pw_take_append_left(prefix, cons(added, nil), length(prefix));
    nth_append_r(prefix, cons(added, nil), 0);
    nth_append(word, cons(added, nil), length(prefix));
    length_append(word, cons(added, nil));
    length_append(prefix, cons(added, nil));
    pw_strict_from_witness(append(word, cons(added, nil)), append(prefix, cons(added, nil)), length(prefix), inverted);
}

lem pw_greater_append_excludes_earlier(root: list<u8>, word: list<u8>, added: u8, earlier: i32, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        0 <= earlier &*& earlier < length(word) - length(word) % length(root) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true &*&
        (if inverted { added < nth(length(word) % length(root), root) }
                     else { added > nth(length(word) % length(root), root) });
    ens ext_strict_less(drop(earlier, append(word, cons(added, nil))),
            drop(length(word) - length(word) % length(root), append(word, cons(added, nil))), inverted) == true;
{
    let residue = length(word) % length(root);
    let boundary = length(word) - residue;
    let candidate = drop(boundary, word);
    let suffix = drop(earlier, word);
    let phase = earlier % length(root);
    pw_period_boundary(length(word), length(root));
    div_rem_nonneg(earlier, length(root));
    pw_mod_small(0, length(root));
    length_drop(boundary, word);
    length_drop(earlier, word);
    pw_periodic_drop(root, word, 0, boundary);
    pw_periodic_drop(root, word, 0, earlier);
    pw_periodic_segment(root, candidate, boundary, residue);
    take_length(candidate);
    ext_drop_append(word, cons(added, nil), boundary);
    ext_drop_append(word, cons(added, nil), earlier);
    if phase == 0 {
        pw_periodic_segment(root, suffix, earlier, residue + 1);
        pw_take_earlier(suffix, residue + 1, residue);
        pw_take_earlier(root, residue + 1, residue);
        nth_take(residue, residue + 1, suffix);
        nth_take(residue, residue + 1, root);
        pw_append_above_next_prefix_symbol(suffix, candidate, added, inverted);
    } else {
        ext_positive(phase);
        pw_root_strict_at(root, phase, inverted);
        ext_strict_witness(drop(phase, root), root, inverted);
        let witness = ext_first_mismatch(drop(phase, root), root);
        length_drop(phase, root);
        if witness < residue {
            pw_periodic_segment(root, candidate, boundary, witness + 1);
            pw_periodic_segment(root, suffix, earlier, witness + 1);
            pw_take_earlier(candidate, witness + 1, witness);
            pw_take_earlier(root, witness + 1, witness);
            pw_take_earlier(suffix, witness + 1, witness);
            pw_take_earlier(drop(phase, root), witness + 1, witness);
            nth_take(witness, witness + 1, candidate);
            nth_take(witness, witness + 1, root);
            nth_take(witness, witness + 1, suffix);
            nth_take(witness, witness + 1, drop(phase, root));
            pw_strict_from_witness(suffix, candidate, witness, inverted);
            ext_strict_less_survives_append(suffix, candidate, cons(added, nil), cons(added, nil), inverted);
        } else {
            pw_periodic_segment(root, suffix, earlier, residue + 1);
            pw_take_earlier(suffix, residue + 1, residue);
            pw_take_earlier(drop(phase, root), residue + 1, residue);
            pw_take_earlier(root, witness, residue);
            pw_take_earlier(drop(phase, root), witness, residue);
            nth_take(residue, residue + 1, suffix);
            nth_take(residue, residue + 1, drop(phase, root));
            if residue != witness {
                nth_take(residue, witness, root);
                nth_take(residue, witness, drop(phase, root));
            }
            pw_append_above_next_prefix_symbol(suffix, candidate, added, inverted);
        }
    }
}

lem pw_greater_append_case(root: list<u8>, word: list<u8>, added: u8, new_cut: i32, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        0 <= new_cut &*& new_cut < length(word) + 1 &*&
        ext_all_suffixes_le(append(word, cons(added, nil)), drop(new_cut, append(word, cons(added, nil))), inverted) == true &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true &*&
        (if inverted { added < nth(length(word) % length(root), root) }
                     else { added > nth(length(word) % length(root), root) });
    ens length(word) - length(word) % length(root) <= new_cut;
{
    let boundary = length(word) - length(word) % length(root);
    if new_cut < boundary {
        let extended = append(word, cons(added, nil));
        pw_period_boundary(length(word), length(root));
        pw_greater_append_excludes_earlier(root, word, added, new_cut, inverted);
        ext_strict_less_survives_append(drop(new_cut, extended), drop(boundary, extended), nil, nil, inverted);
        length_append(word, cons(added, nil));
        ext_suffix_bound_at(extended, drop(new_cut, extended), boundary, inverted);
    }
}

lem pw_greater_append_not_selfmax(root: list<u8>, word: list<u8>, added: u8, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true &*&
        (if inverted { added < nth(length(word) % length(root), root) }
                     else { added > nth(length(word) % length(root), root) });
    ens ext_all_suffixes_le(append(word, cons(added, nil)), append(word, cons(added, nil)), inverted) == false;
{
    if ext_all_suffixes_le(append(word, cons(added, nil)), append(word, cons(added, nil)), inverted) {
        drop_0(append(word, cons(added, nil)));
        pw_greater_append_case(root, word, added, 0, inverted);
        pw_period_boundary(length(word), length(root));
    }
}

fix pw_choose_root(reversed: list<u8>, inverted: bool) -> list<u8> {
    match reversed {
        nil => nil,
        cons(added, previous) =>
            if previous == nil { cons(added, nil) }
            else {
                if (if inverted {
                    added > nth(length(reverse(previous)) % length(pw_choose_root(previous, inverted)), pw_choose_root(previous, inverted))
                } else {
                    added < nth(length(reverse(previous)) % length(pw_choose_root(previous, inverted)), pw_choose_root(previous, inverted))
                }) { reverse(reversed) }
                else { pw_choose_root(previous, inverted) }
            }
    }
}

lem pw_length_reverse(word: list<u8>)
    req true;
    ens length(reverse(word)) == length(word);
{
    match word {
        nil => {}
        cons(x, xt) => {
            pw_length_reverse(xt);
            length_append(reverse(xt), cons(x, nil));
        }
    }
}

lem pw_selfmax_prefix_suffixes(prefix: list<u8>, added: list<u8>, suffix: list<u8>, shift: i32, inverted: bool)
    req 0 <= shift &*& shift <= length(prefix) &*& suffix == drop(shift, prefix) &*&
        ext_all_suffixes_le(append(prefix, added), append(prefix, added), inverted) == true;
    ens ext_all_suffixes_le(suffix, prefix, inverted) == true;
{
    match suffix {
        nil => {}
        cons(x, xt) => {
            length_drop(shift, prefix);
            if ext_lex_less(prefix, suffix, inverted) {
                ext_longer_lex_less_is_strict(prefix, suffix, inverted);
                ext_strict_less_survives_append(prefix, suffix, added, added, inverted);
                ext_drop_append(prefix, added, shift);
                length_append(prefix, added);
                ext_suffix_bound_at(append(prefix, added), append(prefix, added), shift, inverted);
            }
            drop_n_plus_one(shift, prefix);
            pw_selfmax_prefix_suffixes(prefix, added, xt, shift + 1, inverted);
        }
    }
}

lem pw_selfmax_prefix(prefix: list<u8>, added: list<u8>, inverted: bool)
    req ext_all_suffixes_le(append(prefix, added), append(prefix, added), inverted) == true;
    ens ext_all_suffixes_le(prefix, prefix, inverted) == true;
{
    drop_0(prefix);
    pw_selfmax_prefix_suffixes(prefix, added, prefix, 0, inverted);
}

lem pw_selfmax_has_root(reversed: list<u8>, inverted: bool)
    req reversed != nil &*&
        ext_all_suffixes_le(reverse(reversed), reverse(reversed), inverted) == true;
    ens 1 <= length(pw_choose_root(reversed, inverted)) &*&
        length(pw_choose_root(reversed, inverted)) <= length(reverse(reversed)) &*&
        pw_periodic(pw_choose_root(reversed, inverted), reverse(reversed), 0) == true &*&
        pw_strict_suffixes(pw_choose_root(reversed, inverted), tail(pw_choose_root(reversed, inverted)), inverted) == true &*&
        pw_is_period(reverse(reversed), length(pw_choose_root(reversed, inverted))) == true &*&
        pw_no_periods_in_range(reverse(reversed), tail(pw_choose_root(reversed, inverted)), 1) == true;
{
    match reversed {
        nil => {}
        cons(added, previous) => {
            match previous {
                nil => {
                    pw_self_root_periodic(cons(added, nil), cons(added, nil), 0);
                    pw_represented_word_properties(cons(added, nil), cons(added, nil), inverted);
                }
                cons(last, rest) => {
                    let prefix = reverse(previous);
                    pw_length_reverse(previous);
                    pw_selfmax_prefix(prefix, cons(added, nil), inverted);
                    pw_selfmax_has_root(previous, inverted);
                    let root = pw_choose_root(previous, inverted);
                    let expected = nth(length(prefix) % length(root), root);
                    if (if inverted { added > expected } else { added < expected }) {
                        pw_smaller_append_case(root, prefix, added, inverted);
                    } else {
                        if added == expected {
                            pw_equal_append_case(root, prefix, added, inverted);
                        } else {
                            pw_greater_append_not_selfmax(root, prefix, added, inverted);
                        }
                    }
                }
            }
        }
    }
}

fix pw_least_period(word: list<u8>, period: i32) -> bool {
    pw_is_period(word, period) &&
        pw_no_periods_in_range(word, drop(1, take(period, word)), 1)
}

lem pw_drop_one_is_tail(word: list<u8>)
    req true;
    ens drop(1, word) == tail(word);
{
    match word {
        nil => {}
        cons(x, xt) => {}
    }
}

lem pw_no_periods_at(word: list<u8>, counters: list<u8>, first: i32, index: i32)
    req 0 <= index &*& index < length(counters) &*&
        pw_no_periods_in_range(word, counters, first) == true;
    ens pw_is_period(word, first + index) == false;
{
    match counters {
        nil => {}
        cons(x, xt) => {
            if index != 0 {
                ext_positive(index);
                pw_no_periods_at(word, xt, first + 1, index - 1);
            }
        }
    }
}

lem pw_least_period_unique(word: list<u8>, first: i32, second: i32)
    req pw_least_period(word, first) == true &*& pw_least_period(word, second) == true;
    ens first == second;
{
    if first < second {
        length_take(second, word);
        length_drop(1, take(second, word));
        pw_no_periods_at(word, drop(1, take(second, word)), 1, first - 1);
    } else {
        if second < first {
            length_take(first, word);
            length_drop(1, take(first, word));
            pw_no_periods_at(word, drop(1, take(first, word)), 1, second - 1);
        }
    }
}

lem pw_represented_least_period(root: list<u8>, word: list<u8>, inverted: bool)
    req 1 <= length(root) &*& length(root) <= length(word) &*&
        pw_periodic(root, word, 0) == true &*&
        pw_strict_suffixes(root, tail(root), inverted) == true;
    ens pw_least_period(word, length(root)) == true;
{
    pw_represented_word_properties(root, word, inverted);
    pw_mod_small(0, length(root));
    pw_periodic_segment(root, word, 0, length(root));
    pw_drop_one_is_tail(root);
}

lem pw_root_for_original_premises(word: list<u8>, period: i32, inverted: bool)
    req ext_all_suffixes_le(word, word, inverted) == true &*&
        pw_least_period(word, period) == true;
    ens length(pw_choose_root(reverse(word), inverted)) == period &*&
        pw_periodic(pw_choose_root(reverse(word), inverted), word, 0) == true &*&
        pw_strict_suffixes(pw_choose_root(reverse(word), inverted), tail(pw_choose_root(reverse(word), inverted)), inverted) == true &*&
        nth(length(word) % period, word) == nth(length(word) % period, pw_choose_root(reverse(word), inverted));
{
    reverse_reverse(word);
    pw_length_reverse(word);
    pw_selfmax_has_root(reverse(word), inverted);
    let root = pw_choose_root(reverse(word), inverted);
    pw_represented_least_period(root, word, inverted);
    pw_least_period_unique(word, length(root), period);
    div_rem_nonneg(length(word), period);
    pw_periodic_nth(root, word, 0, length(word) % period);
    pw_mod_small(length(word) % period, period);
}

lem selfmax_extension_smaller(word: list<u8>, period: i32, added: u8, inverted: bool)
    req ext_all_suffixes_le(word, word, inverted) == true &*&
        pw_least_period(word, period) == true &*&
        (if inverted { added > nth(length(word) % period, word) }
                     else { added < nth(length(word) % period, word) });
    ens ext_all_suffixes_le(append(word, cons(added, nil)), append(word, cons(added, nil)), inverted) == true &*&
        pw_strict_suffixes(append(word, cons(added, nil)), tail(append(word, cons(added, nil))), inverted) == true &*&
        pw_least_period(append(word, cons(added, nil)), length(word) + 1) == true;
{
    pw_root_for_original_premises(word, period, inverted);
    let root = pw_choose_root(reverse(word), inverted);
    pw_smaller_append_case(root, word, added, inverted);
    length_append(word, cons(added, nil));
    pw_represented_least_period(append(word, cons(added, nil)), append(word, cons(added, nil)), inverted);
}

lem selfmax_extension_equal(word: list<u8>, period: i32, added: u8, inverted: bool)
    req ext_all_suffixes_le(word, word, inverted) == true &*&
        pw_least_period(word, period) == true &*&
        added == nth(length(word) % period, word);
    ens ext_all_suffixes_le(append(word, cons(added, nil)), append(word, cons(added, nil)), inverted) == true &*&
        pw_least_period(append(word, cons(added, nil)), period) == true;
{
    pw_root_for_original_premises(word, period, inverted);
    let root = pw_choose_root(reverse(word), inverted);
    pw_equal_append_case(root, word, added, inverted);
    length_append(word, cons(added, nil));
    pw_represented_least_period(root, append(word, cons(added, nil)), inverted);
}

lem selfmax_extension_greater(word: list<u8>, period: i32, added: u8, new_cut: i32, inverted: bool)
    req ext_all_suffixes_le(word, word, inverted) == true &*&
        pw_least_period(word, period) == true &*&
        (if inverted { added < nth(length(word) % period, word) }
                     else { added > nth(length(word) % period, word) }) &*&
        0 <= new_cut &*& new_cut < length(word) + 1 &*&
        ext_all_suffixes_le(append(word, cons(added, nil)), drop(new_cut, append(word, cons(added, nil))), inverted) == true;
    ens length(word) - length(word) % period <= new_cut;
{
    pw_root_for_original_premises(word, period, inverted);
    let root = pw_choose_root(reverse(word), inverted);
    pw_greater_append_case(root, word, added, new_cut, inverted);
}

@*/

// Constructive maximal-suffix existence for arbitrary nonempty byte words.
// Requires only the existing ext_lex_less/ext_all_suffixes_le definitions.
/*@

lem ex_lex_irreflexive(word: list<u8>, inverted: bool)
    req true;
    ens ext_lex_less(word, word, inverted) == false;
{
    match word {
        nil => {}
        cons(x, xt) => {
            ex_lex_irreflexive(xt, inverted);
        }
    }
}

lem ex_lex_asymmetric(xs: list<u8>, ys: list<u8>, inverted: bool)
    req ext_lex_less(xs, ys, inverted) == true;
    ens ext_lex_less(ys, xs, inverted) == false;
{
    match xs {
        nil => {
            match ys {
                nil => {}
                cons(y, yt) => {}
            }
        }
        cons(x, xt) => {
            match ys {
                nil => {}
                cons(y, yt) => {
                    if x == y {
                        ex_lex_asymmetric(xt, yt, inverted);
                    }
                }
            }
        }
    }
}

lem ex_lex_not_less_transitive(first: list<u8>, middle: list<u8>, last: list<u8>, inverted: bool)
    req ext_lex_less(first, middle, inverted) == false &*&
        ext_lex_less(middle, last, inverted) == false;
    ens ext_lex_less(first, last, inverted) == false;
{
    match first {
        nil => {}
        cons(x, xt) => {
            match middle {
                nil => {}
                cons(y, yt) => {
                    match last {
                        nil => {}
                        cons(z, zt) => {
                            if x == y && y == z {
                                ex_lex_not_less_transitive(xt, yt, zt, inverted);
                            }
                        }
                    }
                }
            }
        }
    }
}

lem ex_lift_suffix_upper_bound(suffixes: list<u8>, old_bound: list<u8>, new_bound: list<u8>, inverted: bool)
    req ext_all_suffixes_le(suffixes, old_bound, inverted) == true &*&
        ext_lex_less(new_bound, old_bound, inverted) == false;
    ens ext_all_suffixes_le(suffixes, new_bound, inverted) == true;
{
    match suffixes {
        nil => {}
        cons(x, xt) => {
            ex_lex_not_less_transitive(new_bound, old_bound, suffixes, inverted);
            ex_lift_suffix_upper_bound(xt, old_bound, new_bound, inverted);
        }
    }
}

fix ext_max_cut(word: list<u8>, inverted: bool) -> i32 {
    match word {
        nil => 0,
        cons(x, xt) =>
            if xt == nil { 0 }
            else {
                if ext_lex_less(word, drop(ext_max_cut(xt, inverted), xt), inverted) {
                    ext_max_cut(xt, inverted) + 1
                } else { 0 }
            }
    }
}

lem maximal_suffix_exists(word: list<u8>, inverted: bool)
    req word != nil;
    ens 0 <= ext_max_cut(word, inverted) &*& ext_max_cut(word, inverted) < length(word) &*&
        ext_all_suffixes_le(word, drop(ext_max_cut(word, inverted), word), inverted) == true;
{
    match word {
        nil => {}
        cons(x, xt) => {
            match xt {
                nil => {
                    ex_lex_irreflexive(word, inverted);
                }
                cons(y, yt) => {
                    maximal_suffix_exists(xt, inverted);
                    let best_tail = drop(ext_max_cut(xt, inverted), xt);
                    if ext_lex_less(word, best_tail, inverted) {
                        ex_lex_asymmetric(word, best_tail, inverted);
                    } else {
                        ex_lift_suffix_upper_bound(xt, best_tail, word, inverted);
                        ex_lex_irreflexive(word, inverted);
                    }
                }
            }
        }
    }
}

@*/

// Standalone finite-word machine arithmetic. All ghost integers are mathematical integers.
/*@

lem wm_initial(n: i32)
    req 1 <= n;
    ens (1 <= (n) && 0 <= (0) && (0) < (1) && 0 <= (0) && (1)+(0) <= (n) && 1 <= (1) && (1) <= (1)-(0) && (0) < (1) && ((1)-(0)) % (1) == 0) == true &*& ((0)+(1)+(0)) == 1;
{
    div_rem_nonneg_unique(1,1,1,0);
    assert 1 % 1 == 0;
}
lem wm_upper_bound(n: i32, l: i32, r: i32, o: i32, p: i32)
    req (1 <= (n) && 0 <= (l) && (l) < (r) && 0 <= (o) && (r)+(o) <= (n) && 1 <= (p) && (p) <= (r)-(l) && (o) < (p) && ((r)-(l)) % (p) == 0) == true;
    ens 1 <= ((l)+(r)+(o)) &*& ((l)+(r)+(o)) <= 2*n-1;
{}
lem wm_smaller_numeric(n: i32, l: i32, r: i32, o: i32, p: i32)
    req (1 <= (n) && 0 <= (l) && (l) < (r) && 0 <= (o) && (r)+(o) <= (n) && 1 <= (p) && (p) <= (r)-(l) && (o) < (p) && ((r)-(l)) % (p) == 0) == true &*& r+o < n;
    ens (1 <= (n) && 0 <= (l) && (l) < (r+o+1) && 0 <= (0) && (r+o+1)+(0) <= (n) && 1 <= (r+o+1-l) && (r+o+1-l) <= (r+o+1)-(l) && (0) < (r+o+1-l) && ((r+o+1)-(l)) % (r+o+1-l) == 0) == true &*&
        ((l)+(r+o+1)+(0)) == ((l)+(r)+(o))+1;
{
    div_rem_nonneg_unique(r+o+1-l,r+o+1-l,1,0);
}
lem wm_equal_numeric(n: i32, l: i32, r: i32, o: i32, p: i32)
    req (1 <= (n) && 0 <= (l) && (l) < (r) && 0 <= (o) && (r)+(o) <= (n) && 1 <= (p) && (p) <= (r)-(l) && (o) < (p) && ((r)-(l)) % (p) == 0) == true &*& r+o < n;
    ens (if o+1 == p { (1 <= (n) && 0 <= (l) && (l) < (r+p) && 0 <= (0) && (r+p)+(0) <= (n) && 1 <= (p) && (p) <= (r+p)-(l) && (0) < (p) && ((r+p)-(l)) % (p) == 0) }
         else { (1 <= (n) && 0 <= (l) && (l) < (r) && 0 <= (o+1) && (r)+(o+1) <= (n) && 1 <= (p) && (p) <= (r)-(l) && (o+1) < (p) && ((r)-(l)) % (p) == 0) }) == true &*&
        (if o+1 == p { ((l)+(r+p)+(0)) }
         else { ((l)+(r)+(o+1)) }) == ((l)+(r)+(o))+1;
{
    if o+1 == p {
        div_rem_nonneg(r-l,p);
        div_rem_nonneg_unique(r+p-l,p,(r-l)/p+1,0);
    }
}
lem wm_larger_numeric(n: i32, l: i32, r: i32, o: i32, p: i32)
    req (1 <= (n) && 0 <= (l) && (l) < (r) && 0 <= (o) && (r)+(o) <= (n) && 1 <= (p) && (p) <= (r)-(l) && (o) < (p) && ((r)-(l)) % (p) == 0) == true &*& r+o < n;
    ens (1 <= (n) && 0 <= (r) && (r) < (r+1) && 0 <= (0) && (r+1)+(0) <= (n) && 1 <= (1) && (1) <= (r+1)-(r) && (0) < (1) && ((r+1)-(r)) % (1) == 0) == true &*&
        ((r)+(r+1)+(0))-((l)+(r)+(o)) == r-l+1-o &*&
        2 <= ((r)+(r+1)+(0))-((l)+(r)+(o));
{
    assert 1 <= r;
    assert r+1 <= n;
    assert (r+1)-r == 1;
    div_rem_nonneg_unique((r+1)-r,1,1,0);
    assert 1 % 1 == 0;
    assert ((r+1)-r) % 1 == 0;
}
lem wm_comparison_count_step(count: i32, old_phi: i32, new_phi: i32)
    req 0 <= count &*& count <= old_phi-1 &*& old_phi+1 <= new_phi;
    ens 0 <= count+1 &*& count+1 <= new_phi-1;
{}
lem wm_comparison_count_bound(n: i32, l: i32, r: i32, o: i32, p: i32, count: i32)
    req (1 <= (n) && 0 <= (l) && (l) < (r) && 0 <= (o) && (r)+(o) <= (n) && 1 <= (p) && (p) <= (r)-(l) && (o) < (p) && ((r)-(l)) % (p) == 0) == true &*& 0 <= count &*& count <= ((l)+(r)+(o))-1;
    ens count <= 2*n-2;
{
    wm_upper_bound(n,l,r,o,p);
}
lem wm_well_founded_step(n: i32, old_phi: i32, new_phi: i32)
    req 1 <= old_phi &*& old_phi+1 <= new_phi &*& new_phi <= 2*n-1;
    ens 0 <= 2*n-1-new_phi &*& 2*n-1-new_phi < 2*n-1-old_phi;
{}
@*/

// Pure finite-word state induction. Ghost lists and integers only.
/*@

fix wm_numeric(n: i32, l: i32, r: i32, o: i32, p: i32) -> bool {
    1 <= n && 0 <= l && l < r && 0 <= o && r+o <= n &&
    1 <= p && p <= r-l && o < p && (r-l) % p == 0
}

lem wm_numeric_intro(n: i32, l: i32, r: i32, o: i32, p: i32)
    req 1 <= n &*& 0 <= l &*& l < r &*& 0 <= o &*& r+o <= n &*&
        1 <= p &*& p <= r-l &*& o < p &*& (r-l) % p == 0;
    ens wm_numeric(n,l,r,o,p) == true;
{}

fix wm_invariant(word: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool) -> bool {
    wm_numeric(length(word),l,r,o,p) &&
    0 <= maximal && maximal < length(word) && l <= maximal &&
    ext_all_suffixes_le(word,drop(maximal,word),inverted) &&
    pw_periodic(take(p,drop(l,word)),take(r+o-l,drop(l,word)),0) &&
    pw_strict_suffixes(take(p,drop(l,word)),tail(take(p,drop(l,word))),inverted)
}

lem wm_drop_twice(word: list<u8>, first: i32, second: i32)
    req 0 <= first &*& 0 <= second &*& first+second <= length(word);
    ens drop(second,drop(first,word)) == drop(first+second,word);
{
    match word {
        nil => {}
        cons(x,xt) => {
            if first != 0 {
                ext_positive(first);
                wm_drop_twice(xt,first-1,second);
            }
        }
    }
}

lem wm_take_one_more(word: list<u8>, count: i32)
    req 0 <= count &*& count < length(word);
    ens take(count+1,word) == append(take(count,word),cons(nth(count,word),nil));
{
    match word {
        nil => {}
        cons(x,xt) => {
            if count != 0 {
                ext_positive(count);
                wm_take_one_more(xt,count-1);
            }
        }
    }
}

lem wm_observed_suffix(word: list<u8>, start: i32, end: i32, shift: i32)
    req 0 <= start &*& start <= end &*& end <= length(word) &*&
        0 <= shift &*& start+shift <= end;
    ens drop(start+shift,word) ==
        append(drop(shift,take(end-start,drop(start,word))),drop(end,word));
{
    length_drop(start,word);
    length_take(end-start,drop(start,word));
    append_take_drop_n(drop(start,word),end-start);
    ext_drop_append(take(end-start,drop(start,word)),drop(end-start,drop(start,word)),shift);
    wm_drop_twice(word,start,end-start);
    wm_drop_twice(word,start,shift);
}

lem wm_observation(word: list<u8>, l: i32, r: i32, o: i32, p: i32)
    req wm_numeric(length(word),l,r,o,p) == true;
    ens length(take(p,drop(l,word))) == p &*&
        length(take(r+o-l,drop(l,word))) == r+o-l &*&
        (r+o-l) % p == o &*&
        nth(o,take(p,drop(l,word))) == nth(l+o,word);
{
    length_drop(l,word);
    length_take(p,drop(l,word));
    length_take(r+o-l,drop(l,word));
    div_rem_nonneg(r-l,p);
    div_rem_nonneg_unique(r+o-l,p,(r-l)/p,o);
    nth_take(o,p,drop(l,word));
    pw_nth_drop(word,l,o);
}

lem wm_observation_append(word: list<u8>, l: i32, r: i32, o: i32, p: i32)
    req wm_numeric(length(word),l,r,o,p) == true &*& r+o < length(word);
    ens take(r+o+1-l,drop(l,word)) ==
        append(take(r+o-l,drop(l,word)),cons(nth(r+o,word),nil));
{
    length_drop(l,word);
    wm_take_one_more(drop(l,word),r+o-l);
    pw_nth_drop(word,l,r+o-l);
}

lem wm_singleton_representation(word: list<u8>, start: i32, inverted: bool)
    req 0 <= start &*& start < length(word);
    ens pw_periodic(take(1,drop(start,word)),take(1,drop(start,word)),0) == true &*&
        pw_strict_suffixes(take(1,drop(start,word)),tail(take(1,drop(start,word))),inverted) == true;
{
    length_drop(start,word);
    match drop(start,word) {
        nil => {}
        cons(x,xt) => {
            pw_self_root_periodic(cons(x,nil),cons(x,nil),0);
        }
    }
}

lem wm_initialize(word: list<u8>, inverted: bool)
    req word != nil;
    ens wm_invariant(word,0,1,0,1,ext_max_cut(word,inverted),inverted) == true;
{
    maximal_suffix_exists(word,inverted);
    wm_initial(length(word));
    wm_singleton_representation(word,0,inverted);
    wm_numeric_intro(length(word),0,1,0,1);
    assert wm_numeric(length(word),0,1,0,1) == true;
    assert 0 <= ext_max_cut(word,inverted);
    assert pw_periodic(take(1,word),take(1,word),0) == true;
    assert pw_strict_suffixes(take(1,word),tail(take(1,word)),inverted) == true;
    assert ext_all_suffixes_le(word,drop(ext_max_cut(word,inverted),word),inverted) == true;
}

lem wm_transition_smaller(word: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool)
    req wm_invariant(word,l,r,o,p,maximal,inverted) == true &*& r+o < length(word) &*&
        (if inverted { nth(r+o,word) > nth(l+o,word) }
                     else { nth(r+o,word) < nth(l+o,word) });
    ens wm_invariant(word,l,r+o+1,0,r+o+1-l,maximal,inverted) == true &*&
        l+(r+o+1) == l+r+o+1;
{
    wm_smaller_numeric(length(word),l,r,o,p);
    wm_observation(word,l,r,o,p);
    wm_observation_append(word,l,r,o,p);
    pw_smaller_append_case(take(p,drop(l,word)),take(r+o-l,drop(l,word)),nth(r+o,word),inverted);
}

lem wm_transition_equal(word: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool)
    req wm_invariant(word,l,r,o,p,maximal,inverted) == true &*& r+o < length(word) &*&
        nth(r+o,word) == nth(l+o,word);
    ens (if o+1 == p { wm_invariant(word,l,r+p,0,p,maximal,inverted) }
         else { wm_invariant(word,l,r,o+1,p,maximal,inverted) }) == true;
{
    wm_equal_numeric(length(word),l,r,o,p);
    wm_observation(word,l,r,o,p);
    wm_observation_append(word,l,r,o,p);
    pw_equal_append_case(take(p,drop(l,word)),take(r+o-l,drop(l,word)),nth(r+o,word),inverted);
}

lem wm_larger_excludes_full_maximum(word: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool)
    req wm_invariant(word,l,r,o,p,maximal,inverted) == true &*& r+o < length(word) &*&
        (if inverted { nth(r+o,word) < nth(l+o,word) }
                     else { nth(r+o,word) > nth(l+o,word) });
    ens r <= maximal;
{
    wm_observation(word,l,r,o,p);
    wm_observation_append(word,l,r,o,p);
    if maximal < r {
        let observed = take(r+o-l,drop(l,word));
        let extended = append(observed,cons(nth(r+o,word),nil));
        pw_greater_append_excludes_earlier(take(p,drop(l,word)),observed,nth(r+o,word),maximal-l,inverted);
        ext_strict_less_survives_append(drop(maximal-l,extended),drop(r-l,extended),drop(r+o+1,word),drop(r+o+1,word),inverted);
        wm_observed_suffix(word,l,r+o+1,maximal-l);
        wm_observed_suffix(word,l,r+o+1,r-l);
        ext_suffix_bound_at(word,drop(maximal,word),r,inverted);
    }
}

lem wm_transition_larger(word: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool)
    req wm_invariant(word,l,r,o,p,maximal,inverted) == true &*& r+o < length(word) &*&
        (if inverted { nth(r+o,word) < nth(l+o,word) }
                     else { nth(r+o,word) > nth(l+o,word) });
    ens wm_invariant(word,r,r+1,0,1,maximal,inverted) == true &*&
        l+r+o+2 <= r+(r+1);
{
    wm_larger_numeric(length(word),l,r,o,p);
    wm_larger_excludes_full_maximum(word,l,r,o,p,maximal,inverted);
    wm_singleton_representation(word,r,inverted);
}

lem wm_observed_least_period(word: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool)
    req wm_invariant(word,l,r,o,p,maximal,inverted) == true;
    ens ext_all_suffixes_le(take(r+o-l,drop(l,word)),take(r+o-l,drop(l,word)),inverted) == true &*&
        pw_least_period(take(r+o-l,drop(l,word)),p) == true;
{
    wm_observation(word,l,r,o,p);
    pw_represented_word_properties(take(p,drop(l,word)),take(r+o-l,drop(l,word)),inverted);
    pw_represented_least_period(take(p,drop(l,word)),take(r+o-l,drop(l,word)),inverted);
}

lem wm_normal_exit(word: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool)
    req wm_invariant(word,l,r,o,p,maximal,inverted) == true &*& r+o == length(word);
    ens l == maximal &*& ext_all_suffixes_le(word,drop(l,word),inverted) == true &*&
        pw_least_period(drop(l,word),p) == true;
{
    wm_observed_least_period(word,l,r,o,p,maximal,inverted);
    length_drop(l,word);
    take_length(drop(l,word));
    if l < maximal {
        length_drop(maximal,word);
        ext_suffix_bound_at(word,drop(maximal,word),l,inverted);
        ext_shorter_not_less_forces_strict_reverse(drop(l,word),drop(maximal,word),inverted);
        ext_strict_less_survives_append(drop(l,word),drop(maximal,word),nil,nil,inverted);
        wm_drop_twice(word,l,maximal-l);
        ext_suffix_bound_at(drop(l,word),drop(l,word),maximal-l,inverted);
    }
}

@*/

// Total ghost interpreter for the abstract finite-word machine.
// Fuel is a finite list used only as a structural termination witness.
/*@

inductive wm_answer = wm_answer(i32, i32, i32);

fix wm_answer_cut(result: wm_answer) -> i32 {
    match result { wm_answer(cut,period,comparisons) => cut }
}
fix wm_answer_period(result: wm_answer) -> i32 {
    match result { wm_answer(cut,period,comparisons) => period }
}
fix wm_answer_comparisons(result: wm_answer) -> i32 {
    match result { wm_answer(cut,period,comparisons) => comparisons }
}
fix wm_add_comparison(result: wm_answer) -> wm_answer {
    wm_answer(wm_answer_cut(result),wm_answer_period(result),wm_answer_comparisons(result)+1)
}

fix wm_run(fuel: list<u8>, word: list<u8>, l: i32, r: i32, o: i32, p: i32, inverted: bool) -> wm_answer {
    match fuel {
        nil => wm_answer(l,p,0),
        cons(token,remaining) =>
            if r+o == length(word) { wm_answer(l,p,0) }
            else {
                if nth(r+o,word) == nth(l+o,word) {
                    if o+1 == p {
                        wm_add_comparison(wm_run(remaining,word,l,r+p,0,p,inverted))
                    } else {
                        wm_add_comparison(wm_run(remaining,word,l,r,o+1,p,inverted))
                    }
                } else {
                    if (if inverted { nth(r+o,word) > nth(l+o,word) }
                        else { nth(r+o,word) < nth(l+o,word) }) {
                        wm_add_comparison(wm_run(remaining,word,l,r+o+1,0,r+o+1-l,inverted))
                    } else {
                        wm_add_comparison(wm_run(remaining,word,r,r+1,0,1,inverted))
                    }
                }
            }
    }
}

lem wm_run_correct(word: list<u8>, fuel: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool)
    req wm_invariant(word,l,r,o,p,maximal,inverted) == true &*&
        2*length(word)-1-(l+r+o) <= length(fuel);
    ens wm_answer_cut(wm_run(fuel,word,l,r,o,p,inverted)) == maximal &*&
        pw_least_period(drop(maximal,word),wm_answer_period(wm_run(fuel,word,l,r,o,p,inverted))) == true &*&
        0 <= wm_answer_comparisons(wm_run(fuel,word,l,r,o,p,inverted)) &*&
        wm_answer_comparisons(wm_run(fuel,word,l,r,o,p,inverted)) <= 2*length(word)-1-(l+r+o);
{
    match fuel {
        nil => {
            wm_upper_bound(length(word),l,r,o,p);
            assert r+o == length(word);
            wm_normal_exit(word,l,r,o,p,maximal,inverted);
        }
        cons(token,remaining) => {
            wm_upper_bound(length(word),l,r,o,p);
            if r+o == length(word) {
                wm_normal_exit(word,l,r,o,p,maximal,inverted);
            } else {
                if nth(r+o,word) == nth(l+o,word) {
                    wm_transition_equal(word,l,r,o,p,maximal,inverted);
                    wm_equal_numeric(length(word),l,r,o,p);
                    if o+1 == p {
                        wm_run_correct(word,remaining,l,r+p,0,p,maximal,inverted);
                    } else {
                        wm_run_correct(word,remaining,l,r,o+1,p,maximal,inverted);
                    }
                } else {
                    if (if inverted { nth(r+o,word) > nth(l+o,word) }
                        else { nth(r+o,word) < nth(l+o,word) }) {
                        wm_transition_smaller(word,l,r,o,p,maximal,inverted);
                        wm_run_correct(word,remaining,l,r+o+1,0,r+o+1-l,maximal,inverted);
                    } else {
                        wm_transition_larger(word,l,r,o,p,maximal,inverted);
                        wm_run_correct(word,remaining,r,r+1,0,1,maximal,inverted);
                    }
                }
            }
        }
    }
}

fix wm_compute(word: list<u8>, inverted: bool) -> wm_answer {
    wm_run(append(tail(word),tail(word)),word,0,1,0,1,inverted)
}

lem wm_complete_run(word: list<u8>, inverted: bool)
    req word != nil;
    ens 0 <= wm_answer_cut(wm_compute(word,inverted)) &*&
        wm_answer_cut(wm_compute(word,inverted)) < length(word) &*&
        wm_answer_cut(wm_compute(word,inverted)) == ext_max_cut(word,inverted) &*&
        ext_all_suffixes_le(word,drop(wm_answer_cut(wm_compute(word,inverted)),word),inverted) == true &*&
        pw_least_period(drop(wm_answer_cut(wm_compute(word,inverted)),word),wm_answer_period(wm_compute(word,inverted))) == true &*&
        0 <= wm_answer_comparisons(wm_compute(word,inverted)) &*&
        wm_answer_comparisons(wm_compute(word,inverted)) <= 2*length(word)-2;
{
    wm_initialize(word,inverted);
    match word {
        nil => {}
        cons(x,xt) => {
            length_append(xt,xt);
            wm_run_correct(word,append(xt,xt),0,1,0,1,ext_max_cut(word,inverted),inverted);
        }
    }
}

@*/

// Constructor bridge over arbitrary finite byte lists.
// This does not assume or prove native maximal_suffix correctness.
/*@

lem positive_constructor_index(index: i32)
    req 0 <= index &*& index != 0;
    ens 1 <= index;
{}

lem drop_twice_constructor(xs: list<u8>, first: i32, second: i32)
    req 0 <= first &*& 0 <= second &*& first + second <= length(xs);
    ens drop(second, drop(first, xs)) == drop(first + second, xs);
{
    match xs {
        nil => {}
        cons(x, rest) => {
            if first != 0 {
                positive_constructor_index(first);
                drop_twice_constructor(rest, first - 1, second);
            }
        }
    }
}

lem drop_within_take_constructor(xs: list<u8>, count: i32, skip: i32)
    req 0 <= skip &*& skip <= count &*& count <= length(xs);
    ens drop(skip, take(count, xs)) == take(count - skip, drop(skip, xs));
{
    match xs {
        nil => {}
        cons(x, rest) => {
            if skip != 0 {
                positive_constructor_index(skip);
                positive_constructor_index(count);
                drop_within_take_constructor(rest, count - 1, skip - 1);
            }
        }
    }
}

lem take_within_take_constructor(xs: list<u8>, count: i32, earlier: i32)
    req 0 <= earlier &*& earlier <= count &*& count <= length(xs);
    ens take(earlier, take(count, xs)) == take(earlier, xs);
{
    match xs {
        nil => {}
        cons(x, rest) => {
            if earlier != 0 {
                positive_constructor_index(earlier);
                positive_constructor_index(count);
                take_within_take_constructor(rest, count - 1, earlier - 1);
            }
        }
    }
}

lem constructor_suffix_period_plus_prefix_test(needle: list<u8>, critical: i32, period: i32)
    req 0 <= critical &*& 1 <= period &*& critical + period <= length(needle) &*&
        drop(period, drop(critical, needle)) == take(length(needle) - critical - period, drop(critical, needle)) &*&
        take(critical, needle) == take(critical, drop(period, needle));
    ens drop(period, needle) == take(length(needle) - period, needle);
{
    drop_twice_constructor(needle, critical, period);
    drop_twice_constructor(needle, period, critical);
    drop_within_take_constructor(needle, length(needle) - period, critical);
    take_within_take_constructor(needle, length(needle) - period, critical);
    append_take_drop_n(drop(period, needle), critical);
    append_take_drop_n(take(length(needle) - period, needle), critical);
}

@*/

// Unbounded word lemma: any lexicographically maximal suffix begins
// before every full period. Alphabet inversion does not affect the result.
// The native constructor still has to establish the maximal-suffix premise.
/*@

fix cut_lex_less(xs: list<u8>, ys: list<u8>, inverted: bool) -> bool {
    match xs {
        nil => ys != nil,
        cons(x, xt) => match ys {
            nil => false,
            cons(y, yt) => if x == y { cut_lex_less(xt, yt, inverted) }
                          else { if inverted { x > y } else { x < y } }
        }
    }
}

fix cut_all_suffixes_le(xs: list<u8>, candidate: list<u8>, inverted: bool) -> bool {
    match xs {
        nil => true,
        cons(x, xt) => !cut_lex_less(candidate, xs, inverted) &&
                       cut_all_suffixes_le(xt, candidate, inverted)
    }
}

lem cut_proper_prefix_is_less(xs: list<u8>, count: i32, inverted: bool)
    req 0 <= count &*& count < length(xs);
    ens cut_lex_less(take(count, xs), xs, inverted) == true;
{
    match xs {
        nil => {}
        cons(x, xt) => {
            if count != 0 {
                positive_constructor_index(count);
                cut_proper_prefix_is_less(xt, count - 1, inverted);
            }
        }
    }
}

lem cut_suffix_bound_at(xs: list<u8>, candidate: list<u8>, index: i32, inverted: bool)
    req cut_all_suffixes_le(xs, candidate, inverted) == true &*&
        0 <= index &*& index < length(xs);
    ens cut_lex_less(candidate, drop(index, xs), inverted) == false;
{
    match xs {
        nil => {}
        cons(x, xt) => {
            if index != 0 {
                positive_constructor_index(index);
                cut_suffix_bound_at(xt, candidate, index - 1, inverted);
            }
        }
    }
}

lem maximal_suffix_cut_before_full_period(needle: list<u8>, cut: i32, period: i32, inverted: bool)
    req 0 <= cut &*& cut < length(needle) &*&
        1 <= period &*& period <= length(needle) &*&
        drop(period, needle) == take(length(needle) - period, needle) &*&
        cut_all_suffixes_le(needle, drop(cut, needle), inverted) == true;
    ens cut < period;
{
    if period <= cut {
        drop_twice_constructor(needle, period, cut - period);
        drop_within_take_constructor(needle, length(needle) - period, cut - period);
        assert drop(cut, needle) == take(length(needle) - cut, drop(cut - period, needle));
        cut_proper_prefix_is_less(drop(cut - period, needle), length(needle) - cut, inverted);
        cut_suffix_bound_at(needle, drop(cut, needle), cut - period, inverted);
    }
}

lem intermediate_cut_below_period(candidate: i32, maximal_cut: i32, period: i32)
    req 0 <= candidate &*& candidate <= maximal_cut &*& maximal_cut < period;
    ens candidate < period;
{}

lem reverse_pair_cut_bound(length: i32, period: i32, left_a: i32, left_b: i32)
    req 0 <= left_a &*& 0 <= left_b &*& left_a < period &*& left_b < period &*&
        1 <= period &*& period <= length;
    ens 0 < length - (if left_a < left_b { left_b } else { left_a }) &*&
        length - (if left_a < left_b { left_b } else { left_a }) <= length &*&
        length - (length - (if left_a < left_b { left_b } else { left_a })) < period;
{}

lem cut_reverse_length(xs: list<u8>)
    req true;
    ens length(reverse(xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(x, xt) => { cut_reverse_length(xt); }
    }
}

lem cut_reverse_append(xs: list<u8>, ys: list<u8>)
    req true;
    ens reverse(append(xs, ys)) == append(reverse(ys), reverse(xs));
{
    match xs {
        nil => {}
        cons(x, xt) => {
            cut_reverse_append(xt, ys);
            append_assoc(reverse(ys), reverse(xt), cons(x, nil));
        }
    }
}

lem cut_take_first_append(xs: list<u8>, ys: list<u8>)
    req true;
    ens take(length(xs), append(xs, ys)) == xs;
{
    match xs {
        nil => {}
        cons(x, xt) => { cut_take_first_append(xt, ys); }
    }
}

lem cut_drop_first_append(xs: list<u8>, ys: list<u8>)
    req true;
    ens drop(length(xs), append(xs, ys)) == ys;
{
    match xs {
        nil => {}
        cons(x, xt) => { cut_drop_first_append(xt, ys); }
    }
}

lem cut_reverse_split(xs: list<u8>, cut: i32)
    req 0 <= cut &*& cut <= length(xs);
    ens reverse(drop(cut, xs)) == take(length(xs) - cut, reverse(xs)) &*&
        reverse(take(cut, xs)) == drop(length(xs) - cut, reverse(xs));
{
    append_take_drop_n(xs, cut);
    cut_reverse_append(take(cut, xs), drop(cut, xs));
    cut_reverse_length(drop(cut, xs));
    cut_take_first_append(reverse(drop(cut, xs)), reverse(take(cut, xs)));
    cut_drop_first_append(reverse(drop(cut, xs)), reverse(take(cut, xs)));
}

lem full_period_survives_reversal(needle: list<u8>, period: i32)
    req 1 <= period &*& period <= length(needle) &*&
        drop(period, needle) == take(length(needle) - period, needle);
    ens length(reverse(needle)) == length(needle) &*&
        drop(period, reverse(needle)) == take(length(reverse(needle)) - period, reverse(needle));
{
    cut_reverse_length(needle);
    cut_reverse_split(needle, period);
    cut_reverse_split(needle, length(needle) - period);
}

@*/

// Pure adapters from the established word-state invariant to known full periods.
/*@

lem wm_order_definitions_agree(xs: list<u8>, ys: list<u8>, inverted: bool)
    req true;
    ens ext_lex_less(xs,ys,inverted) == cut_lex_less(xs,ys,inverted);
{
    match xs {
        nil => {}
        cons(x,xt) => {
            match ys {
                nil => {}
                cons(y,yt) => {
                    if x == y { wm_order_definitions_agree(xt,yt,inverted); }
                }
            }
        }
    }
}

lem wm_maximality_definitions_agree(word: list<u8>, candidate: list<u8>, inverted: bool)
    req true;
    ens ext_all_suffixes_le(word,candidate,inverted) == cut_all_suffixes_le(word,candidate,inverted);
{
    match word {
        nil => {}
        cons(x,xt) => {
            wm_order_definitions_agree(candidate,word,inverted);
            wm_maximality_definitions_agree(xt,candidate,inverted);
        }
    }
}

lem wm_period_restricts_to_segment(word: list<u8>, start: i32, count: i32, period: i32)
    req pw_is_period(word,period) == true &*& 0 <= start &*&
        period <= count &*& start+count <= length(word);
    ens pw_is_period(take(count,drop(start,word)),period) == true;
{
    length_drop(start,word);
    length_take(count,drop(start,word));
    wm_drop_twice(word,start,period);
    wm_drop_twice(word,period,start);
    drop_within_take_constructor(word,length(word)-period,start);
    drop_within_take_constructor(drop(start,word),count,period);
    take_within_take_constructor(drop(start,word),length(word)-period-start,count-period);
    take_within_take_constructor(drop(start,word),count,count-period);
}

lem wm_observed_period_at_most_full_period(word: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool, period: i32)
    req wm_invariant(word,l,r,o,p,maximal,inverted) == true &*& pw_is_period(word,period) == true;
    ens p <= period;
{
    wm_observation(word,l,r,o,p);
    wm_observed_least_period(word,l,r,o,p,maximal,inverted);
    if period < p {
        let observed = take(r+o-l,drop(l,word));
        wm_period_restricts_to_segment(word,l,r+o-l,period);
        length_take(p,observed);
        length_drop(1,take(p,observed));
        pw_no_periods_at(observed,drop(1,take(p,observed)),1,period-1);
    }
}

lem wm_intermediate_period_bound(word: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool, period: i32)
    req wm_invariant(word,l,r,o,p,maximal,inverted) == true &*& pw_is_period(word,period) == true;
    ens l < period &*& p <= period;
{
    wm_maximality_definitions_agree(word,drop(maximal,word),inverted);
    maximal_suffix_cut_before_full_period(word,maximal,period,inverted);
    wm_observed_period_at_most_full_period(word,l,r,o,p,maximal,inverted,period);
}

lem wm_reversed_intermediate_period_bound(original: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool, period: i32)
    req wm_invariant(reverse(original),l,r,o,p,maximal,inverted) == true &*& pw_is_period(original,period) == true;
    ens l < period &*& p <= period;
{
    full_period_survives_reversal(original,period);
    wm_intermediate_period_bound(reverse(original),l,r,o,p,maximal,inverted,period);
}

lem wm_early_stop_equal_known_period(word: list<u8>, l: i32, r: i32, o: i32, p: i32, maximal: i32, inverted: bool, period: i32)
    req wm_invariant(word,l,r,o,p,maximal,inverted) == true &*&
        pw_is_period(word,period) == true &*& period <= p;
    ens p == period &*& l < period &*&
        pw_least_period(take(r+o-l,drop(l,word)),period) == true;
{
    wm_intermediate_period_bound(word,l,r,o,p,maximal,inverted,period);
    wm_observed_least_period(word,l,r,o,p,maximal,inverted);
}

@*/

// Pattern

/// A string pattern.
///
/// A `Pattern` expresses that the implementing type
/// can be used as a string pattern for searching in a [`&str`][str].
///
/// For example, both `'a'` and `"aa"` are patterns that
/// would match at index `1` in the string `"baaaab"`.
///
/// The trait itself acts as a builder for an associated
/// [`Searcher`] type, which does the actual work of finding
/// occurrences of the pattern in a string.
///
/// Depending on the type of the pattern, the behavior of methods like
/// [`str::find`] and [`str::contains`] can change. The table below describes
/// some of those behaviors.
///
/// | Pattern type             | Match condition                           |
/// |--------------------------|-------------------------------------------|
/// | `&str`                   | is substring                              |
/// | `char`                   | is contained in string                    |
/// | `&[char]`                | any char in slice is contained in string  |
/// | `F: FnMut(char) -> bool` | `F` returns `true` for a char in string   |
/// | `&&str`                  | is substring                              |
/// | `&String`                | is substring                              |
///
/// # Safety
///
/// Implementers must uphold the guarantees documented on `into_searcher`.
///
/// # Examples
///
/// ```
/// // &str
/// assert_eq!("abaaa".find("ba"), Some(1));
/// assert_eq!("abaaa".find("bac"), None);
///
/// // char
/// assert_eq!("abaaa".find('a'), Some(0));
/// assert_eq!("abaaa".find('b'), Some(1));
/// assert_eq!("abaaa".find('c'), None);
///
/// // &[char; N]
/// assert_eq!("ab".find(&['b', 'a']), Some(0));
/// assert_eq!("abaaa".find(&['a', 'z']), Some(0));
/// assert_eq!("abaaa".find(&['c', 'd']), None);
///
/// // &[char]
/// assert_eq!("ab".find(&['b', 'a'][..]), Some(0));
/// assert_eq!("abaaa".find(&['a', 'z'][..]), Some(0));
/// assert_eq!("abaaa".find(&['c', 'd'][..]), None);
///
/// // FnMut(char) -> bool
/// assert_eq!("abcdef_z".find(|ch| ch > 'd' && ch < 'y'), Some(4));
/// assert_eq!("abcddd_z".find(|ch| ch > 'd' && ch < 'y'), None);
/// ```
pub unsafe trait Pattern: Sized {
    /// Associated searcher for this pattern
    type Searcher<'a>: Searcher<'a>;

    /// Constructs the associated searcher from
    /// `self` and the `haystack` to search in.
    ///
    /// # Guarantees
    ///
    /// - The returned searcher must search the provided `haystack`.
    ///   In particular, [`Searcher::haystack()`] must return the
    ///   same string slice passed to this method.
    fn into_searcher(self, haystack: &str) -> Self::Searcher<'_>;

    /// Checks whether the pattern matches anywhere in the haystack
    #[inline]
    fn is_contained_in(self, haystack: &str) -> bool {
        self.into_searcher(haystack).next_match().is_some()
    }

    /// Checks whether the pattern matches at the front of the haystack
    #[inline]
    fn is_prefix_of(self, haystack: &str) -> bool {
        matches!(self.into_searcher(haystack).next(), SearchStep::Match(0, _))
    }

    /// Checks whether the pattern matches at the back of the haystack
    #[inline]
    fn is_suffix_of<'a>(self, haystack: &'a str) -> bool
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        matches!(self.into_searcher(haystack).next_back(), SearchStep::Match(_, j) if haystack.len() == j)
    }

    /// Removes the pattern from the front of haystack, if it matches.
    #[inline]
    fn strip_prefix_of(self, haystack: &str) -> Option<&str> {
        if let SearchStep::Match(start, len) = self.into_searcher(haystack).next() {
            debug_assert_eq!(
                start, 0,
                "The first search step from Searcher \
                 must include the first character"
            );
            // SAFETY: `Searcher` is known to return valid indices.
            unsafe { Some(haystack.get_unchecked(len..)) }
        } else {
            None
        }
    }

    /// Removes the pattern from the back of haystack, if it matches.
    #[inline]
    fn strip_suffix_of<'a>(self, haystack: &'a str) -> Option<&'a str>
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        if let SearchStep::Match(start, end) = self.into_searcher(haystack).next_back() {
            debug_assert_eq!(
                end,
                haystack.len(),
                "The first search step from ReverseSearcher \
                 must include the last character"
            );
            // SAFETY: `Searcher` is known to return valid indices.
            unsafe { Some(haystack.get_unchecked(..start)) }
        } else {
            None
        }
    }

    /// Returns the pattern as UTF-8 if possible.
    fn as_utf8_pattern(&self) -> Option<Utf8Pattern<'_>> {
        None
    }
}
/// Result of calling [`Pattern::as_utf8_pattern()`].
/// Can be used for inspecting the contents of a [`Pattern`] in cases
/// where the underlying representation can be represented as UTF-8.
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum Utf8Pattern<'a> {
    /// Type returned by String and str types.
    /// This stores `str` rather than bytes so callers cannot describe
    /// non-UTF-8 string patterns through this API.
    StringPattern(&'a str),
    /// Type returned by char types.
    CharPattern(char),
}

// Searcher

/// Result of calling [`Searcher::next()`] or [`ReverseSearcher::next_back()`].
#[derive(Copy, Clone, Eq, PartialEq, Debug)]
pub enum SearchStep {
    /// Expresses that a match of the pattern has been found at
    /// `haystack[a..b]`.
    Match(usize, usize),
    /// Expresses that `haystack[a..b]` has been rejected as a possible match
    /// of the pattern.
    ///
    /// Note that there might be more than one `Reject` between two `Match`es,
    /// there is no requirement for them to be combined into one.
    Reject(usize, usize),
    /// Expresses that every byte of the haystack has been visited, ending
    /// the iteration.
    Done,
}

/// A searcher for a string pattern.
///
/// This trait provides methods for searching for non-overlapping
/// matches of a pattern starting from the front (left) of a string.
///
/// It will be implemented by associated `Searcher`
/// types of the [`Pattern`] trait.
///
/// # Safety
///
/// Implementers must ensure that all trait functions abide by the
/// guarantees documented in the `# Guarantees` sections. The provided
/// methods automatically satisfy their guarantees.
pub unsafe trait Searcher<'a> {
    /// Getter for the underlying string to be searched in
    ///
    /// # Guarantees
    ///
    /// Will always return the same [`&str`][str].
    fn haystack(&self) -> &'a str;

    /// Performs the next search step starting from the front.
    ///
    /// - Returns [`Match(a, b)`][SearchStep::Match] if `haystack[a..b]` matches
    ///   the pattern.
    /// - Returns [`Reject(a, b)`][SearchStep::Reject] if `haystack[a..b]` can
    ///   not match the pattern, even partially.
    /// - Returns [`Done`][SearchStep::Done] if every byte of the haystack has
    ///   been visited.
    ///
    /// # Guarantees
    ///
    /// - The stream of [`Match`][SearchStep::Match] and
    ///  [`Reject`][SearchStep::Reject] values up to a [`Done`][SearchStep::Done]
    ///  will contain index ranges that are adjacent, non-overlapping,
    ///  covering the whole haystack, and lying on utf8 boundaries. This enables
    ///  consumers of this trait to slice the haystack without additional runtime checks.
    ///
    /// A [`Match`][SearchStep::Match] result needs to contain the whole matched
    /// pattern, however [`Reject`][SearchStep::Reject] results may be split up
    /// into arbitrary many adjacent fragments. Both ranges may have zero length.
    ///
    /// As an example, the pattern `"aaa"` and the haystack `"cbaaaaab"`
    /// might produce the stream
    /// `[Reject(0, 1), Reject(1, 2), Match(2, 5), Reject(5, 8)]`
    fn next(&mut self) -> SearchStep;
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <str::pattern::SearchStep>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*& step_ok(result, hb) == true;
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t,s1);

    /// Finds the next [`Match`][SearchStep::Match] result. See [`next()`][Searcher::next].
    ///
    /// # Guarantees
    ///
    /// - Every returned `Some((a, b))` must satisfy `a <= b <= self.haystack().len()`,
    ///   and both endpoints must lie on UTF-8 character boundaries.
    /// - Matched ranges must be returned in forward order, without revisiting
    ///   previously consumed portions of the haystack.
    ///
    /// Unlike [`next()`][Searcher::next], there is no guarantee that the returned ranges
    /// of this and [`next_reject`][Searcher::next_reject] will not overlap. This will return
    /// `(start_match, end_match)`, where start_match is the index of where
    /// the match begins, and end_match is the index after the end of the match.
    #[inline]
    fn next_match(&mut self) -> Option<(usize, usize)>
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t,s1);
    {
        //@ close SearchStep_own(t, SearchStep::Done);
        loop {
            //@ inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0);
            //@ leak SearchStep_own(t, prev);
            match self.next() {
                SearchStep::Match(a, b) => return Some((a, b))/*@ { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*@ { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
                _ => continue,
            }
        }
    }

    /// Finds the next [`Reject`][SearchStep::Reject] result. See [`next()`][Searcher::next]
    /// and [`next_match()`][Searcher::next_match].
    ///
    /// # Guarantees
    ///
    /// - Every returned `Some((a, b))` must satisfy `a <= b <= self.haystack().len()`,
    ///   and both endpoints must lie on UTF-8 character boundaries.
    /// - Matched ranges must be returned in forward order, without revisiting
    ///   previously consumed portions of the haystack.
    ///
    /// Unlike [`next()`][Searcher::next], there is no guarantee that the returned ranges
    /// of this and [`next_match`][Searcher::next_match] will overlap.
    #[inline]
    fn next_reject(&mut self) -> Option<(usize, usize)>
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t,s1);
    {
        //@ close SearchStep_own(t, SearchStep::Done);
        loop {
            //@ inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0);
            //@ leak SearchStep_own(t, prev);
            match self.next() {
                SearchStep::Reject(a, b) => return Some((a, b))/*@ { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*@ { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
                _ => continue,
            }
        }
    }
}

/// A reverse searcher for a string pattern.
///
/// This trait provides methods for searching for non-overlapping
/// matches of a pattern starting from the back (right) of a string.
///
/// It will be implemented by associated [`Searcher`]
/// types of the [`Pattern`] trait if the pattern supports searching
/// for it from the back.
///
/// The index ranges returned by this trait are not required
/// to exactly match those of the forward search in reverse.
///
/// # Safety
///
/// Implementers must ensure that all trait functions abide by the
/// guarantees documented in the `# Guarantees` sections. The provided
/// methods automatically satisfy their guarantees.
pub unsafe trait ReverseSearcher<'a>: Searcher<'a> {
    /// Performs the next search step starting from the back.
    ///
    /// - Returns [`Match(a, b)`][SearchStep::Match] if `haystack[a..b]`
    ///   matches the pattern.
    /// - Returns [`Reject(a, b)`][SearchStep::Reject] if `haystack[a..b]`
    ///   can not match the pattern, even partially.
    /// - Returns [`Done`][SearchStep::Done] if every byte of the haystack
    ///   has been visited
    ///
    /// # Guarantees
    ///
    /// - The stream of [`Match`][SearchStep::Match] and
    ///   [`Reject`][SearchStep::Reject] values up to a [`Done`][SearchStep::Done]
    ///   will contain index ranges that are adjacent, non-overlapping,
    ///   covering the whole haystack, and lying on utf8 boundaries.
    ///
    /// A [`Match`][SearchStep::Match] result needs to contain the whole matched
    /// pattern, however [`Reject`][SearchStep::Reject] results may be split up
    /// into arbitrary many adjacent fragments. Both ranges may have zero length.
    ///
    /// As an example, the pattern `"aaa"` and the haystack `"cbaaaaab"`
    /// might produce the stream
    /// `[Reject(7, 8), Match(4, 7), Reject(1, 4), Reject(0, 1)]`.
    fn next_back(&mut self) -> SearchStep;
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <str::pattern::SearchStep>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*& step_ok(result, hb) == true;
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t,s1);

    /// Finds the next [`Match`][SearchStep::Match] result. See [`next_back()`][ReverseSearcher::next_back].
    ///
    /// # Guarantees
    ///
    /// - Every returned `Some((a, b))` must satisfy `a <= b <= self.haystack().len()`,
    ///   and both endpoints must lie on UTF-8 character boundaries.
    /// - Matched ranges must be returned in forward order, without revisiting
    ///   previously consumed portions of the haystack.
    #[inline]
    fn next_match_back(&mut self) -> Option<(usize, usize)>
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t,s1);
    {
        //@ close SearchStep_own(t, SearchStep::Done);
        loop {
            //@ inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0);
            //@ leak SearchStep_own(t, prev);
            match self.next_back() {
                SearchStep::Match(a, b) => return Some((a, b))/*@ { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*@ { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
                _ => continue,
            }
        }
    }

    /// Finds the next [`Reject`][SearchStep::Reject] result. See [`next_back()`][ReverseSearcher::next_back].
    ///
    /// # Guarantees
    ///
    /// - Every returned `Some((a, b))` must satisfy `a <= b <= self.haystack().len()`,
    ///   and both endpoints must lie on UTF-8 character boundaries.
    /// - Matched ranges must be returned in forward order, without revisiting
    ///   previously consumed portions of the haystack.
    #[inline]
    fn next_reject_back(&mut self) -> Option<(usize, usize)>
    //@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*& <Self>.own(t, s0);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t, s1) &*& <std::option::Option<(usize, usize)>>.own(t, result) &*&
        (<Self>.hay)(s1) == (<Self>.hay)(s0) &*& [_](<Self>.hay)(s0)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <Self>.own(t,s1);
    {
        //@ close SearchStep_own(t, SearchStep::Done);
        loop {
            //@ inv thread_token(t) &*& [qa]lifetime_token('a) &*& *self |-> ?s &*& <Self>.own(t, s) &*& SearchStep_own(t, ?prev) &*& (<Self>.hay)(s) == (<Self>.hay)(s0);
            //@ leak SearchStep_own(t, prev);
            match self.next_back() {
                SearchStep::Reject(a, b) => return Some((a, b))/*@ { leak SearchStep_own(t, _); close_tuple_2_usize_own(t, std_tuple_2_::<usize, usize> { 0: a, 1: b }); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                SearchStep::Done => return None/*@ { leak SearchStep_own(t, _); close <std::option::Option<(usize, usize)>>.own(t, std::option::Option::None); } @*/,
                _ => continue,
            }
        }
    }
}

/// A marker trait to express that a [`ReverseSearcher`]
/// can be used for a [`DoubleEndedIterator`] implementation.
///
/// For this, the impl of [`Searcher`] and [`ReverseSearcher`] need
/// to follow these conditions:
///
/// - All results of `next()` need to be identical
///   to the results of `next_back()` in reverse order.
/// - `next()` and `next_back()` need to behave as
///   the two ends of a range of values, that is they
///   can not "walk past each other".
///
/// # Examples
///
/// `char::Searcher` is a `DoubleEndedSearcher` because searching for a
/// [`char`] only requires looking at one at a time, which behaves the same
/// from both ends.
///
/// `(&str)::Searcher` is not a `DoubleEndedSearcher` because
/// the pattern `"aa"` in the haystack `"aaa"` matches as either
/// `"[aa]a"` or `"a[aa]"`, depending on which side it is searched.
pub trait DoubleEndedSearcher<'a>: ReverseSearcher<'a> {}

/////////////////////////////////////////////////////////////////////////////
// Impl for char
/////////////////////////////////////////////////////////////////////////////

/// Associated type for `<char as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
pub struct CharSearcher<'a> {
    haystack: &'a str,
    // safety invariant: `finger`/`finger_back` must be a valid utf8 byte index of `haystack`
    // This invariant can be broken *within* next_match and next_match_back, however
    // they must exit with fingers on valid code point boundaries.
    /// `finger` is the current byte index of the forward search.
    /// Imagine that it exists before the byte at its index, i.e.
    /// `haystack[finger]` is the first byte of the slice we must inspect during
    /// forward searching
    finger: usize,
    /// `finger_back` is the current byte index of the reverse search.
    /// Imagine that it exists after the byte at its index, i.e.
    /// haystack[finger_back - 1] is the last byte of the slice we must inspect during
    /// forward searching (and thus the first byte to be inspected when calling next_back()).
    finger_back: usize,
    /// The character being searched for
    needle: char,

    // safety invariant: `utf8_size` must be less than 5
    /// The number of bytes `needle` takes up when encoded in utf8.
    utf8_size: u8,
    /// A utf8 encoded copy of the `needle`
    utf8_encoded: [u8; 4],
}

impl CharSearcher<'_> {
    fn utf8_size(&self) -> usize {
        self.utf8_size.into()
    }
}

unsafe impl<'a> Searcher<'a> for CharSearcher<'a> {
    #[inline]
    fn haystack(&self) -> &'a str {
        self.haystack
    }
    #[inline]
    fn next(&mut self) -> SearchStep {
        let old_finger = self.finger;
        // SAFETY: 1-4 guarantee safety of `get_unchecked`
        // 1. `self.finger` and `self.finger_back` are kept on unicode boundaries
        //    (this is invariant)
        // 2. `self.finger >= 0` since it starts at 0 and only increases
        // 3. `self.finger < self.finger_back` because otherwise the char `iter`
        //    would return `SearchStep::Done`
        // 4. `self.finger` comes before the end of the haystack because `self.finger_back`
        //    starts at the end and only decreases
        let slice = unsafe { self.haystack.get_unchecked(old_finger..self.finger_back) };
        let mut iter = slice.chars();
        let old_len = iter.as_str().len();
        if let Some(ch) = iter.next() {
            // add byte offset of current character
            // without re-encoding as utf-8
            self.finger += old_len - iter.as_str().len();
            if ch == self.needle {
                SearchStep::Match(old_finger, self.finger)
            } else {
                SearchStep::Reject(old_finger, self.finger)
            }
        } else {
            SearchStep::Done
        }
    }
    #[inline]
    fn next_match(&mut self) -> Option<(usize, usize)> {
        loop {
            // get the haystack after the last character found
            let bytes = self.haystack.as_bytes().get(self.finger..self.finger_back)?;
            // the last byte of the utf8 encoded needle
            // SAFETY: we have an invariant that `utf8_size < 5`
            let last_byte = unsafe { *self.utf8_encoded.get_unchecked(self.utf8_size() - 1) };
            if let Some(index) = memchr::memchr(last_byte, bytes) {
                // The new finger is the index of the byte we found,
                // plus one, since we memchr'd for the last byte of the character.
                //
                // Note that this doesn't always give us a finger on a UTF8 boundary.
                // If we *didn't* find our character
                // we may have indexed to the non-last byte of a 3-byte or 4-byte character.
                // We can't just skip to the next valid starting byte because a character like
                // ꁁ (U+A041 YI SYLLABLE PA), utf-8 `EA 81 81` will have us always find
                // the second byte when searching for the third.
                //
                // However, this is totally okay. While we have the invariant that
                // self.finger is on a UTF8 boundary, this invariant is not relied upon
                // within this method (it is relied upon in CharSearcher::next()).
                //
                // We only exit this method when we reach the end of the string, or if we
                // find something. When we find something the `finger` will be set
                // to a UTF8 boundary.
                self.finger += index + 1;
                if self.finger >= self.utf8_size() {
                    let found_char = self.finger - self.utf8_size();
                    if let Some(slice) = self.haystack.as_bytes().get(found_char..self.finger) {
                        if slice == &self.utf8_encoded[0..self.utf8_size()] {
                            return Some((found_char, self.finger));
                        }
                    }
                }
            } else {
                // found nothing, exit
                self.finger = self.finger_back;
                return None;
            }
        }
    }

    // let next_reject use the default implementation from the Searcher trait
}

unsafe impl<'a> ReverseSearcher<'a> for CharSearcher<'a> {
    #[inline]
    fn next_back(&mut self) -> SearchStep {
        let old_finger = self.finger_back;
        // SAFETY: see the comment for next() above
        let slice = unsafe { self.haystack.get_unchecked(self.finger..old_finger) };
        let mut iter = slice.chars();
        let old_len = iter.as_str().len();
        if let Some(ch) = iter.next_back() {
            // subtract byte offset of current character
            // without re-encoding as utf-8
            self.finger_back -= old_len - iter.as_str().len();
            if ch == self.needle {
                SearchStep::Match(self.finger_back, old_finger)
            } else {
                SearchStep::Reject(self.finger_back, old_finger)
            }
        } else {
            SearchStep::Done
        }
    }
    #[inline]
    fn next_match_back(&mut self) -> Option<(usize, usize)> {
        let haystack = self.haystack.as_bytes();
        loop {
            // get the haystack up to but not including the last character searched
            let bytes = haystack.get(self.finger..self.finger_back)?;
            // the last byte of the utf8 encoded needle
            // SAFETY: we have an invariant that `utf8_size < 5`
            let last_byte = unsafe { *self.utf8_encoded.get_unchecked(self.utf8_size() - 1) };
            if let Some(index) = memchr::memrchr(last_byte, bytes) {
                // we searched a slice that was offset by self.finger,
                // add self.finger to recoup the original index
                let index = self.finger + index;
                // memrchr will return the index of the byte we wish to
                // find. In case of an ASCII character, this is indeed
                // were we wish our new finger to be ("after" the found
                // char in the paradigm of reverse iteration). For
                // multibyte chars we need to skip down by the number of more
                // bytes they have than ASCII
                let shift = self.utf8_size() - 1;
                if index >= shift {
                    let found_char = index - shift;
                    if let Some(slice) = haystack.get(found_char..(found_char + self.utf8_size())) {
                        if slice == &self.utf8_encoded[0..self.utf8_size()] {
                            // move finger to before the character found (i.e., at its start index)
                            self.finger_back = found_char;
                            return Some((self.finger_back, self.finger_back + self.utf8_size()));
                        }
                    }
                }
                // We can't use finger_back = index - size + 1 here. If we found the last char
                // of a different-sized character (or the middle byte of a different character)
                // we need to bump the finger_back down to `index`. This similarly makes
                // `finger_back` have the potential to no longer be on a boundary,
                // but this is OK since we only exit this function on a boundary
                // or when the haystack has been searched completely.
                //
                // Unlike next_match this does not
                // have the problem of repeated bytes in utf-8 because
                // we're searching for the last byte, and we can only have
                // found the last byte when searching in reverse.
                self.finger_back = index;
            } else {
                self.finger_back = self.finger;
                // found nothing, exit
                return None;
            }
        }
    }

    // let next_reject_back use the default implementation from the Searcher trait
}

impl<'a> DoubleEndedSearcher<'a> for CharSearcher<'a> {}

/// Searches for chars that are equal to a given [`char`].
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find('o'), Some(4));
/// ```
unsafe impl Pattern for char {
    type Searcher<'a> = CharSearcher<'a>;

    #[inline]
    fn into_searcher<'a>(self, haystack: &'a str) -> Self::Searcher<'a> {
        let mut utf8_encoded = [0; char::MAX_LEN_UTF8];
        let utf8_size = self
            .encode_utf8(&mut utf8_encoded)
            .len()
            .try_into()
            .expect("char len should be less than 255");

        CharSearcher {
            haystack,
            finger: 0,
            finger_back: haystack.len(),
            needle: self,
            utf8_size,
            utf8_encoded,
        }
    }

    #[inline]
    fn is_contained_in(self, haystack: &str) -> bool {
        if (self as u32) < 128 {
            haystack.as_bytes().contains(&(self as u8))
        } else {
            let mut buffer = [0u8; 4];
            self.encode_utf8(&mut buffer).is_contained_in(haystack)
        }
    }

    #[inline]
    fn is_prefix_of(self, haystack: &str) -> bool {
        self.encode_utf8(&mut [0u8; 4]).is_prefix_of(haystack)
    }

    #[inline]
    fn strip_prefix_of(self, haystack: &str) -> Option<&str> {
        self.encode_utf8(&mut [0u8; 4]).strip_prefix_of(haystack)
    }

    #[inline]
    fn is_suffix_of<'a>(self, haystack: &'a str) -> bool
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        self.encode_utf8(&mut [0u8; 4]).is_suffix_of(haystack)
    }

    #[inline]
    fn strip_suffix_of<'a>(self, haystack: &'a str) -> Option<&'a str>
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        self.encode_utf8(&mut [0u8; 4]).strip_suffix_of(haystack)
    }

    #[inline]
    fn as_utf8_pattern(&self) -> Option<Utf8Pattern<'_>> {
        Some(Utf8Pattern::CharPattern(*self))
    }
}

/////////////////////////////////////////////////////////////////////////////
// Impl for a MultiCharEq wrapper
/////////////////////////////////////////////////////////////////////////////

#[doc(hidden)]
trait MultiCharEq {
    fn matches(&mut self, c: char) -> bool;
}

impl<F> MultiCharEq for F
where
    F: FnMut(char) -> bool,
{
    #[inline]
    fn matches(&mut self, c: char) -> bool {
        (*self)(c)
    }
}

impl<const N: usize> MultiCharEq for [char; N] {
    #[inline]
    fn matches(&mut self, c: char) -> bool {
        self.contains(&c)
    }
}

impl<const N: usize> MultiCharEq for &[char; N] {
    #[inline]
    fn matches(&mut self, c: char) -> bool {
        self.contains(&c)
    }
}

impl MultiCharEq for &[char] {
    #[inline]
    fn matches(&mut self, c: char) -> bool {
        self.contains(&c)
    }
}

struct MultiCharEqPattern<C: MultiCharEq>(C);

#[derive(Clone, Debug)]
struct MultiCharEqSearcher<'a, C: MultiCharEq> {
    char_eq: C,
    haystack: &'a str,
    char_indices: super::CharIndices<'a>,
}

unsafe impl<C: MultiCharEq> Pattern for MultiCharEqPattern<C> {
    type Searcher<'a> = MultiCharEqSearcher<'a, C>;

    #[inline]
    fn into_searcher(self, haystack: &str) -> MultiCharEqSearcher<'_, C> {
        MultiCharEqSearcher { haystack, char_eq: self.0, char_indices: haystack.char_indices() }
    }
}

unsafe impl<'a, C: MultiCharEq> Searcher<'a> for MultiCharEqSearcher<'a, C> {
    #[inline]
    fn haystack(&self) -> &'a str {
        self.haystack
    }

    #[inline]
    fn next(&mut self) -> SearchStep {
        let s = &mut self.char_indices;
        // Compare lengths of the internal byte slice iterator
        // to find length of current char
        let pre_len = s.as_str().len();
        if let Some((i, c)) = s.next() {
            let len = s.as_str().len();
            let char_len = pre_len - len;
            if self.char_eq.matches(c) {
                return SearchStep::Match(i, i + char_len);
            } else {
                return SearchStep::Reject(i, i + char_len);
            }
        }
        SearchStep::Done
    }
}

unsafe impl<'a, C: MultiCharEq> ReverseSearcher<'a> for MultiCharEqSearcher<'a, C> {
    #[inline]
    fn next_back(&mut self) -> SearchStep {
        let s = &mut self.char_indices;
        // Compare lengths of the internal byte slice iterator
        // to find length of current char
        let pre_len = s.as_str().len();
        if let Some((i, c)) = s.next_back() {
            let len = s.as_str().len();
            let char_len = pre_len - len;
            if self.char_eq.matches(c) {
                return SearchStep::Match(i, i + char_len);
            } else {
                return SearchStep::Reject(i, i + char_len);
            }
        }
        SearchStep::Done
    }
}

impl<'a, C: MultiCharEq> DoubleEndedSearcher<'a> for MultiCharEqSearcher<'a, C> {}

/////////////////////////////////////////////////////////////////////////////

macro_rules! pattern_methods {
    ($a:lifetime, $t:ty, $pmap:expr, $smap:expr) => {
        type Searcher<$a> = $t;

        #[inline]
        fn into_searcher<$a>(self, haystack: &$a str) -> $t {
            ($smap)(($pmap)(self).into_searcher(haystack))
        }

        #[inline]
        fn is_contained_in<$a>(self, haystack: &$a str) -> bool {
            ($pmap)(self).is_contained_in(haystack)
        }

        #[inline]
        fn is_prefix_of<$a>(self, haystack: &$a str) -> bool {
            ($pmap)(self).is_prefix_of(haystack)
        }

        #[inline]
        fn strip_prefix_of<$a>(self, haystack: &$a str) -> Option<&$a str> {
            ($pmap)(self).strip_prefix_of(haystack)
        }

        #[inline]
        fn is_suffix_of<$a>(self, haystack: &$a str) -> bool
        where
            $t: ReverseSearcher<$a>,
        {
            ($pmap)(self).is_suffix_of(haystack)
        }

        #[inline]
        fn strip_suffix_of<$a>(self, haystack: &$a str) -> Option<&$a str>
        where
            $t: ReverseSearcher<$a>,
        {
            ($pmap)(self).strip_suffix_of(haystack)
        }
    };
}

macro_rules! searcher_methods {
    (forward) => {
        #[inline]
        fn haystack(&self) -> &'a str {
            self.0.haystack()
        }
        #[inline]
        fn next(&mut self) -> SearchStep {
            self.0.next()
        }
        #[inline]
        fn next_match(&mut self) -> Option<(usize, usize)> {
            self.0.next_match()
        }
        #[inline]
        fn next_reject(&mut self) -> Option<(usize, usize)> {
            self.0.next_reject()
        }
    };
    (reverse) => {
        #[inline]
        fn next_back(&mut self) -> SearchStep {
            self.0.next_back()
        }
        #[inline]
        fn next_match_back(&mut self) -> Option<(usize, usize)> {
            self.0.next_match_back()
        }
        #[inline]
        fn next_reject_back(&mut self) -> Option<(usize, usize)> {
            self.0.next_reject_back()
        }
    };
}

/// Associated type for `<[char; N] as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
pub struct CharArraySearcher<'a, const N: usize>(
    <MultiCharEqPattern<[char; N]> as Pattern>::Searcher<'a>,
);

/// Associated type for `<&[char; N] as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
pub struct CharArrayRefSearcher<'a, 'b, const N: usize>(
    <MultiCharEqPattern<&'b [char; N]> as Pattern>::Searcher<'a>,
);

/// Searches for chars that are equal to any of the [`char`]s in the array.
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find(['o', 'l']), Some(2));
/// assert_eq!("Hello world".find(['h', 'w']), Some(6));
/// ```
unsafe impl<const N: usize> Pattern for [char; N] {
    pattern_methods!('a, CharArraySearcher<'a, N>, MultiCharEqPattern, CharArraySearcher);
}

unsafe impl<'a, const N: usize> Searcher<'a> for CharArraySearcher<'a, N> {
    searcher_methods!(forward);
}

unsafe impl<'a, const N: usize> ReverseSearcher<'a> for CharArraySearcher<'a, N> {
    searcher_methods!(reverse);
}

impl<'a, const N: usize> DoubleEndedSearcher<'a> for CharArraySearcher<'a, N> {}

/// Searches for chars that are equal to any of the [`char`]s in the array.
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find(&['o', 'l']), Some(2));
/// assert_eq!("Hello world".find(&['h', 'w']), Some(6));
/// ```
unsafe impl<'b, const N: usize> Pattern for &'b [char; N] {
    pattern_methods!('a, CharArrayRefSearcher<'a, 'b, N>, MultiCharEqPattern, CharArrayRefSearcher);
}

unsafe impl<'a, 'b, const N: usize> Searcher<'a> for CharArrayRefSearcher<'a, 'b, N> {
    searcher_methods!(forward);
}

unsafe impl<'a, 'b, const N: usize> ReverseSearcher<'a> for CharArrayRefSearcher<'a, 'b, N> {
    searcher_methods!(reverse);
}

impl<'a, 'b, const N: usize> DoubleEndedSearcher<'a> for CharArrayRefSearcher<'a, 'b, N> {}

/////////////////////////////////////////////////////////////////////////////
// Impl for &[char]
/////////////////////////////////////////////////////////////////////////////

// Todo: Change / Remove due to ambiguity in meaning.

/// Associated type for `<&[char] as Pattern>::Searcher<'a>`.
#[derive(Clone, Debug)]
pub struct CharSliceSearcher<'a, 'b>(<MultiCharEqPattern<&'b [char]> as Pattern>::Searcher<'a>);

unsafe impl<'a, 'b> Searcher<'a> for CharSliceSearcher<'a, 'b> {
    searcher_methods!(forward);
}

unsafe impl<'a, 'b> ReverseSearcher<'a> for CharSliceSearcher<'a, 'b> {
    searcher_methods!(reverse);
}

impl<'a, 'b> DoubleEndedSearcher<'a> for CharSliceSearcher<'a, 'b> {}

/// Searches for chars that are equal to any of the [`char`]s in the slice.
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find(&['o', 'l'][..]), Some(2));
/// assert_eq!("Hello world".find(&['h', 'w'][..]), Some(6));
/// ```
unsafe impl<'b> Pattern for &'b [char] {
    pattern_methods!('a, CharSliceSearcher<'a, 'b>, MultiCharEqPattern, CharSliceSearcher);
}

/////////////////////////////////////////////////////////////////////////////
// Impl for F: FnMut(char) -> bool
/////////////////////////////////////////////////////////////////////////////

/// Associated type for `<F as Pattern>::Searcher<'a>`.
#[derive(Clone)]
pub struct CharPredicateSearcher<'a, F>(<MultiCharEqPattern<F> as Pattern>::Searcher<'a>)
where
    F: FnMut(char) -> bool;

impl<F> fmt::Debug for CharPredicateSearcher<'_, F>
where
    F: FnMut(char) -> bool,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CharPredicateSearcher")
            .field("haystack", &self.0.haystack)
            .field("char_indices", &self.0.char_indices)
            .finish()
    }
}
unsafe impl<'a, F> Searcher<'a> for CharPredicateSearcher<'a, F>
where
    F: FnMut(char) -> bool,
{
    searcher_methods!(forward);
}

unsafe impl<'a, F> ReverseSearcher<'a> for CharPredicateSearcher<'a, F>
where
    F: FnMut(char) -> bool,
{
    searcher_methods!(reverse);
}

impl<'a, F> DoubleEndedSearcher<'a> for CharPredicateSearcher<'a, F> where F: FnMut(char) -> bool {}

/// Searches for [`char`]s that match the given predicate.
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find(char::is_uppercase), Some(0));
/// assert_eq!("Hello world".find(|c| "aeiou".contains(c)), Some(1));
/// ```
unsafe impl<F> Pattern for F
where
    F: FnMut(char) -> bool,
{
    pattern_methods!('a, CharPredicateSearcher<'a, F>, MultiCharEqPattern, CharPredicateSearcher);
}

/////////////////////////////////////////////////////////////////////////////
// Impl for &&str
/////////////////////////////////////////////////////////////////////////////

/// Delegates to the `&str` impl.
unsafe impl<'b, 'c> Pattern for &'c &'b str {
    pattern_methods!('a, StrSearcher<'a, 'b>, |&s| s, |s| s);
}

/////////////////////////////////////////////////////////////////////////////
// Impl for &str
/////////////////////////////////////////////////////////////////////////////

/// Non-allocating substring search.
///
/// Will handle the pattern `""` as returning empty matches at each character
/// boundary.
///
/// # Examples
///
/// ```
/// assert_eq!("Hello world".find("world"), Some(6));
/// ```
unsafe impl<'b> Pattern for &'b str {
    type Searcher<'a> = StrSearcher<'a, 'b>;

    #[inline]
    fn into_searcher<'a>(self, haystack: &'a str) -> StrSearcher<'a, 'b>
    /*@
    req thread_token(?t) &*& [_]str_bytes('a, haystack, ?hb) &*& [_]str_bytes('b, self, ?nb) &*&
        [?f]bytes(self as *u8, self.len(), nb);
    @*/
    /*@
    ens thread_token(t) &*& [f]bytes(self as *u8, self.len(), nb) &*&
        result.haystack == haystack &*& result.needle == self &*& searcher_ok(result.searcher, hb, nb) == true;
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& lifetime_token(?cleanup_k) &*&
        cleanup_ticket(cleanup_k,t,self as *u8,self.len(),nb,?cleanup_n,f) &*&
        0 <= cleanup_n &*& cleanup_n <= self.len();
    @*/
    /*@
    safety_proof {
        assert [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b);
        str_share_to_bytes('a, _t, haystack, qa);
        str_share_to_bytes('b, _t, self, qb);
        assert [_]str_bytes('a, haystack, ?hb0) &*& [_]str_bytes('b, self, ?nb0);
        let qp = open_str_bytes('b, self, nb0, qb);
        let r = call();
        match r {
            returning(v) => { close <StrSearcher<'a, 'b>>.own(_t,v); }
            unwinding => {
                assert lifetime_token(?ck) &*& cleanup_ticket(ck,_t,self as *u8,self.len(),nb0,?cn,qp);
                recover_cleanup_ticket(ck,_t,self as *u8,self.len(),nb0,cn,qp);
            }
        }
        close_str_bytes('b, self, nb0);
    }
    @*/
    {
        StrSearcher::new/*@::<'a, 'b>@*/(haystack, self)
    }

    /// Checks whether the pattern matches at the front of the haystack.
    #[inline]
    fn is_prefix_of(self, haystack: &str) -> bool {
        haystack.as_bytes().starts_with(self.as_bytes())
    }

    /// Checks whether the pattern matches anywhere in the haystack
    #[inline]
    fn is_contained_in(self, haystack: &str) -> bool {
        if self.is_empty() {
            return true;
        }

        match self.len().cmp(&haystack.len()) {
            Ordering::Less => {
                if self.len() == 1 {
                    return haystack.as_bytes().contains(&self.as_bytes()[0]);
                }

                #[cfg(any(
                    all(target_arch = "x86_64", target_feature = "sse2"),
                    all(target_arch = "loongarch64", target_feature = "lsx"),
                    all(target_arch = "aarch64", target_feature = "neon")
                ))]
                if self.len() <= 32 {
                    if let Some(result) = simd_contains(self, haystack) {
                        return result;
                    }
                }

                self.into_searcher(haystack).next_match().is_some()
            }
            _ => self == haystack,
        }
    }

    /// Removes the pattern from the front of haystack, if it matches.
    #[inline]
    fn strip_prefix_of(self, haystack: &str) -> Option<&str> {
        if self.is_prefix_of(haystack) {
            // SAFETY: prefix was just verified to exist.
            unsafe { Some(haystack.get_unchecked(self.len()..)) }
        } else {
            None
        }
    }

    /// Checks whether the pattern matches at the back of the haystack.
    #[inline]
    fn is_suffix_of<'a>(self, haystack: &'a str) -> bool
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        haystack.as_bytes().ends_with(self.as_bytes())
    }

    /// Removes the pattern from the back of haystack, if it matches.
    #[inline]
    fn strip_suffix_of<'a>(self, haystack: &'a str) -> Option<&'a str>
    where
        Self::Searcher<'a>: ReverseSearcher<'a>,
    {
        if self.is_suffix_of(haystack) {
            let i = haystack.len() - self.len();
            // SAFETY: suffix was just verified to exist.
            unsafe { Some(haystack.get_unchecked(..i)) }
        } else {
            None
        }
    }

    #[inline]
    fn as_utf8_pattern(&self) -> Option<Utf8Pattern<'_>> {
        Some(Utf8Pattern::StringPattern(self))
    }
}

/*@

// =============================================================================================
// Challenge 21, ghost declarations for StrSearcher and TwoWaySearcher. README.md in the proof directory
// says what is proved and what is assumed. Trusted steps in this file:
// - A3 discharged by identity-preserving nullary enum variance generation;
// - T1 body discharged by the local lend/fold/recover proof; iterator library contract retained;
// - T2: open_frac_borrow_for_init_ref_lemma and close_frac_borrow_for_init_ref_lemma (VeriFast's library), used in
//   init_ref_TwoWaySearcher;
// - T3: frac_borrow_sep (VeriFast's library), used in share_to_bytes_any.
// =============================================================================================

// The bytes of a byte slice, as a chunk that also exists for an empty slice (for which no
// `pointer_within_limits` fact is available, so `l[..0] |-> nil` cannot be produced from nothing).
pred bytes(l: *u8, n: usize; bs: list<u8>) = if n <= 0 { bs == nil } else { l[..n] |-> bs };

// Local T1 lending bridge: native byte ownership is recovered exactly.
pred loan_tokens(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, q: real) =
    if n == 0 { true } else {
    borrow_end_token(k, scaledp(q, u8_full_borrow_content(t, p))) &*&
    loan_tokens(k, t, p + 1, n - 1, q) };

lem lend_array(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    nonghost_callers_only
    req [?f]p[..n] |-> ?vs &*& 0 < f;
    ens [f/2]p[..n] |-> vs &*& loan_tokens(k, t, p, n, f/2) &*&
        [_]array_share::<u8>(k, t, p, n);
{
    open [f]array(p, n, vs);
    if n == 0 {
        close loan_tokens(k, t, p, n, f/2);
        close array_share::<u8>(k, t, p, n);
        leak array_share::<u8>(k, t, p, n);
    } else {
        close [f/2]u8_full_borrow_content(t, p)();
        close scaledp(f/2, u8_full_borrow_content(t, p))();
        borrow(k, scaledp(f/2, u8_full_borrow_content(t, p)));
        full_borrow_into_frac(k, scaledp(f/2, u8_full_borrow_content(t, p)));
        frac_borrow_implies_scaled(k, f/2, u8_full_borrow_content(t, p));
        close u8_share(k, t, p);
        leak u8_share(k, t, p);
        lend_array(k, t, p + 1, n - 1);
        close array_share::<u8>(k, t, p, n);
        leak array_share::<u8>(k, t, p, n);
        close loan_tokens(k, t, p, n, f/2);
    }
    close [f/2]array(p, n, vs);
}

lem recover_array(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    nonghost_callers_only
    req [?q]p[..n] |-> ?vs &*& loan_tokens(k, t, p, n, q) &*&
        [_]lifetime_dead_token(k);
    ens [q*2]p[..n] |-> vs;
{
    open [q]array(p, n, vs);
    open loan_tokens(k, t, p, n, q);
    if n != 0 {
        borrow_end(k, scaledp(q, u8_full_borrow_content(t, p)));
        open scaledp(q, u8_full_borrow_content(t, p))();
        open [q]u8_full_borrow_content(t, p)();
        merge_fractions points_to(p, _);
        recover_array(k, t, p + 1, n - 1);
    }
    close [q*2]array(p, n, vs);
}

pred cleanup_ticket(k: lifetime_t, t: thread_id_t, p: *u8, m: usize, all: list<u8>, n: usize, f: real) =
    n <= length(all) &*& if n == 0 { [f]bytes(p,m,all) } else {
        [f/2]p[..n] |-> take(n,all) &*& loan_tokens(k,t,p,n,f/2) &*&
        [f](p+n)[..m-n] |-> drop(n,all) };

lem recover_cleanup_ticket(k: lifetime_t, t: thread_id_t, p: *u8, m: usize, all: list<u8>, n: usize, f: real)
    nonghost_callers_only
    req lifetime_token(k) &*& cleanup_ticket(k,t,p,m,all,n,f) &*& 0 <= n &*& n <= m;
    ens [f]bytes(p,m,all);
{
    open cleanup_ticket(k,t,p,m,all,n,f);
    end_lifetime(k);
    if n != 0 {
        recover_array(k,t,p,n);
        array_join(p);
        close [f]bytes(p,m,all);
    }
}

lem array_share_nonnegative(k: lifetime_t, t: thread_id_t, p: *u8, n: usize)
    req [_]array_share::<u8>(k, t, p, n);
    ens 0 <= n;
{
    open array_share::<u8>(k, t, p, n);
    if n != 0 {
        array_share_nonnegative(k, t, p + 1, n - 1);
    }
}

lem bytes_positive_prefix_valid(p: *u8, m: usize, n: usize)
    req [?f]bytes(p, m, ?vs) &*& 0 < n &*& n <= m;
    ens [f]bytes(p, m, vs) &*& slice_ptr_valid::<u8>(p, n) == true;
{
    open [f]bytes(p, m, vs);
    array_split(p, n);
    open [f]array(p, n, take(n, vs));
    points_to_limits(p);
    close [f]array(p, n, take(n, vs));
    assert p as usize != 0;
    assert n <= isize::MAX;
    assert pointer_within_limits(p) == true;
    assert pointer_within_limits(p + n) == true;
    div_rem_nonneg(p as usize, 1);
    assert p as usize % std::mem::align_of::<u8>() == 0;
    array_join(p);
    close [f]bytes(p, m, vs);
}


pred_ctor bytes_any(l: *u8, n: usize)(;) = l[..n] |-> ?vs;

// `<u8>.share` has RustBelt's definition for simple types: a fractured borrow of the full borrow
// content.
lem u8_share_to_frac_borrow(k: lifetime_t, t: thread_id_t, l: *u8)
    req [_](<u8>.share)(k, t, l);
    ens [_]frac_borrow(k, u8_full_borrow_content(t, l));
{ open u8_share(k, t, l); }

lem share_to_bytes_any(k: lifetime_t, t: thread_id_t, l: *u8, n: usize)
    req [_]array_share::<u8>(k, t, l, n) &*& 1 <= n;
    ens [_]frac_borrow(k, bytes_any(l, n));
{
    open array_share::<u8>(k, t, l, n);
    u8_share_to_frac_borrow(k, t, l);
    if n == 1 {
        produce_lem_ptr_chunk implies_frac(u8_full_borrow_content(t, l), bytes_any(l, 1))() {
            open [?f]u8_full_borrow_content(t, l)();
            points_to_limits(l);
            close [f]bytes_any(l, 1)();
        } {
            produce_lem_ptr_chunk implies_frac(bytes_any(l, 1), u8_full_borrow_content(t, l))() {
                open [?f]bytes_any(l, 1)();
                close [f]u8_full_borrow_content(t, l)();
            } {
                frac_borrow_implies(k, u8_full_borrow_content(t, l), bytes_any(l, 1));
            }
        }
    } else {
        share_to_bytes_any(k, t, l + 1, n - 1);
        frac_borrow_sep(k, u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1));
        produce_lem_ptr_chunk implies_frac(sep_(u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1)), bytes_any(l, n))() {
            open [?f]sep_(u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1))();
            open [f]u8_full_borrow_content(t, l)();
            points_to_limits(l);
            open [f]bytes_any(l + 1, n - 1)();
            close [f]bytes_any(l, n)();
        } {
            produce_lem_ptr_chunk implies_frac(bytes_any(l, n), sep_(u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1)))() {
                open [?f]bytes_any(l, n)();
                close [f]u8_full_borrow_content(t, l)();
                close [f]bytes_any(l + 1, n - 1)();
                close [f]sep_(u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1))();
            } {
                frac_borrow_implies(k, sep_(u8_full_borrow_content(t, l), bytes_any(l + 1, n - 1)), bytes_any(l, n));
            }
        }
    }
}

// A pair of integers owns nothing (from the prelude's close_tuple_2_own).
lem close_tuple_2_usize_own(t: thread_id_t, v: (usize, usize))
    req true;
    ens <(usize, usize)>.own(t, v);
{
    close usize_own(t, v.0);
    close usize_own(t, v.1);
    close_tuple_2_own::<usize, usize>(t, v);
}

pred bytes_close_token(k: lifetime_t, l: *u8, n: usize, qp: real, q: real) =
    if n <= 0 { [q]lifetime_token(k) &*& qp == 1 } else { close_frac_borrow_token(qp, bytes_any(l, n), q, k) };

// Read access to the bytes behind a shared `&[u8]` (generated-spec ownership), for safety proofs.
lem open_u8_slice_share(k: lifetime_t, t: thread_id_t, l: *u8, n: usize, q: real) -> real
    nonghost_callers_only
    req [_]array_share::<u8>(k, t, l, n) &*& [q]lifetime_token(k);
    ens [result]bytes(l, n, ?vs) &*& bytes_close_token(k, l, n, result, q);
{
    if n <= 0 {
        close bytes(l, n, nil);
        close bytes_close_token(k, l, n, 1, q);
        return 1;
    } else {
        share_to_bytes_any(k, t, l, n);
        let qp = open_frac_borrow(k, bytes_any(l, n), q);
        open [qp]bytes_any(l, n)();
        assert [qp]l[..n] |-> ?vs;
        close [qp]bytes(l, n, vs);
        close bytes_close_token(k, l, n, qp, q);
        return qp;
    }
}

lem close_u8_slice_share(k: lifetime_t, l: *u8, n: usize)
    nonghost_callers_only
    req [?qp]bytes(l, n, ?vs) &*& bytes_close_token(k, l, n, qp, ?q);
    ens [q]lifetime_token(k);
{
    open bytes_close_token(k, l, n, qp, q);
    if n <= 0 {
        open bytes(l, n, vs);
    } else {
        open [qp]bytes(l, n, vs);
        close [qp]bytes_any(l, n)();
        close_frac_borrow(qp, bytes_any(l, n));
    }
}

// ---------------------------------------------------------------------------------------------
// The invariant C, TwoWaySearcher part (constants and mode). n = |needle|, nb = needle bytes.
// The facts marked OWED are what match soundness (hence boundary safety of Match) needs; `new`
// establishes them (see tw_short_owed).
// ---------------------------------------------------------------------------------------------

fix usize_max_() -> i32 { 18446744073709551615 }

// `p` is a period of `xs` (std's definition: x[i] == x[i+p] wherever both exist).
fix is_period(xs: list<u8>, p: i32) -> bool { take(length(xs) - p, xs) == drop(p, xs) }

// array_split / array_join with the chunk length given, so that the chunk is chosen
// unambiguously when several chunks start at the same address.
lem array_split_n(p: *u8, count: i32, offset: i32)
    req [?f]p[..count] |-> ?vs &*& 0 <= offset &*& offset <= count;
    ens [f]p[..offset] |-> take(offset, vs) &*& [f](p + offset)[..count - offset] |-> drop(offset, vs);
{
    array_split(p, offset);
}

lem array_join_n(p: *u8, c1: i32, c2: i32)
    req [?f]p[..c1] |-> ?vs1 &*& [f](p + c1)[..c2] |-> ?vs2;
    ens [f]p[..c1 + c2] |-> append(vs1, vs2);
{
    array_join(p);
}

// =============================================================================================
// The OWED part of C: the critical-factorization facts that `new` establishes.
// The proof goes in small steps:
// list algebra, the order, named range predicates, the six-part in-order
// state, Classify, the arm facts, and the short lemma. No axioms.
// =============================================================================================

// ---------------------------------------------------------------------------------------------
// List algebra
// ---------------------------------------------------------------------------------------------

lem drop_drop_(xs: list<u8>, a: i32, b: i32)
    req 0 <= a &*& 0 <= b;
    ens drop(b, drop(a, xs)) == drop(a + b, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if a == 0 {} else { drop_drop_(xs0, a - 1, b); } }
    }
}

lem take_take_(xs: list<u8>, m: i32, k: i32)
    req 0 <= m &*& m <= k;
    ens take(m, take(k, xs)) == take(m, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if m == 0 {} else { take_take_(xs0, m - 1, k - 1); } }
    }
}

lem drop_take_(xs: list<u8>, j: i32, k: i32)
    req 0 <= j &*& j <= k;
    ens drop(j, take(k, xs)) == take(k - j, drop(j, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => { if j == 0 {} else { drop_take_(xs0, j - 1, k - 1); } }
    }
}

lem take_split_(xs: list<u8>, a: i32, b: i32)
    req 0 <= a &*& 0 <= b;
    ens take(a + b, xs) == append(take(a, xs), take(b, drop(a, xs)));
{
    match xs {
        nil => {}
        cons(x, xs0) => { if a == 0 {} else { take_split_(xs0, a - 1, b); } }
    }
}

lem take_snoc_(xs: list<u8>, k: i32)
    req 0 <= k &*& k < length(xs);
    ens take(k + 1, xs) == append(take(k, xs), cons(nth(k, xs), nil));
{
    match xs {
        nil => {}
        cons(x, xs0) => { if k == 0 {} else { take_snoc_(xs0, k - 1); } }
    }
}

lem take_full_(xs: list<u8>, k: i32)
    req k == length(xs);
    ens take(k, xs) == xs;
{
    match xs {
        nil => {}
        cons(x, xs0) => { take_full_(xs0, k - 1); }
    }
}

lem length_reverse_(xs: list<u8>)
    req true;
    ens length(reverse(xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { length_reverse_(xs0); }
    }
}

lem drop_append_l_(xs: list<u8>, ys: list<u8>, k: i32)
    req 0 <= k &*& k <= length(xs);
    ens drop(k, append(xs, ys)) == append(drop(k, xs), ys);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if k == 0 {} else { drop_append_l_(xs0, ys, k - 1); } }
    }
}

lem nth_reverse_(xs: list<u8>, i: i32)
    req 0 <= i &*& i < length(xs);
    ens nth(i, reverse(xs)) == nth(length(xs) - 1 - i, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            length_reverse_(xs0);
            if i < length(xs0) {
                nth_append(reverse(xs0), cons(x, nil), i);
                nth_reverse_(xs0, i);
            } else {
                nth_append_r(reverse(xs0), cons(x, nil), 0);
            }
        }
    }
}

lem drop_reverse_(xs: list<u8>, k: i32)
    req 0 <= k &*& k <= length(xs);
    ens drop(k, reverse(xs)) == reverse(take(length(xs) - k, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            length_reverse_(xs0);
            if k <= length(xs0) {
                drop_append_l_(reverse(xs0), cons(x, nil), k);
                drop_reverse_(xs0, k);
            } else {
                length_reverse_(xs);
            }
        }
    }
}

lem take_reverse_(xs: list<u8>, k: i32)
    req 0 <= k &*& k <= length(xs);
    ens take(k, reverse(xs)) == reverse(drop(length(xs) - k, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            length_reverse_(xs0);
            if k <= length(xs0) {
                take_append_l(k, reverse(xs0), cons(x, nil));
                take_reverse_(xs0, k);
            } else {
                length_reverse_(xs);
                take_full_(reverse(xs), k);
            }
        }
    }
}

// Two equal windows of T agree at each place.
lem eq_nth_(T: list<u8>, a: i32, b: i32, m: i32, i: i32)
    req take(m, drop(a, T)) == take(m, drop(b, T)) &*& 0 <= a &*& 0 <= b &*& 0 <= i &*& i < m &*&
        a + m <= length(T) &*& b + m <= length(T);
    ens nth(a + i, T) == nth(b + i, T);
{
    nth_take(i, m, drop(a, T));
    nth_take(i, m, drop(b, T));
    nth_drop(i, a, T);
    nth_drop(i, b, T);
}

// Two equal windows grow by one equal place.
lem snoc_eq_(T: list<u8>, a: i32, b: i32, m: i32)
    req take(m, drop(a, T)) == take(m, drop(b, T)) &*& nth(a + m, T) == nth(b + m, T) &*&
        0 <= a &*& 0 <= b &*& 0 <= m &*& a + m < length(T) &*& b + m < length(T);
    ens take(m + 1, drop(a, T)) == take(m + 1, drop(b, T));
{
    take_snoc_(drop(a, T), m);
    take_snoc_(drop(b, T), m);
    nth_drop(m, a, T);
    nth_drop(m, b, T);
}

// ---------------------------------------------------------------------------------------------
// The order. byte_lt(o, x, y): x is below y in the order that order_greater = o selects.
// lex_lt: xs is strictly below ys, a proper prefix counting as below (the maximal-suffix order).
// lex_lt_s: xs is below ys at a real difference inside xs (the strict form).
// ---------------------------------------------------------------------------------------------

fix byte_lt(o: bool, x: u8, y: u8) -> bool { if o { y < x } else { x < y } }

fix lex_lt(o: bool, xs: list<u8>, ys: list<u8>) -> bool {
    match ys {
        nil => false,
        cons(y, ys0) => match xs {
            nil => true,
            cons(x, xs0) => if x == y { lex_lt(o, xs0, ys0) } else { byte_lt(o, x, y) }
        }
    }
}

fix lex_lt_s(o: bool, xs: list<u8>, ys: list<u8>) -> bool {
    match xs {
        nil => false,
        cons(x, xs0) => match ys {
            nil => false,
            cons(y, ys0) => if x == y { lex_lt_s(o, xs0, ys0) } else { byte_lt(o, x, y) }
        }
    }
}

lem lex_at(xs: list<u8>, ys: list<u8>, d: i32, o: bool)
    req 0 <= d &*& d < length(xs) &*& d < length(ys) &*& take(d, xs) == take(d, ys) &*&
        byte_lt(o, nth(d, xs), nth(d, ys)) == true;
    ens lex_lt(o, xs, ys) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            match ys {
                nil => {}
                cons(y, ys0) => { if d == 0 {} else { lex_at(xs0, ys0, d - 1, o); } }
            }
        }
    }
}

lem lex_s_at(xs: list<u8>, ys: list<u8>, d: i32, o: bool)
    req 0 <= d &*& d < length(xs) &*& d < length(ys) &*& take(d, xs) == take(d, ys) &*&
        byte_lt(o, nth(d, xs), nth(d, ys)) == true;
    ens lex_lt_s(o, xs, ys) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            match ys {
                nil => {}
                cons(y, ys0) => { if d == 0 {} else { lex_s_at(xs0, ys0, d - 1, o); } }
            }
        }
    }
}

lem lex_s_take_at(xs: list<u8>, ys: list<u8>, d: i32, e: i32, o: bool)
    req 0 <= d &*& d < e &*& e <= length(xs) &*& d < length(ys) &*& take(d, xs) == take(d, ys) &*&
        byte_lt(o, nth(d, xs), nth(d, ys)) == true;
    ens lex_lt_s(o, take(e, xs), ys) == true;
{
    take_take_(xs, d, e);
    lex_s_at(take(e, xs), ys, d, o);
}

// The first difference of a strict loss.
lem lex_s_wit(xs: list<u8>, ys: list<u8>, o: bool) -> i32
    req lex_lt_s(o, xs, ys) == true;
    ens 0 <= result &*& result < length(xs) &*& result < length(ys) &*& take(result, xs) == take(result, ys) &*&
        byte_lt(o, nth(result, xs), nth(result, ys)) == true;
{
    match xs {
        nil => { return 0; }
        cons(x, xs0) => {
            match ys {
                nil => { return 0; }
                cons(y, ys0) => {
                    if x == y {
                        let d0 = lex_s_wit(xs0, ys0, o);
                        return d0 + 1;
                    } else {
                        return 0;
                    }
                }
            }
        }
    }
}

// "loses" is transitive.
lem lex_trans(xs: list<u8>, ys: list<u8>, zs: list<u8>, o: bool)
    req lex_lt(o, xs, ys) == true &*& lex_lt(o, ys, zs) == true;
    ens lex_lt(o, xs, zs) == true;
{
    match xs {
        nil => {
            match ys { nil => {} cons(y, ys0) => { match zs { nil => {} cons(z, zs0) => {} } } }
        }
        cons(x, xs0) => {
            match ys {
                nil => {}
                cons(y, ys0) => {
                    match zs {
                        nil => {}
                        cons(z, zs0) => {
                            if x == y && y == z { lex_trans(xs0, ys0, zs0, o); }
                        }
                    }
                }
            }
        }
    }
}

// xs never loses to a prefix ys of itself.
lem lex_not_prefix(ys: list<u8>, xs: list<u8>, o: bool)
    req take(length(ys), xs) == ys;
    ens lex_lt(o, xs, ys) == false;
{
    match ys {
        nil => {}
        cons(y, ys0) => {
            match xs {
                nil => {}
                cons(x, xs0) => { lex_not_prefix(ys0, xs0, o); }
            }
        }
    }
}

// The strict form, read up to e, gives the plain order.
lem lex_s_take_lex(xs: list<u8>, ys: list<u8>, e: i32, o: bool)
    req lex_lt_s(o, take(e, xs), ys) == true &*& 0 <= e &*& e <= length(xs);
    ens lex_lt(o, xs, ys) == true;
{
    let d = lex_s_wit(take(e, xs), ys, o);
    take_take_(xs, d, e);
    lex_at(xs, ys, d, o);
}

// The strict form, read up to e, still holds read up to a later e2.
lem lex_s_take_mono(xs: list<u8>, ys: list<u8>, e: i32, e2: i32, o: bool)
    req lex_lt_s(o, take(e, xs), ys) == true &*& 0 <= e &*& e <= e2 &*& e2 <= length(xs);
    ens lex_lt_s(o, take(e2, xs), ys) == true;
{
    let d = lex_s_wit(take(e, xs), ys, o);
    take_take_(xs, d, e);
    lex_s_take_at(xs, ys, d, e2, o);
}

// ---------------------------------------------------------------------------------------------
// Named range predicates: p(q) for every q in (hi - length(f), hi]. f is fuel: only its length counts.
// ---------------------------------------------------------------------------------------------

fix all_in(p: fix(i32, bool), hi: i32, f: list<u8>) -> bool {
    match f {
        nil => true,
        cons(h, f0) => p(hi) && all_in(p, hi - 1, f0)
    }
}

lem all_in_at(f: list<u8>, p: fix(i32, bool), hi: i32, q: i32)
    req all_in(p, hi, f) == true &*& hi - length(f) < q &*& q <= hi;
    ens p(q) == true;
{
    match f {
        nil => {}
        cons(h, f0) => { if q == hi {} else { all_in_at(f0, p, hi - 1, q); } }
    }
}

// The suffix at q loses to the suffix at a.
fix loses_to(o: bool, T: list<u8>, a: i32, q: i32) -> bool { lex_lt(o, drop(q, T), drop(a, T)) }

// The suffix at q loses to the suffix at a at a difference read before e.
fix strict_to(o: bool, T: list<u8>, a: i32, e: i32, q: i32) -> bool {
    lex_lt_s(o, take(e - q, drop(q, T)), drop(a, T))
}

// ---------------------------------------------------------------------------------------------
// The scan's in-order state (six parts) for maximal_suffix's
// (left, right, offset, period) = (L, R, K, P) over T in the order o. E = R + K is the next place read.
// ---------------------------------------------------------------------------------------------

fix ino(o: bool, T: list<u8>, L: i32, R: i32, K: i32, P: i32) -> bool {
    // 1. the cheap bounds
    0 <= L && L < R && 0 <= K && K < P && P <= R - L && R + K <= length(T) &&
    // 2. period P on the part read, T[L .. R+K)
    take(R + K - L - P, drop(L + P, T)) == take(R + K - L - P, drop(L, T)) &&
    // 3. the partial block after R matches the start
    take(K, drop(R, T)) == take(K, drop(L, T)) &&
    // 4. the last whole block equals the first
    take(P, drop(R - P, T)) == take(P, drop(L, T)) &&
    // 5. the first block, strict: every place in (L, L+P) loses to L at a difference inside it
    all_in((strict_to)(o, T, L, L + P), L + P - 1, take(P - 1, T)) &&
    // 6. every place before L loses to L
    all_in((loses_to)(o, T, L), L - 1, take(L, T))
}

// Classification of a place q in (L, E] against L (derived when needed, not carried): q loses to L
// at a difference read before E, or q ties L up to E and the code at L+K is not above the next one.
fix cls(o: bool, T: list<u8>, L: i32, K: i32, E: i32, q: i32) -> bool {
    lex_lt_s(o, take(E - q, drop(q, T)), drop(L, T)) ||
    take(E - q, drop(q, T)) == take(E - q, drop(L, T)) && !byte_lt(o, nth(L + E - q, T), nth(L + K, T))
}

// Classify, first block: a place inside (L, L+P) loses to L before E.
lem cls_first(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32, q: i32)
    req ino(o, T, L, R, K, P) == true &*& L < q &*& q < L + P;
    ens cls(o, T, L, K, R + K, q) == true;
{
    all_in_at(take(P - 1, T), (strict_to)(o, T, L, L + P), L + P - 1, q);
    lex_s_take_mono(drop(q, T), drop(L, T), L + P - q, R + K - q, o);
}

// Classify, one period on: L+P ties L up to E, and T[E-P] = T[L+K].
lem cls_period(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true;
    ens cls(o, T, L, K, R + K, L + P) == true;
{
    eq_nth_(T, R - P, L, P, K);
}

// Classify, shift: q is classified as q - P is (the step-P recursion).
lem cls_shift(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32, q: i32)
    req ino(o, T, L, R, K, P) == true &*& L + P < q &*& q <= R + K &*& cls(o, T, L, K, R + K, q - P) == true;
    ens cls(o, T, L, K, R + K, q) == true;
{
    let E = R + K;
    let e = E - q;
    let M = E - L - P;
    let j = q - L - P;
    // The window at q equals the window at q - P, for e places (period P on the part read).
    drop_take_(drop(L + P, T), j, M);
    drop_drop_(T, L + P, j);
    drop_take_(drop(L, T), j, M);
    drop_drop_(T, L, j);
    assert take(e, drop(q, T)) == take(e, drop(q - P, T));
    // T[E-P] = T[L+K] (the last whole block equals the first).
    eq_nth_(T, R - P, L, P, K);
    if lex_lt_s(o, take(E - (q - P), drop(q - P, T)), drop(L, T)) {
        assert length(drop(q - P, T)) == length(T) - (q - P);
        assert R + K <= length(T);
        length_take(e + P, drop(q - P, T));
        let d = lex_s_wit(take(e + P, drop(q - P, T)), drop(L, T), o);
        take_take_(drop(q - P, T), d, e + P);
        if d < e {
            take_take_(drop(q, T), d, e);
            take_take_(drop(q - P, T), d, e);
            nth_take(d, e, drop(q, T));
            nth_take(d, e, drop(q - P, T));
            nth_take(d, e + P, drop(q - P, T));
            lex_s_take_at(drop(q, T), drop(L, T), d, e, o);
        } else {
            take_take_(drop(q - P, T), e, d);
            take_take_(drop(L, T), e, d);
            nth_take(e, e + P, drop(q - P, T));
            nth_drop(e, q - P, T);
            nth_drop(e, L, T);
            if d == e {} else {
                eq_nth_(T, q - P, L, d, e);
            }
        }
    } else {
        take_take_(drop(q - P, T), e, e + P);
        take_take_(drop(L, T), e, e + P);
        eq_nth_(T, q - P, L, e + P, e);
    }
}

// Classify, by strong induction on the place: every q in (L, hi] is classified.
lem cls_upto(f: list<u8>, T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32, hi: i32)
    req ino(o, T, L, R, K, P) == true &*& length(f) == hi - L &*& L <= hi &*& hi <= R + K;
    ens all_in((cls)(o, T, L, K, R + K), hi, f) == true;
{
    match f {
        nil => {}
        cons(h, f0) => {
            cls_upto(f0, T, o, L, R, K, P, hi - 1);
            if hi < L + P {
                cls_first(T, o, L, R, K, P, hi);
            } else if hi == L + P {
                cls_period(T, o, L, R, K, P);
            } else {
                all_in_at(f0, (cls)(o, T, L, K, R + K), hi - 1, hi - P);
                cls_shift(T, o, L, R, K, P, hi);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The arms of the scan keep the in-order state (arms 2 to 5); the start is in order.
// ---------------------------------------------------------------------------------------------

lem ino_start(T: list<u8>, o: bool)
    req 1 <= length(T);
    ens ino(o, T, 0, 1, 0, 1) == true;
{}

// Arm 4: equal codes, inside the period.
lem ino_arm4(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& nth(R + K, T) == nth(L + K, T) &*& K + 1 < P;
    ens ino(o, T, L, R, K + 1, P) == true;
{
    eq_nth_(T, R - P, L, P, K);
    snoc_eq_(T, L + P, L, R + K - L - P);
    snoc_eq_(T, R, L, K);
}

// Arm 3: equal codes, a whole period done.
lem ino_arm3(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& nth(R + K, T) == nth(L + K, T) &*& K + 1 == P;
    ens ino(o, T, L, R + P, 0, P) == true;
{
    eq_nth_(T, R - P, L, P, K);
    snoc_eq_(T, L + P, L, R + K - L - P);
    snoc_eq_(T, R, L, K);
}

// Arm 2, per place: from its class, q loses to L before E + 1.
lem arm2_strict(f: list<u8>, T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32, hi: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& byte_lt(o, nth(R + K, T), nth(L + K, T)) == true &*&
        all_in((cls)(o, T, L, K, R + K), R + K, take(R + K - L, T)) == true &*&
        length(f) == hi - L &*& L <= hi &*& hi <= R + K;
    ens all_in((strict_to)(o, T, L, R + K + 1), hi, f) == true;
{
    match f {
        nil => {}
        cons(h, f0) => {
            arm2_strict(f0, T, o, L, R, K, P, hi - 1);
            all_in_at(take(R + K - L, T), (cls)(o, T, L, K, R + K), R + K, hi);
            if lex_lt_s(o, take(R + K - hi, drop(hi, T)), drop(L, T)) {
                lex_s_take_mono(drop(hi, T), drop(L, T), R + K - hi, R + K + 1 - hi, o);
            } else {
                nth_drop(R + K - hi, hi, T);
                nth_drop(R + K - hi, L, T);
                lex_s_take_at(drop(hi, T), drop(L, T), R + K - hi, R + K + 1 - hi, o);
            }
        }
    }
}

// Arm 2: the read code is below; the whole prefix read becomes the new period.
lem ino_arm2(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& byte_lt(o, nth(R + K, T), nth(L + K, T)) == true;
    ens ino(o, T, L, R + K + 1, 0, R + K + 1 - L) == true;
{
    cls_upto(take(R + K - L, T), T, o, L, R, K, P, R + K);
    arm2_strict(take(R + K - L, T), T, o, L, R, K, P, R + K);
}

// Arm 5 helper: L loses to R (they agree for K places, then R's code is above).
lem arm5_LR(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& byte_lt(o, nth(L + K, T), nth(R + K, T)) == true;
    ens lex_lt(o, drop(L, T), drop(R, T)) == true;
{
    nth_drop(K, L, T);
    nth_drop(K, R, T);
    lex_at(drop(L, T), drop(R, T), K, o);
}

// Arm 5, per place: every q in [0, hi] loses to R.
lem arm5_lose(f: list<u8>, T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32, hi: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& byte_lt(o, nth(L + K, T), nth(R + K, T)) == true &*&
        all_in((cls)(o, T, L, K, R + K), R + K, take(R + K - L, T)) == true &*&
        length(f) == hi + 1 &*& -1 <= hi &*& hi < R;
    ens all_in((loses_to)(o, T, R), hi, f) == true;
{
    match f {
        nil => {}
        cons(h, f0) => {
            arm5_lose(f0, T, o, L, R, K, P, hi - 1);
            arm5_LR(T, o, L, R, K, P);
            if hi < L {
                all_in_at(take(L, T), (loses_to)(o, T, L), L - 1, hi);
                lex_trans(drop(hi, T), drop(L, T), drop(R, T), o);
            } else if hi == L {
            } else {
                all_in_at(take(R + K - L, T), (cls)(o, T, L, K, R + K), R + K, hi);
                if lex_lt_s(o, take(R + K - hi, drop(hi, T)), drop(L, T)) {
                    lex_s_take_lex(drop(hi, T), drop(L, T), R + K - hi, o);
                    lex_trans(drop(hi, T), drop(L, T), drop(R, T), o);
                } else {
                    take_take_(drop(hi, T), K, R + K - hi);
                    take_take_(drop(L, T), K, R + K - hi);
                    eq_nth_(T, hi, L, R + K - hi, K);
                    nth_drop(K, hi, T);
                    nth_drop(K, R, T);
                    lex_at(drop(hi, T), drop(R, T), K, o);
                }
            }
        }
    }
}

// Arm 5: the read code is above; start over at R.
lem ino_arm5(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& R + K < length(T) &*& byte_lt(o, nth(L + K, T), nth(R + K, T)) == true;
    ens ino(o, T, R, R + 1, 0, 1) == true;
{
    cls_upto(take(R + K - L, T), T, o, L, R, K, P, R + K);
    arm5_lose(take(R, T), T, o, L, R, K, P, R - 1);
}

// The stop: all read; the suffix at L has period P and beats every earlier place.
lem ino_stop(T: list<u8>, o: bool, L: i32, R: i32, K: i32, P: i32)
    req ino(o, T, L, R, K, P) == true &*& length(T) <= R + K;
    ens is_period(drop(L, T), P) == true &*& all_in((loses_to)(o, T, L), L - 1, take(L, T)) == true;
{
    drop_drop_(T, L, P);
    take_full_(drop(L + P, T), R + K - L - P);
}

// ---------------------------------------------------------------------------------------------
// From the scan's facts to OWED.
// ---------------------------------------------------------------------------------------------

// The short lemma: if T has period p and the suffix at l beats every earlier suffix, then l < p.
// (Else the suffix at l is a prefix of the suffix at l - p, so it cannot beat it.)
lem short_lemma(T: list<u8>, o: bool, l: i32, p: i32)
    req is_period(T, p) == true &*& 1 <= p &*& p <= length(T) &*& 0 <= l &*& l <= length(T) &*&
        all_in((loses_to)(o, T, l), l - 1, take(l, T)) == true;
    ens l < p;
{
    if p <= l {
        all_in_at(take(l, T), (loses_to)(o, T, l), l - 1, l - p);
        drop_take_(T, l - p, length(T) - p);
        drop_drop_(T, p, l - p);
        lex_not_prefix(drop(l, T), drop(l - p, T), o);
    }
}

// new's `==` check plus the period of the suffix give the period of the whole needle.
lem period_glue(T: list<u8>, c: i32, p: i32)
    req 0 <= c &*& 1 <= p &*& c + p <= length(T) &*& is_period(drop(c, T), p) == true &*&
        take(c, T) == take(c, drop(p, T));
    ens is_period(T, p) == true;
{
    take_split_(T, c, length(T) - p - c);
    drop_drop_(T, p, c);
    drop_drop_(T, c, p);
    append_take_drop_n(drop(p, T), c);
}

lem period_reverse(T: list<u8>, p: i32)
    req is_period(T, p) == true &*& 0 <= p &*& p <= length(T);
    ens is_period(reverse(T), p) == true;
{
    length_reverse_(T);
    take_reverse_(T, length(T) - p);
    drop_reverse_(T, p);
}

// ---------------------------------------------------------------------------------------------
// The invariant C on StrSearcher: its type invariant, as the struct's `own` predicate.
// ---------------------------------------------------------------------------------------------

// The bytes of a shared `&str`, named (str_share hides them under `exists`), with their length.
pred str_bytes(k: lifetime_t, l: *str, bs: list<u8>) =
    [_]frac_borrow(k, mk_array(l as *u8, l.len(), bs)) &*& is_valid_utf8(bs) == true &*& length(bs) == l.len();

lem str_share_to_bytes(k: lifetime_t, t: thread_id_t, l: *str, q: real)
    nonghost_callers_only
    req [_]str_share(k, t, l) &*& [q]lifetime_token(k);
    ens [_]str_bytes(k, l, ?bs) &*& [q]lifetime_token(k);
{
    open str_share(k, t, l);
    assert [_]exists::<list<u8>>(?bs);
    let qp = open_frac_borrow(k, mk_array(l as *u8, l.len(), bs), q);
    open [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close_frac_borrow(qp, mk_array(l as *u8, l.len(), bs));
    close str_bytes(k, l, bs);
    leak str_bytes(k, l, bs);
}

pred str_bytes_token(k: lifetime_t, l: *str, bs: list<u8>, qp: real, q: real) =
    close_frac_borrow_token(qp, mk_array(l as *u8, l.len(), bs), q, k) &*&
    if l.len() <= 0 { [qp](l as *u8)[..l.len()] |-> bs } else { true };

lem open_str_bytes(k: lifetime_t, l: *str, bs: list<u8>, q: real) -> real
    nonghost_callers_only
    req [_]str_bytes(k, l, bs) &*& [q]lifetime_token(k);
    ens [result]bytes(l as *u8, l.len(), bs) &*& str_bytes_token(k, l, bs, result, q);
{
    open str_bytes(k, l, bs);
    let qp = open_frac_borrow(k, mk_array(l as *u8, l.len(), bs), q);
    open [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    match bs { nil => {} cons(b0, bs0) => {} }
    close [qp]bytes(l as *u8, l.len(), bs);
    close str_bytes_token(k, l, bs, qp, q);
    return qp;
}

lem close_str_bytes(k: lifetime_t, l: *str, bs: list<u8>)
    nonghost_callers_only
    req [?qp]bytes(l as *u8, l.len(), bs) &*& str_bytes_token(k, l, bs, qp, ?q);
    ens [q]lifetime_token(k);
{
    open str_bytes_token(k, l, bs, qp, q);
    open [qp]bytes(l as *u8, l.len(), bs);
    close [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close_frac_borrow(qp, mk_array(l as *u8, l.len(), bs));
}

// The bytes of a shared `&str` as a plain array chunk (also when empty), and back.
lem open_str_arr(k: lifetime_t, l: *str, bs: list<u8>, q: real) -> real
    nonghost_callers_only
    req [_]str_bytes(k, l, bs) &*& [q]lifetime_token(k);
    ens [result](l as *u8)[..l.len()] |-> bs &*& close_frac_borrow_token(result, mk_array(l as *u8, l.len(), bs), q, k) &*&
        is_valid_utf8(bs) == true &*& length(bs) == l.len();
{
    open str_bytes(k, l, bs);
    let qp = open_frac_borrow(k, mk_array(l as *u8, l.len(), bs), q);
    open [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    return qp;
}

lem close_str_arr(k: lifetime_t, l: *str, bs: list<u8>)
    nonghost_callers_only
    req [?qp](l as *u8)[..l.len()] |-> bs &*& close_frac_borrow_token(qp, mk_array(l as *u8, l.len(), bs), ?q, k);
    ens [q]lifetime_token(k);
{
    close [qp]mk_array::<u8>(l as *u8, l.len(), bs)();
    close_frac_borrow(qp, mk_array(l as *u8, l.len(), bs));
}

lem str_bytes_facts(k: lifetime_t, l: *str, bs: list<u8>)
    req [_]str_bytes(k, l, bs);
    ens [_]str_bytes(k, l, bs) &*& is_valid_utf8(bs) == true &*& length(bs) == l.len();
{
    open [?q]str_bytes(k, l, bs);
    close [q]str_bytes(k, l, bs);
}

// A valid UTF-8 string of one byte is that byte, and it is ASCII.
lem utf8_single_byte(nb: list<u8>)
    req is_valid_utf8(nb) == true &*& length(nb) == 1;
    ens nb == cons(nth(0, nb), nil) &*& nth(0, nb) <= 0x7F;
{
    match nb {
        nil => {}
        cons(b0, rest) => { match rest { nil => {} cons(b1, rest1) => {} } }
    }
}

lem str_bytes_mono(k: lifetime_t, k1: lifetime_t, l: *str, bs: list<u8>)
    req [_]str_bytes(k, l, bs) &*& lifetime_inclusion(k1, k) == true;
    ens [_]str_bytes(k1, l, bs);
{
    open str_bytes(k, l, bs);
    frac_borrow_mono(k, k1, mk_array(l as *u8, l.len(), bs));
    close str_bytes(k1, l, bs);
    leak str_bytes(k1, l, bs);
}

// The promise of `Searcher` and `ReverseSearcher` is stated with `<Self>.hay(s)`, the predicate
// "these are the bytes of s's haystack".
type_pred_decl <Self>.hay : fix(Self, pred(list<u8>));

pred_ctor Hay(k: lifetime_t, h: *str)(hb: list<u8>) = [_]str_bytes(k, h, hb);

// Safety property 2 for one search step: both
// ends are char boundaries of the haystack, in order.
fix step_ok(r: SearchStep, hb: list<u8>) -> bool {
    match r {
        SearchStep::Match(a, b) => 0 <= a && a <= b && b <= length(hb) && is_char_boundary(hb, a) && is_char_boundary(hb, b),
        SearchStep::Reject(a, b) => 0 <= a && a <= b && b <= length(hb) && is_char_boundary(hb, a) && is_char_boundary(hb, b),
        SearchStep::Done => true
    }
}

// A pair of integers owns nothing, so neither does an optional one.
lem close_match_own(t: thread_id_t, r: std::option::Option<(usize, usize)>)
    req true;
    ens <std::option::Option<(usize, usize)>>.own(t, r);
{
    match r {
        Option::None => {}
        Option::Some(p) => { close_tuple_2_usize_own(t, p); }
    }
    close <std::option::Option<(usize, usize)>>.own(t, r);
}

// The ghost declarations that name this module's types (C itself) follow `struct TwoWaySearcher`
// below: inside a module, VeriFast resolves a local type in ghost code only after its declaration.

@*/

/////////////////////////////////////////////////////////////////////////////
// Two Way substring searcher
/////////////////////////////////////////////////////////////////////////////

#[derive(Clone, Debug)]
/// Associated type for `<&str as Pattern>::Searcher<'a>`.
pub struct StrSearcher<'a, 'b> {
    haystack: &'a str,
    needle: &'b str,

    searcher: StrSearcherImpl,
}

#[derive(Clone, Debug)]
enum StrSearcherImpl {
    Empty(EmptyNeedle),
    Byte(ByteNeedle),
    TwoWay(TwoWaySearcher),
}

#[derive(Clone, Debug)]
struct EmptyNeedle {
    position: usize,
    end: usize,
    is_match_fw: bool,
    is_match_bw: bool,
    // Needed in case of an empty haystack, see #85462
    is_finished: bool,
}

/// Fast searcher for a single-byte needle using `memchr`/`memrchr`.
#[derive(Clone, Debug)]
struct ByteNeedle {
    b: u8,
    /// Forward cursor: `haystack[..position]` has already been reported.
    position: usize,
    /// Backward cursor: `haystack[end..]` has already been reported.
    end: usize,
}

impl<'a, 'b> StrSearcher<'a, 'b> {
    fn new(haystack: &'a str, needle: &'b str) -> StrSearcher<'a, 'b>
    /*@
    req thread_token(?t) &*& [_]str_bytes('a, haystack, ?hb) &*& [_]str_bytes('b, needle, ?nb) &*&
        [?f]bytes(needle as *u8, needle.len(), nb);
    @*/
    /*@
    ens thread_token(t) &*& [f]bytes(needle as *u8, needle.len(), nb) &*&
        result.haystack == haystack &*& result.needle == needle &*& searcher_ok(result.searcher, hb, nb) == true;
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& lifetime_token(?cleanup_k) &*&
        cleanup_ticket(cleanup_k,t,needle as *u8,needle.len(),nb,?cleanup_n,f) &*&
        0 <= cleanup_n &*& cleanup_n <= needle.len();
    @*/
    /*@
    safety_proof {
        assert [?qa]lifetime_token('a) &*& [?qb]lifetime_token('b);
        str_share_to_bytes('a, _t, haystack, qa);
        str_share_to_bytes('b, _t, needle, qb);
        assert [_]str_bytes('a, haystack, ?hb0) &*& [_]str_bytes('b, needle, ?nb0);
        let qp = open_str_bytes('b, needle, nb0, qb);
        let r = call();
        match r {
            returning(v) => { close <StrSearcher<'a, 'b>>.own(_t,v); }
            unwinding => {
                assert lifetime_token(?ck) &*& cleanup_ticket(ck,_t,needle as *u8,needle.len(),nb0,?cn,qp);
                recover_cleanup_ticket(ck,_t,needle as *u8,needle.len(),nb0,cn,qp);
            }
        }
        close_str_bytes('b, needle, nb0);
    }
    @*/
    {
        //@ let n = needle.len();
        //@ str_bytes_facts('b, needle, nb);
        //@ if 0 < n { open [f]bytes(needle as *u8, n, nb); }
        if needle.is_empty() {
            /*@
            if 0 < n { close [f]bytes(needle as *u8, n, nb); }
            @*/
            //@ str_bytes_facts('a, haystack, hb);
            //@ str_bytes_facts('b, needle, nb);
            //@ match nb { nil => {} cons(b0, nb0) => {} }
            StrSearcher {
                haystack,
                needle,
                searcher: StrSearcherImpl::Empty(EmptyNeedle {
                    position: 0,
                    end: haystack.len(),
                    is_match_fw: true,
                    is_match_bw: true,
                    is_finished: false,
                }),
            }
        } else if let &[b] = needle.as_bytes() {
            //@ close [f]bytes(needle as *u8, n, nb);
            //@ str_bytes_facts('a, haystack, hb);
            //@ str_bytes_facts('b, needle, nb);
            //@ utf8_single_byte(nb);
            StrSearcher {
                haystack,
                needle,
                searcher: StrSearcherImpl::Byte(ByteNeedle { b, position: 0, end: haystack.len() }),
            }
        } else {
            //@ close [f]bytes(needle as *u8, n, nb);
            //@ str_bytes_facts('a, haystack, hb);
            //@ str_bytes_facts('b, needle, nb);
            StrSearcher {
                haystack,
                needle,
                searcher: StrSearcherImpl::TwoWay(TwoWaySearcher::new(
                    needle.as_bytes(),
                    haystack.len(),
                )),
            }
        }
    }
}

unsafe impl<'a, 'b> Searcher<'a> for StrSearcher<'a, 'b> {
    #[inline]
    fn haystack(&self) -> &'a str
    //@ req [?f](*self |-> ?s) &*& [_]StrSearcher_own::<'a, 'b>(?t, s);
    //@ ens [f](*self |-> s) &*& result == s.haystack;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        open <StrSearcher<'a, 'b>>.share(k, _t, self);
        assert [_]exists::<StrSearcher<'a, 'b>>(?s);
        let f = open_frac_borrow(k, mk_points_to(self, s), q);
        open [f]mk_points_to::<StrSearcher<'a, 'b>>(self, s)();
        call();
        close [f]mk_points_to::<StrSearcher<'a, 'b>>(self, s)();
        close_frac_borrow(f, mk_points_to(self, s));
        open StrSearcher_own::<'a, 'b>(_t, s);
        assert [_]str_bytes('a, s.haystack, ?hb);
        open str_bytes('a, s.haystack, hb);
        close exists::<list<u8>>(hb);
        close str_share('a, _t, s.haystack);
        leak str_share('a, _t, s.haystack);
    }
    @*/
    {
        self.haystack
    }

    #[inline]
    fn next(&mut self) -> SearchStep
    /*@
    req thread_token(currentThread) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s0);
    @*/
    /*@
    ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s1) &*& <SearchStep>.own(currentThread, result) &*&
        s1.haystack == s0.haystack &*& s1.needle == s0.needle &*&
        [_]Hay('a, s0.haystack)(?hb) &*& step_ok(result, hb) == true;
    @*/
    //@ on_unwind_ens false;
    {
        //@ let t = currentThread;
        // 'b, the needle's lifetime, is alive during the call: VeriFast includes the function's own lifetime in it.
        //@ let qb = lifetime_token_trade(func_lft, 1/2, 'b);
        //@ open <StrSearcher<'a, 'b>>.own(t, s0);
        //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
        //@ str_bytes_facts('a, s0.haystack, hb);
        //@ str_bytes_facts('b, s0.needle, nb);
        //@ open_points_to(self);
        //@ open_enum_variant(&(*self).searcher);
        match self.searcher {
            StrSearcherImpl::Empty(ref mut searcher) => {
                //@ open_points_to(searcher);
                if searcher.is_finished {
                    //@ close_points_to(searcher);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                // empty needle rejects every char and matches every empty string between them
                let is_match = searcher.is_match_fw;
                searcher.is_match_fw = !searcher.is_match_fw;
                let pos = searcher.position;
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ array_split_n(s0.haystack as *u8, s0.haystack.len(), pos);
                //@ utf8_drop_boundary(hb, pos);
                //@ length_drop(pos, hb);
                match self.haystack[pos..].chars().next() {
                    _ if is_match => SearchStep::Match(pos, pos),
                    None => {
                        searcher.is_finished = true;
                        SearchStep::Done
                    }
                    Some(ch) => {
                        //@ drop_n_plus_one(pos, hb);
                        //@ utf8_next_char_boundary(hb, pos);
                        searcher.position += ch.len_utf8();
                        SearchStep::Reject(pos, searcher.position)
                    }
                }
                //@ { array_join_n(s0.haystack as *u8, pos, s0.haystack.len() - pos); append_take_drop_n(hb, pos); }
                //@ close_str_arr('a, s0.haystack, hb);
                //@ assert (*searcher).is_finished |-> ?fin &*& (*searcher).position |-> ?pos1;
                //@ close_points_to(searcher);
                //@ close_enum_variant(&(*self).searcher);
                //@ close_points_to(self);
                //@ assert *self |-> ?s1;
                //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                //@ if is_match { close SearchStep_own(t, SearchStep::Match(pos, pos)); } else if fin { close SearchStep_own(t, SearchStep::Done); } else { close SearchStep_own(t, SearchStep::Reject(pos, pos1)); }
            }
            StrSearcherImpl::Byte(ref mut searcher) => {
                let bytes = self.haystack.as_bytes();
                //@ open_points_to(searcher_1);
                let pos = searcher.position;
                if pos >= bytes.len() {
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ bytes_open_at(s0.haystack as *u8, s0.haystack.len(), pos_1);
                if bytes[pos] == searcher.b {
                    //@ bytes_close_at(s0.haystack as *u8, s0.haystack.len(), pos_1, hb);
                    //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                    //@ utf8_ascii_next_boundary(hb, pos_1);
                    //@ close_str_arr('a, s0.haystack, hb);
                    searcher.position = pos + 1;
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Match(pos_1, pos_1 + 1));
                    SearchStep::Match(pos, pos + 1)
                } else {
                    //@ bytes_close_at(s0.haystack as *u8, s0.haystack.len(), pos_1, hb);
                    //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                    // `pos` is always on a char boundary, so this rejects
                    // exactly the char starting at `pos`.
                    let end = self.haystack.ceil_char_boundary(pos + 1);
                    //@ close_str_arr('a, s0.haystack, hb);
                    searcher.position = end;
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Reject(pos_1, end));
                    SearchStep::Reject(pos, end)
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                //@ open_points_to(searcher_2);
                // TwoWaySearcher produces valid *Match* indices that split at char boundaries
                // as long as it does correct matching and that haystack and needle are
                // valid UTF-8
                // *Rejects* from the algorithm can fall on any indices, but we will walk them
                // manually to the next character boundary, so that they are utf-8 safe.
                if searcher.position == self.haystack.len() {
                    //@ close_points_to(searcher_2);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                let is_long = searcher.memory == usize::MAX;
                //@ match s0.searcher { StrSearcherImpl::TwoWay(tw0) => { two_way_ok_fwd(tw0, hb, nb); } StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => {} }
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ let qn = open_str_arr('b, s0.needle, nb, qb);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ close [qn]bytes(s0.needle as *u8, s0.needle.len(), nb);
                // Proof addition: `TwoWaySearcher::next` is `unsafe fn` in the
                // verified copy; this method carries its contract (C). Only lines are added here.
                unsafe {
                match searcher.next::<RejectAndMatch>(
                    self.haystack.as_bytes(),
                    self.needle.as_bytes(),
                    is_long,
                ) {
                    SearchStep::Reject(a, b) => {
                        //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                        //@ assert (*searcher_2).memory |-> ?m1 &*& [_](<SearchStep>.tw_view)(?r0, ?v0);
                        //@ open [_]step_view(r0, v0);
                        //@ if !is_long && 0 < m1 && b + s0.needle.len() <= s0.haystack.len() { tw_prefix_boundary(hb, nb, b, m1); }
                        // skip to next char boundary
                        let b = self.haystack.ceil_char_boundary(b);
                        searcher.position = cmp::max(b, searcher.position);
                        //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                        //@ leak SearchStep_own(t, _);
                        //@ close SearchStep_own(t, SearchStep::Reject(a, b_1));
                        SearchStep::Reject(a, b)
                    }
                    otherwise => otherwise,
                }
                }
                //@ { assert [_](<SearchStep>.tw_view)(?r, ?v); match v { tw_match(ma, mb) => { open [_]step_view(r, v); utf8_match_boundaries(hb, nb, ma); } tw_reject(ra, rb) => { open [_]step_view(r, v); } } open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb); open [qn]bytes(s0.needle as *u8, s0.needle.len(), nb); close_str_arr('a, s0.haystack, hb); close_str_arr('b, s0.needle, nb); close_points_to(searcher_2); close_enum_variant(&(*self).searcher); close_points_to(self); assert *self |-> ?s1; { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); } }
            }
        }
    }

    #[inline]
    fn next_match(&mut self) -> Option<(usize, usize)>
    /*@
    req thread_token(currentThread) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s0);
    @*/
    /*@
    ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s1) &*& <std::option::Option<(usize, usize)>>.own(currentThread, result) &*&
        s1.haystack == s0.haystack &*& s1.needle == s0.needle &*&
        [_]Hay('a, s0.haystack)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //@ on_unwind_ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <StrSearcher<'a,'b>>.own(currentThread,s1);
    {
        //@ let t = currentThread;
        // 'b, the needle's lifetime, is alive during the call: VeriFast includes the function's own lifetime in it.
        //@ let qb = lifetime_token_trade(func_lft, 1/2, 'b);
        //@ open_points_to(self);
        // There is no ghost position between `=>` and `loop` in the Empty arm, so the enum is split here only for
        // the arms that borrow a variant's field; the Empty arm enters its loop with the enum whole and C closed.
        //@ match s0.searcher { StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => { open_enum_variant(&(*self).searcher); } StrSearcherImpl::TwoWay(tw0) => { open_enum_variant(&(*self).searcher); } }
        match self.searcher {
            StrSearcherImpl::Empty(..) => loop {
                /*@
                inv thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& close_lifetime_trade_token(qb, 'b, 1/2, func_lft) &*&
                    (*self).haystack |-> s0.haystack &*& (*self).needle |-> s0.needle &*& (*self).searcher |-> ?si &*&
                    struct_StrSearcher_padding(self) &*&
                    <StrSearcher<'a, 'b>>.own(t, StrSearcher::<'a, 'b> { haystack: s0.haystack, needle: s0.needle, searcher: si });
                @*/
                //@ close_points_to(self);
                match self.next() {
                    SearchStep::Match(a, b) => return Some((a, b))/*@ { lifetime_token_trade_back(qb, 'b); leak SearchStep_own(t, _); close_match_own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                    SearchStep::Done => return None/*@ { lifetime_token_trade_back(qb, 'b); leak SearchStep_own(t, _); close_match_own(t, std::option::Option::None); } @*/,
                    SearchStep::Reject(..) => {}
                }
                //@ leak SearchStep_own(t, _);
                //@ open_points_to(self);
            },
            StrSearcherImpl::Byte(ref mut searcher) => {
                //@ open <StrSearcher<'a, 'b>>.own(t, s0);
                //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
                //@ str_bytes_facts('a, s0.haystack, hb);
                //@ str_bytes_facts('b, s0.needle, nb);
                let bytes = self.haystack.as_bytes();
                //@ open_points_to(searcher);
                if searcher.position >= bytes.len() {
                    //@ close_points_to(searcher);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close_match_own(t, std::option::Option::None);
                    return None;
                }
                //@ assert (*searcher).position |-> ?p0;
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ array_split_n(s0.haystack as *u8, s0.haystack.len(), p0);
                match memchr::memchr(searcher.b, &bytes[searcher.position..]) {
                    Some(i) => {
                        //@ produce_limits(i);
                        //@ nth_drop(i, p0, hb);
                        //@ utf8_ascii_next_boundary(hb, p0 + i);
                        //@ { array_join_n(s0.haystack as *u8, p0, s0.haystack.len() - p0); append_take_drop_n(hb, p0); }
                        //@ close_str_arr('a, s0.haystack, hb);
                        let pos = searcher.position + i;
                        searcher.position = pos + 1;
                        //@ close_points_to(searcher);
                        //@ close_enum_variant(&(*self).searcher);
                        //@ close_points_to(self);
                        //@ assert *self |-> ?s1;
                        //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                        //@ close_match_own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: pos, 1: pos + 1 }));
                        Some((pos, pos + 1))
                    }
                    None => {
                        //@ { array_join_n(s0.haystack as *u8, p0, s0.haystack.len() - p0); append_take_drop_n(hb, p0); }
                        //@ close_str_arr('a, s0.haystack, hb);
                        searcher.position = bytes.len();
                        //@ close_points_to(searcher);
                        //@ close_enum_variant(&(*self).searcher);
                        //@ close_points_to(self);
                        //@ assert *self |-> ?s1;
                        //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                        //@ close_match_own(t, std::option::Option::None);
                        None
                    }
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                //@ open <StrSearcher<'a, 'b>>.own(t, s0);
                //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
                //@ str_bytes_facts('a, s0.haystack, hb);
                //@ str_bytes_facts('b, s0.needle, nb);
                //@ open_points_to(searcher_1);
                let is_long = searcher.memory == usize::MAX;
                //@ match s0.searcher { StrSearcherImpl::TwoWay(tw0) => { two_way_ok_fwd(tw0, hb, nb); } StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => {} }
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ let qn = open_str_arr('b, s0.needle, nb, qb);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ close [qn]bytes(s0.needle as *u8, s0.needle.len(), nb);
                // write out `true` and `false` cases to encourage the compiler
                // to specialize the two cases separately.
                // Proof addition: see `next` above. Only lines are added here.
                unsafe {
                if is_long {
                    searcher.next::<MatchOnly>(
                        self.haystack.as_bytes(),
                        self.needle.as_bytes(),
                        true,
                    )
                } else {
                    searcher.next::<MatchOnly>(
                        self.haystack.as_bytes(),
                        self.needle.as_bytes(),
                        false,
                    )
                }
                }
                //@ { assert [_](<std::option::Option<(usize, usize)>>.tw_view)(?r, ?v); open [_]opt_view(r, v); match v { tw_match(ma, mb) => { utf8_match_boundaries(hb, nb, ma); } tw_reject(ra, rb) => { if rb != s0.haystack.len() { open [_]mo_early(true); } } } open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb); open [qn]bytes(s0.needle as *u8, s0.needle.len(), nb); close_str_arr('a, s0.haystack, hb); close_str_arr('b, s0.needle, nb); close_points_to(searcher_1); close_enum_variant(&(*self).searcher); close_points_to(self); assert *self |-> ?s1; { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); } }
            }
        }
    }
}

unsafe impl<'a, 'b> ReverseSearcher<'a> for StrSearcher<'a, 'b> {
    #[inline]
    fn next_back(&mut self) -> SearchStep
    /*@
    req thread_token(currentThread) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s0);
    @*/
    /*@
    ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s1) &*& <SearchStep>.own(currentThread, result) &*&
        s1.haystack == s0.haystack &*& s1.needle == s0.needle &*&
        [_]Hay('a, s0.haystack)(?hb) &*& step_ok(result, hb) == true;
    @*/
    //@ on_unwind_ens false;
    {
        //@ let t = currentThread;
        // 'b, the needle's lifetime, is alive during the call: VeriFast includes the function's own lifetime in it.
        //@ let qb = lifetime_token_trade(func_lft, 1/2, 'b);
        //@ open <StrSearcher<'a, 'b>>.own(t, s0);
        //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
        //@ str_bytes_facts('a, s0.haystack, hb);
        //@ str_bytes_facts('b, s0.needle, nb);
        //@ open_points_to(self);
        //@ open_enum_variant(&(*self).searcher);
        match self.searcher {
            StrSearcherImpl::Empty(ref mut searcher) => {
                //@ open_points_to(searcher);
                if searcher.is_finished {
                    //@ close_points_to(searcher);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                let is_match = searcher.is_match_bw;
                searcher.is_match_bw = !searcher.is_match_bw;
                let end = searcher.end;
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ array_split_n(s0.haystack as *u8, s0.haystack.len(), end);
                //@ utf8_take_boundary(hb, end);
                match self.haystack[..end].chars().next_back() {
                    _ if is_match => SearchStep::Match(end, end),
                    None => {
                        searcher.is_finished = true;
                        SearchStep::Done
                    }
                    Some(ch) => {
                        searcher.end -= ch.len_utf8();
                        //@ take_take_u8(end - char_len_utf8(ch), end, hb);
                        //@ utf8_valid_prefix_boundary(hb, end - char_len_utf8(ch));
                        SearchStep::Reject(searcher.end, end)
                    }
                }
                //@ { array_join_n(s0.haystack as *u8, end, s0.haystack.len() - end); append_take_drop_n(hb, end); close_str_arr('a, s0.haystack, hb); assert (*searcher).is_finished |-> ?fin &*& (*searcher).end |-> ?end1; close_points_to(searcher); close_enum_variant(&(*self).searcher); close_points_to(self); assert *self |-> ?s1; { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); } if is_match { close SearchStep_own(t, SearchStep::Match(end, end)); } else if fin { close SearchStep_own(t, SearchStep::Done); } else { close SearchStep_own(t, SearchStep::Reject(end1, end)); } }
            }
            StrSearcherImpl::Byte(ref mut searcher) => {
                //@ open_points_to(searcher_1);
                let end = searcher.end;
                if end == 0 {
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                let bytes = self.haystack.as_bytes();
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ bytes_open_at(s0.haystack as *u8, s0.haystack.len(), end_1 - 1);
                if bytes[end - 1] == searcher.b {
                    //@ bytes_close_at(s0.haystack as *u8, s0.haystack.len(), end_1 - 1, hb);
                    //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                    //@ close_str_arr('a, s0.haystack, hb);
                    searcher.end = end - 1;
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Match(end_1 - 1, end_1));
                    SearchStep::Match(end - 1, end)
                } else {
                    //@ bytes_close_at(s0.haystack as *u8, s0.haystack.len(), end_1 - 1, hb);
                    //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                    let start = self.haystack.floor_char_boundary(end - 1);
                    //@ close_str_arr('a, s0.haystack, hb);
                    searcher.end = start;
                    //@ close_points_to(searcher_1);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Reject(start, end_1));
                    SearchStep::Reject(start, end)
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                //@ open_points_to(searcher_2);
                if searcher.end == 0 {
                    //@ close_points_to(searcher_2);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close SearchStep_own(t, SearchStep::Done);
                    return SearchStep::Done;
                }
                let is_long = searcher.memory == usize::MAX;
                //@ match s0.searcher { StrSearcherImpl::TwoWay(tw0) => { two_way_ok_bwd(tw0, hb, nb); } StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => {} }
                //@ assert (*searcher_2).end |-> ?e0;
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ let qn = open_str_arr('b, s0.needle, nb, qb);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ close [qn]bytes(s0.needle as *u8, s0.needle.len(), nb);
                // Proof addition: `TwoWaySearcher::next_back` is `unsafe fn` in the
                // verified copy; this method carries its contract (C). Only lines are added here.
                unsafe {
                match searcher.next_back::<RejectAndMatch>(
                    self.haystack.as_bytes(),
                    self.needle.as_bytes(),
                    is_long,
                ) {
                    SearchStep::Reject(a, b) => {
                        //@ open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                        //@ assert (*searcher_2).memory_back |-> ?mb1 &*& (*searcher_2).period |-> ?per &*& [_](<SearchStep>.tw_view)(?r0, ?v0);
                        //@ open [_]step_view(r0, v0);
                        //@ if !is_long && mb1 != s0.needle.len() && a != e0 && a != 0 { tw_back_reject_boundary(hb, nb, a, per); }
                        // skip to previous char boundary
                        let a = self.haystack.floor_char_boundary(a);
                        searcher.end = cmp::min(a, searcher.end);
                        //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                        //@ leak SearchStep_own(t, _);
                        //@ close SearchStep_own(t, SearchStep::Reject(a_1, b));
                        SearchStep::Reject(a, b)
                    }
                    otherwise => otherwise,
                }
                }
                //@ { assert [_](<SearchStep>.tw_view)(?r, ?v); match v { tw_match(ma, mb) => { open [_]step_view(r, v); utf8_match_boundaries(hb, nb, ma); } tw_reject(ra, rb) => { open [_]step_view(r, v); } } open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb); open [qn]bytes(s0.needle as *u8, s0.needle.len(), nb); close_str_arr('a, s0.haystack, hb); close_str_arr('b, s0.needle, nb); close_points_to(searcher_2); close_enum_variant(&(*self).searcher); close_points_to(self); assert *self |-> ?s1; { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); } }
            }
        }
    }

    #[inline]
    fn next_match_back(&mut self) -> Option<(usize, usize)>
    /*@
    req thread_token(currentThread) &*& [?qa]lifetime_token('a) &*& *self |-> ?s0 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s0);
    @*/
    /*@
    ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*&
        <StrSearcher<'a, 'b>>.own(currentThread, s1) &*& <std::option::Option<(usize, usize)>>.own(currentThread, result) &*&
        s1.haystack == s0.haystack &*& s1.needle == s0.needle &*&
        [_]Hay('a, s0.haystack)(?hb) &*&
        match result {
            Option::None => true,
            Option::Some(p) => p.0 <= p.1 &*& p.1 <= length(hb) &*& is_char_boundary(hb, p.0) == true &*& is_char_boundary(hb, p.1) == true
        };
    @*/
    //@ on_unwind_ens thread_token(currentThread) &*& [qa]lifetime_token('a) &*& *self |-> ?s1 &*& <StrSearcher<'a,'b>>.own(currentThread,s1);
    {
        //@ let t = currentThread;
        // 'b, the needle's lifetime, is alive during the call: VeriFast includes the function's own lifetime in it.
        //@ let qb = lifetime_token_trade(func_lft, 1/2, 'b);
        //@ open_points_to(self);
        // The Empty arm enters its loop with the enum whole and C closed (see `next_match`).
        //@ match s0.searcher { StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => { open_enum_variant(&(*self).searcher); } StrSearcherImpl::TwoWay(tw0) => { open_enum_variant(&(*self).searcher); } }
        match self.searcher {
            StrSearcherImpl::Empty(..) => loop {
                /*@
                inv thread_token(t) &*& [qa]lifetime_token('a) &*& [qb]lifetime_token('b) &*& close_lifetime_trade_token(qb, 'b, 1/2, func_lft) &*&
                    (*self).haystack |-> s0.haystack &*& (*self).needle |-> s0.needle &*& (*self).searcher |-> ?si &*&
                    struct_StrSearcher_padding(self) &*&
                    <StrSearcher<'a, 'b>>.own(t, StrSearcher::<'a, 'b> { haystack: s0.haystack, needle: s0.needle, searcher: si });
                @*/
                //@ close_points_to(self);
                match self.next_back() {
                    SearchStep::Match(a, b) => return Some((a, b))/*@ { lifetime_token_trade_back(qb, 'b); leak SearchStep_own(t, _); close_match_own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b })); } @*/,
                    SearchStep::Done => return None/*@ { lifetime_token_trade_back(qb, 'b); leak SearchStep_own(t, _); close_match_own(t, std::option::Option::None); } @*/,
                    SearchStep::Reject(..) => {}
                }
                //@ leak SearchStep_own(t, _);
                //@ open_points_to(self);
            },
            StrSearcherImpl::Byte(ref mut searcher) => {
                //@ open <StrSearcher<'a, 'b>>.own(t, s0);
                //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
                //@ str_bytes_facts('a, s0.haystack, hb);
                //@ str_bytes_facts('b, s0.needle, nb);
                //@ open_points_to(searcher);
                if searcher.end == 0 {
                    //@ close_points_to(searcher);
                    //@ close_enum_variant(&(*self).searcher);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?s1;
                    //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                    //@ close_match_own(t, std::option::Option::None);
                    return None;
                }
                let bytes = self.haystack.as_bytes();
                //@ assert (*searcher).end |-> ?e0;
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ array_split_n(s0.haystack as *u8, s0.haystack.len(), e0);
                match memchr::memrchr(searcher.b, &bytes[..searcher.end]) {
                    Some(i) => {
                        //@ produce_limits(i);
                        //@ nth_take(i, e0, hb);
                        //@ utf8_ascii_next_boundary(hb, i);
                        //@ { array_join_n(s0.haystack as *u8, e0, s0.haystack.len() - e0); append_take_drop_n(hb, e0); }
                        //@ close_str_arr('a, s0.haystack, hb);
                        searcher.end = i;
                        //@ close_points_to(searcher);
                        //@ close_enum_variant(&(*self).searcher);
                        //@ close_points_to(self);
                        //@ assert *self |-> ?s1;
                        //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                        //@ close_match_own(t, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: i, 1: i + 1 }));
                        Some((i, i + 1))
                    }
                    None => {
                        //@ { array_join_n(s0.haystack as *u8, e0, s0.haystack.len() - e0); append_take_drop_n(hb, e0); }
                        //@ close_str_arr('a, s0.haystack, hb);
                        searcher.end = 0;
                        //@ close_points_to(searcher);
                        //@ close_enum_variant(&(*self).searcher);
                        //@ close_points_to(self);
                        //@ assert *self |-> ?s1;
                        //@ { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); }
                        //@ close_match_own(t, std::option::Option::None);
                        None
                    }
                }
            }
            StrSearcherImpl::TwoWay(ref mut searcher) => {
                //@ open <StrSearcher<'a, 'b>>.own(t, s0);
                //@ assert [_]str_bytes('a, s0.haystack, ?hb) &*& [_]str_bytes('b, s0.needle, ?nb);
                //@ str_bytes_facts('a, s0.haystack, hb);
                //@ str_bytes_facts('b, s0.needle, nb);
                //@ open_points_to(searcher_1);
                let is_long = searcher.memory == usize::MAX;
                //@ match s0.searcher { StrSearcherImpl::TwoWay(tw0) => { two_way_ok_bwd(tw0, hb, nb); } StrSearcherImpl::Empty(e0) => {} StrSearcherImpl::Byte(b0) => {} }
                //@ let qp = open_str_arr('a, s0.haystack, hb, qa);
                //@ let qn = open_str_arr('b, s0.needle, nb, qb);
                //@ close [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb);
                //@ close [qn]bytes(s0.needle as *u8, s0.needle.len(), nb);
                // write out `true` and `false`, like `next_match`
                // Proof addition: see `next_back`. Only lines are added here.
                unsafe {
                if is_long {
                    searcher.next_back::<MatchOnly>(
                        self.haystack.as_bytes(),
                        self.needle.as_bytes(),
                        true,
                    )
                } else {
                    searcher.next_back::<MatchOnly>(
                        self.haystack.as_bytes(),
                        self.needle.as_bytes(),
                        false,
                    )
                }
                }
                //@ { assert [_](<std::option::Option<(usize, usize)>>.tw_view)(?r, ?v); open [_]opt_view(r, v); match v { tw_match(ma, mb) => { utf8_match_boundaries(hb, nb, ma); } tw_reject(ra, rb) => { if ra != 0 { open [_]mo_early(true); } } } open [qp]bytes(s0.haystack as *u8, s0.haystack.len(), hb); open [qn]bytes(s0.needle as *u8, s0.needle.len(), nb); close_str_arr('a, s0.haystack, hb); close_str_arr('b, s0.needle, nb); close_points_to(searcher_1); close_enum_variant(&(*self).searcher); close_points_to(self); assert *self |-> ?s1; { close <StrSearcher<'a, 'b>>.own(t, s1); close Hay('a, s0.haystack)(hb); leak Hay('a, s0.haystack)(hb); lifetime_token_trade_back(qb, 'b); } }
            }
        }
    }
}

/// The internal state of the two-way substring search algorithm.
#[derive(Clone, Debug)]
struct TwoWaySearcher {
    // constants
    /// critical factorization index
    crit_pos: usize,
    /// critical factorization index for reversed needle
    crit_pos_back: usize,
    period: usize,
    /// `byteset` is an extension (not part of the two way algorithm);
    /// it's a 64-bit "fingerprint" where each set bit `j` corresponds
    /// to a (byte & 63) == j present in the needle.
    byteset: u64,

    // variables
    position: usize,
    end: usize,
    /// index into needle before which we have already matched
    memory: usize,
    /// index into needle after which we have already matched
    memory_back: usize,
}

/*@

// ---------------------------------------------------------------------------------------------
// The invariant C. TwoWaySearcher part (constants and mode); n = |needle|, nb = needle bytes.
// The facts marked OWED are what match soundness (hence boundary safety of Match) needs; `new`
// establishes them (see tw_short_owed).
// ---------------------------------------------------------------------------------------------

// TwoWaySearcher is private and holds only integers; the invariant C is carried by StrSearcher's own.
pred <TwoWaySearcher>.own(t, tw) = true;

// Shared TwoWaySearcher: read access to all fields, as for a simple type (RustBelt).
// Needed for `self.byteset_contains(..)`'s `&self`; without a definition the share is opaque.
// The struct is frozen while shared (no interior mutability), so the share is a fractured borrow of
// the whole struct's points-to at one value. It does not depend on the thread.
pred <TwoWaySearcher>.share(k, t, l) = [_]exists::<TwoWaySearcher>(?tw) &*& [_]frac_borrow(k, mk_points_to(l, tw));

lem TwoWaySearcher_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *TwoWaySearcher)
    req lifetime_inclusion(k1, k) == true &*& [_]TwoWaySearcher_share(k, t, l);
    ens [_]TwoWaySearcher_share(k1, t, l);
{
    open TwoWaySearcher_share(k, t, l);
    assert [_]exists::<TwoWaySearcher>(?tw);
    frac_borrow_mono(k, k1, mk_points_to(l, tw));
    close TwoWaySearcher_share(k1, t, l);
    leak TwoWaySearcher_share(k1, t, l);
}

lem TwoWaySearcher_sync(k: lifetime_t, t: thread_id_t, t1: thread_id_t, l: *TwoWaySearcher)
    req [_]TwoWaySearcher_share(k, t, l);
    ens [_]TwoWaySearcher_share(k, t1, l);
{
    open TwoWaySearcher_share(k, t, l);
    close TwoWaySearcher_share(k, t1, l);
    leak TwoWaySearcher_share(k, t1, l);
}

lem TwoWaySearcher_share_full(k: lifetime_t, t: thread_id_t, l: *TwoWaySearcher)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, TwoWaySearcher_full_borrow_content(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]TwoWaySearcher_share(k, t, l);
{
    open_full_borrow_strong_m_(k, TwoWaySearcher_full_borrow_content(t, l));
    open TwoWaySearcher_full_borrow_content(t, l)();
    assert *l |-> ?tw;
    open TwoWaySearcher_own(t, tw);
    close mk_points_to::<TwoWaySearcher>(l, tw)();
    produce_lem_ptr_chunk restore_full_borrow_(True, mk_points_to(l, tw), TwoWaySearcher_full_borrow_content(t, l))() {
        open mk_points_to::<TwoWaySearcher>(l, tw)();
        close TwoWaySearcher_own(t, tw);
        close TwoWaySearcher_full_borrow_content(t, l)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_into_frac_m(k, mk_points_to(l, tw));
    close exists::<TwoWaySearcher>(tw);
    leak exists::<TwoWaySearcher>(tw);
    close TwoWaySearcher_share(k, t, l);
    leak TwoWaySearcher_share(k, t, l);
}

// Proof obligation for `&*self` reborrows of a shared TwoWaySearcher (read-only: no interior mutability).
lem init_ref_TwoWaySearcher(p: *TwoWaySearcher)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]TwoWaySearcher_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]TwoWaySearcher_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open TwoWaySearcher_share(k, t, x);
    assert [_]exists::<TwoWaySearcher>(?tw);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, tw), q);
    open [?fr]mk_points_to::<TwoWaySearcher>(x, tw)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<TwoWaySearcher>(p, tw)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> tw);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<TwoWaySearcher>(Ctx, fr, mk_points_to(p, tw), p, mk_points_to(x, tw))() {
            open Ctx();
            open [fr/2]mk_points_to::<TwoWaySearcher>(p, tw)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<TwoWaySearcher>(x, tw)();
        } {
            close_frac_borrow_for_init_ref_lemma::<TwoWaySearcher>();
        }
    }
    close TwoWaySearcher_share(k, t, p);
    leak TwoWaySearcher_share(k, t, p);
}

fix tw_consts_ok(tw: TwoWaySearcher, n: i32) -> bool {
    1 <= tw.period && tw.period <= n &&
    0 <= tw.crit_pos && tw.crit_pos < n &&
    0 <= tw.crit_pos_back && tw.crit_pos_back <= n &&
    if tw.memory == usize_max_() {
        tw.memory_back == usize_max_() &&
        1 <= tw.crit_pos && tw.crit_pos_back == tw.crit_pos &&
        tw.period == (if tw.crit_pos < n - tw.crit_pos { n - tw.crit_pos } else { tw.crit_pos }) + 1
    } else {
        0 <= tw.memory && tw.memory <= n - tw.period &&
        0 <= tw.memory_back && tw.memory_back <= n
    }
}

// OWED (short period): the needle has period `period`, and both factorizations are critical
// enough for the remembered-prefix / remembered-suffix shifts.
fix tw_short_owed(tw: TwoWaySearcher, nb: list<u8>) -> bool {
    tw.memory == usize_max_() ||
    is_period(nb, tw.period) && tw.crit_pos < tw.period && length(nb) - tw.crit_pos_back < tw.period
}

// ---------------------------------------------------------------------------------------------
// The invariant C on StrSearcher: its type invariant, as the struct's `own` predicate.
// h = |haystack|, hb = haystack bytes.
// ---------------------------------------------------------------------------------------------

fix empty_ok(e: EmptyNeedle, hb: list<u8>) -> bool {
    e.position <= length(hb) && e.end <= length(hb) &&
    is_char_boundary(hb, e.position) && is_char_boundary(hb, e.end)
}

fix byte_ok(bn: ByteNeedle, hb: list<u8>, nb: list<u8>) -> bool {
    nb == cons(bn.b, nil) && bn.b <= 0x7F &&
    bn.position <= length(hb) && bn.end <= length(hb) &&
    is_char_boundary(hb, bn.position) && is_char_boundary(hb, bn.end)
}

// Remembered prefix (forward) and suffix (backward), short period only.
// The middle disjuncts say "the window no longer fits": `next`'s exhausted path sets
// `position = h` and keeps `memory`; `next_back`'s sets `end = 0` and keeps `memory_back`. From such a
// state the first `haystack.get` of every later call returns None again (it reads index
// `position + n - 1`, resp. `end.wrapping_sub(n)`), so `memory`/`memory_back` is never read again.
fix tw_remembered(tw: TwoWaySearcher, hb: list<u8>, nb: list<u8>) -> bool {
    tw.memory == usize_max_() ||
    (tw.memory == 0 ||
     length(hb) < tw.position + length(nb) ||
     tw.position + tw.memory <= length(hb) && take(tw.memory, drop(tw.position, hb)) == take(tw.memory, nb)) &&
    (tw.memory_back == length(nb) ||
     tw.end < length(nb) ||
     length(nb) <= tw.end &&
     drop(tw.end - length(nb) + tw.memory_back, take(tw.end, hb)) == drop(tw.memory_back, nb))
}

fix two_way_ok(tw: TwoWaySearcher, hb: list<u8>, nb: list<u8>) -> bool {
    2 <= length(nb) && tw_consts_ok(tw, length(nb)) &&
    tw.position <= length(hb) && tw.end <= length(hb) &&
    is_char_boundary(hb, tw.position) && is_char_boundary(hb, tw.end) &&
    tw_remembered(tw, hb, nb) &&
    tw_short_owed(tw, nb)
}

fix searcher_ok(si: StrSearcherImpl, hb: list<u8>, nb: list<u8>) -> bool {
    match si {
        StrSearcherImpl::Empty(e) => nb == nil && empty_ok(e, hb),
        StrSearcherImpl::Byte(bn) => byte_ok(bn, hb, nb),
        StrSearcherImpl::TwoWay(tw) => two_way_ok(tw, hb, nb)
    }
}

// C, as StrSearcher's type invariant, in full.
pred<'a, 'b> <StrSearcher<'a, 'b>>.own(t, s) =
    [_]str_bytes('a, s.haystack, ?hb) &*& [_]str_bytes('b, s.needle, ?nb) &*&
    searcher_ok(s.searcher, hb, nb) == true;


// Shared native object: retain the exact object value, read access and its invariant.
pred<'a, 'b> <StrSearcher<'a, 'b>>.share(k, t, l) =
    [_]exists::<StrSearcher<'a, 'b>>(?s) &*& [_]frac_borrow(k, mk_points_to(l, s)) &*&
    [_]StrSearcher_own::<'a, 'b>(t, s);


lem StrSearcher_share_mono<'a, 'b>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *StrSearcher<'a, 'b>)
    req lifetime_inclusion(k1, k) == true &*& [_]StrSearcher_share::<'a, 'b>(k, t, l);
    ens [_]StrSearcher_share::<'a, 'b>(k1, t, l);
{
    open StrSearcher_share::<'a, 'b>(k, t, l);
    assert [_]exists::<StrSearcher<'a, 'b>>(?s);
    frac_borrow_mono(k, k1, mk_points_to(l, s));
    close StrSearcher_share::<'a, 'b>(k1, t, l);
    leak StrSearcher_share::<'a, 'b>(k1, t, l);
}

lem StrSearcher_sync<'a, 'b>(t1: thread_id_t)
    req [_]StrSearcher_share::<'a, 'b>(?k, ?t, ?l);
    ens [_]StrSearcher_share::<'a, 'b>(k, t1, l);
{
    open StrSearcher_share::<'a, 'b>(k, t, l);
    assert [_]exists::<StrSearcher<'a, 'b>>(?s);
    open StrSearcher_own::<'a, 'b>(t, s);
    close StrSearcher_own::<'a, 'b>(t1, s);
    leak StrSearcher_own::<'a, 'b>(t1, s);
    close StrSearcher_share::<'a, 'b>(k, t1, l);
    leak StrSearcher_share::<'a, 'b>(k, t1, l);
}

lem StrSearcher_share_full<'a, 'b>(k: lifetime_t, t: thread_id_t, l: *StrSearcher<'a, 'b>)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, StrSearcher_full_borrow_content::<'a, 'b>(t, l));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]StrSearcher_share::<'a, 'b>(k, t, l);
{
    open_full_borrow_strong_m_(k, StrSearcher_full_borrow_content::<'a, 'b>(t, l));
    open StrSearcher_full_borrow_content::<'a, 'b>(t, l)();
    assert *l |-> ?s;
    open StrSearcher_own::<'a, 'b>(t, s);
    close StrSearcher_own::<'a, 'b>(t, s);
    leak StrSearcher_own::<'a, 'b>(t, s);
    close mk_points_to::<StrSearcher<'a, 'b>>(l, s)();
    {
    pred OwnCtx() = [_]StrSearcher_own::<'a, 'b>(t, s);
    produce_lem_ptr_chunk restore_full_borrow_(OwnCtx, mk_points_to(l, s), StrSearcher_full_borrow_content::<'a, 'b>(t, l))() {
        open OwnCtx();
        open mk_points_to::<StrSearcher<'a, 'b>>(l, s)();
        open StrSearcher_own::<'a, 'b>(t, s);
        close StrSearcher_own::<'a, 'b>(t, s);
        close StrSearcher_full_borrow_content::<'a, 'b>(t, l)();
    } {
        close OwnCtx();
        close_full_borrow_strong_m_();
    }
    }
    full_borrow_into_frac_m(k, mk_points_to(l, s));
    close exists::<StrSearcher<'a, 'b>>(s);
    leak exists::<StrSearcher<'a, 'b>>(s);
    close StrSearcher_share::<'a, 'b>(k, t, l);
    leak StrSearcher_share::<'a, 'b>(k, t, l);
}

lem init_ref_StrSearcher<'a, 'b>(p: *StrSearcher<'a, 'b>)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]StrSearcher_share::<'a, 'b>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]StrSearcher_share::<'a, 'b>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open StrSearcher_share::<'a, 'b>(k, t, x);
    assert [_]exists::<StrSearcher<'a, 'b>>(?s);
    open_frac_borrow_for_init_ref_lemma(mk_points_to(x, s), q);
    open [?fr]mk_points_to::<StrSearcher<'a, 'b>>(x, s)();
    init_ref_readonly(p, 1/2);
    close [fr/2]mk_points_to::<StrSearcher<'a, 'b>>(p, s)();
    {
        pred Ctx() = ref_readonly_end_token(p, x, fr/2) &*& [fr/2](*x |-> s);
        close Ctx();
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<StrSearcher<'a, 'b>>(Ctx, fr, mk_points_to(p, s), p, mk_points_to(x, s))() {
            open Ctx();
            open [fr/2]mk_points_to::<StrSearcher<'a, 'b>>(p, s)();
            end_ref_readonly(p);
            close [fr]mk_points_to::<StrSearcher<'a, 'b>>(x, s)();
        } {
            close_frac_borrow_for_init_ref_lemma::<StrSearcher<'a, 'b>>();
        }
    }
    close StrSearcher_share::<'a, 'b>(k, t, p);
    leak StrSearcher_share::<'a, 'b>(k, t, p);
}

fix StrSearcher_hay<'a, 'b>(s: StrSearcher<'a, 'b>) -> pred(list<u8>) { Hay('a, s.haystack) }
type_pred_def for<'a, 'b> <StrSearcher<'a, 'b>>.hay = StrSearcher_hay::<'a, 'b>;

// The variants' payloads hold only integers and booleans; C is carried by StrSearcher's own.
pred <EmptyNeedle>.own(t, e) = true;
pred <ByteNeedle>.own(t, bn) = true;

lem close_StrSearcherImpl_own(t: thread_id_t, si: StrSearcherImpl)
    req true;
    ens <StrSearcherImpl>.own(t, si);
{
    match si {
        StrSearcherImpl::Empty(e) => { close EmptyNeedle_own(t, e); }
        StrSearcherImpl::Byte(bn) => { close ByteNeedle_own(t, bn); }
        StrSearcherImpl::TwoWay(tw) => { close TwoWaySearcher_own(t, tw); }
    }
    close <StrSearcherImpl>.own(t, si);
}

lem StrSearcher_drop<'a, 'b>()
    req StrSearcher_own::<'a, 'b>(?_t, ?_v);
    ens <StrSearcherImpl>.own(_t, _v.searcher);
{
    open <StrSearcher<'a, 'b>>.own(_t, _v);
    close_StrSearcherImpl_own(_t, _v.searcher);
}

// The variance generator preserves lifetime-free, parameter-free enum fields
// directly. This checks native ownership monotonicity without an assumed
// enum upcast identity. Tool delta and attribution are recorded separately.
lem StrSearcher_own_mono<'a0, 'a1, 'b0, 'b1>()
    req StrSearcher_own::<'a0, 'b0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& lifetime_inclusion('b1, 'b0) == true;
    ens StrSearcher_own::<'a1, 'b1>(t, StrSearcher::<'a1, 'b1> { haystack: v.haystack, needle: v.needle, searcher: v.searcher });
{
    open <StrSearcher<'a0, 'b0>>.own(t, v);
    assert [_]str_bytes('a0, v.haystack, ?hb) &*& [_]str_bytes('b0, v.needle, ?nb);
    str_bytes_mono('a0, 'a1, v.haystack, hb);
    str_bytes_mono('b0, 'b1, v.needle, nb);
    close <StrSearcher<'a1, 'b1>>.own(t, StrSearcher::<'a1, 'b1> { haystack: v.haystack, needle: v.needle, searcher: v.searcher });
}

lem StrSearcher_own_mono_fields<'a0, 'a1, 'b0, 'b1>()
    req StrSearcher_own::<'a0, 'b0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true &*& lifetime_inclusion('b1, 'b0) == true;
    ens StrSearcher_own::<'a1, 'b1>(t, StrSearcher::<'a1, 'b1> { haystack: v.haystack, needle: v.needle, searcher: v.searcher });
{
    open <StrSearcher<'a0, 'b0>>.own(t, v);
    assert [_]str_bytes('a0, v.haystack, ?hb) &*& [_]str_bytes('b0, v.needle, ?nb);
    str_bytes_mono('a0, 'a1, v.haystack, hb);
    str_bytes_mono('b0, 'b1, v.needle, nb);
    close <StrSearcher<'a1, 'b1>>.own(t, StrSearcher::<'a1, 'b1> { haystack: v.haystack, needle: v.needle, searcher: v.searcher });
}

lem StrSearcher_share_upcast<'a0, 'a1, 'b0, 'b1>(k: lifetime_t, t: thread_id_t, l: *StrSearcher<'a0, 'b0>)
    req [_]StrSearcher_share::<'a0, 'b0>(k, t, l) &*& lifetime_inclusion('a1, 'a0) == true &*& lifetime_inclusion('b1, 'b0) == true &*& is_subtype_of::<StrSearcher<'a0, 'b0>, StrSearcher<'a1, 'b1>>() == true;
    ens [_]StrSearcher_share::<'a1, 'b1>(k, t, l as *StrSearcher<'a1, 'b1>);
{
    open StrSearcher_share::<'a0, 'b0>(k, t, l);
    assert [_]exists::<StrSearcher<'a0, 'b0>>(?s);
    let s1 = upcast::<StrSearcher<'a0, 'b0>, StrSearcher<'a1, 'b1>>(s);
    StrSearcher_upcast::<'a0, 'a1, 'b0, 'b1>(s);
    open StrSearcher_own::<'a0, 'b0>(t, s);
    close StrSearcher_own::<'a0, 'b0>(t, s);
    StrSearcher_own_mono::<'a0, 'a1, 'b0, 'b1>();
    leak StrSearcher_own::<'a1, 'b1>(t, s1);
    let l1 = l as *StrSearcher<'a1, 'b1>;
    produce_lem_ptr_chunk implies_frac(mk_points_to(l, s), mk_points_to(l1, s1))() {
        open [?f]mk_points_to::<StrSearcher<'a0, 'b0>>(l, s)();
        points_to_upcast::<StrSearcher<'a0, 'b0>, StrSearcher<'a1, 'b1>>(l);
        close [f]mk_points_to::<StrSearcher<'a1, 'b1>>(l1, s1)();
    } {
        produce_lem_ptr_chunk implies_frac(mk_points_to(l1, s1), mk_points_to(l, s))() {
            open [?f]mk_points_to::<StrSearcher<'a1, 'b1>>(l1, s1)();
            points_to_downcast::<StrSearcher<'a0, 'b0>, StrSearcher<'a1, 'b1>>(l, s);
            close [f]mk_points_to::<StrSearcher<'a0, 'b0>>(l, s)();
        } {
            frac_borrow_implies(k, mk_points_to(l, s), mk_points_to(l1, s1));
        }
    }
    close exists::<StrSearcher<'a1, 'b1>>(s1);
    leak exists::<StrSearcher<'a1, 'b1>>(s1);
    close StrSearcher_share::<'a1, 'b1>(k, t, l1);
    leak StrSearcher_share::<'a1, 'b1>(k, t, l1);
}


@*/

/*
    This is the Two-Way search algorithm, which was introduced in the paper:
    Crochemore, M., Perrin, D., 1991, Two-way string-matching, Journal of the ACM 38(3):651-675.

    Here's some background information.

    A *word* is a string of symbols. The *length* of a word should be a familiar
    notion, and here we denote it for any word x by |x|.
    (We also allow for the possibility of the *empty word*, a word of length zero).

    If x is any non-empty word, then an integer p with 0 < p <= |x| is said to be a
    *period* for x iff for all i with 0 <= i <= |x| - p - 1, we have x[i] == x[i+p].
    For example, both 1 and 2 are periods for the string "aa". As another example,
    the only period of the string "abcd" is 4.

    We denote by period(x) the *smallest* period of x (provided that x is non-empty).
    This is always well-defined since every non-empty word x has at least one period,
    |x|. We sometimes call this *the period* of x.

    If u, v and x are words such that x = uv, where uv is the concatenation of u and
    v, then we say that (u, v) is a *factorization* of x.

    Let (u, v) be a factorization for a word x. Then if w is a non-empty word such
    that both of the following hold

      - either w is a suffix of u or u is a suffix of w
      - either w is a prefix of v or v is a prefix of w

    then w is said to be a *repetition* for the factorization (u, v).

    Just to unpack this, there are four possibilities here. Let w = "abc". Then we
    might have:

      - w is a suffix of u and w is a prefix of v. ex: ("lolabc", "abcde")
      - w is a suffix of u and v is a prefix of w. ex: ("lolabc", "ab")
      - u is a suffix of w and w is a prefix of v. ex: ("bc", "abchi")
      - u is a suffix of w and v is a prefix of w. ex: ("bc", "a")

    Note that the word vu is a repetition for any factorization (u,v) of x = uv,
    so every factorization has at least one repetition.

    If x is a string and (u, v) is a factorization for x, then a *local period* for
    (u, v) is an integer r such that there is some word w such that |w| = r and w is
    a repetition for (u, v).

    We denote by local_period(u, v) the smallest local period of (u, v). We sometimes
    call this *the local period* of (u, v). Provided that x = uv is non-empty, this
    is well-defined (because each non-empty word has at least one factorization, as
    noted above).

    It can be proven that the following is an equivalent definition of a local period
    for a factorization (u, v): any positive integer r such that x[i] == x[i+r] for
    all i such that |u| - r <= i <= |u| - 1 and such that both x[i] and x[i+r] are
    defined. (i.e., i > 0 and i + r < |x|).

    Using the above reformulation, it is easy to prove that

        1 <= local_period(u, v) <= period(uv)

    A factorization (u, v) of x such that local_period(u,v) = period(x) is called a
    *critical factorization*.

    The algorithm hinges on the following theorem, which is stated without proof:

    **Critical Factorization Theorem** Any word x has at least one critical
    factorization (u, v) such that |u| < period(x).

    The purpose of maximal_suffix is to find such a critical factorization.

    If the period is short, compute another factorization x = u' v' to use
    for reverse search, chosen instead so that |v'| < period(x).

*/

/*@

// ---------------------------------------------------------------------------------------------
// TwoWaySearcher::next. The forward state that `next` keeps: C's TwoWay part
// restricted to what `next` reads and writes, without the char-boundary facts (StrSearcher's
// methods restore those: a Reject's end is walked to a boundary, a Match lands on one).
// c = crit_pos, per = period, p = position, m = memory, lp = long_period (StrSearcher passes
// `memory == usize::MAX`). In the short case it uses C's OWED facts as hypotheses.
// ---------------------------------------------------------------------------------------------

fix tw_fwd_ok(c: i32, per: i32, p: i32, m: i32, lp: bool, hb: list<u8>, nb: list<u8>) -> bool {
    1 <= length(nb) && 0 <= c && c < length(nb) && 1 <= per && per <= length(nb) &&
    0 <= p && p <= length(hb) &&
    if lp { m == usize_max_() } else {
        0 <= m && m <= length(nb) - per &&
        is_period(nb, per) && c < per &&
        (m == 0 || length(hb) < p + length(nb) || p + m <= length(hb) && take(m, drop(p, hb)) == take(m, nb))
    }
}

// C's forward part gives `next`'s precondition, in both cases.
lem two_way_ok_fwd(tw: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req two_way_ok(tw, hb, nb) == true;
    ens tw_fwd_ok(tw.crit_pos, tw.period, tw.position, tw.memory, tw.memory == usize_max_(), hb, nb) == true;
{
}

// `next`'s exhausted (None) path keeps C. The get at `position + n - 1` failed, so
// `h < position + n`; `next` sets position := h (tw2) and leaves everything else.
lem tw_remembered_next_none(tw: TwoWaySearcher, tw2: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req tw_remembered(tw, hb, nb) == true &*& 1 <= length(nb) &*& length(hb) < tw.position + length(nb) &*&
        tw2.position == length(hb) &*& tw2.memory == tw.memory &*&
        tw2.end == tw.end &*& tw2.memory_back == tw.memory_back;
    ens tw_remembered(tw2, hb, nb) == true;
{
}

// `next_back`'s right-part mismatch sets end -= period, memory_back := period and
// re-enters 'search. When the shifted window starts before the haystack (end - period < n), n <= end is
// false at that re-entry, and memory_back == n holds only if period == n; the
// next get then fails and the None path below keeps (end = 0, memory_back = period). This is where
// the backward disjunct `end < n` is needed.
lem tw_remembered_next_back_shift_out(tw: TwoWaySearcher, tw2: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req tw_remembered(tw, hb, nb) == true &*& tw.memory != usize_max_() &*&
        1 <= tw.period &*& tw.period <= length(nb) &*& length(nb) <= tw.end &*&
        tw2.end == tw.end - tw.period &*& tw2.end < length(nb) &*& tw2.memory_back == tw.period &*&
        tw2.position == tw.position &*& tw2.memory == tw.memory;
    ens tw_remembered(tw2, hb, nb) == true;
{
}

// `next_back`'s exhausted path keeps C. The get at `end.wrapping_sub(n)` failed, so
// `end < n` (end <= h); `next_back` sets end := 0 (tw2) and leaves everything else.
// (A pre-state with memory_back == period is reachable: it comes
// from the shift above.)
lem tw_remembered_next_back_none(tw: TwoWaySearcher, tw2: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req tw_remembered(tw, hb, nb) == true &*& 1 <= length(nb) &*& tw.end < length(nb) &*&
        tw2.end == 0 &*& tw2.memory_back == tw.memory_back &*&
        tw2.position == tw.position &*& tw2.memory == tw.memory;
    ens tw_remembered(tw2, hb, nb) == true;
{
}

// The middle disjuncts do not weaken what `next`/`next_back` read. Once the get succeeds
// (`position + n <= h`, resp. `n <= end`), C gives the remembered prefix/suffix.
lem tw_remembered_live(tw: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req tw_remembered(tw, hb, nb) == true &*& tw.memory != usize_max_();
    ens
        (if tw.position + length(nb) <= length(hb) {
            tw.memory == 0 ||
            tw.position + tw.memory <= length(hb) && take(tw.memory, drop(tw.position, hb)) == take(tw.memory, nb)
        } else { true }) == true &*&
        (if length(nb) <= tw.end {
            tw.memory_back == length(nb) ||
            drop(tw.end - length(nb) + tw.memory_back, take(tw.end, hb)) == drop(tw.memory_back, nb)
        } else { true }) == true;
{
}

// Where `next`'s right-part scan starts.
fix tw_right_start(c: i32, m: i32, lp: bool) -> i32 { if lp { c } else if c < m { m } else { c } }

// xs[a..b]
fix seg(xs: list<u8>, a: i32, b: i32) -> list<u8> { take(b - a, drop(a, xs)) }

lem bytes_length(l: *u8, n: usize)
    req [?f]bytes(l, n, ?bs) &*& 0 <= n;
    ens [f]bytes(l, n, bs) &*& length(bs) == n;
{
    open bytes(l, n, bs);
    close [f]bytes(l, n, bs);
}

// Read access to byte i of a `bytes` chunk, and back.
lem bytes_open_at(l: *u8, n: usize, i: i32)
    req [?f]bytes(l, n, ?bs) &*& 0 <= i &*& i < n;
    ens [f]l[..i] |-> take(i, bs) &*& [f](*(l + i) |-> nth(i, bs)) &*& [f](l + i + 1)[..n - i - 1] |-> drop(i + 1, bs) &*& length(bs) == n;
{
    open bytes(l, n, bs);
    array_split_n(l, n, i);
    drop_n_plus_one(i, bs);
    open array::<u8>(l + i, n - i, drop(i, bs));
}

lem bytes_close_at(l: *u8, n: usize, i: i32, bs: list<u8>)
    req [?f]l[..i] |-> take(i, bs) &*& [f](*(l + i) |-> nth(i, bs)) &*& [f](l + i + 1)[..n - i - 1] |-> drop(i + 1, bs) &*&
        0 <= i &*& i < n &*& length(bs) == n;
    ens [f]bytes(l, n, bs);
{
    close [f]array::<u8>(l + i, n - i, cons(nth(i, bs), drop(i + 1, bs)));
    array_join_n(l, i, n - i);
    drop_n_plus_one(i, bs);
    append_take_drop_n(bs, i);
    close [f]bytes(l, n, bs);
}

lem drop_drop_u8(i: i32, j: i32, xs: list<u8>)
    req 0 <= i &*& 0 <= j;
    ens drop(i, drop(j, xs)) == drop(i + j, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if j != 0 { drop_drop_u8(i, j - 1, xs0); } }
    }
}

lem take_take_u8(i: i32, j: i32, xs: list<u8>)
    req 0 <= i &*& i <= j;
    ens take(i, take(j, xs)) == take(i, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if i != 0 { take_take_u8(i - 1, j - 1, xs0); } }
    }
}

lem drop_take_u8(i: i32, j: i32, xs: list<u8>)
    req 0 <= i &*& i <= j;
    ens drop(i, take(j, xs)) == take(j - i, drop(i, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => { if i != 0 { drop_take_u8(i - 1, j - 1, xs0); } }
    }
}

lem take_split_u8(i: i32, j: i32, xs: list<u8>)
    req 0 <= i &*& 0 <= j;
    ens take(i + j, xs) == append(take(i, xs), take(j, drop(i, xs)));
{
    match xs {
        nil => {}
        cons(x, xs0) => { if i != 0 { take_split_u8(i - 1, j, xs0); } }
    }
}

lem seg_split(xs: list<u8>, a: i32, b: i32, d: i32)
    req 0 <= a &*& a <= b &*& b <= d;
    ens seg(xs, a, d) == append(seg(xs, a, b), seg(xs, b, d));
{
    take_split_u8(b - a, d - b, drop(a, xs));
    drop_drop_u8(b - a, a, xs);
}

lem seg_sub(xs: list<u8>, a: i32, b: i32, a1: i32, b1: i32)
    req 0 <= a &*& a <= a1 &*& a1 <= b1 &*& b1 <= b;
    ens seg(xs, a1, b1) == take(b1 - a1, drop(a1 - a, seg(xs, a, b)));
{
    drop_take_u8(a1 - a, b - a, drop(a, xs));
    drop_drop_u8(a1 - a, a, xs);
    take_take_u8(b1 - a1, b - a1, drop(a1, xs));
}

lem seg_one(xs: list<u8>, a: i32)
    req 0 <= a &*& a < length(xs);
    ens seg(xs, a, a + 1) == cons(nth(a, xs), nil);
{
    drop_n_plus_one(a, xs);
}

lem seg_eq_sub(w: list<u8>, nb: list<u8>, a: i32, b: i32, a1: i32, b1: i32)
    req seg(w, a, b) == seg(nb, a, b) &*& 0 <= a &*& a <= a1 &*& a1 <= b1 &*& b1 <= b;
    ens seg(w, a1, b1) == seg(nb, a1, b1);
{
    seg_sub(w, a, b, a1, b1);
    seg_sub(nb, a, b, a1, b1);
}

lem seg_eq_join(w: list<u8>, nb: list<u8>, a: i32, b: i32, d: i32)
    req seg(w, a, b) == seg(nb, a, b) &*& seg(w, b, d) == seg(nb, b, d) &*& 0 <= a &*& a <= b &*& b <= d;
    ens seg(w, a, d) == seg(nb, a, d);
{
    seg_split(w, a, b, d);
    seg_split(nb, a, b, d);
}

lem seg_eq_snoc(w: list<u8>, nb: list<u8>, a: i32, i: i32)
    req seg(w, a, i) == seg(nb, a, i) &*& 0 <= a &*& a <= i &*& i < length(w) &*& i < length(nb) &*& nth(i, w) == nth(i, nb);
    ens seg(w, a, i + 1) == seg(nb, a, i + 1);
{
    seg_one(w, i);
    seg_one(nb, i);
    seg_eq_join(w, nb, a, i, i + 1);
}

lem seg_eq_cons(w: list<u8>, nb: list<u8>, i: i32, e: i32)
    req seg(w, i + 1, e) == seg(nb, i + 1, e) &*& 0 <= i &*& i < e &*& i < length(w) &*& i < length(nb) &*& nth(i, w) == nth(i, nb);
    ens seg(w, i, e) == seg(nb, i, e);
{
    seg_one(w, i);
    seg_one(nb, i);
    seg_eq_join(w, nb, i, i + 1, e);
}

// The window of the haystack at p: hb[p..p+n].
lem window_nth(hb: list<u8>, p: i32, n: i32, j: i32)
    req 0 <= p &*& p + n <= length(hb) &*& 0 <= j &*& j < n;
    ens nth(j, take(n, drop(p, hb))) == nth(p + j, hb) &*& length(take(n, drop(p, hb))) == n;
{
    nth_drop(j, p, hb);
    assert length(drop(p, hb)) == length(hb) - p;
    nth_take(j, n, drop(p, hb));
    length_take(n, drop(p, hb));
}

// The remembered prefix, seen in the window.
lem window_memory(hb: list<u8>, nb: list<u8>, p: i32, m: i32)
    req 0 <= p &*& 0 <= m &*& m <= length(nb) &*& p + length(nb) <= length(hb) &*&
        take(m, drop(p, hb)) == take(m, nb);
    ens seg(take(length(nb), drop(p, hb)), 0, m) == seg(nb, 0, m);
{
    take_take_u8(m, length(nb), drop(p, hb));
}

// A full window match.
lem window_full(hb: list<u8>, nb: list<u8>, p: i32)
    req 0 <= p &*& p + length(nb) <= length(hb) &*&
        seg(take(length(nb), drop(p, hb)), 0, length(nb)) == seg(nb, 0, length(nb));
    ens take(length(nb), drop(p, hb)) == nb;
{
    let w = take(length(nb), drop(p, hb));
    length_drop(p, hb);
    length_take(length(nb), drop(p, hb));
    take_length(w);
    take_length(nb);
}

// The shift after a left-part mismatch at i < period: the remembered prefix of length n - period at
// p + period is sound. This is where C's OWED facts (period is a period of nb; crit_pos < period) are used.
lem window_shift(hb: list<u8>, nb: list<u8>, p: i32, per: i32, i: i32)
    req 0 <= p &*& p + length(nb) <= length(hb) &*& 0 <= i &*& i < per &*& per <= length(nb) &*&
        is_period(nb, per) == true &*&
        seg(take(length(nb), drop(p, hb)), i + 1, length(nb)) == seg(nb, i + 1, length(nb));
    ens take(length(nb) - per, drop(p + per, hb)) == take(length(nb) - per, nb);
{
    let n = length(nb);
    let w = take(n, drop(p, hb));
    seg_eq_sub(w, nb, i + 1, n, per, n);
    seg_sub(drop(p, hb), 0, n, per, n);
    drop_drop_u8(per, p, hb);
    length_drop(p, hb);
    length_take(n, drop(p, hb));
    length_drop(per, nb);
    take_length(drop(per, nb));
}

// ---------------------------------------------------------------------------------------------
// TwoWaySearcher::next_back. The backward state that `next_back` keeps: C's TwoWay
// part restricted to what `next_back` reads and writes (the mirror of tw_fwd_ok).
// cb = crit_pos_back, per = period, e = end, mb = memory_back, lp = long_period. The window is
// hb[e-n..e]; the remembered suffix is nb[mb..n]. In the short case it uses C's OWED facts
// (is_period(nb, per), n - cb < per) as hypotheses.
// ---------------------------------------------------------------------------------------------

fix tw_bwd_ok(cb: i32, per: i32, e: i32, mb: i32, lp: bool, hb: list<u8>, nb: list<u8>) -> bool {
    1 <= length(nb) && 0 <= cb && cb <= length(nb) && 1 <= per && per <= length(nb) &&
    0 <= e && e <= length(hb) &&
    if lp { mb == usize_max_() } else {
        0 <= mb && mb <= length(nb) &&
        is_period(nb, per) && length(nb) - cb < per &&
        (mb == length(nb) || e < length(nb) ||
         length(nb) <= e && drop(e - length(nb) + mb, take(e, hb)) == drop(mb, nb))
    }
}

// C's backward part gives `next_back`'s precondition, in both cases.
lem two_way_ok_bwd(tw: TwoWaySearcher, hb: list<u8>, nb: list<u8>)
    req two_way_ok(tw, hb, nb) == true;
    ens tw_bwd_ok(tw.crit_pos_back, tw.period, tw.end, tw.memory_back, tw.memory == usize_max_(), hb, nb) == true;
{
}

// The remembered suffix, seen in the window hb[e-n..e].
lem window_memory_back(hb: list<u8>, nb: list<u8>, e: i32, mb: i32)
    req 1 <= length(nb) &*& length(nb) <= e &*& e <= length(hb) &*& 0 <= mb &*& mb <= length(nb) &*&
        drop(e - length(nb) + mb, take(e, hb)) == drop(mb, nb);
    ens seg(take(length(nb), drop(e - length(nb), hb)), mb, length(nb)) == seg(nb, mb, length(nb));
{
    let n = length(nb);
    let q = e - n;
    drop_take_u8(q + mb, e, hb);
    drop_take_u8(mb, n, drop(q, hb));
    drop_drop_u8(mb, q, hb);
    take_take_u8(n - mb, n - mb, drop(q + mb, hb));
    length_drop(mb, nb);
    take_length(drop(mb, nb));
}

// The shift after a right-part mismatch (short period): the remembered suffix nb[per..n] of the window
// at e - per is sound. The left part nb[0..cb] matched, n - cb < per, and per is a period of nb.
lem window_shift_back(hb: list<u8>, nb: list<u8>, e: i32, per: i32, cb: i32)
    req 1 <= per &*& per <= length(nb) &*& length(nb) <= e - per &*& e <= length(hb) &*&
        0 <= cb &*& cb <= length(nb) &*& length(nb) - cb < per &*& is_period(nb, per) == true &*&
        seg(take(length(nb), drop(e - length(nb), hb)), 0, cb) == seg(nb, 0, cb);
    ens drop(e - per - length(nb) + per, take(e - per, hb)) == drop(per, nb) &*&
        // The byte at the new end is the needle's byte n - per (in the left part, since n - cb < per).
        nth(e - per, hb) == nth(length(nb) - per, nb);
{
    let n = length(nb);
    let q = e - n;
    let w = take(n, drop(q, hb));
    seg_eq_sub(w, nb, 0, cb, 0, n - per);
    drop_take_u8(q, e - per, hb);
    take_take_u8(n - per, n, drop(q, hb));
    let k = n - per;
    window_nth(hb, q, n, k);
    assert seg(w, 0, cb) == take(cb, w);
    assert seg(nb, 0, cb) == take(cb, nb);
    nth_take(k, cb, w);
    nth_take(k, cb, nb);
}

@*/

impl TwoWaySearcher {
    fn new(needle: &[u8], end: usize) -> TwoWaySearcher
    //@ req thread_token(?t) &*& [?f]bytes(needle as *u8, needle.len(), ?nb) &*& 0 <= needle.len();
    /*@
    ens thread_token(t) &*& [f]bytes(needle as *u8, needle.len(), nb) &*&
        needle.len() <= 0 ||
        // tw_consts_ok(result, needle.len()), inlined (the fixpoint cannot be declared here)
        1 <= result.period && result.period <= needle.len() &&
        0 <= result.crit_pos && result.crit_pos < needle.len() &&
        0 <= result.crit_pos_back && result.crit_pos_back <= needle.len() &&
        (if result.memory == usize_max_() {
            result.memory_back == usize_max_() &&
            1 <= result.crit_pos && result.crit_pos_back == result.crit_pos &&
            result.period == (if result.crit_pos < needle.len() - result.crit_pos { needle.len() - result.crit_pos } else { result.crit_pos }) + 1
        } else {
            0 <= result.memory && result.memory <= needle.len() - result.period &&
            0 <= result.memory_back && result.memory_back <= needle.len()
        }) &&
        result.position == 0 && result.end == end &&
        (result.memory == usize_max_() || result.memory == 0 && result.memory_back == needle.len()) &&
        // tw_short_owed(result, nb), inlined: the OWED part of C (short period).
        (result.memory == usize_max_() ||
         is_period(nb, result.period) && result.crit_pos < result.period &&
         needle.len() - result.crit_pos_back < result.period);
    @*/
    /*@
    on_unwind_ens thread_token(t) &*& if needle.len() == 0 {
        [f]bytes(needle as *u8,needle.len(),nb)
    } else {
        lifetime_token(?cleanup_k) &*& cleanup_ticket(cleanup_k,t,needle as *u8,needle.len(),nb,?cleanup_n,f) &*&
        0 <= cleanup_n &*& cleanup_n <= needle.len()
    };
    @*/
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        open slice_share::<u8>()(k, _t, needle);
        array_share_nonnegative(k, _t, needle as *u8, needle.len());
        let qp = open_u8_slice_share(k, _t, needle as *u8, needle.len(), q);
        let r = call();
        match r {
            returning(v) => { close TwoWaySearcher_own(_t,v); }
            unwinding => {
                if needle.len() != 0 {
                    assert lifetime_token(?ck) &*& cleanup_ticket(ck,_t,needle as *u8,needle.len(),?all0,?cn,qp);
                    recover_cleanup_ticket(ck,_t,needle as *u8,needle.len(),all0,cn,qp);
                }
            }
        }
        close_u8_slice_share(k, needle as *u8, needle.len());
    }
    @*/
    {
        let (crit_pos_false, period_false) = TwoWaySearcher::maximal_suffix(needle, false);
        let (crit_pos_true, period_true) = TwoWaySearcher::maximal_suffix(needle, true);

        let (crit_pos, period) = if crit_pos_false > crit_pos_true {
            (crit_pos_false, period_false)
        } else {
            (crit_pos_true, period_true)
        };

        //@ let n = needle.len();
        /*@
        if 0 < n {
            // Two overlapping read-only views for the `==` below: [f/2] split at crit_pos and
            // [f/2] split at period and period + crit_pos.
            open [f/2]bytes(needle as *u8, n, nb);
            array_split_n(needle as *u8, n, crit_pos);
            open [f/2]bytes(needle as *u8, n, nb);
            array_split_n(needle as *u8, n, period);
            array_split_n(needle as *u8 + period, n - period, crit_pos);
        }
        @*/
        // A particularly readable explanation of what's going on here can be found
        // in Crochemore and Rytter's book "Text Algorithms", ch 13. Specifically
        // see the code for "Algorithm CP" on p. 323.
        //
        // What's going on is we have some critical factorization (u, v) of the
        // needle, and we want to determine whether u is a suffix of
        // &v[..period]. If it is, we use "Algorithm CP1". Otherwise we use
        // "Algorithm CP2", which is optimized for when the period of the needle
        // is large.
        if needle[..crit_pos] == needle[period..period + crit_pos] {
            /*@
            if 0 < n {
                array_join_n(needle as *u8 + period, crit_pos, n - period - crit_pos);
                array_join_n(needle as *u8, period, n - period);
                array_join_n(needle as *u8, crit_pos, n - crit_pos);
                close [f/2]bytes(needle as *u8, n, nb);
                close [f/2]bytes(needle as *u8, n, nb);
            }
            @*/
            /*@
            // OWED: the `==` check glues the suffix's period onto the whole needle; the chosen
            // maximal suffix beats every earlier place, so crit_pos < period (the short lemma).
            if 0 < n {
                if crit_pos_false > crit_pos_true {
                    period_glue(nb, crit_pos, period);
                    short_lemma(nb, false, crit_pos, period);
                } else {
                    period_glue(nb, crit_pos, period);
                    short_lemma(nb, true, crit_pos, period);
                }
            }
            @*/
            // short period case -- the period is exact
            // compute a separate critical factorization for the reversed needle
            // x = u' v' where |v'| < period(x).
            //
            // This is sped up by the period being known already.
            // Note that a case like x = "acba" may be factored exactly forwards
            // (crit_pos = 1, period = 3) while being factored with approximate
            // period in reverse (crit_pos = 2, period = 2). We use the given
            // reverse factorization but keep the exact period.
            let crit_pos_back = needle.len()
                - cmp::max(
                    TwoWaySearcher::reverse_maximal_suffix(needle, period, false),
                    TwoWaySearcher::reverse_maximal_suffix(needle, period, true),
                );

            //@ bytes_positive_prefix_valid(needle as *u8, n, period);
            TwoWaySearcher {
                crit_pos,
                crit_pos_back,
                period,
                byteset: Self::byteset_create(&needle[..period]),

                position: 0,
                end,
                memory: 0,
                memory_back: needle.len(),
            }
        } else {
            /*@
            if 0 < n {
                array_join_n(needle as *u8 + period, crit_pos, n - period - crit_pos);
                array_join_n(needle as *u8, period, n - period);
                array_join_n(needle as *u8, crit_pos, n - crit_pos);
                close [f/2]bytes(needle as *u8, n, nb);
                close [f/2]bytes(needle as *u8, n, nb);
            }
            @*/
            // long period case -- we have an approximation to the actual period,
            // and don't use memorization.
            //
            // Approximate the period by lower bound max(|u|, |v|) + 1.
            // The critical factorization is efficient to use for both forward and
            // reverse search.

            //@ bytes_positive_prefix_valid(needle as *u8, n, n);
            TwoWaySearcher {
                crit_pos,
                crit_pos_back: crit_pos,
                period: cmp::max(crit_pos, needle.len() - crit_pos) + 1,
                byteset: Self::byteset_create(needle),

                position: 0,
                end,
                memory: usize::MAX, // Dummy value to signify that the period is long
                memory_back: usize::MAX,
            }
        }
    }

    #[inline]
    fn byteset_create(bytes: &[u8]) -> u64
    // T1 body checked with a local borrow lifetime; exact original bytes are restored.
    // The imported iterator contract and the baseline unwind scope remain explicit.
    /*@
    req thread_token(?t) &*& [?f]bytes(?p, ?m, ?all) &*& 0 < f &*&
        bytes as *u8 == p &*& 0 <= bytes.len() &*& bytes.len() <= m &*&
        slice_ptr_valid::<u8>(p, bytes.len()) == true;
    @*/
    //@ ens thread_token(t) &*& [f]bytes(p, m, all);
    //@ on_unwind_ens thread_token(t) &*& lifetime_token(?cleanup_k) &*& cleanup_ticket(cleanup_k,t,p,m,all,bytes.len(),f);
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        open slice_share::<u8>()(k, _t, bytes);
        array_share_nonnegative(k, _t, bytes as *u8, bytes.len());
        let qp = open_u8_slice_share(k, _t, bytes as *u8, bytes.len(), q);
        let r = call();
        match r {
            returning(v) => {}
            unwinding => {
                assert lifetime_token(?cleanup_k0) &*& cleanup_ticket(cleanup_k0,_t,bytes as *u8,bytes.len(),?all0,bytes.len(),qp);
                recover_cleanup_ticket(cleanup_k0,_t,bytes as *u8,bytes.len(),all0,bytes.len(),qp);
            }
        }
        close_u8_slice_share(k, bytes as *u8, bytes.len());
    }
    @*/
    {
        //@ let n = bytes.len();
        //@ assert 0 <= n;
        //@ let k = begin_lifetime();
        /*@
        if n == 0 {
            close array_share::<u8>(k, t, p, 0);
            leak array_share::<u8>(k, t, p, 0);
        } else {
            open [f]bytes(p, m, all);
            array_split(p, n);
            lend_array(k, t, p, n);
        }
        @*/
        //@ assert [?sf]array_share::<u8>(k, t, p, n);
        //@ close [sf]slice_share::<u8>()(k, t, bytes);
        //@ close cleanup_ticket(k,t,p,m,all,n,f);
        let result;
        {
            //@ let_lft 'local = k;
            //@ close u64_own(t, 0);
            //@ close_closure_own::<{closure 0}>(t);
            result = bytes.iter/*@::<u8, 'local>@*/().fold/*@::<'local, u8, u64, _>@*/(0, |a, b| {
                //@ assert [_]frac_borrow(?bk, u8_full_borrow_content(_t, b));
                //@ assert [?bq]lifetime_token(bk);
                //@ let bf = open_frac_borrow(bk, u8_full_borrow_content(_t, b), bq);
                //@ open [bf]u8_full_borrow_content(_t, b)();
                let value = *b;
                //@ close [bf]u8_full_borrow_content(_t, b)();
                //@ close_frac_borrow(bf, u8_full_borrow_content(_t, b));
                (1 << (value & 0x3f)) | a
            });
        }
        //@ open cleanup_ticket(k,t,p,m,all,n,f);
        //@ end_lifetime(k);
        /*@
        if n != 0 {
            recover_array(k, t, p, n);
            array_join(p);
            close [f]bytes(p, m, all);
        }
        @*/
        result
    }

    #[inline]
    fn byteset_contains(&self, byte: u8) -> bool
    // Nothing is said about the result: C does not use the byteset's contents.
    //@ req [?f](*self).byteset |-> ?bs;
    //@ ens [f](*self).byteset |-> bs;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        open TwoWaySearcher_share(k, _t, self);
        assert [_]exists::<TwoWaySearcher>(?tw);
        let fq = open_frac_borrow(k, mk_points_to(self, tw), q);
        open [fq]mk_points_to::<TwoWaySearcher>(self, tw)();
        open_points_to(self);
        let r = call();
        close_points_to(self, fq);
        close [fq]mk_points_to::<TwoWaySearcher>(self, tw)();
        close_frac_borrow(fq, mk_points_to(self, tw));
    }
    @*/
    {
        (self.byteset >> ((byte & 0x3f) as usize)) & 1 != 0
    }

    // One of the main ideas of Two-Way is that we factorize the needle into
    // two halves, (u, v), and begin trying to find v in the haystack by scanning
    // left to right. If v matches, we try to match u by scanning right to left.
    // How far we can jump when we encounter a mismatch is all based on the fact
    // that (u, v) is a critical factorization for the needle.
    #[inline]
    // `next` is overflow-free and in bounds only under C (`needle.len() - 1`,
    // `self.position + needle_last`, `needle.len() - self.period`), so it cannot meet the generated
    // safe-fn contract. It is private, and the refinement checker allows a private function to be
    // `unsafe` in the verified copy (refinement_checker.ml, "We allow private functions to have different
    // unsafety", verifast#730). So it is declared `unsafe fn` here with the explicit contract below, and
    // its callers (the StrSearcher Searcher methods) carry the obligation in `unsafe {}` blocks.
    unsafe fn next<S>(&mut self, haystack: &[u8], needle: &[u8], long_period: bool) -> S::Output
    where
        S: TwoWayStrategy,
    /*@
    req thread_token(currentThread) &*&
        (*self).crit_pos |-> ?c &*& (*self).crit_pos_back |-> ?cb &*& (*self).period |-> ?per &*&
        (*self).byteset |-> ?bset &*& (*self).position |-> ?p0 &*& (*self).end |-> ?e0 &*&
        (*self).memory |-> ?m0 &*& (*self).memory_back |-> ?mb0 &*& struct_TwoWaySearcher_padding(self) &*&
        [?fh]bytes(haystack as *u8, haystack.len(), ?hb) &*& [?fd]bytes(needle as *u8, needle.len(), ?nb) &*&
        tw_fwd_ok(c, per, p0, m0, long_period, hb, nb) == true &*&
        0 <= haystack.len() &*& haystack.len() <= isize::MAX &*& 0 <= needle.len() &*& needle.len() <= isize::MAX;
    @*/
    /*@
    ens thread_token(currentThread) &*&
        (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
        (*self).byteset |-> bset &*& (*self).position |-> ?p1 &*& (*self).end |-> e0 &*&
        (*self).memory |-> ?m1 &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
        [fh]bytes(haystack as *u8, haystack.len(), hb) &*& [fd]bytes(needle as *u8, needle.len(), nb) &*&
        < <S as str::pattern::TwoWayStrategy>::Output>.own(currentThread, result) &*&
        tw_fwd_ok(c, per, p1, m1, long_period, hb, nb) == true &*& p0 <= p1 &*&
        // What was returned. A match ends at the new position; a reject is
        // (p0, p1) and, unless the window no longer fits (p1 == h), comes from an early-rejecting strategy.
        [_](< <S as str::pattern::TwoWayStrategy>::Output>.tw_view)(result, ?v) &*&
        match v {
            tw_match(a, b) => 0 <= a &*& b == a + needle.len() &*& b == p1 &*& take(needle.len(), drop(a, hb)) == nb,
            tw_reject(a, b) => a == p0 &*& b == p1 &*& if b == haystack.len() { true } else { [_](<S>.tw_early)(true) }
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ let h = haystack.len();
        //@ let n = needle.len();
        //@ bytes_length(haystack as *u8, h);
        //@ bytes_length(needle as *u8, n);
        // `next()` uses `self.position` as its cursor
        let old_pos = self.position;
        let needle_last = needle.len() - 1;
        'search: loop {
            /*@
            inv thread_token(currentThread) &*&
                (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                (*self).byteset |-> bset &*& (*self).position |-> ?p &*& (*self).end |-> e0 &*&
                (*self).memory |-> ?m &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
                [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                1 <= n &*& needle_last == n - 1 &*& old_pos == p0 &*&
                // The two `for` loops' iterators (rustc names them `iter` and `iter_1`).
                iter |-?-> _ &*& iter_1.iter |-?-> _ &*&
                tw_fwd_ok(c, per, p, m, long_period, hb, nb) == true &*& p0 <= p;
            @*/
            // Check that we have room to search in
            // position + needle_last can not overflow if we assume slices
            // are bounded by isize's range.
            //@ if p + needle_last < h { bytes_open_at(haystack as *u8, h, p + needle_last); }
            let tail_byte = match haystack.get(self.position + needle_last) {
                Some(&b) => b,
                None => {
                    self.position = haystack.len();
                    return S::rejecting(old_pos, self.position);
                }
            };
            //@ bytes_close_at(haystack as *u8, h, p + needle_last, hb);

            if S::use_early_reject() && old_pos != self.position {
                return S::rejecting(old_pos, self.position);
            }

            // Ref-creation proof for the read-only `&*self` reborrow passed to `byteset_contains`.
            //@ close_points_to(self);
            //@ let self_ref = precreate_ref(self);
            //@ init_ref_readonly(self_ref, 1/2);
            //@ open_points_to(self_ref);
            // Quickly skip by large portions unrelated to our substring
            if !self.byteset_contains(tail_byte) {
                //@ close_points_to(self_ref, 1/2);
                //@ end_ref_readonly(self_ref);
                //@ open_points_to(self);
                self.position += needle.len();
                if !long_period {
                    self.memory = 0;
                }
                continue 'search;
            }
            //@ close_points_to(self_ref, 1/2);
            //@ end_ref_readonly(self_ref);
            //@ open_points_to(self);

            //@ let w = take(n, drop(p, hb));
            // See if the right part of the needle matches
            let start =
                if long_period { self.crit_pos } else { cmp::max(self.crit_pos, self.memory) };
            // Ghost exit flag: VeriFast re-produces the loop's `ens` at every exit but keeps the exit
            // values of the locals the loop assigns, so the flag tells the two exits apart afterwards.
            //@ let mism1 = false;
            for i in start..needle.len() {
                // A loop specification (VeriFast moves it to the loop head, before `Range::next`). An
                // invariant here would stay after the binding of `i` and leak the range temporaries
                // (VeriFast's own test loop_inv_binding.rs, `for_inv_leaks_temporaries`).
                // `ens` covers both exits: the loop ends (position unchanged, nb[start..n] matched) or a
                // mismatch re-enters 'search (position grows, so p2 != p).
                /*@
                req thread_token(currentThread) &*& iter |-> ?it1 &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p &*& (*self).end |-> e0 &*&
                    (*self).memory |-> m &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    1 <= n &*& needle_last == n - 1 &*& old_pos == p0 &*& p + n <= h &*&
                    it1.end == n &*& start <= it1.start &*& it1.start <= n &*&
                    tw_fwd_ok(c, per, p, m, long_period, hb, nb) == true &*& p0 <= p &*&
                    seg(w, start, it1.start) == seg(nb, start, it1.start) &*& !mism1;
                ens thread_token(currentThread) &*& iter |-> _ &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> ?p2 &*& (*self).end |-> e0 &*&
                    (*self).memory |-> ?m2 &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    tw_fwd_ok(c, per, p2, m2, long_period, hb, nb) == true &*& p0 <= p2 &*&
                    if mism1 { true } else { p2 == p && m2 == m && seg(w, start, n) == seg(nb, start, n) };
                @*/
                // SAFETY: on every iteration of `'search`, the `haystack.get(self.position + needle_last)`
                // check returned `Some`, so `self.position + needle_last < haystack.len()`.
                // Since `i < needle.len()` implies `i <= needle_last`, we have
                // `self.position + i < haystack.len()`.
                // Every path that mutates `self.position` below either returns or re-enters `'search`,
                // which re-runs the check before reaching the loop again.
                //@ bytes_open_at(needle as *u8, n, i);
                //@ bytes_open_at(haystack as *u8, h, p + i);
                if needle[i] != unsafe { *haystack.get_unchecked(self.position + i) } {
                    //@ bytes_close_at(needle as *u8, n, i, nb);
                    //@ bytes_close_at(haystack as *u8, h, p + i, hb);
                    self.position += i - self.crit_pos + 1;
                    if !long_period {
                        self.memory = 0;
                    }
                    //@ mism1 = true;
                    continue 'search;
                }
                //@ bytes_close_at(needle as *u8, n, i, nb);
                //@ bytes_close_at(haystack as *u8, h, p + i, hb);
                //@ window_nth(hb, p, n, i);
                //@ seg_eq_snoc(w, nb, start, i);
            }

            // See if the left part of the needle matches
            let start = if long_period { 0 } else { self.memory };
            //@ let mism2 = false;
            for i in (start..self.crit_pos).rev() {
                // A loop specification, as for the right part. `iter_1` is rustc's name for this
                // loop's iterator. If start > c the range is empty and the loop ends at once.
                /*@
                req thread_token(currentThread) &*& iter_1.iter |-> ?it2 &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p &*& (*self).end |-> e0 &*&
                    (*self).memory |-> m &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    1 <= n &*& needle_last == n - 1 &*& old_pos == p0 &*& p + n <= h &*&
                    // `start_1` is the second `start` (the first is still in scope under its own name).
                    it2.start == start_1 &*& it2.end <= c &*& (if start_1 <= c { start_1 <= it2.end } else { it2.end == c }) &*&
                    tw_fwd_ok(c, per, p, m, long_period, hb, nb) == true &*& p0 <= p &*&
                    seg(w, it2.end, c) == seg(nb, it2.end, c) &*&
                    seg(w, tw_right_start(c, m, long_period), n) == seg(nb, tw_right_start(c, m, long_period), n) &*& !mism2;
                ens thread_token(currentThread) &*& iter_1.iter |-> _ &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> ?p3 &*& (*self).end |-> e0 &*&
                    (*self).memory |-> ?m3 &*& (*self).memory_back |-> mb0 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    tw_fwd_ok(c, per, p3, m3, long_period, hb, nb) == true &*& p0 <= p3 &*&
                    if mism2 { true } else { p3 == p && m3 == m && (if start_1 <= c { seg(w, start_1, c) == seg(nb, start_1, c) } else { true }) };
                @*/
                // SAFETY: on every iteration of `'search`, the `haystack.get(self.position + needle_last)`
                // check returned `Some`, so `self.position + needle_last < haystack.len()`.
                // Since `i < self.crit_pos <= needle.len()`, we have `i <= needle_last`, and thus
                // `self.position + i <= self.position + needle_last < haystack.len()`.
                // Every path that mutates `self.position` below either returns or re-enters `'search`,
                // which re-runs the check before reaching the loop again.
                // (`i_1` is rustc's name for this loop's `i`.)
                /*@
                if i_1 < n {
                    bytes_open_at(needle as *u8, n, i_1);
                    bytes_open_at(haystack as *u8, h, p + i_1);
                }
                @*/
                if needle[i] != unsafe { *haystack.get_unchecked(self.position + i) } {
                    //@ bytes_close_at(needle as *u8, n, i_1, nb);
                    //@ bytes_close_at(haystack as *u8, h, p + i_1, hb);
                    /*@
                    if !long_period {
                        seg_eq_join(w, nb, i_1 + 1, c, n);
                        window_shift(hb, nb, p, per, i_1);
                    }
                    @*/
                    self.position += self.period;
                    if !long_period {
                        self.memory = needle.len() - self.period;
                    }
                    //@ mism2 = true;
                    continue 'search;
                }
                //@ bytes_close_at(needle as *u8, n, i_1, nb);
                //@ bytes_close_at(haystack as *u8, h, p + i_1, hb);
                //@ window_nth(hb, p, n, i_1);
                //@ seg_eq_cons(w, nb, i_1, c);
            }

            /*@
            if long_period {
                seg_eq_join(w, nb, 0, c, n);
            } else {
                if m == 0 || h < p + n {
                } else {
                    window_memory(hb, nb, p, m);
                }
                if c < m {
                    seg_eq_join(w, nb, 0, m, n);
                } else {
                    seg_eq_join(w, nb, m, c, n);
                    if m != 0 { seg_eq_join(w, nb, 0, m, n); }
                }
            }
            @*/
            //@ window_full(hb, nb, p);
            // We have found a match!
            let match_pos = self.position;

            // Note: add self.period instead of needle.len() to have overlapping matches
            self.position += needle.len();
            if !long_period {
                self.memory = 0; // set to needle.len() - self.period for overlapping matches
            }

            return S::matching(match_pos, match_pos + needle.len());
        }
    }

    // Follows the ideas in `next()`.
    //
    // The definitions are symmetrical, with period(x) = period(reverse(x))
    // and local_period(u, v) = local_period(reverse(v), reverse(u)), so if (u, v)
    // is a critical factorization, so is (reverse(v), reverse(u)).
    //
    // For the reverse case we have computed a critical factorization x = u' v'
    // (field `crit_pos_back`). We need |u| < period(x) for the forward case and
    // thus |v'| < period(x) for the reverse.
    //
    // To search in reverse through the haystack, we search forward through
    // a reversed haystack with a reversed needle, matching first u' and then v'.
    #[inline]
    // As for `next`, `next_back` is safe only under C (`self.end - needle.len() + i`,
    // `self.end -= self.crit_pos_back - i`, `self.end -= self.period`), so it is `unsafe fn` in the verified
    // copy with the explicit contract below; the refinement checker allows this for a private function.
    unsafe fn next_back<S>(&mut self, haystack: &[u8], needle: &[u8], long_period: bool) -> S::Output
    where
        S: TwoWayStrategy,
    /*@
    req thread_token(currentThread) &*&
        (*self).crit_pos |-> ?c &*& (*self).crit_pos_back |-> ?cb &*& (*self).period |-> ?per &*&
        (*self).byteset |-> ?bset &*& (*self).position |-> ?p0 &*& (*self).end |-> ?e0 &*&
        (*self).memory |-> ?m0 &*& (*self).memory_back |-> ?mb0 &*& struct_TwoWaySearcher_padding(self) &*&
        [?fh]bytes(haystack as *u8, haystack.len(), ?hb) &*& [?fd]bytes(needle as *u8, needle.len(), ?nb) &*&
        tw_bwd_ok(cb, per, e0, mb0, long_period, hb, nb) == true &*&
        0 <= haystack.len() &*& haystack.len() <= isize::MAX &*& 0 <= needle.len() &*& needle.len() <= isize::MAX;
    @*/
    /*@
    ens thread_token(currentThread) &*&
        (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
        (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> ?e1 &*&
        (*self).memory |-> m0 &*& (*self).memory_back |-> ?mb1 &*& struct_TwoWaySearcher_padding(self) &*&
        [fh]bytes(haystack as *u8, haystack.len(), hb) &*& [fd]bytes(needle as *u8, needle.len(), nb) &*&
        < <S as str::pattern::TwoWayStrategy>::Output>.own(currentThread, result) &*&
        tw_bwd_ok(cb, per, e1, mb1, long_period, hb, nb) == true &*& e1 <= e0 &*&
        // What was returned (the mirror of `next`'s). A match starts at the new end;
        // a reject is (e1, e0) and, unless the window no longer fits (e1 == 0), comes from an
        // early-rejecting strategy.
        [_](< <S as str::pattern::TwoWayStrategy>::Output>.tw_view)(result, ?v) &*&
        match v {
            tw_match(a, b) => 0 <= a &*& b == a + needle.len() &*& a == e1 &*& b <= haystack.len() &*& take(needle.len(), drop(a, hb)) == nb,
            tw_reject(a, b) => a == e1 &*& b == e0 &*&
                (long_period || mb1 == needle.len() || a == e0 || a == 0 || nth(a, hb) == nth(needle.len() - per, nb)) == true &*&
                if a == 0 { true } else { [_](<S>.tw_early)(true) }
        };
    @*/
    //@ on_unwind_ens false;
    {
        //@ let h = haystack.len();
        //@ let n = needle.len();
        //@ bytes_length(haystack as *u8, h);
        //@ bytes_length(needle as *u8, n);
        // `next_back()` uses `self.end` as its cursor -- so that `next()` and `next_back()`
        // are independent.
        let old_end = self.end;
        'search: loop {
            /*@
            inv thread_token(currentThread) &*&
                (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> ?e &*&
                (*self).memory |-> m0 &*& (*self).memory_back |-> ?mb &*& struct_TwoWaySearcher_padding(self) &*&
                [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                old_end == e0 &*&
                // The two `for` loops' iterators (rustc names them `iter` and `iter_1`).
                iter.iter |-?-> _ &*& iter_1 |-?-> _ &*&
                tw_bwd_ok(cb, per, e, mb, long_period, hb, nb) == true &*& e <= e0 &*&
                // After a right-part shift the byte at the end is the needle's byte n - per.
                (long_period || mb == n || e == e0 || e < n || nth(e, hb) == nth(n - per, nb)) == true;
            @*/
            // Check that we have room to search in
            // end - needle.len() will wrap around when there is no more room,
            // but due to slice length limits it can never wrap all the way back
            // into the length of haystack.
            //@ if n <= e { bytes_open_at(haystack as *u8, h, e - n); }
            let front_byte = match haystack.get(self.end.wrapping_sub(needle.len())) {
                Some(&b) => b,
                None => {
                    self.end = 0;
                    return S::rejecting(0, old_end);
                }
            };
            //@ bytes_close_at(haystack as *u8, h, e - n, hb);

            if S::use_early_reject() && old_end != self.end {
                return S::rejecting(self.end, old_end);
            }

            // Ref-creation proof for the read-only `&*self` reborrow passed to `byteset_contains`.
            //@ close_points_to(self);
            //@ let self_ref = precreate_ref(self);
            //@ init_ref_readonly(self_ref, 1/2);
            //@ open_points_to(self_ref);
            // Quickly skip by large portions unrelated to our substring
            if !self.byteset_contains(front_byte) {
                //@ close_points_to(self_ref, 1/2);
                //@ end_ref_readonly(self_ref);
                //@ open_points_to(self);
                self.end -= needle.len();
                if !long_period {
                    self.memory_back = needle.len();
                }
                continue 'search;
            }
            //@ close_points_to(self_ref, 1/2);
            //@ end_ref_readonly(self_ref);
            //@ open_points_to(self);

            //@ let w = take(n, drop(e - n, hb));
            // See if the left part of the needle matches
            let crit = if long_period {
                self.crit_pos_back
            } else {
                cmp::min(self.crit_pos_back, self.memory_back)
            };
            // Ghost exit flag, as in `next`.
            //@ let misl = false;
            for i in (0..crit).rev() {
                // A loop specification (moved by VeriFast to the loop head), as in `next`.
                /*@
                req thread_token(currentThread) &*& iter.iter |-> ?it &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> e &*&
                    (*self).memory |-> m0 &*& (*self).memory_back |-> mb &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    old_end == e0 &*& n <= e &*& 0 <= crit &*& crit <= cb &*&
                    it.start == 0 &*& 0 <= it.end &*& it.end <= crit &*&
                    tw_bwd_ok(cb, per, e, mb, long_period, hb, nb) == true &*& e <= e0 &*&
                    seg(w, it.end, crit) == seg(nb, it.end, crit) &*& !misl;
                ens thread_token(currentThread) &*& iter.iter |-> _ &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> ?e2 &*&
                    (*self).memory |-> m0 &*& (*self).memory_back |-> ?mb2 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    tw_bwd_ok(cb, per, e2, mb2, long_period, hb, nb) == true &*& e2 <= e0 &*&
                    if misl { (long_period || mb2 == n) == true } else { e2 == e && mb2 == mb && seg(w, 0, crit) == seg(nb, 0, crit) };
                @*/
                // SAFETY: On every iteration of `'search`, `haystack.get(self.end.wrapping_sub(needle.len()))`
                //   returned `Some`, so `self.end >= needle.len()` and `self.end - needle.len() < haystack.len()`.
                //   Since `self.end <= haystack.len()` and `i < needle.len()`, we have
                //   `self.end - needle.len() + i < self.end <= haystack.len()`, so
                //   `haystack.get_unchecked(self.end - needle.len() + i)` is safe.
                // - The path that mutates `self.end` either re-enters `'search`, which re-runs the checks
                //   before reaching this loop again, or returns on match, so the invariant holds.
                //@ bytes_open_at(needle as *u8, n, i);
                //@ bytes_open_at(haystack as *u8, h, e - n + i);
                if needle[i] != unsafe { *haystack.get_unchecked(self.end - needle.len() + i) } {
                    //@ bytes_close_at(needle as *u8, n, i, nb);
                    //@ bytes_close_at(haystack as *u8, h, e - n + i, hb);
                    self.end -= self.crit_pos_back - i;
                    if !long_period {
                        self.memory_back = needle.len();
                    }
                    //@ misl = true;
                    continue 'search;
                }
                //@ bytes_close_at(needle as *u8, n, i, nb);
                //@ bytes_close_at(haystack as *u8, h, e - n + i, hb);
                //@ window_nth(hb, e - n, n, i);
                //@ seg_eq_cons(w, nb, i, crit);
            }

            // See if the right part of the needle matches
            let needle_end = if long_period { needle.len() } else { self.memory_back };
            //@ let misr = false;
            for i in self.crit_pos_back..needle_end {
                // A loop specification, as for the left part. `iter_1` is rustc's name for this loop's
                // iterator and `i_1` for its `i`.
                /*@
                req thread_token(currentThread) &*& iter_1 |-> ?itr &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> e &*&
                    (*self).memory |-> m0 &*& (*self).memory_back |-> mb &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    old_end == e0 &*& n <= e &*& 0 <= needle_end &*& needle_end <= n &*&
                    itr.end == needle_end &*& cb <= itr.start &*&
                    (if cb <= needle_end { itr.start <= needle_end } else { itr.start == cb }) &*&
                    tw_bwd_ok(cb, per, e, mb, long_period, hb, nb) == true &*& e <= e0 &*&
                    seg(w, 0, crit) == seg(nb, 0, crit) &*&
                    seg(w, cb, itr.start) == seg(nb, cb, itr.start) &*& !misr;
                ens thread_token(currentThread) &*& iter_1 |-> _ &*&
                    (*self).crit_pos |-> c &*& (*self).crit_pos_back |-> cb &*& (*self).period |-> per &*&
                    (*self).byteset |-> bset &*& (*self).position |-> p0 &*& (*self).end |-> ?e3 &*&
                    (*self).memory |-> m0 &*& (*self).memory_back |-> ?mb3 &*& struct_TwoWaySearcher_padding(self) &*&
                    [fh]bytes(haystack as *u8, h, hb) &*& [fd]bytes(needle as *u8, n, nb) &*&
                    tw_bwd_ok(cb, per, e3, mb3, long_period, hb, nb) == true &*& e3 <= e0 &*&
                    if misr { (long_period || mb3 == n || e3 < n || nth(e3, hb) == nth(n - per, nb)) == true } else {
                        e3 == e && mb3 == mb &&
                        (if cb <= needle_end { seg(w, cb, needle_end) == seg(nb, cb, needle_end) } else { true })
                    };
                @*/
                // SAFETY: The same `self.end - needle.len() + i < haystack.len()` argument as the
                // left-part loop applies: the `haystack.get(self.end.wrapping_sub(needle.len()))`
                // check at the top of `'search` established the bound for this iteration, and
                // every mutation of `self.end` is followed by `continue 'search` (which re-runs
                // the check) or a `return` (which exits before any further unsafe access).
                //@ bytes_open_at(needle as *u8, n, i_1);
                //@ bytes_open_at(haystack as *u8, h, e - n + i_1);
                if needle[i] != unsafe { *haystack.get_unchecked(self.end - needle.len() + i) } {
                    //@ bytes_close_at(needle as *u8, n, i_1, nb);
                    //@ bytes_close_at(haystack as *u8, h, e - n + i_1, hb);
                    //@ if !long_period && n <= e - per { window_shift_back(hb, nb, e, per, cb); }
                    self.end -= self.period;
                    if !long_period {
                        self.memory_back = self.period;
                    }
                    //@ misr = true;
                    continue 'search;
                }
                //@ bytes_close_at(needle as *u8, n, i_1, nb);
                //@ bytes_close_at(haystack as *u8, h, e - n + i_1, hb);
                //@ window_nth(hb, e - n, n, i_1);
                //@ seg_eq_snoc(w, nb, cb, i_1);
            }

            /*@
            if long_period {
                seg_eq_join(w, nb, 0, cb, n);
            } else if cb <= mb {
                if mb < n {
                    window_memory_back(hb, nb, e, mb);
                    seg_eq_join(w, nb, cb, mb, n);
                }
                seg_eq_join(w, nb, 0, cb, n);
            } else {
                window_memory_back(hb, nb, e, mb);
                seg_eq_join(w, nb, 0, mb, n);
            }
            @*/
            //@ window_full(hb, nb, e - n);
            // We have found a match!
            let match_pos = self.end - needle.len();
            // Note: sub self.period instead of needle.len() to have overlapping matches
            self.end -= needle.len();
            if !long_period {
                self.memory_back = needle.len();
            }

            return S::matching(match_pos, match_pos + needle.len());
        }
    }

    // Compute the maximal suffix of `arr`.
    //
    // The maximal suffix is a possible critical factorization (u, v) of `arr`.
    //
    // Returns (`i`, `p`) where `i` is the starting index of v and `p` is the
    // period of v.
    //
    // `order_greater` determines if lexical order is `<` or `>`. Both
    // orders must be computed -- the ordering with the largest `i` gives
    // a critical factorization.
    //
    // For long period cases, the resulting period is not exact (it is too short).
    #[inline]
    fn maximal_suffix(arr: &[u8], order_greater: bool) -> (usize, usize)
    //@ req [?f]bytes(arr as *u8, arr.len(), ?bs);
    /*@
    ens [f]bytes(arr as *u8, arr.len(), bs) &*& (arr.len() != 0 || result.0 == 0 && result.1 == 1) &*& result.1 >= 1 &*& (arr.len() <= 0 || result.0 + result.1 <= arr.len()) &*&
        // OWED support: the suffix at result.0 has period result.1 and beats every earlier suffix.
        (arr.len() <= 0 || is_period(drop(result.0, bs), result.1) &&
            all_in((loses_to)(order_greater, bs, result.0), result.0 - 1, take(result.0, bs)));
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        open slice_share::<u8>()(k, _t, arr);
        let qp = open_u8_slice_share(k, _t, arr as *u8, arr.len(), q);
        let r = call();
        close_u8_slice_share(k, arr as *u8, arr.len());
        close_tuple_2_usize_own(_t, fn_outcome_result(r));
    }
    @*/
    {
        let mut left = 0; // Corresponds to i in the paper
        let mut right = 1; // Corresponds to j in the paper
        let mut offset = 0; // Corresponds to k in the paper, but starting at 0
        // to match 0-based indexing.
        let mut period = 1; // Corresponds to p in the paper
        //@ let n = arr.len();
        //@ open [f]bytes(arr as *u8, n, bs);
        //@ if 0 < n { ino_start(bs, order_greater); }

        // Proof rewrite (checked by the refinement checker): std's
        // `while let Some(&a) = arr.get(right + offset) { .. }` is written as `loop` + `let .. else`,
        // so that the loop invariant can be placed at the loop head.
        loop {
            //@ inv (if n <= 0 { true } else { [f](arr as *u8)[..n] |-> bs }) &*& lifetime_token(func_lft) &*& n == arr.len() &*& 0 <= left &*& left < right &*& 0 <= offset &*& offset < period &*& period <= right - left &*& (n <= 0 && right == 1 && offset == 0 || right <= n) &*& (n <= 0 || ino(order_greater, bs, left, right, offset, period));
            //@ let i = right + offset;
            /*@
            if i < n {
                array_split(arr as *u8, i);
                open [f]array::<u8>(arr as *u8 + i, n - i, drop(i, bs));
            }
            @*/
            let Some(&a) = arr.get(right + offset) else { break };
            /*@
            close [f]array::<u8>(arr as *u8 + i, n - i, drop(i, bs));
            @*/
            //@ array_join::<u8>(arr as *u8);
            // `left` will be inbounds when `right` is.
            let b = arr[left + offset];
            //@ drop_n_plus_one(i, bs);
            if (a < b && !order_greater) || (a > b && order_greater) {
                //@ ino_arm2(bs, order_greater, left, right, offset, period);
                // Suffix is smaller, period is entire prefix so far.
                right += offset + 1;
                offset = 0;
                period = right - left;
            } else if a == b {
                // Advance through repetition of the current period.
                if offset + 1 == period {
                    //@ ino_arm3(bs, order_greater, left, right, offset, period);
                    right += offset + 1;
                    offset = 0;
                } else {
                    //@ ino_arm4(bs, order_greater, left, right, offset, period);
                    offset += 1;
                }
            } else {
                //@ if order_greater { assert a < b; } else { assert b < a; }
                //@ ino_arm5(bs, order_greater, left, right, offset, period);
                // Suffix is larger, start over from current location.
                left = right;
                right += 1;
                offset = 0;
                period = 1;
            }
        }
        //@ if 0 < n { ino_stop(bs, order_greater, left, right, offset, period); }
        //@ close [f]bytes(arr as *u8, n, bs);
        (left, period)
    }

    // Compute the maximal suffix of the reverse of `arr`.
    //
    // The maximal suffix is a possible critical factorization (u', v') of `arr`.
    //
    // Returns `i` where `i` is the starting index of v', from the back;
    // returns immediately when a period of `known_period` is reached.
    //
    // `order_greater` determines if lexical order is `<` or `>`. Both
    // orders must be computed -- the ordering with the largest `i` gives
    // a critical factorization.
    //
    // For long period cases, the resulting period is not exact (it is too short).
    fn reverse_maximal_suffix(arr: &[u8], known_period: usize, order_greater: bool) -> usize
    //@ req [?f]bytes(arr as *u8, arr.len(), ?bs);
    /*@
    ens [f]bytes(arr as *u8, arr.len(), bs) &*& (arr.len() <= 0 && result == 0 || result < arr.len()) &*&
        // OWED support: when the needle has period known_period, |v'| = result < known_period.
        (arr.len() <= 0 || known_period < 1 || arr.len() < known_period || !is_period(bs, known_period) ||
         result < known_period);
    @*/
    //@ on_unwind_ens [f]bytes(arr as *u8, arr.len(), bs) &*& !pw_is_period(bs, known_period);
    /*@
    safety_proof {
        assert [?q]lifetime_token(?k);
        open slice_share::<u8>()(k, _t, arr);
        let qp = open_u8_slice_share(k, _t, arr as *u8, arr.len(), q);
        let r = call();
        close_u8_slice_share(k, arr as *u8, arr.len());
    }
    @*/
    {
        let mut left = 0; // Corresponds to i in the paper
        let mut right = 1; // Corresponds to j in the paper
        let mut offset = 0; // Corresponds to k in the paper, but starting at 0
        // to match 0-based indexing.
        let mut period = 1; // Corresponds to p in the paper
        let n = arr.len();
        //@ open [f]bytes(arr as *u8, n, bs);
        //@ length_reverse_(bs);
        //@ if 0 < n { ino_start(reverse(bs), order_greater); wm_initialize(reverse(bs), order_greater); }

        while right + offset < n {
            //@ inv (if n <= 0 { true } else { [f](arr as *u8)[..n] |-> bs }) &*& lifetime_token(func_lft) &*& n == arr.len() &*& 0 <= n &*& 0 <= left &*& left < right &*& right <= n + 1 &*& (n == 0 || left < n) &*& 0 <= offset &*& 1 <= period &*& right + offset < n &*& length(reverse(bs)) == n &*& (n <= 0 || ino(order_greater, reverse(bs), left, right, offset, period)) &*& (n <= 0 || wm_invariant(reverse(bs), left, right, offset, period, ext_max_cut(reverse(bs), order_greater), order_greater));
            let a = arr[n - (1 + right + offset)];
            let b = arr[n - (1 + left + offset)];
            //@ nth_reverse_(bs, right + offset);
            //@ nth_reverse_(bs, left + offset);
            if (a < b && !order_greater) || (a > b && order_greater) {
                //@ ino_arm2(reverse(bs), order_greater, left, right, offset, period);
                //@ wm_transition_smaller(reverse(bs), left, right, offset, period, ext_max_cut(reverse(bs), order_greater), order_greater);
                // Suffix is smaller, period is entire prefix so far.
                right += offset + 1;
                offset = 0;
                period = right - left;
            } else if a == b {
                //@ wm_transition_equal(reverse(bs), left, right, offset, period, ext_max_cut(reverse(bs), order_greater), order_greater);
                // Advance through repetition of the current period.
                if offset + 1 == period {
                    //@ ino_arm3(reverse(bs), order_greater, left, right, offset, period);
                    right += offset + 1;
                    offset = 0;
                } else {
                    //@ ino_arm4(reverse(bs), order_greater, left, right, offset, period);
                    offset += 1;
                }
            } else {
                //@ if order_greater { assert a < b; } else { assert b < a; }
                //@ ino_arm5(reverse(bs), order_greater, left, right, offset, period);
                //@ wm_transition_larger(reverse(bs), left, right, offset, period, ext_max_cut(reverse(bs), order_greater), order_greater);
                // Suffix is larger, start over from current location.
                left = right;
                right += 1;
                offset = 0;
                period = 1;
            }
            if period == known_period {
                break;
            }
        }
        /*@
        if pw_is_period(bs, known_period) {
            wm_reversed_intermediate_period_bound(bs, left, right, offset, period, ext_max_cut(reverse(bs), order_greater), order_greater, known_period);
        }
        @*/
        //@ close [f]bytes(arr as *u8, n, bs);
        debug_assert!(period <= known_period);
        //@ open [f]bytes(arr as *u8, n, bs);
        /*@
        if 0 < n && 1 <= known_period && known_period <= n && is_period(bs, known_period) {
            period_reverse(bs, known_period);
            short_lemma(reverse(bs), order_greater, left, known_period);
        }
        @*/
        //@ close [f]bytes(arr as *u8, n, bs);
        left
    }
}

// TwoWayStrategy allows the algorithm to either skip non-matches as quickly
// as possible, or to work in a mode where it emits Rejects relatively quickly.
/*@
// What a strategy's functions return, per strategy, as crate-level type predicates.
// `<S>.tw_early` is indexed by the strategy, `<Output>.tw_view` by its Output type. Generic code cannot
// open, close or forge them; only the type_pred_defs below (after the two enums) give their meaning.
inductive tw_step = tw_match(usize, usize) | tw_reject(usize, usize);

type_pred_decl <Self>.tw_early : pred(bool);
type_pred_decl <Self>.tw_view : pred(Self, str::pattern::tw_step);
@*/
trait TwoWayStrategy {
    type Output;
    unsafe fn use_early_reject() -> bool;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& [_](<Self>.tw_early)(result);
    //@ on_unwind_ens false;
    unsafe fn rejecting(a: usize, b: usize) -> Self::Output;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& < <Self as str::pattern::TwoWayStrategy>::Output>.own(currentThread, result) &*& [_](< <Self as str::pattern::TwoWayStrategy>::Output>.tw_view)(result, str::pattern::tw_reject(a, b));
    //@ on_unwind_ens false;
    unsafe fn matching(a: usize, b: usize) -> Self::Output;
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& < <Self as str::pattern::TwoWayStrategy>::Output>.own(currentThread, result) &*& [_](< <Self as str::pattern::TwoWayStrategy>::Output>.tw_view)(result, str::pattern::tw_match(a, b));
    //@ on_unwind_ens false;
}

/// Skip to match intervals as quickly as possible
enum MatchOnly {}

/*@
pred mo_early(er: bool) = er == false;
pred ram_early(er: bool) = er == true;
pred opt_view(r: std::option::Option<(usize, usize)>, v: tw_step) =
    match v { tw_match(a, b) => r == std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b }), tw_reject(a, b) => r == std::option::Option::None };
pred step_view(r: SearchStep, v: tw_step) =
    match v { tw_match(a, b) => r == SearchStep::Match(a, b), tw_reject(a, b) => r == SearchStep::Reject(a, b) };
type_pred_def <MatchOnly>.tw_early = mo_early;
type_pred_def <std::option::Option<(usize, usize)>>.tw_view = opt_view;
@*/

impl TwoWayStrategy for MatchOnly {
    type Output = Option<(usize, usize)>;

    #[inline]
    unsafe fn use_early_reject() -> bool
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& [_](<MatchOnly>.tw_early)(result);
    //@ on_unwind_ens false;
    {
        //@ close mo_early(false);
        //@ leak mo_early(false);
        false
    }
    #[inline]
    unsafe fn rejecting(_a: usize, _b: usize) -> Self::Output
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& <std::option::Option<(usize, usize)>>.own(currentThread, result) &*& [_](<std::option::Option<(usize, usize)>>.tw_view)(result, tw_reject(_a, _b));
    //@ on_unwind_ens false;
    {
        //@ close <std::option::Option<(usize, usize)>>.own(currentThread, std::option::Option::None);
        //@ close opt_view(std::option::Option::None, tw_reject(_a, _b));
        //@ leak opt_view(_, _);
        None
    }
    #[inline]
    unsafe fn matching(a: usize, b: usize) -> Self::Output
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& <std::option::Option<(usize, usize)>>.own(currentThread, result) &*& [_](<std::option::Option<(usize, usize)>>.tw_view)(result, tw_match(a, b));
    //@ on_unwind_ens false;
    {
        //@ close_tuple_2_usize_own(currentThread, std_tuple_2_::<usize, usize> { 0: a, 1: b });
        //@ close <std::option::Option<(usize, usize)>>.own(currentThread, std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b }));
        //@ close opt_view(std::option::Option::Some(std_tuple_2_::<usize, usize> { 0: a, 1: b }), tw_match(a, b));
        //@ leak opt_view(_, _);
        Some((a, b))
    }
}

/// Emit Rejects regularly
enum RejectAndMatch {}

/*@
type_pred_def <RejectAndMatch>.tw_early = ram_early;
type_pred_def <SearchStep>.tw_view = step_view;
@*/

impl TwoWayStrategy for RejectAndMatch {
    type Output = SearchStep;

    #[inline]
    unsafe fn use_early_reject() -> bool
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& [_](<RejectAndMatch>.tw_early)(result);
    //@ on_unwind_ens false;
    {
        //@ close ram_early(true);
        //@ leak ram_early(true);
        true
    }
    #[inline]
    unsafe fn rejecting(a: usize, b: usize) -> Self::Output
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& <SearchStep>.own(currentThread, result) &*& [_](<SearchStep>.tw_view)(result, tw_reject(a, b));
    //@ on_unwind_ens false;
    {
        //@ close SearchStep_own(currentThread, SearchStep::Reject(a, b));
        //@ close step_view(SearchStep::Reject(a, b), tw_reject(a, b));
        //@ leak step_view(_, _);
        SearchStep::Reject(a, b)
    }
    #[inline]
    unsafe fn matching(a: usize, b: usize) -> Self::Output
    //@ req thread_token(currentThread);
    //@ ens thread_token(currentThread) &*& <SearchStep>.own(currentThread, result) &*& [_](<SearchStep>.tw_view)(result, tw_match(a, b));
    //@ on_unwind_ens false;
    {
        //@ close SearchStep_own(currentThread, SearchStep::Match(a, b));
        //@ close step_view(SearchStep::Match(a, b), tw_match(a, b));
        //@ leak step_view(_, _);
        SearchStep::Match(a, b)
    }
}

/// SIMD search for short needles based on
/// Wojciech Muła's "SIMD-friendly algorithms for substring searching"[0]
///
/// It skips ahead by the vector width on each iteration (rather than the needle length as two-way
/// does) by probing the first and last byte of the needle for the whole vector width
/// and only doing full needle comparisons when the vectorized probe indicated potential matches.
///
/// Since the x86_64 baseline only offers SSE2 we only use u8x16 here.
/// If we ever ship std with for x86-64-v3 or adapt this for other platforms then wider vectors
/// should be evaluated.
///
/// Similarly, on LoongArch the 128-bit LSX vector extension is the baseline,
/// so we also use `u8x16` there. Wider vector widths may be considered
/// for future LoongArch extensions (e.g., LASX).
///
/// For haystacks smaller than vector-size + needle length it falls back to
/// a naive O(n*m) search so this implementation should not be called on larger needles.
///
/// [0]: http://0x80.pl/articles/simd-strfind.html#sse-avx2
#[cfg(any(
    all(target_arch = "x86_64", target_feature = "sse2"),
    all(target_arch = "loongarch64", target_feature = "lsx"),
    all(target_arch = "aarch64", target_feature = "neon")
))]
#[inline]
fn simd_contains(needle: &str, haystack: &str) -> Option<bool> {
    let needle = needle.as_bytes();
    let haystack = haystack.as_bytes();

    debug_assert!(needle.len() > 1);

    use crate::ops::BitAnd;
    use crate::simd::cmp::SimdPartialEq;
    use crate::simd::{mask8x16 as Mask, u8x16 as Block};

    let first_probe = needle[0];
    let last_byte_offset = needle.len() - 1;

    // the offset used for the 2nd vector
    let second_probe_offset = if needle.len() == 2 {
        // never bail out on len=2 needles because the probes will fully cover them and have
        // no degenerate cases.
        1
    } else {
        // try a few bytes in case first and last byte of the needle are the same
        let Some(second_probe_offset) =
            (needle.len().saturating_sub(4)..needle.len()).rfind(|&idx| needle[idx] != first_probe)
        else {
            // fall back to other search methods if we can't find any different bytes
            // since we could otherwise hit some degenerate cases
            return None;
        };
        second_probe_offset
    };

    // do a naive search if the haystack is too small to fit
    if haystack.len() < Block::LEN + last_byte_offset {
        return Some(haystack.windows(needle.len()).any(|c| c == needle));
    }

    let first_probe: Block = Block::splat(first_probe);
    let second_probe: Block = Block::splat(needle[second_probe_offset]);
    // first byte are already checked by the outer loop. to verify a match only the
    // remainder has to be compared.
    let trimmed_needle = &needle[1..];

    // this #[cold] is load-bearing, benchmark before removing it...
    let check_mask = #[cold]
    |idx, mask: u16, skip: bool| -> bool {
        if skip {
            return false;
        }

        // and so is this. optimizations are weird.
        let mut mask = mask;

        while mask != 0 {
            let trailing = mask.trailing_zeros();
            let offset = idx + trailing as usize + 1;
            // SAFETY: mask is between 0 and 15 trailing zeroes, we skip one additional byte that was already compared
            // and then take trimmed_needle.len() bytes. This is within the bounds defined by the outer loop
            unsafe {
                let sub = haystack.get_unchecked(offset..).get_unchecked(..trimmed_needle.len());
                if small_slice_eq(sub, trimmed_needle) {
                    return true;
                }
            }
            mask &= !(1 << trailing);
        }
        false
    };

    let test_chunk = |idx| -> u16 {
        // SAFETY: this requires at least LANES bytes being readable at idx
        // that is ensured by the loop ranges (see comments below)
        let a: Block = unsafe { haystack.as_ptr().add(idx).cast::<Block>().read_unaligned() };
        // SAFETY: this requires LANES + block_offset bytes being readable at idx
        let b: Block = unsafe {
            haystack.as_ptr().add(idx).add(second_probe_offset).cast::<Block>().read_unaligned()
        };
        let eq_first: Mask = a.simd_eq(first_probe);
        let eq_last: Mask = b.simd_eq(second_probe);
        let both = eq_first.bitand(eq_last);
        both.to_bitmask() as u16
    };

    let mut i = 0;
    let mut result = false;
    // The loop condition must ensure that there's enough headroom to read LANE bytes,
    // and not only at the current index but also at the index shifted by block_offset
    const UNROLL: usize = 4;
    while i + last_byte_offset + UNROLL * Block::LEN < haystack.len() && !result {
        let mut masks = [0u16; UNROLL];
        for j in 0..UNROLL {
            masks[j] = test_chunk(i + j * Block::LEN);
        }
        for j in 0..UNROLL {
            let mask = masks[j];
            if mask != 0 {
                result |= check_mask(i + j * Block::LEN, mask, result);
            }
        }
        i += UNROLL * Block::LEN;
    }
    while i + last_byte_offset + Block::LEN < haystack.len() && !result {
        let mask = test_chunk(i);
        if mask != 0 {
            result |= check_mask(i, mask, result);
        }
        i += Block::LEN;
    }

    // Process the tail that didn't fit into LANES-sized steps.
    // This simply repeats the same procedure but as right-aligned chunk instead
    // of a left-aligned one. The last byte must be exactly flush with the string end so
    // we don't miss a single byte or read out of bounds.
    let i = haystack.len() - last_byte_offset - Block::LEN;
    let mask = test_chunk(i);
    if mask != 0 {
        result |= check_mask(i, mask, result);
    }

    Some(result)
}

/// Compares short slices for equality.
///
/// It avoids a call to libc's memcmp which is faster on long slices
/// due to SIMD optimizations but it incurs a function call overhead.
///
/// # Safety
///
/// Both slices must have the same length.
#[cfg(any(
    all(target_arch = "x86_64", any(kani, target_feature = "sse2")),
    all(target_arch = "loongarch64", target_feature = "lsx"),
    all(target_arch = "aarch64", target_feature = "neon")
))]
#[inline]
#[requires(x.len() == y.len())]
unsafe fn small_slice_eq(x: &[u8], y: &[u8]) -> bool {
    debug_assert_eq!(x.len(), y.len());
    // This function is adapted from
    // https://github.com/BurntSushi/memchr/blob/8037d11b4357b0f07be2bb66dc2659d9cf28ad32/src/memmem/util.rs#L32

    // If we don't have enough bytes to do 4-byte at a time loads, then
    // fall back to the naive slow version.
    //
    // Potential alternative: We could do a copy_nonoverlapping combined with a mask instead
    // of a loop. Benchmark it.
    if x.len() < 4 {
        for (&b1, &b2) in x.iter().zip(y) {
            if b1 != b2 {
                return false;
            }
        }
        return true;
    }
    // When we have 4 or more bytes to compare, then proceed in chunks of 4 at
    // a time using unaligned loads.
    //
    // Also, why do 4 byte loads instead of, say, 8 byte loads? The reason is
    // that this particular version of memcmp is likely to be called with tiny
    // needles. That means that if we do 8 byte loads, then a higher proportion
    // of memcmp calls will use the slower variant above. With that said, this
    // is a hypothesis and is only loosely supported by benchmarks. There's
    // likely some improvement that could be made here. The main thing here
    // though is to optimize for latency, not throughput.

    // SAFETY: Via the conditional above, we know that both `px` and `py`
    // have the same length, so `px < pxend` implies that `py < pyend`.
    // Thus, dereferencing both `px` and `py` in the loop below is safe.
    //
    // Moreover, we set `pxend` and `pyend` to be 4 bytes before the actual
    // end of `px` and `py`. Thus, the final dereference outside of the
    // loop is guaranteed to be valid. (The final comparison will overlap with
    // the last comparison done in the loop for lengths that aren't multiples
    // of four.)
    //
    // Finally, we needn't worry about alignment here, since we do unaligned
    // loads.
    unsafe {
        let (mut px, mut py) = (x.as_ptr(), y.as_ptr());
        let (pxend, pyend) = (px.add(x.len() - 4), py.add(y.len() - 4));
        #[loop_invariant(crate::ub_checks::same_allocation(on_entry(px), px)
        && crate::ub_checks::same_allocation(on_entry(py), py)
        && px.addr() >= on_entry(px).addr()
        && py.addr() >= on_entry(py).addr()
        && px.addr() - on_entry(px).addr() == py.addr() - on_entry(py).addr())]
        while px < pxend {
            let vx = (px as *const u32).read_unaligned();
            let vy = (py as *const u32).read_unaligned();
            if vx != vy {
                return false;
            }
            px = px.add(4);
            py = py.add(4);
        }
        let vx = (pxend as *const u32).read_unaligned();
        let vy = (pyend as *const u32).read_unaligned();
        vx == vy
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
pub mod verify {
    use super::*;

    #[cfg(all(kani, target_arch = "x86_64"))] // only called on x86
    #[kani::proof]
    #[kani::unwind(4)]
    pub fn check_small_slice_eq() {
        // TODO: ARR_SIZE can be `std::usize::MAX` with cbmc argument
        // `--arrays-uf-always`
        const ARR_SIZE: usize = 1000;
        let x: [u8; ARR_SIZE] = kani::any();
        let y: [u8; ARR_SIZE] = kani::any();
        let xs = kani::slice::any_slice_of_array(&x);
        let ys = kani::slice::any_slice_of_array(&y);
        kani::assume(xs.len() == ys.len());
        unsafe {
            small_slice_eq(xs, ys);
        }
    }

    #[cfg(all(kani, target_arch = "x86_64"))] // only called on x86
    #[kani::proof]
    #[kani::unwind(4)]
    pub fn check_small_slice_eq_empty() {
        let ptr_x = kani::any_where::<usize, _>(|val| *val != 0) as *const u8;
        let ptr_y = kani::any_where::<usize, _>(|val| *val != 0) as *const u8;
        kani::assume(ptr_x.is_aligned());
        kani::assume(ptr_y.is_aligned());
        assert_eq!(
            unsafe {
                small_slice_eq(
                    crate::slice::from_raw_parts(ptr_x, 0),
                    crate::slice::from_raw_parts(ptr_y, 0),
                )
            },
            true
        );
    }
}
