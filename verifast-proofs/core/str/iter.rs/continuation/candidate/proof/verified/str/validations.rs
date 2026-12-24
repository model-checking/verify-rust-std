// SCAFFOLDING: extract of library/core/src/str/validations.rs (lines 8-114 and 259-288, unchanged).
// run_utf8_validation and the Kani module are left out: iter.rs does not use them.
/// Returns the initial codepoint accumulator for the first byte.
/// The first byte is special, only want bottom 5 bits for width 2, 4 bits
/// for width 3, and 3 bits for width 4.
#[inline]
const fn utf8_first_byte(byte: u8, width: u32) -> u32 {
    (byte & (0x7F >> width)) as u32
}

/// Returns the value of `ch` updated with continuation byte `byte`.
#[inline]
const fn utf8_acc_cont_byte(ch: u32, byte: u8) -> u32 {
    (ch << 6) | (byte & CONT_MASK) as u32
}

/// Checks whether the byte is a UTF-8 continuation byte (i.e., starts with the
/// bits `10`).
#[inline]
pub(super) const fn utf8_is_cont_byte(byte: u8) -> bool
//@ req true;
//@ ens result == is_utf8_tail(byte);
//@ on_unwind_ens false;
//@ safety_proof { let outcome = call(); match outcome { returning(r) => { close bool_own(_t, r); } unwinding => {} } }
{
    (byte as i8) < -64
}

/// Reads the next code point out of a byte iterator (assuming a
/// UTF-8-like encoding).
///
/// # Safety
///
/// `bytes` must produce a valid UTF-8-like (UTF-8 or WTF-8) string
#[unstable(feature = "str_internals", issue = "none")]
#[inline]
// ASSUMED (challenge assumption 3, validations.rs is functionally correct): decodes and removes the first UTF-8 sequence.
pub unsafe fn next_code_point<'a, I: Iterator<Item = &'a u8>>(bytes: &mut I) -> Option<u32>
//@ req *bytes |-> ?it0 &*& std::slice::byte_iter_slice::<I>(it0) == some(?s0) &*& [?f](s0 as *u8)[..s0.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
/*@
ens *bytes |-> ?it1 &*& [f](s0 as *u8)[..s0.len()] |-> bs &*& std::slice::byte_iter_slice::<I>(it1) == some(?s1) &*&
    match result {
        Option::None => bs == [] &*& s1 == s0,
        Option::Some(c) =>
            bs != [] &*& (0 <= c && c <= 0xD7FF || 0xE000 <= c && c <= 0x10FFFF) &*&
            s1 as *u8 == s0 as *u8 + utf8_seq_len(head(bs)) &*& s1.len() == s0.len() - utf8_seq_len(head(bs))
    };
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    // Decode UTF-8
    let x = *bytes.next()?;
    if x < 128 {
        return Some(x as u32);
    }

    // Multibyte case follows
    // Decode from a byte combination out of: [[[x y] z] w]
    // NOTE: Performance is sensitive to the exact formulation here
    let init = utf8_first_byte(x, 2);
    // SAFETY: `bytes` produces an UTF-8-like string,
    // so the iterator must produce a value here.
    let y = unsafe { *bytes.next().unwrap_unchecked() };
    let mut ch = utf8_acc_cont_byte(init, y);
    if x >= 0xE0 {
        // [[x y z] w] case
        // 5th bit in 0xE0 .. 0xEF is always clear, so `init` is still valid
        // SAFETY: `bytes` produces an UTF-8-like string,
        // so the iterator must produce a value here.
        let z = unsafe { *bytes.next().unwrap_unchecked() };
        let y_z = utf8_acc_cont_byte((y & CONT_MASK) as u32, z);
        ch = init << 12 | y_z;
        if x >= 0xF0 {
            // [x y z w] case
            // use only the lower 3 bits of `init`
            // SAFETY: `bytes` produces an UTF-8-like string,
            // so the iterator must produce a value here.
            let w = unsafe { *bytes.next().unwrap_unchecked() };
            ch = (init & 7) << 18 | utf8_acc_cont_byte(y_z, w);
        }
    }

    Some(ch)
}

/// Reads the last code point out of a byte iterator (assuming a
/// UTF-8-like encoding).
///
/// # Safety
///
/// `bytes` must produce a valid UTF-8-like (UTF-8 or WTF-8) string
#[inline]
// ASSUMED (challenge assumption 3): decodes and removes the last UTF-8 sequence, so what is left is valid UTF-8.
pub(super) unsafe fn next_code_point_reverse<'a, I>(bytes: &mut I) -> Option<u32>
where
    I: DoubleEndedIterator<Item = &'a u8>,
//@ req *bytes |-> ?it0 &*& std::slice::byte_iter_slice::<I>(it0) == some(?s0) &*& [?f](s0 as *u8)[..s0.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
/*@
ens *bytes |-> ?it1 &*& [f](s0 as *u8)[..s0.len()] |-> bs &*& std::slice::byte_iter_slice::<I>(it1) == some(?s1) &*&
    match result {
        Option::None => bs == [] &*& s1 == s0,
        Option::Some(c) =>
            bs != [] &*& (0 <= c && c <= 0xD7FF || 0xE000 <= c && c <= 0x10FFFF) &*&
            s1 as *u8 == s0 as *u8 &*& 0 <= s1.len() &*& s1.len() < s0.len() &*& is_valid_utf8(take(s1.len(), bs)) == true
    };
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    // Decode UTF-8
    let w = match *bytes.next_back()? {
        next_byte if next_byte < 128 => return Some(next_byte as u32),
        back_byte => back_byte,
    };

    // Multibyte case follows
    // Decode from a byte combination out of: [x [y [z w]]]
    let mut ch;
    // SAFETY: `bytes` produces an UTF-8-like string,
    // so the iterator must produce a value here.
    let z = unsafe { *bytes.next_back().unwrap_unchecked() };
    ch = utf8_first_byte(z, 2);
    if utf8_is_cont_byte(z) {
        // SAFETY: `bytes` produces an UTF-8-like string,
        // so the iterator must produce a value here.
        let y = unsafe { *bytes.next_back().unwrap_unchecked() };
        ch = utf8_first_byte(y, 3);
        if utf8_is_cont_byte(y) {
            // SAFETY: `bytes` produces an UTF-8-like string,
            // so the iterator must produce a value here.
            let x = unsafe { *bytes.next_back().unwrap_unchecked() };
            ch = utf8_first_byte(x, 4);
            ch = utf8_acc_cont_byte(ch, y);
        }
        ch = utf8_acc_cont_byte(ch, z);
    }
    ch = utf8_acc_cont_byte(ch, w);

    Some(ch)
}
const UTF8_CHAR_WIDTH: &[u8; 256] = &[
    // 1  2  3  4  5  6  7  8  9  A  B  C  D  E  F
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, // 0
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, // 1
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, // 2
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, // 3
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, // 4
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, // 5
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, // 6
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, // 7
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // 8
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // 9
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // A
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // B
    0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, // C
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, // D
    3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, // E
    4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, // F
];

/// Given a first byte, determines how many bytes are in this UTF-8 character.
#[unstable(feature = "str_internals", issue = "none")]
#[must_use]
#[inline]
// ASSUMED (challenge assumption 3): the table above.
pub const fn utf8_char_width(b: u8) -> usize
//@ req true;
//@ ens result == if b <= 0x7F { 1 } else if b < 0xC2 { 0 } else if b <= 0xDF { 2 } else if b <= 0xEF { 3 } else if b <= 0xF4 { 4 } else { 0 };
//@ on_unwind_ens false;
//@ safety_proof { let outcome = call(); match outcome { returning(r) => { close usize_own(_t, r); } unwinding => {} } }
//@ assume_correct
{
    UTF8_CHAR_WIDTH[b as usize] as usize
}

/// Mask of the value bits of a continuation byte.
const CONT_MASK: u8 = 0b0011_1111;
