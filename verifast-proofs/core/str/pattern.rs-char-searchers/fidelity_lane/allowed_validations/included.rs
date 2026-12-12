const CONT_MASK: u8 = 0b0011_1111;
/// Returns the initial codepoint accumulator for the first byte.
/// The first byte is special, only want bottom 5 bits for width 2, 4 bits
/// for width 3, and 3 bits for width 4.
#[inline]
const fn utf8_first_byte(byte: u8, width: u32) -> u32 
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
//@ assume_correct
{
    (byte & (0x7F >> width)) as u32
}

/// Returns the value of `ch` updated with continuation byte `byte`.
#[inline]
const fn utf8_acc_cont_byte(ch: u32, byte: u8) -> u32 
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
//@ assume_correct
{
    (ch << 6) | (byte & CONT_MASK) as u32
}

/// Checks whether the byte is a UTF-8 continuation byte (i.e., starts with the
/// bits `10`).
#[inline]
pub const fn utf8_is_cont_byte(byte: u8) -> bool 
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
//@ assume_correct
{
    (byte as i8) < -64
}

/// Reads the next code point out of a byte iterator (assuming a
/// UTF-8-like encoding).
///
/// # Safety
///
/// `bytes` must produce a valid UTF-8-like (UTF-8 or WTF-8) string
#[inline]
pub unsafe fn next_code_point<'a, I: Iterator<Item = &'a u8>>(bytes: &mut I) -> Option<u32> /*@
req *bytes |-> ?old &*& std::slice::byte_iter_slice(old) == some(?s) &*&
    [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
@*/
/*@
ens [f](s as *u8)[..s.len()] |-> bs &*& *bytes |-> ?new &*&
    std::slice::byte_iter_slice(new) == some(?s1) &*&
    match result {
        Option::None => bs == [] &*& s1 == s,
        Option::Some(x) =>
            bs != [] &*& is_unicode_scalar_value(x as char) == true &*&
            char_utf8(x as char) == take(utf8_seq_len(head(bs)), bs) &*&
            char_len_utf8(x as char) == utf8_seq_len(head(bs)) &*& utf8_seq_len(head(bs)) <= s.len() &*&
            is_valid_utf8(drop(utf8_seq_len(head(bs)),bs)) == true &*&
            s1 as *u8 == s as *u8 + utf8_seq_len(head(bs)) &*&
            s1.len() == s.len() - utf8_seq_len(head(bs))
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
pub unsafe fn next_code_point_reverse<'a, I>(bytes: &mut I) -> Option<u32>
where
    I: DoubleEndedIterator<Item = &'a u8>,
/*@
req *bytes |-> ?old &*& std::slice::byte_iter_slice(old) == some(?s) &*&
    [?f](s as *u8)[..s.len()] |-> ?bs &*& is_valid_utf8(bs) == true;
@*/
/*@
ens [f](s as *u8)[..s.len()] |-> bs &*& *bytes |-> ?new &*&
    std::slice::byte_iter_slice(new) == some(?s1) &*&
    match result {
        Option::None => bs == [] &*& s1 == s,
        Option::Some(x) =>
            bs != [] &*& is_unicode_scalar_value(x as char) == true &*&
            s1 as *u8 == s as *u8 &*&
            s1.len() == s.len() - char_len_utf8(x as char) &*&
            char_len_utf8(x as char) <= s.len() &*&
            drop(s1.len(), bs) == char_utf8(x as char) &*&
            utf8_seq_len(nth(s1.len(), bs)) == char_len_utf8(x as char) &*&
            is_valid_utf8(take(s1.len(), bs)) == true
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

