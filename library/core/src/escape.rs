//! Helper code for character escaping.

use crate::ascii;
#[cfg(kani)]
use crate::kani;

#[cfg(kani)]
fn slice_is_ascii_bounded<const N: usize>(bytes: &[u8]) -> bool {
    let mut i = 0;
    while i < N {
        if i < bytes.len() && bytes[i] > 0x7F {
            return false;
        }
        i += 1;
    }
    true
}
use crate::fmt::{self, Write};
use crate::marker::PhantomData;
use crate::num::NonZero;
use crate::ops::Range;

const HEX_DIGITS: [ascii::Char; 16] = *b"0123456789abcdef".as_ascii().unwrap();

/// Escapes a character with `\x` representation.
///
/// Returns a buffer with the escaped representation and its corresponding range.
#[inline]
#[cfg_attr(kani, kani::ensures(|result| result.1.start == 0 && result.1.end == 2 && result.0[0] == ascii::Char::ReverseSolidus && result.0[1] == a))]
const fn backslash<const N: usize>(a: ascii::Char) -> ([ascii::Char; N], Range<u8>) {
    const { assert!(N >= 2) };

    let mut output = [ascii::Char::Null; N];

    output[0] = ascii::Char::ReverseSolidus;
    output[1] = a;

    (output, 0..2)
}

/// Escapes a character with `\xNN` representation.
///
/// Returns a buffer with the escaped representation and its corresponding range.
#[inline]
#[cfg_attr(kani, kani::ensures(|result| result.1.start == 0 && result.1.end == 4 && result.0[0] == ascii::Char::ReverseSolidus && result.0[1] == ascii::Char::SmallX && result.0[2] == HEX_DIGITS[(byte >> 4) as usize] && result.0[3] == HEX_DIGITS[(byte & 0xf) as usize]))]
const fn hex_escape<const N: usize>(byte: u8) -> ([ascii::Char; N], Range<u8>) {
    const { assert!(N >= 4) };

    let mut output = [ascii::Char::Null; N];

    let hi = HEX_DIGITS[(byte >> 4) as usize];
    let lo = HEX_DIGITS[(byte & 0xf) as usize];

    output[0] = ascii::Char::ReverseSolidus;
    output[1] = ascii::Char::SmallX;
    output[2] = hi;
    output[3] = lo;

    (output, 0..4)
}

/// Returns a buffer with the verbatim character and its corresponding range.
#[inline]
#[cfg_attr(kani, kani::ensures(|result| result.1.start == 0 && result.1.end == 1 && result.0[0] == a))]
const fn verbatim<const N: usize>(a: ascii::Char) -> ([ascii::Char; N], Range<u8>) {
    const { assert!(N >= 1) };

    let mut output = [ascii::Char::Null; N];

    output[0] = a;

    (output, 0..1)
}

/// Escapes an ASCII character.
///
/// Returns a buffer with the escaped representation and its corresponding range.
#[cfg_attr(
    kani,
    kani::ensures(|result| result.1.start == 0
        && result.1.end >= 1
        && result.1.end <= 4
        && (result.1.end as usize) <= N
        && result.0[0].to_u8() <= 0x7F
        && (result.1.end < 2 || result.0[1].to_u8() <= 0x7F)
        && (result.1.end < 3 || result.0[2].to_u8() <= 0x7F)
        && (result.1.end < 4 || result.0[3].to_u8() <= 0x7F)
        && (result.1.end != 1 || result.0[0].to_u8() == byte)
        && (result.1.end < 2 || result.0[0] == ascii::Char::ReverseSolidus))
)]
const fn escape_ascii<const N: usize>(byte: u8) -> ([ascii::Char; N], Range<u8>) {
    const { assert!(N >= 4) };

    #[cfg(feature = "optimize_for_size")]
    {
        match byte {
            b'\t' => backslash(ascii::Char::SmallT),
            b'\r' => backslash(ascii::Char::SmallR),
            b'\n' => backslash(ascii::Char::SmallN),
            b'\\' => backslash(ascii::Char::ReverseSolidus),
            b'\'' => backslash(ascii::Char::Apostrophe),
            b'"' => backslash(ascii::Char::QuotationMark),
            0x00..=0x1F | 0x7F => hex_escape(byte),
            _ => match ascii::Char::from_u8(byte) {
                Some(a) => verbatim(a),
                None => hex_escape(byte),
            },
        }
    }

    #[cfg(not(feature = "optimize_for_size"))]
    {
        /// Lookup table helps us determine how to display character.
        ///
        /// Since ASCII characters will always be 7 bits, we can exploit this to store the 8th bit to
        /// indicate whether the result is escaped or unescaped.
        ///
        /// We additionally use 0x80 (escaped NUL character) to indicate hex-escaped bytes, since
        /// escaped NUL will not occur.
        const LOOKUP: [u8; 256] = {
            let mut arr = [0; 256];
            let mut idx = 0;
            while idx <= 255 {
                arr[idx] = match idx as u8 {
                    // use 8th bit to indicate escaped
                    b'\t' => 0x80 | b't',
                    b'\r' => 0x80 | b'r',
                    b'\n' => 0x80 | b'n',
                    b'\\' => 0x80 | b'\\',
                    b'\'' => 0x80 | b'\'',
                    b'"' => 0x80 | b'"',

                    // use NUL to indicate hex-escaped
                    0x00..=0x1F | 0x7F..=0xFF => 0x80 | b'\0',

                    idx => idx,
                };
                idx += 1;
            }
            arr
        };

        let lookup = LOOKUP[byte as usize];

        // 8th bit indicates escape
        let lookup_escaped = lookup & 0x80 != 0;

        // SAFETY: We explicitly mask out the eighth bit to get a 7-bit ASCII character.
        let lookup_ascii = unsafe { ascii::Char::from_u8_unchecked(lookup & 0x7F) };

        if lookup_escaped {
            // NUL indicates hex-escaped
            if matches!(lookup_ascii, ascii::Char::Null) {
                hex_escape(byte)
            } else {
                backslash(lookup_ascii)
            }
        } else {
            verbatim(lookup_ascii)
        }
    }
}

/// Escapes a character with `\u{NNNN}` representation.
///
/// Returns a buffer with the escaped representation and its corresponding range.
#[cfg_attr(kani, kani::ensures(|result| result.1.start <= 5 && result.1.end == N as u8 && result.1.start < result.1.end && result.0[result.1.start as usize] == ascii::Char::ReverseSolidus && result.0[result.1.start as usize + 1] == ascii::Char::SmallU && result.0[result.1.start as usize + 2] == ascii::Char::LeftCurlyBracket && result.0[9] == ascii::Char::RightCurlyBracket))]
const fn escape_unicode<const N: usize>(c: char) -> ([ascii::Char; N], Range<u8>) {
    const { assert!(N >= 10 && N < u8::MAX as usize) };

    let c = c as u32;

    // OR-ing `1` ensures that for `c == 0` the code computes that
    // one digit should be printed.
    let start = (c | 1).leading_zeros() as usize / 4 - 2;

    let mut output = [ascii::Char::Null; N];
    output[3] = HEX_DIGITS[((c >> 20) & 15) as usize];
    output[4] = HEX_DIGITS[((c >> 16) & 15) as usize];
    output[5] = HEX_DIGITS[((c >> 12) & 15) as usize];
    output[6] = HEX_DIGITS[((c >> 8) & 15) as usize];
    output[7] = HEX_DIGITS[((c >> 4) & 15) as usize];
    output[8] = HEX_DIGITS[((c >> 0) & 15) as usize];
    output[9] = ascii::Char::RightCurlyBracket;
    output[start + 0] = ascii::Char::ReverseSolidus;
    output[start + 1] = ascii::Char::SmallU;
    output[start + 2] = ascii::Char::LeftCurlyBracket;

    (output, (start as u8)..(N as u8))
}

#[derive(Clone, Copy)]
union MaybeEscapedCharacter<const N: usize> {
    pub escape_seq: [ascii::Char; N],
    pub literal: char,
}

/// Marker type to indicate that the character is always escaped,
/// used to optimize the iterator implementation.
#[derive(Clone, Copy)]
pub(crate) struct AlwaysEscaped;

/// Marker type to indicate that the character may be escaped,
/// used to optimize the iterator implementation.
#[derive(Clone, Copy)]
pub(crate) struct MaybeEscaped;

/// An iterator over a possibly escaped character.
#[derive(Clone)]
pub(crate) struct EscapeIterInner<const N: usize, ESCAPING> {
    // Invariant:
    //
    // If `alive.end <= Self::LITERAL_ESCAPE_START`, `data` must contain
    // printable ASCII characters in the `alive` range of its `escape_seq` variant.
    //
    // If `alive.end > Self::LITERAL_ESCAPE_START`, `data` must contain a
    // `char` in its `literal` variant, and the `alive` range must have a
    // length of at most `1`.
    data: MaybeEscapedCharacter<N>,
    alive: Range<u8>,
    escaping: PhantomData<ESCAPING>,
}

impl<const N: usize, ESCAPING> EscapeIterInner<N, ESCAPING> {
    const LITERAL_ESCAPE_START: u8 = 128;

    /// # Safety
    ///
    /// `data.escape_seq` must contain an escape sequence in the range given by `alive`.
    #[inline]
    #[cfg_attr(kani, kani::requires(alive.start <= alive.end && (alive.end as usize) <= N))]
    #[cfg_attr(kani, kani::ensures(|result| result.alive.start == old(alive.start) && result.alive.end == old(alive.end) && result.alive.end <= Self::LITERAL_ESCAPE_START))]
    const unsafe fn new(data: MaybeEscapedCharacter<N>, alive: Range<u8>) -> Self {
        // Longer escape sequences are not useful given `alive.end` is at most
        // `Self::LITERAL_ESCAPE_START`.
        const { assert!(N < Self::LITERAL_ESCAPE_START as usize) };

        // Check bounds, which implicitly also checks the invariant
        // `alive.end <= Self::LITERAL_ESCAPE_START`.
        debug_assert!(alive.end <= (N + 1) as u8);

        Self { data, alive, escaping: PhantomData }
    }

    #[cfg_attr(kani, kani::ensures(|result| result.alive.start == 0 && result.alive.end == 2 && (result.alive.end as usize) <= N))]
    pub(crate) const fn backslash(c: ascii::Char) -> Self {
        let (escape_seq, alive) = backslash(c);
        // SAFETY: `escape_seq` contains an escape sequence in the range given by `alive`.
        unsafe { Self::new(MaybeEscapedCharacter { escape_seq }, alive) }
    }

    #[cfg_attr(kani, kani::ensures(|result| result.alive.start == 0 && result.alive.end >= 1 && result.alive.end <= 4 && (result.alive.end as usize) <= N))]
    pub(crate) const fn ascii(c: u8) -> Self {
        let (escape_seq, alive) = escape_ascii(c);
        // SAFETY: `escape_seq` contains an escape sequence in the range given by `alive`.
        unsafe { Self::new(MaybeEscapedCharacter { escape_seq }, alive) }
    }

    #[cfg_attr(kani, kani::ensures(|result| result.alive.start <= 5 && result.alive.end == N as u8 && result.alive.end < Self::LITERAL_ESCAPE_START))]
    pub(crate) const fn unicode(c: char) -> Self {
        let (escape_seq, alive) = escape_unicode(c);
        // SAFETY: `escape_seq` contains an escape sequence in the range given by `alive`.
        unsafe { Self::new(MaybeEscapedCharacter { escape_seq }, alive) }
    }

    #[inline]
    #[cfg_attr(kani, kani::ensures(|result| result.alive.start == 0 && result.alive.end == 0))]
    pub(crate) const fn empty() -> Self {
        // SAFETY: `0..0` ensures an empty escape sequence.
        unsafe { Self::new(MaybeEscapedCharacter { escape_seq: [ascii::Char::Null; N] }, 0..0) }
    }

    #[inline]
    #[cfg_attr(kani, kani::requires(self.alive.start <= self.alive.end))]
    #[cfg_attr(kani, kani::ensures(|result| *result == usize::from(self.alive.end - self.alive.start)))]
    pub(crate) fn len(&self) -> usize {
        usize::from(self.alive.end - self.alive.start)
    }

    #[inline]
    #[cfg_attr(kani, kani::requires(self.alive.start <= self.alive.end))]
    #[cfg_attr(kani, kani::modifies(self))]
    #[cfg_attr(kani, kani::ensures(|result| self.alive.end == old(self.alive.end) && self.alive.start >= old(self.alive.start) && self.alive.start <= self.alive.end && match *result { Ok(()) => usize::from(self.alive.start - old(self.alive.start)) == n, Err(rem) => self.alive.start == self.alive.end && usize::from(old(self.alive.end) - old(self.alive.start)) + rem.get() == n }))]
    pub(crate) fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        self.alive.advance_by(n)
    }

    #[inline]
    #[cfg_attr(kani, kani::requires(self.alive.start <= self.alive.end && (self.alive.end as usize) <= N && N < Self::LITERAL_ESCAPE_START as usize))]
    #[cfg_attr(kani, kani::modifies(self))]
    #[cfg_attr(kani, kani::ensures(|result| self.alive.start == old(self.alive.start) && self.alive.end <= old(self.alive.end) && self.alive.start <= self.alive.end && (self.alive.end as usize) <= N && match *result { Ok(()) => usize::from(old(self.alive.end) - self.alive.end) == n, Err(rem) => self.alive.start == self.alive.end && usize::from(old(self.alive.end) - old(self.alive.start)) + rem.get() == n }))]
    pub(crate) fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>> {
        self.alive.advance_back_by(n)
    }

    /// Returns a `char` if `self.data` contains one in its `literal` variant.
    #[inline]
    #[cfg_attr(kani, kani::requires(self.alive.end <= Self::LITERAL_ESCAPE_START || (self.alive.end == Self::LITERAL_ESCAPE_START + 1 && self.alive.start >= Self::LITERAL_ESCAPE_START && self.alive.start <= Self::LITERAL_ESCAPE_START + 1)))]
    #[cfg_attr(kani, kani::ensures(|result| result.is_some() == (self.alive.end > Self::LITERAL_ESCAPE_START)))]
    const fn to_char(&self) -> Option<char> {
        if self.alive.end > Self::LITERAL_ESCAPE_START {
            // SAFETY: We just checked that `self.data` contains a `char` in
            //         its `literal` variant.
            return Some(unsafe { self.data.literal });
        }

        None
    }

    /// Returns the printable ASCII characters in the `escape_seq` variant of `self.data`
    /// as a string.
    ///
    /// # Safety
    ///
    /// - `self.data` must contain printable ASCII characters in its `escape_seq` variant.
    /// - `self.alive` must be a valid range for `self.data.escape_seq`.
    #[inline]
    #[cfg_attr(kani, kani::requires(self.alive.start <= self.alive.end && (self.alive.end as usize) <= N && N < Self::LITERAL_ESCAPE_START as usize))]
    #[cfg_attr(kani, kani::ensures(|result| result.len() == usize::from(self.alive.end - self.alive.start) && slice_is_ascii_bounded::<N>(result.as_bytes())))]
    unsafe fn to_str_unchecked(&self) -> &str {
        debug_assert!(self.alive.end <= Self::LITERAL_ESCAPE_START);

        // SAFETY: The caller guarantees `self.data` contains printable ASCII
        //         characters in its `escape_seq` variant, and `self.alive` is
        //         a valid range for `self.data.escape_seq`.
        unsafe {
            self.data
                .escape_seq
                .get_unchecked(usize::from(self.alive.start)..usize::from(self.alive.end))
                .as_str()
        }
    }
}

impl<const N: usize> EscapeIterInner<N, AlwaysEscaped> {
    #[cfg_attr(kani, kani::requires(self.alive.start <= self.alive.end && (self.alive.end as usize) <= N && N < Self::LITERAL_ESCAPE_START as usize))]
    #[cfg_attr(kani, kani::modifies(self))]
    #[cfg_attr(kani, kani::ensures(|result| self.alive.end == old(self.alive.end) && self.alive.start <= self.alive.end && match *result { Some(b) => b <= 0x7F && self.alive.start == old(self.alive.start) + 1, None => self.alive.start == old(self.alive.start) && self.alive.start == self.alive.end }))]
    pub(crate) fn next(&mut self) -> Option<u8> {
        let i = self.alive.next()?;

        // SAFETY: The `AlwaysEscaped` marker guarantees that `self.data`
        //         contains printable ASCII characters in its `escape_seq`
        //         variant, and `i` is guaranteed to be a valid index for
        //         `self.data.escape_seq`.
        unsafe { Some(self.data.escape_seq.get_unchecked(usize::from(i)).to_u8()) }
    }

    #[cfg_attr(kani, kani::requires(self.alive.start <= self.alive.end && (self.alive.end as usize) <= N && N < Self::LITERAL_ESCAPE_START as usize))]
    #[cfg_attr(kani, kani::modifies(self))]
    #[cfg_attr(kani, kani::ensures(|result| self.alive.start == old(self.alive.start) && self.alive.start <= self.alive.end && match *result { Some(b) => b <= 0x7F && self.alive.end + 1 == old(self.alive.end), None => self.alive.end == old(self.alive.end) && self.alive.start == self.alive.end }))]
    pub(crate) fn next_back(&mut self) -> Option<u8> {
        let i = self.alive.next_back()?;

        // SAFETY: The `AlwaysEscaped` marker guarantees that `self.data`
        //         contains printable ASCII characters in its `escape_seq`
        //         variant, and `i` is guaranteed to be a valid index for
        //         `self.data.escape_seq`.
        unsafe { Some(self.data.escape_seq.get_unchecked(usize::from(i)).to_u8()) }
    }
}

impl<const N: usize> EscapeIterInner<N, MaybeEscaped> {
    // This is the only way to create any `EscapeIterInner` containing a `char` in
    // the `literal` variant of its `self.data`, meaning the `AlwaysEscaped` marker
    // guarantees that `self.data` contains printable ASCII characters in its
    // `escape_seq` variant.
    #[cfg_attr(kani, kani::ensures(|result| result.alive.start == Self::LITERAL_ESCAPE_START && result.alive.end == Self::LITERAL_ESCAPE_START + 1 && result.len() == 1))]
    pub(crate) const fn printable(c: char) -> Self {
        Self {
            data: MaybeEscapedCharacter { literal: c },
            // Uphold the invariant `alive.end > Self::LITERAL_ESCAPE_START`, and ensure
            // `len` behaves correctly for iterating through one character literal.
            alive: Self::LITERAL_ESCAPE_START..(Self::LITERAL_ESCAPE_START + 1),
            escaping: PhantomData,
        }
    }

    #[cfg_attr(kani, kani::requires((self.alive.start <= self.alive.end && (self.alive.end as usize) <= N && N < Self::LITERAL_ESCAPE_START as usize) || (self.alive.end == Self::LITERAL_ESCAPE_START + 1 && self.alive.start >= Self::LITERAL_ESCAPE_START && self.alive.start <= Self::LITERAL_ESCAPE_START + 1)))]
    #[cfg_attr(kani, kani::modifies(self))]
    #[cfg_attr(kani, kani::ensures(|result| self.alive.end == old(self.alive.end) && self.alive.start <= self.alive.end && match *result { Some(ch) => self.alive.start == old(self.alive.start) + 1 && (self.alive.end > Self::LITERAL_ESCAPE_START || ch.is_ascii()), None => self.alive.start == old(self.alive.start) && self.alive.start == self.alive.end }))]
    pub(crate) fn next(&mut self) -> Option<char> {
        let i = self.alive.next()?;

        if let Some(c) = self.to_char() {
            return Some(c);
        }

        // SAFETY: At this point, `self.data` must contain printable ASCII
        //         characters in its `escape_seq` variant, and `i` is
        //         guaranteed to be a valid index for `self.data.escape_seq`.
        Some(char::from(unsafe { self.data.escape_seq.get_unchecked(usize::from(i)).to_u8() }))
    }
}

impl<const N: usize> fmt::Display for EscapeIterInner<N, AlwaysEscaped> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // SAFETY: The `AlwaysEscaped` marker guarantees that `self.data`
        //         contains printable ASCII chars, and `self.alive` is
        //         guaranteed to be a valid range for `self.data`.
        f.write_str(unsafe { self.to_str_unchecked() })
    }
}

impl<const N: usize> fmt::Display for EscapeIterInner<N, MaybeEscaped> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(c) = self.to_char() {
            return if self.alive.is_empty() { Ok(()) } else { f.write_char(c) };
        }

        // SAFETY: At this point, `self.data` must contain printable ASCII
        //         characters in its `escape_seq` variant, and `self.alive`
        //         is guaranteed to be a valid range for `self.data`.
        f.write_str(unsafe { self.to_str_unchecked() })
    }
}

impl<const N: usize> fmt::Debug for EscapeIterInner<N, AlwaysEscaped> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("EscapeIterInner").field(&format_args!("'{}'", self)).finish()
    }
}

impl<const N: usize> fmt::Debug for EscapeIterInner<N, MaybeEscaped> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("EscapeIterInner").field(&format_args!("'{}'", self)).finish()
    }
}

#[cfg(kani)]
mod verify {
    use super::*;

    fn any_ascii_char() -> ascii::Char {
        let b: u8 = kani::any();
        kani::assume(b <= 0x7F);
        // SAFETY: `b <= 0x7F` was just assumed.
        unsafe { ascii::Char::from_u8_unchecked(b) }
    }

    fn slices_eq_bounded<const M: usize>(a: &[u8], b: &[u8]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        let mut i = 0;
        while i < M {
            if i < a.len() && a[i] != b[i] {
                return false;
            }
            i += 1;
        }
        true
    }

    struct BufWriter {
        buf: [u8; 32],
        len: usize,
    }

    impl BufWriter {
        fn new() -> Self {
            Self { buf: [0; 32], len: 0 }
        }

        fn as_bytes(&self) -> &[u8] {
            &self.buf[..self.len]
        }
    }

    impl fmt::Write for BufWriter {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            let bytes = s.as_bytes();
            if self.len + bytes.len() > self.buf.len() {
                return Err(fmt::Error);
            }
            self.buf[self.len..self.len + bytes.len()].copy_from_slice(bytes);
            self.len += bytes.len();
            Ok(())
        }
    }

    #[kani::proof_for_contract(backslash)]
    fn verify_backslash() {
        let a = any_ascii_char();
        let (buf, range) = backslash::<4>(a);
        kani::cover(a == ascii::Char::Null, "backslash null");
        kani::cover(a == ascii::Char::Delete, "backslash del");
        kani::cover(a == ascii::Char::ReverseSolidus, "backslash reverse solidus");
        assert!(range == (0..2));
        assert!(buf[0] == ascii::Char::ReverseSolidus && buf[1] == a);
    }

    #[kani::proof_for_contract(hex_escape)]
    fn verify_hex_escape() {
        let byte: u8 = kani::any();
        let (buf, range) = hex_escape::<4>(byte);
        kani::cover(byte == 0x00, "hex 0x00");
        kani::cover(byte == 0x7F, "hex 0x7F");
        kani::cover(byte == 0x80, "hex 0x80");
        kani::cover(byte == 0xFF, "hex 0xFF");
        assert!(range == (0..4));
        assert!(buf[0] == ascii::Char::ReverseSolidus && buf[1] == ascii::Char::SmallX);
    }

    #[kani::proof_for_contract(verbatim)]
    fn verify_verbatim() {
        let a = any_ascii_char();
        let (buf, range) = verbatim::<4>(a);
        kani::cover(a == ascii::Char::Space, "verbatim space");
        kani::cover(a == ascii::Char::Tilde, "verbatim tilde");
        assert!(range == (0..1));
        assert!(buf[0] == a);
    }

    #[kani::proof_for_contract(escape_ascii)]
    fn verify_escape_ascii_n4() {
        let byte: u8 = kani::any();
        let (buf, range) = escape_ascii::<4>(byte);
        let len = range.end - range.start;
        kani::cover(len == 1, "escape_ascii verbatim");
        kani::cover(len == 2, "escape_ascii backslash");
        kani::cover(len == 4, "escape_ascii hex");
        kani::cover(byte == 0x00, "escape_ascii 0x00");
        kani::cover(byte == 0x7F, "escape_ascii 0x7F");
        kani::cover(byte == 0x80, "escape_ascii 0x80");
        kani::cover(byte == 0xFF, "escape_ascii 0xFF");
        assert!(buf[0].to_u8() <= 0x7F);
        assert!(range.start == 0 && range.end <= 4);
    }

    #[kani::proof_for_contract(escape_unicode)]
    fn verify_escape_unicode_n10() {
        let c: char = kani::any();
        let (buf, range) = escape_unicode::<10>(c);
        kani::cover(c == '\0', "unicode null");
        kani::cover(c == '\x7F', "unicode 0x7F");
        kani::cover(c == '\u{80}', "unicode 0x80");
        kani::cover(c == '🦀', "unicode multibyte crab");
        kani::cover(c == char::MAX, "unicode char::MAX");
        kani::cover(range.start == 0, "unicode start 0");
        kani::cover(range.start == 5, "unicode start 5");
        assert!(range.end == 10);
        assert!(buf[range.start as usize] == ascii::Char::ReverseSolidus);
        assert!(buf[9] == ascii::Char::RightCurlyBracket);
    }

    #[kani::proof_for_contract(EscapeIterInner::new)]
    fn verify_inner_new_n4() {
        let start: u8 = kani::any();
        let end: u8 = kani::any();
        kani::assume(start <= end && end <= 4);
        let escape_seq = [any_ascii_char(); 4];
        // SAFETY: `start <= end <= 4` and all elements are valid `ascii::Char`.
        let it: EscapeIterInner<4, AlwaysEscaped> =
            unsafe { EscapeIterInner::new(MaybeEscapedCharacter { escape_seq }, start..end) };
        kani::cover(start == 0 && end == 0, "new empty 0..0");
        kani::cover(start == 1 && end == 3, "new partial 1..3");
        kani::cover(start == 0 && end == 4, "new full 0..4");
        assert!(it.len() == usize::from(end - start));
    }

    #[kani::proof]
    fn verify_inner_constructors_multi_n() {
        let a = any_ascii_char();
        let b: u8 = kani::any();
        let c: char = kani::any();

        let bs4: EscapeIterInner<4, AlwaysEscaped> = EscapeIterInner::backslash(a);
        let bs6: EscapeIterInner<6, AlwaysEscaped> = EscapeIterInner::backslash(a);
        let bs10: EscapeIterInner<10, AlwaysEscaped> = EscapeIterInner::backslash(a);
        assert!(bs4.len() == 2 && bs6.len() == 2 && bs10.len() == 2);

        let as4: EscapeIterInner<4, AlwaysEscaped> = EscapeIterInner::ascii(b);
        let as6: EscapeIterInner<6, AlwaysEscaped> = EscapeIterInner::ascii(b);
        let as10: EscapeIterInner<10, AlwaysEscaped> = EscapeIterInner::ascii(b);
        assert!(as4.len() >= 1 && as4.len() <= 4);
        assert!(as6.len() == as4.len() && as10.len() == as4.len());

        let em4: EscapeIterInner<4, AlwaysEscaped> = EscapeIterInner::empty();
        let em6: EscapeIterInner<6, AlwaysEscaped> = EscapeIterInner::empty();
        let em10: EscapeIterInner<10, MaybeEscaped> = EscapeIterInner::empty();
        assert!(em4.len() == 0 && em6.len() == 0 && em10.len() == 0);

        let pr4: EscapeIterInner<4, MaybeEscaped> = EscapeIterInner::printable(c);
        let pr6: EscapeIterInner<6, MaybeEscaped> = EscapeIterInner::printable(c);
        let pr10: EscapeIterInner<10, MaybeEscaped> = EscapeIterInner::printable(c);
        assert!(pr4.len() == 1 && pr6.len() == 1 && pr10.len() == 1);

        let uni10: EscapeIterInner<10, AlwaysEscaped> = EscapeIterInner::unicode(c);
        assert!(uni10.len() >= 5 && uni10.len() <= 10);

        kani::cover(as4.len() == 4 && b == 0xFF, "ascii N=4,6,10 hex 0xFF");
        kani::cover(c == '🦀' && uni10.len() == 9, "unicode multibyte crab len 9");
        kani::cover(c == char::MAX && uni10.len() == 10, "unicode char::MAX len 10");
        kani::cover(c == char::MAX && pr10.to_char() == Some(char::MAX), "printable char::MAX");
        kani::cover(b == 0x00, "constructor byte 0x00");
        kani::cover(b == 0x7F, "constructor byte 0x7F");
        kani::cover(b == 0x80, "constructor byte 0x80");
    }

    #[kani::proof_for_contract(EscapeIterInner::to_char)]
    fn verify_to_char() {
        let choice: u8 = kani::any();
        kani::assume(choice < 5);
        let c: char = kani::any();
        let it: EscapeIterInner<10, MaybeEscaped> = match choice {
            0 => EscapeIterInner::printable(c),
            1 => {
                let mut p = EscapeIterInner::printable(c);
                let _ = p.advance_by(1);
                p
            }
            2 => EscapeIterInner::backslash(any_ascii_char()),
            3 => EscapeIterInner::unicode(c),
            _ => EscapeIterInner::empty(),
        };
        let got = it.to_char();
        kani::cover(choice == 0 && c == '🦀', "to_char printable multibyte");
        kani::cover(choice == 0 && c == char::MAX, "to_char printable char::MAX");
        kani::cover(choice == 1, "to_char exhausted printable still Some");
        kani::cover(choice == 2 && got.is_none(), "to_char backslash None");
        kani::cover(choice == 3 && got.is_none(), "to_char unicode None");
        kani::cover(choice == 4 && got.is_none(), "to_char empty None");
        if choice <= 1 {
            assert!(got == Some(c));
        } else {
            assert!(got.is_none());
        }
    }

    #[kani::proof_for_contract(EscapeIterInner::to_str_unchecked)]
    fn verify_to_str_unchecked_n4() {
        let is_empty: bool = kani::any();
        let mut it: EscapeIterInner<4, AlwaysEscaped> =
            if is_empty { EscapeIterInner::empty() } else { EscapeIterInner::ascii(kani::any()) };
        let fwd: usize = kani::any();
        let bwd: usize = kani::any();
        kani::assume(fwd <= 4 && bwd <= 4);
        let _ = it.advance_by(fwd);
        let _ = it.advance_back_by(bwd);
        // SAFETY: `it` is `AlwaysEscaped` with valid `alive <= 4`.
        let s = unsafe { it.to_str_unchecked() };
        kani::cover(s.len() == 0, "to_str_n4 len 0");
        kani::cover(s.len() == 1, "to_str_n4 len 1");
        kani::cover(s.len() == 2, "to_str_n4 len 2");
        kani::cover(s.len() == 4, "to_str_n4 len 4");
        assert!(s.len() == it.len());
        assert!(slice_is_ascii_bounded::<4>(s.as_bytes()));
    }

    #[kani::proof_for_contract(EscapeIterInner::to_str_unchecked)]
    fn verify_to_str_unchecked_n10() {
        let choice: u8 = kani::any();
        kani::assume(choice < 4);
        let mut it: EscapeIterInner<10, AlwaysEscaped> = match choice {
            0 => EscapeIterInner::unicode(kani::any()),
            1 => EscapeIterInner::ascii(kani::any()),
            2 => EscapeIterInner::backslash(any_ascii_char()),
            _ => EscapeIterInner::empty(),
        };
        let fwd: usize = kani::any();
        let bwd: usize = kani::any();
        kani::assume(fwd <= 10 && bwd <= 10);
        let _ = it.advance_by(fwd);
        let _ = it.advance_back_by(bwd);
        // SAFETY: `it` is `AlwaysEscaped` with valid `alive <= 10`.
        let s = unsafe { it.to_str_unchecked() };
        kani::cover(s.len() == 0, "to_str_n10 len 0");
        kani::cover(s.len() == 5, "to_str_n10 len 5");
        kani::cover(s.len() == 10, "to_str_n10 len 10");
        assert!(s.len() == it.len());
        assert!(slice_is_ascii_bounded::<10>(s.as_bytes()));
    }

    #[kani::proof_for_contract(EscapeIterInner::<N, escape::AlwaysEscaped>::next)]
    fn verify_always_escaped_next_n4() {
        let is_empty: bool = kani::any();
        let byte: u8 = kani::any();
        let mut it: EscapeIterInner<4, AlwaysEscaped> =
            if is_empty { EscapeIterInner::empty() } else { EscapeIterInner::ascii(byte) };
        let skip: usize = kani::any();
        kani::assume(skip <= 4);
        let _ = it.advance_by(skip);
        let prev_len = it.len();
        let got = it.next();
        kani::cover(got.is_some(), "always next Some");
        kani::cover(got.is_none(), "always next None");
        kani::cover(!is_empty && byte == 0x00, "always next 0x00");
        kani::cover(!is_empty && byte == 0x7F, "always next 0x7F");
        kani::cover(!is_empty && byte == 0x80, "always next 0x80");
        kani::cover(!is_empty && byte == 0xFF, "always next 0xFF");
        match got {
            Some(b) => {
                assert!(b <= 0x7F);
                assert!(it.len() + 1 == prev_len);
            }
            None => {
                assert!(prev_len == 0 && it.len() == 0);
            }
        }
    }

    #[kani::proof_for_contract(EscapeIterInner::next_back)]
    fn verify_always_escaped_next_back_n4() {
        let is_empty: bool = kani::any();
        let byte: u8 = kani::any();
        let mut it: EscapeIterInner<4, AlwaysEscaped> =
            if is_empty { EscapeIterInner::empty() } else { EscapeIterInner::ascii(byte) };
        let skip: usize = kani::any();
        kani::assume(skip <= 4);
        let _ = it.advance_back_by(skip);
        let prev_len = it.len();
        let got = it.next_back();
        kani::cover(got.is_some(), "always next_back Some");
        kani::cover(got.is_none(), "always next_back None");
        kani::cover(!is_empty && byte == 0x00, "always next_back 0x00");
        kani::cover(!is_empty && byte == 0x7F, "always next_back 0x7F");
        kani::cover(!is_empty && byte == 0x80, "always next_back 0x80");
        kani::cover(!is_empty && byte == 0xFF, "always next_back 0xFF");
        match got {
            Some(b) => {
                assert!(b <= 0x7F);
                assert!(it.len() + 1 == prev_len);
            }
            None => {
                assert!(prev_len == 0 && it.len() == 0);
            }
        }
    }

    #[kani::proof_for_contract(EscapeIterInner::<N, escape::MaybeEscaped>::next)]
    fn verify_maybe_escaped_next_n10() {
        let choice: u8 = kani::any();
        kani::assume(choice < 5);
        let c: char = kani::any();
        let mut it: EscapeIterInner<10, MaybeEscaped> = match choice {
            0 => EscapeIterInner::printable(c),
            1 => {
                let mut p = EscapeIterInner::printable(c);
                let _ = p.advance_by(1);
                p
            }
            2 => EscapeIterInner::backslash(any_ascii_char()),
            3 => EscapeIterInner::unicode(c),
            _ => EscapeIterInner::empty(),
        };
        let prev_len = it.len();
        let got = it.next();
        kani::cover(choice == 0 && got.is_some() && c == '🦀', "maybe next literal multibyte");
        kani::cover(choice == 0 && got.is_some() && c == char::MAX, "maybe next literal char::MAX");
        kani::cover(choice == 1 && got.is_none(), "maybe next exhausted literal None");
        kani::cover(choice == 3 && got.is_some(), "maybe next unicode Some");
        kani::cover(choice == 4 && got.is_none(), "maybe next empty None");
        match got {
            Some(ch) => {
                assert!(it.len() + 1 == prev_len);
                if choice == 0 {
                    assert!(ch == c);
                } else {
                    assert!(ch.is_ascii());
                }
            }
            None => {
                assert!(prev_len == 0 && it.len() == 0);
            }
        }
    }

    #[kani::proof_for_contract(EscapeIterInner::advance_by)]
    fn verify_advance_by() {
        let choice: u8 = kani::any();
        kani::assume(choice < 3);
        let n: usize = kani::any();
        kani::assume(n <= 12);
        let c: char = kani::any();
        match choice {
            0 => {
                let mut it: EscapeIterInner<4, AlwaysEscaped> = EscapeIterInner::ascii(kani::any());
                let prev = it.len();
                let res = it.advance_by(n);
                kani::cover(n == 0, "advance_by n == 0");
                kani::cover(res.is_ok() && it.len() == 0, "advance_by exact drain");
                kani::cover(res.is_err(), "advance_by over-advance");
                assert!(it.len() <= prev);
            }
            1 => {
                let mut it: EscapeIterInner<10, AlwaysEscaped> = EscapeIterInner::unicode(c);
                let prev = it.len();
                let res = it.advance_by(n);
                kani::cover(res.is_ok() && n > 0 && it.len() > 0, "advance_by partial n10");
                assert!(it.len() <= prev);
            }
            _ => {
                let mut it: EscapeIterInner<10, MaybeEscaped> = EscapeIterInner::printable(c);
                let res = it.advance_by(n);
                kani::cover(res.is_ok() && n == 1, "advance_by printable drain");
                assert!(it.to_char() == Some(c));
            }
        }
    }

    #[kani::proof_for_contract(EscapeIterInner::advance_back_by)]
    fn verify_advance_back_by() {
        let choice: u8 = kani::any();
        kani::assume(choice < 3);
        let n: usize = kani::any();
        kani::assume(n <= 12);
        match choice {
            0 => {
                let mut it: EscapeIterInner<4, AlwaysEscaped> = EscapeIterInner::ascii(kani::any());
                let prev = it.len();
                let res = it.advance_back_by(n);
                kani::cover(n == 0, "advance_back_by n == 0");
                kani::cover(res.is_ok() && it.len() == 0, "advance_back_by exact drain");
                kani::cover(res.is_err(), "advance_back_by over-advance");
                assert!(it.len() <= prev);
            }
            1 => {
                let mut it: EscapeIterInner<6, AlwaysEscaped> = EscapeIterInner::ascii(kani::any());
                let prev = it.len();
                let _ = it.advance_back_by(n);
                kani::cover(it.len() > 0 && n > 0, "advance_back_by partial n6");
                assert!(it.len() <= prev);
            }
            _ => {
                let mut it: EscapeIterInner<10, AlwaysEscaped> =
                    EscapeIterInner::unicode(kani::any());
                let prev = it.len();
                let _ = it.advance_back_by(n);
                kani::cover(it.len() == 0, "advance_back_by drained n10");
                assert!(it.len() <= prev);
            }
        }
    }

    #[kani::proof]
    fn verify_display_always_escaped() {
        let choice: u8 = kani::any();
        kani::assume(choice < 3);
        let step_fwd: bool = kani::any();
        let step_bwd: bool = kani::any();
        let mut w = BufWriter::new();

        match choice {
            0 => {
                let b: u8 = kani::any();
                let mut it: EscapeIterInner<4, AlwaysEscaped> = EscapeIterInner::ascii(b);
                if step_fwd {
                    let _ = it.next();
                }
                if step_bwd {
                    let _ = it.next_back();
                }
                let mut f = fmt::Formatter::new(&mut w, fmt::FormattingOptions::new());
                fmt::Display::fmt(&it, &mut f).unwrap();
                // SAFETY: `it` is `AlwaysEscaped` with valid `alive`.
                let s = unsafe { it.to_str_unchecked() };
                assert!(slices_eq_bounded::<4>(w.as_bytes(), s.as_bytes()));
                assert!(w.len == it.len());
                let mut cloned = it.clone();
                for i in 0..4 {
                    if i < w.len {
                        assert!(cloned.next() == Some(w.buf[i]));
                    }
                }
                assert!(cloned.next().is_none());
                kani::cover(w.len == 0, "display always empty");
                kani::cover(w.len == 1, "display always len 1");
                kani::cover(w.len == 2, "display always len 2");
                kani::cover(w.len == 4, "display always len 4");
                kani::cover(b == 0x80 || b == 0xFF, "display always high byte");
            }
            1 => {
                let mut it: EscapeIterInner<6, AlwaysEscaped> = EscapeIterInner::ascii(kani::any());
                if step_fwd {
                    let _ = it.next();
                }
                let mut f = fmt::Formatter::new(&mut w, fmt::FormattingOptions::new());
                fmt::Display::fmt(&it, &mut f).unwrap();
                // SAFETY: `it` is `AlwaysEscaped` with valid `alive`.
                let s = unsafe { it.to_str_unchecked() };
                assert!(slices_eq_bounded::<10>(w.as_bytes(), s.as_bytes()) && w.len == it.len());
            }
            _ => {
                let c: char = kani::any();
                let mut it: EscapeIterInner<10, AlwaysEscaped> = EscapeIterInner::unicode(c);
                if step_fwd {
                    let _ = it.next();
                }
                if step_bwd {
                    let _ = it.next_back();
                }
                let mut f = fmt::Formatter::new(&mut w, fmt::FormattingOptions::new());
                fmt::Display::fmt(&it, &mut f).unwrap();
                // SAFETY: `it` is `AlwaysEscaped` with valid `alive`.
                let s = unsafe { it.to_str_unchecked() };
                assert!(slices_eq_bounded::<10>(w.as_bytes(), s.as_bytes()) && w.len == it.len());
                kani::cover(w.len == 10, "display always len 10");
                kani::cover(c == char::MAX, "display always char::MAX");
            }
        }
    }

    #[kani::proof]
    fn verify_display_maybe_escaped() {
        let choice: u8 = kani::any();
        kani::assume(choice < 5);
        let c: char = kani::any();
        let it: EscapeIterInner<10, MaybeEscaped> = match choice {
            0 => EscapeIterInner::printable(c),
            1 => {
                let mut p = EscapeIterInner::printable(c);
                let _ = p.next();
                p
            }
            2 => EscapeIterInner::backslash(any_ascii_char()),
            3 => EscapeIterInner::unicode(c),
            _ => EscapeIterInner::empty(),
        };
        let mut w = BufWriter::new();
        let mut f = fmt::Formatter::new(&mut w, fmt::FormattingOptions::new());
        fmt::Display::fmt(&it, &mut f).unwrap();
        match choice {
            0 => {
                let mut tmp = [0u8; 4];
                assert!(slices_eq_bounded::<4>(w.as_bytes(), c.encode_utf8(&mut tmp).as_bytes()));
                kani::cover(c.is_ascii(), "display maybe ascii literal");
                kani::cover(c == '🦀', "display maybe multibyte literal");
                kani::cover(c == char::MAX, "display maybe char::MAX literal");
            }
            1 => {
                assert!(w.as_bytes().is_empty());
                kani::cover(true, "display maybe exhausted literal");
            }
            _ => {
                // SAFETY: `choice >= 2` constructs an `escape_seq` variant.
                let s = unsafe { it.to_str_unchecked() };
                assert!(slices_eq_bounded::<10>(w.as_bytes(), s.as_bytes()) && w.len == it.len());
                kani::cover(choice == 3, "display maybe escaped unicode");
            }
        }
    }

    #[kani::proof]
    fn verify_roundtrip_clone_and_bounds_n4_n6_n10() {
        let b: u8 = kani::any();
        let c: char = kani::any();

        // N = 4 clone independence + mixed next/next_back drain
        let it4: EscapeIterInner<4, AlwaysEscaped> = EscapeIterInner::ascii(b);
        let mut fwd4 = it4.clone();
        let mut both4 = it4.clone();
        let len4 = it4.len();
        // SAFETY: `it4` is `AlwaysEscaped`.
        let s4 = unsafe { it4.to_str_unchecked() }.as_bytes();
        assert!(s4.len() == len4);
        if let Some(first) = fwd4.next() {
            assert!(first == s4[0]);
            assert!(fwd4.len() + 1 == len4);
            assert!(it4.len() == len4);
        }
        if len4 >= 2 {
            assert!(both4.next() == Some(s4[0]));
            assert!(both4.next_back() == Some(s4[len4 - 1]));
            assert!(both4.len() + 2 == len4);
        }

        // N = 6 bounds & clone
        let it6: EscapeIterInner<6, AlwaysEscaped> = EscapeIterInner::ascii(b);
        let mut c6 = it6.clone();
        assert!(c6.len() == len4);
        let _ = c6.next_back();
        assert!(it6.len() == len4);

        // N = 10 unicode bounds & Debug
        let it10: EscapeIterInner<10, AlwaysEscaped> = EscapeIterInner::unicode(c);
        let mut w_dbg1 = BufWriter::new();
        let mut f1 = fmt::Formatter::new(&mut w_dbg1, fmt::FormattingOptions::new());
        fmt::Debug::fmt(&it10, &mut f1).unwrap();
        assert!(!w_dbg1.as_bytes().is_empty());

        let m10: EscapeIterInner<10, MaybeEscaped> = EscapeIterInner::printable(c);
        let mut w_dbg2 = BufWriter::new();
        let mut f2 = fmt::Formatter::new(&mut w_dbg2, fmt::FormattingOptions::new());
        fmt::Debug::fmt(&m10, &mut f2).unwrap();
        assert!(!w_dbg2.as_bytes().is_empty());

        kani::cover(len4 == 4, "roundtrip len4 == 4");
        kani::cover(len4 == 2, "roundtrip len4 == 2");
        kani::cover(c == '🦀', "roundtrip debug crab");
    }
}
