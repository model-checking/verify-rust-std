//! An implementation of SipHash.

#![allow(deprecated)] // the types in this module are deprecated

#[cfg(kani)]
use crate::kani;
use crate::marker::PhantomData;
use crate::{cmp, ptr};

/// An implementation of SipHash 1-3.
///
/// This is currently the default hashing function used by standard library
/// (e.g., `collections::HashMap` uses it by default).
///
/// See: <https://github.com/veorq/SipHash>
#[unstable(
    feature = "hashmap_internals",
    issue = "none",
    reason = "use `std::hash::DefaultHasher` instead"
)]
#[derive(Debug, Clone, Default)]
#[doc(hidden)]
pub struct SipHasher13 {
    hasher: Hasher<Sip13Rounds>,
}

/// An implementation of SipHash 2-4.
///
/// See: <https://github.com/veorq/SipHash>
#[unstable(feature = "hashmap_internals", issue = "none")]
#[derive(Debug, Clone, Default)]
struct SipHasher24 {
    hasher: Hasher<Sip24Rounds>,
}

/// An implementation of SipHash 2-4.
///
/// See: <https://github.com/veorq/SipHash>
///
/// SipHash is a general-purpose hashing function: it runs at a good
/// speed (competitive with Spooky and City) and permits strong _keyed_
/// hashing. This lets you key your hash tables from a strong RNG, such as
/// [`rand::os::OsRng`](https://docs.rs/rand/latest/rand/rngs/struct.OsRng.html).
///
/// Although the SipHash algorithm is considered to be generally strong,
/// it is not intended for cryptographic purposes. As such, all
/// cryptographic uses of this implementation are _strongly discouraged_.
#[stable(feature = "rust1", since = "1.0.0")]
#[deprecated(since = "1.13.0", note = "use `std::hash::DefaultHasher` instead")]
#[derive(Debug, Clone, Default)]
pub struct SipHasher(SipHasher24);

#[derive(Debug)]
struct Hasher<S: Sip> {
    k0: u64,
    k1: u64,
    length: usize, // how many bytes we've processed
    state: State,  // hash State
    tail: u64,     // unprocessed bytes le
    ntail: usize,  // how many bytes in tail are valid
    _marker: PhantomData<S>,
}

#[derive(Debug, Clone, Copy)]
#[repr(C)]
struct State {
    // v0, v2 and v1, v3 show up in pairs in the algorithm,
    // and simd implementations of SipHash will use vectors
    // of v02 and v13. By placing them in this order in the struct,
    // the compiler can pick up on just a few simd optimizations by itself.
    v0: u64,
    v2: u64,
    v1: u64,
    v3: u64,
}

macro_rules! compress {
    ($state:expr) => {{ compress!($state.v0, $state.v1, $state.v2, $state.v3) }};
    ($v0:expr, $v1:expr, $v2:expr, $v3:expr) => {{
        $v0 = $v0.wrapping_add($v1);
        $v2 = $v2.wrapping_add($v3);
        $v1 = $v1.rotate_left(13);
        $v1 ^= $v0;
        $v3 = $v3.rotate_left(16);
        $v3 ^= $v2;
        $v0 = $v0.rotate_left(32);

        $v2 = $v2.wrapping_add($v1);
        $v0 = $v0.wrapping_add($v3);
        $v1 = $v1.rotate_left(17);
        $v1 ^= $v2;
        $v3 = $v3.rotate_left(21);
        $v3 ^= $v0;
        $v2 = $v2.rotate_left(32);
    }};
}

/// Loads an integer of the desired type from a byte stream, in LE order. Uses
/// `copy_nonoverlapping` to let the compiler generate the most efficient way
/// to load it from a possibly unaligned address.
///
/// Safety: this performs unchecked indexing of `$buf` at
/// `$i..$i+size_of::<$int_ty>()`, so that must be in-bounds.
macro_rules! load_int_le {
    ($buf:expr, $i:expr, $int_ty:ident) => {{
        debug_assert!($i + size_of::<$int_ty>() <= $buf.len());
        let mut data = 0 as $int_ty;
        ptr::copy_nonoverlapping(
            $buf.as_ptr().add($i),
            &mut data as *mut _ as *mut u8,
            size_of::<$int_ty>(),
        );
        data.to_le()
    }};
}

/// Loads a u64 using up to 7 bytes of a byte slice. It looks clumsy but the
/// `copy_nonoverlapping` calls that occur (via `load_int_le!`) all have fixed
/// sizes and avoid calling `memcpy`, which is good for speed.
///
/// Safety: this performs unchecked indexing of `buf` at `start..start+len`, so
/// that must be in-bounds.
#[inline]
#[cfg_attr(
    kani,
    kani::requires(len < 8 && matches!(start.checked_add(len), Some(end) if end <= buf.len()))
)]
#[cfg_attr(
    kani,
    kani::ensures(|result| {
        let r = *result;
        (r >> (8 * len)) == 0
            && (len < 1 || (r & 0xff) == buf[start] as u64)
            && (len < 2 || ((r >> 8) & 0xff) == buf[start + 1] as u64)
            && (len < 3 || ((r >> 16) & 0xff) == buf[start + 2] as u64)
            && (len < 4 || ((r >> 24) & 0xff) == buf[start + 3] as u64)
            && (len < 5 || ((r >> 32) & 0xff) == buf[start + 4] as u64)
            && (len < 6 || ((r >> 40) & 0xff) == buf[start + 5] as u64)
            && (len < 7 || ((r >> 48) & 0xff) == buf[start + 6] as u64)
    })
)]
unsafe fn u8to64_le(buf: &[u8], start: usize, len: usize) -> u64 {
    debug_assert!(len < 8);
    let mut i = 0; // current byte index (from LSB) in the output u64
    let mut out = 0;
    if i + 3 < len {
        // SAFETY: `i` cannot be greater than `len`, and the caller must guarantee
        // that the index start..start+len is in bounds.
        out = unsafe { load_int_le!(buf, start + i, u32) } as u64;
        i += 4;
    }
    if i + 1 < len {
        // SAFETY: same as above.
        out |= (unsafe { load_int_le!(buf, start + i, u16) } as u64) << (i * 8);
        i += 2
    }
    if i < len {
        // SAFETY: same as above.
        out |= (unsafe { *buf.get_unchecked(start + i) } as u64) << (i * 8);
        i += 1;
    }
    debug_assert_eq!(i, len);
    out
}

impl SipHasher {
    /// Creates a new `SipHasher` with the two initial keys set to 0.
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[deprecated(since = "1.13.0", note = "use `std::hash::DefaultHasher` instead")]
    #[must_use]
    pub fn new() -> SipHasher {
        SipHasher::new_with_keys(0, 0)
    }

    /// Creates a `SipHasher` that is keyed off the provided keys.
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[deprecated(since = "1.13.0", note = "use `std::hash::DefaultHasher` instead")]
    #[must_use]
    pub fn new_with_keys(key0: u64, key1: u64) -> SipHasher {
        SipHasher(SipHasher24 { hasher: Hasher::new_with_keys(key0, key1) })
    }
}

impl SipHasher13 {
    /// Creates a new `SipHasher13` with the two initial keys set to 0.
    #[inline]
    #[unstable(feature = "hashmap_internals", issue = "none")]
    #[rustc_const_unstable(feature = "const_default", issue = "143894")]
    pub const fn new() -> SipHasher13 {
        SipHasher13::new_with_keys(0, 0)
    }

    /// Creates a `SipHasher13` that is keyed off the provided keys.
    #[inline]
    #[unstable(feature = "hashmap_internals", issue = "none")]
    #[rustc_const_unstable(feature = "const_default", issue = "143894")]
    pub const fn new_with_keys(key0: u64, key1: u64) -> SipHasher13 {
        SipHasher13 { hasher: Hasher::new_with_keys(key0, key1) }
    }
}

impl<S: Sip> Hasher<S> {
    #[inline]
    const fn new_with_keys(key0: u64, key1: u64) -> Hasher<S> {
        let mut state = Hasher {
            k0: key0,
            k1: key1,
            length: 0,
            state: State { v0: 0, v1: 0, v2: 0, v3: 0 },
            tail: 0,
            ntail: 0,
            _marker: PhantomData,
        };
        state.reset();
        state
    }

    #[inline]
    #[cfg_attr(kani, kani::modifies(self))]
    #[cfg_attr(kani, kani::requires(self.tail == 0))]
    #[cfg_attr(
        kani,
        kani::ensures(|_| {
            self.ntail < 8
                && (self.tail >> (8 * self.ntail)) == 0
                && self.length == 0
                && self.ntail == 0
                && self.tail == 0
                && self.k0 == old(self.k0)
                && self.k1 == old(self.k1)
                && self.state.v0 == (self.k0 ^ 0x736f6d6570736575)
                && self.state.v1 == (self.k1 ^ 0x646f72616e646f6d)
                && self.state.v2 == (self.k0 ^ 0x6c7967656e657261)
                && self.state.v3 == (self.k1 ^ 0x7465646279746573)
        })
    )]
    const fn reset(&mut self) {
        self.length = 0;
        self.state.v0 = self.k0 ^ 0x736f6d6570736575;
        self.state.v1 = self.k1 ^ 0x646f72616e646f6d;
        self.state.v2 = self.k0 ^ 0x6c7967656e657261;
        self.state.v3 = self.k1 ^ 0x7465646279746573;
        self.ntail = 0;
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl super::Hasher for SipHasher {
    #[inline]
    fn write(&mut self, msg: &[u8]) {
        self.0.hasher.write(msg)
    }

    #[inline]
    fn write_str(&mut self, s: &str) {
        self.0.hasher.write_str(s);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0.hasher.finish()
    }
}

#[unstable(feature = "hashmap_internals", issue = "none")]
impl super::Hasher for SipHasher13 {
    #[inline]
    #[cfg_attr(kani, kani::modifies(self))]
    #[cfg_attr(
        kani,
        kani::requires(
            self.hasher.ntail < 8
                && (self.hasher.tail >> (8 * self.hasher.ntail)) == 0
                && self.hasher.length.checked_add(msg.len()).is_some()
        )
    )]
    #[cfg_attr(
        kani,
        kani::ensures(|_| {
            let old_len = old(self.hasher.length);
            let old_tail = old(self.hasher.tail);
            let old_ntail = old(self.hasher.ntail);
            SipHasher13::kani_buffering_eq(
                old_tail,
                old_ntail,
                old_len,
                msg,
                self.hasher.tail,
                self.hasher.ntail,
                self.hasher.length,
            )
        })
    )]
    fn write(&mut self, msg: &[u8]) {
        self.hasher.write(msg)
    }

    #[inline]
    fn write_str(&mut self, s: &str) {
        self.hasher.write_str(s);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hasher.finish()
    }
}

impl<S: Sip> super::Hasher for Hasher<S> {
    // Note: no integer hashing methods (`write_u*`, `write_i*`) are defined
    // for this type. We could add them, copy the `short_write` implementation
    // in librustc_data_structures/sip128.rs, and add `write_u*`/`write_i*`
    // methods to `SipHasher`, `SipHasher13`, and `DefaultHasher`. This would
    // greatly speed up integer hashing by those hashers, at the cost of
    // slightly slowing down compile speeds on some benchmarks. See #69152 for
    // details.
    #[inline]
    fn write(&mut self, msg: &[u8]) {
        let length = msg.len();
        self.length += length;

        let mut needed = 0;

        if self.ntail != 0 {
            needed = 8 - self.ntail;
            // SAFETY: `cmp::min(length, needed)` is guaranteed to not be over `length`
            self.tail |= unsafe { u8to64_le(msg, 0, cmp::min(length, needed)) } << (8 * self.ntail);
            if length < needed {
                self.ntail += length;
                return;
            } else {
                self.state.v3 ^= self.tail;
                S::c_rounds(&mut self.state);
                self.state.v0 ^= self.tail;
                self.ntail = 0;
            }
        }

        // Buffered tail is now flushed, process new input.
        let len = length - needed;
        let left = len & 0x7; // len % 8

        let mut i = needed;
        #[cfg_attr(
            kani,
            kani::loop_modifies(&self.state, &i),
            kani::loop_invariant(i >= needed && i <= length - left && ((i - needed) & 7) == 0)
        )]
        while i < len - left {
            // SAFETY: because `len - left` is the biggest multiple of 8 under
            // `len`, and because `i` starts at `needed` where `len` is `length - needed`,
            // `i + 8` is guaranteed to be less than or equal to `length`.
            let mi = unsafe { load_int_le!(msg, i, u64) };

            self.state.v3 ^= mi;
            S::c_rounds(&mut self.state);
            self.state.v0 ^= mi;

            i += 8;
        }

        // SAFETY: `i` is now `needed + len.div_euclid(8) * 8`,
        // so `i + left` = `needed + len` = `length`, which is by
        // definition equal to `msg.len()`.
        self.tail = unsafe { u8to64_le(msg, i, left) };
        self.ntail = left;
    }

    #[inline]
    fn write_str(&mut self, s: &str) {
        // This hasher works byte-wise, and `0xFF` cannot show up in a `str`,
        // so just hashing the one extra byte is enough to be prefix-free.
        self.write(s.as_bytes());
        self.write_u8(0xFF);
    }

    #[inline]
    fn finish(&self) -> u64 {
        let mut state = self.state;

        let b: u64 = ((self.length as u64 & 0xff) << 56) | self.tail;

        state.v3 ^= b;
        S::c_rounds(&mut state);
        state.v0 ^= b;

        state.v2 ^= 0xff;
        S::d_rounds(&mut state);

        state.v0 ^ state.v1 ^ state.v2 ^ state.v3
    }
}

impl<S: Sip> Clone for Hasher<S> {
    #[inline]
    fn clone(&self) -> Hasher<S> {
        Hasher {
            k0: self.k0,
            k1: self.k1,
            length: self.length,
            state: self.state,
            tail: self.tail,
            ntail: self.ntail,
            _marker: self._marker,
        }
    }
}

#[rustc_const_unstable(feature = "const_default", issue = "143894")]
const impl<S: Sip> Default for Hasher<S> {
    /// Creates a `Hasher<S>` with the two initial keys set to 0.
    #[inline]
    fn default() -> Hasher<S> {
        Hasher::new_with_keys(0, 0)
    }
}

#[doc(hidden)]
trait Sip {
    fn c_rounds(_: &mut State);
    fn d_rounds(_: &mut State);
}

#[derive(Debug, Clone, Default)]
struct Sip13Rounds;

impl Sip for Sip13Rounds {
    #[inline]
    fn c_rounds(state: &mut State) {
        compress!(state);
    }

    #[inline]
    fn d_rounds(state: &mut State) {
        compress!(state);
        compress!(state);
        compress!(state);
    }
}

#[derive(Debug, Clone, Default)]
struct Sip24Rounds;

impl Sip for Sip24Rounds {
    #[inline]
    fn c_rounds(state: &mut State) {
        compress!(state);
        compress!(state);
    }

    #[inline]
    fn d_rounds(state: &mut State) {
        compress!(state);
        compress!(state);
        compress!(state);
        compress!(state);
    }
}

#[cfg(kani)]
mod kani_impls {
    use super::*;
    use crate::ub_checks::Invariant;

    impl<S: Sip> Invariant for Hasher<S> {
        #[inline]
        fn is_safe(&self) -> bool {
            self.ntail < 8 && (self.tail >> (8 * self.ntail)) == 0
        }
    }

    impl Invariant for SipHasher24 {
        #[inline]
        fn is_safe(&self) -> bool {
            self.hasher.is_safe()
        }
    }

    #[unstable(feature = "kani", issue = "none")]
    impl Invariant for SipHasher {
        #[inline]
        fn is_safe(&self) -> bool {
            self.0.is_safe()
        }
    }

    #[unstable(feature = "kani", issue = "none")]
    impl Invariant for SipHasher13 {
        #[inline]
        fn is_safe(&self) -> bool {
            self.hasher.is_safe()
        }
    }

    impl kani::Arbitrary for State {
        #[inline]
        fn any() -> Self {
            State { v0: kani::any(), v2: kani::any(), v1: kani::any(), v3: kani::any() }
        }
    }

    impl<S: Sip> kani::Arbitrary for Hasher<S> {
        #[inline]
        fn any() -> Self {
            Hasher {
                k0: kani::any(),
                k1: kani::any(),
                length: kani::any(),
                state: kani::any(),
                tail: kani::any(),
                ntail: kani::any(),
                _marker: PhantomData,
            }
        }
    }

    impl kani::Arbitrary for SipHasher24 {
        #[inline]
        fn any() -> Self {
            SipHasher24 { hasher: kani::any() }
        }
    }

    #[unstable(feature = "kani", issue = "none")]
    impl kani::Arbitrary for SipHasher {
        #[inline]
        fn any() -> Self {
            SipHasher(kani::any())
        }
    }

    #[unstable(feature = "kani", issue = "none")]
    impl kani::Arbitrary for SipHasher13 {
        #[inline]
        fn any() -> Self {
            SipHasher13 { hasher: kani::any() }
        }
    }

    impl SipHasher13 {
        #[inline]
        #[doc(hidden)]
        #[unstable(feature = "kani", issue = "none")]
        pub fn kani_buffer_state(&self) -> (usize, u64, usize) {
            (self.hasher.length, self.hasher.tail, self.hasher.ntail)
        }

        #[inline]
        #[doc(hidden)]
        #[unstable(feature = "kani", issue = "none")]
        pub fn kani_buffering_eq(
            old_tail: u64,
            old_ntail: usize,
            old_len: usize,
            msg: &[u8],
            new_tail: u64,
            new_ntail: usize,
            new_len: usize,
        ) -> bool {
            let m = msg.len();
            let total = old_ntail + m;
            let expected_ntail = total % 8;
            if new_len != old_len + m
                || new_ntail != expected_ntail
                || new_ntail >= 8
                || (new_tail >> (8 * new_ntail)) != 0
            {
                return false;
            }
            let start_pos = total - expected_ntail;
            macro_rules! eq_byte {
                ($k:expr) => {
                    if $k < expected_ntail {
                        let pos = start_pos + $k;
                        let expected = if pos < old_ntail {
                            ((old_tail >> (8 * pos)) & 0xff) as u8
                        } else {
                            msg[pos - old_ntail]
                        };
                        if ((new_tail >> (8 * $k)) & 0xff) as u8 != expected {
                            return false;
                        }
                    }
                };
            }
            // Deterministic all-7-bytes check (sound for both `proof_for_contract` and stub assumptions).
            eq_byte!(0);
            eq_byte!(1);
            eq_byte!(2);
            eq_byte!(3);
            eq_byte!(4);
            eq_byte!(5);
            eq_byte!(6);
            true
        }

        #[inline]
        #[doc(hidden)]
        #[unstable(feature = "kani", issue = "none")]
        pub fn kani_buffering_str_eq(
            old_tail: u64,
            old_ntail: usize,
            old_len: usize,
            bytes: &[u8],
            new_tail: u64,
            new_ntail: usize,
            new_len: usize,
        ) -> bool {
            let s_len = bytes.len();
            let m = s_len + 1;
            let total = old_ntail + m;
            let expected_ntail = total % 8;
            if new_len != old_len + m
                || new_ntail != expected_ntail
                || new_ntail >= 8
                || (new_tail >> (8 * new_ntail)) != 0
            {
                return false;
            }
            let start_pos = total - expected_ntail;
            macro_rules! eq_byte_str {
                ($k:expr) => {
                    if $k < expected_ntail {
                        let pos = start_pos + $k;
                        let expected = if pos < old_ntail {
                            ((old_tail >> (8 * pos)) & 0xff) as u8
                        } else if pos - old_ntail < s_len {
                            bytes[pos - old_ntail]
                        } else {
                            0xFF
                        };
                        if ((new_tail >> (8 * $k)) & 0xff) as u8 != expected {
                            return false;
                        }
                    }
                };
            }
            eq_byte_str!(0);
            eq_byte_str!(1);
            eq_byte_str!(2);
            eq_byte_str!(3);
            eq_byte_str!(4);
            eq_byte_str!(5);
            eq_byte_str!(6);
            true
        }
    }
}

#[cfg(kani)]
mod verify {
    use super::super::Hasher as HasherTrait;
    use super::*;
    use crate::ub_checks::Invariant;

    // Max object size under CBMC `--object-bits 12` on 64-bit targets: 2^(64 - 12 - 1) - 1.
    const MAX_CBMC_LEN: usize = (1usize << 51) - 1;
    const MAX_STR_LEN: usize = MAX_CBMC_LEN - 1;

    const REF_K0: u64 = 0x_07_06_05_04_03_02_01_00;
    const REF_K1: u64 = 0x_0f_0e_0d_0c_0b_0a_09_08;

    const VECS_13: [[u8; 8]; 64] = [
        [0xdc, 0xc4, 0x0f, 0x05, 0x58, 0x01, 0xac, 0xab],
        [0x93, 0xca, 0x57, 0x7d, 0xf3, 0x9b, 0xf4, 0xc9],
        [0x4d, 0xd4, 0xc7, 0x4d, 0x02, 0x9b, 0xcb, 0x82],
        [0xfb, 0xf7, 0xdd, 0xe7, 0xb8, 0x0a, 0xf8, 0x8b],
        [0x28, 0x83, 0xd3, 0x88, 0x60, 0x57, 0x75, 0xcf],
        [0x67, 0x3b, 0x53, 0x49, 0x2f, 0xd5, 0xf9, 0xde],
        [0xa7, 0x22, 0x9f, 0xc5, 0x50, 0x2b, 0x0d, 0xc5],
        [0x40, 0x11, 0xb1, 0x9b, 0x98, 0x7d, 0x92, 0xd3],
        [0x8e, 0x9a, 0x29, 0x8d, 0x11, 0x95, 0x90, 0x36],
        [0xe4, 0x3d, 0x06, 0x6c, 0xb3, 0x8e, 0xa4, 0x25],
        [0x7f, 0x09, 0xff, 0x92, 0xee, 0x85, 0xde, 0x79],
        [0x52, 0xc3, 0x4d, 0xf9, 0xc1, 0x18, 0xc1, 0x70],
        [0xa2, 0xd9, 0xb4, 0x57, 0xb1, 0x84, 0xa3, 0x78],
        [0xa7, 0xff, 0x29, 0x12, 0x0c, 0x76, 0x6f, 0x30],
        [0x34, 0x5d, 0xf9, 0xc0, 0x11, 0xa1, 0x5a, 0x60],
        [0x56, 0x99, 0x51, 0x2a, 0x6d, 0xd8, 0x20, 0xd3],
        [0x66, 0x8b, 0x90, 0x7d, 0x1a, 0xdd, 0x4f, 0xcc],
        [0x0c, 0xd8, 0xdb, 0x63, 0x90, 0x68, 0xf2, 0x9c],
        [0x3e, 0xe6, 0x73, 0xb4, 0x9c, 0x38, 0xfc, 0x8f],
        [0x1c, 0x7d, 0x29, 0x8d, 0xe5, 0x9d, 0x1f, 0xf2],
        [0x40, 0xe0, 0xcc, 0xa6, 0x46, 0x2f, 0xdc, 0xc0],
        [0x44, 0xf8, 0x45, 0x2b, 0xfe, 0xab, 0x92, 0xb9],
        [0x2e, 0x87, 0x20, 0xa3, 0x9b, 0x7b, 0xfe, 0x7f],
        [0x23, 0xc1, 0xe6, 0xda, 0x7f, 0x0e, 0x5a, 0x52],
        [0x8c, 0x9c, 0x34, 0x67, 0xb2, 0xae, 0x64, 0xf4],
        [0x79, 0x09, 0x5b, 0x70, 0x28, 0x59, 0xcd, 0x45],
        [0xa5, 0x13, 0x99, 0xca, 0xe3, 0x35, 0x3e, 0x3a],
        [0x35, 0x3b, 0xde, 0x4a, 0x4e, 0xc7, 0x1d, 0xa9],
        [0x0d, 0xd0, 0x6c, 0xef, 0x02, 0xed, 0x0b, 0xfb],
        [0xf4, 0xe1, 0xb1, 0x4a, 0xb4, 0x3c, 0xd9, 0x88],
        [0x63, 0xe6, 0xc5, 0x43, 0xd6, 0x11, 0x0f, 0x54],
        [0xbc, 0xd1, 0x21, 0x8c, 0x1f, 0xdd, 0x70, 0x23],
        [0x0d, 0xb6, 0xa7, 0x16, 0x6c, 0x7b, 0x15, 0x81],
        [0xbf, 0xf9, 0x8f, 0x7a, 0xe5, 0xb9, 0x54, 0x4d],
        [0x3e, 0x75, 0x2a, 0x1f, 0x78, 0x12, 0x9f, 0x75],
        [0x91, 0x6b, 0x18, 0xbf, 0xbe, 0xa3, 0xa1, 0xce],
        [0x06, 0x62, 0xa2, 0xad, 0xd3, 0x08, 0xf5, 0x2c],
        [0x57, 0x30, 0xc3, 0xa3, 0x2d, 0x1c, 0x10, 0xb6],
        [0xa1, 0x36, 0x3a, 0xae, 0x96, 0x74, 0xf4, 0xb3],
        [0x92, 0x83, 0x10, 0x7b, 0x54, 0x57, 0x6b, 0x62],
        [0x31, 0x15, 0xe4, 0x99, 0x32, 0x36, 0xd2, 0xc1],
        [0x44, 0xd9, 0x1a, 0x3f, 0x92, 0xc1, 0x7c, 0x66],
        [0x25, 0x88, 0x13, 0xc8, 0xfe, 0x4f, 0x70, 0x65],
        [0xa6, 0x49, 0x89, 0xc2, 0xd1, 0x80, 0xf2, 0x24],
        [0x6b, 0x87, 0xf8, 0xfa, 0xed, 0x1c, 0xca, 0xc2],
        [0x96, 0x21, 0x04, 0x9f, 0xfc, 0x4b, 0x16, 0xc2],
        [0x23, 0xd6, 0xb1, 0x68, 0x93, 0x9c, 0x6e, 0xa1],
        [0xfd, 0x14, 0x51, 0x8b, 0x9c, 0x16, 0xfb, 0x49],
        [0x46, 0x4c, 0x07, 0xdf, 0xf8, 0x43, 0x31, 0x9f],
        [0xb3, 0x86, 0xcc, 0x12, 0x24, 0xaf, 0xfd, 0xc6],
        [0x8f, 0x09, 0x52, 0x0a, 0xd1, 0x49, 0xaf, 0x7e],
        [0x9a, 0x2f, 0x29, 0x9d, 0x55, 0x13, 0xf3, 0x1c],
        [0x12, 0x1f, 0xf4, 0xa2, 0xdd, 0x30, 0x4a, 0xc4],
        [0xd0, 0x1e, 0xa7, 0x43, 0x89, 0xe9, 0xfa, 0x36],
        [0xe6, 0xbc, 0xf0, 0x73, 0x4c, 0xb3, 0x8f, 0x31],
        [0x80, 0xe9, 0xa7, 0x70, 0x36, 0xbf, 0x7a, 0xa2],
        [0x75, 0x6d, 0x3c, 0x24, 0xdb, 0xc0, 0xbc, 0xb4],
        [0x13, 0x15, 0xb7, 0xfd, 0x52, 0xd8, 0xf8, 0x23],
        [0x08, 0x8a, 0x7d, 0xa6, 0x4d, 0x5f, 0x03, 0x8f],
        [0x48, 0xf1, 0xe8, 0xb7, 0xe5, 0xd0, 0x9c, 0xd8],
        [0xee, 0x44, 0xa6, 0xf7, 0xbc, 0xe6, 0xf4, 0xf6],
        [0xf2, 0x37, 0x18, 0x0f, 0xd8, 0x9a, 0xc5, 0xae],
        [0xe0, 0x94, 0x66, 0x4b, 0x15, 0xf6, 0xb2, 0xc3],
        [0xa8, 0xb3, 0xbb, 0xb7, 0x62, 0x90, 0x19, 0x9d],
    ];

    const VECS_24: [[u8; 8]; 64] = [
        [0x31, 0x0e, 0x0e, 0xdd, 0x47, 0xdb, 0x6f, 0x72],
        [0xfd, 0x67, 0xdc, 0x93, 0xc5, 0x39, 0xf8, 0x74],
        [0x5a, 0x4f, 0xa9, 0xd9, 0x09, 0x80, 0x6c, 0x0d],
        [0x2d, 0x7e, 0xfb, 0xd7, 0x96, 0x66, 0x67, 0x85],
        [0xb7, 0x87, 0x71, 0x27, 0xe0, 0x94, 0x27, 0xcf],
        [0x8d, 0xa6, 0x99, 0xcd, 0x64, 0x55, 0x76, 0x18],
        [0xce, 0xe3, 0xfe, 0x58, 0x6e, 0x46, 0xc9, 0xcb],
        [0x37, 0xd1, 0x01, 0x8b, 0xf5, 0x00, 0x02, 0xab],
        [0x62, 0x24, 0x93, 0x9a, 0x79, 0xf5, 0xf5, 0x93],
        [0xb0, 0xe4, 0xa9, 0x0b, 0xdf, 0x82, 0x00, 0x9e],
        [0xf3, 0xb9, 0xdd, 0x94, 0xc5, 0xbb, 0x5d, 0x7a],
        [0xa7, 0xad, 0x6b, 0x22, 0x46, 0x2f, 0xb3, 0xf4],
        [0xfb, 0xe5, 0x0e, 0x86, 0xbc, 0x8f, 0x1e, 0x75],
        [0x90, 0x3d, 0x84, 0xc0, 0x27, 0x56, 0xea, 0x14],
        [0xee, 0xf2, 0x7a, 0x8e, 0x90, 0xca, 0x23, 0xf7],
        [0xe5, 0x45, 0xbe, 0x49, 0x61, 0xca, 0x29, 0xa1],
        [0xdb, 0x9b, 0xc2, 0x57, 0x7f, 0xcc, 0x2a, 0x3f],
        [0x94, 0x47, 0xbe, 0x2c, 0xf5, 0xe9, 0x9a, 0x69],
        [0x9c, 0xd3, 0x8d, 0x96, 0xf0, 0xb3, 0xc1, 0x4b],
        [0xbd, 0x61, 0x79, 0xa7, 0x1d, 0xc9, 0x6d, 0xbb],
        [0x98, 0xee, 0xa2, 0x1a, 0xf2, 0x5c, 0xd6, 0xbe],
        [0xc7, 0x67, 0x3b, 0x2e, 0xb0, 0xcb, 0xf2, 0xd0],
        [0x88, 0x3e, 0xa3, 0xe3, 0x95, 0x67, 0x53, 0x93],
        [0xc8, 0xce, 0x5c, 0xcd, 0x8c, 0x03, 0x0c, 0xa8],
        [0x94, 0xaf, 0x49, 0xf6, 0xc6, 0x50, 0xad, 0xb8],
        [0xea, 0xb8, 0x85, 0x8a, 0xde, 0x92, 0xe1, 0xbc],
        [0xf3, 0x15, 0xbb, 0x5b, 0xb8, 0x35, 0xd8, 0x17],
        [0xad, 0xcf, 0x6b, 0x07, 0x63, 0x61, 0x2e, 0x2f],
        [0xa5, 0xc9, 0x1d, 0xa7, 0xac, 0xaa, 0x4d, 0xde],
        [0x71, 0x65, 0x95, 0x87, 0x66, 0x50, 0xa2, 0xa6],
        [0x28, 0xef, 0x49, 0x5c, 0x53, 0xa3, 0x87, 0xad],
        [0x42, 0xc3, 0x41, 0xd8, 0xfa, 0x92, 0xd8, 0x32],
        [0xce, 0x7c, 0xf2, 0x72, 0x2f, 0x51, 0x27, 0x71],
        [0xe3, 0x78, 0x59, 0xf9, 0x46, 0x23, 0xf3, 0xa7],
        [0x38, 0x12, 0x05, 0xbb, 0x1a, 0xb0, 0xe0, 0x12],
        [0xae, 0x97, 0xa1, 0x0f, 0xd4, 0x34, 0xe0, 0x15],
        [0xb4, 0xa3, 0x15, 0x08, 0xbe, 0xff, 0x4d, 0x31],
        [0x81, 0x39, 0x62, 0x29, 0xf0, 0x90, 0x79, 0x02],
        [0x4d, 0x0c, 0xf4, 0x9e, 0xe5, 0xd4, 0xdc, 0xca],
        [0x5c, 0x73, 0x33, 0x6a, 0x76, 0xd8, 0xbf, 0x9a],
        [0xd0, 0xa7, 0x04, 0x53, 0x6b, 0xa9, 0x3e, 0x0e],
        [0x92, 0x59, 0x58, 0xfc, 0xd6, 0x42, 0x0c, 0xad],
        [0xa9, 0x15, 0xc2, 0x9b, 0xc8, 0x06, 0x73, 0x18],
        [0x95, 0x2b, 0x79, 0xf3, 0xbc, 0x0a, 0xa6, 0xd4],
        [0xf2, 0x1d, 0xf2, 0xe4, 0x1d, 0x45, 0x35, 0xf9],
        [0x87, 0x57, 0x75, 0x19, 0x04, 0x8f, 0x53, 0xa9],
        [0x10, 0xa5, 0x6c, 0xf5, 0xdf, 0xcd, 0x9a, 0xdb],
        [0xeb, 0x75, 0x09, 0x5c, 0xcd, 0x98, 0x6c, 0xd0],
        [0x51, 0xa9, 0xcb, 0x9e, 0xcb, 0xa3, 0x12, 0xe6],
        [0x96, 0xaf, 0xad, 0xfc, 0x2c, 0xe6, 0x66, 0xc7],
        [0x72, 0xfe, 0x52, 0x97, 0x5a, 0x43, 0x64, 0xee],
        [0x5a, 0x16, 0x45, 0xb2, 0x76, 0xd5, 0x92, 0xa1],
        [0xb2, 0x74, 0xcb, 0x8e, 0xbf, 0x87, 0x87, 0x0a],
        [0x6f, 0x9b, 0xb4, 0x20, 0x3d, 0xe7, 0xb3, 0x81],
        [0xea, 0xec, 0xb2, 0xa3, 0x0b, 0x22, 0xa8, 0x7f],
        [0x99, 0x24, 0xa4, 0x3c, 0xc1, 0x31, 0x57, 0x24],
        [0xbd, 0x83, 0x8d, 0x3a, 0xaf, 0xbf, 0x8d, 0xb7],
        [0x0b, 0x1a, 0x2a, 0x32, 0x65, 0xd5, 0x1a, 0xea],
        [0x13, 0x50, 0x79, 0xa3, 0x23, 0x1c, 0xe6, 0x60],
        [0x93, 0x2b, 0x28, 0x46, 0xe4, 0xd7, 0x06, 0x66],
        [0xe1, 0x91, 0x5f, 0x5c, 0xb1, 0xec, 0xa4, 0x6c],
        [0xf3, 0x25, 0x96, 0x5c, 0xa1, 0x6d, 0x62, 0x9f],
        [0x57, 0x5f, 0xf2, 0x8e, 0x60, 0x38, 0x1b, 0xe5],
        [0x72, 0x45, 0x06, 0xeb, 0x4c, 0x32, 0x8a, 0x95],
    ];

    unsafe extern "C" {
        fn malloc(size: usize) -> *mut u8;
        fn free(ptr: *mut u8);
    }

    // Sound over-approximation of `Sip24Rounds::c_rounds` for `write`/`write_str` harnesses.
    // Every `State` (4 arbitrary `u64` words) is valid, and `Sip24Rounds::c_rounds` is
    // verified directly with real rounds in `check_sip24_rounds` and via reference vectors.
    fn stub_sip24_c_rounds(state: &mut State) {
        state.v0 = kani::any();
        state.v2 = kani::any();
        state.v1 = kani::any();
        state.v3 = kani::any();
    }

    // Sound over-approximation of `Sip13Rounds::c_rounds` used in `write_str` harnesses
    // (two sequential `write` calls produce four `c_rounds` calls) and in
    // `check_siphasher13_write` (where deterministic 7-byte `kani_buffering_eq` in
    // `#[ensures]` exceeded the solver budget with real rounds).
    // `Sip13Rounds::c_rounds` is verified directly with real rounds in
    // `check_sip13_rounds`, `check_hasher_sip13_write`, and the SipHash-1-3 reference
    // vector harnesses.
    fn stub_sip13_c_rounds(state: &mut State) {
        state.v0 = kani::any();
        state.v2 = kani::any();
        state.v1 = kani::any();
        state.v3 = kani::any();
    }

    fn with_any_bytes<R>(len: usize, f: impl FnOnce(&[u8]) -> R) -> R {
        kani::assume(len <= MAX_CBMC_LEN);
        if len == 0 {
            let ptr = ptr::NonNull::<u8>::dangling().as_ptr();
            let slice = unsafe { crate::slice::from_raw_parts(ptr, 0) };
            f(slice)
        } else {
            let raw = unsafe { malloc(len) };
            kani::assume(!raw.is_null());
            let slice = unsafe { crate::slice::from_raw_parts(raw, len) };
            let res = f(slice);
            unsafe { free(raw) };
            res
        }
    }

    // Helper macros removed; single symbolic `k` quantification used below.

    fn assert_buffering(
        old_tail: u64,
        old_ntail: usize,
        old_len: usize,
        msg: &[u8],
        new_tail: u64,
        new_ntail: usize,
        new_len: usize,
    ) {
        let m = msg.len();
        assert_eq!(new_len, old_len + m);
        let total = old_ntail + m;
        let expected_ntail = total % 8;
        assert_eq!(new_ntail, expected_ntail);
        assert!((new_tail >> (8 * new_ntail)) == 0);
        let start_pos = total - expected_ntail;
        // Universal quantification over all byte positions k in 0..expected_ntail
        // using a single symbolic index (equivalent to checking k = 0..7, 1 array read).
        let k: usize = kani::any();
        if k < expected_ntail {
            let pos = start_pos + k;
            let expected = if pos < old_ntail {
                ((old_tail >> (8 * pos)) & 0xff) as u8
            } else {
                msg[pos - old_ntail]
            };
            assert_eq!(((new_tail >> (8 * k)) & 0xff) as u8, expected);
        }
        kani::cover(expected_ntail == 7 && k == 6, "buffering checks byte 6 of 7");
    }

    fn assert_buffering_str(
        old_tail: u64,
        old_ntail: usize,
        old_len: usize,
        bytes: &[u8],
        new_tail: u64,
        new_ntail: usize,
        new_len: usize,
    ) {
        let s_len = bytes.len();
        let m = s_len + 1;
        assert_eq!(new_len, old_len + m);
        let total = old_ntail + m;
        let expected_ntail = total % 8;
        assert_eq!(new_ntail, expected_ntail);
        assert!((new_tail >> (8 * new_ntail)) == 0);
        let start_pos = total - expected_ntail;
        let k: usize = kani::any();
        if k < expected_ntail {
            let pos = start_pos + k;
            let expected = if pos < old_ntail {
                ((old_tail >> (8 * pos)) & 0xff) as u8
            } else if pos - old_ntail < s_len {
                bytes[pos - old_ntail]
            } else {
                0xFF
            };
            assert_eq!(((new_tail >> (8 * k)) & 0xff) as u8, expected);
        }
        kani::cover(expected_ntail == 7 && k == 6, "buffering_str checks byte 6 of 7");
    }

    fn assert_fresh_hasher<S: Sip>(h: &Hasher<S>, k0: u64, k1: u64) {
        assert!(h.is_safe());
        assert_eq!(h.k0, k0);
        assert_eq!(h.k1, k1);
        assert_eq!(h.length, 0);
        assert_eq!(h.ntail, 0);
        assert_eq!(h.tail, 0);
        assert_eq!(h.state.v0, k0 ^ 0x736f6d6570736575);
        assert_eq!(h.state.v1, k1 ^ 0x646f72616e646f6d);
        assert_eq!(h.state.v2, k0 ^ 0x6c7967656e657261);
        assert_eq!(h.state.v3, k1 ^ 0x7465646279746573);
    }

    fn assert_write_covers(old_ntail: usize, msg_len: usize) {
        kani::cover(old_ntail == 0 && msg_len == 0, "empty state and empty msg");
        kani::cover(old_ntail > 0 && msg_len < 8 - old_ntail, "early return branch");
        kani::cover(old_ntail > 0 && msg_len == 8 - old_ntail, "exact tail completion");
        kani::cover(
            old_ntail > 0 && msg_len > 8 - old_ntail && msg_len >= 16,
            "tail flush plus whole blocks",
        );
        kani::cover(old_ntail == 0 && msg_len >= 16, "fresh state plus whole blocks");
        kani::cover(msg_len > 1000, "large symbolic msg_len > 1000");
    }

    // ---- 1. Unsafe function contract: u8to64_le (incl. both load_int_le! expansions) ----

    #[kani::proof_for_contract(u8to64_le)]
    pub fn check_u8to64_le() {
        let buf_len: usize = kani::any();
        let start: usize = kani::any();
        let len: usize = kani::any();
        kani::assume(len < 8);
        kani::assume(matches!(start.checked_add(len), Some(end) if end <= buf_len));
        with_any_bytes(buf_len, |buf| {
            let _out = unsafe { u8to64_le(buf, start, len) };
            kani::cover(len == 0, "len == 0");
            kani::cover(len == 1, "len == 1");
            kani::cover(len == 2, "len == 2");
            kani::cover(len == 3, "len == 3");
            kani::cover(len == 4, "len == 4");
            kani::cover(len == 5, "len == 5");
            kani::cover(len == 6, "len == 6");
            kani::cover(len == 7, "len == 7");
            kani::cover(buf_len > 1000 && start > 500, "large buffer offset");
            kani::cover(len == 0 && start == buf_len, "one-past-the-end zero len");
        });
    }

    // ---- 2. Constructors & Invariant establishment ----

    #[kani::proof_for_contract(Hasher::<Sip13Rounds>::reset)]
    pub fn check_hasher_sip13_reset() {
        let mut h: Hasher<Sip13Rounds> = kani::any();
        kani::assume(h.tail == 0);
        h.reset();
        kani::cover(h.is_safe(), "reset establishes invariant when tail == 0");
    }

    #[kani::proof_for_contract(Hasher::<Sip24Rounds>::reset)]
    pub fn check_hasher_sip24_reset() {
        let mut h: Hasher<Sip24Rounds> = kani::any();
        kani::assume(h.tail == 0);
        h.reset();
        kani::cover(h.is_safe(), "reset establishes invariant when tail == 0");
    }

    #[kani::proof]
    pub fn check_hasher_sip13_new_with_keys() {
        let k0: u64 = kani::any();
        let k1: u64 = kani::any();
        let h: Hasher<Sip13Rounds> = Hasher::new_with_keys(k0, k1);
        assert_fresh_hasher(&h, k0, k1);
    }

    #[kani::proof]
    pub fn check_hasher_sip24_new_with_keys() {
        let k0: u64 = kani::any();
        let k1: u64 = kani::any();
        let h: Hasher<Sip24Rounds> = Hasher::new_with_keys(k0, k1);
        assert_fresh_hasher(&h, k0, k1);
    }

    #[kani::proof]
    pub fn check_hasher_sip13_default() {
        let h: Hasher<Sip13Rounds> = Default::default();
        assert_fresh_hasher(&h, 0, 0);
    }

    #[kani::proof]
    pub fn check_hasher_sip24_default() {
        let h: Hasher<Sip24Rounds> = Default::default();
        assert_fresh_hasher(&h, 0, 0);
    }

    #[kani::proof]
    pub fn check_hasher_sip13_clone() {
        let h: Hasher<Sip13Rounds> = kani::any();
        kani::assume(h.is_safe());
        let c = h.clone();
        assert!(c.is_safe());
        assert_eq!(c.k0, h.k0);
        assert_eq!(c.k1, h.k1);
        assert_eq!(c.length, h.length);
        assert_eq!(c.tail, h.tail);
        assert_eq!(c.ntail, h.ntail);
        assert_eq!(c.state.v0, h.state.v0);
        assert_eq!(c.state.v1, h.state.v1);
        assert_eq!(c.state.v2, h.state.v2);
        assert_eq!(c.state.v3, h.state.v3);
        kani::cover(h.ntail == 7, "clone preserves non-empty tail");
    }

    #[kani::proof]
    pub fn check_hasher_sip24_clone() {
        let h: Hasher<Sip24Rounds> = kani::any();
        kani::assume(h.is_safe());
        let c = h.clone();
        assert!(c.is_safe());
        assert_eq!(c.k0, h.k0);
        assert_eq!(c.k1, h.k1);
        assert_eq!(c.length, h.length);
        assert_eq!(c.tail, h.tail);
        assert_eq!(c.ntail, h.ntail);
        assert_eq!(c.state.v0, h.state.v0);
        assert_eq!(c.state.v1, h.state.v1);
        assert_eq!(c.state.v2, h.state.v2);
        assert_eq!(c.state.v3, h.state.v3);
        kani::cover(h.ntail == 7, "clone preserves non-empty tail");
    }

    #[kani::proof]
    pub fn check_siphasher_new_and_with_keys() {
        let h0 = SipHasher::new();
        assert_fresh_hasher(&h0.0.hasher, 0, 0);
        let k0: u64 = kani::any();
        let k1: u64 = kani::any();
        let h = SipHasher::new_with_keys(k0, k1);
        assert_fresh_hasher(&h.0.hasher, k0, k1);
    }

    #[kani::proof]
    pub fn check_siphasher13_new_and_with_keys() {
        let h0 = SipHasher13::new();
        assert_fresh_hasher(&h0.hasher, 0, 0);
        let k0: u64 = kani::any();
        let k1: u64 = kani::any();
        let h = SipHasher13::new_with_keys(k0, k1);
        assert_fresh_hasher(&h.hasher, k0, k1);
    }

    // ---- 3. Mixing rounds (real rounds, zero stubs) ----

    #[kani::proof]
    pub fn check_sip13_rounds() {
        let mut s: State = kani::any();
        let orig_v0 = s.v0;
        let orig_v1 = s.v1;
        Sip13Rounds::c_rounds(&mut s);
        kani::cover(orig_v0.checked_add(orig_v1).is_none(), "c_rounds wrapping_add overflows");
        let mut s2: State = kani::any();
        Sip13Rounds::d_rounds(&mut s2);
    }

    #[kani::proof]
    pub fn check_sip24_rounds() {
        let mut s: State = kani::any();
        let orig_v0 = s.v0;
        let orig_v1 = s.v1;
        Sip24Rounds::c_rounds(&mut s);
        kani::cover(orig_v0.checked_add(orig_v1).is_none(), "c_rounds wrapping_add overflows");
        let mut s2: State = kani::any();
        Sip24Rounds::d_rounds(&mut s2);
    }

    // ---- 4. Hasher<Sip13Rounds> safe methods (real rounds, zero stubs) ----

    #[kani::proof]
    #[kani::stub_verified(u8to64_le)]
    pub fn check_hasher_sip13_write() {
        let mut h: Hasher<Sip13Rounds> = kani::any();
        kani::assume(h.is_safe());
        let old_tail = h.tail;
        let old_ntail = h.ntail;
        let old_len = h.length;
        let msg_len: usize = kani::any();
        kani::assume(old_len.checked_add(msg_len).is_some());
        with_any_bytes(msg_len, |msg| {
            h.write(msg);
            assert!(h.is_safe());
            assert_buffering(old_tail, old_ntail, old_len, msg, h.tail, h.ntail, h.length);
            assert_write_covers(old_ntail, msg_len);
        });
    }

    #[kani::proof]
    #[kani::stub_verified(u8to64_le)]
    #[kani::stub(<Sip13Rounds as Sip>::c_rounds, stub_sip13_c_rounds)]
    pub fn check_hasher_sip13_write_str() {
        let mut h: Hasher<Sip13Rounds> = kani::any();
        kani::assume(h.is_safe());
        let old_tail = h.tail;
        let old_ntail = h.ntail;
        let old_len = h.length;
        let s_len: usize = kani::any();
        kani::assume(s_len <= MAX_STR_LEN);
        kani::assume(old_len.checked_add(s_len).and_then(|n| n.checked_add(1)).is_some());
        with_any_bytes(s_len, |bytes| {
            // `write_str` delegates directly to `self.write(s.as_bytes()); self.write_u8(0xFF);`
            // without inspecting UTF-8 validity; multi-byte valid UTF-8 is also covered below.
            let s = unsafe { crate::str::from_utf8_unchecked(bytes) };
            h.write_str(s);
            assert!(h.is_safe());
            assert_buffering_str(old_tail, old_ntail, old_len, bytes, h.tail, h.ntail, h.length);
            kani::cover(old_ntail == 7 && s_len == 0, "write_str 0xFF completes tail");
            kani::cover(s_len > 1000, "write_str large symbolic length > 1000");
        });
    }

    #[kani::proof]
    #[kani::stub_verified(u8to64_le)]
    #[kani::stub(<Sip13Rounds as Sip>::c_rounds, stub_sip13_c_rounds)]
    pub fn check_hasher_sip13_write_str_utf8() {
        let mut h: Hasher<Sip13Rounds> = kani::any();
        kani::assume(h.is_safe());
        let old_tail = h.tail;
        let old_ntail = h.ntail;
        let old_len = h.length;
        let choice: u8 = kani::any();
        let s = match choice {
            0 => "",
            1 => "a",
            2 => "é",
            3 => "€",
            4 => "🦀",
            _ => "aé€🦀12345",
        };
        let bytes = s.as_bytes();
        kani::assume(old_len.checked_add(bytes.len()).and_then(|n| n.checked_add(1)).is_some());
        h.write_str(s);
        assert!(h.is_safe());
        assert_buffering_str(old_tail, old_ntail, old_len, bytes, h.tail, h.ntail, h.length);
        kani::cover(choice == 4, "4-byte UTF-8");
        kani::cover(choice == 5, "multi-block UTF-8");
    }

    #[kani::proof]
    pub fn check_hasher_sip13_finish() {
        let h: Hasher<Sip13Rounds> = kani::any();
        kani::assume(h.is_safe());
        let before = h.clone();
        let _out = h.finish();
        assert!(h.is_safe());
        assert_eq!(h.length, before.length);
        assert_eq!(h.tail, before.tail);
        assert_eq!(h.ntail, before.ntail);
        assert_eq!(h.state.v0, before.state.v0);
        assert_eq!(h.state.v1, before.state.v1);
        assert_eq!(h.state.v2, before.state.v2);
        assert_eq!(h.state.v3, before.state.v3);
        kani::cover(h.ntail == 7, "finish with full 7-byte tail");
        kani::cover(h.length >= 256, "finish wraps length mod 256");
    }

    // ---- 5. Hasher<Sip24Rounds> safe methods (stubbed c_rounds for write/write_str) ----

    #[kani::proof]
    #[kani::stub_verified(u8to64_le)]
    #[kani::stub(<Sip24Rounds as Sip>::c_rounds, stub_sip24_c_rounds)]
    pub fn check_hasher_sip24_write() {
        let mut h: Hasher<Sip24Rounds> = kani::any();
        kani::assume(h.is_safe());
        let old_tail = h.tail;
        let old_ntail = h.ntail;
        let old_len = h.length;
        let msg_len: usize = kani::any();
        kani::assume(old_len.checked_add(msg_len).is_some());
        with_any_bytes(msg_len, |msg| {
            h.write(msg);
            assert!(h.is_safe());
            assert_buffering(old_tail, old_ntail, old_len, msg, h.tail, h.ntail, h.length);
            assert_write_covers(old_ntail, msg_len);
        });
    }

    #[kani::proof]
    #[kani::stub_verified(u8to64_le)]
    #[kani::stub(<Sip24Rounds as Sip>::c_rounds, stub_sip24_c_rounds)]
    pub fn check_hasher_sip24_write_str() {
        let mut h: Hasher<Sip24Rounds> = kani::any();
        kani::assume(h.is_safe());
        let old_tail = h.tail;
        let old_ntail = h.ntail;
        let old_len = h.length;
        let s_len: usize = kani::any();
        kani::assume(s_len <= MAX_STR_LEN);
        kani::assume(old_len.checked_add(s_len).and_then(|n| n.checked_add(1)).is_some());
        with_any_bytes(s_len, |bytes| {
            let s = unsafe { crate::str::from_utf8_unchecked(bytes) };
            h.write_str(s);
            assert!(h.is_safe());
            assert_buffering_str(old_tail, old_ntail, old_len, bytes, h.tail, h.ntail, h.length);
            kani::cover(old_ntail == 7 && s_len == 0, "write_str 0xFF completes tail");
            kani::cover(s_len > 1000, "write_str large symbolic length > 1000");
        });
    }

    #[kani::proof]
    pub fn check_hasher_sip24_finish() {
        let h: Hasher<Sip24Rounds> = kani::any();
        kani::assume(h.is_safe());
        let before = h.clone();
        let _out = h.finish();
        assert!(h.is_safe());
        assert_eq!(h.length, before.length);
        assert_eq!(h.tail, before.tail);
        assert_eq!(h.ntail, before.ntail);
        assert_eq!(h.state.v0, before.state.v0);
        assert_eq!(h.state.v1, before.state.v1);
        assert_eq!(h.state.v2, before.state.v2);
        assert_eq!(h.state.v3, before.state.v3);
        kani::cover(h.ntail == 7, "finish with full 7-byte tail");
        kani::cover(h.length >= 256, "finish wraps length mod 256");
    }

    // ---- 6. Public wrappers: SipHasher & SipHasher13 ----

    #[kani::proof]
    #[kani::stub_verified(u8to64_le)]
    #[kani::stub(<Sip24Rounds as Sip>::c_rounds, stub_sip24_c_rounds)]
    pub fn check_siphasher_write() {
        let mut h: SipHasher = kani::any();
        kani::assume(h.is_safe());
        let old_tail = h.0.hasher.tail;
        let old_ntail = h.0.hasher.ntail;
        let old_len = h.0.hasher.length;
        let msg_len: usize = kani::any();
        kani::assume(old_len.checked_add(msg_len).is_some());
        with_any_bytes(msg_len, |msg| {
            h.write(msg);
            assert!(h.is_safe());
            assert_buffering(
                old_tail,
                old_ntail,
                old_len,
                msg,
                h.0.hasher.tail,
                h.0.hasher.ntail,
                h.0.hasher.length,
            );
            assert_write_covers(old_ntail, msg_len);
        });
    }

    #[kani::proof]
    #[kani::stub_verified(u8to64_le)]
    #[kani::stub(<Sip24Rounds as Sip>::c_rounds, stub_sip24_c_rounds)]
    pub fn check_siphasher_write_str() {
        let mut h: SipHasher = kani::any();
        kani::assume(h.is_safe());
        let old_tail = h.0.hasher.tail;
        let old_ntail = h.0.hasher.ntail;
        let old_len = h.0.hasher.length;
        let s_len: usize = kani::any();
        kani::assume(s_len <= MAX_STR_LEN);
        kani::assume(old_len.checked_add(s_len).and_then(|n| n.checked_add(1)).is_some());
        with_any_bytes(s_len, |bytes| {
            let s = unsafe { crate::str::from_utf8_unchecked(bytes) };
            h.write_str(s);
            assert!(h.is_safe());
            assert_buffering_str(
                old_tail,
                old_ntail,
                old_len,
                bytes,
                h.0.hasher.tail,
                h.0.hasher.ntail,
                h.0.hasher.length,
            );
            kani::cover(s_len > 1000, "SipHasher::write_str large symbolic length > 1000");
        });
    }

    #[kani::proof]
    pub fn check_siphasher_finish() {
        let h: SipHasher = kani::any();
        kani::assume(h.is_safe());
        let before = h.clone();
        let _out = h.finish();
        assert!(h.is_safe());
        assert_eq!(h.0.hasher.length, before.0.hasher.length);
        assert_eq!(h.0.hasher.tail, before.0.hasher.tail);
        assert_eq!(h.0.hasher.ntail, before.0.hasher.ntail);
        kani::cover(h.0.hasher.ntail == 7, "SipHasher::finish full tail");
    }

    #[kani::proof_for_contract(<SipHasher13 as HasherTrait>::write)]
    #[kani::stub_verified(u8to64_le)]
    #[kani::stub(<Sip13Rounds as Sip>::c_rounds, stub_sip13_c_rounds)]
    pub fn check_siphasher13_write() {
        let mut h: SipHasher13 = kani::any();
        kani::assume(h.is_safe());
        let old_ntail = h.hasher.ntail;
        let old_len = h.hasher.length;
        let msg_len: usize = kani::any();
        kani::assume(old_len.checked_add(msg_len).is_some());
        with_any_bytes(msg_len, |msg| {
            h.write(msg);
            assert_write_covers(old_ntail, msg_len);
        });
    }

    #[kani::proof]
    #[kani::stub_verified(u8to64_le)]
    #[kani::stub(<Sip13Rounds as Sip>::c_rounds, stub_sip13_c_rounds)]
    pub fn check_siphasher13_write_str() {
        let mut h: SipHasher13 = kani::any();
        kani::assume(h.is_safe());
        let old_tail = h.hasher.tail;
        let old_ntail = h.hasher.ntail;
        let old_len = h.hasher.length;
        let s_len: usize = kani::any();
        kani::assume(s_len <= MAX_STR_LEN);
        kani::assume(old_len.checked_add(s_len).and_then(|n| n.checked_add(1)).is_some());
        with_any_bytes(s_len, |bytes| {
            let s = unsafe { crate::str::from_utf8_unchecked(bytes) };
            h.write_str(s);
            assert!(h.is_safe());
            assert_buffering_str(
                old_tail,
                old_ntail,
                old_len,
                bytes,
                h.hasher.tail,
                h.hasher.ntail,
                h.hasher.length,
            );
            kani::cover(old_ntail == 7 && s_len == 0, "SipHasher13::write_str 0xFF completes tail");
            kani::cover(s_len > 1000, "SipHasher13::write_str large symbolic length > 1000");
        });
    }

    #[kani::proof]
    pub fn check_siphasher13_finish() {
        let h: SipHasher13 = kani::any();
        kani::assume(h.is_safe());
        let before = h.clone();
        let _out = h.finish();
        assert!(h.is_safe());
        assert_eq!(h.hasher.length, before.hasher.length);
        assert_eq!(h.hasher.tail, before.hasher.tail);
        assert_eq!(h.hasher.ntail, before.hasher.ntail);
        kani::cover(h.hasher.ntail == 7, "SipHasher13::finish full tail");
    }

    // ---- 7. Reference test vectors (coretests/tests/hash/sip.rs, zero unwind) ----
    // Note: because `#[kani::loop_modifies(&self.state, &i)]` havocs `self.state` on entry
    // to `while i < len - left`, these harnesses check:
    //   - incremental 1-byte-at-a-time over all 64 lengths 0..64 (exercises `new_with_keys`,
    //     `reset`, 1-byte `u8to64_le`, early return, tail-flush `c_rounds`, `finish`, `d_rounds`),
    //   - single-shot lengths 0..=7 (exercises 4+2+1 `u8to64_le` for every length 0..7 + `finish`),
    //   - split `1 + 7` blocks up to length 63 (exercises `c_rounds` on full 8-byte blocks in tail flush).

    macro_rules! check_inc_64 {
        ($st:expr, $vecs:expr) => {
            macro_rules! step {
                ($t:expr) => {
                    assert_eq!($st.finish(), u64::from_le_bytes($vecs[$t]));
                    $st.write(&[$t as u8]);
                };
            }
            step!(0);
            step!(1);
            step!(2);
            step!(3);
            step!(4);
            step!(5);
            step!(6);
            step!(7);
            step!(8);
            step!(9);
            step!(10);
            step!(11);
            step!(12);
            step!(13);
            step!(14);
            step!(15);
            step!(16);
            step!(17);
            step!(18);
            step!(19);
            step!(20);
            step!(21);
            step!(22);
            step!(23);
            step!(24);
            step!(25);
            step!(26);
            step!(27);
            step!(28);
            step!(29);
            step!(30);
            step!(31);
            step!(32);
            step!(33);
            step!(34);
            step!(35);
            step!(36);
            step!(37);
            step!(38);
            step!(39);
            step!(40);
            step!(41);
            step!(42);
            step!(43);
            step!(44);
            step!(45);
            step!(46);
            step!(47);
            step!(48);
            step!(49);
            step!(50);
            step!(51);
            step!(52);
            step!(53);
            step!(54);
            step!(55);
            step!(56);
            step!(57);
            step!(58);
            step!(59);
            step!(60);
            step!(61);
            step!(62);
            assert_eq!($st.finish(), u64::from_le_bytes($vecs[63]));
        };
    }

    macro_rules! check_short_and_split {
        ($mk:expr, $vecs:expr) => {
            const MSG63: [u8; 63] = [
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
                23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43,
                44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62,
            ];
            macro_rules! short {
                ($n:expr) => {
                    let mut st = $mk();
                    st.write(&MSG63[..$n]);
                    assert_eq!(st.finish(), u64::from_le_bytes($vecs[$n]));
                };
            }
            short!(0);
            short!(1);
            short!(2);
            short!(3);
            short!(4);
            short!(5);
            short!(6);
            short!(7);

            // Feed 8-byte blocks as (1 byte) + (7 bytes) so `c_rounds` runs in the tail-flush path
            // without entering `while i < len - left`.
            let mut st = $mk();
            st.write(&MSG63[0..1]);
            st.write(&MSG63[1..8]);
            assert_eq!(st.finish(), u64::from_le_bytes($vecs[8]));
            st.write(&MSG63[8..9]);
            st.write(&MSG63[9..15]);
            assert_eq!(st.finish(), u64::from_le_bytes($vecs[15]));
            st.write(&MSG63[15..16]);
            assert_eq!(st.finish(), u64::from_le_bytes($vecs[16]));
            st.write(&MSG63[16..17]);
            st.write(&MSG63[17..24]);
            st.write(&MSG63[24..25]);
            st.write(&MSG63[25..31]);
            assert_eq!(st.finish(), u64::from_le_bytes($vecs[31]));
            st.write(&MSG63[31..32]);
            st.write(&MSG63[32..33]);
            st.write(&MSG63[33..40]);
            st.write(&MSG63[40..41]);
            st.write(&MSG63[41..48]);
            st.write(&MSG63[48..49]);
            st.write(&MSG63[49..56]);
            st.write(&MSG63[56..63]);
            assert_eq!(st.finish(), u64::from_le_bytes($vecs[63]));
        };
    }

    #[kani::proof]
    pub fn check_siphash13_ref_vectors_inc() {
        let mut st = SipHasher13::new_with_keys(REF_K0, REF_K1);
        check_inc_64!(st, VECS_13);
    }

    #[kani::proof]
    pub fn check_siphash24_ref_vectors_inc() {
        let mut st = SipHasher::new_with_keys(REF_K0, REF_K1);
        check_inc_64!(st, VECS_24);
    }

    #[kani::proof]
    pub fn check_siphash13_ref_vectors_short_and_split() {
        check_short_and_split!(|| SipHasher13::new_with_keys(REF_K0, REF_K1), VECS_13);
    }

    #[kani::proof]
    pub fn check_siphash24_ref_vectors_short_and_split() {
        check_short_and_split!(|| SipHasher::new_with_keys(REF_K0, REF_K1), VECS_24);
    }
}
