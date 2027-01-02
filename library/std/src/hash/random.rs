//! This module exists to isolate [`RandomState`] and [`DefaultHasher`] outside of the
//! [`collections`] module without actually publicly exporting them, so that parts of that
//! implementation can more easily be moved to the [`alloc`] crate.
//!
//! Although its items are public and contain stability attributes, they can't actually be accessed
//! outside this crate.
//!
//! [`collections`]: crate::collections

use super::{BuildHasher, Hasher, SipHasher13};
use crate::cell::Cell;
use crate::fmt;
use crate::sys::random::hashmap_random_keys;

/// `RandomState` is the default state for [`HashMap`] types.
///
/// A particular instance `RandomState` will create the same instances of
/// [`Hasher`], but the hashers created by two different `RandomState`
/// instances are unlikely to produce the same result for the same values.
///
/// [`HashMap`]: crate::collections::HashMap
///
/// # Examples
///
/// ```
/// use std::collections::HashMap;
/// use std::hash::RandomState;
///
/// let s = RandomState::new();
/// let mut map = HashMap::with_hasher(s);
/// map.insert(1, 2);
/// ```
#[stable(feature = "hashmap_build_hasher", since = "1.7.0")]
#[derive(Clone)]
pub struct RandomState {
    k0: u64,
    k1: u64,
}

impl RandomState {
    /// Constructs a new `RandomState` that is initialized with random keys.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::hash::RandomState;
    ///
    /// let s = RandomState::new();
    /// ```
    #[inline]
    #[allow(deprecated)]
    // rand
    #[must_use]
    #[stable(feature = "hashmap_build_hasher", since = "1.7.0")]
    pub fn new() -> RandomState {
        // Historically this function did not cache keys from the OS and instead
        // simply always called `rand::thread_rng().gen()` twice. In #31356 it
        // was discovered, however, that because we re-seed the thread-local RNG
        // from the OS periodically that this can cause excessive slowdown when
        // many hash maps are created on a thread. To solve this performance
        // trap we cache the first set of randomly generated keys per-thread.
        //
        // Later in #36481 it was discovered that exposing a deterministic
        // iteration order allows a form of DOS attack. To counter that we
        // increment one of the seeds on every RandomState creation, giving
        // every corresponding HashMap a different iteration order.
        thread_local!(static KEYS: Cell<(u64, u64)> = {
            Cell::new(hashmap_random_keys())
        });

        KEYS.with(|keys| {
            let (k0, k1) = keys.get();
            keys.set((k0.wrapping_add(1), k1));
            RandomState { k0, k1 }
        })
    }
}

#[stable(feature = "hashmap_build_hasher", since = "1.7.0")]
impl BuildHasher for RandomState {
    type Hasher = DefaultHasher;
    #[inline]
    fn build_hasher(&self) -> DefaultHasher {
        DefaultHasher(SipHasher13::new_with_keys(self.k0, self.k1))
    }
}

/// The default [`Hasher`] used by [`RandomState`].
///
/// The internal algorithm is not specified, and so it and its hashes should
/// not be relied upon over releases.
#[derive(Clone, Debug)]
#[stable(feature = "hashmap_build_hasher", since = "1.7.0")]
pub struct DefaultHasher(SipHasher13);

impl DefaultHasher {
    /// Creates a new `DefaultHasher`.
    ///
    /// This hasher is not guaranteed to be the same as all other
    /// `DefaultHasher` instances, but is the same as all other `DefaultHasher`
    /// instances created through `new` or `default`.
    #[stable(feature = "hashmap_default_hasher", since = "1.13.0")]
    #[inline]
    #[rustc_const_unstable(feature = "const_default", issue = "143894")]
    #[must_use]
    pub const fn new() -> DefaultHasher {
        DefaultHasher(SipHasher13::new_with_keys(0, 0))
    }
}

#[stable(feature = "hashmap_default_hasher", since = "1.13.0")]
#[rustc_const_unstable(feature = "const_default", issue = "143894")]
const impl Default for DefaultHasher {
    /// Creates a new `DefaultHasher` using [`new`].
    /// See its documentation for more.
    ///
    /// [`new`]: DefaultHasher::new
    #[inline]
    fn default() -> DefaultHasher {
        DefaultHasher::new()
    }
}

#[stable(feature = "hashmap_default_hasher", since = "1.13.0")]
impl Hasher for DefaultHasher {
    // The underlying `SipHasher13` doesn't override the other
    // `write_*` methods, so it's ok not to forward them here.

    #[inline]
    fn write(&mut self, msg: &[u8]) {
        self.0.write(msg)
    }

    #[inline]
    fn write_str(&mut self, s: &str) {
        self.0.write_str(s);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0.finish()
    }
}

#[stable(feature = "hashmap_build_hasher", since = "1.7.0")]
impl Default for RandomState {
    /// Constructs a new `RandomState`.
    #[inline]
    fn default() -> RandomState {
        RandomState::new()
    }
}

#[stable(feature = "std_debug", since = "1.16.0")]
impl fmt::Debug for RandomState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("RandomState").finish_non_exhaustive()
    }
}

#[cfg(kani)]
mod verify {
    use core::kani;
    use core::ub_checks::Invariant;

    use super::*;

    // Max object size under CBMC `--object-bits 12` on 64-bit targets: 2^(64 - 12 - 1) - 1.
    const MAX_CBMC_LEN: usize = (1usize << 51) - 1;
    const MAX_STR_LEN: usize = MAX_CBMC_LEN - 1;

    unsafe extern "C" {
        fn malloc(size: usize) -> *mut u8;
        fn free(ptr: *mut u8);
    }

    #[unstable(feature = "kani", issue = "none")]
    impl Invariant for DefaultHasher {
        #[inline]
        fn is_safe(&self) -> bool {
            self.0.is_safe()
        }
    }

    fn with_any_bytes<R>(len: usize, f: impl FnOnce(&[u8]) -> R) -> R {
        kani::assume(len <= MAX_CBMC_LEN);
        if len == 0 {
            let ptr = core::ptr::NonNull::<u8>::dangling().as_ptr();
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
        kani::cover(expected_ntail == 7 && k == 6, "DefaultHasher buffering checks byte 6 of 7");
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
        kani::cover(
            expected_ntail == 7 && k == 6,
            "DefaultHasher buffering_str checks byte 6 of 7",
        );
    }

    #[kani::proof]
    pub fn check_default_hasher_new_and_default() {
        let h1 = DefaultHasher::new();
        assert!(h1.is_safe());
        assert_eq!(h1.0.kani_buffer_state(), (0, 0, 0));
        let h2 = DefaultHasher::default();
        assert!(h2.is_safe());
        assert_eq!(h2.0.kani_buffer_state(), (0, 0, 0));
    }

    // Cross-crate contract delegation stubs mirroring the `SipHasher13` buffering
    // specifications verified in `core::hash::sip::verify::check_siphasher13_write`
    // (`#[kani::proof_for_contract]`) and `core::hash::sip::verify::check_siphasher13_write_str`
    // (`#[kani::proof]`, because `Hasher::write_str` is a default trait method that Kani
    // rejects for `proof_for_contract`). Required because Kani 0.68.0's `#[kani::stub_verified]`
    // checks for `#[proof_for_contract]` only within the current crate
    // (`kani-compiler/src/kani_middle/mod.rs:120`).
    fn stub_siphasher13_write_contract(this: &mut SipHasher13, msg: &[u8]) {
        let (old_len, old_tail, old_ntail) = this.kani_buffer_state();
        assert!(this.is_safe() && old_len.checked_add(msg.len()).is_some());
        *this = kani::any();
        let (new_len, new_tail, new_ntail) = this.kani_buffer_state();
        kani::assume(SipHasher13::kani_buffering_eq(
            old_tail, old_ntail, old_len, msg, new_tail, new_ntail, new_len,
        ));
    }

    fn stub_siphasher13_write_str_contract(this: &mut SipHasher13, s: &str) {
        let (old_len, old_tail, old_ntail) = this.kani_buffer_state();
        assert!(
            this.is_safe() && old_len.checked_add(s.len()).and_then(|n| n.checked_add(1)).is_some()
        );
        *this = kani::any();
        let (new_len, new_tail, new_ntail) = this.kani_buffer_state();
        kani::assume(SipHasher13::kani_buffering_str_eq(
            old_tail,
            old_ntail,
            old_len,
            s.as_bytes(),
            new_tail,
            new_ntail,
            new_len,
        ));
    }

    #[kani::proof]
    #[kani::stub(<SipHasher13 as Hasher>::write, stub_siphasher13_write_contract)]
    pub fn check_default_hasher_write() {
        let mut h = DefaultHasher(kani::any());
        kani::assume(h.is_safe());
        let (old_len, old_tail, old_ntail) = h.0.kani_buffer_state();
        let msg_len: usize = kani::any();
        kani::assume(old_len.checked_add(msg_len).is_some());
        with_any_bytes(msg_len, |msg| {
            h.write(msg);
            assert!(h.is_safe());
            let (new_len, new_tail, new_ntail) = h.0.kani_buffer_state();
            assert_buffering(old_tail, old_ntail, old_len, msg, new_tail, new_ntail, new_len);
            kani::cover(old_ntail > 0 && msg_len < 8 - old_ntail, "early return branch");
            kani::cover(old_ntail > 0 && msg_len == 8 - old_ntail, "exact tail completion");
            kani::cover(
                old_ntail > 0 && msg_len > 8 - old_ntail && msg_len >= 16,
                "tail flush plus whole blocks",
            );
            kani::cover(msg_len > 1000, "DefaultHasher::write large msg_len > 1000");
        });
    }

    #[kani::proof]
    #[kani::stub(<SipHasher13 as Hasher>::write_str, stub_siphasher13_write_str_contract)]
    pub fn check_default_hasher_write_str() {
        let mut h = DefaultHasher(kani::any());
        kani::assume(h.is_safe());
        let (old_len, old_tail, old_ntail) = h.0.kani_buffer_state();
        let s_len: usize = kani::any();
        kani::assume(s_len <= MAX_STR_LEN);
        kani::assume(old_len.checked_add(s_len).and_then(|n| n.checked_add(1)).is_some());
        with_any_bytes(s_len, |bytes| {
            let s = unsafe { core::str::from_utf8_unchecked(bytes) };
            h.write_str(s);
            assert!(h.is_safe());
            let (new_len, new_tail, new_ntail) = h.0.kani_buffer_state();
            assert_buffering_str(old_tail, old_ntail, old_len, bytes, new_tail, new_ntail, new_len);
            kani::cover(old_ntail == 7 && s_len == 0, "write_str 0xFF completes tail");
            kani::cover(s_len > 1000, "DefaultHasher::write_str large s_len > 1000");
        });
    }

    #[kani::proof]
    pub fn check_default_hasher_finish() {
        let h = DefaultHasher(kani::any());
        kani::assume(h.is_safe());
        let before = h.0.kani_buffer_state();
        let _out = h.finish();
        assert!(h.is_safe());
        assert_eq!(h.0.kani_buffer_state(), before);
        kani::cover(before.2 == 7, "DefaultHasher::finish full tail");
    }
}
