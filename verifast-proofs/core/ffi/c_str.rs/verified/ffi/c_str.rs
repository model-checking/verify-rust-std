//! [`CStr`] and its related types.

use safety::{ensures, requires};

use crate::cmp::Ordering;
use crate::error::Error;
use crate::ffi::c_char;
use crate::intrinsics::const_eval_select;
use crate::iter::FusedIterator;
#[cfg(kani)]
use crate::kani;
use crate::marker::PhantomData;
use crate::num::niche_types::UsizeNoHighBitMinusOne;
use crate::ptr::NonNull;
use crate::slice::memchr;
use crate::ub_checks::Invariant;
#[allow(unused_imports)]
use crate::ub_checks::can_dereference;
use crate::{fmt, ops, range, slice, str};

// FIXME: because this is doc(inline)d, we *have* to use intra-doc links because the actual link
//   depends on where the item is being documented. however, since this is libcore, we can't
//   actually reference libstd or liballoc in intra-doc links. so, the best we can do is remove the
//   links to `CString` and `String` for now until a solution is developed

/// A dynamically-sized view of a C string.
///
/// The type `&CStr` represents a reference to a borrowed nul-terminated
/// array of bytes. It can be constructed safely from a <code>&[[u8]]</code>
/// slice, or unsafely from a raw `*const c_char`. It can be expressed as a
/// literal in the form `c"Hello world"`.
///
/// The `&CStr` can then be converted to a Rust <code>&[str]</code> by performing
/// UTF-8 validation, or into an owned `CString`.
///
/// `&CStr` is to `CString` as <code>&[str]</code> is to `String`: the former
/// in each pair are borrowing references; the latter are owned
/// strings.
///
/// Note that this structure does **not** have a guaranteed layout (the `repr(transparent)`
/// notwithstanding) and should not be placed in the signatures of FFI functions.
/// Instead, safe wrappers of FFI functions may leverage [`CStr::as_ptr`] and the unsafe
/// [`CStr::from_ptr`] constructor to provide a safe interface to other consumers.
///
/// # Examples
///
/// Inspecting a foreign C string:
///
/// ```
/// use std::ffi::CStr;
/// use std::os::raw::c_char;
///
/// # /* Extern functions are awkward in doc comments - fake it instead
/// extern "C" { fn my_string() -> *const c_char; }
/// # */ unsafe extern "C" fn my_string() -> *const c_char { c"hello".as_ptr() }
///
/// unsafe {
///     let slice = CStr::from_ptr(my_string());
///     println!("string buffer size without nul terminator: {}", slice.to_bytes().len());
/// }
/// ```
///
/// Passing a Rust-originating C string:
///
/// ```
/// use std::ffi::CStr;
/// use std::os::raw::c_char;
///
/// fn work(data: &CStr) {
///     unsafe extern "C" fn work_with(s: *const c_char) {}
///     unsafe { work_with(data.as_ptr()) }
/// }
///
/// let s = c"Hello world!";
/// work(&s);
/// ```
///
/// Converting a foreign C string into a Rust `String`:
///
/// ```
/// use std::ffi::CStr;
/// use std::os::raw::c_char;
///
/// # /* Extern functions are awkward in doc comments - fake it instead
/// extern "C" { fn my_string() -> *const c_char; }
/// # */ unsafe extern "C" fn my_string() -> *const c_char { c"hello".as_ptr() }
///
/// fn my_string_safe() -> String {
///     let cstr = unsafe { CStr::from_ptr(my_string()) };
///     // Get a copy-on-write Cow<'_, str>, then extract the
///     // allocated String (or allocate a fresh one if needed).
///     cstr.to_string_lossy().into_owned()
/// }
///
/// println!("string: {}", my_string_safe());
/// ```
///
/// [str]: prim@str "str"
#[derive(Hash)]
#[derive_const(PartialEq, Eq)]
#[stable(feature = "core_c_str", since = "1.64.0")]
#[rustc_has_incoherent_inherent_impls]
// `fn from` in `impl From<&CStr> for Box<CStr>` current implementation relies
// on `CStr` being layout-compatible with `[u8]`.
// However, `CStr` layout is considered an implementation detail and must not be relied upon. We
// want `repr(transparent)` but we don't want it to show up in rustdoc, so we hide it under
// `cfg(doc)`. This is an ad-hoc implementation of attribute privacy.
#[repr(transparent)]
pub struct CStr {
    // FIXME: this should not be represented with a DST slice but rather with
    //        just a raw `c_char` along with some form of marker to make
    //        this an unsized type. Essentially `sizeof(&CStr)` should be the
    //        same as `sizeof(&c_char)` but `CStr` should be an unsized type.
    inner: [c_char],
}

/*@

// The CStr invariant (the `Invariant` impl below): one nul, at the end.
fix is_cstr(bs: list<u8>) -> bool {
    match bs {
        nil => false,
        cons(b, bs0) => if b == 0 { bs0 == nil } else { is_cstr(bs0) }
    }
}

// No nul in bs.
fix no_nul(bs: list<u8>) -> bool {
    match bs {
        nil => true,
        cons(b, bs0) => b != 0 && no_nul(bs0)
    }
}

lem no_nul_take_step(bs: list<u8>, i: i32)
    req 0 <= i &*& i < length(bs) &*& no_nul(take(i, bs)) == true &*& nth(i, bs) != 0;
    ens no_nul(take(i + 1, bs)) == true;
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if i > 0 { no_nul_take_step(bs0, i - 1); }
        }
    }
}

// No nul before position i: then i is a position of bs (the nul at the end comes at i or later).
lem cstr_no_nul_prefix(bs: list<u8>, i: i32)
    req is_cstr(bs) == true &*& 0 <= i &*& no_nul(take(i, bs)) == true;
    ens i < length(bs);
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if i > 0 {
                if b == 0 {} else { cstr_no_nul_prefix(bs0, i - 1); }
            }
        }
    }
}

lem no_nul_nth(xs: list<u8>, i: i32)
    req no_nul(xs) == true &*& 0 <= i &*& i < length(xs);
    ens nth(i, xs) != 0;
{
    match xs {
        nil => {}
        cons(x, xs0) => { if i > 0 { no_nul_nth(xs0, i - 1); } }
    }
}

// The first nul is the last byte.
lem cstr_first_nul(bs: list<u8>, i: i32)
    req is_cstr(bs) == true &*& 0 <= i &*& i < length(bs) &*& no_nul(take(i, bs)) == true &*& nth(i, bs) == 0;
    ens i == length(bs) - 1;
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if i > 0 { cstr_first_nul(bs0, i - 1); }
        }
    }
}

// memchr's contract says "no byte is x" with mem; for x = 0 that is no_nul.
lem not_mem_zero_no_nul(bs: list<u8>)
    req true;
    ens !mem(0, bs) == no_nul(bs);
{
    match bs {
        nil => {}
        cons(b, bs0) => { not_mem_zero_no_nul(bs0); }
    }
}

// The bytes up to and including the first nul are a C string.
lem cstr_take_first_nul(bs: list<u8>, i: i32)
    req 0 <= i &*& i < length(bs) &*& no_nul(take(i, bs)) == true &*& nth(i, bs) == 0;
    ens is_cstr(take(i + 1, bs)) == true;
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if i > 0 { cstr_take_first_nul(bs0, i - 1); }
        }
    }
}

lem drop_nth_tail(i: i32, vs: list<u8>)
    req 0 <= i &*& i < length(vs);
    ens drop(i, vs) == cons(nth(i, vs), drop(i + 1, vs));
{
    match vs {
        nil => {}
        cons(v, vs0) => { if i > 0 { drop_nth_tail(i - 1, vs0); } }
    }
}

// The byte at position i of an array, taken out.
lem array_open_at(p: *u8, i: i32)
    req [?f]p[..?n] |-> ?vs &*& 0 <= i &*& i < n;
    ens [f]p[..i] |-> take(i, vs) &*& [f](*(p + i) |-> nth(i, vs)) &*& [f](p + i + 1)[..n - i - 1] |-> drop(i + 1, vs) &*& length(vs) == n;
{
    array_split(p, i);
    drop_nth_tail(i, vs);
    open [f]array::<u8>(p + i, n - i, drop(i, vs));
}

// ... and put back.
lem array_close_at(p: *u8, i: i32, n: i32, vs: list<u8>)
    req [?f]p[..i] |-> take(i, vs) &*& [f](*(p + i) |-> nth(i, vs)) &*& [f](p + i + 1)[..n - i - 1] |-> drop(i + 1, vs) &*&
        0 <= i &*& i < n &*& length(vs) == n;
    ens [f]p[..n] |-> vs;
{
    drop_nth_tail(i, vs);
    points_to_limits(p + i);
    close [f]array::<u8>(p + i, n - i, drop(i, vs));
    array_join(p);
}

// The bytes of a CStr place.
fix cstr_bytes_ptr(l: *CStr) -> *u8 { &(*l).inner as *u8 }

// The bytes of a CStr at l: they are there, and they satisfy the invariant.
pred cstr_bytes(l: *CStr, bs: list<u8>) =
    (cstr_bytes_ptr(l))[..ptr_len(l)] |-> bs &*& is_cstr(bs) == true &*&
    slice_ptr_valid::<u8>(cstr_bytes_ptr(l), ptr_len(l)) == true;

// What is needed to end a new shared slice p, made from the bytes at x (see init_slice_ref_readonly).
pred slice_readonly_end_tokens(p: *u8, x: *u8, n: i32, f: real) =
    if n <= 0 { true } else { ref_readonly_end_token::<u8>(p, x, f) &*& slice_readonly_end_tokens(p + 1, x + 1, n - 1, f) };

// Sets up a new shared slice p of the bytes at x: half of the fraction of the bytes goes to p.
lem init_slice_ref_readonly(p: *u8, x: *u8, n: i32)
    req slice_ref_init_perm::<u8>(p, x, n) &*& [?f]x[..n] |-> ?bs &*& (p as pointer).address == (x as pointer).address;
    ens slice_readonly_end_tokens(p, x, n, f/2) &*& [f/2]x[..n] |-> bs &*& [f/2]p[..n] |-> bs &*& slice_ref_initialized::<u8>(p, n);
{
    open slice_ref_init_perm::<u8>(p, x, n);
    open array::<u8>(x, n, bs);
    if n <= 0 {
        assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((x as pointer).provenance));
        assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((x as pointer).provenance));
        close [f/2]array::<u8>(x, n, bs);
        close [f/2]array::<u8>(x, n, bs);
        close [f/2]array::<u8>(p, n, bs);
        close slice_ref_initialized::<u8>(p, n);
        close slice_readonly_end_tokens(p, x, n, f/2);
    } else {
        init_ref_readonly(p, 1/2);
        init_slice_ref_readonly(p + 1, x + 1, n - 1);
        points_to_limits(p);
        close [f/2]array::<u8>(x, n, bs);
        close [f/2]array::<u8>(p, n, bs);
        close slice_ref_initialized::<u8>(p, n);
        close slice_readonly_end_tokens(p, x, n, f/2);
    }
}

@*/

/// An error indicating that a nul byte was not in the expected position.
///
/// The slice used to create a [`CStr`] must have one and only one nul byte,
/// positioned at the end.
///
/// This error is created by the [`CStr::from_bytes_with_nul`] method.
/// See its documentation for more.
///
/// # Examples
///
/// ```
/// use std::ffi::{CStr, FromBytesWithNulError};
///
/// let _: FromBytesWithNulError = CStr::from_bytes_with_nul(b"f\0oo").unwrap_err();
/// ```
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[stable(feature = "core_c_str", since = "1.64.0")]
pub enum FromBytesWithNulError {
    /// Data provided contains an interior nul byte at byte `position`.
    InteriorNul {
        /// The position of the interior nul byte.
        position: usize,
    },
    /// Data provided is not nul terminated.
    NotNulTerminated,
}

#[stable(feature = "frombyteswithnulerror_impls", since = "1.17.0")]
impl fmt::Display for FromBytesWithNulError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InteriorNul { position } => {
                write!(f, "data provided contains an interior nul byte at byte position {position}")
            }
            Self::NotNulTerminated => write!(f, "data provided is not nul terminated"),
        }
    }
}

#[stable(feature = "frombyteswithnulerror_impls", since = "1.17.0")]
impl Error for FromBytesWithNulError {}

/// An error indicating that no nul byte was present.
///
/// A slice used to create a [`CStr`] must contain a nul byte somewhere
/// within the slice.
///
/// This error is created by the [`CStr::from_bytes_until_nul`] method.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[stable(feature = "cstr_from_bytes_until_nul", since = "1.69.0")]
pub struct FromBytesUntilNulError(());

#[stable(feature = "cstr_from_bytes_until_nul", since = "1.69.0")]
impl fmt::Display for FromBytesUntilNulError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "data provided does not contain a nul")
    }
}

/// Shows the underlying bytes as a normal string, with invalid UTF-8
/// presented as hex escape sequences.
#[stable(feature = "cstr_debug", since = "1.3.0")]
impl fmt::Debug for CStr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(crate::byte_str::ByteStr::from_bytes(self.to_bytes()), f)
    }
}

#[stable(feature = "cstr_default", since = "1.10.0")]
#[rustc_const_unstable(feature = "const_default", issue = "143894")]
const impl Default for &CStr {
    #[inline]
    fn default() -> Self {
        unsafe { CStr::from_bytes_with_nul_unchecked(b"\0") }
    }
}

#[unstable(feature = "ub_checks", issue = "none")]
impl Invariant for &CStr {
    /**
     * Safety invariant of a valid CStr:
     * 1. An empty CStr should have a null byte.
     * 2. A valid CStr should end with a null-terminator and contains
     *    no intermediate null bytes.
     */
    fn is_safe(&self) -> bool {
        let bytes: &[c_char] = &self.inner;
        let len = bytes.len();

        !bytes.is_empty() && bytes[len - 1] == 0 && !bytes[..len - 1].contains(&0)
    }
}

// Helper function
#[cfg(kani)]
#[requires(!ptr.is_null())]
fn is_null_terminated(ptr: *const c_char) -> bool {
    let mut next = ptr;
    let mut found_null = false;
    while can_dereference(next) {
        if unsafe { *next == 0 } {
            found_null = true;
            break;
        }
        next = next.wrapping_add(1);
    }
    if (next.addr() - ptr.addr()) >= isize::MAX as usize {
        return false;
    }
    found_null
}

impl CStr {
    /// Wraps a raw C string with a safe C string wrapper.
    ///
    /// This function will wrap the provided `ptr` with a `CStr` wrapper, which
    /// allows inspection and interoperation of non-owned C strings. The total
    /// size of the terminated buffer must be smaller than [`isize::MAX`] **bytes**
    /// in memory (a restriction from [`slice::from_raw_parts`]).
    ///
    /// # Safety
    ///
    /// * The memory pointed to by `ptr` must contain a valid nul terminator at the
    ///   end of the string.
    ///
    /// * `ptr` must be [valid] for reads of bytes up to and including the nul terminator.
    ///   This means in particular:
    ///
    ///     * The entire memory range of this `CStr` must be contained within a single allocation!
    ///     * `ptr` must be non-null even for a zero-length cstr.
    ///
    /// * The memory referenced by the returned `CStr` must not be mutated for
    ///   the duration of lifetime `'a`.
    ///
    /// * The nul terminator must be within `isize::MAX` from `ptr`
    ///
    /// > **Note**: This operation is intended to be a 0-cost cast but it is
    /// > currently implemented with an up-front calculation of the length of
    /// > the string. This is not guaranteed to always be the case.
    ///
    /// # Caveat
    ///
    /// The lifetime for the returned slice is inferred from its usage. To prevent accidental misuse,
    /// it's suggested to tie the lifetime to whichever source lifetime is safe in the context,
    /// such as by providing a helper function taking the lifetime of a host value for the slice,
    /// or by explicit annotation.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::ffi::{c_char, CStr};
    ///
    /// fn my_string() -> *const c_char {
    ///     c"hello".as_ptr()
    /// }
    ///
    /// unsafe {
    ///     let slice = CStr::from_ptr(my_string());
    ///     assert_eq!(slice.to_str().unwrap(), "hello");
    /// }
    /// ```
    ///
    /// ```
    /// use std::ffi::{c_char, CStr};
    ///
    /// const HELLO_PTR: *const c_char = {
    ///     const BYTES: &[u8] = b"Hello, world!\0";
    ///     BYTES.as_ptr().cast()
    /// };
    /// const HELLO: &CStr = unsafe { CStr::from_ptr(HELLO_PTR) };
    ///
    /// assert_eq!(c"Hello, world!", HELLO);
    /// ```
    ///
    /// [valid]: core::ptr#safety
    #[inline] // inline is necessary for codegen to see strlen.
    #[must_use]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_cstr_from_ptr", since = "1.81.0")]
    #[requires(!ptr.is_null() && is_null_terminated(ptr))]
    #[ensures(|result: &&CStr| result.is_safe())]
    pub const unsafe fn from_ptr<'a>(ptr: *const c_char) -> &'a CStr
    //@ req thread_token(?t) &*& [?f]ptr[..?n] |-> ?bs &*& is_cstr(bs) == true &*& n <= isize::MAX;
    /*@
    ens thread_token(t) &*& [?g]cstr_bytes(result, bs) &*& ref_initialized(result) &*& ptr_len(result) == n &*& 0 < g &*&
        // What is left of the new slice of the bytes that the result was made from (the slice is never ended).
        std::slice::slice_alive::<u8>(?p, n, _) &*& [?h]p[..n] |-> bs &*& 0 < h &*& (p as pointer).address == (ptr as pointer).address;
    @*/
    //@ on_unwind_ens false;
    {
        // SAFETY: The caller has provided a pointer that points to a valid C
        // string with a NUL terminator less than `isize::MAX` from `ptr`.
        let len = unsafe { strlen(ptr) };
        //@ close num::niche_types::UsizeNoHighBitMinusOne_own(t, len);
        //@ is_cstr_nonempty(bs);
        //@ array_open_at(ptr, 0);
        //@ points_to_limits(ptr);
        //@ array_close_at(ptr, 0, n, bs);
        //@ assert ptr as usize != 0;
        //@ assert pointer_within_limits(ptr) == true;
        //@ assert pointer_within_limits(ptr + n) == true;
        //@ assert std::mem::align_of::<u8>() == 1;
        //@ div_rem_nonneg(ptr as usize, 1);
        //@ assert std::mem::size_of::<u8>() == 1;
        //@ assert slice_ptr_valid::<u8>(ptr, n) == true;
        //@ let p = precreate_slice_ref::<u8>(ptr, n);
        //@ cstr_init_bytes(p, ptr, n);
        //@ leak cstr_end_tokens(p, ptr, n, f/2);
        //@ leak slice_ref_initialized::<u8>(p, n);
        //@ leak [f/2]ptr[..n] |-> bs;

        // SAFETY: The caller has provided a valid pointer with length less than
        // `isize::MAX`, so `from_raw_parts` is safe. The content remains valid
        // and doesn't change for the lifetime of the returned `CStr`. This
        // means the call to `from_bytes_with_nul_unchecked` is correct.
        //
        // The cast from c_char to u8 is ok because a c_char is always one byte.
        unsafe {
            Self::from_bytes_with_nul_unchecked(slice::from_raw_parts(
                ptr.cast(),
                len.as_inner() + 1,
            ))
        }
    }

    /// Creates a C string wrapper from a byte slice with any number of nuls.
    ///
    /// This method will create a `CStr` from any byte slice that contains at
    /// least one nul byte. Unlike with [`CStr::from_bytes_with_nul`], the caller
    /// does not need to know where the nul byte is located.
    ///
    /// If the first byte is a nul character, this method will return an
    /// empty `CStr`. If multiple nul characters are present, the `CStr` will
    /// end at the first one.
    ///
    /// If the slice only has a single nul byte at the end, this method is
    /// equivalent to [`CStr::from_bytes_with_nul`].
    ///
    /// # Examples
    /// ```
    /// use std::ffi::CStr;
    ///
    /// let mut buffer = [0u8; 16];
    /// unsafe {
    ///     // Here we might call an unsafe C function that writes a string
    ///     // into the buffer.
    ///     let buf_ptr = buffer.as_mut_ptr();
    ///     buf_ptr.write_bytes(b'A', 8);
    /// }
    /// // Attempt to extract a C nul-terminated string from the buffer.
    /// let c_str = CStr::from_bytes_until_nul(&buffer[..]).unwrap();
    /// assert_eq!(c_str.to_str().unwrap(), "AAAAAAAA");
    /// ```
    ///
    #[stable(feature = "cstr_from_bytes_until_nul", since = "1.69.0")]
    #[rustc_const_stable(feature = "cstr_from_bytes_until_nul", since = "1.69.0")]
    // `Ok` iff `bytes` contains a nul: the result is the prefix up to and
    // including the FIRST nul, so it satisfies the safety invariant. `Err`
    // iff `bytes` contains no nul at all.
    #[ensures(|result: &Result<&CStr, FromBytesUntilNulError>| match result {
        Ok(c_str) => {
            let with_nul = c_str.to_bytes_with_nul();
            let n = with_nul.len();
            c_str.is_safe()
                && 1 <= n
                && n <= bytes.len()
                && with_nul == &bytes[..n]
                && !bytes[..n - 1].contains(&0)
        }
        Err(FromBytesUntilNulError(())) => !bytes.contains(&0),
    })]
    pub const fn from_bytes_until_nul(bytes: &[u8]) -> Result<&CStr, FromBytesUntilNulError> {
        let nul_pos = memchr::memchr(0, bytes);
        match nul_pos {
            Some(nul_pos) => {
                // FIXME(const-hack) replace with range index
                // SAFETY: nul_pos + 1 <= bytes.len()
                let subslice = unsafe { crate::slice::from_raw_parts(bytes.as_ptr(), nul_pos + 1) };
                // SAFETY: We know there is a nul byte at nul_pos, so this slice
                // (ending at the nul byte) is a well-formed C string.
                Ok(unsafe { CStr::from_bytes_with_nul_unchecked(subslice) })
            }
            None => Err(FromBytesUntilNulError(())),
        }
    }

    /// Creates a C string wrapper from a byte slice with exactly one nul
    /// terminator.
    ///
    /// This function will cast the provided `bytes` to a `CStr`
    /// wrapper after ensuring that the byte slice is nul-terminated
    /// and does not contain any interior nul bytes.
    ///
    /// If the nul byte may not be at the end,
    /// [`CStr::from_bytes_until_nul`] can be used instead.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::ffi::CStr;
    ///
    /// let cstr = CStr::from_bytes_with_nul(b"hello\0");
    /// assert_eq!(cstr, Ok(c"hello"));
    /// ```
    ///
    /// Creating a `CStr` without a trailing nul terminator is an error:
    ///
    /// ```
    /// use std::ffi::{CStr, FromBytesWithNulError};
    ///
    /// let cstr = CStr::from_bytes_with_nul(b"hello");
    /// assert_eq!(cstr, Err(FromBytesWithNulError::NotNulTerminated));
    /// ```
    ///
    /// Creating a `CStr` with an interior nul byte is an error:
    ///
    /// ```
    /// use std::ffi::{CStr, FromBytesWithNulError};
    ///
    /// let cstr = CStr::from_bytes_with_nul(b"he\0llo\0");
    /// assert_eq!(cstr, Err(FromBytesWithNulError::InteriorNul { position: 2 }));
    /// ```
    #[stable(feature = "cstr_from_bytes", since = "1.10.0")]
    #[rustc_const_stable(feature = "const_cstr_methods", since = "1.72.0")]
    // `Ok` iff the only nul in `bytes` is a single trailing one; the result
    // then satisfies the safety invariant and round-trips through
    // `to_bytes_with_nul`. Each `Err` variant is characterized by the
    // first-nul position: `InteriorNul` reports a misplaced first nul,
    // `NotNulTerminated` the absence of any nul.
    #[ensures(|result: &Result<&CStr, FromBytesWithNulError>| match result {
        Ok(c_str) => c_str.is_safe() && c_str.to_bytes_with_nul() == bytes,
        Err(FromBytesWithNulError::InteriorNul { position }) => {
            *position < bytes.len()
                && bytes[*position] == 0
                && !bytes[..*position].contains(&0)
                && *position + 1 != bytes.len()
        }
        Err(FromBytesWithNulError::NotNulTerminated) => !bytes.contains(&0),
    })]
    pub const fn from_bytes_with_nul(bytes: &[u8]) -> Result<&Self, FromBytesWithNulError> {
        let nul_pos = memchr::memchr(0, bytes);
        match nul_pos {
            Some(nul_pos) if nul_pos + 1 == bytes.len() => {
                // SAFETY: We know there is only one nul byte, at the end
                // of the byte slice.
                Ok(unsafe { Self::from_bytes_with_nul_unchecked(bytes) })
            }
            Some(position) => Err(FromBytesWithNulError::InteriorNul { position }),
            None => Err(FromBytesWithNulError::NotNulTerminated),
        }
    }

    /// Unsafely creates a C string wrapper from a byte slice.
    ///
    /// This function will cast the provided `bytes` to a `CStr` wrapper without
    /// performing any sanity checks.
    ///
    /// # Safety
    /// The provided slice **must** be nul-terminated and not contain any interior
    /// nul bytes.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::ffi::CStr;
    ///
    /// let bytes = b"Hello world!\0";
    ///
    /// let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(bytes) };
    /// assert_eq!(cstr.to_bytes_with_nul(), bytes);
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "cstr_from_bytes", since = "1.10.0")]
    #[rustc_const_stable(feature = "const_cstr_unchecked", since = "1.59.0")]
    #[rustc_allow_const_fn_unstable(const_eval_select)]
    // Preconditions: non-empty, nul-terminated, no interior nul (the `CStr`
    // safety invariant restated on the input — the caller's obligation).
    #[requires(!bytes.is_empty() && bytes[bytes.len() - 1] == 0 && !bytes[..bytes.len()-1].contains(&0))]
    // Postcondition: the resulting `CStr` upholds the safety invariant.
    #[ensures(|result: &&CStr| result.is_safe())]
    pub const unsafe fn from_bytes_with_nul_unchecked(bytes: &[u8]) -> &CStr
    //@ req [?f](bytes as *u8)[..bytes.len()] |-> ?bs &*& is_cstr(bs) == true &*& slice_ptr_valid::<u8>(bytes as *u8, bytes.len()) == true;
    //@ ens std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceRead(f/4, bs)) &*& [f/4](bytes as *u8)[..bytes.len()] |-> bs &*& [f/2]cstr_bytes(result, bs) &*& ref_initialized(result) &*& ptr_len(result) == bytes.len();
    //@ on_unwind_ens false;
    {
        // The new reference is set up before the macro (VeriFast refuses ghost code in the arguments of a macro). The pointer
        // is the same: the stand-in const_eval_select! binds a copy of `bytes`.
        //@ let x = bytes as *CStr;
        //@ let p = precreate_ref(x);
        //@ open_ref_init_perm_CStr(p);
        //@ open_ref_init_perm_slice(&(*p).inner);
        //@ cstr_init_bytes(cstr_bytes_ptr(p), cstr_bytes_ptr(x), bytes.len());
        //@ close_ref_initialized_slice(&(*p).inner);
        //@ close_ref_initialized_CStr(p, 1);
        //@ leak cstr_end_tokens(_, _, _, _);
        //@ assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((x as pointer).provenance));
        //@ assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((x as pointer).provenance));
        //@ close [f/2]cstr_bytes(p, bs);
        //@ is_cstr_nonempty(bs);
        //@ is_cstr_last(bs);
        //@ close [f/4]std::slice::elems_or_empty::<u8>(bytes as *u8, bytes.len(), bs);
        //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceRead(f/4, bs));
        const_eval_select!(
            @capture { bytes: &[u8] } -> &CStr:
            if const {
                // Saturating so that an empty slice panics in the assert with a good
                // message, not here due to underflow.
                let mut i = bytes.len().saturating_sub(1);
                assert!(!bytes.is_empty() && bytes[i] == 0, "input was not nul-terminated");

                // Ending nul byte exists, skip to the rest.
                while i != 0 {
                    i -= 1;
                    let byte = bytes[i];
                    assert!(byte != 0, "input contained interior nul");
                }

                // SAFETY: See runtime cast comment below.
                unsafe { &*(bytes as *const [u8] as *const CStr) }
            } else {
                // Chance at catching some UB at runtime with debug builds.
                debug_assert!(!bytes.is_empty() && bytes[bytes.len() - 1] == 0);

                // SAFETY: Casting to CStr is safe because its internal representation
                // is a [u8] too (safe only inside std).
                // Dereferencing the obtained pointer is safe because it comes from a
                // reference. Making a reference is then safe because its lifetime
                // is bound by the lifetime of the given `bytes`.
                unsafe { &*(bytes as *const [u8] as *const CStr) }
            }
        )
    }

    /// Returns the inner pointer to this C string.
    ///
    /// The returned pointer will be valid for as long as `self` is, and points
    /// to a contiguous region of memory terminated with a 0 byte to represent
    /// the end of the string.
    ///
    /// The type of the returned pointer is
    /// [`*const c_char`][crate::ffi::c_char], and whether it's
    /// an alias for `*const i8` or `*const u8` is platform-specific.
    ///
    /// **WARNING**
    ///
    /// The returned pointer is read-only; writing to it (including passing it
    /// to C code that writes to it) causes undefined behavior.
    ///
    /// It is your responsibility to make sure that the underlying memory is not
    /// freed too early. For example, the following code will cause undefined
    /// behavior when `ptr` is used inside the `unsafe` block:
    ///
    /// ```no_run
    /// # #![expect(dangling_pointers_from_temporaries)]
    /// use std::ffi::{CStr, CString};
    ///
    /// // 💀 The meaning of this entire program is undefined,
    /// // 💀 and nothing about its behavior is guaranteed,
    /// // 💀 not even that its behavior resembles the code as written,
    /// // 💀 just because it contains a single instance of undefined behavior!
    ///
    /// // 🚨 creates a dangling pointer to a temporary `CString`
    /// // 🚨 that is deallocated at the end of the statement
    /// let ptr = CString::new("Hi!".to_uppercase()).unwrap().as_ptr();
    ///
    /// // without undefined behavior, you would expect that `ptr` equals:
    /// dbg!(CStr::from_bytes_with_nul(b"HI!\0").unwrap());
    ///
    /// // 🙏 Possibly the program behaved as expected so far,
    /// // 🙏 and this just shows `ptr` is now garbage..., but
    /// // 💀 this violates `CStr::from_ptr`'s safety contract
    /// // 💀 leading to a dereference of a dangling pointer,
    /// // 💀 which is immediate undefined behavior.
    /// // 💀 *BOOM*, you're dead, your entire program has no meaning.
    /// dbg!(unsafe { CStr::from_ptr(ptr) });
    /// ```
    ///
    /// This happens because, the pointer returned by `as_ptr` does not carry any
    /// lifetime information, and the `CString` is deallocated immediately after
    /// the expression that it is part of has been evaluated.
    /// To fix the problem, bind the `CString` to a local variable:
    ///
    /// ```
    /// use std::ffi::{CStr, CString};
    ///
    /// let c_str = CString::new("Hi!".to_uppercase()).unwrap();
    /// let ptr = c_str.as_ptr();
    ///
    /// assert_eq!(unsafe { CStr::from_ptr(ptr) }, c"HI!");
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_str_as_ptr", since = "1.32.0")]
    #[lint::as_ptr]
    #[lint::never_returns_null_ptr]
    pub const fn as_ptr<'a>(&'a self) -> *const c_char
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    //@ ens thread_token(t) &*& [q]lifetime_token('a);
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
    {
        //@ let fp = cstr_open_share('a, t, self, q);
        //@ assert [fp](cstr_bytes_ptr(self))[..ptr_len(self)] |-> ?bs;
        //@ let p = precreate_slice_ref::<u8>(cstr_bytes_ptr(self), ptr_len(self));
        //@ cstr_init_bytes(p, cstr_bytes_ptr(self), ptr_len(self));
        let r = self.inner.as_ptr();
        //@ cstr_end_bytes(p, cstr_bytes_ptr(self), ptr_len(self));
        //@ cstr_close_share(self, fp);
        r
    }

    /// We could eventually expose this publicly, if we wanted.
    #[inline]
    #[must_use]
    const fn as_non_null_ptr(&self) -> NonNull<c_char> {
        // FIXME(const_trait_impl) replace with `NonNull::from`
        // SAFETY: a reference is never null
        unsafe { NonNull::new_unchecked(&self.inner as *const [c_char] as *mut [c_char]) }
            .as_non_null_ptr()
    }

    /// Returns the length of `self`. Like C's `strlen`, this does not include the nul terminator.
    ///
    /// > **Note**: This method is currently implemented as a constant-time
    /// > cast, but it is planned to alter its definition in the future to
    /// > perform the length calculation whenever this method is called.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(c"foo".count_bytes(), 3);
    /// assert_eq!(c"".count_bytes(), 0);
    /// ```
    #[inline]
    #[must_use]
    #[doc(alias("len", "strlen"))]
    #[stable(feature = "cstr_count_bytes", since = "1.79.0")]
    #[rustc_const_stable(feature = "const_cstr_from_ptr", since = "1.81.0")]
    // `strlen` semantics: the count excludes the nul terminator. Pinned to
    // both public byte views so it cannot silently drift from either.
    #[ensures(|result: &usize| *result == self.to_bytes().len())]
    #[ensures(|result: &usize| *result + 1 == self.to_bytes_with_nul().len())]
    pub const fn count_bytes<'a>(&'a self) -> usize
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& result == ptr_len(self) - 1;
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
    {
        //@ let fp = cstr_open_share('a, t, self, q);
        //@ assert [fp](cstr_bytes_ptr(self))[..ptr_len(self)] |-> ?bs;
        //@ is_cstr_nonempty(bs);
        // SAFETY: This length includes the nul-terminator, so it's at least one.
        let r = unsafe { self.inner.len().unchecked_sub(1) };
        //@ cstr_close_share(self, fp);
        r
    }

    /// Returns `true` if `self.to_bytes()` has a length of 0.
    ///
    /// # Examples
    ///
    /// ```
    /// assert!(!c"foo".is_empty());
    /// assert!(c"".is_empty());
    /// ```
    #[inline]
    #[stable(feature = "cstr_is_empty", since = "1.71.0")]
    #[rustc_const_stable(feature = "cstr_is_empty", since = "1.71.0")]
    // `true` iff the only byte is the nul terminator. Pinned to both public
    // byte views so it cannot silently drift from either.
    #[ensures(|result: &bool| *result == (self.to_bytes().len() == 0))]
    #[ensures(|result: &bool| *result == (self.to_bytes_with_nul().len() == 1))]
    pub const fn is_empty<'a>(&'a self) -> bool
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& result == (ptr_len(self) - 1 == 0);
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
    {
        //@ let fp = cstr_open_share('a, t, self, q);
        //@ assert [fp](cstr_bytes_ptr(self))[..ptr_len(self)] |-> ?bs;
        //@ is_cstr_nonempty(bs);
        //@ let p = precreate_slice_ref::<u8>(cstr_bytes_ptr(self), ptr_len(self));
        //@ cstr_init_bytes(p, cstr_bytes_ptr(self), ptr_len(self));
        //@ open [fp/2]array::<u8>(p, ptr_len(self), bs);
        //@ match bs { nil => {} cons(b, bs0) => { if b != 0 { is_cstr_nonempty(bs0); } } }
        // SAFETY: We know there is at least one byte; for empty strings it
        // is the NUL terminator.
        // FIXME(const-hack): use get_unchecked
        let r = unsafe { *self.inner.as_ptr() == 0 };
        //@ close [fp/2]array::<u8>(p, ptr_len(self), bs);
        //@ cstr_end_bytes(p, cstr_bytes_ptr(self), ptr_len(self));
        //@ cstr_close_share(self, fp);
        r
    }

    /// Converts this C string to a byte slice.
    ///
    /// The returned slice will **not** contain the trailing nul terminator that this C
    /// string has.
    ///
    /// > **Note**: This method is currently implemented as a constant-time
    /// > cast, but it is planned to alter its definition in the future to
    /// > perform the length calculation whenever this method is called.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(c"foo".to_bytes(), b"foo");
    /// ```
    #[inline]
    #[must_use = "this returns the result of the operation, \
                  without modifying the original"]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_cstr_methods", since = "1.72.0")]
    // The nul-free view: `to_bytes_with_nul` with its final (nul) byte
    // dropped — identical bytes, one shorter, and itself nul-free. Phrased
    // against `to_bytes_with_nul` (not `count_bytes`, which is specified in
    // terms of `to_bytes`) to keep the specification acyclic.
    #[ensures(|result: &&[u8]| result.len() + 1 == self.to_bytes_with_nul().len())]
    #[ensures(|result: &&[u8]| *result == &self.to_bytes_with_nul()[..result.len()])]
    #[ensures(|result: &&[u8]| !result.contains(&0))]
    pub const fn to_bytes(&self) -> &[u8] {
        let bytes = self.to_bytes_with_nul();
        // FIXME(const-hack) replace with range index
        // SAFETY: to_bytes_with_nul returns slice with length at least 1
        unsafe { slice::from_raw_parts(bytes.as_ptr(), bytes.len() - 1) }
    }

    /// Converts this C string to a byte slice containing the trailing 0 byte.
    ///
    /// This function is the equivalent of [`CStr::to_bytes`] except that it
    /// will retain the trailing nul terminator instead of chopping it off.
    ///
    /// > **Note**: This method is currently implemented as a 0-cost cast, but
    /// > it is planned to alter its definition in the future to perform the
    /// > length calculation whenever this method is called.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(c"foo".to_bytes_with_nul(), b"foo\0");
    /// ```
    #[inline]
    #[must_use = "this returns the result of the operation, \
                  without modifying the original"]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_cstr_methods", since = "1.72.0")]
    // The most primitive public byte view — both `to_bytes` and `count_bytes`
    // are defined on top of it — so the contract pins the safety invariant
    // directly on the returned bytes: non-empty, nul-terminated, no interior
    // nul.
    #[ensures(|result: &&[u8]| result.len() >= 1)]
    #[ensures(|result: &&[u8]| result[result.len() - 1] == 0)]
    #[ensures(|result: &&[u8]| !result[..result.len() - 1].contains(&0))]
    pub const fn to_bytes_with_nul<'a>(&'a self) -> &'a [u8]
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]CStr_share('a, t, self);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_](<[u8]>.share)('a, t, result) &*& result.len() == ptr_len(self) &*& 1 <= ptr_len(self);
    //@ on_unwind_ens false;
    {
        //@ let fp = cstr_open_share('a, t, self, q);
        //@ assert [fp](cstr_bytes_ptr(self))[..ptr_len(self)] |-> ?bs;
        //@ is_cstr_nonempty(bs);
        //@ cstr_close_share(self, fp);
        //@ let x = cstr_bytes_ptr(self);
        //@ let n = ptr_len(self);
        //@ open CStr_share('a, t, self);
        //@ cstr_bytes_forget('a, self);
        //@ bytes_any_share('a, t, x, bs);
        //@ let p = precreate_slice_ref::<u8>(x, n);
        //@ assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((x as pointer).provenance));
        //@ assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((x as pointer).provenance));
        //@ produce_type_interp::<u8>();
        /*@
        {
            produce_lem_ptr_chunk atomic_block(init_slice_ref_shared_pre('a, t, p, x, bs, q), init_slice_ref_shared_post('a, t, p, bs, q))() {
                open init_slice_ref_shared_pre('a, t, p, x, bs, q)();
                init_slice_ref_shared('a, t, p, x, bs);
                close init_slice_ref_shared_post('a, t, p, bs, q)();
            } {
                close init_slice_ref_shared_pre('a, t, p, x, bs, q)();
                perform_atomically();
                open init_slice_ref_shared_post('a, t, p, bs, q)();
            }
        }
        @*/
        //@ leak type_interp::<u8>();
        //@ let fr = open_frac_borrow('a, slice_ref_initialized_u8_(p, n), q);
        //@ open [fr]slice_ref_initialized_u8_(p, n)();
        // SAFETY: Transmuting a slice of `c_char`s to a slice of `u8`s
        // is safe on all supported targets.
        let bytes = unsafe { &*((&raw const self.inner) as *const [u8]) };
        //@ close [fr]slice_ref_initialized_u8_(p, n)();
        //@ close_frac_borrow(fr, slice_ref_initialized_u8_(p, n));
        //@ assert [?fs]array_share::<u8>('a, t, p, n);
        //@ close [fs]slice_share::<u8>()('a, t, bytes);
        //@ leak [fs]slice_share::<u8>()('a, t, bytes);
        //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceShared('a, t, q));

        // SAFETY: A valid `CStr` always contains at least its trailing nul byte.
        unsafe { crate::hint::assert_unchecked(!bytes.is_empty()) };

        //@ open std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), _);
        bytes
    }

    /// Iterates over the bytes in this C string.
    ///
    /// The returned iterator will **not** contain the trailing nul terminator
    /// that this C string has.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(cstr_bytes)]
    ///
    /// assert!(c"foo".bytes().eq(*b"foo"));
    /// ```
    #[inline]
    #[unstable(feature = "cstr_bytes", issue = "112115")]
    pub fn bytes(&self) -> Bytes<'_> {
        Bytes::new(self)
    }

    /// Yields a <code>&[str]</code> slice if the `CStr` contains valid UTF-8.
    ///
    /// If the contents of the `CStr` are valid UTF-8 data, this
    /// function will return the corresponding <code>&[str]</code> slice. Otherwise,
    /// it will return an error with details of where UTF-8 validation failed.
    ///
    /// [str]: prim@str "str"
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(c"foo".to_str(), Ok("foo"));
    /// ```
    #[stable(feature = "cstr_to_str", since = "1.4.0")]
    #[rustc_const_stable(feature = "const_cstr_methods", since = "1.72.0")]
    pub const fn to_str(&self) -> Result<&str, str::Utf8Error> {
        // N.B., when `CStr` is changed to perform the length check in `.to_bytes()`
        // instead of in `from_ptr()`, it may be worth considering if this should
        // be rewritten to do the UTF-8 check inline with the length calculation
        // instead of doing it afterwards.
        str::from_utf8(self.to_bytes())
    }

    /// Returns an object that implements [`Display`] for safely printing a [`CStr`] that may
    /// contain non-Unicode data.
    ///
    /// Behaves as if `self` were first lossily converted to a `str`, with invalid UTF-8 presented
    /// as the Unicode replacement character: �.
    ///
    /// [`Display`]: fmt::Display
    ///
    /// # Examples
    ///
    /// ```
    /// let cstr = c"Hello, world!";
    /// println!("{}", cstr.display());
    /// ```
    #[stable(feature = "cstr_display", since = "1.101.0")]
    #[must_use = "this does not display the `CStr`; \
                  it returns an object that can be displayed"]
    #[inline]
    pub fn display(&self) -> Display<'_> {
        Display { c_str: self }
    }

    /// Returns the same string as a string slice `&CStr`.
    ///
    /// This method is redundant when used directly on `&CStr`, but
    /// it helps dereferencing other string-like types to string slices,
    /// for example references to `Box<CStr>` or `Arc<CStr>`.
    #[inline]
    #[unstable(feature = "str_as_str", issue = "130366")]
    pub const fn as_c_str(&self) -> &CStr {
        self
    }
}

#[stable(feature = "c_string_eq_c_str", since = "1.90.0")]
impl PartialEq<&Self> for CStr {
    #[inline]
    fn eq(&self, other: &&Self) -> bool {
        *self == **other
    }

    #[inline]
    fn ne(&self, other: &&Self) -> bool {
        *self != **other
    }
}

// `.to_bytes()` representations are compared instead of the inner `[c_char]`s,
// because `c_char` is `i8` (not `u8`) on some platforms.
// That is why this is implemented manually and not derived.
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_cmp", issue = "143800")]
const impl PartialOrd for CStr {
    #[inline]
    fn partial_cmp(&self, other: &CStr) -> Option<Ordering> {
        self.to_bytes().partial_cmp(other.to_bytes())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_cmp", issue = "143800")]
const impl Ord for CStr {
    #[inline]
    fn cmp(&self, other: &CStr) -> Ordering {
        self.to_bytes().cmp(other.to_bytes())
    }
}

#[stable(feature = "cstr_range_from", since = "1.47.0")]
impl ops::Index<ops::RangeFrom<usize>> for CStr {
    type Output = CStr;

    #[inline]
    fn index(&self, index: ops::RangeFrom<usize>) -> &CStr {
        let bytes = self.to_bytes_with_nul();
        // we need to manually check the starting index to account for the null
        // byte, since otherwise we could get an empty string that doesn't end
        // in a null.
        if index.start < bytes.len() {
            // SAFETY: Non-empty tail of a valid `CStr` is still a valid `CStr`.
            unsafe { CStr::from_bytes_with_nul_unchecked(&bytes[index.start..]) }
        } else {
            panic!(
                "index out of bounds: the len is {} but the index is {}",
                bytes.len(),
                index.start
            );
        }
    }
}

#[stable(feature = "new_range_from_api", since = "1.96.0")]
impl ops::Index<range::RangeFrom<usize>> for CStr {
    type Output = CStr;

    #[inline]
    fn index(&self, index: range::RangeFrom<usize>) -> &CStr {
        ops::Index::index(self, ops::RangeFrom::from(index))
    }
}

#[stable(feature = "cstring_asref", since = "1.7.0")]
#[rustc_const_unstable(feature = "const_convert", issue = "143773")]
const impl AsRef<CStr> for CStr {
    #[inline]
    fn as_ref(&self) -> &CStr {
        self
    }
}

/// Calculate the length of a nul-terminated string. Defers to C's `strlen` when possible.
///
/// # Safety
///
/// The pointer must point to a valid buffer that contains a NUL terminator. The NUL must be
/// located within `isize::MAX` from `ptr`.
#[inline]
#[unstable(feature = "cstr_internals", issue = "none")]
#[rustc_allow_const_fn_unstable(const_eval_select)]
#[requires(is_null_terminated(ptr))]
// `result` is the offset of the *first* nul: a legal offset (`< isize::MAX`,
// here carried by the return type) pointing at a nul, with no interior nul at
// any earlier offset. The first-nul clause is what `from_ptr` relies on to
// establish the `CStr` safety invariant.
#[ensures(|&result| {
    let len = result.as_inner();
    len < isize::MAX as usize
        && unsafe { *ptr.add(len) } == 0
        && !(0..len).any(|i| unsafe { *ptr.add(i) } == 0)
})]
const unsafe fn strlen(ptr: *const c_char) -> UsizeNoHighBitMinusOne
//@ req [?f]ptr[..?n] |-> ?bs &*& is_cstr(bs) == true &*& n <= isize::MAX;
//@ ens [f]ptr[..n] |-> bs &*& result.0 == n - 1;
//@ on_unwind_ens false;
{
    let s: *const c_char = ptr;
    {
            let mut len = 0;
            //@ is_cstr_nonempty(bs);
            //@ array_open_at(ptr, 0);
            //@ assert num::niche_types::UsizeNoHighBitMinusOne_0_(?ra, _);

            // SAFETY: Outer caller has provided a pointer to a valid C string.
            while unsafe { *s.add(len) } != 0 {
                //@ inv num::niche_types::UsizeNoHighBitMinusOne_0_(ra, _) &*& [f]ptr[..len] |-> take(len, bs) &*& [f](*(ptr + len) |-> nth(len, bs)) &*& [f](ptr + len + 1)[..n - len - 1] |-> drop(len + 1, bs) &*& 0 <= len &*& len < n &*& nth(len, bs) != 0 &*& no_nul(take(len, bs)) == true;
                //@ no_nul_take_step(bs, len);
                //@ array_close_at(ptr, len, n, bs);
                //@ cstr_no_nul_prefix(bs, len + 1);
                len += 1;
                //@ array_open_at(ptr, len);
            }
            //@ array_close_at(ptr, len, n, bs);
            //@ cstr_first_nul(bs, len);

            UsizeNoHighBitMinusOne::new(len).unwrap()
    }
}

/// An iterator over the bytes of a [`CStr`], without the nul terminator.
///
/// This struct is created by the [`bytes`] method on [`CStr`].
/// See its documentation for more.
///
/// [`bytes`]: CStr::bytes
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[unstable(feature = "cstr_bytes", issue = "112115")]
#[derive(Clone, Debug)]
pub struct Bytes<'a> {
    // since we know the string is nul-terminated, we only need one pointer
    ptr: NonNull<u8>,
    phantom: PhantomData<&'a [c_char]>,
}

#[unstable(feature = "cstr_bytes", issue = "112115")]
unsafe impl Send for Bytes<'_> {}

#[unstable(feature = "cstr_bytes", issue = "112115")]
unsafe impl Sync for Bytes<'_> {}

impl<'a> Bytes<'a> {
    #[inline]
    fn new(s: &'a CStr) -> Self {
        Self { ptr: s.as_non_null_ptr().cast(), phantom: PhantomData }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        // SAFETY: We uphold that the pointer is always valid to dereference
        // by starting with a valid C string and then never incrementing beyond
        // the nul terminator.
        unsafe { self.ptr.read() == 0 }
    }
}

#[unstable(feature = "cstr_bytes", issue = "112115")]
impl Iterator for Bytes<'_> {
    type Item = u8;

    #[inline]
    fn next(&mut self) -> Option<u8> {
        // SAFETY: We only choose a pointer from a valid C string, which must
        // be non-null and contain at least one value. Since we always stop at
        // the nul terminator, which is guaranteed to exist, we can assume that
        // the pointer is non-null and valid. This lets us safely dereference
        // it and assume that adding 1 will create a new, non-null, valid
        // pointer.
        unsafe {
            let ret = self.ptr.read();
            if ret == 0 {
                None
            } else {
                self.ptr = self.ptr.add(1);
                Some(ret)
            }
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        if self.is_empty() { (0, Some(0)) } else { (1, None) }
    }

    #[inline]
    fn count(self) -> usize {
        // SAFETY: We always hold a valid pointer to a C string
        unsafe { strlen(self.ptr.as_ptr().cast()) }.as_inner()
    }
}

#[unstable(feature = "cstr_bytes", issue = "112115")]
impl FusedIterator for Bytes<'_> {}

/// Helper struct for safely printing a [`CStr`] with [`format!`] and `{}`.
///
/// A [`CStr`] might contain non-Unicode data. This `struct` implements the
/// [`Display`] trait in a way that mitigates that. It is created by the
/// [`display`](CStr::display) method on [`CStr`]. This may perform lossy
/// conversion, depending on the platform. If you would like an implementation
/// which escapes the [`CStr`] please use [`Debug`] instead.
///
/// # Examples
///
/// ```
/// let s = c"Hello, world!";
/// println!("{}", s.display());
/// ```
///
/// [`Display`]: fmt::Display
/// [`format!`]: ../../../std/macro.format.html
#[stable(feature = "cstr_display", since = "1.101.0")]
pub struct Display<'a> {
    c_str: &'a CStr,
}

#[stable(feature = "cstr_display", since = "1.101.0")]
impl fmt::Debug for Display<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.c_str, f)
    }
}

#[stable(feature = "cstr_display", since = "1.101.0")]
impl fmt::Display for Display<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(crate::byte_str::ByteStr::from_bytes(self.c_str.to_bytes()), f)
    }
}

/*@

lem is_cstr_nonempty(bs: list<u8>)
    req is_cstr(bs) == true;
    ens length(bs) >= 1;
{
    match bs { nil => {} cons(b, bs0) => {} }
}

// The invariant in the form of the `Invariant` impl: the last byte is a nul, and there is none before it.
lem is_cstr_last(bs: list<u8>)
    req is_cstr(bs) == true;
    ens length(bs) >= 1 &*& nth(length(bs) - 1, bs) == 0 &*& no_nul(take(length(bs) - 1, bs)) == true;
{
    match bs {
        nil => {}
        cons(b, bs0) => {
            if b == 0 {
            } else {
                is_cstr_last(bs0);
            }
        }
    }
}

// Sets up a new shared slice of the first n of the bytes at x, which is never ended.
lem bytes_slice_ref(x: *u8, n: i32) -> *u8
    req [_]x[..?m] |-> ?bs &*& 0 <= n &*& n <= m;
    ens [_]x[..m] |-> bs &*& slice_ref_precreated_token::<u8>(x, n, result) &*&
        [_]slice_ref_initialized::<u8>(result, n) &*& [_]result[..n] |-> take(n, bs) &*&
        (result as pointer).address == (x as pointer).address;
{
    assert [?f]x[..m] |-> bs;
    array_split(x, n);
    let p = precreate_slice_ref::<u8>(x, n);
    init_slice_ref_readonly(p, x, n);
    array_join(x);
    leak [f/2]x[..m] |-> bs;
    leak slice_readonly_end_tokens(p, x, n, f/2);
    leak slice_ref_initialized::<u8>(p, n);
    leak [f/2]p[..n] |-> take(n, bs);
    leak [f/2](x + n)[..m - n] |-> drop(n, bs);
    return p;
}

// The bytes of a CStr, as dummy fractions.
lem cstr_open_bytes(l: *CStr)
    req [_]cstr_bytes(l, ?bs);
    ens [_]cstr_bytes(l, bs) &*& [_](cstr_bytes_ptr(l))[..ptr_len(l)] |-> bs &*& is_cstr(bs) == true &*& length(bs) == ptr_len(l) &*&
        slice_ptr_valid::<u8>(cstr_bytes_ptr(l), ptr_len(l)) == true;
{
    open [?f]cstr_bytes(l, bs);
    close [f/2]cstr_bytes(l, bs);
    leak [f/2]cstr_bytes(l, bs);
    leak [f/2](cstr_bytes_ptr(l))[..ptr_len(l)] |-> bs;
}

// The ownership of CStr, from its bytes (needs VeriFast's model of a struct whose last field is a slice; see README.md).

// A CStr value is owned when its bytes satisfy the invariant. (The full borrow content of a CStr place is now the array of its bytes,
// with this own of the slice of them; see gen_adt_full_borrow_content.)
pred <CStr>.own(t, v) = is_cstr(slice_elems(v.inner)) == true;

// The bytes of a CStr at l, as a precise predicate, for borrows.
pred_ctor cstr_bytes_(l: *CStr)(;) =
    slice_ptr_valid::<u8>(cstr_bytes_ptr(l), ptr_len(l)) == true &*& (cstr_bytes_ptr(l))[..ptr_len(l)] |-> ?bs &*& is_cstr(bs) == true;

// Sharing a CStr is sharing its bytes, for k.
pred <CStr>.share(k, t, l) = [_]frac_borrow(k, cstr_bytes_(l));

lem CStr_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *CStr)
    req lifetime_inclusion(k1, k) == true &*& [_]CStr_share(k, t, l);
    ens [_]CStr_share(k1, t, l);
{
    open CStr_share(k, t, l);
    frac_borrow_mono(k, k1, cstr_bytes_(l));
    close CStr_share(k1, t, l);
    leak CStr_share(k1, t, l);
}

lem CStr_share_full(k: lifetime_t, t: thread_id_t, l: *CStr)
    req atomic_mask(MaskTop) &*& full_borrow(k, CStr_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]CStr_share(k, t, l) &*& [q]lifetime_token(k);
{
    produce_lem_ptr_chunk implies(CStr_full_borrow_content(t, l), cstr_bytes_(l))() {
        open CStr_full_borrow_content(t, l)();
        open CStr_own(t, _);
        close cstr_bytes_(l)();
    } {
        produce_lem_ptr_chunk implies(cstr_bytes_(l), CStr_full_borrow_content(t, l))() {
            open cstr_bytes_(l)();
            assert (cstr_bytes_ptr(l))[..ptr_len(l)] |-> ?bs;
            close CStr_own(t, CStr { inner: slice_of_elems(bs) });
            close CStr_full_borrow_content(t, l)();
        } {
            full_borrow_implies(k, CStr_full_borrow_content(t, l), cstr_bytes_(l));
        }
    }
    full_borrow_into_frac_m(k, cstr_bytes_(l));
    close CStr_share(k, t, l);
    leak CStr_share(k, t, l);
}

// What is needed to end a new shared slice p of the bytes at x (with the address limits of x for n = 0).
pred cstr_end_tokens(p: *u8, x: *u8, n: i32, f: real) =
    if n <= 0 { pointer_within_limits(x) == true } else { ref_readonly_end_token::<u8>(p, x, f) &*& cstr_end_tokens(p + 1, x + 1, n - 1, f) };

lem cstr_init_bytes(p: *u8, x: *u8, n: i32)
    req slice_ref_init_perm::<u8>(p, x, n) &*& [?f]x[..n] |-> ?bs &*& (p as pointer).address == (x as pointer).address;
    ens cstr_end_tokens(p, x, n, f/2) &*& [f/2]x[..n] |-> bs &*& [f/2]p[..n] |-> bs &*& slice_ref_initialized::<u8>(p, n);
{
    open slice_ref_init_perm::<u8>(p, x, n);
    open array::<u8>(x, n, bs);
    if n <= 0 {
        assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((x as pointer).provenance));
        assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((x as pointer).provenance));
        close [f/2]array::<u8>(x, n, bs);
        close [f/2]array::<u8>(x, n, bs);
        close [f/2]array::<u8>(p, n, bs);
        close slice_ref_initialized::<u8>(p, n);
        close cstr_end_tokens(p, x, n, f/2);
    } else {
        init_ref_readonly(p, 1/2);
        cstr_init_bytes(p + 1, x + 1, n - 1);
        points_to_limits(p);
        close [f/2]array::<u8>(x, n, bs);
        close [f/2]array::<u8>(p, n, bs);
        close slice_ref_initialized::<u8>(p, n);
        close cstr_end_tokens(p, x, n, f/2);
    }
}

lem cstr_end_bytes(p: *u8, x: *u8, n: i32)
    req cstr_end_tokens(p, x, n, ?f) &*& [f]p[..n] |-> ?bs &*& slice_ref_initialized::<u8>(p, n);
    ens [f]x[..n] |-> bs;
{
    open cstr_end_tokens(p, x, n, f);
    open slice_ref_initialized::<u8>(p, n);
    open array::<u8>(p, n, bs);
    if n <= 0 {
        close [f]array::<u8>(x, n, bs);
    } else {
        end_ref_readonly::<u8>(p);
        cstr_end_bytes(p + 1, x + 1, n - 1);
        points_to_limits(x);
        close [f]array::<u8>(x, n, bs);
    }
}

lem init_ref_CStr(p: *CStr)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]CStr_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]CStr_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open CStr_share(k, t, x);
    ref_init_perm_inv::<CStr>();
    open_frac_borrow_for_init_ref_lemma(cstr_bytes_(x), q);
    open [?fr]cstr_bytes_(x)();
    let n = ptr_len(x);
    assert [fr](cstr_bytes_ptr(x))[..n] |-> ?bs;
    open_ref_init_perm_CStr(p);
    open_ref_init_perm_slice(&(*p).inner);
    cstr_init_bytes(cstr_bytes_ptr(p), cstr_bytes_ptr(x), n);
    close_ref_initialized_slice(&(*p).inner);
    close_ref_initialized_CStr(p, 1);
    assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((x as pointer).provenance));
    assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((x as pointer).provenance));
    close [fr/2]cstr_bytes_(p)();
    {
        pred Ctx() = cstr_end_tokens(cstr_bytes_ptr(p), cstr_bytes_ptr(x), n, fr/2) &*& [fr/2](cstr_bytes_ptr(x))[..n] |-> bs &*&
            ptr_len(p) == n &*& slice_ptr_valid::<u8>(cstr_bytes_ptr(x), n) == true &*& is_cstr(bs) == true;
        produce_lem_ptr_chunk close_frac_borrow_for_init_ref_lemma_premise<CStr>(Ctx, fr, cstr_bytes_(p), p, cstr_bytes_(x))() {
            open Ctx();
            open [fr/2]cstr_bytes_(p)();
            open_ref_initialized_CStr(p);
            open_ref_initialized_slice(&(*p).inner);
            cstr_end_bytes(cstr_bytes_ptr(p), cstr_bytes_ptr(x), n);
            close [fr]cstr_bytes_(x)();
        } {
            close Ctx();
            close_frac_borrow_for_init_ref_lemma::<CStr>();
        }
    }
    close CStr_share(k, t, p);
    leak CStr_share(k, t, p);
}

// Opens the share of a CStr for a while: the bytes, with their invariant, and what is needed to close it again.
lem cstr_open_share(k: lifetime_t, t: thread_id_t, l: *CStr, q: real) -> real
    nonghost_callers_only
    req [_]CStr_share(k, t, l) &*& [q]lifetime_token(k);
    ens [result](cstr_bytes_ptr(l))[..ptr_len(l)] |-> ?bs &*& is_cstr(bs) == true &*& length(bs) == ptr_len(l) &*&
        slice_ptr_valid::<u8>(cstr_bytes_ptr(l), ptr_len(l)) == true &*& close_frac_borrow_token(result, cstr_bytes_(l), q, k);
{
    open CStr_share(k, t, l);
    let fp = open_frac_borrow(k, cstr_bytes_(l), q);
    open [fp]cstr_bytes_(l)();
    return fp;
}

lem cstr_close_share(l: *CStr, fp: real)
    nonghost_callers_only
    req [fp](cstr_bytes_ptr(l))[..ptr_len(l)] |-> ?bs &*& is_cstr(bs) == true &*& slice_ptr_valid::<u8>(cstr_bytes_ptr(l), ptr_len(l)) == true &*&
        close_frac_borrow_token(fp, cstr_bytes_(l), ?q, ?k);
    ens [q]lifetime_token(k);
{
    close [fp]cstr_bytes_(l)();
    close_frac_borrow(fp, cstr_bytes_(l));
}

// ---- The bytes of a CStr, shared one by one ----
// A `&'a [u8]` is a share of each byte with any value (`<[u8]>.share`); a `&'a CStr` is a share of the bytes with the invariant.
// Both ways are proved here from the lifetime logic, with no new rule (see README.md, "Sharing the bytes one by one").

// Bytes with any values, as a precise predicate, for borrows.
pred_ctor bytes_any_(p: *u8, n: i32)(;) = p[..n] |-> ?_;

// From the CStr to its bytes with any values. frac_borrow_implies needs a bi-implication, and there is one: the bytes with the
// invariant are half of them with the invariant and half with any values; back, the two halves are fractions of the same bytes,
// so they have the same values (fractions of a points-to agree), and the invariant holds of all of them.
lem cstr_bytes_forget(k: lifetime_t, l: *CStr)
    req [_]frac_borrow(k, cstr_bytes_(l));
    ens [_]frac_borrow(k, bytes_any_(cstr_bytes_ptr(l), ptr_len(l)));
{
    let x = cstr_bytes_ptr(l);
    let n = ptr_len(l);
    let H = sep_(scaledp(1/2, cstr_bytes_(l)), scaledp(1/2, bytes_any_(x, n)));
    produce_lem_ptr_chunk implies_frac(cstr_bytes_(l), H)() {
        open [?f]cstr_bytes_(l)();
        close [f/2]cstr_bytes_(l)();
        close [f]scaledp(1/2, cstr_bytes_(l))();
        close [f/2]bytes_any_(x, n)();
        close [f]scaledp(1/2, bytes_any_(x, n))();
        close [f]sep_(scaledp(1/2, cstr_bytes_(l)), scaledp(1/2, bytes_any_(x, n)))();
    } {
        produce_lem_ptr_chunk implies_frac(H, cstr_bytes_(l))() {
            open [?f]sep_(scaledp(1/2, cstr_bytes_(l)), scaledp(1/2, bytes_any_(x, n)))();
            open [f]scaledp(1/2, cstr_bytes_(l))();
            open [f/2]cstr_bytes_(l)();
            open [f]scaledp(1/2, bytes_any_(x, n))();
            open [f/2]bytes_any_(x, n)();
            close [f]cstr_bytes_(l)();
        } {
            frac_borrow_implies(k, cstr_bytes_(l), H);
        }
    }
    frac_borrow_split(k, scaledp(1/2, cstr_bytes_(l)), scaledp(1/2, bytes_any_(x, n)));
    frac_borrow_implies_scaled(k, 1/2, bytes_any_(x, n));
}

// Bytes with any values, byte by byte: each byte's share. (vs is any list of the length; recursion on it ends.)
lem bytes_any_share(k: lifetime_t, t: thread_id_t, p: *u8, vs: list<u8>)
    req [_]frac_borrow(k, bytes_any_(p, length(vs)));
    ens [_]array_share::<u8>(k, t, p, length(vs));
{
    match vs {
      nil => {
        close array_share::<u8>(k, t, p, 0);
        leak array_share::<u8>(k, t, p, 0);
      }
      cons(v, vs0) => {
        let n = length(vs);
        let H = sep_(u8_full_borrow_content(t, p), bytes_any_(p + 1, n - 1));
        produce_lem_ptr_chunk implies_frac(bytes_any_(p, n), H)() {
            open [?f]bytes_any_(p, n)();
            open [f]array::<u8>(p, n, _);
            close [f]u8_full_borrow_content(t, p)();
            close [f]bytes_any_(p + 1, n - 1)();
            close [f]sep_(u8_full_borrow_content(t, p), bytes_any_(p + 1, n - 1))();
        } {
            produce_lem_ptr_chunk implies_frac(H, bytes_any_(p, n))() {
                open [?f]sep_(u8_full_borrow_content(t, p), bytes_any_(p + 1, n - 1))();
                open [f]u8_full_borrow_content(t, p)();
                open [f]bytes_any_(p + 1, n - 1)();
                points_to_limits(p);
                close [f]array::<u8>(p, n, _);
                close [f]bytes_any_(p, n)();
            } {
                frac_borrow_implies(k, bytes_any_(p, n), H);
            }
        }
        frac_borrow_split(k, u8_full_borrow_content(t, p), bytes_any_(p + 1, n - 1));
        close u8_share(k, t, p);
        leak u8_share(k, t, p);
        bytes_any_share(k, t, p + 1, vs0);
        close array_share::<u8>(k, t, p, n);
        leak array_share::<u8>(k, t, p, n);
      }
    }
}

// The other way: the shares of n >= 1 bytes, together, are a fractured borrow of the bytes with any values.
lem array_share_bytes_any(k: lifetime_t, t: thread_id_t, p: *u8, vs: list<u8>)
    req [_]array_share::<u8>(k, t, p, length(vs)) &*& 1 <= length(vs);
    ens [_]frac_borrow(k, bytes_any_(p, length(vs)));
{
    match vs {
      nil => {}
      cons(v, vs0) => {
        let n = length(vs);
        open array_share::<u8>(k, t, p, n);
        open u8_share(k, t, p);
        if n == 1 {
            produce_lem_ptr_chunk implies_frac(u8_full_borrow_content(t, p), bytes_any_(p, 1))() {
                open [?f]u8_full_borrow_content(t, p)();
                points_to_limits(p);
                close [f]array::<u8>(p + 1, 0, nil);
                close [f]array::<u8>(p, 1, _);
                close [f]bytes_any_(p, 1)();
            } {
                produce_lem_ptr_chunk implies_frac(bytes_any_(p, 1), u8_full_borrow_content(t, p))() {
                    open [?f]bytes_any_(p, 1)();
                    open [f]array::<u8>(p, 1, _);
                    open [f]array::<u8>(p + 1, 0, _);
                    close [f]u8_full_borrow_content(t, p)();
                } {
                    frac_borrow_implies(k, u8_full_borrow_content(t, p), bytes_any_(p, 1));
                }
            }
        } else {
            array_share_bytes_any(k, t, p + 1, vs0);
            frac_borrow_sep(k, u8_full_borrow_content(t, p), bytes_any_(p + 1, n - 1));
            let H = sep_(u8_full_borrow_content(t, p), bytes_any_(p + 1, n - 1));
            produce_lem_ptr_chunk implies_frac(H, bytes_any_(p, n))() {
                open [?f]sep_(u8_full_borrow_content(t, p), bytes_any_(p + 1, n - 1))();
                open [f]u8_full_borrow_content(t, p)();
                open [f]bytes_any_(p + 1, n - 1)();
                points_to_limits(p);
                close [f]array::<u8>(p, n, _);
                close [f]bytes_any_(p, n)();
            } {
                produce_lem_ptr_chunk implies_frac(bytes_any_(p, n), H)() {
                    open [?f]bytes_any_(p, n)();
                    open [f]array::<u8>(p, n, _);
                    close [f]u8_full_borrow_content(t, p)();
                    close [f]bytes_any_(p + 1, n - 1)();
                    close [f]sep_(u8_full_borrow_content(t, p), bytes_any_(p + 1, n - 1))();
                } {
                    frac_borrow_implies(k, H, bytes_any_(p, n));
                }
            }
        }
      }
    }
}


// The shares of the first m of n bytes.
lem array_share_take(k: lifetime_t, t: thread_id_t, p: *u8, vs: list<u8>, m: i32)
    req [_]array_share::<u8>(k, t, p, length(vs)) &*& 0 <= m &*& m <= length(vs);
    ens [_]array_share::<u8>(k, t, p, m);
{
    match vs {
      nil => {}
      cons(v, vs0) => {
        if m > 0 {
            open array_share::<u8>(k, t, p, length(vs));
            array_share_take(k, t, p + 1, vs0, m - 1);
            close array_share::<u8>(k, t, p, m);
            leak array_share::<u8>(k, t, p, m);
        } else {
            close array_share::<u8>(k, t, p, 0);
            leak array_share::<u8>(k, t, p, 0);
        }
      }
    }
}

// Some list of the length of n shared bytes (for the recursions above).
lem array_share_list(k: lifetime_t, t: thread_id_t, p: *u8, n: i32) -> list<u8>
    req [_]array_share::<u8>(k, t, p, n);
    ens [_]array_share::<u8>(k, t, p, n) &*& length(result) == n;
{
    open array_share::<u8>(k, t, p, n);
    if n == 0 {
        return nil;
    } else {
        let r = array_share_list(k, t, p + 1, n - 1);
        return cons(0, r);
    }
}
pred_ctor slice_ref_initialized_u8_(p: *u8, n: i32)(;) = slice_ref_initialized::<u8>(p, n);

// A new shared slice p of n >= 1 shared bytes at x (a reborrow, byte by byte, with init_ref_share): its bytes are shared too, and
// it is set up for the lifetime.
lem init_slice_ref_shared(k: lifetime_t, t: thread_id_t, p: *u8, x: *u8, vs: list<u8>)
    req atomic_mask(MaskTop) &*& type_interp::<u8>() &*& slice_ref_init_perm::<u8>(p, x, length(vs)) &*&
        [_]array_share::<u8>(k, t, x, length(vs)) &*& [?q]lifetime_token(k) &*& 1 <= length(vs);
    ens atomic_mask(MaskTop) &*& type_interp::<u8>() &*& [q]lifetime_token(k) &*&
        [_]array_share::<u8>(k, t, p, length(vs)) &*& [_]frac_borrow(k, slice_ref_initialized_u8_(p, length(vs)));
{
    match vs {
      nil => {}
      cons(v, vs0) => {
        let n = length(vs);
        open slice_ref_init_perm::<u8>(p, x, n);
        open array_share::<u8>(k, t, x, n);
        init_ref_share_m::<u8>(k, t, p);
        if n == 1 {
            open slice_ref_init_perm::<u8>(p + 1, x + 1, 0);
            close array_share::<u8>(k, t, p + 1, 0);
            leak array_share::<u8>(k, t, p + 1, 0);
            produce_lem_ptr_chunk implies_frac(ref_initialized_::<u8>(p), slice_ref_initialized_u8_(p, 1))() {
                open [?f]ref_initialized_::<u8>(p)();
                close [f]slice_ref_initialized::<u8>(p + 1, 0);
                close [f]slice_ref_initialized::<u8>(p, 1);
                close [f]slice_ref_initialized_u8_(p, 1)();
            } {
                produce_lem_ptr_chunk implies_frac(slice_ref_initialized_u8_(p, 1), ref_initialized_::<u8>(p))() {
                    open [?f]slice_ref_initialized_u8_(p, 1)();
                    open [f]slice_ref_initialized::<u8>(p, 1);
                    open [f]slice_ref_initialized::<u8>(p + 1, 0);
                    close [f]ref_initialized_::<u8>(p)();
                } {
                    frac_borrow_implies(k, ref_initialized_::<u8>(p), slice_ref_initialized_u8_(p, 1));
                }
            }
        } else {
            init_slice_ref_shared(k, t, p + 1, x + 1, vs0);
            frac_borrow_sep(k, ref_initialized_::<u8>(p), slice_ref_initialized_u8_(p + 1, n - 1));
            let H = sep_(ref_initialized_::<u8>(p), slice_ref_initialized_u8_(p + 1, n - 1));
            produce_lem_ptr_chunk implies_frac(H, slice_ref_initialized_u8_(p, n))() {
                open [?f]sep_(ref_initialized_::<u8>(p), slice_ref_initialized_u8_(p + 1, n - 1))();
                open [f]ref_initialized_::<u8>(p)();
                open [f]slice_ref_initialized_u8_(p + 1, n - 1)();
                close [f]slice_ref_initialized::<u8>(p, n);
                close [f]slice_ref_initialized_u8_(p, n)();
            } {
                produce_lem_ptr_chunk implies_frac(slice_ref_initialized_u8_(p, n), H)() {
                    open [?f]slice_ref_initialized_u8_(p, n)();
                    open [f]slice_ref_initialized::<u8>(p, n);
                    close [f]ref_initialized_::<u8>(p)();
                    close [f]slice_ref_initialized_u8_(p + 1, n - 1)();
                    close [f]sep_(ref_initialized_::<u8>(p), slice_ref_initialized_u8_(p + 1, n - 1))();
                } {
                    frac_borrow_implies(k, H, slice_ref_initialized_u8_(p, n));
                }
            }
        }
        close array_share::<u8>(k, t, p, n);
        leak array_share::<u8>(k, t, p, n);
      }
    }
}

pred_ctor init_slice_ref_shared_pre(k: lifetime_t, t: thread_id_t, p: *u8, x: *u8, vs: list<u8>, q: real)() =
    type_interp::<u8>() &*& slice_ref_init_perm::<u8>(p, x, length(vs)) &*&
    [_]array_share::<u8>(k, t, x, length(vs)) &*& [q]lifetime_token(k) &*& 1 <= length(vs);
pred_ctor init_slice_ref_shared_post(k: lifetime_t, t: thread_id_t, p: *u8, vs: list<u8>, q: real)() =
    type_interp::<u8>() &*& [q]lifetime_token(k) &*&
    [_]array_share::<u8>(k, t, p, length(vs)) &*& [_]frac_borrow(k, slice_ref_initialized_u8_(p, length(vs)));

@*/

// SCAFFOLDING for the proof: copies of the bodies of to_bytes_with_nul and to_bytes, as unsafe methods with a contract on the bytes.
// The safe methods themselves are not checked against their types: their result, a `&[u8]`, has to be shared per byte with any
// value, and the share of a CStr fixes the values (see README.md, "Not done"). The bodies are the library's, except that to_bytes
// calls the copy of to_bytes_with_nul (verify.sh checks this).
impl CStr {
    // The `if const` branch of from_bytes_with_nul_unchecked, which the stand-in const_eval_select! leaves out. The body is that
    // branch's (verify.sh checks this); the contract is that of from_bytes_with_nul_unchecked.
    const unsafe fn from_bytes_with_nul_unchecked_compiletime__VeriFast_copy(bytes: &[u8]) -> &CStr
    //@ req [?f](bytes as *u8)[..bytes.len()] |-> ?bs &*& is_cstr(bs) == true &*& slice_ptr_valid::<u8>(bytes as *u8, bytes.len()) == true;
    //@ ens std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceRead(f/4, bs)) &*& [f/4](bytes as *u8)[..bytes.len()] |-> bs &*& [f/2]cstr_bytes(result, bs) &*& ref_initialized(result) &*& ptr_len(result) == bytes.len();
    //@ on_unwind_ens false;
    {
        //@ let x = bytes as *CStr;
        //@ let p = precreate_ref(x);
        //@ open_ref_init_perm_CStr(p);
        //@ open_ref_init_perm_slice(&(*p).inner);
        //@ cstr_init_bytes(cstr_bytes_ptr(p), cstr_bytes_ptr(x), bytes.len());
        //@ close_ref_initialized_slice(&(*p).inner);
        //@ close_ref_initialized_CStr(p, 1);
        //@ leak cstr_end_tokens(_, _, _, _);
        //@ assert ptr_provenance_min_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_min_addr(ref_origin_provenance((x as pointer).provenance));
        //@ assert ptr_provenance_max_addr(ref_origin_provenance((p as pointer).provenance)) == ptr_provenance_max_addr(ref_origin_provenance((x as pointer).provenance));
        //@ close [f/2]cstr_bytes(p, bs);
        //@ is_cstr_nonempty(bs);
        //@ is_cstr_last(bs);
        //@ close [f/4]std::slice::elems_or_empty::<u8>(bytes as *u8, bytes.len(), bs);
        //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceRead(f/4, bs));
                // Saturating so that an empty slice panics in the assert with a good
                // message, not here due to underflow.
                let mut i = bytes.len().saturating_sub(1);
                assert!(!bytes.is_empty() && bytes[i] == 0, "input was not nul-terminated");
                //@ assert lifetime_token(?fl);

                // Ending nul byte exists, skip to the rest.
                while i != 0 {
                    //@ inv std::slice::slice_alive::<u8>(bytes as *u8, length(bs), std::slice::SliceRead(f/4, bs)) &*& [f/2]cstr_bytes(p, bs) &*& ref_initialized::<CStr>(p) &*& lifetime_token(fl) &*& ref_precreated_token::<CStr>(x, p) &*& [f/4](bytes as *u8)[..length(bs)] |-> bs &*& 0 < i &*& i < length(bs);
                    i -= 1;
                    //@ no_nul_nth(take(length(bs) - 1, bs), i);
                    let byte = bytes[i];
                    assert!(byte != 0, "input contained interior nul");
                }

                // SAFETY: See runtime cast comment below.
                unsafe { &*(bytes as *const [u8] as *const CStr) }
    }

    unsafe fn to_bytes_with_nul__VeriFast_copy(&self) -> &[u8]
    //@ req [_]cstr_bytes(self, ?bs);
    /*@
    ens [_]cstr_bytes(self, bs) &*& result.len() == length(bs) &*& [_](result as *u8)[..length(bs)] |-> bs &*&
        slice_ptr_valid::<u8>(result as *u8, length(bs)) == true &*& is_cstr(bs) == true;
    @*/
    //@ on_unwind_ens false;
    {
        //@ cstr_open_bytes(self);
        //@ let p = bytes_slice_ref(cstr_bytes_ptr(self), ptr_len(self));
        // SAFETY: Transmuting a slice of `c_char`s to a slice of `u8`s
        // is safe on all supported targets.
        let bytes = unsafe { &*((&raw const self.inner) as *const [u8]) };

        //@ is_cstr_nonempty(bs);
        //@ is_cstr_last(bs);
        //@ assert [?fb](bytes as *u8)[..length(bs)] |-> bs;
        //@ close [fb]std::slice::elems_or_empty::<u8>(bytes as *u8, bytes.len(), bs);
        //@ close std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), std::slice::SliceRead(fb, bs));
        // SAFETY: A valid `CStr` always contains at least its trailing nul byte.
        unsafe { crate::hint::assert_unchecked(!bytes.is_empty()) };

        //@ open std::slice::slice_alive::<u8>(bytes as *u8, bytes.len(), _);
        //@ open std::slice::elems_or_empty::<u8>(bytes as *u8, bytes.len(), bs);
        //@ leak [fb](bytes as *u8)[..length(bs)] |-> bs;
        bytes
    }

    // `self.to_bytes_with_nul__VeriFast_copy()` reborrows `self`, a `&CStr` (reborrow_ref_implicit for an unsized type).
    unsafe fn to_bytes__VeriFast_copy<'a>(&'a self) -> &'a [u8]
    //@ req [_]cstr_bytes(self, ?bs) &*& [_]frac_borrow('a, ref_initialized_(self)) &*& [?q]lifetime_token('a);
    /*@
    ens [q]lifetime_token('a) &*& result.len() == length(bs) - 1 &*& [_](result as *u8)[..length(bs) - 1] |-> take(length(bs) - 1, bs) &*&
        no_nul(take(length(bs) - 1, bs)) == true;
    @*/
    //@ on_unwind_ens false;
    {
        let bytes = self.to_bytes_with_nul__VeriFast_copy();
        //@ is_cstr_last(bs);
        //@ let p = bytes_slice_ref(bytes as *u8, length(bs) - 1);
        // FIXME(const-hack) replace with range index
        // SAFETY: to_bytes_with_nul returns slice with length at least 1
        unsafe { slice::from_raw_parts(bytes.as_ptr(), bytes.len() - 1) }
    }

    // from_bytes_until_nul's body. Uses the std spec of memchr (the first index holding 0, or None if none does).
    unsafe fn from_bytes_until_nul__VeriFast_copy(bytes: &[u8]) -> Result<&CStr, FromBytesUntilNulError>
    //@ req [?f](bytes as *u8)[..bytes.len()] |-> ?bs &*& slice_ptr_valid::<u8>(bytes as *u8, bytes.len()) == true;
    /*@
    ens match result {
        Result::Ok(c) =>
            // The CStr has the first n = ptr_len(c) bytes: up to and including the first nul.
            [?g]cstr_bytes(c, ?cs) &*& 0 < g &*& ref_initialized(c) &*& ptr_len(c) == length(cs) &*&
            1 <= length(cs) &*& length(cs) <= length(bs) &*& cs == take(length(cs), bs) &*&
            nth(length(cs) - 1, bs) == 0 &*& no_nul(take(length(cs) - 1, bs)) == true &*&
            // What is left of the new slice of those bytes (the slice is never ended).
            std::slice::slice_alive::<u8>(?sp, length(cs), _) &*& [?h]sp[..length(cs)] |-> cs &*& 0 < h,
        Result::Err(e) => [f](bytes as *u8)[..bytes.len()] |-> bs &*& no_nul(bs) == true
    };
    @*/
    //@ on_unwind_ens false;
    {
        let nul_pos = memchr::memchr(0, bytes);
        //@ not_mem_zero_no_nul(bs);
        match nul_pos {
            Some(nul_pos) => {
                // (In ghost code, `nul_pos` is the Option: the arm's binding shadows it only in the Rust code.)
                //@ assert nul_pos == std::option::Option::Some(?np);
                //@ not_mem_zero_no_nul(take(np, bs));
                //@ cstr_take_first_nul(bs, np);
                //@ let n = np + 1;
                //@ array_split(bytes as *u8, n);
                //@ leak [f]((bytes as *u8) + n)[..bytes.len() - n] |-> drop(n, bs);
                //@ let ptr = bytes as *u8;
                //@ array_open_at(ptr, 0);
                //@ points_to_limits(ptr);
                //@ array_close_at(ptr, 0, n, take(n, bs));
                //@ assert slice_ptr_valid::<u8>(ptr, n) == true;
                //@ let p = precreate_slice_ref::<u8>(ptr, n);
                //@ cstr_init_bytes(p, ptr, n);
                //@ leak cstr_end_tokens(p, ptr, n, f/2);
                //@ leak slice_ref_initialized::<u8>(p, n);
                //@ leak [f/2]ptr[..n] |-> take(n, bs);
                // FIXME(const-hack) replace with range index
                // SAFETY: nul_pos + 1 <= bytes.len()
                let subslice = unsafe { crate::slice::from_raw_parts(bytes.as_ptr(), nul_pos + 1) };
                // SAFETY: We know there is a nul byte at nul_pos, so this slice
                // (ending at the nul byte) is a well-formed C string.
                Ok(unsafe { CStr::from_bytes_with_nul_unchecked(subslice) })
            }
            None => Err(FromBytesUntilNulError(())),
        }
    }

    // from_bytes_with_nul's body, the library's code with its match guard (`Some(nul_pos) if nul_pos + 1 == bytes.len()`;
    // verify.sh checks the body). Not const: VeriFast verifies it as run-time code. Not checked against its safe type (README).
    unsafe fn from_bytes_with_nul__VeriFast_copy(bytes: &[u8]) -> Result<&Self, FromBytesWithNulError>
    //@ req [?f](bytes as *u8)[..bytes.len()] |-> ?bs &*& slice_ptr_valid::<u8>(bytes as *u8, bytes.len()) == true;
    /*@
    ens match result {
        Result::Ok(c) =>
            is_cstr(bs) == true &*& [?g]cstr_bytes(c, bs) &*& 0 < g &*& ref_initialized(c) &*& ptr_len(c) == length(bs) &*&
            std::slice::slice_alive::<u8>(bytes as *u8, length(bs), _) &*& [?h](bytes as *u8)[..length(bs)] |-> bs &*& 0 < h,
        Result::Err(e) => [f](bytes as *u8)[..bytes.len()] |-> bs &*&
            match e {
                FromBytesWithNulError::InteriorNul(position) =>
                    0 <= position &*& position + 1 < length(bs) &*& nth(position, bs) == 0 &*& no_nul(take(position, bs)) == true,
                FromBytesWithNulError::NotNulTerminated => no_nul(bs) == true
            }
    };
    @*/
    //@ on_unwind_ens false;
    {
        let nul_pos = memchr::memchr(0, bytes);
        //@ not_mem_zero_no_nul(bs);
        //@ if nul_pos != std::option::Option::None { assert nul_pos == std::option::Option::Some(?np); not_mem_zero_no_nul(take(np, bs)); }
        match nul_pos {
            Some(nul_pos) if nul_pos + 1 == bytes.len() => {
                // In ghost code, `nul_pos` is the Option (memchr's result), which the arm's binding shadows only in Rust.
                //@ assert nul_pos == std::option::Option::Some(?np);
                //@ cstr_take_first_nul(bs, np);
                // SAFETY: We know there is only one nul byte, at the end
                // of the byte slice.
                Ok(unsafe { Self::from_bytes_with_nul_unchecked(bytes) })
            }
            Some(position) => Err(FromBytesWithNulError::InteriorNul { position }),
            None => Err(FromBytesWithNulError::NotNulTerminated),
        }
    }

    // from_ptr's body with strlen's run-time branch: the call of strlen goes to strlen_runtime__VeriFast_copy (verify.sh
    // checks the body). The contract is from_ptr's.
    unsafe fn from_ptr_runtime__VeriFast_copy<'a>(ptr: *const c_char) -> &'a CStr
    /*@
    req thread_token(?t) &*& [?f]ptr[..?n] |-> ?bs &*& is_cstr(bs) == true &*& n <= isize::MAX;
    @*/
    /*@
    ens thread_token(t) &*& [?g]cstr_bytes(result, bs) &*& ref_initialized(result) &*& ptr_len(result) == n &*& 0 < g &*&
        std::slice::slice_alive::<u8>(?p, n, _) &*& [?h]p[..n] |-> bs &*& 0 < h &*&
        (p as pointer).address == (ptr as pointer).address;
    @*/
    //@ on_unwind_ens false;
    {
        // SAFETY: The caller has provided a pointer that points to a valid C
        // string with a NUL terminator less than `isize::MAX` from `ptr`.
        let len = unsafe { strlen_runtime__VeriFast_copy(ptr) };
        //@ close num::niche_types::UsizeNoHighBitMinusOne_own(t, len);
        //@ is_cstr_nonempty(bs);
        //@ array_open_at(ptr, 0);
        //@ points_to_limits(ptr);
        //@ array_close_at(ptr, 0, n, bs);
        //@ assert ptr as usize != 0;
        //@ assert pointer_within_limits(ptr) == true;
        //@ assert pointer_within_limits(ptr + n) == true;
        //@ assert std::mem::align_of::<u8>() == 1;
        //@ div_rem_nonneg(ptr as usize, 1);
        //@ assert std::mem::size_of::<u8>() == 1;
        //@ assert slice_ptr_valid::<u8>(ptr, n) == true;
        //@ let p = precreate_slice_ref::<u8>(ptr, n);
        //@ cstr_init_bytes(p, ptr, n);
        //@ leak cstr_end_tokens(p, ptr, n, f/2);
        //@ leak slice_ref_initialized::<u8>(p, n);
        //@ leak [f/2]ptr[..n] |-> bs;

        // SAFETY: The caller has provided a valid pointer with length less than
        // `isize::MAX`, so `from_raw_parts` is safe. The content remains valid
        // and doesn't change for the lifetime of the returned `CStr`. This
        // means the call to `from_bytes_with_nul_unchecked` is correct.
        //
        // The cast from c_char to u8 is ok because a c_char is always one byte.
        unsafe {
            Self::from_bytes_with_nul_unchecked(slice::from_raw_parts(
                ptr.cast(),
                len.as_inner() + 1,
            ))
        }
    }

}

// TRUSTED (approved 23 Dec 2026; README.md, "Trusted text"): the contract of C's strlen, which VeriFast cannot check (extern
// "C"). A declaration in an extern block cannot carry a contract in this VeriFast, so the contract is on this fn, whose body is
// strlen's extern block and the call, and which is assume_correct (its body is not verified; needs -allow_assume). verify.sh
// pins this fn's whole text and is_cstr's by SHA-256, and checks that the lines with an assume are exactly those of
// expected-assume-lines.txt. The contract: read access to exactly the bytes up to and including the first nul (is_cstr: the
// only nul is the last byte), so the caller must show the nul is there and C's strlen gets nothing beyond it; the result is
// the index of that nul. It is stated where c_char is u8 (the target of this proof), and says nothing where c_char is i8.
unsafe fn c_strlen__VeriFast_trusted(s: *const c_char) -> usize
//@ req [?f]s[..?n] |-> ?bs &*& is_cstr(bs) == true;
//@ ens [f]s[..n] |-> bs &*& result == n - 1;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe extern "C" {
        /// Provided by libc or compiler_builtins.
        fn strlen(s: *const c_char) -> usize;
    }
    unsafe { strlen(s) }
}

// The run-time branch of strlen (its `else` block; verify.sh checks it), with the call of the extern strlen going to
// c_strlen__VeriFast_trusted. Not a const fn: a const fn cannot call a non-const one. The contract is strlen's.
unsafe fn strlen_runtime__VeriFast_copy(ptr: *const c_char) -> UsizeNoHighBitMinusOne
/*@
req [?f]ptr[..?n] |-> ?bs &*& is_cstr(bs) == true &*& n <= isize::MAX;
@*/
/*@
ens [f]ptr[..n] |-> bs &*& result.0 == n - 1;
@*/
//@ on_unwind_ens false;
{
    let s: *const c_char = ptr;
    {
            // SAFETY: Outer caller has provided a pointer to a valid C string,
            // and its length is within bounds.
            unsafe { UsizeNoHighBitMinusOne::new_unchecked(c_strlen__VeriFast_trusted(s)) }
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use super::*;

    // Helper: returns an arbitrary *valid* `&CStr` built from `slice`.
    //
    // `slice` is assumed to be non-empty and nul-terminated; `from_bytes_until_nul`
    // then yields the `CStr` whose nul-terminated view is the prefix of `slice`
    // up to and including its first nul. Harnesses use this to quantify over all
    // valid C strings up to the array bound. To relate a method's output back to
    // the raw input, pair it with `first_nul` below.
    fn arbitrary_cstr(slice: &[u8]) -> &CStr {
        // At a minimum, the slice has a null terminator to form a valid CStr.
        kani::assume(slice.len() > 0 && slice[slice.len() - 1] == 0);
        let result = CStr::from_bytes_until_nul(&slice);
        // Given the assumption, from_bytes_until_nul should never fail
        assert!(result.is_ok());
        let c_str = result.unwrap();
        assert!(c_str.is_safe());
        c_str
    }

    // Helper: index of the first nul in `slice`. For a slice accepted by
    // `arbitrary_cstr`, this is where the valid `CStr`'s content ends, so the
    // nul-terminated view is `slice[..=first_nul(slice)]` and the content is
    // `slice[..first_nul(slice)]`. Lets a harness check a method's output
    // against the raw input bytes, not merely against `is_safe()`.
    fn first_nul(slice: &[u8]) -> usize {
        let mut i = 0;
        while slice[i] != 0 {
            i += 1;
        }
        i
    }

    // impl Invariant for &CStr  (criterion 1)
    //
    // Fidelity of the safety invariant itself: reinterprets an arbitrary —
    // possibly invalid — byte sequence as `&CStr` and pins down exactly when
    // `is_safe()` holds, against two independent oracles. A too-loose
    // invariant (e.g. missing the interior-nul clause) passes every
    // constructor harness but fails here.
    #[kani::proof]
    #[kani::unwind(17)]
    fn check_invariant() {
        const MAX_SIZE: usize = 16;
        let string: [u8; MAX_SIZE] = kani::any();
        // Any-length subslice: covers empty, no nul, interior nul, single
        // trailing nul, and multiple nuls.
        let slice = kani::slice::any_slice_of_array(&string);

        // The exact unchecked cast from `from_bytes_with_nul_unchecked`;
        // `is_safe()` only reads initialized bytes, so evaluating it is sound
        // even when the invariant does not hold.
        let c_str: &CStr = unsafe { &*(slice as *const [u8] as *const CStr) };

        let len = slice.len();
        // Oracle #1 (structural): valid iff the FIRST nul sits at the final
        // index. Phrased with `position` — not the invariant's own form — so
        // this is an independent cross-check, not a restatement.
        let first_nul_at_end = match slice.iter().position(|&b| b == 0) {
            Some(pos) => pos == len - 1,
            None => false,
        };
        assert_eq!(c_str.is_safe(), first_nul_at_end);

        // Oracle #2 (semantic): the invariant accepts exactly the byte
        // sequences the safe constructor `from_bytes_with_nul` accepts.
        assert_eq!(c_str.is_safe(), CStr::from_bytes_with_nul(slice).is_ok());

        // Non-vacuity: both truth values of the invariant are reachable.
        kani::cover(c_str.is_safe(), "non-vacuity: a valid CStr (invariant holds) is reachable");
        kani::cover(
            !c_str.is_safe(),
            "non-vacuity: an invalid byte sequence (invariant fails) is reachable",
        );
    }

    // pub const fn from_bytes_until_nul(bytes: &[u8]) -> Result<&CStr, FromBytesUntilNulError>
    //
    // The contract does the checking; the harness feeds arbitrary slices of
    // length 0..=16 and witnesses both result branches.
    #[kani::proof_for_contract(CStr::from_bytes_until_nul)]
    #[kani::unwind(33)]
    fn check_from_bytes_until_nul() {
        const MAX_SIZE: usize = 16;
        let string: [u8; MAX_SIZE] = kani::any();
        // Covers the case of a single null byte at the end, no null bytes, as
        // well as intermediate null bytes
        let slice = kani::slice::any_slice_of_array(&string);

        let result = CStr::from_bytes_until_nul(slice);

        // Non-vacuity: both the Ok (a nul is present) and Err (no nul)
        // branches are reachable within the bounded input space.
        kani::cover(result.is_ok(), "non-vacuity: slice containing a nul yields Ok");
        kani::cover(result.is_err(), "non-vacuity: slice with no nul yields Err");
    }

    // pub const unsafe fn from_bytes_with_nul_unchecked(bytes: &[u8]) -> &CStr  (criterion 3)
    //
    // `proof_for_contract` assumes the precondition (valid C strings of total
    // length 1..=32) and verifies the `ensures` plus the raw-cast UB checks.
    // The round-trip assertion stays in the harness — not the contract — so
    // the callers that stub this function are unaffected.
    #[kani::proof_for_contract(CStr::from_bytes_with_nul_unchecked)]
    #[kani::unwind(33)]
    fn check_from_bytes_with_nul_unchecked() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);

        let c_str = unsafe { CStr::from_bytes_with_nul_unchecked(slice) };

        // Criterion 3: the constructed CStr upholds the safety invariant
        // (also enforced by the contract's `ensures`).
        assert!(c_str.is_safe());

        // Round-trip: the nul-terminated view equals the exact input bytes.
        assert_eq!(c_str.to_bytes_with_nul(), slice);

        // Non-vacuity: both an empty and a non-empty CStr satisfy the
        // precondition.
        let len = slice.len();
        kani::cover(
            len == 1,
            "non-vacuity: an empty CStr (lone nul terminator) satisfies the precondition",
        );
        kani::cover(
            len > 1,
            "non-vacuity: a non-empty CStr (content before the nul) satisfies the precondition",
        );
    }

    // pub fn bytes(&self) -> Bytes<'_>  (criterion 2)
    //
    // `bytes` returns an opaque iterator, so it cannot carry a return-value
    // `#[ensures]` contract; its spec is behavioral and proved here: the
    // iterator yields exactly `to_bytes()`, in order, stopping at (not
    // emitting) the terminator. Driving it to exhaustion exercises every raw
    // read in `Bytes::next`.
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_bytes() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        // The nul-free content view is the oracle for the iterator.
        let bytes_expected = c_str.to_bytes();
        let bytes_iterator = c_str.bytes();

        // `Iterator::eq` fails if either side is longer, so this pins both
        // the values and the length.
        assert!(bytes_iterator.eq(bytes_expected.iter().copied()));

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: the equality is not vacuously comparing two empty
        // iterators.
        kani::cover(
            bytes_expected.is_empty(),
            "non-vacuity: an empty CStr (bytes() yields nothing) is reachable",
        );
        kani::cover(
            !bytes_expected.is_empty(),
            "non-vacuity: a non-empty CStr (bytes() yields >= 1 byte) is reachable",
        );
    }

    // pub const fn to_str(&self) -> Result<&str, str::Utf8Error>  (criterion 2)
    //
    // Like `bytes`, no return-value contract; behavioral spec proved here:
    // on `Ok(s)`, `s` is byte-for-byte the nul-free view `to_bytes()` — a nul
    // is itself valid UTF-8, so only this exact equality (not the Ok/Err
    // decision) shows the terminator is excluded. On `Err(e)`, the failure
    // position is a real content byte.
    #[kani::proof]
    #[kani::unwind(33)]
    // MiniSat verifies this harness in about 60% of the time and 36% of the memory CaDiCaL needs.
    #[kani::solver(minisat)]
    fn check_to_str() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let content = c_str.to_bytes();
        let str_result = c_str.to_str();

        match str_result {
            // Exactly the content view, terminator excluded.
            Ok(s) => assert_eq!(s.as_bytes(), content),
            // The reported failure position is a real content byte.
            Err(e) => assert!(e.valid_up_to() < content.len()),
        }

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: neither match arm is vacuously satisfied.
        kani::cover(
            str_result.is_ok(),
            "non-vacuity: a CStr with valid UTF-8 content (to_str Ok) is reachable",
        );
        kani::cover(
            str_result.is_err(),
            "non-vacuity: a CStr with invalid UTF-8 content (to_str Err) is reachable",
        );
    }

    // pub const fn as_ptr(&self) -> *const c_char  (criterion 2)
    //
    // A raw pointer carries no `#[ensures]` contract; proved here instead:
    // the pointer is non-null (`#[rustc_never_returns_null_ptr]`) and valid
    // for reads of the full nul-terminated view, reproducing it byte-for-byte
    // (terminator included — unlike `bytes()`/`to_bytes()`).
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_as_ptr() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let ptr = c_str.as_ptr();
        // The nul-terminated view is the oracle for the raw buffer.
        let bytes_with_nul = c_str.to_bytes_with_nul();
        let len = bytes_with_nul.len();

        assert!(!ptr.is_null());

        // Valid for reads of `len` bytes, reproducing the nul-terminated
        // view exactly.
        unsafe {
            for i in 0..len {
                let byte_at_ptr = *ptr.add(i);
                let byte_in_cstr = bytes_with_nul[i];
                assert_eq!(byte_at_ptr as u8, byte_in_cstr);
            }
        }

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: the read walk covers both a one-byte buffer and a
        // multi-iteration walk.
        kani::cover(
            len == 1,
            "non-vacuity: an empty CStr (as_ptr buffer is the lone nul) is reachable",
        );
        kani::cover(
            len > 1,
            "non-vacuity: a non-empty CStr (as_ptr buffer has content before the nul) is reachable",
        );
    }

    // pub const fn from_bytes_with_nul(bytes: &[u8]) -> Result<&Self, FromBytesWithNulError>
    //
    // Bounded at 8 (not 16 like the sibling harnesses): this contract's
    // ensures is the heaviest in the module — a three-way branch
    // characterization with two slice comparisons over an any-length
    // input — and at 16 bytes the symbolic instance (~21M clauses)
    // exceeds CI solver resources ("CBMC failed", a resource abort, not
    // a counterexample). 8 bytes preserves every behavior class the
    // contract distinguishes — Ok needs 1 byte, InteriorNul needs 2
    // (nul at a non-final index), NotNulTerminated needs 0 — with
    // headroom for multi-byte content before and after each nul; the
    // cover witnesses below re-confirm all three branches are exercised.
    // (Upstream reduced the sibling plain-proof harness to 8 for the same
    // reason: CBMC 6.10 needs ~10 GB at MAX_SIZE 16, exhausting the macOS
    // CI runners and exceeding the autoharness timeout.)
    #[kani::proof_for_contract(CStr::from_bytes_with_nul)]
    #[kani::unwind(9)]
    fn check_from_bytes_with_nul() {
        const MAX_SIZE: usize = 8;
        let string: [u8; MAX_SIZE] = kani::any();
        // Any-length subslice covers all branches: a single trailing nul
        // (Ok), an interior nul (InteriorNul), and no nul (NotNulTerminated).
        let slice = kani::slice::any_slice_of_array(&string);

        let result = CStr::from_bytes_with_nul(slice);

        // Non-vacuity at the reduced bound: every branch of the
        // contract's characterization must remain reachable.
        kani::cover(result.is_ok(), "non-vacuity: Ok branch reachable at bound 8");
        kani::cover(
            matches!(result, Err(FromBytesWithNulError::InteriorNul { .. })),
            "non-vacuity: InteriorNul branch reachable at bound 8",
        );
        kani::cover(
            matches!(result, Err(FromBytesWithNulError::NotNulTerminated)),
            "non-vacuity: NotNulTerminated branch reachable at bound 8",
        );
    }

    // pub const fn count_bytes(&self) -> usize  (criterion 2)
    //
    // The contract does the checking; arbitrary valid receivers via
    // `arbitrary_cstr`.
    #[kani::proof_for_contract(CStr::count_bytes)]
    #[kani::unwind(33)]
    fn check_count_bytes() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let count = c_str.count_bytes();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Non-vacuity: neither contract clause is vacuously satisfied.
        kani::cover(count == 0, "non-vacuity: an empty CStr (count_bytes == 0) is reachable");
        kani::cover(count > 0, "non-vacuity: a non-empty CStr (count_bytes > 0) is reachable");
    }

    // pub const fn to_bytes(&self) -> &[u8]  (criterion 2)
    //
    // The contract does the checking; also exercises the unsafe
    // `slice::from_raw_parts` projection in the body on every receiver.
    #[kani::proof_for_contract(CStr::to_bytes)]
    #[kani::unwind(33)]
    fn check_to_bytes() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let bytes = c_str.to_bytes();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Explicit end-to-end check against the raw input: `to_bytes()` is
        // exactly the content before the first nul of the generating slice
        // (not merely some `is_safe()` byte sequence).
        let end = first_nul(slice);
        assert_eq!(bytes, &slice[..end]);

        // Non-vacuity: neither contract clause is vacuously satisfied.
        kani::cover(bytes.is_empty(), "non-vacuity: an empty CStr (to_bytes() empty) is reachable");
        kani::cover(
            !bytes.is_empty(),
            "non-vacuity: a non-empty CStr (to_bytes() non-empty) is reachable",
        );
    }

    // pub const fn to_bytes_with_nul(&self) -> &[u8]  (criterion 2)
    //
    // The contract (the safety invariant pinned on the returned bytes) does
    // the checking; also exercises the unsafe cast in the body on every
    // receiver.
    #[kani::proof_for_contract(CStr::to_bytes_with_nul)]
    #[kani::unwind(33)]
    fn check_to_bytes_with_nul() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let bytes = c_str.to_bytes_with_nul();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Explicit end-to-end check against the raw input: the nul-terminated
        // view is exactly the input prefix up to and including the first nul.
        let end = first_nul(slice);
        assert_eq!(bytes, &slice[..=end]);

        // Non-vacuity: no contract clause is vacuously satisfied.
        kani::cover(
            bytes.len() == 1,
            "non-vacuity: an empty CStr (to_bytes_with_nul len 1) is reachable",
        );
        kani::cover(
            bytes.len() > 1,
            "non-vacuity: a non-empty CStr (to_bytes_with_nul len > 1) is reachable",
        );
    }

    // const unsafe fn strlen(ptr: *const c_char) -> UsizeNoHighBitMinusOne  (criterion 3)
    //
    // The contract pins the FIRST-nul property directly: a legal offset
    // (`< isize::MAX`) pointing at a nul, with no interior nul before it.
    // The in-harness assertions below restate that postcondition; a mutant
    // returning a later nul index now fails the contract itself (not just
    // this harness), which protects the first-nul semantics `from_ptr`
    // relies on for `is_safe`.
    #[kani::proof_for_contract(super::strlen)]
    #[kani::unwind(33)]
    fn check_strlen_contract() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let ptr = string.as_ptr() as *const c_char;

        let len = unsafe { super::strlen(ptr) }.as_inner();

        // The `#[ensures]` clause, restated: the first nul is a legal offset
        // that points at the nul terminator, with no interior nul before it.
        assert!(len < isize::MAX as usize);
        assert!(unsafe { *ptr.add(len) } == 0);
        for i in 0..len {
            assert!(unsafe { *ptr.add(i) } != 0);
        }

        // Non-vacuity: the `#[ensures]` clause is not discharged over a
        // single buffer shape.
        kani::cover(len == 0, "non-vacuity: an empty C string (strlen == 0) is reachable");
        kani::cover(len > 0, "non-vacuity: a non-empty C string (strlen > 0) is reachable");
    }

    // pub const unsafe fn from_ptr<'a>(ptr: *const c_char) -> &'a CStr  (criterion 3)
    //
    // `proof_for_contract` assumes the precondition (non-null, a nul within
    // the 32-byte buffer) and verifies the `ensures` (`is_safe()`) plus the
    // UB checks for the internal `strlen` walk and the `from_raw_parts`
    // projection.
    #[kani::proof_for_contract(CStr::from_ptr)]
    #[kani::unwind(33)]
    fn check_from_ptr_contract() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let ptr = string.as_ptr() as *const c_char;

        let c_str = unsafe { CStr::from_ptr(ptr) };

        // Criterion 3: the constructed CStr upholds the safety invariant
        // (also enforced by the contract's `ensures`).
        assert!(c_str.is_safe());

        // Non-vacuity: the `#[ensures]` clause is not discharged over a
        // single buffer shape.
        let len = c_str.to_bytes_with_nul().len();
        kani::cover(len == 1, "non-vacuity: an empty CStr (from_ptr of a lone nul) is reachable");
        kani::cover(
            len > 1,
            "non-vacuity: a non-empty CStr (from_ptr with content before the nul) is reachable",
        );
    }

    // pub const fn is_empty(&self) -> bool  (criterion 2)
    //
    // The contract does the checking; also exercises the unsafe first-byte
    // read in the body on every receiver.
    #[kani::proof_for_contract(CStr::is_empty)]
    #[kani::unwind(33)]
    fn check_is_empty() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        let empty = c_str.is_empty();

        // Criterion 2: the invariant is preserved by the (immutable) call.
        assert!(c_str.is_safe());

        // Explicit end-to-end check against the raw input: the string is
        // empty iff the first nul of the generating slice is at index 0.
        assert_eq!(empty, first_nul(slice) == 0);

        // Non-vacuity: neither contract clause is vacuously satisfied.
        kani::cover(empty, "non-vacuity: an empty CStr (is_empty == true) is reachable");
        kani::cover(!empty, "non-vacuity: a non-empty CStr (is_empty == false) is reachable");
    }

    // impl ops::Index<ops::RangeFrom<usize>> for CStr  (criterion 4)
    //
    // A safe fn, so its guarantee is behavioural and proved here on the
    // defined, non-panicking path `start < len` — the branch that performs
    // the unsafe reinterpret via `from_bytes_with_nul_unchecked`. Two facts:
    // the sub-`CStr` upholds the safety invariant, and its nul-terminated
    // view is exactly the suffix `bytes[start..]` — which kills a
    // wrong-offset mutant that would still be `is_safe()`.
    #[kani::proof]
    #[kani::unwind(33)]
    fn check_index_range_from() {
        const MAX_SIZE: usize = 32;
        let string: [u8; MAX_SIZE] = kani::any();
        let slice = kani::slice::any_slice_of_array(&string);
        let c_str = arbitrary_cstr(slice);

        // The nul-terminated view is the buffer that `index` slices from.
        let bytes = c_str.to_bytes_with_nul();
        let len = bytes.len();

        // Stay on the defined path: `index` panics for `start >= len`
        // (documented out-of-bounds behaviour). `start == len - 1` is
        // included — the suffix is then the lone nul terminator.
        let start: usize = kani::any();
        kani::assume(start < len);

        let tail = &c_str[start..];

        // Criterion 4: the produced sub-`CStr` upholds the safety invariant.
        assert!(tail.is_safe());

        // Round-trip: the tail's view is exactly the suffix `bytes[start..]`.
        assert_eq!(tail.to_bytes_with_nul(), &bytes[start..]);

        // Non-vacuity: identity slice, proper suffix, and empty/non-empty
        // sub-CStrs are all reachable.
        let tail_len = tail.to_bytes_with_nul().len();
        kani::cover(
            start == 0,
            "non-vacuity: indexing from 0 (the whole CStr, identity slice) is reachable",
        );
        kani::cover(start > 0, "non-vacuity: a proper suffix (start > 0) is reachable");
        kani::cover(
            tail_len == 1,
            "non-vacuity: a suffix that is the lone nul terminator (empty CStr) is reachable",
        );
        kani::cover(tail_len > 1, "non-vacuity: a non-empty suffix CStr is reachable");
    }
}
