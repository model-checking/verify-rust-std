//! A UTF-8–encoded, growable string.
//!
//! This module contains the [`String`] type, the [`ToString`] trait for
//! converting to strings, and several error types that may result from
//! working with [`String`]s.
//!
//! # Examples
//!
//! There are multiple ways to create a new [`String`] from a string literal:
//!
//! ```
//! let s = "Hello".to_string();
//!
//! let s = String::from("world");
//! let s: String = "also this".into();
//! ```
//!
//! You can create a new [`String`] from an existing one by concatenating with
//! `+`:
//!
//! ```
//! let s = "Hello".to_string();
//!
//! let message = s + " world!";
//! ```
//!
//! If you have a vector of valid UTF-8 bytes, you can make a [`String`] out of
//! it. You can do the reverse too.
//!
//! ```
//! let sparkle_heart = vec![240, 159, 146, 150];
//!
//! // We know these bytes are valid, so we'll use `unwrap()`.
//! let sparkle_heart = String::from_utf8(sparkle_heart).unwrap();
//!
//! assert_eq!("💖", sparkle_heart);
//!
//! let bytes = sparkle_heart.into_bytes();
//!
//! assert_eq!(bytes, [240, 159, 146, 150]);
//! ```

#![stable(feature = "rust1", since = "1.0.0")]

#[cfg(not(no_global_oom_handling))]
use core::ascii;
use core::error::Error;
use core::iter::FusedIterator;
#[cfg(not(no_global_oom_handling))]
use core::iter::from_fn;
#[cfg(not(no_global_oom_handling))]
use core::mem::MaybeUninit;
#[cfg(not(no_global_oom_handling))]
use core::num::Saturating;
#[cfg(not(no_global_oom_handling))]
use core::ops::Add;
#[cfg(not(no_global_oom_handling))]
use core::ops::AddAssign;
use core::ops::{self, Range, RangeBounds};
use core::str::pattern::{Pattern, Utf8Pattern};
use core::{fmt, hash, ptr, slice};

#[cfg(not(no_global_oom_handling))]
use crate::alloc::Allocator;
#[cfg(not(no_global_oom_handling))]
use crate::borrow::{Cow, ToOwned};
use crate::boxed::Box;
use crate::collections::TryReserveError;
use crate::str::{self, CharIndices, Chars, Utf8Error, from_utf8_unchecked_mut};
#[cfg(not(no_global_oom_handling))]
use crate::str::{FromStr, from_boxed_utf8_unchecked};
use crate::vec::{self, Vec};

/// A UTF-8–encoded, growable string.
///
/// `String` is the most common string type. It has ownership over the contents
/// of the string, stored in a heap-allocated buffer (see [Representation](#representation)).
/// It is closely related to its borrowed counterpart, the primitive [`str`].
///
/// # Examples
///
/// You can create a `String` from [a literal string][`&str`] with [`String::from`]:
///
/// [`String::from`]: From::from
///
/// ```
/// let hello = String::from("Hello, world!");
/// ```
///
/// You can append a [`char`] to a `String` with the [`push`] method, and
/// append a [`&str`] with the [`push_str`] method:
///
/// ```
/// let mut hello = String::from("Hello, ");
///
/// hello.push('w');
/// hello.push_str("orld!");
/// ```
///
/// [`push`]: String::push
/// [`push_str`]: String::push_str
///
/// If you have a vector of UTF-8 bytes, you can create a `String` from it with
/// the [`from_utf8`] method:
///
/// ```
/// // some bytes, in a vector
/// let sparkle_heart = vec![240, 159, 146, 150];
///
/// // We know these bytes are valid, so we'll use `unwrap()`.
/// let sparkle_heart = String::from_utf8(sparkle_heart).unwrap();
///
/// assert_eq!("💖", sparkle_heart);
/// ```
///
/// [`from_utf8`]: String::from_utf8
///
/// # UTF-8
///
/// `String`s are always valid UTF-8. If you need a non-UTF-8 string, consider
/// [`OsString`]. It is similar, but without the UTF-8 constraint. Because UTF-8
/// is a variable width encoding, `String`s are typically smaller than an array of
/// the same `char`s:
///
/// ```
/// // `s` is ASCII which represents each `char` as one byte
/// let s = "hello";
/// assert_eq!(s.len(), 5);
///
/// // A `char` array with the same contents would be longer because
/// // every `char` is four bytes
/// let s = ['h', 'e', 'l', 'l', 'o'];
/// let size: usize = s.into_iter().map(|c| size_of_val(&c)).sum();
/// assert_eq!(size, 20);
///
/// // However, for non-ASCII strings, the difference will be smaller
/// // and sometimes they are the same
/// let s = "💖💖💖💖💖";
/// assert_eq!(s.len(), 20);
///
/// let s = ['💖', '💖', '💖', '💖', '💖'];
/// let size: usize = s.into_iter().map(|c| size_of_val(&c)).sum();
/// assert_eq!(size, 20);
/// ```
///
/// This raises interesting questions as to how `s[i]` should work.
/// What should `i` be here? Several options include byte indices and
/// `char` indices but, because of UTF-8 encoding, only byte indices
/// would provide constant time indexing. Getting the `i`th `char`, for
/// example, is available using [`chars`]:
///
/// ```
/// let s = "hello";
/// let third_character = s.chars().nth(2);
/// assert_eq!(third_character, Some('l'));
///
/// let s = "💖💖💖💖💖";
/// let third_character = s.chars().nth(2);
/// assert_eq!(third_character, Some('💖'));
/// ```
///
/// Next, what should `s[i]` return? Because indexing returns a reference
/// to underlying data it could be `&u8`, `&[u8]`, or something similar.
/// Since we're only providing one index, `&u8` makes the most sense but that
/// might not be what the user expects and can be explicitly achieved with
/// [`as_bytes()`]:
///
/// ```
/// // The first byte is 104 - the byte value of `'h'`
/// let s = "hello";
/// assert_eq!(s.as_bytes()[0], 104);
/// // or
/// assert_eq!(s.as_bytes()[0], b'h');
///
/// // The first byte is 240 which isn't obviously useful
/// let s = "💖💖💖💖💖";
/// assert_eq!(s.as_bytes()[0], 240);
/// ```
///
/// Due to these ambiguities/restrictions, indexing with a `usize` is simply
/// forbidden:
///
/// ```compile_fail,E0277
/// let s = "hello";
///
/// // The following will not compile!
/// println!("The first letter of s is {}", s[0]);
/// ```
///
/// It is more clear, however, how `&s[i..j]` should work (that is,
/// indexing with a range). It should accept byte indices (to be constant-time)
/// and return a `&str` which is UTF-8 encoded. This is also called "string slicing".
/// Note this will panic if the byte indices provided are not character
/// boundaries - see [`is_char_boundary`] for more details. See the implementations
/// for [`SliceIndex<str>`] for more details on string slicing. For a non-panicking
/// version of string slicing, see [`get`].
///
/// [`OsString`]: ../../std/ffi/struct.OsString.html "ffi::OsString"
/// [`SliceIndex<str>`]: core::slice::SliceIndex
/// [`as_bytes()`]: str::as_bytes
/// [`get`]: str::get
/// [`is_char_boundary`]: str::is_char_boundary
///
/// The [`bytes`] and [`chars`] methods return iterators over the bytes and
/// codepoints of the string, respectively. To iterate over codepoints along
/// with byte indices, use [`char_indices`].
///
/// [`bytes`]: str::bytes
/// [`chars`]: str::chars
/// [`char_indices`]: str::char_indices
///
/// # Deref
///
/// `String` implements <code>[Deref]<Target = [str]></code>, and so inherits all of [`str`]'s
/// methods. In addition, this means that you can pass a `String` to a
/// function which takes a [`&str`] by using an ampersand (`&`):
///
/// ```
/// fn takes_str(s: &str) { }
///
/// let s = String::from("Hello");
///
/// takes_str(&s);
/// ```
///
/// This will create a [`&str`] from the `String` and pass it in. This
/// conversion is very inexpensive, and so generally, functions will accept
/// [`&str`]s as arguments unless they need a `String` for some specific
/// reason.
///
/// In certain cases Rust doesn't have enough information to make this
/// conversion, known as [`Deref`] coercion. In the following example a string
/// slice [`&'a str`][`&str`] implements the trait `TraitExample`, and the function
/// `example_func` takes anything that implements the trait. In this case Rust
/// would need to make two implicit conversions, which Rust doesn't have the
/// means to do. For that reason, the following example will not compile.
///
/// ```compile_fail,E0277
/// trait TraitExample {}
///
/// impl<'a> TraitExample for &'a str {}
///
/// fn example_func<A: TraitExample>(example_arg: A) {}
///
/// let example_string = String::from("example_string");
/// example_func(&example_string);
/// ```
///
/// There are two options that would work instead. The first would be to
/// change the line `example_func(&example_string);` to
/// `example_func(example_string.as_str());`, using the method [`as_str()`]
/// to explicitly extract the string slice containing the string. The second
/// way changes `example_func(&example_string);` to
/// `example_func(&*example_string);`. In this case we are dereferencing a
/// `String` to a [`str`], then referencing the [`str`] back to
/// [`&str`]. The second way is more idiomatic, however both work to do the
/// conversion explicitly rather than relying on the implicit conversion.
///
/// # Representation
///
/// A `String` is made up of three components: a pointer to some bytes, a
/// length, and a capacity. The pointer points to the internal buffer which `String`
/// uses to store its data. The length is the number of bytes currently stored
/// in the buffer, and the capacity is the size of the buffer in bytes. As such,
/// the length will always be less than or equal to the capacity.
///
/// This buffer is always stored on the heap.
///
/// You can look at these with the [`as_ptr`], [`len`], and [`capacity`]
/// methods:
///
/// ```
/// let story = String::from("Once upon a time...");
///
/// // Deconstruct the String into parts.
/// let (ptr, len, capacity) = story.into_raw_parts();
///
/// // story has nineteen bytes
/// assert_eq!(19, len);
///
/// // We can re-build a String out of ptr, len, and capacity. This is all
/// // unsafe because we are responsible for making sure the components are
/// // valid:
/// let s = unsafe { String::from_raw_parts(ptr, len, capacity) } ;
///
/// assert_eq!(String::from("Once upon a time..."), s);
/// ```
///
/// [`as_ptr`]: str::as_ptr
/// [`len`]: String::len
/// [`capacity`]: String::capacity
///
/// If a `String` has enough capacity, adding elements to it will not
/// re-allocate. For example, consider this program:
///
/// ```
/// let mut s = String::new();
///
/// println!("{}", s.capacity());
///
/// for _ in 0..5 {
///     s.push_str("hello");
///     println!("{}", s.capacity());
/// }
/// ```
///
/// This will output the following:
///
/// ```text
/// 0
/// 8
/// 16
/// 16
/// 32
/// 32
/// ```
///
/// At first, we have no memory allocated at all, but as we append to the
/// string, it increases its capacity appropriately. If we instead use the
/// [`with_capacity`] method to allocate the correct capacity initially:
///
/// ```
/// let mut s = String::with_capacity(25);
///
/// println!("{}", s.capacity());
///
/// for _ in 0..5 {
///     s.push_str("hello");
///     println!("{}", s.capacity());
/// }
/// ```
///
/// [`with_capacity`]: String::with_capacity
///
/// We end up with a different output:
///
/// ```text
/// 25
/// 25
/// 25
/// 25
/// 25
/// 25
/// ```
///
/// Here, there's no need to allocate more memory inside the loop.
///
/// [str]: prim@str "str"
/// [`str`]: prim@str "str"
/// [`&str`]: prim@str "&str"
/// [Deref]: core::ops::Deref "ops::Deref"
/// [`Deref`]: core::ops::Deref "ops::Deref"
/// [`as_str()`]: String::as_str
#[derive(PartialEq, PartialOrd, Eq, Ord)]
#[stable(feature = "rust1", since = "1.0.0")]
#[lang = "String"]
pub struct String {
    vec: Vec<u8>,
}

/*@

// The String invariant: the bytes of the vector are valid UTF-8. The Vec predicate (bin/rust/std/lib.rsspec) holds
// the buffer; u8 needs no element ownership.
pred <String>.own(t, s) = std::vec::Vec::<u8, std::alloc::Global>(s.vec, ?capacity, ?bs) &*& is_valid_utf8(bs) == true;

// A FromUtf16Error holds only its kind (a fieldless enum): it owns nothing.
pred <FromUtf16Error>.own(t, e) = true;

lem String_drop()
    req String_own(?_t, ?_v);
    ens <std::vec::Vec<u8, std::alloc::Global>>.own(_t, _v.vec);
{
    open String_own(_t, _v);
    std::vec::Vec_u8_to_own(_t, _v.vec);
}

lem String_send(t1: thread_id_t)
    req String_own(?t0, ?v);
    ens String_own(t1, v);
{
    open String_own(t0, v);
    close String_own(t1, v);
}

// Sharing a String: a fractured borrow of the vec field (minus its buffer) and one of the bytes in use, which are
// valid UTF-8. The spare capacity is not shared.
pred_ctor String_vec_fbc(l: *String, v: std::vec::Vec<u8, std::alloc::Global>, cap: usize, len: usize, buf: *u8)(;) =
    (*l).vec |-> v &*& std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, cap, len, buf);

pred_ctor String_spare(buf: *u8, len: usize, cap: usize)(;) = buf[len..cap] |-> _;

// Holds a fraction of the Vec bookkeeping aside while the rest is rebuilt into a Vec (String::len's safety proof).
pred String_vmb_hold(v: std::vec::Vec<u8, std::alloc::Global>, cap: usize, len: usize, buf: *u8) =
    std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, cap, len, buf);

inductive String_share_info = String_share_info(std::vec::Vec<u8, std::alloc::Global>, usize, usize, *u8, list<u8>);

pred <String>.share(k, t, l) =
    exists(String_share_info(?v, ?cap, ?len, ?buf, ?bs)) &*&
    [_]frac_borrow(k, String_vec_fbc(l, v, cap, len, buf)) &*&
    [_]frac_borrow(k, mk_array::<u8>(buf, len, bs)) &*&
    [_]frac_borrow(k, String_spare(buf, len, cap)) &*& is_valid_utf8(bs) == true;

lem String_share_full(k: lifetime_t, t: thread_id_t, l: *String)
    req atomic_mask(MaskTop) &*& full_borrow(k, String_full_borrow_content(t, l)) &*& [?q]lifetime_token(k);
    ens atomic_mask(MaskTop) &*& [_]String_share(k, t, l) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong_m(k, String_full_borrow_content(t, l), q);
    open String_full_borrow_content(t, l)();
    open <String>.own(t, ?s);
    let buf = std::vec::Vec_separate_buffer(s.vec);
    assert std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(s.vec, ?cap, ?len, buf) &*& buf[..len] |-> ?bs;
    close String_vec_fbc(l, s.vec, cap, len, buf)();
    close mk_array::<u8>(buf, len, bs)();
    close String_spare(buf, len, cap)();
    close sep(String_vec_fbc(l, s.vec, cap, len, buf), mk_array::<u8>(buf, len, bs))();
    close sep(sep(String_vec_fbc(l, s.vec, cap, len, buf), mk_array::<u8>(buf, len, bs)), String_spare(buf, len, cap))();
    {
        pred Ctx() = is_valid_utf8(bs) == true;
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sep(sep(String_vec_fbc(l, s.vec, cap, len, buf), mk_array::<u8>(buf, len, bs)), String_spare(buf, len, cap)), klong, String_full_borrow_content(t, l))() {
            open Ctx();
            open sep(sep(String_vec_fbc(l, s.vec, cap, len, buf), mk_array::<u8>(buf, len, bs)), String_spare(buf, len, cap))();
            open sep(String_vec_fbc(l, s.vec, cap, len, buf), mk_array::<u8>(buf, len, bs))();
            open String_vec_fbc(l, s.vec, cap, len, buf)();
            open mk_array::<u8>(buf, len, bs)();
            open String_spare(buf, len, cap)();
            std::vec::Vec_unseparate_buffer(s.vec);
            close <String>.own(t, s);
            close String_full_borrow_content(t, l)();
        } {
            close_full_borrow_strong_m(klong, String_full_borrow_content(t, l), sep(sep(String_vec_fbc(l, s.vec, cap, len, buf), mk_array::<u8>(buf, len, bs)), String_spare(buf, len, cap)));
            full_borrow_mono(klong, k, sep(sep(String_vec_fbc(l, s.vec, cap, len, buf), mk_array::<u8>(buf, len, bs)), String_spare(buf, len, cap)));
            full_borrow_split_m(k, sep(String_vec_fbc(l, s.vec, cap, len, buf), mk_array::<u8>(buf, len, bs)), String_spare(buf, len, cap));
            full_borrow_split_m(k, String_vec_fbc(l, s.vec, cap, len, buf), mk_array::<u8>(buf, len, bs));
            full_borrow_into_frac_m(k, String_vec_fbc(l, s.vec, cap, len, buf));
            full_borrow_into_frac_m(k, mk_array::<u8>(buf, len, bs));
            full_borrow_into_frac_m(k, String_spare(buf, len, cap));
        }
    }
    close exists(String_share_info(s.vec, cap, len, buf, bs));
    close <String>.share(k, t, l);
    leak <String>.share(k, t, l);
}

lem String_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *String)
    req lifetime_inclusion(k1, k) == true &*& [_]String_share(k, t, l);
    ens [_]String_share(k1, t, l);
{
    open <String>.share(k, t, l);
    assert [_]exists(String_share_info(?v, ?cap, ?len, ?buf, ?bs));
    frac_borrow_mono(k, k1, String_vec_fbc(l, v, cap, len, buf));
    frac_borrow_mono(k, k1, mk_array::<u8>(buf, len, bs));
    frac_borrow_mono(k, k1, String_spare(buf, len, cap));
    close exists(String_share_info(v, cap, len, buf, bs));
    close <String>.share(k1, t, l);
    leak <String>.share(k1, t, l);
}

lem init_ref_String(p: *String)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]String_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]String_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open <String>.share(k, t, x);
    assert [_]exists(String_share_info(?v, ?cap, ?len, ?buf, ?bs));
    open_ref_init_perm_String(p);
    {
        pred R(;) = ref_initialized(&(*p).vec);
        {
            let klong = open_frac_borrow_strong_m(k, String_vec_fbc(x, v, cap, len, buf), q);
            open [?f]String_vec_fbc(x, v, cap, len, buf)();
            std::vec::init_ref_Vec(&(*p).vec);
            close [f/2]String_vec_fbc(p, v, cap, len, buf)();
            close scaledp(f/2, String_vec_fbc(p, v, cap, len, buf))();
            close R();
            {
                pred Ctx() =
                    ref_end_token(&(*p).vec, &(*x).vec, f/2) &*& [f/2](*x).vec |-> v &*&
                    [f/2]std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, cap, len, buf);
                close Ctx();
                close sep(scaledp(f/2, String_vec_fbc(p, v, cap, len, buf)), R)();
                produce_lem_ptr_chunk frac_borrow_convert_strong(Ctx, sep(scaledp(f/2, String_vec_fbc(p, v, cap, len, buf)), R), klong, f, String_vec_fbc(x, v, cap, len, buf))() {
                    open Ctx();
                    open sep(scaledp(f/2, String_vec_fbc(p, v, cap, len, buf)), R)();
                    open scaledp(f/2, String_vec_fbc(p, v, cap, len, buf))();
                    open [f/2]String_vec_fbc(p, v, cap, len, buf)();
                    open R();
                    std::vec::end_ref_Vec(&(*p).vec);
                    close [f]String_vec_fbc(x, v, cap, len, buf)();
                } {
                    close_frac_borrow_strong_m();
                    full_borrow_mono(klong, k, sep(scaledp(f/2, String_vec_fbc(p, v, cap, len, buf)), R));
                    full_borrow_split_m(k, scaledp(f/2, String_vec_fbc(p, v, cap, len, buf)), R);
                    full_borrow_into_frac_m(k, scaledp(f/2, String_vec_fbc(p, v, cap, len, buf)));
                    frac_borrow_implies_scaled(k, f/2, String_vec_fbc(p, v, cap, len, buf));
                    full_borrow_into_frac_m(k, R);
                }
            }
        }
        close exists(String_share_info(v, cap, len, buf, bs));
        close <String>.share(k, t, p);
        leak <String>.share(k, t, p);
        produce_lem_ptr_chunk implies_frac(R, ref_initialized_(p))() {
            open [?f1]R();
            close_ref_initialized_String(p, f1);
            close [f1]ref_initialized_::<String>(p)();
        } {
            produce_lem_ptr_chunk implies_frac(ref_initialized_(p), R)() {
                open [?f1]ref_initialized_::<String>(p)();
                open_ref_initialized_String(p);
                close [f1]R();
            } {
                frac_borrow_implies(k, R, ref_initialized_(p));
            }
        }
    }
}

lem String_sync(t1: thread_id_t)
    req [_]String_share(?k, ?t0, ?l);
    ens [_]String_share(k, t1, l);
{
    open <String>.share(k, t0, l);
    assert [_]exists(String_share_info(?v, ?cap, ?len, ?buf, ?bs));
    close exists(String_share_info(v, cap, len, buf, bs));
    close <String>.share(k, t1, l);
    leak <String>.share(k, t1, l);
}

// A shared reference to the vec field, made by as_str (a tail expression cannot be followed by ghost code). The caller ends it.
pred String_vec_ref(x: *std::vec::Vec<u8, std::alloc::Global>, p: *std::vec::Vec<u8, std::alloc::Global>, f: real) =
    ref_end_token(p, x, f/2);

lem String_vec_ref_end(x: *std::vec::Vec<u8, std::alloc::Global>)
    req String_vec_ref(x, ?p, ?f) &*& [f/2](*p |-> ?v) &*& ref_initialized(p);
    ens [f/2](*x |-> v);
{
    open String_vec_ref(x, p, f);
    std::vec::end_ref_Vec(p);
}

// S9 (TRUSTED; listed in README.md).
// Used only in deref's safety_proof. It works around a VeriFast gap: the generated contract for &self does not carry ref_initialized_.
// Body `{ assume(false); }` is VeriFast's form for a trusted lemma in a .rs file.
    // TRUSTED S9: a String share comes with the evidence that the reference was made.
    lem String_share_ref_initialized(k: lifetime_t, p: *String)
        req [_]String_share(k, ?t, p);
        ens [_]frac_borrow(k, ref_initialized_(p));
    { assume(false); }

// UTF-8 facts (proved here, not trusted). Splitting valid UTF-8 at a char boundary gives valid halves; joining valid
// UTF-8 gives valid UTF-8. The empty `if i < k { }` branches make the prover record `i >= k` on the other path.
lem utf8_split(bs: list<u8>, i: i32)
    req is_valid_utf8(bs) == true &*& is_char_boundary(bs, i) == true;
    ens is_valid_utf8(take(i, bs)) == true &*& is_valid_utf8(drop(i, bs)) == true;
{
    match bs {
        nil => {}
        cons(b0, r0) => {
            if i == 0 {
            } else if b0 <= 0x7F {
                utf8_split(r0, i - 1);
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        assert is_utf8_tail(b1) == true;
                        if i < 2 { }
                        assert length(bs) == length(r1) + 2;
                        if b0 <= 0xDF {
                            if i < 3 { assert i == 2; }
                            else if i == length(bs) { }
                            else { assert nth(i, bs) == nth(i - 2, r1); }
                            utf8_split(r1, i - 2);
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if i < 3 { }
                                    assert length(bs) == length(r2) + 3;
                                    if b0 <= 0xEF {
                                        if i < 4 { assert i == 3; }
                                        else if i == length(bs) { }
                                        else { assert nth(i, bs) == nth(i - 3, r2); }
                                        utf8_split(r2, i - 3);
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => {
                                                if i < 4 { }
                                                assert length(bs) == length(r3) + 4;
                                                if i < 5 { assert i == 4; }
                                                else if i == length(bs) { }
                                                else { assert nth(i, bs) == nth(i - 4, r3); }
                                                utf8_split(r3, i - 4);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

lem utf8_append(xs: list<u8>, ys: list<u8>)
    req is_valid_utf8(xs) == true &*& is_valid_utf8(ys) == true;
    ens is_valid_utf8(append(xs, ys)) == true;
{
    match xs {
        nil => {}
        cons(b0, r0) => {
            if b0 <= 0x7F {
                utf8_append(r0, ys);
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                            utf8_append(r1, ys);
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                        utf8_append(r2, ys);
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => {
                                                utf8_append(r3, ys);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// For `remove`: if `i` is a char boundary, what follows it is valid UTF-8 (the boundary fact arrives inside one expression).
lem utf8_drop_if_boundary(bs: list<u8>, i: i32)
    req is_valid_utf8(bs) == true;
    ens is_char_boundary(bs, i) != true || is_valid_utf8(drop(i, bs)) == true;
{
    if is_char_boundary(bs, i) { utf8_split(bs, i); }
}

// For `remove`: half of a byte array, and the other half split at `i`, give the whole array back.
lem array_halves_join(p: *u8, i: i32)
    req [1/2]p[..i] |-> ?xs &*& [1/2](p + i)[..?m] |-> ?ys &*& [1/2]p[..i + m] |-> ?vs &*& xs == take(i, vs) &*& ys == drop(i, vs);
    ens p[..i + m] |-> vs;
{
    array_split(p, i);
    array_join(p);
}

// For `remove`: the first char of non-empty valid UTF-8 fits, and the bytes after it are valid UTF-8.
lem utf8_first(bs: list<u8>)
    req is_valid_utf8(bs) == true &*& bs != [];
    ens utf8_seq_len(head(bs)) <= length(bs) &*& is_valid_utf8(drop(utf8_seq_len(head(bs)), bs)) == true;
{
    match bs {
        nil => {}
        cons(b0, r0) => {
            if b0 <= 0x7F {
            } else {
                match r0 {
                    nil => {}
                    cons(b1, r1) => {
                        if b0 <= 0xDF {
                        } else {
                            match r1 {
                                nil => {}
                                cons(b2, r2) => {
                                    if b0 <= 0xEF {
                                    } else {
                                        match r2 {
                                            nil => {}
                                            cons(b3, r3) => {}
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

// Inserting valid UTF-8 at a char boundary of valid UTF-8 gives valid UTF-8.
lem utf8_insert(bs: list<u8>, i: i32, cs: list<u8>)
    req is_valid_utf8(bs) == true &*& is_char_boundary(bs, i) == true &*& is_valid_utf8(cs) == true;
    ens is_valid_utf8(append(take(i, bs), append(cs, drop(i, bs)))) == true;
{
    utf8_split(bs, i);
    utf8_append(cs, drop(i, bs));
    utf8_append(take(i, bs), append(cs, drop(i, bs)));
}

// ---- String::retain (Ch10) ----

// R2 (TRUSTED; listed in README.md). While `retain` runs, the String's buffer may hold bytes that are not
// valid UTF-8 (between the kept prefix and the unread tail). `retain` still reaches it through `Deref`/`DerefMut`, whose
// bodies call `str::from_utf8_unchecked(_mut)`. Their specs below accept such bytes only with this permit, which only
// `String_retain_permit_create` makes, and which only `String::retain` calls. The results claim no validity, so every use
// that needs valid UTF-8 (e.g. `chars`) must still prove it.
pred String_retain_permit(buf: *u8);

lem String_retain_permit_create(buf: *u8)
    req true;
    ens String_retain_permit(buf);
{ assume(false); }

// The first byte of non-empty valid UTF-8 is not a continuation byte.
lem utf8_head_not_tail(bs: list<u8>)
    req is_valid_utf8(bs) == true &*& bs != [];
    ens !is_utf8_tail(head(bs));
{
    match bs {
        nil => {}
        cons(b0, r0) => {
            if b0 <= 0x7F {} else { match r0 { nil => {} cons(b1, r1) => {} } }
        }
    }
}


// The guard of `retain`. Its `own` holds the String's vec, all of the buffer, and the invariant that the bytes before
// `idx - del_bytes` (the chars kept so far) are valid UTF-8. Its `drop` sets the length to `idx - del_bytes`.
pred<'a> <String::retain::SetLenOnDrop<'a>>.own(t, g) =
    (*g.s).vec |-> ?v &*& std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, ?cap, ?len, ?buf) &*&
    buf[..len] |-> ?bs &*& buf[len..cap] |-> _ &*&
    g.del_bytes <= g.idx &*& g.idx <= len &*& is_valid_utf8(take(g.idx - g.del_bytes, bs)) == true;

lem String::retain::SetLenOnDrop_own_mono<'a0, 'a1>()
    req String::retain::SetLenOnDrop_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens String::retain::SetLenOnDrop_own::<'a1>(t, String::retain::SetLenOnDrop::<'a1> { s: v.s, idx: upcast(v.idx), del_bytes: upcast(v.del_bytes) });
{
    open String::retain::SetLenOnDrop_own::<'a0>(t, v);
    upcast_usize(v.idx);
    upcast_usize(v.del_bytes);
    close String::retain::SetLenOnDrop_own::<'a1>(t, String::retain::SetLenOnDrop::<'a1> { s: v.s, idx: upcast(v.idx), del_bytes: upcast(v.del_bytes) });
}

@*/

/// A possible error value when converting a `String` from a UTF-8 byte vector.
///
/// This type is the error type for the [`from_utf8`] method on [`String`]. It
/// is designed in such a way to carefully avoid reallocations: the
/// [`into_bytes`] method will give back the byte vector that was used in the
/// conversion attempt.
///
/// [`from_utf8`]: String::from_utf8
/// [`into_bytes`]: FromUtf8Error::into_bytes
///
/// The [`Utf8Error`] type provided by [`std::str`] represents an error that may
/// occur when converting a slice of [`u8`]s to a [`&str`]. In this sense, it's
/// an analogue to `FromUtf8Error`, and you can get one from a `FromUtf8Error`
/// through the [`utf8_error`] method.
///
/// [`Utf8Error`]: str::Utf8Error "std::str::Utf8Error"
/// [`std::str`]: core::str "std::str"
/// [`&str`]: prim@str "&str"
/// [`utf8_error`]: FromUtf8Error::utf8_error
///
/// # Examples
///
/// ```
/// // some invalid bytes, in a vector
/// let bytes = vec![0, 159];
///
/// let value = String::from_utf8(bytes);
///
/// assert!(value.is_err());
/// assert_eq!(vec![0, 159], value.unwrap_err().into_bytes());
/// ```
#[stable(feature = "rust1", since = "1.0.0")]
#[cfg_attr(not(no_global_oom_handling), derive(Clone))]
#[derive(Debug, PartialEq, Eq)]
pub struct FromUtf8Error {
    bytes: Vec<u8>,
    error: Utf8Error,
}

/// A possible error value when converting a `String` from a UTF-16 byte slice.
///
/// This type is the error type for the [`from_utf16`] method on [`String`].
///
/// [`from_utf16`]: String::from_utf16
///
/// # Examples
///
/// ```
/// // 𝄞mu<invalid>ic
/// let v = &[0xD834, 0xDD1E, 0x006d, 0x0075,
///           0xD800, 0x0069, 0x0063];
///
/// assert!(String::from_utf16(v).is_err());
/// ```
#[stable(feature = "rust1", since = "1.0.0")]
#[derive(Debug)]
pub struct FromUtf16Error {
    kind: FromUtf16ErrorKind,
}

#[cfg_attr(no_global_oom_handling, expect(dead_code))]
#[derive(Clone, PartialEq, Eq, Debug)]
enum FromUtf16ErrorKind {
    LoneSurrogate,
    OddBytes,
}

impl String {
    /// Creates a new empty `String`.
    ///
    /// Given that the `String` is empty, this will not allocate any initial
    /// buffer. While that means that this initial operation is very
    /// inexpensive, it may cause excessive allocation later when you add
    /// data. If you have an idea of how much data the `String` will hold,
    /// consider the [`with_capacity`] method to prevent excessive
    /// re-allocation.
    ///
    /// [`with_capacity`]: String::with_capacity
    ///
    /// # Examples
    ///
    /// ```
    /// let s = String::new();
    /// ```
    #[inline]
    #[rustc_const_stable(feature = "const_string_new", since = "1.39.0")]
    #[rustc_diagnostic_item = "string_new"]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[must_use]
    pub const fn new() -> String {
        String { vec: Vec::new() }
    }

    /// Creates a new empty `String` with at least the specified capacity.
    ///
    /// `String`s have an internal buffer to hold their data. The capacity is
    /// the length of that buffer, and can be queried with the [`capacity`]
    /// method. This method creates an empty `String`, but one with an initial
    /// buffer that can hold at least `capacity` bytes. This is useful when you
    /// may be appending a bunch of data to the `String`, reducing the number of
    /// reallocations it needs to do.
    ///
    /// [`capacity`]: String::capacity
    ///
    /// If the given capacity is `0`, no allocation will occur, and this method
    /// is identical to the [`new`] method.
    ///
    /// [`new`]: String::new
    ///
    /// # Panics
    ///
    /// Panics if the capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::with_capacity(10);
    ///
    /// // The String contains no chars, even though it has capacity for more
    /// assert_eq!(s.len(), 0);
    ///
    /// // These are all done without reallocating...
    /// let cap = s.capacity();
    /// for _ in 0..10 {
    ///     s.push('a');
    /// }
    ///
    /// assert_eq!(s.capacity(), cap);
    ///
    /// // ...but this may make the string reallocate
    /// s.push('a');
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[must_use]
    pub fn with_capacity(capacity: usize) -> String
    //@ req true;
    //@ ens std::vec::Vec::<u8, std::alloc::Global>(result.vec, _, []);
    /*@
    safety_proof {
        let result = call();
        close <String>.own(_t, result);
    }
    @*/
    {
        String { vec: Vec::with_capacity(capacity) }
    }

    /// Creates a new empty `String` with at least the specified capacity.
    ///
    /// # Errors
    ///
    /// Returns [`Err`] if the capacity exceeds `isize::MAX` bytes,
    /// or if the memory allocator reports failure.
    ///
    #[inline]
    #[unstable(feature = "try_with_capacity", issue = "91913")]
    pub fn try_with_capacity(capacity: usize) -> Result<String, TryReserveError> {
        Ok(String { vec: Vec::try_with_capacity(capacity)? })
    }

    /// Converts a vector of bytes to a `String`.
    ///
    /// A string ([`String`]) is made of bytes ([`u8`]), and a vector of bytes
    /// ([`Vec<u8>`]) is made of bytes, so this function converts between the
    /// two. Not all byte slices are valid `String`s, however: `String`
    /// requires that it is valid UTF-8. `from_utf8()` checks to ensure that
    /// the bytes are valid UTF-8, and then does the conversion.
    ///
    /// If you are sure that the byte slice is valid UTF-8, and you don't want
    /// to incur the overhead of the validity check, there is an unsafe version
    /// of this function, [`from_utf8_unchecked`], which has the same behavior
    /// but skips the check.
    ///
    /// This method will take care to not copy the vector, for efficiency's
    /// sake.
    ///
    /// If you need a [`&str`] instead of a `String`, consider
    /// [`str::from_utf8`].
    ///
    /// The inverse of this method is [`into_bytes`].
    ///
    /// # Errors
    ///
    /// Returns [`Err`] if the slice is not UTF-8 with a description as to why the
    /// provided bytes are not UTF-8. The vector you moved in is also included.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // some bytes, in a vector
    /// let sparkle_heart = vec![240, 159, 146, 150];
    ///
    /// // We know these bytes are valid, so we'll use `unwrap()`.
    /// let sparkle_heart = String::from_utf8(sparkle_heart).unwrap();
    ///
    /// assert_eq!("💖", sparkle_heart);
    /// ```
    ///
    /// Incorrect bytes:
    ///
    /// ```
    /// // some invalid bytes, in a vector
    /// let sparkle_heart = vec![0, 159, 146, 150];
    ///
    /// assert!(String::from_utf8(sparkle_heart).is_err());
    /// ```
    ///
    /// See the docs for [`FromUtf8Error`] for more details on what you can do
    /// with this error.
    ///
    /// [`from_utf8_unchecked`]: String::from_utf8_unchecked
    /// [`Vec<u8>`]: crate::vec::Vec "Vec"
    /// [`&str`]: prim@str "&str"
    /// [`into_bytes`]: String::into_bytes
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_diagnostic_item = "string_from_utf8"]
    pub fn from_utf8(vec: Vec<u8>) -> Result<String, FromUtf8Error> {
        match str::from_utf8(&vec) {
            Ok(..) => Ok(String { vec }),
            Err(e) => Err(FromUtf8Error { bytes: vec, error: e }),
        }
    }

    /// Converts a slice of bytes to a string, including invalid characters.
    ///
    /// Strings are made of bytes ([`u8`]), and a slice of bytes
    /// ([`&[u8]`][byteslice]) is made of bytes, so this function converts
    /// between the two. Not all byte slices are valid strings, however: strings
    /// are required to be valid UTF-8. During this conversion,
    /// `from_utf8_lossy()` will replace any invalid UTF-8 sequences with
    /// [`U+FFFD REPLACEMENT CHARACTER`][U+FFFD], which looks like this: �
    ///
    /// [byteslice]: prim@slice
    /// [U+FFFD]: char::REPLACEMENT_CHARACTER
    ///
    /// If you are sure that the byte slice is valid UTF-8, and you don't want
    /// to incur the overhead of the conversion, there is an unsafe version
    /// of this function, [`from_utf8_unchecked`], which has the same behavior
    /// but skips the checks.
    ///
    /// [`from_utf8_unchecked`]: String::from_utf8_unchecked
    ///
    /// This function returns a [`Cow<'a, str>`]. If our byte slice is invalid
    /// UTF-8, then we need to insert the replacement characters, which will
    /// change the size of the string, and hence, require a `String`. But if
    /// it's already valid UTF-8, we don't need a new allocation. This return
    /// type allows us to handle both cases.
    ///
    /// [`Cow<'a, str>`]: crate::borrow::Cow "borrow::Cow"
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // some bytes, in a vector
    /// let sparkle_heart = vec![240, 159, 146, 150];
    ///
    /// let sparkle_heart = String::from_utf8_lossy(&sparkle_heart);
    ///
    /// assert_eq!("💖", sparkle_heart);
    /// ```
    ///
    /// Incorrect bytes:
    ///
    /// ```
    /// // some invalid bytes
    /// let input = b"Hello \xF0\x90\x80World";
    /// let output = String::from_utf8_lossy(input);
    ///
    /// assert_eq!("Hello �World", output);
    /// ```
    #[must_use]
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn from_utf8_lossy(v: &[u8]) -> Cow<'_, str> {
        let mut iter = v.utf8_chunks();

        let Some(chunk) = iter.next() else {
            return Cow::Borrowed("");
        };
        let first_valid = chunk.valid();
        if chunk.invalid().is_empty() {
            debug_assert_eq!(first_valid.len(), v.len());
            return Cow::Borrowed(first_valid);
        }

        const REPLACEMENT: &str = "\u{FFFD}";

        let mut res = String::with_capacity(v.len());
        res.push_str(first_valid);
        res.push_str(REPLACEMENT);

        for chunk in iter {
            res.push_str(chunk.valid());
            if !chunk.invalid().is_empty() {
                res.push_str(REPLACEMENT);
            }
        }

        Cow::Owned(res)
    }

    /// Converts a [`Vec<u8>`] to a `String`, substituting invalid UTF-8
    /// sequences with replacement characters.
    ///
    /// See [`from_utf8_lossy`] for more details.
    ///
    /// [`from_utf8_lossy`]: String::from_utf8_lossy
    ///
    /// Note that this function does not guarantee reuse of the original `Vec`
    /// allocation.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // some bytes, in a vector
    /// let sparkle_heart = vec![240, 159, 146, 150];
    ///
    /// let sparkle_heart = String::from_utf8_lossy_owned(sparkle_heart);
    ///
    /// assert_eq!(String::from("💖"), sparkle_heart);
    /// ```
    ///
    /// Incorrect bytes:
    ///
    /// ```
    /// // some invalid bytes
    /// let input: Vec<u8> = b"Hello \xF0\x90\x80World".into();
    /// let output = String::from_utf8_lossy_owned(input);
    ///
    /// assert_eq!(String::from("Hello �World"), output);
    /// ```
    #[must_use]
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "string_from_utf8_lossy_owned", since = "1.99.0")]
    pub fn from_utf8_lossy_owned(v: Vec<u8>) -> String {
        if let Cow::Owned(string) = String::from_utf8_lossy(&v) {
            string
        } else {
            // SAFETY: `String::from_utf8_lossy`'s contract ensures that if
            // it returns a `Cow::Borrowed`, it is a valid UTF-8 string.
            // Otherwise, it returns a new allocation of an owned `String`, with
            // replacement characters for invalid sequences, which is returned
            // above.
            unsafe { String::from_utf8_unchecked(v) }
        }
    }

    /// Decode a native endian UTF-16–encoded vector `v` into a `String`,
    /// returning [`Err`] if `v` contains any invalid data.
    ///
    /// # Examples
    ///
    /// ```
    /// // 𝄞music
    /// let v = &[0xD834, 0xDD1E, 0x006d, 0x0075,
    ///           0x0073, 0x0069, 0x0063];
    /// assert_eq!(String::from("𝄞music"),
    ///            String::from_utf16(v).unwrap());
    ///
    /// // 𝄞mu<invalid>ic
    /// let v = &[0xD834, 0xDD1E, 0x006d, 0x0075,
    ///           0xD800, 0x0069, 0x0063];
    /// assert!(String::from_utf16(v).is_err());
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn from_utf16(v: &[u16]) -> Result<String, FromUtf16Error>
    // The elided lifetime of `v` is `'__669` in VeriFast (an anonymous late-bound lifetime, named by rustc's item index).
    //@ req thread_token(?t) &*& [?q]lifetime_token('__669) &*& [_](<[u16]>.share('__669, t, v));
    //@ ens thread_token(t) &*& [q]lifetime_token('__669) &*& match result { Result::Ok(s) => <String>.own(t, s), Result::Err(e) => true };
    /*@
    safety_proof {
        let result = call();
        match result {
            Result::Ok(s) => {}
            Result::Err(e) => { close <FromUtf16Error>.own(_t, e); }
        }
        close <std::result::Result<String, FromUtf16Error>>.own(_t, result);
    }
    @*/
    {
        //@ efb_from_share_u16('__669, t, v);
        //@ close std::slice::slice_alive::<u16>(v as *u16, v.len(), std::slice::SliceShared('__669, t, q/2));
        Self::from_utf16_units/*@::<std::iter::Cloned<std::slice::Iter<'__669, u16>>>@*/(v.iter/*@::<u16, '__669>@*/() /*@ |it| {
            open std::slice::slice_alive::<u16>(_, _, _);
            std::slice::iter_own_from_share::<'__669, u16>(it);
        } @*/ .cloned() /*@ |c| { close std::iter::Cloned_own::<std::slice::Iter<'__669, u16>>(t, c); } @*/, v.len())
    }

    /// Decodes an iterator of UTF-16 code units into a `String`, returning
    /// [`Err`] on the first lone surrogate. `capacity` should be the number of
    /// code units, which is used to preallocate the output buffer.
    // This isn't done via collect::<Result<_, _>>() for performance reasons.
    // FIXME: the function can be simplified again when #48994 is closed.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    fn from_utf16_units(
        units: impl Iterator<Item = u16>,
        capacity: usize,
    ) -> Result<String, FromUtf16Error>
    //@ req thread_token(?t) &*& <Impl$0>.own(t, units);
    //@ ens thread_token(t) &*& match result { Result::Ok(s) => <String>.own(t, s), Result::Err(e) => true };
    /*@
    safety_proof {
        let result = call();
        match result {
            Result::Ok(s) => {}
            Result::Err(e) => { close <FromUtf16Error>.own(_t, e); }
        }
        close <std::result::Result<String, FromUtf16Error>>.own(_t, result);
    }
    @*/
    {
        let mut ret = String::with_capacity(capacity);
        //@ close <String>.own(t, ret);
        //@ close_points_to(&ret);
        for c in char::decode_utf16(units) {
            /*@
            req thread_token(t) &*& iter |-> ?it &*& <std::char::DecodeUtf16<Impl$0> >.own(t, it) &*&
                ret |-> ?r &*& <String>.own(t, r);
            ens thread_token(t) &*& iter |-> _ &*& ret |-> ?r1 &*& <String>.own(t, r1);
            @*/
            let Ok(c) = c else {
                //@ leave_loop();
                return Err(FromUtf16Error { kind: FromUtf16ErrorKind::LoneSurrogate });
            };
            ret.push(c);
        }
        //@ open_points_to(&ret);
        Ok(ret)
    }

    /// Decode a native endian UTF-16–encoded slice `v` into a `String`,
    /// replacing invalid data with [the replacement character (`U+FFFD`)][U+FFFD].
    ///
    /// Unlike [`from_utf8_lossy`] which returns a [`Cow<'a, str>`],
    /// `from_utf16_lossy` returns a `String` since the UTF-16 to UTF-8
    /// conversion requires a memory allocation.
    ///
    /// [`from_utf8_lossy`]: String::from_utf8_lossy
    /// [`Cow<'a, str>`]: crate::borrow::Cow "borrow::Cow"
    /// [U+FFFD]: char::REPLACEMENT_CHARACTER
    ///
    /// # Examples
    ///
    /// ```
    /// // 𝄞mus<invalid>ic<invalid>
    /// let v = &[0xD834, 0xDD1E, 0x006d, 0x0075,
    ///           0x0073, 0xDD1E, 0x0069, 0x0063,
    ///           0xD834];
    ///
    /// assert_eq!(String::from("𝄞mus\u{FFFD}ic\u{FFFD}"),
    ///            String::from_utf16_lossy(v));
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[must_use]
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn from_utf16_lossy(v: &[u16]) -> String
    // The elided lifetime of `v` is `'__670` in VeriFast (an anonymous late-bound lifetime, named by rustc's item index).
    //@ req thread_token(?t) &*& [?q]lifetime_token('__670) &*& [_](<[u16]>.share('__670, t, v));
    //@ ens thread_token(t) &*& [q]lifetime_token('__670) &*& <String>.own(t, result);
    {
        //@ efb_from_share_u16('__670, t, v);
        //@ close std::slice::slice_alive::<u16>(v as *u16, v.len(), std::slice::SliceShared('__670, t, q/2));
        //@ close_closure_own::<{closure 0}>(t);
        //@ std::iter::closure_is_verified::<{closure 0}>();
        char::decode_utf16(v.iter/*@::<u16, '__670>@*/() /*@ |it| {
            open std::slice::slice_alive::<u16>(_, _, _);
            std::slice::iter_own_from_share::<'__670, u16>(it);
        } @*/ .cloned() /*@ |c| { close std::iter::Cloned_own::<std::slice::Iter<'__670, u16>>(t, c); } @*/,)
            .map(|r| {
                //@ close char_own(_t, 0xFFFD as char);
                r.unwrap_or(char::REPLACEMENT_CHARACTER)
            })
            .collect()
    }

    /// Decode a UTF-16LE–encoded vector `v` into a `String`,
    /// returning [`Err`] if `v` contains any invalid data.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // 𝄞music
    /// let v = &[0x34, 0xD8, 0x1E, 0xDD, 0x6d, 0x00, 0x75, 0x00,
    ///           0x73, 0x00, 0x69, 0x00, 0x63, 0x00];
    /// assert_eq!(String::from("𝄞music"),
    ///            String::from_utf16le(v).unwrap());
    ///
    /// // 𝄞mu<invalid>ic
    /// let v = &[0x34, 0xD8, 0x1E, 0xDD, 0x6d, 0x00, 0x75, 0x00,
    ///           0x00, 0xD8, 0x69, 0x00, 0x63, 0x00];
    /// assert!(String::from_utf16le(v).is_err());
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "str_from_utf16_endian", since = "1.98.0")]
    pub fn from_utf16le(v: &[u8]) -> Result<String, FromUtf16Error>
    // The elided lifetime of `v` is `'__671` in VeriFast (an anonymous late-bound lifetime, named by rustc's item index).
    //@ req thread_token(?t) &*& [?q]lifetime_token('__671) &*& [_](<[u8]>.share('__671, t, v));
    //@ ens thread_token(t) &*& [q]lifetime_token('__671) &*& match result { Result::Ok(s) => <String>.own(t, s), Result::Err(e) => true };
    /*@
    safety_proof {
        let result = call();
        match result {
            Result::Ok(s) => {}
            Result::Err(e) => { close <FromUtf16Error>.own(_t, e); }
        }
        close <std::result::Result<String, FromUtf16Error>>.own(_t, result);
    }
    @*/
    {
        //@ std::slice::slice_share_length_nonneg::<u8>('__671, t, v);
        //@ open [_]slice_share::<u8>()('__671, t, v);
        //@ let p = v as *u8;
        //@ lend_bytes('__671, t, p, v.len(), q/2);
        let (chunks, []) = v.as_chunks::<2>() else {
            //@ end_lend_bytes(p);
            return Err(FromUtf16Error { kind: FromUtf16ErrorKind::OddBytes });
        };
        //@ chunks_size_fact(p, v.len(), chunks.len());
        //@ end_lend_bytes(p);
        //@ std::slice::share_u8_as_chunks2('__671, t, v, chunks);
        //@ std::slice::elems_frac_borrowed_from_array_share_u8('__671, t, p, v.len());
        //@ efb_take::<u8>('__671, p, v.len(), 2 * chunks.len());
        //@ efb_pairs('__671, chunks as *[u8; 2], chunks.len());
        //@ lend_bytes('__671, t, p, v.len(), q/2);
        // SAFETY: The aligned part of `v` can be transmuted into a valid u16 slice.
        match (cfg!(target_endian = "little"), unsafe { v.align_to::<u16>() /*@ |r| {
            assert std::slice::u16_view::<u8, u16>(?mp, ?mn, ?mbs, ?mws, ?f);
            assert [f](r.0 as *u8)[..r.0.len()] |-> ?b0;
            std::slice::u16s_to_u8s(r.1 as *u16, r.1.len());
            assert bytes_lent(_, _, p, _, ?vs0, _, _);
            if v.len() == 0 {
                // An empty slice at an odd address: std gives dangling empty parts (S19 then says nothing of their addresses).
                open [f]array::<u8>(r.0 as *u8, _, _);
                open [f]array::<u8>(r.1 as *u8, _, _);
                open [f]array::<u8>(r.2 as *u8, _, _);
                match vs0 { nil => {} cons(b, bs) => {} }
                close [f]array::<u8>(p, 0, nil);
                end_lend_bytes(p);
                close array_share::<u16>('__671, t, r.1 as *u16, 0);
                close slice_share::<u16>()('__671, t, r.1);
                leak slice_share::<u16>()('__671, t, r.1);
            } else {
                join3_frac(p, r.0.len(), r.0.len() + 2 * r.1.len(), v.len(), vs0);
                end_lend_bytes(p);
                std::slice::share_u8_middle_as_u16('__671, t, v, r.1, r.0.len());
            }
        } @*/ }) {
            (true, ([], v, [])) => Self::from_utf16/*@::<'__671>@*/(v),
            _ => {
                //@ close std::slice::slice_alive::<[u8; 2]>(chunks as *[u8; 2], chunks.len(), std::slice::SliceShared('__671, t, q/2));
                Self::from_utf16_units(chunks.iter/*@::<[u8; 2], '__671>@*/() /*@ |it| {
                    open std::slice::slice_alive::<[u8; 2]>(_, _, _);
                    std::slice::iter_own_from_share::<'__671, [u8; 2]>(it);
                } @*/ .copied().map(u16::from_le_bytes), chunks.len())
            }
        }
    }

    /// Decode a UTF-16LE–encoded slice `v` into a `String`, replacing
    /// invalid data with [the replacement character (`U+FFFD`)][U+FFFD].
    ///
    /// Unlike [`from_utf8_lossy`] which returns a [`Cow<'a, str>`],
    /// `from_utf16le_lossy` returns a `String` since the UTF-16 to UTF-8
    /// conversion requires a memory allocation.
    ///
    /// [`from_utf8_lossy`]: String::from_utf8_lossy
    /// [`Cow<'a, str>`]: crate::borrow::Cow "borrow::Cow"
    /// [U+FFFD]: char::REPLACEMENT_CHARACTER
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // 𝄞mus<invalid>ic<invalid>
    /// let v = &[0x34, 0xD8, 0x1E, 0xDD, 0x6d, 0x00, 0x75, 0x00,
    ///           0x73, 0x00, 0x1E, 0xDD, 0x69, 0x00, 0x63, 0x00,
    ///           0x34, 0xD8];
    ///
    /// assert_eq!(String::from("𝄞mus\u{FFFD}ic\u{FFFD}"),
    ///            String::from_utf16le_lossy(v));
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "str_from_utf16_endian", since = "1.98.0")]
    pub fn from_utf16le_lossy(v: &[u8]) -> String
    // The elided lifetime of `v` is `'__672` in VeriFast (an anonymous late-bound lifetime, named by rustc's item index).
    //@ req thread_token(?t) &*& [?q]lifetime_token('__672) &*& [_](<[u8]>.share('__672, t, v));
    //@ ens thread_token(t) &*& [q]lifetime_token('__672) &*& <String>.own(t, result);
    {
        //@ std::slice::slice_share_length_nonneg::<u8>('__672, t, v);
        //@ open [_]slice_share::<u8>()('__672, t, v);
        //@ let p = v as *u8;
        //@ lend_bytes('__672, t, p, v.len(), q/2);
        // SAFETY: The aligned part of `v` can be transmuted into a valid u16 slice.
        match (cfg!(target_endian = "little"), unsafe { v.align_to::<u16>() /*@ |r| {
            assert std::slice::u16_view::<u8, u16>(?mp, ?mn, ?mbs, ?mws, ?f);
            assert [f](r.0 as *u8)[..r.0.len()] |-> ?b0;
            std::slice::u16s_to_u8s(r.1 as *u16, r.1.len());
            assert bytes_lent(_, _, p, _, ?vs0, _, _);
            if v.len() == 0 {
                // An empty slice at an odd address: std gives dangling empty parts (S19 then says nothing of their addresses).
                open [f]array::<u8>(r.0 as *u8, _, _);
                open [f]array::<u8>(r.1 as *u8, _, _);
                open [f]array::<u8>(r.2 as *u8, _, _);
                match vs0 { nil => {} cons(b, bs) => {} }
                close [f]array::<u8>(p, 0, nil);
                end_lend_bytes(p);
                close array_share::<u16>('__672, t, r.1 as *u16, 0);
                close slice_share::<u16>()('__672, t, r.1);
                leak slice_share::<u16>()('__672, t, r.1);
            } else {
                join3_frac(p, r.0.len(), r.0.len() + 2 * r.1.len(), v.len(), vs0);
                end_lend_bytes(p);
                std::slice::share_u8_middle_as_u16('__672, t, v, r.1, r.0.len());
            }
            if r.0.len() == 0 && r.2.len() == 1 {
                // The arm `[_remainder]` makes a reference to the last byte: prepare it from the byte's share.
                array_share_elem_u8('__672, t, p, v.len(), v.len() - 1);
                produce_type_interp::<u8>();
                let r0 = precreate_ref(r.2 as *u8);
                init_ref_share::<u8>('__672, t, r0);
                leak type_interp::<u8>();
                let fr = open_frac_borrow('__672, ref_initialized_(r0), q/4);
                open [fr]ref_initialized_::<u8>(r0)();
            }
        } @*/ }) {
            (true, ([], v, [])) => Self::from_utf16_lossy/*@::<'__672>@*/(v),
            (true, ([], v, [_remainder])) => {
                //@ assert [?fr]ref_initialized::<u8>(?r0) &*& close_frac_borrow_token(fr, _, _, _);
                //@ close [fr]ref_initialized_::<u8>(r0)();
                //@ close_frac_borrow(fr, ref_initialized_(r0));
                Self::from_utf16_lossy/*@::<'__672>@*/(v) + "\u{FFFD}"
            }
            _ => {
                //@ lend_bytes('__672, t, p, v.len(), q/2);
                let (chunks, remainder) = v.as_chunks::<2>();
                //@ chunks_size_fact(p, v.len(), chunks.len());
                //@ end_lend_bytes(p);
                //@ std::slice::share_u8_as_chunks2('__672, t, v, chunks);
                //@ std::slice::elems_frac_borrowed_from_array_share_u8('__672, t, p, v.len());
                //@ efb_take::<u8>('__672, p, v.len(), 2 * chunks.len());
                //@ efb_pairs('__672, chunks as *[u8; 2], chunks.len());
                //@ close std::slice::slice_alive::<[u8; 2]>(chunks as *[u8; 2], chunks.len(), std::slice::SliceShared('__672, t, q/2));
                //@ close_closure_own::<{closure 0}>(t);
                //@ std::iter::closure_is_verified::<{closure 0}>();
                let string = char::decode_utf16(chunks.iter/*@::<[u8; 2], '__672>@*/() /*@ |it| {
                    open std::slice::slice_alive::<[u8; 2]>(_, _, _);
                    std::slice::iter_own_from_share::<'__672, [u8; 2]>(it);
                } @*/ .copied().map(u16::from_le_bytes))
                    .map(|r| {
                        //@ close char_own(_t, 0xFFFD as char);
                        r.unwrap_or(char::REPLACEMENT_CHARACTER)
                    })
                    .collect();
                //@ array_share_drop_u8('__672, t, p, v.len(), 2 * chunks.len());
                //@ lend_bytes('__672, t, p + 2 * chunks.len(), remainder.len(), q/4);
                //@ assert [?fr](p + 2 * chunks.len())[..remainder.len()] |-> ?rvs;
                /*@
                if remainder.len() != 0 {
                    close [fr]std::slice::elems_or_empty::<u8>(remainder as *u8, remainder.len(), rvs);
                    close std::slice::slice_alive::<u8>(remainder as *u8, remainder.len(), std::slice::SliceRead(fr, rvs));
                } else {
                    close [fr]std::slice::elems_or_empty::<u8>(remainder as *u8, 0, nil);
                    close std::slice::slice_alive::<u8>(remainder as *u8, remainder.len(), std::slice::SliceRead(fr, nil));
                }
                @*/
                if remainder.is_empty() {
                    //@ open std::slice::slice_alive::<u8>(_, _, _);
                    //@ open [fr]std::slice::elems_or_empty::<u8>(_, _, _);
                    //@ end_lend_bytes(p + 2 * chunks.len());
                    string
                } else {
                    //@ open std::slice::slice_alive::<u8>(_, _, _);
                    //@ open [fr]std::slice::elems_or_empty::<u8>(_, _, _);
                    //@ end_lend_bytes(p + 2 * chunks.len());
                    string + "\u{FFFD}"
                }
            }
        }
    }

    /// Decode a UTF-16BE–encoded vector `v` into a `String`,
    /// returning [`Err`] if `v` contains any invalid data.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // 𝄞music
    /// let v = &[0xD8, 0x34, 0xDD, 0x1E, 0x00, 0x6d, 0x00, 0x75,
    ///           0x00, 0x73, 0x00, 0x69, 0x00, 0x63];
    /// assert_eq!(String::from("𝄞music"),
    ///            String::from_utf16be(v).unwrap());
    ///
    /// // 𝄞mu<invalid>ic
    /// let v = &[0xD8, 0x34, 0xDD, 0x1E, 0x00, 0x6d, 0x00, 0x75,
    ///           0xD8, 0x00, 0x00, 0x69, 0x00, 0x63];
    /// assert!(String::from_utf16be(v).is_err());
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "str_from_utf16_endian", since = "1.98.0")]
    pub fn from_utf16be(v: &[u8]) -> Result<String, FromUtf16Error>
    // The elided lifetime of `v` is `'__673` in VeriFast (an anonymous late-bound lifetime, named by rustc's item index).
    //@ req thread_token(?t) &*& [?q]lifetime_token('__673) &*& [_](<[u8]>.share('__673, t, v));
    //@ ens thread_token(t) &*& [q]lifetime_token('__673) &*& match result { Result::Ok(s) => <String>.own(t, s), Result::Err(e) => true };
    /*@
    safety_proof {
        let result = call();
        match result {
            Result::Ok(s) => {}
            Result::Err(e) => { close <FromUtf16Error>.own(_t, e); }
        }
        close <std::result::Result<String, FromUtf16Error>>.own(_t, result);
    }
    @*/
    {
        //@ std::slice::slice_share_length_nonneg::<u8>('__673, t, v);
        //@ open [_]slice_share::<u8>()('__673, t, v);
        //@ let p = v as *u8;
        //@ lend_bytes('__673, t, p, v.len(), q/2);
        let (chunks, []) = v.as_chunks::<2>() else {
            //@ end_lend_bytes(p);
            return Err(FromUtf16Error { kind: FromUtf16ErrorKind::OddBytes });
        };
        //@ chunks_size_fact(p, v.len(), chunks.len());
        //@ end_lend_bytes(p);
        //@ std::slice::share_u8_as_chunks2('__673, t, v, chunks);
        //@ std::slice::elems_frac_borrowed_from_array_share_u8('__673, t, p, v.len());
        //@ efb_take::<u8>('__673, p, v.len(), 2 * chunks.len());
        //@ efb_pairs('__673, chunks as *[u8; 2], chunks.len());
        //@ lend_bytes('__673, t, p, v.len(), q/2);
        // SAFETY: The aligned part of `v` can be transmuted into a valid u16 slice.
        match (cfg!(target_endian = "big"), unsafe { v.align_to::<u16>() /*@ |r| {
            assert std::slice::u16_view::<u8, u16>(?mp, ?mn, ?mbs, ?mws, ?f);
            assert [f](r.0 as *u8)[..r.0.len()] |-> ?b0;
            std::slice::u16s_to_u8s(r.1 as *u16, r.1.len());
            assert bytes_lent(_, _, p, _, ?vs0, _, _);
            if v.len() == 0 {
                // An empty slice at an odd address: std gives dangling empty parts (S19 then says nothing of their addresses).
                open [f]array::<u8>(r.0 as *u8, _, _);
                open [f]array::<u8>(r.1 as *u8, _, _);
                open [f]array::<u8>(r.2 as *u8, _, _);
                match vs0 { nil => {} cons(b, bs) => {} }
                close [f]array::<u8>(p, 0, nil);
                end_lend_bytes(p);
                close array_share::<u16>('__673, t, r.1 as *u16, 0);
                close slice_share::<u16>()('__673, t, r.1);
                leak slice_share::<u16>()('__673, t, r.1);
            } else {
                join3_frac(p, r.0.len(), r.0.len() + 2 * r.1.len(), v.len(), vs0);
                end_lend_bytes(p);
                std::slice::share_u8_middle_as_u16('__673, t, v, r.1, r.0.len());
            }
        } @*/ }) {
            (true, ([], v, [])) => Self::from_utf16/*@::<'__673>@*/(v),
            _ => {
                //@ close std::slice::slice_alive::<[u8; 2]>(chunks as *[u8; 2], chunks.len(), std::slice::SliceShared('__673, t, q/2));
                Self::from_utf16_units(chunks.iter/*@::<[u8; 2], '__673>@*/() /*@ |it| {
                    open std::slice::slice_alive::<[u8; 2]>(_, _, _);
                    std::slice::iter_own_from_share::<'__673, [u8; 2]>(it);
                } @*/ .copied().map(u16::from_be_bytes), chunks.len())
            }
        }
    }

    /// Decode a UTF-16BE–encoded slice `v` into a `String`, replacing
    /// invalid data with [the replacement character (`U+FFFD`)][U+FFFD].
    ///
    /// Unlike [`from_utf8_lossy`] which returns a [`Cow<'a, str>`],
    /// `from_utf16le_lossy` returns a `String` since the UTF-16 to UTF-8
    /// conversion requires a memory allocation.
    ///
    /// [`from_utf8_lossy`]: String::from_utf8_lossy
    /// [`Cow<'a, str>`]: crate::borrow::Cow "borrow::Cow"
    /// [U+FFFD]: char::REPLACEMENT_CHARACTER
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// // 𝄞mus<invalid>ic<invalid>
    /// let v = &[0xD8, 0x34, 0xDD, 0x1E, 0x00, 0x6d, 0x00, 0x75,
    ///           0x00, 0x73, 0xDD, 0x1E, 0x00, 0x69, 0x00, 0x63,
    ///           0xD8, 0x34];
    ///
    /// assert_eq!(String::from("𝄞mus\u{FFFD}ic\u{FFFD}"),
    ///            String::from_utf16be_lossy(v));
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "str_from_utf16_endian", since = "1.98.0")]
    pub fn from_utf16be_lossy(v: &[u8]) -> String
    // The elided lifetime of `v` is `'__674` in VeriFast (an anonymous late-bound lifetime, named by rustc's item index).
    //@ req thread_token(?t) &*& [?q]lifetime_token('__674) &*& [_](<[u8]>.share('__674, t, v));
    //@ ens thread_token(t) &*& [q]lifetime_token('__674) &*& <String>.own(t, result);
    {
        //@ std::slice::slice_share_length_nonneg::<u8>('__674, t, v);
        //@ open [_]slice_share::<u8>()('__674, t, v);
        //@ let p = v as *u8;
        //@ lend_bytes('__674, t, p, v.len(), q/2);
        // SAFETY: The aligned part of `v` can be transmuted into a valid u16 slice.
        // (On this little-endian target `cfg!(target_endian = "big")` is false: the two `(true, ..)` arms are dead code.)
        match (cfg!(target_endian = "big"), unsafe { v.align_to::<u16>() /*@ |r| {
            assert std::slice::u16_view::<u8, u16>(?mp, ?mn, ?mbs, ?mws, ?f);
            assert [f](r.0 as *u8)[..r.0.len()] |-> ?b0;
            std::slice::u16s_to_u8s(r.1 as *u16, r.1.len());
            assert bytes_lent(_, _, p, _, ?vs0, _, _);
            if v.len() == 0 {
                // An empty slice at an odd address: std gives dangling empty parts (S19 then says nothing of their addresses).
                open [f]array::<u8>(r.0 as *u8, _, _);
                open [f]array::<u8>(r.1 as *u8, _, _);
                open [f]array::<u8>(r.2 as *u8, _, _);
                match vs0 { nil => {} cons(b, bs) => {} }
                close [f]array::<u8>(p, 0, nil);
                end_lend_bytes(p);
                close array_share::<u16>('__674, t, r.1 as *u16, 0);
                close slice_share::<u16>()('__674, t, r.1);
                leak slice_share::<u16>()('__674, t, r.1);
            } else {
                join3_frac(p, r.0.len(), r.0.len() + 2 * r.1.len(), v.len(), vs0);
                end_lend_bytes(p);
                std::slice::share_u8_middle_as_u16('__674, t, v, r.1, r.0.len());
            }
        } @*/ }) {
            (true, ([], v, [])) => Self::from_utf16_lossy/*@::<'__674>@*/(v),
            (true, ([], v, [_remainder])) => Self::from_utf16_lossy/*@::<'__674>@*/(v) + "\u{FFFD}",
            _ => {
                //@ lend_bytes('__674, t, p, v.len(), q/2);
                let (chunks, remainder) = v.as_chunks::<2>();
                //@ chunks_size_fact(p, v.len(), chunks.len());
                //@ end_lend_bytes(p);
                //@ std::slice::share_u8_as_chunks2('__674, t, v, chunks);
                //@ std::slice::elems_frac_borrowed_from_array_share_u8('__674, t, p, v.len());
                //@ efb_take::<u8>('__674, p, v.len(), 2 * chunks.len());
                //@ efb_pairs('__674, chunks as *[u8; 2], chunks.len());
                //@ close std::slice::slice_alive::<[u8; 2]>(chunks as *[u8; 2], chunks.len(), std::slice::SliceShared('__674, t, q/2));
                //@ close_closure_own::<{closure 0}>(t);
                //@ std::iter::closure_is_verified::<{closure 0}>();
                let string = char::decode_utf16(chunks.iter/*@::<[u8; 2], '__674>@*/() /*@ |it| {
                    open std::slice::slice_alive::<[u8; 2]>(_, _, _);
                    std::slice::iter_own_from_share::<'__674, [u8; 2]>(it);
                } @*/ .copied().map(u16::from_be_bytes))
                    .map(|r| {
                        //@ close char_own(_t, 0xFFFD as char);
                        r.unwrap_or(char::REPLACEMENT_CHARACTER)
                    })
                    .collect();
                //@ array_share_drop_u8('__674, t, p, v.len(), 2 * chunks.len());
                //@ lend_bytes('__674, t, p + 2 * chunks.len(), remainder.len(), q/4);
                //@ assert [?fr](p + 2 * chunks.len())[..remainder.len()] |-> ?rvs;
                /*@
                if remainder.len() != 0 {
                    close [fr]std::slice::elems_or_empty::<u8>(remainder as *u8, remainder.len(), rvs);
                    close std::slice::slice_alive::<u8>(remainder as *u8, remainder.len(), std::slice::SliceRead(fr, rvs));
                } else {
                    close [fr]std::slice::elems_or_empty::<u8>(remainder as *u8, 0, nil);
                    close std::slice::slice_alive::<u8>(remainder as *u8, remainder.len(), std::slice::SliceRead(fr, nil));
                }
                @*/
                if remainder.is_empty() {
                    //@ open std::slice::slice_alive::<u8>(_, _, _);
                    //@ open [fr]std::slice::elems_or_empty::<u8>(_, _, _);
                    //@ end_lend_bytes(p + 2 * chunks.len());
                    string
                } else {
                    //@ open std::slice::slice_alive::<u8>(_, _, _);
                    //@ open [fr]std::slice::elems_or_empty::<u8>(_, _, _);
                    //@ end_lend_bytes(p + 2 * chunks.len());
                    string + "\u{FFFD}"
                }
            }
        }
    }

    /// Decomposes a `String` into its raw components: `(pointer, length, capacity)`.
    ///
    /// Returns the raw pointer to the underlying data, the length of
    /// the string (in bytes), and the allocated capacity of the data
    /// (in bytes). These are the same arguments in the same order as
    /// the arguments to [`from_raw_parts`].
    ///
    /// After calling this function, the caller is responsible for the
    /// memory previously managed by the `String`. The only way to do
    /// this is to convert the raw pointer, length, and capacity back
    /// into a `String` with the [`from_raw_parts`] function, allowing
    /// the destructor to perform the cleanup.
    ///
    /// If `capacity == 0`, then `pointer` may be dangling. Otherwise,
    /// it will always be valid for reads and writes over `capacity`
    /// bytes, and point to the start of the string.
    ///
    /// [`from_raw_parts`]: String::from_raw_parts
    ///
    /// # Examples
    ///
    /// ```
    /// let s = String::from("hello");
    ///
    /// let (ptr, len, cap) = s.into_raw_parts();
    ///
    /// let rebuilt = unsafe { String::from_raw_parts(ptr, len, cap) };
    /// assert_eq!(rebuilt, "hello");
    /// ```
    #[must_use = "losing the pointer will leak memory"]
    #[stable(feature = "vec_into_raw_parts", since = "1.93.0")]
    #[inline]
    pub fn into_raw_parts(self) -> (*mut u8, usize, usize) {
        self.vec.into_raw_parts()
    }

    /// Creates a new `String` from a pointer, a length and a capacity.
    ///
    /// # Safety
    ///
    /// This is highly unsafe, due to the number of invariants that aren't
    /// checked:
    ///
    /// * all safety requirements for [`Vec::<u8>::from_raw_parts`].
    /// * all safety requirements for [`String::from_utf8_unchecked`].
    ///
    /// Violating these may cause problems like corrupting the allocator's
    /// internal data structures. For example, it is normally **not** safe to
    /// build a `String` from a pointer to a C `char` array containing UTF-8
    /// _unless_ you are certain that array was originally allocated by the
    /// Rust standard library's allocator.
    ///
    /// The ownership of `buf` is effectively transferred to the
    /// `String` which may then deallocate, reallocate or change the
    /// contents of memory pointed to by the pointer at will. Ensure
    /// that nothing else uses the pointer after calling this
    /// function.
    ///
    /// # Examples
    ///
    /// ```
    /// unsafe {
    ///     let s = String::from("hello");
    ///
    ///     // Deconstruct the String into parts.
    ///     let (ptr, len, capacity) = s.into_raw_parts();
    ///
    ///     let s = String::from_raw_parts(ptr, len, capacity);
    ///
    ///     assert_eq!(String::from("hello"), s);
    /// }
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub unsafe fn from_raw_parts(buf: *mut u8, length: usize, capacity: usize) -> String {
        // SAFETY: Upheld by caller.
        unsafe { String { vec: Vec::from_raw_parts(buf, length, capacity) } }
    }

    /// Converts a vector of bytes to a `String` without checking that the
    /// string contains valid UTF-8.
    ///
    /// See the safe version, [`from_utf8`], for more details.
    ///
    /// [`from_utf8`]: String::from_utf8
    ///
    /// # Safety
    ///
    /// This function is unsafe because it does not check that the bytes passed
    /// to it are valid UTF-8. If this constraint is violated, it may cause
    /// memory unsafety issues with future users of the `String`, as the rest of
    /// the standard library assumes that `String`s are valid UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// // some bytes, in a vector
    /// let sparkle_heart = vec![240, 159, 146, 150];
    ///
    /// let sparkle_heart = unsafe {
    ///     String::from_utf8_unchecked(sparkle_heart)
    /// };
    ///
    /// assert_eq!("💖", sparkle_heart);
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub unsafe fn from_utf8_unchecked(bytes: Vec<u8>) -> String
    //@ req thread_token(?t) &*& std::vec::Vec::<u8, std::alloc::Global>(bytes, ?cap, ?bs) &*& is_valid_utf8(bs) == true;
    //@ ens thread_token(t) &*& <String>.own(t, result);
    {
        //@ close <String>.own(t, String { vec: bytes });
        String { vec: bytes }
    }

    /// Converts a `String` into a byte vector.
    ///
    /// This consumes the `String`, so we do not need to copy its contents.
    ///
    /// # Examples
    ///
    /// ```
    /// let s = String::from("hello");
    /// let bytes = s.into_bytes();
    ///
    /// assert_eq!(&[104, 101, 108, 108, 111][..], &bytes[..]);
    /// ```
    #[inline]
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    #[rustc_allow_const_fn_unstable(const_precise_live_drops)]
    pub const fn into_bytes(self) -> Vec<u8> {
        self.vec
    }

    /// Extracts a string slice containing the entire `String`.
    ///
    /// # Examples
    ///
    /// ```
    /// let s = String::from("foo");
    ///
    /// assert_eq!("foo", s.as_str());
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "string_as_str", since = "1.7.0")]
    #[rustc_diagnostic_item = "string_as_str"]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn as_str(&self) -> &str
    /*@
    req [?f](*self).vec |-> ?v &*& [f]std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, ?cap, ?len, ?buf) &*&
        [f]buf[..len] |-> ?bs &*& is_valid_utf8(bs) == true;
    @*/
    /*@
    ens [f/2](*self).vec |-> v &*& String_vec_ref(&(*self).vec, ?vec_ref, f) &*& [f/2](*vec_ref |-> v) &*& ref_initialized(vec_ref) &*&
        [f]std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, cap, len, buf) &*&
        [f]buf[..len] |-> bs &*& result as *u8 == buf &*& result.len() == len;
    @*/
    /*@
    safety_proof {
        open <String>.share(?k, _t, self);
        assert [_]exists(String_share_info(?v, ?cap, ?len, ?buf, ?bs)) &*& [?q]lifetime_token(k);
        let f1 = open_frac_borrow(k, String_vec_fbc(self, v, cap, len, buf), q/2);
        let f2 = open_frac_borrow(k, mk_array::<u8>(buf, len, bs), q/2);
        open [f1]String_vec_fbc(self, v, cap, len, buf)();
        open [f2]mk_array::<u8>(buf, len, bs)();
        let g = if f1 < f2 { f1 } else { f2 };
        if f1 < f2 { close [f2 - g]mk_array::<u8>(buf, len, bs)(); } else if f2 < f1 { close [f1 - g]String_vec_fbc(self, v, cap, len, buf)(); }
        let result = call();
        String_vec_ref_end(&(*self).vec);
        close [g]mk_array::<u8>(buf, len, bs)();
        close [g]String_vec_fbc(self, v, cap, len, buf)();
        close_frac_borrow(f2, mk_array::<u8>(buf, len, bs));
        close_frac_borrow(f1, String_vec_fbc(self, v, cap, len, buf));
        close exists(bs);
        close str_share(k, _t, result);
        leak str_share(k, _t, result);
    }
    @*/
    {
        // SAFETY: String contents are stipulated to be valid UTF-8, invalid contents are an error
        // at construction.
        //@ let vec_ref = precreate_ref(&(*self).vec);
        //@ std::vec::init_ref_Vec(vec_ref);
        //@ close String_vec_ref(&(*self).vec, vec_ref, f);
        unsafe { str::from_utf8_unchecked(self.vec.as_slice()) }
    }

    /// Converts a `String` into a mutable string slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("foobar");
    /// let s_mut_str = s.as_mut_str();
    ///
    /// s_mut_str.make_ascii_uppercase();
    ///
    /// assert_eq!("FOOBAR", s_mut_str);
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "string_as_str", since = "1.7.0")]
    #[rustc_diagnostic_item = "string_as_mut_str"]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn as_mut_str(&mut self) -> &mut str {
        // SAFETY: String contents are stipulated to be valid UTF-8, invalid contents are an error
        // at construction.
        unsafe { str::from_utf8_unchecked_mut(self.vec.as_mut_slice()) }
    }

    /// Appends a given string slice onto the end of this `String`.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("foo");
    ///
    /// s.push_str("bar");
    ///
    /// assert_eq!("foobar", s);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_confusables("append", "push")]
    #[rustc_diagnostic_item = "string_push_str"]
    pub fn push_str(&mut self, string: &str)
    /*@
    req thread_token(?t) &*& *self |-> ?self0 &*& <String>.own(t, self0) &*&
        [?fs](string as *u8)[..string.len()] |-> ?cs &*& is_valid_utf8(cs) == true;
    @*/
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <String>.own(t, self1) &*& [fs](string as *u8)[..string.len()] |-> cs;
    /*@
    safety_proof {
        open str_share(?k, _t, string);
        assert [_]exists::<list<u8>>(?cs) &*& [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_array::<u8>(string as *u8, string.len(), cs), q);
        open [f]mk_array::<u8>(string as *u8, string.len(), cs)();
        call();
        close [f]mk_array::<u8>(string as *u8, string.len(), cs)();
        close_frac_borrow(f, mk_array::<u8>(string as *u8, string.len(), cs));
    }
    @*/
    {
        //@ open <String>.own(t, self0);
        //@ open_points_to(self);
        //@ assert std::vec::Vec::<u8, std::alloc::Global>(self0.vec, _, ?bs);
        //@ utf8_append(bs, cs);
        self.vec.extend_from_slice(string.as_bytes()) /*@ |r| {
            close_points_to(self);
            close <String>.own(t, *self);
        } @*/
    }

    /// Appends a given string slice onto the end of this `String`, returning
    /// [`TryReserveError`] otherwise.
    #[cfg_attr(
        not(no_global_oom_handling),
        expect(
            dead_code,
            reason = "currently only used in IO module when global OOM handling is disabled"
        )
    )]
    pub(crate) fn try_push_str(&mut self, string: &str) -> Result<(), TryReserveError> {
        self.vec.try_extend_from_slice_of_bytes(string.as_bytes())
    }

    #[cfg(not(no_global_oom_handling))]
    #[inline]
    fn push_str_slice(&mut self, slice: &[&str]) {
        // use saturating arithmetic to ensure that in the case of an overflow, reserve() throws OOM
        let additional: Saturating<usize> = slice.iter().map(|x| Saturating(x.len())).sum();
        self.reserve(additional.0);
        let (ptr, len, cap) = core::mem::take(self).into_raw_parts();
        // SAFETY: `self` have reserved enough space for strs in `slice`, and we are copying from valid UTF-8 slices.
        // Therefore all unsafe operations are safe.
        unsafe {
            let mut dst = ptr.add(len);
            for new in slice {
                core::ptr::copy_nonoverlapping(new.as_ptr(), dst, new.len());
                dst = dst.add(new.len());
            }
            *self = String::from_raw_parts(ptr, len + additional.0, cap);
        }
    }

    /// Copies elements from `src` range to the end of the string.
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, if the range is
    /// bounded on either end and does not lie on a [`char`] boundary, or if the
    /// new capacity exceeds `isize::MAX` bytes.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut string = String::from("abcde");
    ///
    /// string.extend_from_within(2..);
    /// assert_eq!(string, "abcdecde");
    ///
    /// string.extend_from_within(..2);
    /// assert_eq!(string, "abcdecdeab");
    ///
    /// string.extend_from_within(4..8);
    /// assert_eq!(string, "abcdecdeabecde");
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "string_extend_from_within", since = "1.87.0")]
    #[track_caller]
    pub fn extend_from_within<R>(&mut self, src: R)
    where
        R: RangeBounds<usize>,
    {
        let src @ Range { start, end } = slice::range(src, ..self.len());

        assert!(self.is_char_boundary(start));
        assert!(self.is_char_boundary(end));

        self.vec.extend_from_within(src);
    }

    /// Returns this `String`'s capacity, in bytes.
    ///
    /// # Examples
    ///
    /// ```
    /// let s = String::with_capacity(10);
    ///
    /// assert!(s.capacity() >= 10);
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn capacity(&self) -> usize {
        self.vec.capacity()
    }

    /// Reserves capacity for at least `additional` bytes more than the
    /// current length. The allocator may reserve more space to speculatively
    /// avoid frequent allocations. After calling `reserve`,
    /// capacity will be greater than or equal to `self.len() + additional`.
    /// Does nothing if capacity is already sufficient.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// let mut s = String::new();
    ///
    /// s.reserve(10);
    ///
    /// assert!(s.capacity() >= 10);
    /// ```
    ///
    /// This might not actually increase the capacity:
    ///
    /// ```
    /// let mut s = String::with_capacity(10);
    /// s.push('a');
    /// s.push('b');
    ///
    /// // s now has a length of 2 and a capacity of at least 10
    /// let capacity = s.capacity();
    /// assert_eq!(2, s.len());
    /// assert!(capacity >= 10);
    ///
    /// // Since we already have at least an extra 8 capacity, calling this...
    /// s.reserve(8);
    ///
    /// // ... doesn't actually increase.
    /// assert_eq!(capacity, s.capacity());
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn reserve(&mut self, additional: usize)
    //@ req (*self).vec |-> ?v0 &*& std::vec::Vec::<u8, std::alloc::Global>(v0, _, ?bs);
    //@ ens (*self).vec |-> ?v1 &*& std::vec::Vec::<u8, std::alloc::Global>(v1, ?cap, bs) &*& length(bs) + additional <= cap;
    /*@
    safety_proof {
        open <String>.own(_t, ?s0);
        open_points_to(self);
        call();
        close_points_to(self);
        close <String>.own(_t, *self);
    }
    @*/
    {
        self.vec.reserve(additional)
    }

    /// Reserves the minimum capacity for at least `additional` bytes more than
    /// the current length. Unlike [`reserve`], this will not
    /// deliberately over-allocate to speculatively avoid frequent allocations.
    /// After calling `reserve_exact`, capacity will be greater than or equal to
    /// `self.len() + additional`. Does nothing if the capacity is already
    /// sufficient.
    ///
    /// [`reserve`]: String::reserve
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// let mut s = String::new();
    ///
    /// s.reserve_exact(10);
    ///
    /// assert!(s.capacity() >= 10);
    /// ```
    ///
    /// This might not actually increase the capacity:
    ///
    /// ```
    /// let mut s = String::with_capacity(10);
    /// s.push('a');
    /// s.push('b');
    ///
    /// // s now has a length of 2 and a capacity of at least 10
    /// let capacity = s.capacity();
    /// assert_eq!(2, s.len());
    /// assert!(capacity >= 10);
    ///
    /// // Since we already have at least an extra 8 capacity, calling this...
    /// s.reserve_exact(8);
    ///
    /// // ... doesn't actually increase.
    /// assert_eq!(capacity, s.capacity());
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn reserve_exact(&mut self, additional: usize) {
        self.vec.reserve_exact(additional)
    }

    /// Tries to reserve capacity for at least `additional` bytes more than the
    /// current length. The allocator may reserve more space to speculatively
    /// avoid frequent allocations. After calling `try_reserve`, capacity will be
    /// greater than or equal to `self.len() + additional` if it returns
    /// `Ok(())`. Does nothing if capacity is already sufficient. This method
    /// preserves the contents even if an error occurs.
    ///
    /// # Errors
    ///
    /// If the capacity overflows, or the allocator reports a failure, then an error
    /// is returned.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::TryReserveError;
    ///
    /// fn process_data(data: &str) -> Result<String, TryReserveError> {
    ///     let mut output = String::new();
    ///
    ///     // Pre-reserve the memory, exiting if we can't
    ///     output.try_reserve(data.len())?;
    ///
    ///     // Now we know this can't OOM in the middle of our complex work
    ///     output.push_str(data);
    ///
    ///     Ok(output)
    /// }
    /// # process_data("rust").expect("reserving capacity for 12 bytes should never fail");
    /// ```
    #[stable(feature = "try_reserve", since = "1.57.0")]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), TryReserveError> {
        self.vec.try_reserve(additional)
    }

    /// Tries to reserve the minimum capacity for at least `additional` bytes
    /// more than the current length. Unlike [`try_reserve`], this will not
    /// deliberately over-allocate to speculatively avoid frequent allocations.
    /// After calling `try_reserve_exact`, capacity will be greater than or
    /// equal to `self.len() + additional` if it returns `Ok(())`.
    /// Does nothing if the capacity is already sufficient.
    ///
    /// Note that the allocator may give the collection more space than it
    /// requests. Therefore, capacity can not be relied upon to be precisely
    /// minimal. Prefer [`try_reserve`] if future insertions are expected.
    ///
    /// [`try_reserve`]: String::try_reserve
    ///
    /// # Errors
    ///
    /// If the capacity overflows, or the allocator reports a failure, then an error
    /// is returned.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::TryReserveError;
    ///
    /// fn process_data(data: &str) -> Result<String, TryReserveError> {
    ///     let mut output = String::new();
    ///
    ///     // Pre-reserve the memory, exiting if we can't
    ///     output.try_reserve_exact(data.len())?;
    ///
    ///     // Now we know this can't OOM in the middle of our complex work
    ///     output.push_str(data);
    ///
    ///     Ok(output)
    /// }
    /// # process_data("rust").expect("reserving capacity for 12 bytes should never fail");
    /// ```
    #[stable(feature = "try_reserve", since = "1.57.0")]
    pub fn try_reserve_exact(&mut self, additional: usize) -> Result<(), TryReserveError> {
        self.vec.try_reserve_exact(additional)
    }

    /// Shrinks the capacity of this `String` to match its length.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("foo");
    ///
    /// s.reserve(100);
    /// assert!(s.capacity() >= 100);
    ///
    /// s.shrink_to_fit();
    /// assert_eq!(3, s.capacity());
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn shrink_to_fit(&mut self) {
        self.vec.shrink_to_fit()
    }

    /// Shrinks the capacity of this `String` with a lower bound.
    ///
    /// The capacity will remain at least as large as both the length
    /// and the supplied value.
    ///
    /// If the current capacity is less than the lower limit, this is a no-op.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("foo");
    ///
    /// s.reserve(100);
    /// assert!(s.capacity() >= 100);
    ///
    /// s.shrink_to(10);
    /// assert!(s.capacity() >= 10);
    /// s.shrink_to(0);
    /// assert!(s.capacity() >= 3);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "shrink_to", since = "1.56.0")]
    pub fn shrink_to(&mut self, min_capacity: usize) {
        self.vec.shrink_to(min_capacity)
    }

    /// Appends the given [`char`] to the end of this `String`.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("abc");
    ///
    /// s.push('1');
    /// s.push('2');
    /// s.push('3');
    ///
    /// assert_eq!("abc123", s);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn push(&mut self, ch: char)
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <String>.own(t, self0) &*& is_unicode_scalar_value(ch) == true;
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <String>.own(t, self1);
    /*@
    safety_proof {
        open char_own(_t, ch);
        call();
    }
    @*/
    {
        //@ open <String>.own(t, self0);
        //@ open_points_to(self);
        //@ let r2 = precreate_ref(self);
        //@ open_ref_init_perm_String(r2);
        //@ std::vec::init_ref_Vec(&(*r2).vec);
        //@ close_ref_initialized_String(r2, 1);
        let len = self.len();
        //@ String_vec_ref_end(&(*r2).vec);
        //@ open_ref_initialized_String(r2);
        //@ std::vec::end_ref_Vec(&(*r2).vec);
        let ch_len = ch.len_utf8();
        self.reserve(ch_len);
        //@ let c = ch as u32 as char;
        //@ assert c == ch;
        //@ char_utf8_valid(ch);
        //@ assert (*self).vec |-> ?v1 &*& std::vec::Vec::<u8, std::alloc::Global>(v1, ?cap1, ?bs);
        //@ let buf = std::vec::Vec_separate_buffer(v1);
        //@ array__split(buf + len, ch_len);

        // SAFETY: Just reserved capacity for at least the length needed to encode `ch`.
        unsafe {
            core::char::encode_utf8_raw_unchecked(ch as u32, self.vec.as_mut_ptr().add(len));
            self.vec.set_len(len + ch_len);
        }
        //@ array_join(buf);
        //@ std::vec::Vec_unseparate_buffer((*self).vec);
        //@ utf8_append(bs, char_utf8(ch));
        //@ close_points_to(self);
        //@ close <String>.own(t, *self);
    }

    /// Returns a byte slice of this `String`'s contents.
    ///
    /// The inverse of this method is [`from_utf8`].
    ///
    /// [`from_utf8`]: String::from_utf8
    ///
    /// # Examples
    ///
    /// ```
    /// let s = String::from("hello");
    ///
    /// assert_eq!(&[104, 101, 108, 108, 111], s.as_bytes());
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn as_bytes(&self) -> &[u8] {
        self.vec.as_slice()
    }

    /// Shortens this `String` to the specified length.
    ///
    /// If `new_len` is greater than or equal to the string's current length,
    /// this has no effect.
    ///
    /// Note that this method has no effect on the allocated capacity
    /// of the string
    ///
    /// # Panics
    ///
    /// Panics if `new_len` does not lie on a [`char`] boundary.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("hello");
    ///
    /// s.truncate(2);
    ///
    /// assert_eq!("he", s);
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[track_caller]
    pub fn truncate(&mut self, new_len: usize) {
        if new_len >= self.len() {
            return;
        }
        assert!(self.is_char_boundary(new_len));
        self.vec.truncate(new_len)
    }

    /// Removes the last character from the string buffer and returns it.
    ///
    /// Returns [`None`] if this `String` is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("abč");
    ///
    /// assert_eq!(s.pop(), Some('č'));
    /// assert_eq!(s.pop(), Some('b'));
    /// assert_eq!(s.pop(), Some('a'));
    ///
    /// assert_eq!(s.pop(), None);
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn pop(&mut self) -> Option<char>
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <String>.own(t, self0);
    /*@
    ens thread_token(t) &*&
        match result {
            // `?` returns here, where ghost code cannot run: the caller ends the reference to *self (see safety_proof).
            Option::None =>
                [1/2]ref_initialized::<String>(?sr) &*& lifetime_token(?k) &*&
                borrow_end_token(k, scaledp(1/2, ref_initialized_::<String>(sr))) &*&
                String_vec_ref(&(*sr).vec, ?vr, 1/2) &*& [1/4](*vr |-> ?v) &*& ref_initialized(vr) &*&
                ref_end_token(&(*sr).vec, &(*self).vec, 1/2) &*& [1/4](*sr).vec |-> v &*& [1/2](*self).vec |-> v &*&
                std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, ?cap, ?len, ?buf) &*& buf[..len] |-> ?bs &*&
                buf[len..cap] |-> _ &*& is_valid_utf8(bs) == true,
            Option::Some(c) => *self |-> ?self1 &*& <String>.own(t, self1) &*& is_unicode_scalar_value(c) == true
        };
    @*/
    /*@
    safety_proof {
        let result = call();
        match result {
            Option::None => {
                assert [1/2]ref_initialized::<String>(?sr) &*& lifetime_token(?k) &*& std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(?v, _, _, _);
                String_vec_ref_end(&(*sr).vec);
                end_lifetime(k);
                borrow_end(k, scaledp(1/2, ref_initialized_::<String>(sr)));
                open scaledp(1/2, ref_initialized_::<String>(sr))();
                open [1/2]ref_initialized_::<String>(sr)();
                open_ref_initialized_String(sr);
                std::vec::end_ref_Vec(&(*sr).vec);
                std::vec::Vec_unseparate_buffer(v);
                close_points_to(self);
                close <String>.own(_t, *self);
                close <std::option::Option<char>>.own(_t, result);
            }
            Option::Some(c) => { close char_own(_t, c); close <std::option::Option<char>>.own(_t, result); }
        }
    }
    @*/
    {
        //@ open <String>.own(t, self0);
        //@ open_points_to(self);
        //@ let buf0 = std::vec::Vec_separate_buffer(self0.vec);
        //@ assert std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(_, ?cap0, ?len0, buf0) &*& buf0[..len0] |-> ?bs;
        //@ let self_ref = precreate_ref(self);
        //@ open_ref_init_perm_String(self_ref);
        //@ std::vec::init_ref_Vec(&(*self_ref).vec);
        //@ close_ref_initialized_String(self_ref, 1);
        //@ let k = begin_lifetime();
        //@ close [1/2]ref_initialized_::<String>(self_ref)();
        //@ close scaledp(1/2, ref_initialized_::<String>(self_ref))();
        //@ borrow(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ full_borrow_into_frac(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ frac_borrow_implies_scaled(k, 1/2, ref_initialized_::<String>(self_ref));
        let ch = self.chars().rev().next()?;
        //@ String_vec_ref_end(&(*self_ref).vec);
        //@ end_lifetime(k);
        //@ borrow_end(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ open scaledp(1/2, ref_initialized_::<String>(self_ref))();
        //@ open [1/2]ref_initialized_::<String>(self_ref)();
        //@ open_ref_initialized_String(self_ref);
        //@ std::vec::end_ref_Vec(&(*self_ref).vec);
        //@ std::vec::Vec_unseparate_buffer(self0.vec);
        //@ let r2 = precreate_ref(self);
        //@ open_ref_init_perm_String(r2);
        //@ std::vec::init_ref_Vec(&(*r2).vec);
        //@ close_ref_initialized_String(r2, 1);
        let newlen = self.len() - ch.len_utf8();
        //@ String_vec_ref_end(&(*r2).vec);
        //@ open_ref_initialized_String(r2);
        //@ std::vec::end_ref_Vec(&(*r2).vec);
        //@ let buf = std::vec::Vec_separate_buffer(self0.vec);
        //@ array_split(buf, newlen);
        //@ array_to_array_(buf + newlen);
        //@ array__join(buf + newlen);
        // SAFETY: `newlen` is less than old length.
        unsafe {
            self.vec.set_len(newlen);
        }
        //@ std::vec::Vec_unseparate_buffer((*self).vec);
        //@ close_points_to(self);
        //@ close <String>.own(t, *self);
        Some(ch)
    }

    /// Removes a [`char`] from this `String` at byte position `idx` and returns it.
    ///
    /// Copies all bytes after the removed char to new positions.
    ///
    /// Note that calling this in a loop can result in quadratic behavior.
    ///
    /// # Panics
    ///
    /// Panics if `idx` is larger than or equal to the `String`'s length,
    /// or if it does not lie on a [`char`] boundary.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("abç");
    ///
    /// assert_eq!(s.remove(0), 'a');
    /// assert_eq!(s.remove(1), 'ç');
    /// assert_eq!(s.remove(0), 'b');
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[track_caller]
    #[rustc_confusables("delete", "take")]
    pub fn remove(&mut self, idx: usize) -> char
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <String>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <String>.own(t, self1) &*& is_unicode_scalar_value(result) == true;
    /*@
    safety_proof {
        let result = call();
        close char_own(_t, result);
    }
    @*/
    {
        //@ open <String>.own(t, self0);
        //@ open_points_to(self);
        //@ let buf0 = std::vec::Vec_separate_buffer(self0.vec);
        //@ assert std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(_, ?cap0, ?len0, buf0) &*& buf0[..len0] |-> ?bs;
        //@ utf8_drop_if_boundary(bs, idx);
        //@ let self_ref = precreate_ref(self);
        //@ open_ref_init_perm_String(self_ref);
        //@ std::vec::init_ref_Vec(&(*self_ref).vec);
        //@ close_ref_initialized_String(self_ref, 1);
        //@ let k = begin_lifetime();
        //@ close [1/2]ref_initialized_::<String>(self_ref)();
        //@ close scaledp(1/2, ref_initialized_::<String>(self_ref))();
        //@ borrow(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ full_borrow_into_frac(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ frac_borrow_implies_scaled(k, 1/2, ref_initialized_::<String>(self_ref));
        let ch = match self[idx..].chars().next() {
            Some(ch) => ch,
            None => panic!("cannot remove a char from the end of a string"),
        };
        //@ let rest0 = drop(idx, bs);
        //@ let n1 = utf8_seq_len(head(rest0));
        //@ utf8_first(rest0);
        //@ assert [1/2]array::<u8>(buf0, idx, ?tk) &*& [1/2]array::<u8>(buf0 + idx, len0 - idx, ?dr);
        //@ assert tk == take(idx, bs) &*& dr == drop(idx, bs);
        //@ array_halves_join(buf0, idx);
        //@ String_vec_ref_end(&(*self_ref).vec);
        //@ end_lifetime(k);
        //@ borrow_end(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ open scaledp(1/2, ref_initialized_::<String>(self_ref))();
        //@ open [1/2]ref_initialized_::<String>(self_ref)();
        //@ open_ref_initialized_String(self_ref);
        //@ std::vec::end_ref_Vec(&(*self_ref).vec);
        //@ std::vec::Vec_unseparate_buffer(self0.vec);

        let next = idx + ch.len_utf8();
        //@ let r2 = precreate_ref(self);
        //@ open_ref_init_perm_String(r2);
        //@ std::vec::init_ref_Vec(&(*r2).vec);
        //@ close_ref_initialized_String(r2, 1);
        let len = self.len();
        //@ String_vec_ref_end(&(*r2).vec);
        //@ open_ref_initialized_String(r2);
        //@ std::vec::end_ref_Vec(&(*r2).vec);
        //@ let buf = std::vec::Vec_separate_buffer(self0.vec);
        //@ let count = len - next;
        //@ let rest = drop(n1, rest0);
        //@ array_split(buf, idx);
        //@ array_split(buf + idx, n1);
        //@ array_to_array_(buf + idx);
        //@ array_to_array_(buf + next);
        /*@
        if n1 <= count {
            close exists::<option<isize>>(some(-n1));
        } else {
            array__split(buf + idx, count);
            close exists::<option<isize>>(none);
        }
        @*/
        //@ let vr = precreate_ref(&(*self).vec);
        //@ std::vec::init_ref_Vec(vr);
        // SAFETY:
        // * Since `next` is not bigger than `len`, `self.vec.as_ptr().add(next)`
        //   is valid for reads and `self.vec.as_mut_ptr().add(idx)` is valid for writes.
        //   Both pointers are valid for `len - next` bytes.
        // * new length is less than old length.
        unsafe {
            ptr::copy(self.vec.as_ptr().add(next), self.vec.as_mut_ptr().add(idx), len - next);
            //@ std::vec::end_ref_Vec(vr);
            //@ array__to_array(buf + idx, rest);
            /*@
            if n1 <= count {
                array__join(buf + idx + count);
            } else {
                array__join(buf + idx + count);
                array__join(buf + idx + count);
            }
            @*/
            self.vec.set_len(len - (next - idx));
        }
        //@ if count == 0 { open array::<u8>(buf + idx, 0, rest); } else if idx == 0 { open array::<u8>(buf, 0, _); } else { array_join(buf); }
        //@ std::vec::Vec_unseparate_buffer((*self).vec);
        //@ utf8_split(bs, idx);
        //@ utf8_append(take(idx, bs), rest);
        //@ close_points_to(self);
        //@ close <String>.own(t, *self);
        ch
    }

    /// Remove all matches of pattern `pat` in the `String`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(string_remove_matches)]
    /// let mut s = String::from("Trees are not green, the sky is not blue.");
    /// s.remove_matches("not ");
    /// assert_eq!("Trees are green, the sky is blue.", s);
    /// ```
    ///
    /// Matches will be detected and removed iteratively, so in cases where
    /// patterns overlap, only the first pattern will be removed:
    ///
    /// ```
    /// #![feature(string_remove_matches)]
    /// let mut s = String::from("banana");
    /// s.remove_matches("ana");
    /// assert_eq!("bna", s);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "string_remove_matches", issue = "72826")]
    pub fn remove_matches<P: Pattern>(&mut self, pat: P) {
        use core::str::pattern::Searcher;

        let rejections = {
            let mut searcher = pat.into_searcher(self);
            // Per Searcher::next:
            //
            // A Match result needs to contain the whole matched pattern,
            // however Reject results may be split up into arbitrary many
            // adjacent fragments. Both ranges may have zero length.
            //
            // In practice the implementation of Searcher::next_match tends to
            // be more efficient, so we use it here and do some work to invert
            // matches into rejections since that's what we want to copy below.
            let mut front = 0;
            let rejections: Vec<_> = from_fn(|| {
                let (start, end) = searcher.next_match()?;
                let prev_front = front;
                front = end;
                Some((prev_front, start))
            })
            .collect();
            rejections.into_iter().chain(core::iter::once((front, self.len())))
        };

        let mut len = 0;
        let ptr = self.vec.as_mut_ptr();

        for (start, end) in rejections {
            let count = end - start;
            if start != len {
                // SAFETY: per Searcher::next:
                //
                // The stream of Match and Reject values up to a Done will
                // contain index ranges that are adjacent, non-overlapping,
                // covering the whole haystack, and laying on utf8
                // boundaries.
                unsafe {
                    ptr::copy(ptr.add(start), ptr.add(len), count);
                }
            }
            len += count;
        }

        // SAFETY: `len` is less than or equal to the original length of the string.
        unsafe {
            self.vec.set_len(len);
        }
    }

    /// Retains only the characters specified by the predicate.
    ///
    /// In other words, remove all characters `c` such that `f(c)` returns `false`.
    /// This method operates in place, visiting each character exactly once in the
    /// original order, and preserves the order of the retained characters.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("f_o_ob_ar");
    ///
    /// s.retain(|c| c != '_');
    ///
    /// assert_eq!(s, "foobar");
    /// ```
    ///
    /// Because the elements are visited exactly once in the original order,
    /// external state may be used to decide which elements to keep.
    ///
    /// ```
    /// let mut s = String::from("abcde");
    /// let keep = [false, true, true, false, true];
    /// let mut iter = keep.iter();
    /// s.retain(|_| *iter.next().unwrap());
    /// assert_eq!(s, "bce");
    /// ```
    #[inline]
    #[stable(feature = "string_retain", since = "1.26.0")]
    pub fn retain<F>(&mut self, mut f: F)
    where
        F: FnMut(char) -> bool,
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <String>.own(t, self0) &*& <F>.own(t, f);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <String>.own(t, self1);
    {
        struct SetLenOnDrop<'a> {
            s: &'a mut String,
            idx: usize,
            del_bytes: usize,
        }

        impl<'a> Drop for SetLenOnDrop<'a> {
            fn drop(&mut self)
            //@ req thread_token(?t) &*& *self |-> ?g &*& <String::retain::SetLenOnDrop<'a>>.own(t, g);
            /*@
            ens thread_token(t) &*& (*self).s |-> g.s &*& (*self).idx |-> ?_ &*& (*self).del_bytes |-> ?_ &*&
                String::retain::struct_SetLenOnDrop_padding(self) &*&
                (*g.s).vec |-> ?v1 &*& <String>.own(t, String { vec: v1 });
            @*/
            {
                //@ open String::retain::SetLenOnDrop_own::<'a>(t, g);
                //@ open_points_to(self);
                let new_len = self.idx - self.del_bytes;
                //@ let s = g.s;
                //@ assert (*s).vec |-> ?v0;
                //@ std::vec::Vec_unseparate_buffer(v0);
                if cfg!(debug_assertions) {
                    //@ let r1 = precreate_ref(s);
                    //@ open_ref_init_perm_String(r1);
                    //@ std::vec::init_ref_Vec(&(*r1).vec);
                    //@ close_ref_initialized_String(r1, 1);
                    assert!(new_len <= self.s.len());
                    //@ String_vec_ref_end(&(*r1).vec);
                    //@ open_ref_initialized_String(r1);
                    //@ std::vec::end_ref_Vec(&(*r1).vec);
                }
                //@ let buf1 = std::vec::Vec_separate_buffer(v0);
                // SAFETY: Restore the string length to the number of bytes written so far.
                unsafe { self.s.vec.set_len(new_len) };
                //@ assert (*g.s).vec |-> ?v1 &*& std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v1, ?cap, new_len, ?buf) &*& buf[..?len] |-> ?bs;
                //@ array_split(buf, new_len);
                //@ array_to_array_(buf + new_len);
                //@ array__join(buf + new_len);
                //@ std::vec::Vec_unseparate_buffer(v1);
                //@ close <String>.own(t, String { vec: v1 });
            }
        }

        //@ open <String>.own(t, self0);
        //@ open_points_to(self);
        //@ let r0 = precreate_ref(self);
        //@ open_ref_init_perm_String(r0);
        //@ std::vec::init_ref_Vec(&(*r0).vec);
        //@ close_ref_initialized_String(r0, 1);
        let len = self.len();
        //@ String_vec_ref_end(&(*r0).vec);
        //@ open_ref_initialized_String(r0);
        //@ std::vec::end_ref_Vec(&(*r0).vec);
        //@ let buf = std::vec::Vec_separate_buffer(self0.vec);
        //@ assert std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(self0.vec, ?cap, len, buf) &*& buf[..len] |-> ?bs0;
        //@ String_retain_permit_create(buf);
        //@ leak String_retain_permit(buf);
        let mut guard = SetLenOnDrop { s: self, idx: 0, del_bytes: 0 };

        while guard.idx < len {
            /*@
            req thread_token(t) &*& guard.s |-> self &*& guard.idx |-> ?idx &*& guard.del_bytes |-> ?del &*&
                f |-> ?f1 &*& <F>.own(t, f1) &*&
                (*self).vec |-> self0.vec &*& std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(self0.vec, cap, len, buf) &*&
                buf[..len] |-> ?bs &*& buf[len..cap] |-> _ &*& [_]String_retain_permit(buf) &*&
                del <= idx &*& idx <= len &*& is_valid_utf8(take(idx - del, bs)) == true &*& is_valid_utf8(drop(idx, bs)) == true;
            ens thread_token(t) &*& guard.s |-> self &*& guard.idx |-> ?idx1 &*& guard.del_bytes |-> ?del1 &*&
                f |-> ?f2 &*& <F>.own(t, f2) &*&
                (*self).vec |-> self0.vec &*& std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(self0.vec, cap, len, buf) &*&
                buf[..len] |-> ?bs1 &*& buf[len..cap] |-> _ &*&
                del1 <= idx1 &*& idx1 == len &*& is_valid_utf8(take(idx1 - del1, bs1)) == true;
            @*/
            //@ let rr = precreate_ref(self);
            //@ open_ref_init_perm_String(rr);
            //@ std::vec::init_ref_Vec(&(*rr).vec);
            //@ close_ref_initialized_String(rr, 1);
            //@ let kk = begin_lifetime();
            //@ close [1/2]ref_initialized_::<String>(rr)();
            //@ close scaledp(1/2, ref_initialized_::<String>(rr))();
            //@ borrow(kk, scaledp(1/2, ref_initialized_::<String>(rr)));
            //@ full_borrow_into_frac(kk, scaledp(1/2, ref_initialized_::<String>(rr)));
            //@ frac_borrow_implies_scaled(kk, 1/2, ref_initialized_::<String>(rr));
            //@ utf8_boundary_of_valid_drop(bs, idx);
            //@ assert length(drop(idx, bs)) == len - idx;
            //@ match drop(idx, bs) { nil => {} cons(h0, tl0) => {} }
            //@ utf8_first(drop(idx, bs));
            let ch =
                // SAFETY: `guard.idx` is positive-or-zero and less that len so the `get_unchecked`
                // is in bound. `self` is valid UTF-8 like string and the returned slice starts at
                // a unicode code point so the `Chars` always return one character.
                unsafe { guard.s.get_unchecked(guard.idx..len).chars().next().unwrap_unchecked() };
            //@ String_vec_ref_end(&(*rr).vec);
            //@ end_lifetime(kk);
            //@ borrow_end(kk, scaledp(1/2, ref_initialized_::<String>(rr)));
            //@ open scaledp(1/2, ref_initialized_::<String>(rr))();
            //@ open [1/2]ref_initialized_::<String>(rr)();
            //@ open_ref_initialized_String(rr);
            //@ std::vec::end_ref_Vec(&(*rr).vec);
            //@ Drain_join3(buf, idx, len, len, bs);
            //@ let n = char_len_utf8(ch);
            //@ let cu = char_utf8(ch);
            //@ assert cu == take(n, drop(idx, bs));
            //@ drop_drop_u8(n, idx, bs);
            let ch_len = ch.len_utf8();
            //@ close char_own(t, ch);
            //@ close_tuple_1_own::<char>(t, std_tuple_1_::<char> { 0: ch });

            if !f(ch) {
                guard.del_bytes += ch_len;
            } else if guard.del_bytes > 0 {
                //@ let p = idx - del;
                //@ array_split(buf, p);
                //@ array_split(buf + p, n);
                //@ assert (buf + p)[..n] |-> ?ws;
                //@ open array::<u8>(buf + p, n, ws);
                //@ points_to_limits(buf + p);
                //@ close array::<u8>(buf + p, n, ws);
                //@ div_rem_nonneg((buf + p) as usize, 1);
                // SAFETY: `guard.idx` is in bound and `guard.del_bytes` represent the number of
                // bytes that are erased from the string so the resulting `guard.idx -
                // guard.del_bytes` always represent a valid unicode code point.
                //
                // `guard.del_bytes` >= `ch.len_utf8()`, so taking a slice with `ch.len_utf8()` len
                // is safe.
                ch.encode_utf8(unsafe {
                    crate::slice::from_raw_parts_mut(
                        guard.s.as_mut_ptr().add(guard.idx - guard.del_bytes),
                        ch.len_utf8(),
                    )
                });
                //@ assert slice_mut_ends::<u8>(?sp, buf + p, n);
                //@ end_slice_mut::<u8>(sp, buf + p, n);
                //@ array_join(buf + p);
                //@ array_join(buf);
                //@ drop_drop_u8(n, p, bs);
                //@ assert length(cu) == n;
                //@ overwrite_facts_u8(p, cu, bs, idx + n);
                //@ char_utf8_valid(ch);
                //@ utf8_append(take(p, bs), cu);
            }
            /*@
            if del == 0 {
                assert guard.del_bytes |-> ?del2;
                if del2 == 0 {
                    take_plus_u8(idx, n, bs);
                    char_utf8_valid(ch);
                    utf8_append(take(idx, bs), cu);
                }
            }
            @*/

            // Point idx to the next char
            guard.idx += ch_len;
        }

        //@ close String::retain::SetLenOnDrop_own::<'static>(t, guard);
        drop(guard);
        //@ close_points_to(self);
    }

    /// Inserts a character into this `String` at byte position `idx`.
    ///
    /// Reallocates if `self.capacity()` is insufficient, which may involve copying all
    /// `self.capacity()` bytes. Makes space for the insertion by copying all bytes of
    /// `&self[idx..]` to new positions.
    ///
    /// Note that calling this in a loop can result in quadratic behavior.
    ///
    /// # Panics
    ///
    /// Panics if `idx` is larger than the `String`'s length, or if it does not
    /// lie on a [`char`] boundary.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::with_capacity(3);
    ///
    /// s.insert(0, 'f');
    /// s.insert(1, 'o');
    /// s.insert(2, 'o');
    ///
    /// assert_eq!("foo", s);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[track_caller]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_confusables("set")]
    pub fn insert(&mut self, idx: usize, ch: char)
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <String>.own(t, self0) &*& is_unicode_scalar_value(ch) == true;
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <String>.own(t, self1);
    /*@
    safety_proof {
        open char_own(_t, ch);
        call();
    }
    @*/
    {
        //@ open <String>.own(t, self0);
        //@ open_points_to(self);
        //@ let buf0 = std::vec::Vec_separate_buffer(self0.vec);
        //@ assert std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(_, ?cap0, ?len0, buf0) &*& buf0[..len0] |-> ?bs;
        //@ let self_ref = precreate_ref(self);
        //@ open_ref_init_perm_String(self_ref);
        //@ std::vec::init_ref_Vec(&(*self_ref).vec);
        //@ close_ref_initialized_String(self_ref, 1);
        //@ let k = begin_lifetime();
        //@ close [1/2]ref_initialized_::<String>(self_ref)();
        //@ close scaledp(1/2, ref_initialized_::<String>(self_ref))();
        //@ borrow(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ full_borrow_into_frac(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ frac_borrow_implies_scaled(k, 1/2, ref_initialized_::<String>(self_ref));
        assert!(self.is_char_boundary(idx));
        //@ String_vec_ref_end(&(*self_ref).vec);
        //@ end_lifetime(k);
        //@ borrow_end(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ open scaledp(1/2, ref_initialized_::<String>(self_ref))();
        //@ open [1/2]ref_initialized_::<String>(self_ref)();
        //@ open_ref_initialized_String(self_ref);
        //@ std::vec::end_ref_Vec(&(*self_ref).vec);
        //@ std::vec::Vec_unseparate_buffer(self0.vec);

        //@ let r2 = precreate_ref(self);
        //@ open_ref_init_perm_String(r2);
        //@ std::vec::init_ref_Vec(&(*r2).vec);
        //@ close_ref_initialized_String(r2, 1);
        let len = self.len();
        //@ String_vec_ref_end(&(*r2).vec);
        //@ open_ref_initialized_String(r2);
        //@ std::vec::end_ref_Vec(&(*r2).vec);
        let ch_len = ch.len_utf8();
        self.reserve(ch_len);
        //@ let c = ch as u32 as char;
        //@ assert c == ch;
        //@ char_utf8_valid(ch);
        //@ assert (*self).vec |-> ?v1 &*& std::vec::Vec::<u8, std::alloc::Global>(v1, ?cap1, bs);
        //@ let buf = std::vec::Vec_separate_buffer(v1);
        //@ array_split(buf, idx);
        //@ array_to_array_(buf + idx);
        /*@
        if ch_len <= len - idx {
            array__split(buf + len, ch_len);
            close exists::<option<isize>>(some(ch_len));
        } else {
            array__split(buf + len, idx + ch_len - len);
            array__split(buf + idx + ch_len, len - idx);
            close exists::<option<isize>>(none);
        }
        @*/
        //@ let vr = precreate_ref(&(*self).vec);
        //@ std::vec::init_ref_Vec(vr);

        // Move the bytes starting from `idx` to their new location `ch_len` bytes ahead.
        // SAFETY: Sufficient capacity was reserved, and `idx` is a char boundary.
        unsafe {
            ptr::copy(
                self.vec.as_ptr().add(idx),
                self.vec.as_mut_ptr().add(idx + ch_len),
                len - idx,
            );
        }
        //@ std::vec::end_ref_Vec(vr);
        //@ if ch_len > len - idx { array__join(buf + idx); }

        // Encode the character into the vacated region if `idx != len`,
        // or into the uninitialized spare capacity otherwise.
        // SAFETY: `idx + ch_len` is in bounds in either case, and `idx` is a char boundary.
        unsafe {
            core::char::encode_utf8_raw_unchecked(ch as u32, self.vec.as_mut_ptr().add(idx));
        }

        // Update the length to include the newly added bytes.
        // SAFETY: We just wrote to all locations in the range `idx..len + ch_len`.
        unsafe {
            self.vec.set_len(len + ch_len);
        }
        //@ array__to_array(buf + idx + ch_len, drop(idx, bs));
        //@ array_join(buf + idx);
        //@ if idx == 0 { open array::<u8>(buf, 0, take(idx, bs)); } else { array_join(buf); }
        //@ std::vec::Vec_unseparate_buffer((*self).vec);
        //@ utf8_insert(bs, idx, char_utf8(ch));
        //@ close_points_to(self);
        //@ close <String>.own(t, *self);
    }

    /// Inserts a string slice into this `String` at byte position `idx`.
    ///
    /// Reallocates if `self.capacity()` is insufficient, which may involve copying all
    /// `self.capacity()` bytes. Makes space for the insertion by copying all bytes of
    /// `&self[idx..]` to new positions.
    ///
    /// Note that calling this in a loop can result in quadratic behavior.
    ///
    /// # Panics
    ///
    /// Panics if `idx` is larger than the `String`'s length, or if it does not
    /// lie on a [`char`] boundary.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("bar");
    ///
    /// s.insert_str(0, "foo");
    ///
    /// assert_eq!("foobar", s);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[track_caller]
    #[stable(feature = "insert_str", since = "1.16.0")]
    #[rustc_diagnostic_item = "string_insert_str"]
    pub fn insert_str(&mut self, idx: usize, string: &str)
    /*@
    req thread_token(?t) &*& *self |-> ?self0 &*& <String>.own(t, self0) &*&
        [?fs](string as *u8)[..string.len()] |-> ?cs &*& is_valid_utf8(cs) == true;
    @*/
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <String>.own(t, self1) &*& [fs](string as *u8)[..string.len()] |-> cs;
    /*@
    safety_proof {
        open str_share(?k, _t, string);
        assert [_]exists::<list<u8>>(?cs) &*& [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_array::<u8>(string as *u8, string.len(), cs), q);
        open [f]mk_array::<u8>(string as *u8, string.len(), cs)();
        call();
        close [f]mk_array::<u8>(string as *u8, string.len(), cs)();
        close_frac_borrow(f, mk_array::<u8>(string as *u8, string.len(), cs));
    }
    @*/
    {
        //@ open <String>.own(t, self0);
        //@ open_points_to(self);
        //@ let buf0 = std::vec::Vec_separate_buffer(self0.vec);
        //@ assert std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(_, ?cap0, ?len0, buf0) &*& buf0[..len0] |-> ?bs;
        //@ let self_ref = precreate_ref(self);
        //@ open_ref_init_perm_String(self_ref);
        //@ std::vec::init_ref_Vec(&(*self_ref).vec);
        //@ close_ref_initialized_String(self_ref, 1);
        //@ let k = begin_lifetime();
        //@ close [1/2]ref_initialized_::<String>(self_ref)();
        //@ close scaledp(1/2, ref_initialized_::<String>(self_ref))();
        //@ borrow(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ full_borrow_into_frac(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ frac_borrow_implies_scaled(k, 1/2, ref_initialized_::<String>(self_ref));
        assert!(self.is_char_boundary(idx));
        //@ String_vec_ref_end(&(*self_ref).vec);
        //@ end_lifetime(k);
        //@ borrow_end(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ open scaledp(1/2, ref_initialized_::<String>(self_ref))();
        //@ open [1/2]ref_initialized_::<String>(self_ref)();
        //@ open_ref_initialized_String(self_ref);
        //@ std::vec::end_ref_Vec(&(*self_ref).vec);
        //@ std::vec::Vec_unseparate_buffer(self0.vec);

        //@ let r2 = precreate_ref(self);
        //@ open_ref_init_perm_String(r2);
        //@ std::vec::init_ref_Vec(&(*r2).vec);
        //@ close_ref_initialized_String(r2, 1);
        let len = self.len();
        //@ String_vec_ref_end(&(*r2).vec);
        //@ open_ref_initialized_String(r2);
        //@ std::vec::end_ref_Vec(&(*r2).vec);
        let amt = string.len();
        self.reserve(amt);
        //@ assert (*self).vec |-> ?v1 &*& std::vec::Vec::<u8, std::alloc::Global>(v1, ?cap1, bs);
        //@ let buf = std::vec::Vec_separate_buffer(v1);
        //@ array_split(buf, idx);
        //@ array_to_array_(buf + idx);
        //@ let ms = map(some, drop(idx, bs));
        /*@
        if amt <= len - idx {
            array__split(buf + len, amt);
            close exists::<option<isize>>(some(amt));
        } else {
            array__split(buf + len, idx + amt - len);
            array__split(buf + idx + amt, len - idx);
            close exists::<option<isize>>(none);
        }
        @*/
        //@ let vr = precreate_ref(&(*self).vec);
        //@ std::vec::init_ref_Vec(vr);

        // Move the bytes starting from `idx` to their new location `amt` bytes ahead.
        // SAFETY: Sufficient capacity was just reserved, and `idx` is a char boundary.
        unsafe {
            ptr::copy(self.vec.as_ptr().add(idx), self.vec.as_mut_ptr().add(idx + amt), len - idx);
        }
        //@ std::vec::end_ref_Vec(vr);
        //@ if amt > len - idx { array__join(buf + idx); }

        // Copy the new string slice into the vacated region if `idx != len`,
        // or into the uninitialized spare capacity otherwise.
        // SAFETY: The borrow checker ensures that the source and destination do not overlap.
        unsafe {
            ptr::copy_nonoverlapping(string.as_ptr(), self.vec.as_mut_ptr().add(idx), amt);
        }

        // Update the length to include the newly added bytes.
        // SAFETY: We just wrote to all locations in the range `idx..len + amt`.
        unsafe {
            self.vec.set_len(len + amt);
        }
        //@ array__to_array(buf + idx + amt, drop(idx, bs));
        // Empty pieces start at the same address as the next one, so join only non-empty ones.
        //@ if amt == 0 { open array::<u8>(buf + idx, 0, cs); } else { array_join(buf + idx); }
        //@ if idx == 0 { open array::<u8>(buf, 0, take(idx, bs)); } else { array_join(buf); }
        //@ std::vec::Vec_unseparate_buffer((*self).vec);
        //@ utf8_insert(bs, idx, cs);
        //@ close_points_to(self);
        //@ close <String>.own(t, *self);
    }

    /// Returns a mutable reference to the contents of this `String`.
    ///
    /// # Safety
    ///
    /// This function is unsafe because the returned `&mut Vec` allows writing
    /// bytes which are not valid UTF-8. If this constraint is violated, using
    /// the original `String` after dropping the `&mut Vec` may violate memory
    /// safety, as the rest of the standard library assumes that `String`s are
    /// valid UTF-8.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("hello");
    ///
    /// unsafe {
    ///     let vec = s.as_mut_vec();
    ///     assert_eq!(&[104, 101, 108, 108, 111][..], &vec[..]);
    ///
    ///     vec.reverse();
    /// }
    /// assert_eq!(s, "olleh");
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const unsafe fn as_mut_vec(&mut self) -> &mut Vec<u8>
    //@ req true;
    //@ ens result == &(*self).vec;
    {
        &mut self.vec
    }

    /// Returns the length of this `String`, in bytes, not [`char`]s or
    /// graphemes. In other words, it might not be what a human considers the
    /// length of the string.
    ///
    /// # Examples
    ///
    /// ```
    /// let a = String::from("foo");
    /// assert_eq!(a.len(), 3);
    ///
    /// let fancy_f = String::from("ƒoo");
    /// assert_eq!(fancy_f.len(), 4);
    /// assert_eq!(fancy_f.chars().count(), 3);
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    #[rustc_confusables("length", "size")]
    #[rustc_no_implicit_autorefs]
    pub const fn len(&self) -> usize
    //@ req [?f](*self).vec |-> ?v &*& [?fv]std::vec::Vec::<u8, std::alloc::Global>(v, ?cap, ?bs);
    /*@
    ens [f/2](*self).vec |-> v &*& String_vec_ref(&(*self).vec, ?vec_ref, f) &*& [f/2](*vec_ref |-> v) &*& ref_initialized(vec_ref) &*&
        [fv]std::vec::Vec::<u8, std::alloc::Global>(v, cap, bs) &*& result == length(bs);
    @*/
    /*@
    safety_proof {
        open <String>.share(?k, _t, self);
        assert [_]exists(String_share_info(?v, ?cap, ?len, ?buf, ?bs)) &*& [?q]lifetime_token(k);
        frac_borrow_sep(k, mk_array::<u8>(buf, len, bs), String_spare(buf, len, cap));
        frac_borrow_sep(k, String_vec_fbc(self, v, cap, len, buf), sep_(mk_array::<u8>(buf, len, bs), String_spare(buf, len, cap)));
        let g = open_frac_borrow(k, sep_(String_vec_fbc(self, v, cap, len, buf), sep_(mk_array::<u8>(buf, len, bs), String_spare(buf, len, cap))), q);
        open [g]sep_(String_vec_fbc(self, v, cap, len, buf), sep_(mk_array::<u8>(buf, len, bs), String_spare(buf, len, cap)))();
        open [g]String_vec_fbc(self, v, cap, len, buf)();
        open [g]sep_(mk_array::<u8>(buf, len, bs), String_spare(buf, len, cap))();
        open [g]mk_array::<u8>(buf, len, bs)();
        open [g]String_spare(buf, len, cap)();
        close [g/2]String_vmb_hold(v, cap, len, buf);
        close [g/2]mk_array::<u8>(buf, len, bs)();
        close [g/2]String_spare(buf, len, cap)();
        std::vec::Vec_unseparate_buffer(v);
        let result = call();
        String_vec_ref_end(&(*self).vec);
        std::vec::Vec_separate_buffer(v);
        open [g/2]String_vmb_hold(v, cap, len, buf);
        open [g/2]mk_array::<u8>(buf, len, bs)();
        open [g/2]String_spare(buf, len, cap)();
        close [g]String_spare(buf, len, cap)();
        close [g]mk_array::<u8>(buf, len, bs)();
        close [g]sep_(mk_array::<u8>(buf, len, bs), String_spare(buf, len, cap))();
        close [g]String_vec_fbc(self, v, cap, len, buf)();
        close [g]sep_(String_vec_fbc(self, v, cap, len, buf), sep_(mk_array::<u8>(buf, len, bs), String_spare(buf, len, cap)))();
        close_frac_borrow(g, sep_(String_vec_fbc(self, v, cap, len, buf), sep_(mk_array::<u8>(buf, len, bs), String_spare(buf, len, cap))));
    }
    @*/
    {
        //@ let vec_ref = precreate_ref(&(*self).vec);
        //@ std::vec::init_ref_Vec(vec_ref);
        //@ close String_vec_ref(&(*self).vec, vec_ref, f);
        self.vec.len()
    }

    /// Returns `true` if this `String` has a length of zero, and `false` otherwise.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = String::new();
    /// assert!(v.is_empty());
    ///
    /// v.push('a');
    /// assert!(!v.is_empty());
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    #[rustc_no_implicit_autorefs]
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Splits the string into two at the given byte index.
    ///
    /// Returns a newly allocated `String`. `self` contains bytes `[0, at)`, and
    /// the returned `String` contains bytes `[at, len)`. `at` must be on the
    /// boundary of a UTF-8 code point.
    ///
    /// Note that the capacity of `self` does not change.
    ///
    /// # Panics
    ///
    /// Panics if `at` is not on a `UTF-8` code point boundary, or if it is beyond the last
    /// code point of the string.
    ///
    /// # Examples
    ///
    /// ```
    /// # fn main() {
    /// let mut hello = String::from("Hello, World!");
    /// let world = hello.split_off(7);
    /// assert_eq!(hello, "Hello, ");
    /// assert_eq!(world, "World!");
    /// # }
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[track_caller]
    #[stable(feature = "string_split_off", since = "1.16.0")]
    #[must_use = "use `.truncate()` if you don't need the other half"]
    pub fn split_off(&mut self, at: usize) -> String
    //@ req thread_token(?t) &*& *self |-> ?self0 &*& <String>.own(t, self0);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <String>.own(t, self1) &*& <String>.own(t, result);
    {
        //@ open <String>.own(t, self0);
        //@ open_points_to(self);
        //@ let buf = std::vec::Vec_separate_buffer(self0.vec);
        //@ assert std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(_, ?cap, ?len, buf) &*& buf[..len] |-> ?bs;
        //@ let self_ref = precreate_ref(self);
        //@ open_ref_init_perm_String(self_ref);
        //@ std::vec::init_ref_Vec(&(*self_ref).vec);
        //@ close_ref_initialized_String(self_ref, 1);
        //@ let k = begin_lifetime();
        //@ close [1/2]ref_initialized_::<String>(self_ref)();
        //@ close scaledp(1/2, ref_initialized_::<String>(self_ref))();
        //@ borrow(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ full_borrow_into_frac(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ frac_borrow_implies_scaled(k, 1/2, ref_initialized_::<String>(self_ref));
        assert!(self.is_char_boundary(at));
        //@ String_vec_ref_end(&(*self_ref).vec);
        //@ end_lifetime(k);
        //@ borrow_end(k, scaledp(1/2, ref_initialized_::<String>(self_ref)));
        //@ open scaledp(1/2, ref_initialized_::<String>(self_ref))();
        //@ open [1/2]ref_initialized_::<String>(self_ref)();
        //@ open_ref_initialized_String(self_ref);
        //@ std::vec::end_ref_Vec(&(*self_ref).vec);
        //@ std::vec::Vec_unseparate_buffer(self0.vec);
        //@ utf8_split(bs, at);
        let other = self.vec.split_off(at);
        //@ close_points_to(self);
        //@ close <String>.own(t, *self);
        // SAFETY: `other` contains only valid UTF-8 because `at` is on a `UTF-8` code point boundary.
        unsafe { String::from_utf8_unchecked(other) }
    }

    /// Truncates this `String`, removing all contents.
    ///
    /// While this means the `String` will have a length of zero, it does not
    /// touch its capacity.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("foo");
    ///
    /// s.clear();
    ///
    /// assert!(s.is_empty());
    /// assert_eq!(0, s.len());
    /// assert_eq!(3, s.capacity());
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn clear(&mut self) {
        self.vec.clear()
    }

    /// Removes the specified range from the string in bulk, returning all
    /// removed characters as an iterator.
    ///
    /// The returned iterator keeps a mutable borrow on the string to optimize
    /// its implementation.
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and does not lie on a [`char`] boundary.
    ///
    /// # Leaking
    ///
    /// If the returned iterator goes out of scope without being dropped (due to
    /// [`core::mem::forget`], for example), the string may still contain a copy
    /// of any drained characters, or may have lost characters arbitrarily,
    /// including characters outside the range.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("α is alpha, β is beta");
    /// let beta_offset = s.find('β').unwrap_or(s.len());
    ///
    /// // Remove the range up until the β from the string
    /// let t: String = s.drain(..beta_offset).collect();
    /// assert_eq!(t, "α is alpha, ");
    /// assert_eq!(s, "β is beta");
    ///
    /// // A full range clears the string, like `clear()` does
    /// s.drain(..);
    /// assert_eq!(s, "");
    /// ```
    #[stable(feature = "drain", since = "1.6.0")]
    #[track_caller]
    pub fn drain<'a, R>(&'a mut self, range: R) -> Drain<'a>
    where
        R: RangeBounds<usize>,
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& full_borrow('a, <String>.full_borrow_content(t, self)) &*& <R>.own(t, range);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <Drain<'a>>.own(t, result);
    {
        //@ let klong = open_full_borrow_strong('a, String_full_borrow_content(t, self), q);
        //@ open String_full_borrow_content(t, self)();
        //@ open <String>.own(t, ?self0);
        // Memory safety
        //
        // The String version of Drain does not have the memory safety issues
        // of the vector version. The data is just plain bytes.
        // Because the range removal happens in Drop, if the Drain iterator is leaked,
        // the removal will not happen.
        //@ let r0 = precreate_ref(self);
        //@ open_ref_init_perm_String(r0);
        //@ std::vec::init_ref_Vec(&(*r0).vec);
        //@ close_ref_initialized_String(r0, 1);
        let Range { start, end } = slice::range(range, ..self.len());
        //@ String_vec_ref_end(&(*r0).vec);
        //@ open_ref_initialized_String(r0);
        //@ std::vec::end_ref_Vec(&(*r0).vec);
        //@ let buf = std::vec::Vec_separate_buffer(self0.vec);
        //@ assert std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(_, ?cap, ?len, buf) &*& buf[..len] |-> ?bs;

        //@ let r1 = precreate_ref(self);
        //@ open_ref_init_perm_String(r1);
        //@ std::vec::init_ref_Vec(&(*r1).vec);
        //@ close_ref_initialized_String(r1, 1);
        //@ let k1 = begin_lifetime();
        //@ close [1/2]ref_initialized_::<String>(r1)();
        //@ close scaledp(1/2, ref_initialized_::<String>(r1))();
        //@ borrow(k1, scaledp(1/2, ref_initialized_::<String>(r1)));
        //@ full_borrow_into_frac(k1, scaledp(1/2, ref_initialized_::<String>(r1)));
        //@ frac_borrow_implies_scaled(k1, 1/2, ref_initialized_::<String>(r1));
        assert!(self.is_char_boundary(start));
        //@ String_vec_ref_end(&(*r1).vec);
        //@ end_lifetime(k1);
        //@ borrow_end(k1, scaledp(1/2, ref_initialized_::<String>(r1)));
        //@ open scaledp(1/2, ref_initialized_::<String>(r1))();
        //@ open [1/2]ref_initialized_::<String>(r1)();
        //@ open_ref_initialized_String(r1);
        //@ std::vec::end_ref_Vec(&(*r1).vec);

        //@ let r2 = precreate_ref(self);
        //@ open_ref_init_perm_String(r2);
        //@ std::vec::init_ref_Vec(&(*r2).vec);
        //@ close_ref_initialized_String(r2, 1);
        //@ let k2 = begin_lifetime();
        //@ close [1/2]ref_initialized_::<String>(r2)();
        //@ close scaledp(1/2, ref_initialized_::<String>(r2))();
        //@ borrow(k2, scaledp(1/2, ref_initialized_::<String>(r2)));
        //@ full_borrow_into_frac(k2, scaledp(1/2, ref_initialized_::<String>(r2)));
        //@ frac_borrow_implies_scaled(k2, 1/2, ref_initialized_::<String>(r2));
        assert!(self.is_char_boundary(end));
        //@ String_vec_ref_end(&(*r2).vec);
        //@ end_lifetime(k2);
        //@ borrow_end(k2, scaledp(1/2, ref_initialized_::<String>(r2)));
        //@ open scaledp(1/2, ref_initialized_::<String>(r2))();
        //@ open [1/2]ref_initialized_::<String>(r2)();
        //@ open_ref_initialized_String(r2);
        //@ std::vec::end_ref_Vec(&(*r2).vec);

        // Take out two simultaneous borrows. The &mut String won't be accessed
        // until iteration is over, in Drop.
        let self_ptr = self as *mut _;
        //@ let r3 = precreate_ref(self);
        //@ open_ref_init_perm_String(r3);
        //@ std::vec::init_ref_Vec(&(*r3).vec);
        //@ close_ref_initialized_String(r3, 1);
        //@ let k3 = begin_lifetime();
        //@ close [1/2]ref_initialized_::<String>(r3)();
        //@ close scaledp(1/2, ref_initialized_::<String>(r3))();
        //@ borrow(k3, scaledp(1/2, ref_initialized_::<String>(r3)));
        //@ full_borrow_into_frac(k3, scaledp(1/2, ref_initialized_::<String>(r3)));
        //@ frac_borrow_implies_scaled(k3, 1/2, ref_initialized_::<String>(r3));
        //@ utf8_split(bs, start);
        //@ char_boundary_drop(bs, start, end);
        //@ utf8_split(drop(start, bs), end - start);
        // SAFETY: `slice::range` and `is_char_boundary` do the appropriate bounds checks.
        let chars_iter = unsafe { self.get_unchecked(start..end) }.chars();
        //@ assert chars_iter.as_str().len() == end - start;
        //@ assert chars_iter.as_str() as *u8 == buf + start;
        //@ std::str::Chars_upcast::<'static, 'a>(chars_iter);
        //@ String_vec_ref_end(&(*r3).vec);
        //@ end_lifetime(k3);
        //@ borrow_end(k3, scaledp(1/2, ref_initialized_::<String>(r3)));
        //@ open scaledp(1/2, ref_initialized_::<String>(r3))();
        //@ open [1/2]ref_initialized_::<String>(r3)();
        //@ open_ref_initialized_String(r3);
        //@ std::vec::end_ref_Vec(&(*r3).vec);
        //@ Drain_join3(buf, start, end, len, bs);

        //@ let g = create_ghost_cell::<option<Drain_info>>(some(Drain_info(buf, start, end, start, end - start)));
        //@ close Drain_held(self, g)();
        /*@
        {
            pred Ctx() = true;
            close Ctx();
            produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, Drain_held(self, g), klong, String_full_borrow_content(t, self))() {
                open Ctx();
                Drain_string_to_String(t, self, g);
            } {
                close_full_borrow_strong(klong, String_full_borrow_content(t, self), Drain_held(self, g));
                full_borrow_mono(klong, 'a, Drain_held(self, g));
            }
        }
        @*/
        //@ close Drain_own::<'a>(t, Drain::<'a> { string: self_ptr, start, end, iter: chars_iter });
        Drain { start, end, iter: chars_iter, string: self_ptr }
    }

    /// Converts a `String` into an iterator over the [`char`]s of the string.
    ///
    /// As a string consists of valid UTF-8, we can iterate through a string
    /// by [`char`]. This method returns such an iterator.
    ///
    /// It's important to remember that [`char`] represents a Unicode Scalar
    /// Value, and might not match your idea of what a 'character' is. Iteration
    /// over grapheme clusters may be what you actually want. That functionality
    /// is not provided by Rust's standard library, check crates.io instead.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// let word = String::from("goodbye");
    ///
    /// let mut chars = word.into_chars();
    ///
    /// assert_eq!(Some('g'), chars.next());
    /// assert_eq!(Some('o'), chars.next());
    /// assert_eq!(Some('o'), chars.next());
    /// assert_eq!(Some('d'), chars.next());
    /// assert_eq!(Some('b'), chars.next());
    /// assert_eq!(Some('y'), chars.next());
    /// assert_eq!(Some('e'), chars.next());
    ///
    /// assert_eq!(None, chars.next());
    /// ```
    ///
    /// Remember, [`char`]s might not match your intuition about characters:
    ///
    /// ```
    /// let y = String::from("y̆");
    ///
    /// let mut chars = y.into_chars();
    ///
    /// assert_eq!(Some('y'), chars.next()); // not 'y̆'
    /// assert_eq!(Some('\u{0306}'), chars.next());
    ///
    /// assert_eq!(None, chars.next());
    /// ```
    ///
    /// [`char`]: prim@char
    #[inline]
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "string_into_chars", since = "1.101.0")]
    pub fn into_chars(self) -> IntoChars {
        IntoChars { bytes: self.into_bytes().into_iter() }
    }

    /// Removes the specified range in the string,
    /// and replaces it with the given string.
    /// The given string doesn't need to be the same length as the range.
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and does not lie on a [`char`] boundary.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("α is alpha, β is beta");
    /// let beta_offset = s.find('β').unwrap_or(s.len());
    ///
    /// // Replace the range up until the β from the string
    /// s.replace_range(..beta_offset, "Α is capital alpha; ");
    /// assert_eq!(s, "Α is capital alpha; β is beta");
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "splice", since = "1.27.0")]
    #[track_caller]
    pub fn replace_range<R>(&mut self, range: R, replace_with: &str)
    where
        R: RangeBounds<usize>,
    /*@
    req thread_token(?t) &*& *self |-> ?self0 &*& <String>.own(t, self0) &*& <R>.own(t, range) &*&
        [?fs](replace_with as *u8)[..replace_with.len()] |-> ?cs &*& is_valid_utf8(cs) == true;
    @*/
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <String>.own(t, self1) &*& [fs](replace_with as *u8)[..replace_with.len()] |-> cs;
    /*@
    safety_proof {
        open str_share(?k, _t, replace_with);
        assert [_]exists::<list<u8>>(?cs) &*& [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_array::<u8>(replace_with as *u8, replace_with.len(), cs), q);
        open [f]mk_array::<u8>(replace_with as *u8, replace_with.len(), cs)();
        call();
        close [f]mk_array::<u8>(replace_with as *u8, replace_with.len(), cs)();
        close_frac_borrow(f, mk_array::<u8>(replace_with as *u8, replace_with.len(), cs));
    }
    @*/
    {
        //@ open <String>.own(t, self0);
        //@ open_points_to(self);
        //@ let r0 = precreate_ref(self);
        //@ open_ref_init_perm_String(r0);
        //@ std::vec::init_ref_Vec(&(*r0).vec);
        //@ close_ref_initialized_String(r0, 1);
        // We avoid #81138 (nondeterministic RangeBounds impls) because we only use `range` once, here.
        let checked_range = slice::range(range, ..self.len());
        //@ String_vec_ref_end(&(*r0).vec);
        //@ open_ref_initialized_String(r0);
        //@ std::vec::end_ref_Vec(&(*r0).vec);
        //@ let buf = std::vec::Vec_separate_buffer(self0.vec);
        //@ assert std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(_, ?cap, ?len, buf) &*& buf[..len] |-> ?bs;

        //@ let r1 = precreate_ref(self);
        //@ open_ref_init_perm_String(r1);
        //@ std::vec::init_ref_Vec(&(*r1).vec);
        //@ close_ref_initialized_String(r1, 1);
        //@ let k1 = begin_lifetime();
        //@ close [1/2]ref_initialized_::<String>(r1)();
        //@ close scaledp(1/2, ref_initialized_::<String>(r1))();
        //@ borrow(k1, scaledp(1/2, ref_initialized_::<String>(r1)));
        //@ full_borrow_into_frac(k1, scaledp(1/2, ref_initialized_::<String>(r1)));
        //@ frac_borrow_implies_scaled(k1, 1/2, ref_initialized_::<String>(r1));
        assert!(
            self.is_char_boundary(checked_range.start),
            "start of range should be a character boundary"
        );
        //@ String_vec_ref_end(&(*r1).vec);
        //@ end_lifetime(k1);
        //@ borrow_end(k1, scaledp(1/2, ref_initialized_::<String>(r1)));
        //@ open scaledp(1/2, ref_initialized_::<String>(r1))();
        //@ open [1/2]ref_initialized_::<String>(r1)();
        //@ open_ref_initialized_String(r1);
        //@ std::vec::end_ref_Vec(&(*r1).vec);

        //@ let r2 = precreate_ref(self);
        //@ open_ref_init_perm_String(r2);
        //@ std::vec::init_ref_Vec(&(*r2).vec);
        //@ close_ref_initialized_String(r2, 1);
        //@ let k2 = begin_lifetime();
        //@ close [1/2]ref_initialized_::<String>(r2)();
        //@ close scaledp(1/2, ref_initialized_::<String>(r2))();
        //@ borrow(k2, scaledp(1/2, ref_initialized_::<String>(r2)));
        //@ full_borrow_into_frac(k2, scaledp(1/2, ref_initialized_::<String>(r2)));
        //@ frac_borrow_implies_scaled(k2, 1/2, ref_initialized_::<String>(r2));
        assert!(
            self.is_char_boundary(checked_range.end),
            "end of range should be a character boundary"
        );
        //@ String_vec_ref_end(&(*r2).vec);
        //@ end_lifetime(k2);
        //@ borrow_end(k2, scaledp(1/2, ref_initialized_::<String>(r2)));
        //@ open scaledp(1/2, ref_initialized_::<String>(r2))();
        //@ open [1/2]ref_initialized_::<String>(r2)();
        //@ open_ref_initialized_String(r2);
        //@ std::vec::end_ref_Vec(&(*r2).vec);
        //@ let s = checked_range.start;
        //@ let e = checked_range.end;
        //@ utf8_split(bs, s);
        //@ utf8_split(bs, e);
        //@ std::vec::Vec_unseparate_buffer(self0.vec);

        if replace_with.len() > checked_range.len() {
            self.reserve(replace_with.len() - checked_range.len());
        }
        // SAFETY: We ensure that we're not replacing across a char boundary and
        // that the new contents are valid UTF-8. The only potentially-unsound
        // unwind from `splice` that would leave the string in an invalid state
        // would be from an error growing the allocation, which we protect against
        // by reserving it preemptively.
        unsafe { self.as_mut_vec() }.splice(checked_range, replace_with.bytes());
        //@ utf8_append(cs, drop(e, bs));
        //@ utf8_append(take(s, bs), append(cs, drop(e, bs)));
        //@ close_points_to(self);
        //@ close <String>.own(t, *self);
    }

    /// Replaces the leftmost occurrence of a pattern with another string, in-place.
    ///
    /// This method can be preferred over [`string = string.replacen(..., 1);`][replacen],
    /// as it can use the `String`'s existing capacity to prevent a reallocation if
    /// sufficient space is available.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// #![feature(string_replace_in_place)]
    ///
    /// let mut s = String::from("Test Results: ❌❌❌");
    ///
    /// // Replace the leftmost ❌ with a ✅
    /// s.replace_first('❌', "✅");
    /// assert_eq!(s, "Test Results: ✅❌❌");
    /// ```
    ///
    /// [replacen]: ../../std/primitive.str.html#method.replacen
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "string_replace_in_place", issue = "147949")]
    pub fn replace_first<P: Pattern>(&mut self, from: P, to: &str) {
        let range = match self.match_indices(from).next() {
            Some((start, match_str)) => start..start + match_str.len(),
            None => return,
        };

        self.replace_range(range, to);
    }

    /// Replaces the rightmost occurrence of a pattern with another string, in-place.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// #![feature(string_replace_in_place)]
    ///
    /// let mut s = String::from("Test Results: ❌❌❌");
    ///
    /// // Replace the rightmost ❌ with a ✅
    /// s.replace_last('❌', "✅");
    /// assert_eq!(s, "Test Results: ❌❌✅");
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "string_replace_in_place", issue = "147949")]
    pub fn replace_last<P: Pattern>(&mut self, from: P, to: &str)
    where
        for<'a> P::Searcher<'a>: core::str::pattern::ReverseSearcher<'a>,
    {
        let range = match self.rmatch_indices(from).next() {
            Some((start, match_str)) => start..start + match_str.len(),
            None => return,
        };

        self.replace_range(range, to);
    }

    /// Converts this `String` into a <code>[Box]<[str]></code>.
    ///
    /// Before doing the conversion, this method discards excess capacity like [`shrink_to_fit`].
    /// Note that this call may reallocate and copy the bytes of the string.
    ///
    /// [`shrink_to_fit`]: String::shrink_to_fit
    /// [str]: prim@str "str"
    ///
    /// # Examples
    ///
    /// ```
    /// let s = String::from("hello");
    ///
    /// let b = s.into_boxed_str();
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "box_str", since = "1.4.0")]
    #[must_use = "`self` will be dropped if the result is not used"]
    #[inline]
    pub fn into_boxed_str(self) -> Box<str>
    //@ req thread_token(?t) &*& <String>.own(t, self);
    //@ ens thread_token(t) &*& <std::boxed::Box<str, std::alloc::Global>>.own(t, result);
    {
        //@ open <String>.own(t, self);
        let slice = self.vec.into_boxed_slice();
        // SAFETY: `slice` contains only valid UTF-8 because `String` is guaranteed to be valid UTF-8.
        unsafe { from_boxed_utf8_unchecked(slice) }
    }

    /// Consumes and leaks the `String`, returning a mutable reference to the contents,
    /// `&'a mut str`.
    ///
    /// The caller has free choice over the returned lifetime, including `'static`. Indeed,
    /// this function is ideally used for data that lives for the remainder of the program's life,
    /// as dropping the returned reference will cause a memory leak.
    ///
    /// It does not reallocate or shrink the `String`, so the leaked allocation may include unused
    /// capacity that is not part of the returned slice. If you want to discard excess capacity,
    /// call [`into_boxed_str`], and then [`Box::leak`] instead. However, keep in mind that
    /// trimming the capacity may result in a reallocation and copy.
    ///
    /// [`into_boxed_str`]: Self::into_boxed_str
    ///
    /// # Examples
    ///
    /// ```
    /// let x = String::from("bucket");
    /// let static_ref: &'static mut str = x.leak();
    /// assert_eq!(static_ref, "bucket");
    /// # // FIXME(https://github.com/rust-lang/miri/issues/3670):
    /// # // use -Zmiri-disable-leak-check instead of unleaking in tests meant to leak.
    /// # drop(unsafe { Box::from_raw(static_ref) });
    /// ```
    #[stable(feature = "string_leak", since = "1.72.0")]
    #[inline]
    pub fn leak<'a>(self) -> &'a mut str
    //@ req thread_token(?t) &*& <String>.own(t, self);
    //@ ens thread_token(t) &*& full_borrow('a, <str>.full_borrow_content(t, result));
    {
        //@ open <String>.own(t, self);
        let slice = self.vec.leak();
        // SAFETY: `slice` contains only valid UTF-8 because `String` is guaranteed to be valid UTF-8.
        let r = unsafe { from_utf8_unchecked_mut(slice) };
        //@ close str_full_borrow_content(t, r)();
        //@ borrow('a, <str>.full_borrow_content(t, r));
        //@ leak borrow_end_token('a, <str>.full_borrow_content(t, r));
        r
    }
}

impl FromUtf8Error {
    /// Returns a slice of [`u8`]s bytes that were attempted to convert to a `String`.
    ///
    /// # Examples
    ///
    /// ```
    /// // some invalid bytes, in a vector
    /// let bytes = vec![0, 159];
    ///
    /// let value = String::from_utf8(bytes);
    ///
    /// assert_eq!(&[0, 159], value.unwrap_err().as_bytes());
    /// ```
    #[must_use]
    #[stable(feature = "from_utf8_error_as_bytes", since = "1.26.0")]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..]
    }

    /// Converts the bytes into a `String` lossily, substituting invalid UTF-8
    /// sequences with replacement characters.
    ///
    /// See [`String::from_utf8_lossy`] for more details on replacement of
    /// invalid sequences, and [`String::from_utf8_lossy_owned`] for the
    /// `String` function which corresponds to this function.
    ///
    /// This is useful in conjunction with [`String::from_utf8`] when you need
    /// to branch on whether the bytes are valid UTF-8, but still want to
    /// recover a lossily converted `String` in the error case. Use
    /// [`String::from_utf8_lossy_owned`] if you always need a lossily converted
    /// `String`.
    ///
    /// Since the original [`String::from_utf8`] error records where validation
    /// stopped, this method does not need to re-check the already valid prefix
    /// of the byte sequence.
    ///
    /// # Examples
    ///
    /// ```
    /// // some invalid bytes
    /// let input: Vec<u8> = b"Hello \xF0\x90\x80World".into();
    ///
    /// let (output, had_invalid_utf8) = match String::from_utf8(input) {
    ///     Ok(output) => (output, false),
    ///     Err(error) => {
    ///         // The bytes were not valid UTF-8, but we can still recover a string.
    ///         (error.into_utf8_lossy(), true)
    ///     }
    /// };
    ///
    /// assert_eq!(String::from("Hello �World"), output);
    /// assert!(had_invalid_utf8);
    /// ```
    #[must_use]
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "string_from_utf8_lossy_owned", since = "1.99.0")]
    pub fn into_utf8_lossy(self) -> String {
        const REPLACEMENT: &str = "\u{FFFD}";

        let mut res = {
            let mut v = Vec::with_capacity(self.bytes.len());

            // `Utf8Error::valid_up_to` returns the maximum index of validated
            // UTF-8 bytes. Copy the valid bytes into the output buffer.
            v.extend_from_slice(&self.bytes[..self.error.valid_up_to()]);

            // SAFETY: This is safe because the only bytes present in the buffer
            // were validated as UTF-8 by the call to `String::from_utf8` which
            // produced this `FromUtf8Error`.
            unsafe { String::from_utf8_unchecked(v) }
        };

        let iter = self.bytes[self.error.valid_up_to()..].utf8_chunks();

        for chunk in iter {
            res.push_str(chunk.valid());
            if !chunk.invalid().is_empty() {
                res.push_str(REPLACEMENT);
            }
        }

        res
    }

    /// Returns the bytes that were attempted to convert to a `String`.
    ///
    /// This method is carefully constructed to avoid allocation. It will
    /// consume the error, moving out the bytes, so that a copy of the bytes
    /// does not need to be made.
    ///
    /// # Examples
    ///
    /// ```
    /// // some invalid bytes, in a vector
    /// let bytes = vec![0, 159];
    ///
    /// let value = String::from_utf8(bytes);
    ///
    /// assert_eq!(vec![0, 159], value.unwrap_err().into_bytes());
    /// ```
    #[must_use = "`self` will be dropped if the result is not used"]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    /// Fetch a `Utf8Error` to get more details about the conversion failure.
    ///
    /// The [`Utf8Error`] type provided by [`std::str`] represents an error that may
    /// occur when converting a slice of [`u8`]s to a [`&str`]. In this sense, it's
    /// an analogue to `FromUtf8Error`. See its documentation for more details
    /// on using it.
    ///
    /// [`std::str`]: core::str "std::str"
    /// [`&str`]: prim@str "&str"
    ///
    /// # Examples
    ///
    /// ```
    /// // some invalid bytes, in a vector
    /// let bytes = vec![0, 159];
    ///
    /// let error = String::from_utf8(bytes).unwrap_err().utf8_error();
    ///
    /// // the first byte is invalid here
    /// assert_eq!(1, error.valid_up_to());
    /// ```
    #[must_use]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn utf8_error(&self) -> Utf8Error {
        self.error
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl fmt::Display for FromUtf8Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.error, f)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl fmt::Display for FromUtf16Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            FromUtf16ErrorKind::LoneSurrogate => "invalid utf-16: lone surrogate found",
            FromUtf16ErrorKind::OddBytes => "invalid utf-16: odd number of bytes",
        }
        .fmt(f)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl Error for FromUtf8Error {}

#[stable(feature = "rust1", since = "1.0.0")]
impl Error for FromUtf16Error {}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl Clone for String {
    fn clone(&self) -> Self {
        String { vec: self.vec.clone() }
    }

    /// Clones the contents of `source` into `self`.
    ///
    /// This method is preferred over simply assigning `source.clone()` to `self`,
    /// as it avoids reallocation if possible.
    fn clone_from(&mut self, source: &Self) {
        self.vec.clone_from(&source.vec);
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl FromIterator<char> for String {
    fn from_iter<I: IntoIterator<Item = char>>(iter: I) -> String {
        FromCharIterSpec::to_string_spec(iter.into_iter())
    }
}

#[cfg(not(no_global_oom_handling))]
trait FromCharIterSpec: Iterator<Item = char> {
    fn to_string_spec(self) -> String;
}

#[cfg(not(no_global_oom_handling))]
impl<T> FromCharIterSpec for T
where
    T: Iterator<Item = char>,
{
    default fn to_string_spec(self) -> String {
        let mut buf = String::with_capacity(self.size_hint().0);
        buf.extend(self);
        buf
    }
}

#[cfg(not(no_global_oom_handling))]
impl FromCharIterSpec for core::str::EscapeDefault<'_> {
    fn to_string_spec(self) -> String {
        // go through the ToString specialization
        self.to_string()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "string_from_iter_by_ref", since = "1.17.0")]
impl<'a> FromIterator<&'a char> for String {
    fn from_iter<I: IntoIterator<Item = &'a char>>(iter: I) -> String {
        let mut buf = String::new();
        buf.extend(iter);
        buf
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl<'a> FromIterator<&'a str> for String {
    fn from_iter<I: IntoIterator<Item = &'a str>>(iter: I) -> String {
        let mut buf = String::new();
        buf.extend(iter);
        buf
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "extend_string", since = "1.4.0")]
impl FromIterator<String> for String {
    fn from_iter<I: IntoIterator<Item = String>>(iter: I) -> String {
        let mut iterator = iter.into_iter();

        // Because we're iterating over `String`s, we can avoid at least
        // one allocation by getting the first string from the iterator
        // and appending to it all the subsequent strings.
        match iterator.next() {
            None => String::new(),
            Some(mut buf) => {
                buf.extend(iterator);
                buf
            }
        }
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "box_str2", since = "1.45.0")]
impl<A: Allocator> FromIterator<Box<str, A>> for String {
    fn from_iter<I: IntoIterator<Item = Box<str, A>>>(iter: I) -> String {
        let mut buf = String::new();
        buf.extend(iter);
        buf
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "herd_cows", since = "1.19.0")]
impl<'a> FromIterator<Cow<'a, str>> for String {
    fn from_iter<I: IntoIterator<Item = Cow<'a, str>>>(iter: I) -> String {
        let mut iterator = iter.into_iter();

        // Because we're iterating over CoWs, we can (potentially) avoid at least
        // one allocation by getting the first item and appending to it all the
        // subsequent items.
        match iterator.next() {
            None => String::new(),
            Some(cow) => {
                let mut buf = cow.into_owned();
                buf.extend(iterator);
                buf
            }
        }
    }
}

#[cfg(not(no_global_oom_handling))]
#[unstable(feature = "ascii_char", issue = "110998")]
impl FromIterator<core::ascii::Char> for String {
    fn from_iter<I: IntoIterator<Item = core::ascii::Char>>(iter: I) -> Self {
        let buf = iter.into_iter().map(core::ascii::Char::to_u8).collect();
        // SAFETY: `buf` is guaranteed to be valid UTF-8 because the `core::ascii::Char` type
        // only contains ASCII values (0x00-0x7F), which are valid UTF-8.
        unsafe { String::from_utf8_unchecked(buf) }
    }
}

#[cfg(not(no_global_oom_handling))]
#[unstable(feature = "ascii_char", issue = "110998")]
impl<'a> FromIterator<&'a core::ascii::Char> for String {
    fn from_iter<I: IntoIterator<Item = &'a core::ascii::Char>>(iter: I) -> Self {
        let buf = iter.into_iter().copied().map(core::ascii::Char::to_u8).collect();
        // SAFETY: `buf` is guaranteed to be valid UTF-8 because the `core::ascii::Char` type
        // only contains ASCII values (0x00-0x7F), which are valid UTF-8.
        unsafe { String::from_utf8_unchecked(buf) }
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl Extend<char> for String {
    fn extend<I: IntoIterator<Item = char>>(&mut self, iter: I) {
        SpecExtendChars::spec_extend_into(iter, self);
    }

    #[inline]
    fn extend_one(&mut self, c: char) {
        self.push(c);
    }

    #[inline]
    fn extend_reserve(&mut self, additional: usize) {
        self.reserve(additional);
    }
}

#[cfg(not(no_global_oom_handling))]
trait SpecExtendChars {
    fn spec_extend_into(self, s: &mut String);
}

#[cfg(not(no_global_oom_handling))]
impl<T: IntoIterator<Item = char>> SpecExtendChars for T {
    default fn spec_extend_into(self, target: &mut String) {
        let iterator = self.into_iter();
        let (lower_bound, _) = iterator.size_hint();
        target.reserve(lower_bound);
        iterator.for_each(move |c| target.push(c));
    }
}

#[cfg(not(no_global_oom_handling))]
impl SpecExtendChars for core::str::EscapeDefault<'_> {
    fn spec_extend_into(self, target: &mut String) {
        target.extend_from_escape_default(self);
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "extend_ref", since = "1.2.0")]
impl<'a> Extend<&'a char> for String {
    fn extend<I: IntoIterator<Item = &'a char>>(&mut self, iter: I) {
        self.extend(iter.into_iter().cloned());
    }

    #[inline]
    fn extend_one(&mut self, &c: &'a char) {
        self.push(c);
    }

    #[inline]
    fn extend_reserve(&mut self, additional: usize) {
        self.reserve(additional);
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl<'a> Extend<&'a str> for String {
    fn extend<I: IntoIterator<Item = &'a str>>(&mut self, iter: I) {
        <I as SpecExtendStr>::spec_extend_into(iter, self)
    }

    #[inline]
    fn extend_one(&mut self, s: &'a str) {
        self.push_str(s);
    }
}

#[cfg(not(no_global_oom_handling))]
trait SpecExtendStr {
    fn spec_extend_into(self, s: &mut String);
}

#[cfg(not(no_global_oom_handling))]
impl<'a, T: IntoIterator<Item = &'a str>> SpecExtendStr for T {
    default fn spec_extend_into(self, target: &mut String) {
        self.into_iter().for_each(move |s| target.push_str(s));
    }
}

#[cfg(not(no_global_oom_handling))]
impl SpecExtendStr for [&str] {
    fn spec_extend_into(self, target: &mut String) {
        target.push_str_slice(&self);
    }
}

#[cfg(not(no_global_oom_handling))]
impl<const N: usize> SpecExtendStr for [&str; N] {
    fn spec_extend_into(self, target: &mut String) {
        target.push_str_slice(&self[..]);
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "box_str2", since = "1.45.0")]
impl<A: Allocator> Extend<Box<str, A>> for String {
    fn extend<I: IntoIterator<Item = Box<str, A>>>(&mut self, iter: I) {
        iter.into_iter().for_each(move |s| self.push_str(&s));
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "extend_string", since = "1.4.0")]
impl Extend<String> for String {
    fn extend<I: IntoIterator<Item = String>>(&mut self, iter: I) {
        iter.into_iter().for_each(move |s| self.push_str(&s));
    }

    #[inline]
    fn extend_one(&mut self, s: String) {
        self.push_str(&s);
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "herd_cows", since = "1.19.0")]
impl<'a> Extend<Cow<'a, str>> for String {
    fn extend<I: IntoIterator<Item = Cow<'a, str>>>(&mut self, iter: I) {
        iter.into_iter().for_each(move |s| self.push_str(&s));
    }

    #[inline]
    fn extend_one(&mut self, s: Cow<'a, str>) {
        self.push_str(&s);
    }
}

#[cfg(not(no_global_oom_handling))]
#[unstable(feature = "ascii_char", issue = "110998")]
impl Extend<core::ascii::Char> for String {
    #[inline]
    fn extend<I: IntoIterator<Item = core::ascii::Char>>(&mut self, iter: I) {
        self.vec.extend(iter.into_iter().map(|c| c.to_u8()));
    }

    #[inline]
    fn extend_one(&mut self, c: core::ascii::Char) {
        self.vec.push(c.to_u8());
    }
}

#[cfg(not(no_global_oom_handling))]
#[unstable(feature = "ascii_char", issue = "110998")]
impl<'a> Extend<&'a core::ascii::Char> for String {
    #[inline]
    fn extend<I: IntoIterator<Item = &'a core::ascii::Char>>(&mut self, iter: I) {
        self.extend(iter.into_iter().cloned());
    }

    #[inline]
    fn extend_one(&mut self, c: &'a core::ascii::Char) {
        self.vec.push(c.to_u8());
    }
}

/// A convenience impl that delegates to the impl for `&str`.
///
/// # Examples
///
/// ```
/// assert_eq!(String::from("Hello world").find("world"), Some(6));
/// ```
#[unstable(
    feature = "pattern",
    reason = "API not fully fleshed out and ready to be stabilized",
    issue = "27721"
)]
unsafe impl<'b> Pattern for &'b String {
    type Searcher<'a> = <&'b str as Pattern>::Searcher<'a>;

    fn into_searcher(self, haystack: &str) -> <&'b str as Pattern>::Searcher<'_> {
        self[..].into_searcher(haystack)
    }

    #[inline]
    fn is_contained_in(self, haystack: &str) -> bool {
        self[..].is_contained_in(haystack)
    }

    #[inline]
    fn is_prefix_of(self, haystack: &str) -> bool {
        self[..].is_prefix_of(haystack)
    }

    #[inline]
    fn strip_prefix_of(self, haystack: &str) -> Option<&str> {
        self[..].strip_prefix_of(haystack)
    }

    #[inline]
    fn is_suffix_of<'a>(self, haystack: &'a str) -> bool
    where
        Self::Searcher<'a>: core::str::pattern::ReverseSearcher<'a>,
    {
        self[..].is_suffix_of(haystack)
    }

    #[inline]
    fn strip_suffix_of<'a>(self, haystack: &'a str) -> Option<&'a str>
    where
        Self::Searcher<'a>: core::str::pattern::ReverseSearcher<'a>,
    {
        self[..].strip_suffix_of(haystack)
    }

    #[inline]
    fn as_utf8_pattern(&self) -> Option<Utf8Pattern<'_>> {
        Some(Utf8Pattern::StringPattern(self.as_str()))
    }
}

macro_rules! impl_eq {
    ($lhs:ty, $rhs: ty) => {
        #[stable(feature = "rust1", since = "1.0.0")]
        impl PartialEq<$rhs> for $lhs {
            #[inline]
            fn eq(&self, other: &$rhs) -> bool {
                PartialEq::eq(&self[..], &other[..])
            }
            #[inline]
            fn ne(&self, other: &$rhs) -> bool {
                PartialEq::ne(&self[..], &other[..])
            }
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl PartialEq<$lhs> for $rhs {
            #[inline]
            fn eq(&self, other: &$lhs) -> bool {
                PartialEq::eq(&self[..], &other[..])
            }
            #[inline]
            fn ne(&self, other: &$lhs) -> bool {
                PartialEq::ne(&self[..], &other[..])
            }
        }
    };
}

impl_eq! { String, str }
impl_eq! { String, &str }
#[cfg(not(no_global_oom_handling))]
impl_eq! { Cow<'_, str>, str }
#[cfg(not(no_global_oom_handling))]
impl_eq! { Cow<'_, str>, &'_ str }
#[cfg(not(no_global_oom_handling))]
impl_eq! { Cow<'_, str>, String }

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_default", issue = "143894")]
const impl Default for String {
    /// Creates an empty `String`.
    #[inline]
    fn default() -> String {
        String::new()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl fmt::Display for String {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&**self, f)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl fmt::Debug for String {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl hash::Hash for String {
    #[inline]
    fn hash<H: hash::Hasher>(&self, hasher: &mut H) {
        (**self).hash(hasher)
    }
}

/// Implements the `+` operator for concatenating two strings.
///
/// This consumes the `String` on the left-hand side and re-uses its buffer (growing it if
/// necessary). This is done to avoid allocating a new `String` and copying the entire contents on
/// every operation, which would lead to *O*(*n*^2) running time when building an *n*-byte string by
/// repeated concatenation.
///
/// The string on the right-hand side is only borrowed; its contents are copied into the returned
/// `String`.
///
/// # Examples
///
/// Concatenating two `String`s takes the first by value and borrows the second:
///
/// ```
/// let a = String::from("hello");
/// let b = String::from(" world");
/// let c = a + &b;
/// // `a` is moved and can no longer be used here.
/// ```
///
/// If you want to keep using the first `String`, you can clone it and append to the clone instead:
///
/// ```
/// let a = String::from("hello");
/// let b = String::from(" world");
/// let c = a.clone() + &b;
/// // `a` is still valid here.
/// ```
///
/// Concatenating `&str` slices can be done by converting the first to a `String`:
///
/// ```
/// let a = "hello";
/// let b = " world";
/// let c = a.to_string() + b;
/// ```
#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl Add<&str> for String {
    type Output = String;

    #[inline]
    fn add(mut self, other: &str) -> String
    /*@
    req thread_token(?t) &*& <String>.own(t, self) &*&
        [?fs](other as *u8)[..other.len()] |-> ?cs &*& is_valid_utf8(cs) == true;
    @*/
    //@ ens thread_token(t) &*& <String>.own(t, result) &*& [fs](other as *u8)[..other.len()] |-> cs;
    /*@
    safety_proof {
        open str_share(?k, _t, other);
        assert [_]exists::<list<u8>>(?cs) &*& [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_array::<u8>(other as *u8, other.len(), cs), q);
        open [f]mk_array::<u8>(other as *u8, other.len(), cs)();
        call();
        close [f]mk_array::<u8>(other as *u8, other.len(), cs)();
        close_frac_borrow(f, mk_array::<u8>(other as *u8, other.len(), cs));
    }
    @*/
    {
        self.push_str(other);
        //@ open_points_to(&self);
        self
    }
}

/// Implements the `+=` operator for appending to a `String`.
///
/// This has the same behavior as the [`push_str`][String::push_str] method.
#[cfg(not(no_global_oom_handling))]
#[stable(feature = "stringaddassign", since = "1.12.0")]
impl AddAssign<&str> for String {
    #[inline]
    fn add_assign(&mut self, other: &str) {
        self.push_str(other);
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I> ops::Index<I> for String
where
    I: slice::SliceIndex<str>,
{
    type Output = I::Output;

    #[inline]
    fn index(&self, index: I) -> &I::Output
    // S11b, TRUSTED (listed in README.md). The body is
    // `index.index(self.as_str())`: `as_str` is proved, and for I = RangeFrom<usize> core's `index` is the str rule S12 states.
    // Usable only for RangeFrom<usize> (the req). Bookkeeping as in the proved `deref` spec.
    /*@
    req typeid(I) == typeid(std::ops::RangeFrom<usize>) &*&
        [?f](*self).vec |-> ?v &*& [f]std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, ?cap, ?len, ?buf) &*&
        [f]buf[..len] |-> ?bs &*& is_valid_utf8(bs) == true &*&
        [_]frac_borrow(?k, ref_initialized_(self)) &*& [?q]lifetime_token(k);
    @*/
    /*@
    ens [f/2](*self).vec |-> v &*& String_vec_ref(&(*self).vec, ?vec_ref, f) &*& [f/2](*vec_ref |-> v) &*& ref_initialized(vec_ref) &*&
        [f]std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, cap, len, buf) &*&
        std::slice::range_from_start(index) <= len &*& is_char_boundary(bs, std::slice::range_from_start(index)) == true &*&
        [f]buf[..std::slice::range_from_start(index)] |-> take(std::slice::range_from_start(index), bs) &*&
        result as *u8 == buf + std::slice::range_from_start(index) &*&
        pointer_metadata_as_usize((result as pointer).metadata) == len - std::slice::range_from_start(index) &*&
        [f](result as *u8)[..len - std::slice::range_from_start(index)] |-> drop(std::slice::range_from_start(index), bs) &*&
        [q]lifetime_token(k);
    @*/
    //@ safety_proof { assume(false); }
    //@ assume_correct
    {
        index.index(self.as_str())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<I> ops::IndexMut<I> for String
where
    I: slice::SliceIndex<str>,
{
    #[inline]
    fn index_mut(&mut self, index: I) -> &mut I::Output {
        index.index_mut(self.as_mut_str())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl ops::Deref for String {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str
    // R2 (TRUSTED): the bytes need not be valid UTF-8 if the caller holds `String_retain_permit(buf)`,
    // which only `String::retain` makes. The result claims no validity. With valid bytes this is the spec proved before
    // (the body, `self.as_str()`, is unchanged); `assume_correct` covers the other case, where `from_utf8_unchecked`'s
    // documented precondition does not hold (the language-level question #725 also put to the committee).
    /*@
    req [?f](*self).vec |-> ?v &*& [f]std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, ?cap, ?len, ?buf) &*&
        [f]buf[..len] |-> ?bs &*& (if is_valid_utf8(bs) { true } else { [_]String_retain_permit(buf) }) &*&
        [_]frac_borrow(?k, ref_initialized_(self)) &*& [?q]lifetime_token(k);
    @*/
    /*@
    ens [f/2](*self).vec |-> v &*& String_vec_ref(&(*self).vec, ?vec_ref, f) &*& [f/2](*vec_ref |-> v) &*& ref_initialized(vec_ref) &*&
        [f]std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, cap, len, buf) &*&
        [f]buf[..len] |-> bs &*& result as *u8 == buf &*& result.len() == len &*& [q]lifetime_token(k);
    @*/
    /*@
    safety_proof {
        assert [_]String_share(?k0, _t, self);
        String_share_ref_initialized(k0, self);
        open <String>.share(?k, _t, self);
        assert [_]exists(String_share_info(?v, ?cap, ?len, ?buf, ?bs)) &*& [?q]lifetime_token(k);
        let f1 = open_frac_borrow(k, String_vec_fbc(self, v, cap, len, buf), q/4);
        let f2 = open_frac_borrow(k, mk_array::<u8>(buf, len, bs), q/4);
        open [f1]String_vec_fbc(self, v, cap, len, buf)();
        open [f2]mk_array::<u8>(buf, len, bs)();
        let g = if f1 < f2 { f1 } else { f2 };
        if f1 < f2 { close [f2 - g]mk_array::<u8>(buf, len, bs)(); } else if f2 < f1 { close [f1 - g]String_vec_fbc(self, v, cap, len, buf)(); }
        let result = call();
        String_vec_ref_end(&(*self).vec);
        close [g]mk_array::<u8>(buf, len, bs)();
        close [g]String_vec_fbc(self, v, cap, len, buf)();
        close_frac_borrow(f2, mk_array::<u8>(buf, len, bs));
        close_frac_borrow(f1, String_vec_fbc(self, v, cap, len, buf));
        close exists(bs);
        close str_share(k, _t, result);
        leak str_share(k, _t, result);
    }
    @*/
    //@ assume_correct
    {
        self.as_str()
    }
}

#[unstable(feature = "deref_pure_trait", issue = "87121")]
unsafe impl ops::DerefPure for String {}

#[stable(feature = "derefmut_for_string", since = "1.3.0")]
impl ops::DerefMut for String {
    #[inline]
    fn deref_mut(&mut self) -> &mut str
    // R2 (TRUSTED): only for `String::retain` (needs its permit). Gives the buffer's address; no
    // access is given or taken, so the bytes may be anything. Its safe contract is not checked (`safety_proof` below).
    /*@
    req (*self).vec |-> ?v &*& std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, ?cap, ?len, ?buf) &*&
        [_]String_retain_permit(buf);
    @*/
    /*@
    ens (*self).vec |-> v &*& std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, cap, len, buf) &*&
        result as *u8 == buf &*& result.len() == len;
    @*/
    //@ safety_proof { assume(false); }
    //@ assume_correct
    {
        self.as_mut_str()
    }
}

/// A type alias for [`!`].
///
/// This alias exists for backwards compatibility, and may be eventually deprecated.
#[stable(feature = "str_parse_error", since = "1.5.0")]
pub type ParseError = !;

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl FromStr for String {
    type Err = !;
    #[inline]
    fn from_str(s: &str) -> Result<String, !> {
        Ok(String::from(s))
    }
}

/// A trait for converting a value to a `String`.
///
/// This trait is automatically implemented for any type which implements the
/// [`Display`] trait. As such, `ToString` shouldn't be implemented directly:
/// [`Display`] should be implemented instead, and you get the `ToString`
/// implementation for free.
///
/// [`Display`]: fmt::Display
#[rustc_diagnostic_item = "ToString"]
#[stable(feature = "rust1", since = "1.0.0")]
pub trait ToString {
    /// Converts the given value to a `String`.
    ///
    /// # Examples
    ///
    /// ```
    /// let i = 5;
    /// let five = String::from("5");
    ///
    /// assert_eq!(five, i.to_string());
    /// ```
    #[rustc_conversion_suggestion]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_diagnostic_item = "to_string_method"]
    fn to_string(&self) -> String;
}

/// # Panics
///
/// In this implementation, the `to_string` method panics
/// if the `Display` implementation returns an error.
/// This indicates an incorrect `Display` implementation
/// since `fmt::Write for String` never returns an error itself.
#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl<T: fmt::Display + ?Sized> ToString for T {
    #[inline]
    fn to_string(&self) -> String {
        <Self as SpecToString>::spec_to_string(self)
    }
}

#[cfg(not(no_global_oom_handling))]
trait SpecToString {
    fn spec_to_string(&self) -> String;
}

#[cfg(not(no_global_oom_handling))]
impl<T: fmt::Display + ?Sized> SpecToString for T {
    // A common guideline is to not inline generic functions. However,
    // removing `#[inline]` from this method causes non-negligible regressions.
    // See <https://github.com/rust-lang/rust/pull/74852>, the last attempt
    // to try to remove it.
    #[inline]
    default fn spec_to_string(&self) -> String {
        let mut buf = String::new();
        let mut formatter =
            core::fmt::Formatter::new(&mut buf, core::fmt::FormattingOptions::new());
        // Bypass format_args!() to avoid write_str with zero-length strs
        fmt::Display::fmt(self, &mut formatter)
            .expect("a Display implementation returned an error unexpectedly");
        buf
    }
}

#[cfg(not(no_global_oom_handling))]
impl SpecToString for core::ascii::Char {
    #[inline]
    fn spec_to_string(&self) -> String {
        self.as_str().to_owned()
    }
}

#[cfg(not(no_global_oom_handling))]
impl SpecToString for char {
    #[inline]
    fn spec_to_string(&self) -> String {
        String::from(self.encode_utf8(&mut [0; char::MAX_LEN_UTF8]))
    }
}

#[cfg(not(no_global_oom_handling))]
impl SpecToString for bool {
    #[inline]
    fn spec_to_string(&self) -> String {
        String::from(if *self { "true" } else { "false" })
    }
}

macro_rules! impl_to_string {
    ($($signed:ident, $unsigned:ident,)*) => {
        $(
        #[cfg(not(no_global_oom_handling))]
        #[cfg(not(feature = "optimize_for_size"))]
        impl SpecToString for $signed {
            #[inline]
            fn spec_to_string(&self) -> String {
                const SIZE: usize = $signed::MAX.ilog10() as usize + 1;
                let mut buf = [core::mem::MaybeUninit::<u8>::uninit(); SIZE];
                // Only difference between signed and unsigned are these 8 lines.
                let mut out;
                if *self < 0 {
                    out = String::with_capacity(SIZE + 1);
                    out.push('-');
                } else {
                    out = String::with_capacity(SIZE);
                }

                // SAFETY: `buf` is always big enough to contain all the digits.
                unsafe { out.push_str(self.unsigned_abs()._fmt(&mut buf)); }
                out
            }
        }
        #[cfg(not(no_global_oom_handling))]
        #[cfg(not(feature = "optimize_for_size"))]
        impl SpecToString for $unsigned {
            #[inline]
            fn spec_to_string(&self) -> String {
                const SIZE: usize = $unsigned::MAX.ilog10() as usize + 1;
                let mut buf = [core::mem::MaybeUninit::<u8>::uninit(); SIZE];

                // SAFETY: `buf` is always big enough to contain all the digits.
                unsafe { self._fmt(&mut buf).to_string() }
            }
        }
        )*
    }
}

impl_to_string! {
    i8, u8,
    i16, u16,
    i32, u32,
    i64, u64,
    isize, usize,
    i128, u128,
}

#[cfg(not(no_global_oom_handling))]
#[cfg(feature = "optimize_for_size")]
impl SpecToString for u8 {
    #[inline]
    fn spec_to_string(&self) -> String {
        let mut buf = String::with_capacity(3);
        let mut n = *self;
        if n >= 10 {
            if n >= 100 {
                buf.push((b'0' + n / 100) as char);
                n %= 100;
            }
            buf.push((b'0' + n / 10) as char);
            n %= 10;
        }
        buf.push((b'0' + n) as char);
        buf
    }
}

#[cfg(not(no_global_oom_handling))]
#[cfg(feature = "optimize_for_size")]
impl SpecToString for i8 {
    #[inline]
    fn spec_to_string(&self) -> String {
        let mut buf = String::with_capacity(4);
        if self.is_negative() {
            buf.push('-');
        }
        let mut n = self.unsigned_abs();
        if n >= 10 {
            if n >= 100 {
                buf.push('1');
                n -= 100;
            }
            buf.push((b'0' + n / 10) as char);
            n %= 10;
        }
        buf.push((b'0' + n) as char);
        buf
    }
}

#[cfg(not(no_global_oom_handling))]
macro_rules! to_string_str {
    {$($type:ty,)*} => {
        $(
            impl SpecToString for $type {
                #[inline]
                fn spec_to_string(&self) -> String {
                    let s: &str = self;
                    String::from(s)
                }
            }
        )*
    };
}

#[cfg(not(no_global_oom_handling))]
to_string_str! {
    Cow<'_, str>,
    String,
    // Generic/generated code can sometimes have multiple, nested references
    // for strings, including `&&&str`s that would never be written
    // by hand.
    &&&&&&&&&&&&str,
    &&&&&&&&&&&str,
    &&&&&&&&&&str,
    &&&&&&&&&str,
    &&&&&&&&str,
    &&&&&&&str,
    &&&&&&str,
    &&&&&str,
    &&&&str,
    &&&str,
    &&str,
    &str,
    str,
}

#[cfg(not(no_global_oom_handling))]
impl SpecToString for fmt::Arguments<'_> {
    #[inline]
    fn spec_to_string(&self) -> String {
        crate::fmt::format(*self)
    }
}

#[cfg(not(no_global_oom_handling))]
impl SpecToString for core::str::EscapeDefault<'_> {
    fn spec_to_string(&self) -> String {
        let mut s = String::new();
        s.extend_from_escape_default(self.clone());
        s
    }
}

#[cfg(not(no_global_oom_handling))]
impl String {
    #[inline]
    fn extend_from_escape_default(&mut self, escaper: core::str::EscapeDefault<'_>) {
        let (front, middle, tail) = escaper.into_parts();
        let lengths = front.as_ref().map_or_default(|f| f.size_hint().0)
            + middle.as_ref().map_or_default(|m| m.size_hint().0)
            + tail.as_ref().map_or_default(|t| t.size_hint().0);
        self.reserve(lengths);

        if let Some(front) = front {
            self.extend(front);
        }
        if let Some(middle) = middle {
            /// Ensures a spare capacity of N bytes and then passes that as MaybeUninit
            /// slice to a closure that returns the bytes written, then
            /// updates the length.
            ///
            /// # Safety:
            ///
            /// The caller must initialize the number of bytes returned by the closure.
            #[inline]
            unsafe fn with_spare<const N: usize, T>(
                bytes: &mut Vec<u8>,
                then: impl FnOnce(&mut [MaybeUninit<T>; N]) -> usize,
            ) {
                const {
                    assert!(core::mem::size_of::<T>() == 1);
                }
                bytes.reserve(N);
                let old_len = bytes.len();
                // SAFETY: We reserved enough space for the requested number of bytes.
                unsafe {
                    let spare: &mut [MaybeUninit<T>; N] = bytes
                        .spare_capacity_mut()
                        .as_mut_ptr()
                        .cast::<T>()
                        .cast_uninit()
                        .cast_array::<N>()
                        .as_mut_unchecked();
                    let written = then(spare);
                    bytes.set_len(old_len + written);
                }
            }

            for c in middle {
                match c {
                    '\'' | '\"' | '\\' => {
                        self.push('\\');
                        self.push(c);
                    }
                    '\x20'..='\x7e' => self.push(c),
                    '\t' => {
                        self.push('\\');
                        self.push('t');
                    }
                    '\r' => {
                        self.push('\\');
                        self.push('r');
                    }
                    '\n' => {
                        self.push('\\');
                        self.push('n');
                    }
                    c => {
                        // SAFETY: We only let the function write ascii chars, so it remains valid utf8.
                        // and it returns the number of bytes written, so so with_spare ensures the rest for us.
                        unsafe {
                            with_spare::<10, ascii::Char>(self.as_mut_vec(), |spare| {
                                escape_unicode_into(spare, c)
                            });
                        }
                    }
                }
            }
        }

        if let Some(tail) = tail {
            self.extend(tail);
        }
    }
}

#[cfg(not(no_global_oom_handling))]
#[inline]
// adapted from core::escape::escape_unicode, but it's left-aligned instead of right-aligned.
fn escape_unicode_into(output: &mut [MaybeUninit<ascii::Char>; 10], c: char) -> usize {
    const HEX_DIGITS: [ascii::Char; 16] = *b"0123456789abcdef".as_ascii().unwrap();

    let c = c as u32;
    // OR-ing `1` ensures that for `c == 0` the code computes that
    // one digit should be printed.
    let prefix_skip = (c | 1).leading_zeros() as usize / 4 - 2;

    // Always write all digits, but for shorter representations the unused
    // digits get overwritten by later writes.
    output[3usize.saturating_sub(prefix_skip)].write(HEX_DIGITS[((c >> 20) & 15) as usize]);
    output[4usize.saturating_sub(prefix_skip)].write(HEX_DIGITS[((c >> 16) & 15) as usize]);
    output[5usize.saturating_sub(prefix_skip)].write(HEX_DIGITS[((c >> 12) & 15) as usize]);
    output[6usize.saturating_sub(prefix_skip)].write(HEX_DIGITS[((c >> 8) & 15) as usize]);
    output[7usize.saturating_sub(prefix_skip)].write(HEX_DIGITS[((c >> 4) & 15) as usize]);
    output[8usize.saturating_sub(prefix_skip)].write(HEX_DIGITS[(c & 15) as usize]);

    output[0].write(ascii::Char::ReverseSolidus);
    output[1].write(ascii::Char::SmallU);
    output[2].write(ascii::Char::LeftCurlyBracket);
    output[9 - prefix_skip].write(ascii::Char::RightCurlyBracket);

    10 - prefix_skip
}

#[stable(feature = "rust1", since = "1.0.0")]
impl AsRef<str> for String {
    #[inline]
    fn as_ref(&self) -> &str {
        self
    }
}

#[stable(feature = "string_as_mut", since = "1.43.0")]
impl AsMut<str> for String {
    #[inline]
    fn as_mut(&mut self) -> &mut str {
        self
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl AsRef<[u8]> for String {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_bytes()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl From<&str> for String {
    /// Converts a `&str` into a [`String`].
    ///
    /// The result is allocated on the heap.
    #[inline]
    fn from(s: &str) -> String {
        s.to_owned()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "from_mut_str_for_string", since = "1.44.0")]
impl From<&mut str> for String {
    /// Converts a `&mut str` into a [`String`].
    ///
    /// The result is allocated on the heap.
    #[inline]
    fn from(s: &mut str) -> String {
        s.to_owned()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "from_ref_string", since = "1.35.0")]
impl From<&String> for String {
    /// Converts a `&String` into a [`String`].
    ///
    /// This clones `s` and returns the clone.
    #[inline]
    fn from(s: &String) -> String {
        s.clone()
    }
}

// note: test pulls in std, which causes errors here
#[stable(feature = "string_from_box", since = "1.18.0")]
impl From<Box<str>> for String {
    /// Converts the given boxed `str` slice to a [`String`].
    /// It is notable that the `str` slice is owned.
    ///
    /// # Examples
    ///
    /// ```
    /// let s1: String = String::from("hello world");
    /// let s2: Box<str> = s1.into_boxed_str();
    /// let s3: String = String::from(s2);
    ///
    /// assert_eq!("hello world", s3)
    /// ```
    fn from(s: Box<str>) -> String {
        s.into_string()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "box_from_str", since = "1.20.0")]
impl From<String> for Box<str> {
    /// Converts the given [`String`] to a boxed `str` slice that is owned.
    ///
    /// # Examples
    ///
    /// ```
    /// let s1: String = String::from("hello world");
    /// let s2: Box<str> = Box::from(s1);
    /// let s3: String = String::from(s2);
    ///
    /// assert_eq!("hello world", s3)
    /// ```
    fn from(s: String) -> Box<str> {
        s.into_boxed_str()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "string_from_cow_str", since = "1.14.0")]
impl<'a> From<Cow<'a, str>> for String {
    /// Converts a clone-on-write string to an owned
    /// instance of [`String`].
    ///
    /// This extracts the owned string,
    /// clones the string if it is not already owned.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::borrow::Cow;
    /// // If the string is not owned...
    /// let cow: Cow<'_, str> = Cow::Borrowed("eggplant");
    /// // It will allocate on the heap and copy the string.
    /// let owned: String = String::from(cow);
    /// assert_eq!(&owned[..], "eggplant");
    /// ```
    fn from(s: Cow<'a, str>) -> String {
        s.into_owned()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl<'a> From<&'a str> for Cow<'a, str> {
    /// Converts a string slice into a [`Borrowed`] variant.
    /// No heap allocation is performed, and the string
    /// is not copied.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::borrow::Cow;
    /// assert_eq!(Cow::from("eggplant"), Cow::Borrowed("eggplant"));
    /// ```
    ///
    /// [`Borrowed`]: crate::borrow::Cow::Borrowed "borrow::Cow::Borrowed"
    #[inline]
    fn from(s: &'a str) -> Cow<'a, str> {
        Cow::Borrowed(s)
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl<'a> From<String> for Cow<'a, str> {
    /// Converts a [`String`] into an [`Owned`] variant.
    /// No heap allocation is performed, and the string
    /// is not copied.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::borrow::Cow;
    /// let s = "eggplant".to_string();
    /// let s2 = "eggplant".to_string();
    /// assert_eq!(Cow::from(s), Cow::<'static, str>::Owned(s2));
    /// ```
    ///
    /// [`Owned`]: crate::borrow::Cow::Owned "borrow::Cow::Owned"
    #[inline]
    fn from(s: String) -> Cow<'a, str> {
        Cow::Owned(s)
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "cow_from_string_ref", since = "1.28.0")]
impl<'a> From<&'a String> for Cow<'a, str> {
    /// Converts a [`String`] reference into a [`Borrowed`] variant.
    /// No heap allocation is performed, and the string
    /// is not copied.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::borrow::Cow;
    /// let s = "eggplant".to_string();
    /// assert_eq!(Cow::from(&s), Cow::Borrowed("eggplant"));
    /// ```
    ///
    /// [`Borrowed`]: crate::borrow::Cow::Borrowed "borrow::Cow::Borrowed"
    #[inline]
    fn from(s: &'a String) -> Cow<'a, str> {
        Cow::Borrowed(s.as_str())
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "cow_str_from_iter", since = "1.12.0")]
impl<'a> FromIterator<char> for Cow<'a, str> {
    fn from_iter<I: IntoIterator<Item = char>>(it: I) -> Cow<'a, str> {
        Cow::Owned(FromIterator::from_iter(it))
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "cow_str_from_iter", since = "1.12.0")]
impl<'a, 'b> FromIterator<&'b str> for Cow<'a, str> {
    fn from_iter<I: IntoIterator<Item = &'b str>>(it: I) -> Cow<'a, str> {
        Cow::Owned(FromIterator::from_iter(it))
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "cow_str_from_iter", since = "1.12.0")]
impl<'a> FromIterator<String> for Cow<'a, str> {
    fn from_iter<I: IntoIterator<Item = String>>(it: I) -> Cow<'a, str> {
        Cow::Owned(FromIterator::from_iter(it))
    }
}

#[cfg(not(no_global_oom_handling))]
#[unstable(feature = "ascii_char", issue = "110998")]
impl<'a> FromIterator<core::ascii::Char> for Cow<'a, str> {
    fn from_iter<I: IntoIterator<Item = core::ascii::Char>>(it: I) -> Self {
        Cow::Owned(FromIterator::from_iter(it))
    }
}

#[stable(feature = "from_string_for_vec_u8", since = "1.14.0")]
impl From<String> for Vec<u8> {
    /// Converts the given [`String`] to a vector [`Vec`] that holds values of type [`u8`].
    ///
    /// # Examples
    ///
    /// ```
    /// let s1 = String::from("hello world");
    /// let v1 = Vec::from(s1);
    ///
    /// for b in v1 {
    ///     println!("{b}");
    /// }
    /// ```
    fn from(string: String) -> Vec<u8> {
        string.into_bytes()
    }
}

#[stable(feature = "try_from_vec_u8_for_string", since = "1.87.0")]
impl TryFrom<Vec<u8>> for String {
    type Error = FromUtf8Error;
    /// Converts the given [`Vec<u8>`] into a  [`String`] if it contains valid UTF-8 data.
    ///
    /// # Examples
    ///
    /// ```
    /// let s1 = b"hello world".to_vec();
    /// let v1 = String::try_from(s1).unwrap();
    /// assert_eq!(v1, "hello world");
    ///
    /// ```
    fn try_from(bytes: Vec<u8>) -> Result<Self, Self::Error> {
        Self::from_utf8(bytes)
    }
}

/// Note that all methods of this trait append to the `String`'s existing
/// contents; they never truncate or replace what is already there. In
/// particular, [`fmt::Write::write_str`] uses [`push_str`][String::push_str]
/// and [`fmt::Write::write_char`] uses [`push`][String::push].
#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl fmt::Write for String {
    #[inline]
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.push_str(s);
        Ok(())
    }

    #[inline]
    fn write_char(&mut self, c: char) -> fmt::Result {
        self.push(c);
        Ok(())
    }
}

/// An iterator over the [`char`]s of a string.
///
/// This struct is created by the [`into_chars`] method on [`String`].
/// See its documentation for more.
///
/// [`char`]: prim@char
/// [`into_chars`]: String::into_chars
#[cfg_attr(not(no_global_oom_handling), derive(Clone))]
#[must_use = "iterators are lazy and do nothing unless consumed"]
#[stable(feature = "string_into_chars", since = "1.101.0")]
pub struct IntoChars {
    bytes: vec::IntoIter<u8>,
}

#[stable(feature = "string_into_chars", since = "1.101.0")]
impl fmt::Debug for IntoChars {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("IntoChars").field(&self.as_str()).finish()
    }
}

impl IntoChars {
    /// Views the underlying data as a subslice of the original data.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut chars = String::from("abc").into_chars();
    ///
    /// assert_eq!(chars.as_str(), "abc");
    /// chars.next();
    /// assert_eq!(chars.as_str(), "bc");
    /// chars.next();
    /// chars.next();
    /// assert_eq!(chars.as_str(), "");
    /// ```
    #[stable(feature = "string_into_chars", since = "1.101.0")]
    #[must_use]
    #[inline]
    pub fn as_str(&self) -> &str {
        // SAFETY: `bytes` is a valid UTF-8 string.
        unsafe { str::from_utf8_unchecked(self.bytes.as_slice()) }
    }

    /// Consumes the `IntoChars`, returning the remaining string.
    ///
    /// # Examples
    ///
    /// ```
    /// let chars = String::from("abc").into_chars();
    /// assert_eq!(chars.into_string(), "abc");
    ///
    /// let mut chars = String::from("def").into_chars();
    /// chars.next();
    /// assert_eq!(chars.into_string(), "ef");
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "string_into_chars", since = "1.101.0")]
    #[inline]
    pub fn into_string(self) -> String {
        // SAFETY: `bytes` are kept in UTF-8 form, only removing whole `char`s at a time.
        unsafe { String::from_utf8_unchecked(self.bytes.collect()) }
    }

    #[inline]
    fn iter(&self) -> CharIndices<'_> {
        self.as_str().char_indices()
    }
}

#[stable(feature = "string_into_chars", since = "1.101.0")]
impl Iterator for IntoChars {
    type Item = char;

    #[inline]
    fn next(&mut self) -> Option<char> {
        let mut iter = self.iter();
        match iter.next() {
            None => None,
            Some((_, ch)) => {
                let offset = iter.offset();
                // `offset` is a valid index.
                let _ = self.bytes.advance_by(offset);
                Some(ch)
            }
        }
    }

    #[inline]
    fn count(self) -> usize {
        self.iter().count()
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter().size_hint()
    }

    #[inline]
    fn last(mut self) -> Option<char> {
        self.next_back()
    }
}

#[stable(feature = "string_into_chars", since = "1.101.0")]
impl DoubleEndedIterator for IntoChars {
    #[inline]
    fn next_back(&mut self) -> Option<char> {
        let len = self.as_str().len();
        let mut iter = self.iter();
        match iter.next_back() {
            None => None,
            Some((idx, ch)) => {
                // `idx` is a valid index.
                let _ = self.bytes.advance_back_by(len - idx);
                Some(ch)
            }
        }
    }
}

#[stable(feature = "string_into_chars", since = "1.101.0")]
impl FusedIterator for IntoChars {}

/// A draining iterator for `String`.
///
/// This struct is created by the [`drain`] method on [`String`]. See its
/// documentation for more.
///
/// [`drain`]: String::drain
#[stable(feature = "drain", since = "1.6.0")]
pub struct Drain<'a> {
    /// Will be used as &'a mut String in the destructor
    string: *mut String,
    /// Start of part to remove
    start: usize,
    /// End of part to remove
    end: usize,
    /// Current remaining range to remove
    iter: Chars<'a>,
}

/*@

// A Drain holds the String mutably borrowed for 'a, as `Drain_string`. A ghost cell, half in the Drain and half in the
// borrowed state, says what is promised while the Drain is live: the buffer, the range to remove, and the bytes the
// iterator still has to yield (from `a`, `n` of them), all on char boundaries. Drop holds both halves, so it can set the
// cell to `none`; after that the borrowed state is a plain String, which may change. (Template: MutexGuard in
// VeriFast's tests/rust/safe_abstraction/mutex.rs.)
inductive Drain_info = Drain_info(*u8, usize, usize, usize, usize);

pred_ctor Drain_held(l: *String, g: i32)() =
    [1/2]ghost_cell::<option<Drain_info>>(g, ?st) &*&
    (*l).vec |-> ?v &*& std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v, ?cap, ?len, ?buf) &*&
    buf[..len] |-> ?bs &*& buf[len..cap] |-> _ &*& is_valid_utf8(bs) == true &*&
    match st {
        none => true,
        some(info) => match info {
            Drain_info(b0, s, e, a, n) =>
                b0 == buf &*& s <= a &*& 0 <= n &*& a + n <= e &*& e <= len &*&
                is_char_boundary(bs, s) == true &*& is_char_boundary(bs, e) == true &*&
                is_char_boundary(bs, a) == true &*& is_char_boundary(bs, a + n) == true
        }
    };

pred<'a> <Drain<'a>>.own(t, d) =
    [1/2]ghost_cell::<option<Drain_info>>(?g, some(Drain_info(?buf, d.start, d.end, ?a, ?n))) &*&
    full_borrow('a, Drain_held(d.string, g)) &*&
    d.iter.as_str() as *u8 == buf + a &*& d.iter.as_str().len() == n;

lem Drain_own_mono<'a0, 'a1>()
    req Drain_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens Drain_own::<'a1>(t, Drain::<'a1> { string: v.string, start: upcast(v.start), end: upcast(v.end), iter: upcast(v.iter) });
{
    open Drain_own::<'a0>(t, v);
    assert [1/2]ghost_cell::<option<Drain_info>>(?g, _);
    full_borrow_mono('a0, 'a1, Drain_held(v.string, g));
    upcast_usize(v.start);
    upcast_usize(v.end);
    std::str::Chars_upcast::<'a0, 'a1>(v.iter);
    close Drain_own::<'a1>(t, Drain::<'a1> { string: v.string, start: upcast(v.start), end: upcast(v.end), iter: upcast(v.iter) });
}

lem Drain_string_to_String(t: thread_id_t, l: *String, g: i32)
    req Drain_held(l, g)();
    ens String_full_borrow_content(t, l)();
{
    open Drain_held(l, g)();
    leak [1/2]ghost_cell::<option<Drain_info>>(g, _);
    assert (*l).vec |-> ?v;
    std::vec::Vec_unseparate_buffer(v);
    close <String>.own(t, String { vec: v });
    close String_full_borrow_content(t, l)();
}

lem nth_drop_u8(n: i32, i: i32, xs: list<u8>)
    req 0 <= n &*& 0 <= i &*& n + i < length(xs);
    ens nth(i, drop(n, xs)) == nth(n + i, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if n == 0 {} else { nth_drop_u8(n - 1, i, xs0); } }
    }
}

// A char boundary at `e` is one at `e - s` in the bytes from `s` on.
lem char_boundary_drop(bs: list<u8>, s: i32, e: i32)
    req is_char_boundary(bs, e) == true &*& 0 <= s &*& s <= e &*& e <= length(bs);
    ens is_char_boundary(drop(s, bs), e - s) == true;
{
    if e - s == 0 {} else if e == length(bs) {} else { nth_drop_u8(s, e - s, bs); }
}

lem drop_drop_u8(m: i32, n: i32, xs: list<u8>)
    req 0 <= m &*& 0 <= n;
    ens drop(m, drop(n, xs)) == drop(m + n, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => { if n == 0 {} else { drop_drop_u8(m, n - 1, xs0); } }
    }
}

// The three pieces `str::get_unchecked` leaves, joined again.
lem Drain_join3(buf: *u8, s: i32, e: i32, len: i32, bs: list<u8>)
    req buf[..s] |-> take(s, bs) &*& (buf + s)[..e - s] |-> take(e - s, drop(s, bs)) &*& (buf + e)[..len - e] |-> drop(e, bs) &*&
        0 <= s &*& s <= e &*& e <= len &*& len == length(bs);
    ens buf[..len] |-> bs;
{
    drop_drop_u8(e - s, s, bs);
    append_take_drop_n(drop(s, bs), e - s);
    array_join(buf + s);
    append_take_drop_n(bs, s);
    array_join(buf);
}

// If the bytes from `i` on are valid UTF-8, `i` is a char boundary.
lem utf8_boundary_of_valid_drop(bs: list<u8>, i: i32)
    req 0 <= i &*& i <= length(bs) &*& is_valid_utf8(drop(i, bs)) == true;
    ens is_char_boundary(bs, i) == true;
{
    if i == 0 || i == length(bs) {} else {
        assert length(drop(i, bs)) == length(bs) - i;
        match drop(i, bs) { nil => {} cons(h, tl) => {} }
        utf8_head_not_tail(drop(i, bs));
        nth_drop_u8(i, 0, bs);
    }
}

lem take_plus_u8(i: i32, n: i32, xs: list<u8>)
    req 0 <= i &*& 0 <= n &*& i + n <= length(xs);
    ens take(i + n, xs) == append(take(i, xs), take(n, drop(i, xs)));
{
    match xs {
        nil => {}
        cons(x, xs0) => { if i == 0 {} else { take_plus_u8(i - 1, n, xs0); } }
    }
}

// Overwriting `cs` at `p` (as retain's encode_utf8 does).
lem overwrite_facts_u8(p: i32, cs: list<u8>, xs: list<u8>, j: i32)
    req 0 <= p &*& p + length(cs) <= j &*& j <= length(xs);
    ens take(p + length(cs), append(take(p, xs), append(cs, drop(p + length(cs), xs)))) == append(take(p, xs), cs) &*&
        drop(j, append(take(p, xs), append(cs, drop(p + length(cs), xs)))) == drop(j, xs) &*&
        length(append(take(p, xs), append(cs, drop(p + length(cs), xs)))) == length(xs);
{
    append_assoc(take(p, xs), cs, drop(p + length(cs), xs));
    let pre = append(take(p, xs), cs);
    assert length(pre) == p + length(cs);
    take_append(p + length(cs), pre, drop(p + length(cs), xs));
    drop_append(j, pre, drop(p + length(cs), xs));
    drop_drop_u8(j - p - length(cs), p + length(cs), xs);
}
pred bytes_lent(k: lifetime_t, t: thread_id_t, p: *u8, n: i32, vs: list<u8>, f: real, q: real) =
    match vs {
        nil => n == 0 &*& [q]lifetime_token(k),
        cons(v, vs0) =>
            close_frac_borrow_token(?f1, u8_full_borrow_content(t, p), q/2, k) &*& f < f1 &*& [f1 - f](*p |-> v) &*&
            bytes_lent(k, t, p + 1, n - 1, vs0, ?f2, q/2) &*& f < f2 &*& [f2 - f](p + 1)[..n - 1] |-> vs0
    };

lem byte_fraction_pos(p: *u8)
    req [?f](*p |-> ?v);
    ens [f](*p |-> v) &*& 0 < f;
{}

// The share of one byte of a shared byte array (for a reference to it, e.g. a slice pattern's binding).
lem array_share_elem_u8(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, i: usize)
    req [_]array_share::<u8>(k, t, p, n) &*& 0 <= i &*& i < n;
    ens [_](<u8>.share(k, t, p + i));
{
    open array_share::<u8>(k, t, p, n);
    if i != 0 {
        array_share_elem_u8(k, t, p + 1, n - 1, i - 1);
    }
}

// The share of the bytes from index i on of a shared byte array.
lem array_share_drop_u8(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, i: usize)
    req [_]array_share::<u8>(k, t, p, n) &*& 0 <= i &*& i <= n;
    ens [_]array_share::<u8>(k, t, p + i, n - i);
{
    if i != 0 {
        open array_share::<u8>(k, t, p, n);
        array_share_drop_u8(k, t, p + 1, n - 1, i - 1);
    }
}

lem lend_bytes(k: lifetime_t, t: thread_id_t, p: *u8, n: usize, q: real)
    nonghost_callers_only
    req [_]array_share::<u8>(k, t, p, n) &*& [q]lifetime_token(k) &*& 0 <= n &*& pointer_within_limits(p) == true;
    ens [_]array_share::<u8>(k, t, p, n) &*& [?f]p[..n] |-> ?vs &*& 0 < f &*& bytes_lent(k, t, p, n, vs, f, q);
{
    if n == 0 {
        close array::<u8>(p, 0, nil);
        close bytes_lent(k, t, p, 0, nil, 1, q);
    } else {
        open array_share::<u8>(k, t, p, n);
        open u8_share(k, t, p);
        let f1 = open_frac_borrow(k, u8_full_borrow_content(t, p), q/2);
        open [f1]u8_full_borrow_content(t, p)();
        byte_fraction_pos(p);
        points_to_limits(p);
        assert [f1](*p |-> ?v);
        lend_bytes(k, t, p + 1, n - 1, q/2);
        assert [?f2](p + 1)[..n - 1] |-> ?vs0 &*& bytes_lent(k, t, p + 1, n - 1, vs0, f2, q/2);
        let f = if f1 < f2 { f1/2 } else { f2/2 };
        close [f]array::<u8>(p, n, cons(v, vs0));
        close bytes_lent(k, t, p, n, cons(v, vs0), f, q);
        close array_share::<u8>(k, t, p, n);
        leak array_share::<u8>(k, t, p, n);
    }
}

// `buf.is_empty()`: the evidence that buf is alive is its share for k and a part of k's token, lent for the call, and given
// back after it. After a panic in the `assert!` around the call, the caller's state holds the evidence.
lem lend_shared_alive(k: lifetime_t, t: thread_id_t, s: *[u8], q: real)
    req [_]array_share::<u8>(k, t, s as *u8, s.len()) &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& [q]lifetime_token(k) &*& 0 < q;
    ens std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared(k, t, q));
{
    std::slice::elems_frac_borrowed_from_array_share_u8(k, t, s as *u8, s.len());
    assert [?f]array_share::<u8>(k, t, s as *u8, s.len());
    close [f]slice_share::<u8>()(k, t, s);
    leak [f]slice_share::<u8>()(k, t, s);
    close std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared(k, t, q));
}

lem return_shared_alive(k: lifetime_t, t: thread_id_t, s: *[u8], q: real)
    req std::slice::slice_alive::<u8>(s as *u8, s.len(), std::slice::SliceShared(k, t, q));
    ens [q]lifetime_token(k) &*& [_]array_share::<u8>(k, t, s as *u8, s.len());
{
    open std::slice::slice_alive::<u8>(s as *u8, s.len(), _);
    assert [_]slice_share::<u8>()(k, t, ?l);
    open [?g]slice_share::<u8>()(k, t, l);
}

// The alive-evidence fix (VeriFast, 2026-12-24): SliceShared also asks for a borrow of the memory of each element
// (std::slice::elems_frac_borrowed). For u8 std/lib.rsspec proves it from the share; for u16 and [u8; 2] these lemmas do.

lem efb_from_array_share_u16(k: lifetime_t, t: thread_id_t, p: *u16, n: usize)
    req [_]array_share::<u16>(k, t, p, n);
    ens [_]std::slice::elems_frac_borrowed::<u16>(k, p, n);
{
    open array_share::<u16>(k, t, p, n);
    if n <= 0 {
        close std::slice::elems_frac_borrowed::<u16>(k, p, n);
        leak std::slice::elems_frac_borrowed::<u16>(k, p, n);
    } else {
        efb_from_array_share_u16(k, t, p + 1, n - 1);
        open u16_share(k, t, p);
        produce_lem_ptr_chunk implies_frac(u16_full_borrow_content(t, p), std::slice::elem_memory::<u16>(p))() {
            open [?f]u16_full_borrow_content(t, p)();
            close [f]std::slice::elem_memory::<u16>(p)();
        } {
            produce_lem_ptr_chunk implies_frac(std::slice::elem_memory::<u16>(p), u16_full_borrow_content(t, p))() {
                open [?f]std::slice::elem_memory::<u16>(p)();
                close [f]u16_full_borrow_content(t, p)();
            } {
                frac_borrow_implies(k, u16_full_borrow_content(t, p), std::slice::elem_memory::<u16>(p));
            }
        }
        close std::slice::elems_frac_borrowed::<u16>(k, p, n);
        leak std::slice::elems_frac_borrowed::<u16>(k, p, n);
    }
}

lem efb_from_share_u16(k: lifetime_t, t: thread_id_t, s: *[u16])
    req [_](<[u16]>.share)(k, t, s);
    ens [_]std::slice::elems_frac_borrowed::<u16>(k, s as *u16, s.len());
{
    open slice_share::<u16>()(k, t, s);
    efb_from_array_share_u16(k, t, s as *u16, s.len());
}

// The first m of n elements.
lem efb_take<T>(k: lifetime_t, p: *T, n: usize, m: usize)
    req [_]std::slice::elems_frac_borrowed::<T>(k, p, n) &*& 0 <= m &*& m <= n;
    ens [_]std::slice::elems_frac_borrowed::<T>(k, p, m);
{
    if m <= 0 {
        close std::slice::elems_frac_borrowed::<T>(k, p, m);
        leak std::slice::elems_frac_borrowed::<T>(k, p, m);
    } else {
        open std::slice::elems_frac_borrowed::<T>(k, p, n);
        efb_take::<T>(k, p + 1, n - 1, m - 1);
        close std::slice::elems_frac_borrowed::<T>(k, p, m);
        leak std::slice::elems_frac_borrowed::<T>(k, p, m);
    }
}

// The memory of one [u8; 2] at c, from that of its two bytes.
lem efb_pair(k: lifetime_t, c: *[u8; 2])
    req [_]frac_borrow(k, std::slice::elem_memory::<u8>(c as *u8)) &*& [_]frac_borrow(k, std::slice::elem_memory::<u8>(c as *u8 + 1));
    ens [_]frac_borrow(k, std::slice::elem_memory::<[u8; 2]>(c));
{
    let p = c as *u8;
    frac_borrow_sep(k, std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1));
    produce_lem_ptr_chunk implies_frac(sep_(std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1)), std::slice::elem_memory::<[u8; 2]>(c))() {
        open [?f]sep_(std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1))();
        open [f]std::slice::elem_memory::<u8>(p)();
        open [f]std::slice::elem_memory::<u8>(p + 1)();
        assert [f](*p |-> ?a) &*& [f](*(p + 1) |-> ?b);
        points_to_limits(p);
        points_to_limits(p + 1);
        close [f]array::<u8>(p + 2, 0, nil);
        close [f]array::<u8>(p + 1, 1, cons(b, nil));
        close [f]array::<u8>(p, 2, cons(a, cons(b, nil)));
        array_to_Array(c);
        close [f]std::slice::elem_memory::<[u8; 2]>(c)();
    } {
        produce_lem_ptr_chunk implies_frac(std::slice::elem_memory::<[u8; 2]>(c), sep_(std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1)))() {
            open [?f]std::slice::elem_memory::<[u8; 2]>(c)();
            Array_to_array(c);
            open [f]array::<u8>(p, _, _);
            open [f]array::<u8>(p + 1, _, _);
            open [f]array::<u8>(p + 2, _, _);
            close [f]std::slice::elem_memory::<u8>(p)();
            close [f]std::slice::elem_memory::<u8>(p + 1)();
            close [f]sep_(std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1))();
        } {
            frac_borrow_implies(k, sep_(std::slice::elem_memory::<u8>(p), std::slice::elem_memory::<u8>(p + 1)), std::slice::elem_memory::<[u8; 2]>(c));
        }
    }
}

// The pointer to the next element, computed as std/lib.rsspec computes it for a T (`p + 1`).
fix efb_next_ptr<T>(p: *T) -> *T { p + 1 }

lem efb_cons<T>(k: lifetime_t, p: *T, n: usize)
    req [_]frac_borrow(k, std::slice::elem_memory::<T>(p)) &*& [_]std::slice::elems_frac_borrowed::<T>(k, efb_next_ptr::<T>(p), n - 1) &*& 0 < n;
    ens [_]std::slice::elems_frac_borrowed::<T>(k, p, n);
{
    close std::slice::elems_frac_borrowed::<T>(k, p, n);
    leak std::slice::elems_frac_borrowed::<T>(k, p, n);
}

// The size of [u8; 2] as a type parameter (size_of_tparam), from two bytes in memory (G83: size_of_array_in_memory).
lem size_of_u8_2(p: *u8)
    req [?f]p[..2] |-> ?vs;
    ens [f]p[..2] |-> vs &*& size_of_tparam::<[u8; 2]>() == 2;
{
    array_to_Array(p as *[u8; 2]);
    size_of_array_in_memory::<u8, 2>(p as *[u8; 2]);
    Array_to_array(p as *[u8; 2]);
}

// n elements of [u8; 2] at c, from the memory of the 2 * n bytes there.
lem efb_pairs(k: lifetime_t, c: *[u8; 2], n: usize)
    req [_]std::slice::elems_frac_borrowed::<u8>(k, c as *u8, 2 * n) &*& 0 <= n &*& (n <= 0 || size_of_tparam::<[u8; 2]>() == 2);
    ens [_]std::slice::elems_frac_borrowed::<[u8; 2]>(k, c, n);
{
    if n <= 0 {
        close std::slice::elems_frac_borrowed::<[u8; 2]>(k, c, n);
        leak std::slice::elems_frac_borrowed::<[u8; 2]>(k, c, n);
    } else {
        open std::slice::elems_frac_borrowed::<u8>(k, c as *u8, 2 * n);
        assert [_]std::slice::elems_frac_borrowed::<u8>(k, ?p1, ?m1);
        assert m1 == 2 * n - 1 &*& 0 < m1;
        open std::slice::elems_frac_borrowed::<u8>(k, p1, m1);
        assert [_]std::slice::elems_frac_borrowed::<u8>(k, ?p2, 2 * n - 2);
        assert p2 == efb_next_ptr::<[u8; 2]>(c) as *u8;
        efb_pairs(k, efb_next_ptr::<[u8; 2]>(c), n - 1);
        efb_pair(k, c);
        efb_cons::<[u8; 2]>(k, c, n);
    }
}

// At a site that has made `chunks` from the bytes p of v (as_chunks::<2>) and holds a part of the bytes (lend_bytes): the
// size of [u8; 2], if there is a chunk.
lem chunks_size_fact(p: *u8, n: usize, c: usize)
    req [?f]p[..n] |-> ?vs &*& 2 * c <= n &*& 0 <= c;
    ens [f]p[..n] |-> vs &*& (c <= 0 || size_of_tparam::<[u8; 2]>() == 2);
{
    if 0 < c {
        array_split(p, 2);
        size_of_u8_2(p);
        array_join(p);
    }
}

// Before `&s[..i]` or `&s[i..]`: the index asks for the read permission as whole_slice, on the element pointer and length.
lem show_whole_slice<T>(p: *T, n: usize)
    req [?f]p[..n] |-> ?vs;
    ens std::slice::whole_slice::<T>(p, n, std::slice::ReadPart(f, vs));
{
    match vs { nil => {} cons(v0, vs0) => {} }
    if n <= 0 { open [f]array::<T>(p, n, vs); }
    close [f]std::slice::elems_or_empty::<T>(p, n, vs);
    close std::slice::whole_slice::<T>(p, n, std::slice::ReadPart(f, vs));
}

// After `&s[..i]` or `&s[i..]`, which gives the access back in two pieces.
lem join_bytes(p: *u8, i: usize)
    req bytes_lent(?k, ?t, p, ?n, ?vs, ?f, ?q) &*& [f]p[..i] |-> take(i, vs) &*& [f](p + i)[..n - i] |-> drop(i, vs) &*& 0 <= i &*& i <= length(vs);
    ens bytes_lent(k, t, p, n, vs, f, q) &*& [f]p[..n] |-> vs;
{
    array_join(p);
    append_take_drop_n(vs, i);
}

lem end_lend_bytes(p: *u8)
    nonghost_callers_only
    req bytes_lent(?k, ?t, p, ?n, ?vs, ?f, ?q) &*& [f]p[..n] |-> vs;
    ens [q]lifetime_token(k);
{
    open bytes_lent(k, t, p, n, vs, f, q);
    open [f]array::<u8>(p, n, vs);
    match vs {
        nil => {}
        cons(v, vs0) => {
            assert close_frac_borrow_token(?f1, u8_full_borrow_content(t, p), q/2, k);
            end_lend_bytes(p + 1);
            close [f1]u8_full_borrow_content(t, p)();
            close_frac_borrow(f1, u8_full_borrow_content(t, p));
        }
    }
}
// Fractional form of Drain_join3: three adjacent pieces of a read permission, joined again.
lem join3_frac(buf: *u8, s: i32, e: i32, len: i32, bs: list<u8>)
    req [?f]buf[..s] |-> take(s, bs) &*& [f](buf + s)[..e - s] |-> take(e - s, drop(s, bs)) &*& [f](buf + e)[..len - e] |-> drop(e, bs) &*&
        0 <= s &*& s <= e &*& e <= len &*& len == length(bs);
    ens [f]buf[..len] |-> bs;
{
    drop_drop_u8(e - s, s, bs);
    append_take_drop_n(drop(s, bs), e - s);
    array_join(buf + s);
    append_take_drop_n(bs, s);
    array_join(buf);
}

@*/

#[stable(feature = "collection_debug", since = "1.17.0")]
impl fmt::Debug for Drain<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Drain").field(&self.as_str()).finish()
    }
}

#[stable(feature = "drain", since = "1.6.0")]
unsafe impl Sync for Drain<'_> {}
#[stable(feature = "drain", since = "1.6.0")]
unsafe impl Send for Drain<'_> {}

#[stable(feature = "drain", since = "1.6.0")]
impl Drop for Drain<'_> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& [?qa]lifetime_token('_0) &*& Drain_full_borrow_content::<'_0>(t, self)();
    //@ ens thread_token(t) &*& [qa]lifetime_token('_0) &*& (*self).string |-> ?_ &*& (*self).start |-> ?_ &*& (*self).end |-> ?_ &*& (*self).iter |-> ?_ &*& struct_Drain_padding(self);
    {
        //@ open Drain_full_borrow_content::<'_0>(t, self)();
        //@ open_points_to(self);
        //@ open Drain_own::<'_0>(t, ?d);
        //@ assert [1/2]ghost_cell::<option<Drain_info>>(?g, some(Drain_info(?buf, ?s, ?e, ?a, ?n)));
        //@ open_full_borrow(qa, '_0, Drain_held(d.string, g));
        //@ open Drain_held(d.string, g)();
        //@ ghost_cell_mutate(g, none::<Drain_info>);
        //@ let l = d.string;
        //@ assert (*l).vec |-> ?v0 &*& std::vec::Vec_minus_buffer::<u8, std::alloc::Global>(v0, ?cap, ?len, buf) &*& buf[..len] |-> ?bs;
        //@ std::vec::Vec_unseparate_buffer(v0);
        //@ close_points_to(l);
        // Use Vec::drain. "Reaffirm" the bounds checks to avoid
        // panic code being inserted again.
        // SAFETY: We only use the returned Vec to call drain.
        let self_vec = unsafe { &mut *(*self.string).as_mut_vec() };
        //@ open_points_to(l);
        //@ let vr = precreate_ref(self_vec);
        //@ std::vec::init_ref_Vec(vr);
        if self.start <= self.end && self.end <= self_vec.len() { //~allow_dead_code // The `else` is unreachable: Drain_held keeps start <= end <= len.
            //@ std::vec::end_ref_Vec(vr);
            self_vec.drain(self.start..self.end);
            //@ utf8_split(bs, s);
            //@ utf8_split(bs, e);
            //@ utf8_append(take(s, bs), drop(e, bs));
        } else {
            //@ std::vec::end_ref_Vec(vr); //~allow_dead_code
        }
        //@ assert (*l).vec |-> ?v1;
        //@ let buf1 = std::vec::Vec_separate_buffer(v1);
        //@ close Drain_held(l, g)();
        //@ close_full_borrow(Drain_held(l, g));
        //@ leak [1/2]ghost_cell::<option<Drain_info>>(g, _) &*& full_borrow('_0, Drain_held(l, g));
    }
}

impl<'a> Drain<'a> {
    /// Returns the remaining (sub)string of this iterator as a slice.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut s = String::from("abc");
    /// let mut drain = s.drain(..);
    /// assert_eq!(drain.as_str(), "abc");
    /// let _ = drain.next().unwrap();
    /// assert_eq!(drain.as_str(), "bc");
    /// ```
    #[must_use]
    #[stable(feature = "string_drain_as_str", since = "1.55.0")]
    pub fn as_str(&self) -> &str {
        self.iter.as_str()
    }
}

#[stable(feature = "string_drain_as_str", since = "1.55.0")]
impl<'a> AsRef<str> for Drain<'a> {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

#[stable(feature = "string_drain_as_str", since = "1.55.0")]
impl<'a> AsRef<[u8]> for Drain<'a> {
    fn as_ref(&self) -> &[u8] {
        self.as_str().as_bytes()
    }
}

#[stable(feature = "drain", since = "1.6.0")]
impl Iterator for Drain<'_> {
    type Item = char;

    #[inline]
    fn next(&mut self) -> Option<char> {
        self.iter.next()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }

    #[inline]
    fn last(mut self) -> Option<char> {
        self.next_back()
    }
}

#[stable(feature = "drain", since = "1.6.0")]
impl DoubleEndedIterator for Drain<'_> {
    #[inline]
    fn next_back(&mut self) -> Option<char> {
        self.iter.next_back()
    }
}

#[stable(feature = "fused", since = "1.26.0")]
impl FusedIterator for Drain<'_> {}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "from_char_for_string", since = "1.46.0")]
impl From<char> for String {
    /// Allocates an owned [`String`] from a single character.
    ///
    /// # Example
    /// ```rust
    /// let c: char = 'a';
    /// let s: String = String::from(c);
    /// assert_eq!("a", &s[..]);
    /// ```
    #[inline]
    fn from(c: char) -> Self {
        c.to_string()
    }
}
