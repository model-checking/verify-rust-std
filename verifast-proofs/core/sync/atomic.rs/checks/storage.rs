// === file: storage.rs ===
#![allow(dead_code)]

/*@
fix any_u32(v: u32) -> bool { true }

pred_ctor Primitive_content(p: *u32)(;) = *p |-> ?v;
pred_ctor AtomicInt_content(p: *u32)(;) =
    std::intrinsics::atomic_points_to::<u32>(p, 1, any_u32);

pred opened_client(id: i32, p: *u32, k: lifetime_t, q: real, f: real) =
    [f]std::intrinsics::atomic_points_to::<u32>(p, 1, any_u32) &*&
    close_frac_borrow_token(f, AtomicInt_content(p), q, k);

// The end token remains for Primitive_content. The only borrow returned to clients
// is for AtomicInt_content. Adapted from PR #803, full/verified/atomic.rs.
lem prepare_atomic_integer(p: *u32, k: lifetime_t)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, Primitive_content(p)) &*&
        p as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, AtomicInt_content(p));
{
    let klong = open_full_borrow_strong(k, Primitive_content(p), q);
    open Primitive_content(p)();
    {
        pred Pre() = *p |-> ?v;
        pred Post() = AtomicInt_content(p)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            std::intrinsics::close_atomic_points_to_m(p, any_u32);
            close AtomicInt_content(p)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, AtomicInt_content(p), klong, Primitive_content(p))() {
            open Ctx();
            open AtomicInt_content(p)();
            std::intrinsics::open_atomic_points_to(p);
            close Primitive_content(p)();
        } {
            close Ctx();
            close_full_borrow_strong(klong, Primitive_content(p), AtomicInt_content(p));
            full_borrow_mono(klong, k, AtomicInt_content(p));
        }
    }
    full_borrow_into_frac(k, AtomicInt_content(p));
}

// A full word and even a fractional *possibly uninitialized* byte cannot
// coexist. An ordinary initialized read needs the stronger points_to chunk.
lem word_excludes_byte(p: *u32, i: usize)
    req *p |-> ?v &*& 0 <= i &*& i < 4 &*& [?g]points_to_::<u8>((p as *u8) + i, ?extra) &*& 0 < g;
    ens false;
{
    to_u8s_(p);
    let base = p as *u8;
    array__split(base, i);
    open array_(base + i, 4 - i, _);
    merge_fractions points_to_::<u8>(base + i, _);
    points_to__limits(base + i);
}

lem atomic_storage_excludes_byte(p: *u32, i: usize)
    req std::intrinsics::atomic_points_to(p, 1, ?inv_) &*& 0 <= i &*& i < 4 &*&
        [?g]points_to_::<u8>((p as *u8) + i, ?extra) &*& 0 < g;
    ens false;
{
    std::intrinsics::open_atomic_points_to(p);
    word_excludes_byte(p, i);
}

// The ordinary access may start before the protected word or span its end.
// Equality is between pointers derived from the allocation, at the common byte.
lem word_excludes_overlapping_access<T>(p: *u32, other: *T, i: usize, j: usize)
    req *p |-> ?v &*& [?g]points_to_(other, ?other_value) &*& 0 < g &*&
        0 <= i &*& i < 4 &*& 0 <= j &*& j < std::mem::size_of::<T>() &*&
        (p as *u8) + i == (other as *u8) + j;
    ens false;
{
    to_u8s_(other);
    let base = other as *u8;
    array__split(base, j);
    open [g]array_(base + j, std::mem::size_of::<T>() - j, _);
    word_excludes_byte(p, i);
}

lem sealed_word_excludes_byte(p: *u32, k: lifetime_t, i: usize)
    nonghost_callers_only
    req lifetime_token(k) &*& borrow_end_token(k, Primitive_content(p)) &*&
        0 <= i &*& i < 4 &*& [?g]points_to_::<u8>((p as *u8) + i, ?extra) &*& 0 < g;
    ens false;
{
    end_lifetime(k);
    borrow_end(k, Primitive_content(p));
    open Primitive_content(p)();
    word_excludes_byte(p, i);
}

// Frame the alleged extra permission through closing B and recovering the
// ordinary word. These are precisely the resources built in storage_round_trip
// after A returned. This proves incompatibility for every positive g, not
// just that a particular raw read failed in the verifier.
lem outstanding_client_excludes_byte(p: *u32, k: lifetime_t, q: real, f: real, i: usize)
    nonghost_callers_only
    req 0 < q &*& q < 1 &*& [1 - q]lifetime_token(k) &*&
        opened_client(1, p, k, q, f) &*& borrow_end_token(k, Primitive_content(p)) &*&
        0 <= i &*& i < 4 &*& [?g]points_to_::<u8>((p as *u8) + i, ?extra) &*& 0 < g;
    ens false;
{
    open opened_client(1, p, k, q, f);
    close [f]AtomicInt_content(p)();
    close_frac_borrow(f, AtomicInt_content(p));
    sealed_word_excludes_byte(p, k, i);
}

lem two_open_clients_exclude_byte(p: *u32, k: lifetime_t, q: real, fa: real, fb: real, i: usize)
    nonghost_callers_only
    req 0 < q &*& q < 1 &*& opened_client(0, p, k, 1 - q, fa) &*&
        opened_client(1, p, k, q, fb) &*& borrow_end_token(k, Primitive_content(p)) &*&
        0 <= i &*& i < 4 &*& [?g]points_to_::<u8>((p as *u8) + i, ?extra) &*& 0 < g;
    ens false;
{
    open opened_client(0, p, k, 1 - q, fa);
    close [fa]AtomicInt_content(p)();
    close_frac_borrow(fa, AtomicInt_content(p));
    outstanding_client_excludes_byte(p, k, q, fb, i);
}
@*/

unsafe fn ordinary_byte_read(p: *const u8) -> u8
//@ req [?g](*p |-> ?v);
//@ ens [g](*p |-> v) &*& result == v;
//@ on_unwind_ens false;
{
    unsafe { *p }
}

unsafe fn half_byte_read(p: *const u8) -> u8
//@ req [1/2](*p |-> ?v);
//@ ens [1/2](*p |-> v) &*& result == v;
//@ on_unwind_ens false;
{
    unsafe { ordinary_byte_read(p) }
}

unsafe fn initialized_byte_control(base: *mut u8, index: usize) -> u8
//@ req base[..4] |-> ?vs &*& index < 4;
//@ ens base[..4] |-> vs &*& result == nth(index, vs);
//@ on_unwind_ens false;
{
    let byte = unsafe { base.add(index) };
    //@ array_split(base, index);
    //@ open array(byte, 4 - index, _);
    let result = unsafe { half_byte_read(byte) };
    //@ nth_append_r(take(index, vs), drop(index, vs), 0);
    //@ close array(byte, 4 - index, _);
    //@ array_join(base);
    result
}

unsafe fn storage_round_trip(p: *mut u32)
//@ req *p |-> ?v &*& p as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
//@ ens *p |-> 30;
//@ on_unwind_ens false;
{
    //@ points_to_limits(p);
    let _byte = unsafe { p.cast::<u8>().add(1) };
    //@ close Primitive_content(p)();
    //@ let k = begin_lifetime();
    //@ borrow(k, Primitive_content(p));
    //@ prepare_atomic_integer(p, k);
    //@ let fa = open_frac_borrow(k, AtomicInt_content(p), 1/2);
    //@ open [fa]AtomicInt_content(p)();
    //@ close opened_client(0, p, k, 1/2, fa);
    //@ let fb = open_frac_borrow(k, AtomicInt_content(p), 1/2);
    //@ open [fb]AtomicInt_content(p)();
    //@ close opened_client(1, p, k, 1/2, fb);
    //@ open opened_client(0, p, k, 1/2, fa);
    //@ close [fa]AtomicInt_content(p)();
    //@ close_frac_borrow(fa, AtomicInt_content(p));
    // CH7_OUTSTANDING_CLIENT
    //@ open opened_client(1, p, k, 1/2, fb);
    //@ close [fb]AtomicInt_content(p)();
    //@ close_frac_borrow(fb, AtomicInt_content(p));
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content(p));
    //@ open Primitive_content(p)();
    let _after = unsafe { *p };
    unsafe { p.write(30) };
}

// The second word is deliberately accessed while the first borrow is open.
unsafe fn disjoint_word(p: *mut u32)
//@ req p[..2] |-> ?vs &*& p as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
//@ ens p[..2] |-> ?after &*& nth(1, after) == 30;
//@ on_unwind_ens false;
{
    let second = unsafe { p.add(1) };
    //@ open array(p, 2, vs);
    //@ open array(second, 1, _);
    //@ close Primitive_content(p)();
    //@ let k = begin_lifetime();
    //@ borrow(k, Primitive_content(p));
    //@ prepare_atomic_integer(p, k);
    //@ let fa = open_frac_borrow(k, AtomicInt_content(p), 1/2);
    //@ open [fa]AtomicInt_content(p)();
    //@ close opened_client(0, p, k, 1/2, fa);
    let _other = unsafe { *second };
    unsafe { second.write(30) };
    //@ open opened_client(0, p, k, 1/2, fa);
    //@ close [fa]AtomicInt_content(p)();
    //@ close_frac_borrow(fa, AtomicInt_content(p));
    //@ end_lifetime(k);
    //@ borrow_end(k, Primitive_content(p));
    //@ open Primitive_content(p)();
    //@ close array(second, 1, _);
    //@ close array(p, 2, _);
}

unsafe fn initialized_word_client()
//@ req std::intrinsics::atomic_align_of::<u32>() == std::mem::align_of::<u32>();
//@ ens true;
//@ on_unwind_ens false;
{
    let mut word: u32 = 0;
    let p = &raw mut word;
    // The round trip retains the value and gives the alignment fact.
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    unsafe { storage_round_trip(p) };
    //@ assert word == 30;
}

// At the recovered address an ordinary byte write needs full storage, but
// does not need the old byte value. The following read uses that explicit write.
unsafe fn recovered_byte_write_read(p: *mut u32) -> u8
//@ req *p |-> ?v &*& p as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
//@ ens array_(p as *u8, 4, ?bs) &*& result == 55;
//@ on_unwind_ens false;
{
    //@ points_to_limits(p);
    let byte = unsafe { p.cast::<u8>().add(1) };
    unsafe { storage_round_trip(p) };
    //@ to_u8s_(p);
    //@ array__split(p as *u8, 1);
    //@ open array_(byte, 3, _);
    unsafe { byte.write(55) };
    let value = unsafe { half_byte_read(byte) };
    //@ close array_(byte, 3, _);
    //@ array__join(p as *u8);
    value
}

/*@
fix is_exact_word(target: u32, v: u32) -> bool { v == target }
pred_ctor Readonly_half_word(p: *u32, v: u32)(;) = [1/2](*p |-> v);
pred_ctor Readonly_atomic_word(p: *u32, v: u32)(;) =
    std::intrinsics::atomic_points_to::<u32>(p, 1/2, (is_exact_word)(v));

// A fractional atomic read-only view still excludes any ordinary write (fraction 1).
lem readonly_atomic_excludes_ordinary_write(p: *u32, af: real)
    req 0 < af &*& std::intrinsics::atomic_points_to(p, af, ?inv_) &*& *p |-> ?w;
    ens false;
{
    std::intrinsics::open_atomic_points_to(p);
    merge_fractions points_to(p, _);
    points_to_limits(p);
}

// Conversely, any retained ordinary read fraction excludes a full writable atomic_points_to(_, 1, _).
lem ordinary_read_excludes_writable_atomic(p: *u32, g: real)
    req 0 < g &*& [g](*p |-> ?v) &*& std::intrinsics::atomic_points_to(p, 1, ?inv_);
    ens false;
{
    std::intrinsics::open_atomic_points_to(p);
    merge_fractions points_to(p, _);
    points_to_limits(p);
}
@*/

unsafe fn readonly_coexists_with_ordinary_read(p: *mut u32) -> u32
//@ req *p |-> ?v &*& p as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
//@ ens *p |-> 77 &*& result == v;
//@ on_unwind_ens false;
{
    //@ close Readonly_half_word(p, v)();
    //@ let k = begin_lifetime();
    //@ borrow(k, Readonly_half_word(p, v));
    /*@
    {
        let klong = open_full_borrow_strong(k, Readonly_half_word(p, v), 1);
        open Readonly_half_word(p, v)();
        {
            pred Pre() = [1/2](*p |-> v);
            pred Post() = Readonly_atomic_word(p, v)();
            close Pre();
            produce_lem_ptr_chunk atomic_block(Pre, Post)() {
                open Pre();
                std::intrinsics::close_atomic_points_to_m(p, (is_exact_word)(v));
                close Readonly_atomic_word(p, v)();
                close Post();
            } { perform_atomically(); }
            open Post();
        }
        {
            pred Ctx() = true;
            produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, Readonly_atomic_word(p, v), klong, Readonly_half_word(p, v))() {
                open Ctx();
                open Readonly_atomic_word(p, v)();
                std::intrinsics::open_atomic_points_to(p);
                close Readonly_half_word(p, v)();
            } {
                close Ctx();
                close_full_borrow_strong(klong, Readonly_half_word(p, v), Readonly_atomic_word(p, v));
                full_borrow_mono(klong, k, Readonly_atomic_word(p, v));
            }
        }
        full_borrow_into_frac(k, Readonly_atomic_word(p, v));
    }
    @*/
    //@ let f = open_frac_borrow(k, Readonly_atomic_word(p, v), 1/2);
    //@ open [f]Readonly_atomic_word(p, v)();
    // Ordinary non-atomic read coexists with the live fractional atomic read-only view.
    let plain = unsafe { *p };
    //@ close [f]Readonly_atomic_word(p, v)();
    //@ close_frac_borrow(f, Readonly_atomic_word(p, v));
    //@ end_lifetime(k);
    //@ borrow_end(k, Readonly_half_word(p, v));
    //@ open Readonly_half_word(p, v)();
    unsafe { p.write(77) };
    plain
}
// === file: ranges.rs ===
/*@
inductive kind = atomic_read | atomic_write | plain_read | plain_write;
inductive classification = permitted | ordinary_race | mixed_size;
fix writes(k: kind) -> bool { k == atomic_write || k == plain_write }
fix ordinary(k: kind) -> bool { k == plain_read || k == plain_write }
fix classify(a: i32, n: i32, op: kind, b: i32, m: i32, other: kind, ordered: bool) -> classification {
    if ordered || a + n <= b || b + m <= a || !(writes(op) || writes(other)) { permitted }
    else if ordinary(op) || ordinary(other) { ordinary_race }
    else if a != b || n != m { mixed_size }
    else { permitted }
}

fix cas_kind(success: bool) -> kind { if success { atomic_write } else { atomic_read } }


// Addresses are coordinates in one live allocation, widened before adding
// lengths. The shared-byte witness comes from the actual two access ranges.
inductive effect = load_event | store_event | rmw_event | cas_success | cas_failure;
inductive width = one | two | four | eight | sixteen;

fix bytes(w: width) -> i32 {
    match w { one => 1, two => 2, four => 4, eight => 8, sixteen => 16 }
}

fix access_kind(e: effect) -> kind {
    match e {
        load_event => atomic_read,
        store_event => atomic_write,
        rmw_event => atomic_write,
        cas_success => cas_kind(true),
        cas_failure => cas_kind(false)
    }
}

lem aligned_gap(a: i128, b: i128, n: i128)
    req 0 <= a &*& a < b &*& 0 < n &*& a % n == 0 &*& b % n == 0;
    ens a + n <= b;
{
    div_rem_nonneg(a, n);
    div_rem_nonneg(b, n);
    if b/n <= a/n { mul_mono_l(b/n, a/n, n); }
    assert a/n + 1 <= b/n;
    mul_mono_l(a/n + 1, b/n, n);
}

lem disjoint_at_byte(a: i128, n: i32, b: i128, m: i32, at: i128)
    req 0 < n &*& 0 < m &*& (a + n <= b || b + m <= a) == true;
    ens (a <= at && at < a + n && b <= at && at < b + m) == false;
{}

lem same_width(a: i128, b: i128, n: i32, shared: i128, left: effect, right: effect)
    req 0 <= a &*& 0 <= b &*& 0 < n &*& a % n == 0 &*& b % n == 0 &*&
        a <= shared &*& shared < a + n &*& b <= shared &*& shared < b + n;
    ens a == b &*& classify(0, n, access_kind(left), 0, n, access_kind(right), false) == permitted;
{
    if a < b { aligned_gap(a, b, n); }
    if b < a { aligned_gap(b, a, n); }
    match left { load_event => {} store_event => {} rmw_event => {} cas_success => {} cas_failure => {} }
    match right { load_event => {} store_event => {} rmw_event => {} cas_success => {} cas_failure => {} }
}

// A larger naturally aligned power-of-two slot starts and ends on the
// smaller grid. The width and ratio range over all supported integer widths.
lem nested_on_grid(small: i128, unit: width, big: i128, ratio: width, shared: i128)
    req 0 <= small &*& 0 <= big &*& bytes(unit) * bytes(ratio) <= 16 &*&
        small % bytes(unit) == 0 &*& big % (bytes(unit) * bytes(ratio)) == 0 &*&
        small <= shared &*& shared < small + bytes(unit) &*&
        big <= shared &*& shared < big + bytes(unit) * bytes(ratio);
    ens big <= small &*& small + bytes(unit) <= big + bytes(unit) * bytes(ratio);
{
    match unit { one => {} two => {} four => {} eight => {} sixteen => {} }
    match ratio { one => {} two => {} four => {} eight => {} sixteen => {} }
    let n = bytes(unit);
    let pieces = bytes(ratio);
    let total = n * pieces;
    div_rem_nonneg(big, total);
    let start = big / total;
    div_rem_nonneg_unique(big, n, start * pieces, 0);
    div_rem_nonneg_unique(big + total, n, (start + 1) * pieces, 0);
    if small < big { aligned_gap(small, big, n); }
    aligned_gap(small, big + total, n);
}

lem high_address()
    req true;
    ens 0xffffffffffffffff + bytes(one) == 0xfffffffffffffff0 + bytes(sixteen) &*&
        0xfffffffffffffff0 + bytes(sixteen) == 0x10000000000000000;
{
    nested_on_grid(0xffffffffffffffff, one, 0xfffffffffffffff0, sixteen, 0xffffffffffffffff);
    assert 0xfffffffffffffff0 + bytes(sixteen) == 0x10000000000000000;
}

lem ordinary_byte(n: i32, j: i32, e: effect, plain_writes: bool, ordered: bool)
    req 0 < n &*& 0 <= j &*& j < n;
    ens classify(0, n, access_kind(e), j, 1, if plain_writes { plain_write } else { plain_read }, ordered) ==
        if !ordered && (plain_writes || (e != load_event && e != cas_failure)) { ordinary_race } else { permitted };
{
    match e { load_event => {} store_event => {} rmw_event => {} cas_success => {} cas_failure => {} }
}

// Both operations belong to the larger interval and share a byte. No
// unsigned-address end calculation enters the normalized classifier.
lem different_widths(n: i32, m: i32, offset: i32, left: effect, right: effect, ordered: bool)
    req 0 < m &*& m < n &*& 0 <= offset &*& offset + m <= n;
    ens classify(0, n, access_kind(left), offset, m, access_kind(right), ordered) ==
        if !ordered && (left != load_event && left != cas_failure || right != load_event && right != cas_failure) {
            mixed_size
        } else { permitted };
{
    match left { load_event => {} store_event => {} rmw_event => {} cas_success => {} cas_failure => {} }
    match right { load_event => {} store_event => {} rmw_event => {} cas_success => {} cas_failure => {} }
}

lem integer_pair(small: i128, unit: width, big: i128, ratio: width, shared: i128, wide_op: effect, small_op: effect, ordered: bool)
    req 0 <= small &*& 0 <= big &*& bytes(unit) * bytes(ratio) <= 16 &*&
        small % bytes(unit) == 0 &*& big % (bytes(unit) * bytes(ratio)) == 0 &*&
        small <= shared &*& shared < small + bytes(unit) &*&
        big <= shared &*& shared < big + bytes(unit) * bytes(ratio);
    ens big <= small &*& small + bytes(unit) <= big + bytes(unit) * bytes(ratio) &*&
        (ratio != one || big == small) == true &*&
        classify(0, bytes(unit) * bytes(ratio), access_kind(wide_op), small - big, bytes(unit), access_kind(small_op), ordered) ==
            if ratio != one && !ordered && (wide_op != load_event && wide_op != cas_failure || small_op != load_event && small_op != cas_failure) {
                mixed_size
            } else { permitted };
{
    nested_on_grid(small, unit, big, ratio, shared);
    match unit { one => {} two => {} four => {} eight => {} sixteen => {} }
    match ratio {
        one => { same_width(big, small, bytes(unit), shared, wide_op, small_op); }
        two => { different_widths(bytes(unit) * 2, bytes(unit), small - big, wide_op, small_op, ordered); }
        four => { different_widths(bytes(unit) * 4, bytes(unit), small - big, wide_op, small_op, ordered); }
        eight => { different_widths(bytes(unit) * 8, bytes(unit), small - big, wide_op, small_op, ordered); }
        sixteen => { different_widths(bytes(unit) * 16, bytes(unit), small - big, wide_op, small_op, ordered); }
    }
}
@*/
// === file: layout.rs ===
#![no_core]
#![feature(no_core)]
#![cfg_attr(target_has_atomic = "128", feature(integer_atomics))]

extern crate core;
use core::assert;

use core::mem::{align_of, size_of};
use core::sync::atomic::*;

macro_rules! slot {
    ($atomic:ty, $ordinary:ty, $bytes:expr) => {
        const _: () = {
            assert!(size_of::<$ordinary>() == $bytes);
            assert!(size_of::<$atomic>() == $bytes);
            assert!(align_of::<$atomic>() == align_of::<$ordinary>());
        };
    };
}

slot!(AtomicBool, bool, 1);
slot!(AtomicI8, i8, 1);
slot!(AtomicU8, u8, 1);
slot!(AtomicI16, i16, 2);
slot!(AtomicU16, u16, 2);
slot!(AtomicI32, i32, 4);
slot!(AtomicU32, u32, 4);
slot!(AtomicI64, i64, 8);
slot!(AtomicU64, u64, 8);
slot!(AtomicIsize, isize, 8);
slot!(AtomicUsize, usize, 8);
slot!(AtomicPtr<u8>, *mut u8, 8);
#[cfg(target_has_atomic = "128")]
slot!(AtomicI128, i128, 16);
#[cfg(target_has_atomic = "128")]
slot!(AtomicU128, u128, 16);

const _: () = {
    assert!(Ordering::Relaxed as u8 == 0);
    assert!(Ordering::Release as u8 == 1);
    assert!(Ordering::Acquire as u8 == 2);
    assert!(Ordering::AcqRel as u8 == 3);
    assert!(Ordering::SeqCst as u8 == 4);
};
