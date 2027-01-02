#!/usr/bin/env bash
set -euo pipefail
tests=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd -- "$scratch"
export RUSTUP_TOOLCHAIN=nightly-2026-09-25

case $# in
    0)
        bash "$tests/../prepare-verifier.sh" "$scratch"
        bin=$scratch/bin
        nov=$(rustup which --toolchain nightly-2026-11-21 rustc)
        ;;
    2) bin=$1; nov=$2 ;;
    *) echo 'Usage: controls.sh [verifier-bin repository-rustc]' >&2; exit 2 ;;
esac
positives=0
negatives=0
refinements=0

check() {
    "$bin/verifast" "${@:2}" -skip_specless_fns -rustc_args '--edition 2024' "$1" > control.log 2>&1 || {
        cat control.log >&2
        return 1
    }
    awk -v name="${1##*/}" '
        /Detected an inconsistency after axiom instantiations/ {bad=1}
        /^0 errors found \([1-9][0-9]* statements verified\)/ {print name, $0; successes++}
        END {exit (bad || successes != 1)}
    ' control.log
    ((++positives))
}

reject() {
    local expected=$1
    shift
    if "$@" > negative.log 2>&1; then
        echo "Unexpected acceptance of ${!#}" >&2
        return 1
    fi
    grep -Fq -- "$expected" negative.log || { cat negative.log >&2; return 1; }
    ((++negatives))
    echo "Rejected ${!#} ($expected)"
}

negative_vf() {
    reject "$2" "$bin/verifast" "${@:3}" -skip_specless_fns -rustc_args '--edition 2024' "$1"
}

# Verify the repository's forget body and exercise both prepared library contracts.
core_mem="$tests/../../../../../library/core/src/mem/mod.rs"
{
    echo '#![no_std]'
    echo 'use core::mem::ManuallyDrop;'
    awk '/^pub const fn forget<T>\(t: T\) \{$/ {
             print "pub const fn forget<T>(t: T)"
             print "//@ req thread_token(?owner);"
             print "//@ ens thread_token(owner);"
             print "//@ on_unwind_ens false;"
             print "/*@ safety_proof { leak <T>.own(_t, t); call(); } @*/"
             print "{"; active=1; count++; next
         }
         active {print; if ($0 == "}") active=0}
         END {exit active || count != 1}' "$core_mem"
    cat <<'RS'
pub unsafe fn abandon<T>(value: T)
//@ req thread_token(?t);
//@ ens thread_token(t);
//@ on_unwind_ens false;
{ core::mem::forget(value); }
RS
} > forget.rs
check forget.rs -allow_dead_code
sed 's/core::mem::forget(value)/core::mem::drop(value)/' forget.rs > missing-drop-owner.rs
negative_vf missing-drop-owner.rs 'No matching heap chunks: own(T_typeid)(t, value)' -allow_dead_code

# Keep the ADT in a Rust module so registration exercises its lexical scope.
mkdir local-adt
cat > local-adt/lib.rs <<'RS'
#![no_std]
mod rollback;
RS
cat > local-adt/rollback.rs <<'RS'
pub struct Wrap<T, A>(T, A);
impl<T, A> Wrap<T, A> {
    pub unsafe fn run(p: *mut usize)
    //@ req thread_token(?t) &*& *p |-> 0;
    //@ ens thread_token(t);
    //@ on_unwind_ens thread_token(t);
    {
        struct Guard { slot: *mut usize }
        impl Drop for Guard {
            fn drop(&mut self)
            //@ req thread_token(?t) &*& Wrap<T, A>::run::Guard_full_borrow_content(t, self)();
            //@ ens thread_token(t) &*& (*self).slot |-> ?p &*& *p |-> 1 &*& Wrap<T, A>::run::struct_Guard_padding(self);
            //@ on_unwind_ens false;
            /*@ safety_proof { call(); assert (*self).slot |-> ?p; leak *p |-> 1; } @*/
            {
                //@ open Wrap<T, A>::run::Guard_full_borrow_content(t, self)();
                //@ assert *self |-> ?g;
                //@ open <Wrap<T, A>::run::Guard>.own(t, g);
                //@ open_points_to(self);
                unsafe { *self.slot = 1; }
            }
        }
        let guard = Guard { slot: p };
        //@ close <Wrap<T, A>::run::Guard>.own(t, guard);
        core::mem::drop(guard);
    }
}
/*@ pred <Wrap<T, A>::run::Guard>.own(t, g) = *g.slot |-> 0; @*/
RS
check local-adt/lib.rs -allow_dead_code
cp local-adt/rollback.rs local-original
sed 's/\*self.slot = 1;/\*self.slot = 0;/' local-original >local-adt/rollback.rs
negative_vf local-adt/lib.rs 'Cannot prove 0 == 1' -allow_dead_code
sed 's/\*p |-> 0;/\*p |-> 2;/' local-original >local-adt/rollback.rs
negative_vf local-adt/lib.rs 'Cannot prove 2 == 0' -allow_dead_code
sed 's/struct Guard { slot:/struct Guard { pub slot:/' local-original >local-adt/rollback.rs
negative_vf local-adt/lib.rs 'User-provided .own or .share predicates for structs with public fields are not yet supported' -allow_dead_code

# The current per-word model admits this pair of replies for a heap header.
cat > weak-observation.rs <<'RS'
#![no_std]
/*@
lem suspended_stale_weak(strong: *std::sync::atomic::AtomicUsize, weak: *std::sync::atomic::AtomicUsize)
    req std::sync::atomic::word(strong, 0, nil) &*&
        std::sync::atomic::word_at(weak, 2, nil, True, cons(std::sync::atomic::Publication(1, True), nil));
    ens std::sync::atomic::changed(strong, std::sync::atomic::CasAcquire(1, 0, false), 1, cons(True, nil), std::sync::atomic::Wrote(1)) &*&
        std::sync::atomic::delivered(cons(True, nil)) &*& std::sync::atomic::changed(weak, std::sync::atomic::Observe, 2, nil, std::sync::atomic::Read(1));
{
    close std::sync::atomic::changed(strong, std::sync::atomic::CasAcquire(1, 0, false), 1, cons(True, nil), std::sync::atomic::Wrote(1));
    close True();
    close std::sync::atomic::delivered(nil);
    close std::sync::atomic::delivered(cons(True, nil));
    close exists::<pred()>(True);
    close exists::<list<std::sync::atomic::publication>>(cons(std::sync::atomic::Publication(1, True), nil));
    close std::sync::atomic::word(weak, 2, nil);
    close std::sync::atomic::changed(weak, std::sync::atomic::Observe, 2, nil, std::sync::atomic::Read(1));
}
@*/
RS
check weak-observation.rs

# The runtime control exercises the same uniqueness check and mutable accessor.
runtime_arc=$("$nov" --print sysroot)/lib/rustlib/src/rust/library/alloc/src/rcs/arc.rs
for method in get_mut is_unique; do
    for source in "$tests/../original/arc.rs" "$runtime_arc"; do
        awk -v method="$method" '$0 ~ "^    pub fn " method "\\(" {body=1; found++}
             body {print}
             body && /^    }$/ {body=0}
             END {if (found != 1 || body) exit 1}' "$source" > unique-body
        if [[ $source == "$runtime_arc" ]]; then diff -u snapshot-body unique-body; else mv unique-body snapshot-body; fi
    done
done
"$nov" --edition 2024 "$tests/arc-callers.rs" -o unique-borrow
./unique-borrow
echo 'is_unique returned true across a live shared payload borrow'
echo 'Heap write/readback passed. Static Weak re-upgrade and Arc handoff returned None from get_mut'
reject 'error[E0502]' "$nov" --edition 2024 --cfg check_exclusive_borrow "$tests/arc-callers.rs"

# Compile the production header and layout algorithm on the repository toolchain.
cat > layout-geometry.rs <<'RS'
#![feature(generic_atomic, set_ptr_value)]
#![allow(dead_code)]
use std::{alloc::Layout, mem::MaybeUninit, sync::atomic::Atomic};
RS
awk '/^#\[repr\(C, align\(2\)\)\]$/ {pending=$0; next}
     /^struct ArcInner<T: \?Sized> \{$/ {if (!pending) exit 1; print pending; header++; body=1}
     /^fn arcinner_layout_for_value_layout\(layout: Layout\) -> Layout \{$/ {layout++; body=1}
     body {print}
     /^}$/ {body=0}
     {pending=""}
     END {if (header != 1 || layout != 1 || body) exit 1}' "$tests/../original/arc.rs" >> layout-geometry.rs
cat >> layout-geometry.rs <<'RS'
#[repr(align(128))]
struct AlignedZst;
#[repr(align(4096))]
struct Page(u8);

fn check_record<T: ?Sized>(record: &ArcInner<T>, tail: Layout) {
    assert_eq!(arcinner_layout_for_value_layout(tail), Layout::for_value(record));
    let (_, offset) = Layout::new::<ArcInner<()>>().extend(tail).unwrap();
    let base = std::ptr::from_ref(record);
    let data = std::ptr::from_ref(&record.data);
    assert_eq!(data.cast::<u8>().addr() - base.cast::<u8>().addr(), offset);
    let rebuilt = base.cast::<u8>().cast_mut().with_metadata_of(data as *const ArcInner<T>);
    assert!(std::ptr::eq(rebuilt.cast_const(), base));
}

fn check_slice<T, const N: usize>() {
    let header = ArcInner {
        strong: Atomic::<usize>::new(1),
        weak: Atomic::<usize>::new(1),
        data: [const { MaybeUninit::<T>::uninit() }; N],
    };
    let view: &ArcInner<[MaybeUninit<T>]> = &header;
    check_record(view, Layout::array::<T>(N).unwrap());
}

trait Payload {}
impl Payload for AlignedZst {}
impl Payload for Page {}

fn check_object<T: Payload>(data: T) {
    let header = ArcInner { strong: Atomic::<usize>::new(1), weak: Atomic::<usize>::new(1), data };
    let view: &ArcInner<dyn Payload> = &header;
    check_record(view, Layout::for_value(&view.data));
}

fn check<T>() {
    let tail = Layout::new::<T>();
    assert_eq!(arcinner_layout_for_value_layout(tail), Layout::new::<ArcInner<MaybeUninit<T>>>());
    let (_, offset) = Layout::new::<ArcInner<()>>().extend(tail).unwrap();
    assert_eq!(offset, std::mem::offset_of!(ArcInner<MaybeUninit<T>>, data));
    check_slice::<T, 0>();
    check_slice::<T, 1>();
    check_slice::<T, 17>();
}

fn main() {
    check::<()>();
    check::<AlignedZst>();
    check::<bool>();
    check::<[u8; 3]>();
    check::<u64>();
    check::<Page>();
    check_object(AlignedZst);
    check_object(Page(0));
    println!("6 sized, 18 slice and 2 trait-object layouts and offsets matched");
}
RS
"$nov" --edition 2024 layout-geometry.rs -o layout-geometry
./layout-geometry

cat > sentinel-abi.rs <<'RS'
#![no_std]
use core::{num::NonZeroUsize, ptr::NonNull};

// This pointer is constructed solely from an integer with no provenance.
const _: () = {
    let bits = unsafe { core::mem::transmute::<usize, NonZeroUsize>(usize::MAX) };
    assert!(bits.get() == NonZeroUsize::MAX.get());
    let ptr = NonNull::<u8>::without_provenance(bits);
    assert!(unsafe { core::mem::transmute::<NonNull<u8>, usize>(ptr) } == usize::MAX);
};
RS
cat > release-sequence.rs <<'RS'
#![no_std]
use core::sync::atomic::{self, AtomicUsize, Ordering::{Acquire, Relaxed, Release}};
/*@
pred_ctor payload(p: *u8)() = *p |-> 17;
pred_ctor mailbox(a: *std::sync::atomic::AtomicUsize, p: *u8, id: i32)() =
    exists::<usize>(?v) &*& (v == 0 || v == 1) &*&
    [1/2]ghost_cell::<usize>(id, ?used) &*& (used == 1 || used == 0 && v == 0) &*&
    std::sync::atomic::release_seq_era(a, _, _) &*& std::sync::atomic::word(a, v, if v == 1 { cons(payload(p), nil) } else { nil });
lem start(a: *std::sync::atomic::AtomicUsize, p: *u8) -> i32
    req std::sync::atomic::word(a, 0, nil) &*& std::sync::atomic::release_seq_era(a, _, _);
    ens [_]atomic_space(MaskTop, mailbox(a, p, result)) &*& [1/2]ghost_cell::<usize>(result, 0);
{
    let id = create_ghost_cell::<usize>(0);
    close exists::<usize>(0);
    close mailbox(a, p, id)();
    create_atomic_space(MaskTop, mailbox(a, p, id));
    leak atomic_space(MaskTop, mailbox(a, p, id));
    return id;
}
fix empty_tickets(r: std::sync::atomic::reply) -> list<std::sync::atomic::ticket> { nil }
fix published(v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool { true }
fix reclaim_out(p: *u8, v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool {
    ms == if v == 1 { cons(payload(p), nil) } else { nil } &&
    (v == 1 && r == std::sync::atomic::Wrote(1) || v == 0 && r == std::sync::atomic::Miss(0))
}
@*/
unsafe fn publish<'a>(a: &'a AtomicUsize, p: *mut u8)
/*@ req [?q]lifetime_token('a) &*& thread_token(?t) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        exists::<i32>(?id) &*& [_]atomic_space(MaskTop, mailbox(a, p, id)) &*&
        [1/2]ghost_cell::<usize>(id, 0) &*& *p |-> 17; @*/
/*@ ens [q]lifetime_token('a) &*& thread_token(t); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        produce_lem_ptr_chunk std::sync::atomic::counter_ghop(
            a, std::sync::atomic::StoreRelease(1, payload(p)), MaskTop, mailbox(a, p, id),
            cons(std::sync::atomic::Ticket(id, 1/2, 0), nil), empty_tickets, published)() {
            open std::sync::atomic::tickets(_);
            open_atomic_space(MaskTop, mailbox(a, p, id));
            open mailbox(a, p, id)();
            open exists::<usize>(?v);
            merge_fractions ghost_cell::<usize>(id, _);
            ghost_cell_mutate::<usize>(id, 1);
            assert std::sync::atomic::is_counter_op(?op, _, _, _, _, _);
            close std::sync::atomic::history_word(a, _, _, none);
            op(none);
            open std::sync::atomic::changed(_, _, _, _, _);
            close exists::<usize>(1);
            close mailbox(a, p, id)();
            close_atomic_space(MaskTop);
            leak [1/2]ghost_cell::<usize>(id, 1);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::tickets(cons(std::sync::atomic::Ticket(id, 1/2, 0), nil));
        close payload(p)();
        close std::sync::atomic::deposit(payload(p));
        close std::sync::atomic::before(t, a, std::sync::atomic::StoreRelease(1, payload(p)), empty_tickets, published);
    } @*/
    //@ close std::sync::atomic::store_thread(t, a, 1, none);
    //@ close exists::<option<std::sync::atomic::unlock_read>>(none);
    a.store(1, Release);
    //@ open std::sync::atomic::stored_thread(t, a, _, none);
    //@ open std::sync::atomic::after(_, _, _, _, _, _);
    //@ open exists::<usize>(_);
    //@ open exists::<list<pred()>>(_);
    //@ open std::sync::atomic::tickets(nil);
}
unsafe fn take<'a>(a: &'a AtomicUsize, p: *mut u8) -> bool
/*@ req [?q]lifetime_token('a) &*& thread_token(?t) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        exists::<i32>(?id) &*& [_]atomic_space(MaskTop, mailbox(a, p, id)); @*/
/*@ ens [q]lifetime_token('a) &*& thread_token(t) &*& if result { *p |-> 17 } else { true }; @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        produce_lem_ptr_chunk std::sync::atomic::counter_ghop(
            a, std::sync::atomic::TakeRelaxed, MaskTop, mailbox(a, p, id), nil, empty_tickets, (reclaim_out)(p))() {
            open std::sync::atomic::tickets(nil);
            open_atomic_space(MaskTop, mailbox(a, p, id));
            open mailbox(a, p, id)();
            open exists::<usize>(?v);
            assert std::sync::atomic::is_counter_op(?op, _, _, _, _, _);
            close std::sync::atomic::history_word(a, _, _, none);
            op(none);
            open std::sync::atomic::changed(_, _, _, _, ?r);
            close exists::<usize>(0);
            close mailbox(a, p, id)();
            close_atomic_space(MaskTop);
            close std::sync::atomic::tickets(nil);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::before(t, a, std::sync::atomic::TakeRelaxed, empty_tickets, (reclaim_out)(p));
    } @*/
    //@ close exists::<option<std::sync::atomic::unlock_read>>(none);
    let res = a.compare_exchange(1, 0, Relaxed, Relaxed);
    //@ open std::sync::atomic::after(_, _, _, ?r, _, _);
    //@ open std::sync::atomic::cas_return(_, _);
    //@ open exists::<usize>(?v);
    //@ open exists::<list<pred()>>(?ms);
    //@ open std::sync::atomic::tickets(nil);
    if res.is_ok() {
        atomic::fence(Acquire);
        //@ open std::sync::atomic::delivered(_);
        //@ open std::sync::atomic::delivered(nil);
        //@ open payload(p)();
        unsafe { *p == 17 }
    } else {
        false
    }
}
RS
cat > retirement.rs <<'RS'
#![no_std]
use core::sync::atomic::{self, AtomicUsize, Ordering::{Acquire, Release}};

/*@
pred_ctor payload(p: *u8)() = *p |-> 37;
pred_ctor header(a: *std::sync::atomic::AtomicUsize, p: *u8, id: i32)() =
    [1/2]ghost_cell::<usize>(id, ?n) &*& std::sync::atomic::word(a, n, nil) &*&
    if n == 1 { payload(p)() } else { true };
fix last(v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool {
    v == 1 && ms == nil && r == std::sync::atomic::Wrote(1)
}
@*/
unsafe fn retire<'a>(a: &'a AtomicUsize, p: *mut u8) -> u8
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        exists::<i32>(?id) &*& [1/2]ghost_cell::<usize>(id, 1) &*& [_]atomic_space(MaskTop, header(a, p, id)); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *p |-> 37 &*& result == 37; @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        let dec = std::sync::atomic::SubRetiring(True, payload(p));
        let xs = cons(std::sync::atomic::Ticket(id, 1/2, 1), nil);
        produce_lem_ptr_chunk std::sync::atomic::counter_ghop(a, dec, MaskTop, header(a, p, id), xs,
                std::sync::atomic::no_tickets, last)() {
            open std::sync::atomic::tickets(xs);
            open_atomic_space(MaskTop, header(a, p, id));
            open header(a, p, id)();
            merge_fractions ghost_cell::<usize>(id, _);
            assert std::sync::atomic::is_counter_op(?op, _, _, _, _, _);
            close std::sync::atomic::history_word(a, _, _, none);
            op(none);
            open std::sync::atomic::changed(_, _, _, _, _);
            ghost_cell_mutate::<usize>(id, 0);
            close header(a, p, id)();
            close_atomic_space(MaskTop);
            leak [1/2]ghost_cell::<usize>(id, 0);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::tickets(xs);
        close True();
        close std::sync::atomic::deposit(True);
        close std::sync::atomic::before(t, a, dec, std::sync::atomic::no_tickets, last);
    } @*/
    let old = a.fetch_sub(1, Release);
    //@ open std::sync::atomic::after(_, _, _, _, _, _);
    //@ open exists::<usize>(_);
    //@ open exists::<list<pred()>>(_);
    //@ open std::sync::atomic::tickets(nil);
    //@ assert old == 1;
    atomic::fence(Acquire);
    //@ open std::sync::atomic::delivered(_);
    //@ open payload(p)();
    //@ leak std::sync::atomic::delivered(_);
    unsafe { *p }
}
RS
cat > weak-cas.rs <<'RS'
#![no_std]
use core::sync::atomic::{AtomicUsize, Ordering::{Acquire, Relaxed}};

/*@
pred_ctor zero_counter(a: *std::sync::atomic::AtomicUsize)() = std::sync::atomic::word(a, 0, nil);
fix empty(r: std::sync::atomic::reply) -> list<std::sync::atomic::ticket> { nil }
fix zero_result(v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool {
    v == 0 && ms == nil && (r == std::sync::atomic::Wrote(0) || r == std::sync::atomic::Miss(0))
}
@*/
unsafe fn try_zero<'a>(a: &'a AtomicUsize) -> Result<usize, usize>
/*@ req [?q]lifetime_token('a) &*& thread_token(?t) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        [_]atomic_space(MaskTop, zero_counter(a)); @*/
/*@ ens [q]lifetime_token('a) &*& thread_token(t) &*&
        (result == std::result::Result::Ok(0) || result == std::result::Result::Err(0)); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        produce_lem_ptr_chunk std::sync::atomic::counter_ghop(a,
                std::sync::atomic::CasAcquire(0, 0, true), MaskTop, zero_counter(a), nil, empty, zero_result)() {
            open_atomic_space(MaskTop, zero_counter(a));
            open zero_counter(a)();
            assert std::sync::atomic::is_counter_op(?op, _, _, _, _, _);
            close std::sync::atomic::history_word(a, _, _, none);
            op(none);
            open std::sync::atomic::changed(_, _, _, _, _);
            close zero_counter(a)();
            close_atomic_space(MaskTop);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::before(t, a, std::sync::atomic::CasAcquire(0, 0, true), empty, zero_result);
    } @*/
    /*@ assert std::sync::atomic::before(?thread, ?site, std::sync::atomic::CasAcquire(0, 0, true), ?out, ?post); @*/
    /*@ close exists::<bool>(false); @*/
    /*@ close std::sync::atomic::weak_before(thread, site, 0, 0, std::sync::atomic::CasAcquire(0, 0, true), out, post); @*/
    let result = a.compare_exchange_weak(0, 0, Acquire, Relaxed);
    //@ open std::sync::atomic::after(_, _, _, ?r, _, _);
    //@ open std::sync::atomic::cas_return(_, _);
    //@ open exists::<usize>(?v);
    //@ open exists::<list<pred()>>(?ms);
    //@ open std::sync::atomic::tickets(nil);
    //@ if r == std::sync::atomic::Wrote(v) { open std::sync::atomic::delivered(nil); }
    result
}
RS
cat > overflow.rs <<'RS'
#![no_std]
#![feature(abort_immediate)]
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/*@
pred_ctor counted(a: *std::sync::atomic::AtomicUsize, id: i32)() =
    [1/2]ghost_cell::<usize>(id, ?v) &*& std::sync::atomic::word(a, v, nil);
fix empty_out(r: std::sync::atomic::reply) -> list<std::sync::atomic::ticket> { nil }
fix incremented(n: usize, v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool {
    v == n && r == std::sync::atomic::Wrote(n)
}
@*/
unsafe fn increment<'a>(a: &'a AtomicUsize) -> usize
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        exists::<i32>(?id) &*& [1/2]ghost_cell::<usize>(id, ?n) &*&
        0 <= n &*& n <= isize::MAX + 1 &*& [_]atomic_space(MaskTop, counted(a, id)); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a) &*&
        result == n &*& result <= isize::MAX; @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        produce_lem_ptr_chunk std::sync::atomic::increment_ghop(t, a, none,
                MaskTop, counted(a, id), cons(std::sync::atomic::Ticket(id, 1/2, n), nil),
                empty_out, (incremented)(n))() {
            open std::sync::atomic::tickets(_);
            open_atomic_space(MaskTop, counted(a, id));
            open counted(a, id)();
            merge_fractions ghost_cell::<usize>(id, _);
            close std::sync::atomic::abort_window(a, 0);
            assert std::sync::atomic::is_increment_op(?op, _, _, _, _);
            close std::sync::atomic::history_word(a, _, _, none);
            op(none);
            open std::sync::atomic::abort_window(a, 0);
            if n > isize::MAX { leak std::sync::atomic::in_flight_increment(a, t); }
            ghost_cell_mutate::<usize>(id, std::sync::atomic::add_one(n));
            close counted(a, id)();
            close_atomic_space(MaskTop);
            leak [1/2]ghost_cell::<usize>(id, _);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::tickets(cons(std::sync::atomic::Ticket(id, 1/2, n), nil));
        close std::sync::atomic::before(t, a, std::sync::atomic::AddRelaxed, empty_out, (incremented)(n));
    } @*/
    let old = a.fetch_add(1, Relaxed);
    //@ open std::sync::atomic::after(_, _, _, _, _, _);
    //@ open exists::<usize>(_);
    //@ open exists::<list<pred()>>(_);
    //@ open std::sync::atomic::tickets(nil);
    if old > isize::MAX as usize {
        core::process::abort_immediate();
    }
    old
}
RS
cat > acquire-load.rs <<'RS'
#![no_std]
use core::sync::atomic::{AtomicUsize, Ordering::{Acquire, Release}};

/*@
pred_ctor byte(p: *u8)() = *p |-> 17;
inductive transfer = Transfer(sender: thread_id_t, gen: i32, site: *std::sync::atomic::AtomicUsize, index: usize);
fix message(x: transfer, p: *u8) -> pred() {
    std::sync::atomic::write_publication(x.gen, x.sender, x.site, x.index, byte(p))
}
fix release_head(x: transfer, p: *u8) -> pred() { std::sync::atomic::published_by(x.sender, message(x, p)) }
pred_ctor latch(a: *std::sync::atomic::AtomicUsize, p: *u8, id: i32, x: transfer)() =
    [1/2]ghost_cell::<usize>(id, ?v) &*&
    std::sync::atomic::release_seq_era(a, _, _) &*&
    if v == 0 { std::sync::atomic::word_at(a, 0, nil, True, nil) } else {
        v == 1 &*& std::sync::atomic::word_at(a, 1, cons(True, nil), release_head(x, p),
                                               cons(std::sync::atomic::Publication(0, True), nil))
    };
lem write_read_coherence(writer: thread_id_t, reader: thread_id_t)
    req true;
    ens true;
{
    let startup = std::sync::atomic::Publication(1, True);
    let clone = std::sync::atomic::Publication(2, True);
    let history = cons(clone, cons(startup, nil));
    let stamp = some(pair::<thread_id_t, usize>(writer, 1));
    assert std::sync::atomic::write_read_floor(writer, stamp) == 1;
    if writer != reader {
        assert std::sync::atomic::visible_since(startup, history, std::sync::atomic::write_read_floor(reader, stamp)) == true;
    }
    assert std::sync::atomic::visible_since(startup, history, 0) == true;
    assert std::sync::atomic::visible_since(startup, history, 1) == false;
    assert std::sync::atomic::visible_since(clone, history, 1) == true;
    // A heap owner's initial count predates a subsequent peer clone.
    let allocation = some(pair::<thread_id_t, usize>(reader, 0));
    assert std::sync::atomic::visible_since(startup, history, std::sync::atomic::write_read_floor(reader, allocation)) == true;
    assert std::sync::atomic::publication_value_at(clone) == 2;
    let released = cons(startup, history);
    assert std::sync::atomic::visible_since(startup, released, 1) == true;
}

lem start(a: *std::sync::atomic::AtomicUsize, p: *u8, x: transfer) -> i32
    req *a |-> ?initial &*& initial.inner() == 0;
    ens [_]atomic_space(MaskTop, latch(a, p, result, x)) &*& [1/2]ghost_cell::<usize>(result, 0);
{
    let id = create_ghost_cell::<usize>(0);
    std::sync::atomic::initialize_word(a, create_ghost_cell(true));
    close std::sync::atomic::word_at(a, 0, nil, True, nil);
    close latch(a, p, id, x)();
    create_atomic_space(MaskTop, latch(a, p, id, x));
    leak atomic_space(_, _);
    return id;
}
fix empty(r: std::sync::atomic::reply) -> list<std::sync::atomic::ticket> { nil }
fix stored(v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool { r == std::sync::atomic::Wrote(0) }
fix observed(x: transfer, p: *u8, v: usize, views: list<pred()>, r: std::sync::atomic::reply) -> bool {
    r == std::sync::atomic::Read(0) && views == cons(True, nil) ||
    r == std::sync::atomic::Read(1) && views == cons(release_head(x, p), nil)
}
@*/

unsafe fn publish<'a>(a: &'a AtomicUsize, p: *mut u8)
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        exists::<i32>(?id) &*& exists::<transfer>(?x) &*& [_]atomic_space(MaskTop, latch(a, p, id, x)) &*& [1/2]ghost_cell::<usize>(id, 0) &*& *p |-> 17 &*&
        x.sender == t &*& [_]std::sync::atomic::rmw_event(x.gen, t, x.site, x.index, _); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        produce_lem_ptr_chunk std::sync::atomic::publication_ghop(t, a, std::sync::atomic::Publish(1, True, message(x, p)),
                MaskTop, latch(a, p, id, x), cons(std::sync::atomic::Ticket(id, 1/2, 0), nil), empty, stored)() {
            open std::sync::atomic::tickets(_);
            open_atomic_space(MaskTop, latch(a, p, id, x));
            open latch(a, p, id, x)();
            merge_fractions ghost_cell::<usize>(id, _);
            assert std::sync::atomic::is_publication_op(?op, t, _, _, _, _);
            close std::sync::atomic::word_at_era(none, a, _, _, _, _);
            close std::sync::atomic::preceding_write(none, a, none);
            op(none, none);
            open std::sync::atomic::word_at_era(none, a, _, _, _, _);
            ghost_cell_mutate::<usize>(id, 1);
            close latch(a, p, id, x)();
            close_atomic_space(MaskTop);
            leak [1/2]ghost_cell::<usize>(id, 1);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::tickets(cons(std::sync::atomic::Ticket(id, 1/2, 0), nil));
        close byte(p)();
        leak byte(p)();
        close exists::<std::sync::atomic::write_witness>(std::sync::atomic::LocalWrite);
        close std::sync::atomic::known_write(x.gen, t, x.site, x.index);
        leak std::sync::atomic::known_write(x.gen, t, x.site, x.index);
        close std::sync::atomic::write_publication(x.gen, t, x.site, x.index, byte(p))();
        leak std::sync::atomic::write_publication(x.gen, t, x.site, x.index, byte(p))();
        close True();
        close std::sync::atomic::deposit(True);
        close std::sync::atomic::before(t, a, std::sync::atomic::Publish(1, True, message(x, p)), empty, stored);
    } @*/
    //@ close std::sync::atomic::store_thread(t, a, 1, none);
    //@ close exists::<option<std::sync::atomic::unlock_read>>(none);
    a.store(1, Release);
    //@ open std::sync::atomic::stored_thread(t, a, _, none);
    //@ open std::sync::atomic::after(_, _, _, _, _, _);
    //@ open exists::<usize>(_);
    //@ open exists::<list<pred()>>(_);
    //@ open std::sync::atomic::tickets(nil);
}

unsafe fn read<'a>(a: &'a AtomicUsize, p: *const u8) -> u8
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(a)) &*&
        exists::<i32>(?id) &*& exists::<transfer>(?x) &*& [_]atomic_space(MaskTop, latch(a, p, id, x)); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& (result == 0 || result == 17) &*&
        if result == 17 { [_]std::sync::atomic::known_write(x.gen, t, x.site, x.index) } else { true }; @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        produce_lem_ptr_chunk std::sync::atomic::publication_ghop(t, a, std::sync::atomic::ObserveAcquire, MaskTop,
                latch(a, p, id, x), nil, empty, (observed)(x, p))() {
            open_atomic_space(MaskTop, latch(a, p, id, x));
            open latch(a, p, id, x)();
            assert std::sync::atomic::is_publication_op(?op, t, _, _, _, _);
            close std::sync::atomic::word_at_era(none, a, _, _, _, _);
            close std::sync::atomic::preceding_write(none, a, none);
            op(none, none);
            open std::sync::atomic::word_at_era(none, a, _, _, _, _);
            close latch(a, p, id, x)();
            close_atomic_space(MaskTop);
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::before(t, a, std::sync::atomic::ObserveAcquire, empty, (observed)(x, p));
    } @*/
    let n = a.load(Acquire);
    //@ open std::sync::atomic::after(_, _, _, _, _, _);
    //@ open exists::<usize>(_);
    //@ open exists::<list<pred()>>(_);
    //@ open std::sync::atomic::tickets(nil);
    if n == 1 {
        //@ open [_]std::sync::atomic::published_by(x.sender, message(x, p))();
        //@ open [_]std::sync::atomic::write_publication(x.gen, x.sender, x.site, x.index, byte(p))();
        //@ close exists::<std::sync::atomic::write_witness>(std::sync::atomic::ViaAcquire(x.sender, ref_origin(a), 1, byte(p)));
        //@ close std::sync::atomic::known_write(x.gen, t, x.site, x.index);
        //@ leak std::sync::atomic::known_write(x.gen, t, x.site, x.index);
        //@ open [_]byte(p)();
        unsafe { *p }
    } else { 0 }
}
RS
cat > try-update.rs <<'RS'
#![no_std]
use core::sync::atomic::{AtomicUsize, Ordering};

trait Retry {
    unsafe fn checked_loop<'a, F: FnMut(usize) -> Option<usize>>(
        &'a self, set_order: Ordering, fetch_order: Ordering, f: F,
    ) -> Result<usize, usize>;
}

/*@
lem owned_callback<F>(t: thread_id_t, f: F)
    req <F>.own(t, f) &*& typeid(<F as std::ops::FnOnce<std_tuple_1_<usize>>>::Output) == typeid(std::option::Option<usize>);
    ens std::sync::atomic::update_callback(t, f);
{
    close exists::<bool>(false);
    close std::sync::atomic::update_callback(t, f);
}

lem arm_proposal<F>(t: thread_id_t, a: *std::sync::atomic::AtomicUsize, guard: pred(), reserve: list<std::sync::atomic::ticket>,
                    gain: fix(usize, usize, list<std::sync::atomic::ticket>),
                    claim: fix(usize, usize, usize, list<pred()>, std::sync::atomic::reply, bool), old: usize, next: usize)
    req [_]std::sync::atomic::retry_session::<F>(t, a, guard, reserve, gain, claim) &*& std::sync::atomic::tickets(reserve) &*&
        std::sync::atomic::proposed::<F>(old, std::option::Option::Some(next)) == true;
    ens std::sync::atomic::weak_before(t, a, old, next, std::sync::atomic::CasAcquire(old, next, true), (std::sync::atomic::retry_tickets)(reserve, gain, next), (claim)(old, next));
{
    open [_]std::sync::atomic::retry_session::<F>(t, a, guard, reserve, gain, claim);
    close exists::<bool>(true);
    close std::sync::atomic::weak_before(t, a, old, next, std::sync::atomic::CasAcquire(old, next, true), (std::sync::atomic::retry_tickets)(reserve, gain, next), (claim)(old, next));
}

lem fold_retry_result<F>(t: thread_id_t, a: *std::sync::atomic::AtomicUsize, r: std::result::Result<usize, usize>,
                         reserve: list<std::sync::atomic::ticket>, gain: fix(usize, usize, list<std::sync::atomic::ticket>),
                         claim: fix(usize, usize, usize, list<pred()>, std::sync::atomic::reply, bool))
    req if std::result::update_succeeded(r) {
            exists::<usize>(?next) &*&
            std::sync::atomic::after(t, a, std::sync::atomic::CasAcquire(std::result::update_observed(r), next, true), ?reply,
                (std::sync::atomic::retry_tickets)(reserve, gain, next), (claim)(std::result::update_observed(r), next)) &*&
            std::sync::atomic::cas_return(r, reply) &*&
            std::sync::atomic::proposed::<F>(std::result::update_observed(r), std::option::Option::Some(next)) == true
        } else { std::sync::atomic::tickets(reserve) &*& std::sync::atomic::proposed::<F>(std::result::update_observed(r), std::option::Option::None) == true };
    ens std::sync::atomic::retry_returned::<F>(t, a, r, reserve, gain, claim);
{
    close std::sync::atomic::retry_returned::<F>(t, a, r, reserve, gain, claim);
}
@*/

impl Retry for AtomicUsize {
    unsafe fn checked_loop<'a, F: FnMut(usize) -> Option<usize>>(
        &'a self, set_order: Ordering, fetch_order: Ordering, mut f: F,
    ) -> Result<usize, usize>
    /*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(self)) &*&
            std::sync::atomic::update_callback(t, f) &*& set_order == std::sync::atomic::Ordering::Acquire &*& fetch_order == std::sync::atomic::Ordering::Relaxed &*&
            [_]std::sync::atomic::retry_session::<F>(t, self, ?guard, ?reserve, ?gain, ?claim) &*&
            std::sync::atomic::before(t, self, std::sync::atomic::Observe, (std::sync::atomic::keep_reserve)(reserve), std::sync::atomic::observation); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& exists::<option<pair<usize, usize>>>(?attempt) &*& if std::result::update_succeeded(result) {
                exists::<usize>(?proposal) &*&
                attempt == some(pair(std::result::update_observed(result), proposal)) &*&
                std::sync::atomic::after(t, self, std::sync::atomic::CasAcquire(std::result::update_observed(result), proposal, true), ?reply,
                    (std::sync::atomic::retry_tickets)(reserve, gain, proposal), (claim)(std::result::update_observed(result), proposal)) &*&
                std::sync::atomic::cas_return(result, reply) &*&
                std::sync::atomic::proposed::<F>(std::result::update_observed(result), std::option::Option::Some(proposal)) == true
            } else { attempt == none &*& std::sync::atomic::tickets(reserve) &*& std::sync::atomic::proposed::<F>(std::result::update_observed(result), std::option::Option::None) == true }; @*/
    /*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& exists::<option<pair<usize, usize>>>(?attempt) &*&
            match attempt {
                none => std::sync::atomic::tickets(reserve),
                some(proposal) => exists::<usize>(snd(proposal)) &*&
                    std::sync::atomic::after(t, self, std::sync::atomic::CasAcquire(fst(proposal), snd(proposal), true), ?r,
                        (std::sync::atomic::retry_tickets)(reserve, gain, snd(proposal)), (claim)(fst(proposal), snd(proposal))) &*&
                    std::sync::atomic::cas_return(std::result::Result::Ok(fst(proposal)), r)
            }; @*/
    {
                /*@ std::ptr::arc_ordinary_drop(); @*/
                /*@ open std::sync::atomic::update_callback(t, f); @*/
                /*@ open exists::<bool>(?named); @*/
                /*@ if named { std::sync::atomic::named_increment_own::<F>(f, t); } @*/
                let mut prev = self.load(fetch_order);
                /*@ open std::sync::atomic::after(_, _, _, _, _, _); @*/
                /*@ open exists::<usize>(_); @*/
                /*@ open exists::<list<pred()>>(_); @*/
                /*@ close usize_own(t, prev); @*/
                /*@ close <std_tuple_1_<usize>>.own(t, std_tuple_1_::<usize> { 0: prev }); @*/
                /*@ assert std_tuple_1__0_::<usize>(?argument_slot, _); @*/
                /*@ close exists::<option<pair<usize, usize>>>(none); @*/
                while let Some(next) = f(prev) {
                    /*@ leak < <F as std::ops::FnOnce<std_tuple_1_<usize>>>::Output>.own(t, _); @*/
                    /*@ arm_proposal::<F>(t, self, guard, reserve, gain, claim, prev, next); @*/
                    /*@ close exists::<usize>(next); @*/
                    /*@ open exists::<option<pair<usize, usize>>>(none); @*/
                    /*@ close exists::<option<pair<usize, usize>>>(some(pair(prev, next))); @*/
                    match self.compare_exchange_weak(prev, next, set_order, fetch_order) {
                        x @ Ok(_) => return x,
                        Err(next_prev) => prev = next_prev
                    }
                    /*@ open exists::<usize>(_); @*/
                    /*@ open exists::<option<pair<usize, usize>>>(_); @*/
                    /*@ close exists::<option<pair<usize, usize>>>(none); @*/
                    /*@ open std::sync::atomic::cas_return(_, ?r); @*/
                    /*@ open std::sync::atomic::after(_, _, _, r, _, _); @*/
                    /*@ open exists::<usize>(_); @*/
                    /*@ open exists::<list<pred()>>(_); @*/
                    /*@ close usize_own(t, prev); @*/
                    /*@ close <std_tuple_1_<usize>>.own(t, std_tuple_1_::<usize> { 0: prev }); @*/
                    /*@ inv [_]std::ptr::arc_drop_mode(true) &*& thread_token(t) &*& [q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(self)) &*&
                            [_]std::sync::atomic::retry_session::<F>(t, self, guard, reserve, gain, claim) &*&
                            std::sync::atomic::tickets(reserve) &*& exists::<option<pair<usize, usize>>>(none) &*& lifetime_token(func_lft) &*& std_tuple_1__0::<usize>(argument_slot, _) &*&
                            <std_tuple_1_<usize>>.own(t, std_tuple_1_::<usize> { 0: prev }) &*&
                            f |-> ?fv &*& <F>.own(t, fv) &*& set_order == std::sync::atomic::Ordering::Acquire &*&
                            fetch_order == std::sync::atomic::Ordering::Relaxed; @*/
                }
                /*@ leak < <F as std::ops::FnOnce<std_tuple_1_<usize>>>::Output>.own(t, _); @*/
                Err(prev)
    }
}
RS
cat > static-origin.rs <<'RS'
#![no_std]

use core::ptr::NonNull;
use core::sync::atomic::AtomicUsize;

static FIRST: AtomicUsize = AtomicUsize::new(1);
static SECOND: AtomicUsize = AtomicUsize::new(1);

pub fn same_static() -> bool
/*@ req thread_token(?t); @*/
/*@ ens thread_token(t) &*& result == true; @*/
/*@ on_unwind_ens false; @*/
{
    let a = NonNull::from(&FIRST);
    let b = NonNull::from(&FIRST);
    /*@ assert [_]std::verifast::local_static_origin::<std::sync::atomic::AtomicUsize>("FIRST", b.as_ptr()); @*/
    /*@ leak <&'static std::sync::atomic::AtomicUsize>.own(t, a.as_ptr()); @*/
    /*@ leak <&'static std::sync::atomic::AtomicUsize>.own(t, b.as_ptr()); @*/
    a.as_ptr() as usize == b.as_ptr() as usize
}

unsafe fn convert<'a, T: ?Sized>(x: &'a T) -> NonNull<T>
/*@ req (x as pointer).address != 0 &*& pointer_within_limits(x) == true; @*/
/*@ ens result.as_ptr() as pointer == x as pointer; @*/
/*@ on_unwind_ens false; @*/
{ NonNull::from(x) }
RS
cat > raw-address.rs <<'RS'
#![no_std]
pub fn data_address<T: ?Sized>(p: *const T) -> usize
/*@ req true; @*/
/*@ ens result == (p as pointer).address; @*/
/*@ on_unwind_ens false; @*/
{ p.cast::<u8>().addr() }

pub fn data_pointer<T: ?Sized>(p: *const T) -> *const u8
/*@ req true; @*/
/*@ ens result as pointer == strip_pointer_metadata(p as pointer); @*/
/*@ on_unwind_ens false; @*/
{ p.cast::<u8>() }
RS
cat > pair.rs <<'RS'
#![no_std]

fn pair<X, Y>(x: X, y: Y) -> (X, Y)
/*@ req thread_token(?t) &*& <X>.own(t, x) &*& <Y>.own(t, y); @*/
/*@ ens thread_token(t) &*& <(X, Y)>.own(t, result); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ close <(X, Y)>.own(t, std_tuple_2_::<X, Y> { 0: x, 1: y }); @*/
    (x, y)
}
RS
cat > nonnull-as-ref.rs <<'RS'
#![no_std]

use core::ptr::NonNull;

unsafe fn tagged_address<'a, 'b, T: ?Sized>(pointer: &'b NonNull<T>) -> *const T
/*@ req [?q](*pointer |-> ?v) &*& [_]frac_borrow('b, ref_initialized_(pointer)) &*& [?token]lifetime_token('b) &*&
        [?live]lifetime_token('a) &*& ref_precreated_token(v.as_ptr(), ?tag) &*& [?f]ref_initialized(tag) &*&
        [_](<T>.share)('a, ?t, tag); @*/
/*@ ens [q](*pointer |-> v) &*& [token]lifetime_token('b) &*& [live]lifetime_token('a) &*& result == tag &*& ref_origin(result) == ref_origin(v.as_ptr()) &*& [f]ref_initialized(result); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ close std::ptr::nonnull_read('a, t, tag, false); @*/
    let address = unsafe { pointer.as_ref/*@::<T, 'a, 'b>@*/() as *const T };
    /*@ open std::ptr::nonnull_read('a, t, tag, false); @*/
    address
}
RS
# Read the integer macro in the pinned rust-src. The control adds ghost
# statements on their own lines, leaving every executable line byte-identical.
core_atomics=$(rustc --print sysroot)/lib/rustlib/src/rust/library/core/src/sync/atomic.rs
awk '/^            pub fn try_update\($/ { method = 1 }
     method && /^                let mut prev = self.load\(fetch_order\);$/ { copy = 1 }
     copy { print }
     copy && /^                Err\(prev\)$/ { found = 1; exit }
     END { if (!found) exit 1 }' "$core_atomics" > pinned-loop
awk '/^                let mut prev = self.load\(fetch_order\);$/ { copy = 1 }
     copy && /^[[:space:]]*\/\*@/ { ghost = 1 }
     copy && !ghost { print }
     ghost && /@\*\/[[:space:]]*$/ { ghost = 0 }
     copy && /^                Err\(prev\)$/ { found = 1; exit }
     END { if (!found || ghost) exit 1 }' try-update.rs > control-loop
diff -u pinned-loop control-loop
echo 'try_update loop matches pinned rust-src'

for input in release-sequence retirement weak-cas overflow acquire-load try-update static-origin raw-address pair nonnull-as-ref; do
    check "$input.rs"
done
sed 's/NonZeroUsize>(usize::MAX)/NonZeroUsize>(usize::MAX - 1)/' sentinel-abi.rs > wrong_sentinel_bits.rs
reject 'error[E0080]' "$nov" --edition 2024 --crate-type lib --emit metadata wrong_sentinel_bits.rs
sed "s/\[\_\](<T>.share)('a, ?t, tag);/exists::<thread_id_t>(?t);/" nonnull-as-ref.rs > unshared-dst.rs
negative_vf unshared-dst.rs 'No matching heap chunks: [_]share(T_typeid)'
sed 's/tag, false);/tag, true);/g' nonnull-as-ref.rs > unpinned-header.rs
negative_vf unpinned-header.rs 'No matching heap chunks: arc_header_read(T_typeid)'
for ty in X Y; do
    sed -E "s/^fn pair/unsafe fn pair/;s/ &\\*\\& <$ty>.own\\(t, [xy]\\)//" pair.rs > "missing-$ty.rs"
    negative_vf "missing-$ty.rs" "No matching heap chunks: own(${ty}_typeid)"
done
sed '/^[[:space:]]*atomic::fence(Acquire);/d' release-sequence.rs > missing_fence.rs
negative_vf missing_fence.rs 'std::sync::atomic::delivered'
sed '/^[[:space:]]*atomic::fence(Acquire);/d' retirement.rs > unfenced_retirement.rs
negative_vf unfenced_retirement.rs 'std::sync::atomic::delivered'
sed 's/if n == 1 { payload(p)() } else { true }/true/' retirement.rs > missing_retired_payload.rs
negative_vf missing_retired_payload.rs 'No matching heap chunks: std::sync::atomic::retiring_resource(std::sync::atomic::SubRetiring(True, payload(p)))()'
sed 's/a.store(1, Release)/a.store(1, Relaxed)/' release-sequence.rs > relaxed_store.rs
negative_vf relaxed_store.rs 'Ordering::Relaxed = std::sync::atomic::Ordering::Release'
sed 's/ || result == std::result::Result::Err(0)//' weak-cas.rs > must_succeed.rs
negative_vf must_succeed.rs 'Cannot prove'
sed '/core::process::abort_immediate();/d' overflow.rs > no_abort.rs
negative_vf no_abort.rs 'No matching heap chunks: thread_token'
# Exercise both directions of the bounded Relaxed callback with a real load.
cat > bounded.rs <<'RS'
#![no_std]
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};
/*@
pred_ctor bounded_word(a: *std::sync::atomic::AtomicUsize)() =
    std::sync::atomic::word_at_era(none, a, _, _, _, _);
fix incoming() -> bool { false }
fix sending() -> bool { false }
fix resources(carry: bool) -> list<std::sync::atomic::ticket> {
    if carry { cons(std::sync::atomic::Resource(True), nil) } else { nil }
}
fix outgoing(r: std::sync::atomic::reply) -> list<std::sync::atomic::ticket> { resources(sending()) }
lem supply(carry: bool)
    req true;
    ens std::sync::atomic::tickets(resources(carry));
{
    close std::sync::atomic::tickets(nil);
    if carry { close True(); close std::sync::atomic::tickets(resources(carry)); }
}
@*/
unsafe fn sample<'a>(a: &'a AtomicUsize) -> usize
/*@ req thread_token(?t) &*& [_]atomic_space(MaskTop, bounded_word(a)) &*&
        [_]frac_borrow('a, ref_initialized_(a)) &*& [?q]lifetime_token('a); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ {
        let op_kind = std::sync::atomic::ObserveBounded;
        produce_lem_ptr_chunk std::sync::atomic::publication_ghop(t, a, op_kind, MaskTop,
                bounded_word(a), resources(incoming()), outgoing, std::sync::atomic::observation)() {
            leak std::sync::atomic::tickets(resources(incoming()));
            open_atomic_space(MaskTop, bounded_word(a));
            open bounded_word(a)();
            assert std::sync::atomic::is_publication_op(?step, t, a, _, _, _);
            close std::sync::atomic::preceding_write(none, a, none);
            step(none, none);
            open exists::<pred()>(_);
            close bounded_word(a)();
            close_atomic_space(MaskTop);
            supply(sending());
        };
        supply(incoming());
        close std::sync::atomic::before(t, a, op_kind, outgoing, std::sync::atomic::observation);
    } @*/
    let n = a.load(Relaxed);
    //@ open std::sync::atomic::after(_, _, _, _, _, _);
    //@ open exists::<usize>(_);
    //@ open exists::<list<pred()>>(_);
    //@ open std::sync::atomic::tickets(outgoing(std::sync::atomic::Read(n)));
    n
}
RS
check bounded.rs
for side in incoming sending; do
    sed "/^fix $side(/s/false/true/" bounded.rs > "bounded-$side.rs"
    negative_vf "bounded-$side.rs" 'no_resource_tickets'
done

# Exercise the slot loan through a real fetch_add, including its abort branch.
sed '/exists::<i32>(?id)/i\        exists::<i32>(?slot) \&*\& [1/2]std::sync::atomic::handle_slot(slot, true) \&*\&' overflow.rs |
    sed 's/increment_ghop(t, a, none,/increment_ghop(t, a, some(pair::<i32, real>(slot, 1\/2)),/; s/::AddRelaxed, /::AddRelaxedSlot(slot, 1\/2), /; s/result == n \&\*\&/[1\/2]std::sync::atomic::handle_slot(slot, true) \&*\& result == n \&*\&/' > scoped-increment.rs
check scoped-increment.rs
sed '/exists::<i32>(?slot)/s/ \&\*\& \[1\/2\]std::sync::atomic::handle_slot(slot, true)//' scoped-increment.rs > missing-slot-loan.rs
negative_vf missing-slot-loan.rs 'handle_slot(slot, true)'
sed '/open counted(a, id)();/a\            leak std::sync::atomic::caller_slot(t, slot);' scoped-increment.rs > lost-caller-slot.rs
negative_vf lost-caller-slot.rs 'caller_slot(t,'


cat > handle-writes.rs <<'RS'
#![no_std]
/*@
lem fresh_slot()
    req true;
    ens true;
{
    let slot = std::sync::atomic::new_slot();
    std::sync::atomic::create_handle_slot(slot);
    std::sync::atomic::retire_handle_slot(slot);
    leak std::sync::atomic::slot_liveness(slot, 0);
}
lem record(era: i32, t: thread_id_t, writer: thread_id_t, p: *std::sync::atomic::AtomicUsize, i: usize, slot: i32)
    req t == writer &*& [_]std::sync::atomic::rmw_event(era, writer, p, i, 2) &*& std::sync::atomic::caller_slot(t, slot);
    ens std::sync::atomic::caller_slot(t, slot) &*& [_]std::sync::atomic::handle_observes(era, p, i, slot);
{
    std::sync::atomic::record_handle_write(era, writer, p, i, slot);
}
lem receive(era: i32, from: thread_id_t, t: thread_id_t, p: *std::sync::atomic::AtomicUsize, i: usize)
    nonghost_callers_only
    req thread_token(t) &*& [_]std::sync::atomic::known_write(era, from, p, i) &*& std::sync::atomic::owned_write(era, p, i);
    ens thread_token(t) &*& [_]std::sync::atomic::known_write(era, t, p, i) &*& std::sync::atomic::owned_write(era, p, i);
{
    std::sync::atomic::read_owned_write(era, t, p, i);
}
@*/
RS
check handle-writes.rs
sed '/retire_handle_slot(slot);/a\    std::sync::atomic::create_handle_slot(slot);' handle-writes.rs > mint-twice.rs
negative_vf mint-twice.rs 'std::sync::atomic::slot_seed'
sed 's/t == writer/true/' handle-writes.rs > other-writer.rs
negative_vf other-writer.rs 'caller_slot(writer, slot)'
sed '/^    req .*rmw_event/s/std::sync::atomic::caller_slot(t, slot)/[1\/2]std::sync::atomic::handle_slot(slot, true)/' handle-writes.rs > unowned-slot.rs
negative_vf unowned-slot.rs 'caller_slot(writer, slot)'
sed '/^    req thread_token(t).*known_write/s/ &\*& std::sync::atomic::owned_write(era, p, i)//; /read_owned_write/i\    let binding = create_ghost_cell(from);' handle-writes.rs > forged-send.rs
negative_vf forged-send.rs 'owned_write(era, p, i)'

# Even with a thread token and the complete slot, a ghost callback cannot
# import or export the owner's knowledge while an atomic space is open.
cat > owner-block.rs <<'RS'
#![no_std]
/*@
pred_ctor frame(t: thread_id_t, era: i32, p: *std::sync::atomic::AtomicUsize, i: usize, slot: i32)() =
    thread_token(t) &*& std::sync::atomic::handle_slot(slot, true) &*&
    [_]std::sync::atomic::known_write(era, t, p, i) &*& [_]std::sync::atomic::handle_observes(era, p, i, slot);
pred_ctor block_input(t: thread_id_t, era: i32, p: *std::sync::atomic::AtomicUsize, i: usize, slot: i32)() =
    frame(t, era, p, i, slot)() &*& [_]atomic_space(MaskTop, True);
lem owner_block(t: thread_id_t, era: i32, p: *std::sync::atomic::AtomicUsize, i: usize, slot: i32)
    nonghost_callers_only
    req frame(t, era, p, i, slot)() &*& [_]atomic_space(MaskTop, True);
    ens frame(t, era, p, i, slot)();
{
    let pre = block_input(t, era, p, i, slot);
    close block_input(t, era, p, i, slot)();
    produce_lem_ptr_chunk atomic_block(pre, frame(t, era, p, i, slot))() {
        open block_input(t, era, p, i, slot)();
        open_atomic_space(MaskTop, True);
        open frame(t, era, p, i, slot)();
        // OWNER_CALL
        close frame(t, era, p, i, slot)();
        close_atomic_space(MaskTop);
    } { perform_atomically(); }
}
@*/
RS
check owner-block.rs
for lemma in observe_owned_handle_write record_known_handle_write read_owned_write; do
    if [[ $lemma == read_owned_write ]]; then
        action="close std::sync::atomic::owned_write(era, p, i); std::sync::atomic::$lemma(era, t, p, i); open std::sync::atomic::owned_write(era, p, i);"
    else
        action="std::sync::atomic::$lemma(era, t, p, i, slot);"
    fi
    sed "s|// OWNER_CALL|$action|" owner-block.rs > "in-block-$lemma.rs"
    negative_vf "in-block-$lemma.rs" 'nonghost_callers_only'
done

# Drive the actual counter_op contracts for both operations on the same word.
# The reversed trace acquires at the very step subsequently used by Release.
cat > sequence-order.rs <<'RS'
#![no_std]
/*@
fix try_reverse() -> bool { false }
lem sequence_order(forward: bool, t: thread_id_t, writer: thread_id_t, p: *std::sync::atomic::AtomicUsize,
                   era: i32, site: *std::sync::atomic::AtomicUsize, index: usize, slot: i32)
    req std::sync::atomic::word(p, 3, nil) &*& std::sync::atomic::release_seq_era(p, ?rs, ?start) &*&
        [_]std::sync::atomic::handle_observes(era, site, index, slot) &*&
        std::sync::atomic::is_counter_op(?release, writer, p, std::sync::atomic::SubReleaseSlot(slot, True), ?P, ?Q) &*& P() &*&
        std::sync::atomic::is_counter_op(?acquire, t, p, std::sync::atomic::CasAcquireSeq(t, if forward { 2 } else { 3 }, if forward { 2 } else { 3 }), ?A, ?B) &*& A();
    ens if forward { [_]std::sync::atomic::known_write(era, t, site, index) } else { true };
{
    let n = if forward { 2 } else { 3 };
    let cas = std::sync::atomic::CasAcquireSeq(t, n, n);
    let sub = std::sync::atomic::SubReleaseSlot(slot, True);
    if !forward {
        close std::sync::atomic::history_word(p, 3, nil, none);
        acquire(none);
        open std::sync::atomic::changed(p, cas, 3, nil, _);
    }
    close std::sync::atomic::history_word(p, 3, nil, none);
    release(none);
    open std::sync::atomic::changed(p, sub, 3, nil, _);
    if forward {
        close std::sync::atomic::history_word(p, 2, nil, none);
        acquire(none);
        open std::sync::atomic::changed(p, cas, 2, nil, _);
    }
    if forward || try_reverse() {
        std::sync::atomic::observe_released_handle_write(era, t, rs, start, if forward { start + 1 } else { start }, site, index, slot);
    }
    leak Q(3, nil, std::sync::atomic::Wrote(3));
    leak B(n, nil, std::sync::atomic::Wrote(n));
    leak std::sync::atomic::word(p, 2, nil);
    leak std::sync::atomic::release_seq_era(p, rs, start + 1);
    leak std::sync::atomic::is_counter_op(release, _, _, _, _, _);
    leak std::sync::atomic::is_counter_op(acquire, _, _, _, _, _);
}
@*/
RS
check sequence-order.rs
sed '/^fix try_reverse/s/false/true/' sequence-order.rs > reversed-sequence.rs
negative_vf reversed-sequence.rs 'rel_step < acq_step'

# Mutate only the direction of a Resource ticket on real CAS and store calls.
sed -e 's/zero_counter(a), nil, empty/zero_counter(a), cons(std::sync::atomic::Resource(True), nil), empty/' \
    -e '/open_atomic_space/i\            open std::sync::atomic::tickets(cons(std::sync::atomic::Resource(True), nil)); open True();' \
    -e '/close std::sync::atomic::before/i\        close True(); close std::sync::atomic::tickets(cons(std::sync::atomic::Resource(True), nil));' \
    weak-cas.rs > cas-resource-input.rs
negative_vf cas-resource-input.rs 'no_resource_tickets'

for reply in Wrote Miss; do
    sed -e "/^fix empty/s/{ nil }/{ if r == std::sync::atomic::$reply(0) { cons(std::sync::atomic::Resource(True), nil) } else { nil } }/" \
        -e 's/open std::sync::atomic::changed(_, _, _, _, _)/open std::sync::atomic::changed(_, _, _, _, ?r)/' \
        -e "/close_atomic_space/a\\            if r == std::sync::atomic::$reply(0) { close True(); close std::sync::atomic::tickets(empty(r)); }" \
        -e "/^    \\/\\/@ open std::sync::atomic::tickets(nil)/i\\    //@ if r == std::sync::atomic::$reply(0) { open std::sync::atomic::tickets(empty(r)); open True(); }" \
        weak-cas.rs > "cas-resource-$reply.rs"
done
check cas-resource-Wrote.rs
negative_vf cas-resource-Miss.rs 'no_resource_tickets'

for spec in release-sequence acquire-load; do
    awk '/^unsafe fn / && seen++ { exit }
        /^fix empty(_tickets)?\(/ {sub(/\{ nil \}/,"{ cons(std::sync::atomic::Resource(True), nil) }")}
        /open std::sync::atomic::tickets\(nil\);/ && /\/\/@/ {
            print "    //@ open std::sync::atomic::tickets(cons(std::sync::atomic::Resource(True), nil));"
            print "    //@ open True();"
        }
        {print}
        /leak \[1\/2\]ghost_cell::<usize>\(id, 1\);/ {
            print "            close True(); close std::sync::atomic::tickets(cons(std::sync::atomic::Resource(True), nil));"
        }' "$spec.rs" > "$spec-resource-output.rs"
    negative_vf "$spec-resource-output.rs" 'no_resource_tickets'
done

# Name the era before the real StoreRelease and try to reclaim its old key.
awk '
    /^unsafe fn publish/ { active=1 }
    active && /assert std::sync::atomic::is_counter_op/ {
        print "            assert std::sync::atomic::release_seq_era(a, ?prior, _);"
    }
    {print}
    active && /op\(none\);/ {
        print "            assert std::sync::atomic::release_seq_era(a, prior, _);"
        active=0
    }
' release-sequence.rs > stale-store-era.rs
sed 's/release_seq_era(a, prior, _);/release_seq_era(a, std::sync::atomic::NextSeq(prior), 0);/' stale-store-era.rs > refreshed-store-era.rs
check refreshed-store-era.rs
negative_vf stale-store-era.rs 'release_seq_era(a, prior, _)'

cat > size-lifetime.rs <<'RS'
#![no_std]
unsafe fn size<'a, 'b, T: ?Sized>(x: &'a T) -> usize
/*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(x)) &*& [_](<T>.share)('a, t, x); @*/
/*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& result == std::mem::size_of_val(x); @*/
/*@ on_unwind_ens false; @*/
{ core::mem::size_of_val/*@::<T,'a>@*/(x) }
RS
check size-lifetime.rs
sed "/^\\/\\*@ \\(req\\|ens\\)/s/'a/'b/g" size-lifetime.rs > unrelated-lifetime.rs
negative_vf unrelated-lifetime.rs "lifetime_token('a)"
sed "s/(<T>.share)('a, t, x)/(<T>.share)('b, t, x)/" size-lifetime.rs > unrelated-share.rs
negative_vf unrelated-share.rs '[_]share(T_typeid)'


# The resource carries the same ghost-cell fraction as the permitted Ticket.
# Only its representation at the Relaxed callback boundary changes.
awk '
    /^pred_ctor counted/ {print "pred_ctor half_cell(id: i32, n: usize)() = [1/2]ghost_cell::<usize>(id, n);"}
    {gsub(/std::sync::atomic::Ticket\(id, 1\/2, n\)/, "std::sync::atomic::Resource(half_cell(id, n))")}
    /close std::sync::atomic::tickets\(cons/ {print "        close half_cell(id, n)();"}
    {print}
    /open std::sync::atomic::tickets\(_\);/ {print "            open half_cell(id, n)();"}
' overflow.rs > relaxed-resource-input.rs
negative_vf relaxed-resource-input.rs 'no_resource_tickets'
awk '
    /^fix empty_out/ {sub(/\{ nil \}/, "{ cons(std::sync::atomic::Resource(True), nil) }")}
    /leak \[1\/2\]ghost_cell/ {
        print "            close True();"
        print "            close std::sync::atomic::tickets(empty_out(std::sync::atomic::Wrote(n)));"
    }
    {print}
' overflow.rs > relaxed-resource-output.rs
negative_vf relaxed-resource-output.rs 'no_resource_tickets'
sed 's/a.load(Acquire)/a.load(core::sync::atomic::Ordering::Relaxed)/' acquire-load.rs > relaxed_acquisition.rs
negative_vf relaxed_acquisition.rs 'Cannot prove std::sync::atomic::ObserveAcquire = std::sync::atomic::Observe'
sed 's/unsafe { \*p }/unsafe { *(p as *mut u8) = 17; *p }/' acquire-load.rs > exclusive_read.rs
negative_vf exclusive_read.rs 'No matching heap chunks: points_to_<u8>'
sed 's/visible_since(startup, history, 0) == true/visible_since(startup, history, 0) == false/' acquire-load.rs > stale-startup.rs
negative_vf stale-startup.rs 'Cannot prove'
sed 's/visible_since(startup, history, 1) == false/visible_since(startup, history, 1) == true/' acquire-load.rs > preclone-startup.rs
negative_vf preclone-startup.rs 'Cannot prove'
sed 's/ViaAcquire(x.sender, ref_origin(a), 1,/ViaAcquire(t, ref_origin(a), 1,/' acquire-load.rs > wrong-release-writer.rs
negative_vf wrong-release-writer.rs 'acquire_read'
sed 's/ViaAcquire(x.sender, ref_origin(a), 1,/ViaAcquire(x.sender, ref_origin(a), 0,/' acquire-load.rs > wrong-acquire-value.rs
negative_vf wrong-acquire-value.rs 'acquire_read'
sed 's/write_read_floor(reader, allocation)) == true/write_read_floor(reader, allocation)) == false/' acquire-load.rs > heap-birth-hides-peer.rs
negative_vf heap-birth-hides-peer.rs 'Cannot prove'

sed 's/Err(next_prev) => prev = next_prev/Err(next_prev) => return Err(next_prev)/' try-update.rs > early_retry_exit.rs
negative_vf early_retry_exit.rs 'std::sync::atomic::cas_return(std::result::Result::Ok(fst(proposal)), r)'

sed 's/let b = NonNull::from(\&FIRST)/let b = NonNull::from(\&SECOND)/' static-origin.rs > wrong_origin.rs
negative_vf wrong_origin.rs 'No matching heap chunks: [_]std::verifast::local_static_origin'
sed 's/result == (p as pointer).address/result != (p as pointer).address/' raw-address.rs > wrong_address.rs
negative_vf wrong_address.rs 'Cannot prove'
sed "s/x: \&'a T/x: \&'a mut T/" static-origin.rs > mutable_source.rs
negative_vf mutable_source.rs 'No such function: std::convert::From::from'
cat >variance.rs <<'RS'
#![feature(rustc_attrs)]
pub struct Arc<
    #[rustc_assert_variance(covariant)] T: ?Sized,
>(*const T);
RS
"$nov" --emit=metadata --crate-type lib variance.rs
sed 's/\*const T/*mut T/' variance.rs > invariant.rs
reject 'expected to be covariant' "$nov" --emit=metadata --crate-type lib invariant.rs

mkdir variance
cat > variance/lib.rs <<'RS'
#![no_std]
#![feature(rustc_attrs)]
mod arc;
RS
cat > variance/arc.rs <<'RS'
pub struct Arc<
    #[rustc_assert_variance(covariant)] T: ?Sized,
>(*const T);
const _: () = assert!(stringify!(#[rustc_assert_variance(covariant)]).as_bytes()[0] == b'#');
pub fn example() -> u8
/*@ req true; @*/
/*@ ens result == 3; @*/
/*@ on_unwind_ens false; @*/
{ 3 }
RS
check variance/lib.rs
sed -i 's/^    #\[rustc_assert_variance(covariant)\]/    #[rustc_assert_variance(invariant)]/' variance/arc.rs
negative_vf variance/lib.rs 'rustc_assert_variance'

cat > projection.rs <<'RS'
#![no_std]
pub trait BorrowAt<'r> { type Item; }
pub unsafe fn bound<'a, 'b, T, F, G>()
where F: for<'r> FnOnce(&'r T, &'r T) -> &'r T, G: for<'r> BorrowAt<'r, Item = &'r T>
/*@ req true; @*/
/*@ ens true; @*/
/*@ on_unwind_ens false; @*/
{
    /*@ assert typeid(<G as BorrowAt<'a>>::Item) == typeid(&'a T); @*/
    /*@ assert typeid(<F as std::ops::FnOnce<std_tuple_2_<&'a T, &'a T>>>::Output) == typeid(&'a T); @*/
}
pub unsafe fn promoted() -> usize
/*@ req thread_token(?t); @*/
/*@ ens thread_token(t) &*& result == 513; @*/
/*@ on_unwind_ens false; @*/
{
    let p: &'static usize = &513;
    let n = *p;
    /*@ leak <&'static usize>.own(t, p); @*/
    n
}
RS
check projection.rs
sed 's/result == 513/result == 514/' projection.rs > wrong-promotion.rs
negative_vf wrong-promotion.rs 'Cannot prove result2 = 514.'
sed "s/, \&'a T>>/, \&'b T>>/" projection.rs > unequal-regions.rs
negative_vf unequal-regions.rs 'Assertion might not hold. (Cannot prove std::ops::FnOnce::Output_typeid'

cat > captured.rs <<'RS'
#![no_std]
#![feature(fn_traits)]
pub unsafe fn captured(n: u32) -> u32
/*@ req thread_token(?t); @*/
/*@ ens thread_token(t) &*& result == n; @*/
/*@ on_unwind_ens false; @*/
{
    core::ops::FnOnce::call_once(move |_:u32|
        /*@ req true; @*/
        /*@ ens result == self.0; @*/
        /*@ on_unwind_ens false; @*/
        n, (0,))
}
RS
check captured.rs

cat > items.rs <<'RS'
#![no_std]
unsafe fn same<F: Copy, G: Copy>(_: F, _: G)
/*@ req typeid(F) == typeid(G) &*& std::mem::size_of::<F>() == 0 &*& std::mem::align_of::<F>() == 1; @*/
/*@ ens true; @*/
/*@ on_unwind_ens false; @*/
{}
pub unsafe fn cast_item<T>()
/*@ req true; @*/
/*@ ens true; @*/
/*@ on_unwind_ens false; @*/
{ unsafe { same(<*mut u8>::cast::<T>, <*mut u8>::cast::<T>) } }
RS
check items.rs

cat > result.rs <<'RS'
#![no_std]
pub unsafe fn recover(input: Result<u32,u32>) -> u32
/*@ req thread_token(?t); @*/
/*@ ens thread_token(t) &*& result == match input { Result::Ok(v) => v, Result::Err(e) => e }; @*/
/*@ on_unwind_ens false; @*/
{
    input.unwrap_or_else(|e| /*@ req true; @*/ /*@ ens result == e; @*/ /*@ on_unwind_ens false; @*/ e)
}
RS
check result.rs

sed 's/^        n, (0,))/        if n == 0 { 1 } else { n }, (0,))/' captured.rs > wrong-capture.rs
negative_vf wrong-capture.rs 'Cannot prove result = get_$closure$'
sed 's/cast::<T>)/cast::<u16>)/' items.rs > wrong-item.rs
negative_vf wrong-item.rs 'Cannot prove $fn_item$'

cat > ptr-layout.rs <<'RS'
#![no_std]
#![feature(fn_traits, ptr_cast_slice, set_ptr_value)]
use core::alloc::Layout;
pub unsafe fn cast_item<T>(p: *mut u8) -> *mut T
/*@ req true; @*/
/*@ ens result as pointer == strip_pointer_metadata(p as pointer); @*/
/*@ on_unwind_ens false; @*/
{ core::ops::FnOnce::call_once(<*mut u8>::cast::<T>, (p,)) }
pub unsafe fn slice(p: *mut u8, n: usize) -> *mut [u8]
/*@ req true; @*/
/*@ ens result as *u8 == p &*& result.len() == n; @*/
/*@ on_unwind_ens false; @*/
{ p.cast_slice(n) }
pub unsafe fn with_meta<T: ?Sized>(p: *mut u8, q: *const T) -> *mut T
/*@ req true; @*/
/*@ ens result as pointer == pointer_ctor((p as pointer).provenance, (p as pointer).address, (q as pointer).metadata); @*/
/*@ on_unwind_ens false; @*/
{ p.with_metadata_of(q) }
pub unsafe fn fits<T>(n: usize) -> bool
/*@ req thread_token(?t); @*/
/*@ ens thread_token(t) &*& result == (n * std::mem::size_of::<T>() <= isize::MAX); @*/
/*@ on_unwind_ens false; @*/
{ match Layout::array::<T>(n) { Ok(_) => true, Err(e) => { /*@ leak <std::alloc::LayoutError>.own(t,e); @*/ false } } }
RS
pointer_model="std::ptr::mut_ptr::<impl *mut T>=${bin%/bin}/mut-byte-add.rsspec"
cat > dst-move.rs <<'RS'
#![no_std]
// A DST may include uninitialized padding, pointers, and a nontrivial destructor.
pub unsafe fn move_tail<T: ?Sized>(source: *const T, destination: *mut T, n: usize)
/*@ req thread_token(?t) &*& ((<T>.full_borrow_content)(t, source))() &*&
        (strip_pointer_metadata(destination as pointer) as *u8)[..n] |-?-> _ &*&
        (source as pointer).metadata == (destination as pointer).metadata &*&
        0 < std::mem::align_of_val(source) &*& std::mem::align_of_val(source) == std::mem::align_of_val(destination) &*&
        n == std::mem::size_of_val(source) &*& n == std::mem::size_of_val(destination) &*&
        source as usize != 0 &*& destination as usize != 0 &*& pointer_within_limits(source) == true &*& pointer_within_limits(destination) == true &*&
        source as usize % std::mem::align_of_val(source) == 0 &*& destination as usize % std::mem::align_of_val(source) == 0 &*&
        (n == 0 || source as usize + n <= destination as usize || destination as usize + n <= source as usize); @*/
/*@ ens thread_token(t) &*& (strip_pointer_metadata(source as pointer) as *u8)[..n] |-?-> _ &*&
        ((<T>.full_borrow_content)(t, destination))(); @*/
//@ on_unwind_ens false;
{
    //@ std::ptr::prepare_dst_move(t,source,destination);
    //@ close exists::<std::ptr::copy_job<u8>>(std::ptr::MoveTail(std::ptr::moved_tail::<T>(t,source,destination)));
    unsafe { core::ptr::copy_nonoverlapping(source.cast::<u8>(), destination.cast::<u8>(), n); }
    //@ open std::ptr::moved_tail::<T>(t,source,destination)();
}

pub unsafe fn copy_elements(src: *const u16, dst: *mut u16, n: usize)
//@ req [?f]src[..n] |-> ?values &*& dst[..n] |-> _;
//@ ens [f]src[..n] |-> values &*& dst[..n] |-> values;
//@ on_unwind_ens false;
{
    //@ close exists::<std::ptr::copy_job<u16>>(std::ptr::CopyElements(f, values));
    unsafe { core::ptr::copy_nonoverlapping(src, dst, n); }
}
RS
check dst-move.rs -extern_spec "$pointer_model"
sed 's/destination.cast::<u8>(), n);/destination.cast::<u8>(), 0);/' dst-move.rs > short-copy.rs
negative_vf short-copy.rs 'No matching heap chunks: std::ptr::dst_move(' -extern_spec "$pointer_model"
sed 's/(source as pointer).metadata == (destination as pointer).metadata/true/' dst-move.rs > wrong-copy-metadata.rs
negative_vf wrong-copy-metadata.rs 'Cannot prove get_pointer_metadata(source) = get_pointer_metadata(destination)' -extern_spec "$pointer_model"
sed 's/n == 0 || source as usize + n <= destination as usize || destination as usize + n <= source as usize/true/' dst-move.rs > overlapping-copy.rs
negative_vf overlapping-copy.rs 'Cannot prove std::mem::size_of_val(T_typeid, source) = 0 ||' -extern_spec "$pointer_model"
sed 's/((<T>.full_borrow_content)(t, source))() \&\*\&/true \&*\&/' dst-move.rs > unowned-copy.rs
negative_vf unowned-copy.rs 'No matching heap chunks: @(@(full_borrow_content(T_typeid), t), source)()' -extern_spec "$pointer_model"

check ptr-layout.rs -extern_spec "$pointer_model"
sed 's/result.len() == n/result.len() == 0/' ptr-layout.rs > wrong-length.rs
negative_vf wrong-length.rs 'Cannot prove' -extern_spec "$pointer_model"

# Reconstruct the original half-slot precondition using the cleanup contract
# and RustBelt's atomic-block rule. The verifier requires a linear continuation.
cat > scope-cleanup.rs <<'RS'
#![no_std]

/*@
pred_ctor cleanup_input<A>(p: *A, a: A, f: real, tag: *A, q: real, c: std::mem::verifast::allocation_cleanup, frame: pred())() =
    std::mem::verifast::is_close_allocator_scope::<A>(_, p, a, f, tag, q, c, frame) &*& frame() &*& [q]ref_initialized(tag) &*& if c.overflow { (c.ready)() } else {
        exists::<option<std::mem::verifast::CallResult>>(?out) &*& match out {
            none => (c.interrupted)(c.thread, c.state, ?args),
            some(r) => (c.after)(c.thread, c.state, ?args, r) &*& match r { Result::Ok(v) => false, Result::Err(e) => true }
        }};
pred_ctor recovered<A>(t: thread_id_t, p: *A, a: A, f: real)() = [1/2 - f](*p |-> a) &*& <A>.own(t, a);

lem restore_stock_half<A>(p: *A, a: A, f: real, tag: *A, q: real, c: std::mem::verifast::allocation_cleanup, frame: pred())
    nonghost_callers_only
    req [f](*p |-> a) &*& 0 < f &*& f < 1/2 &*&
        cleanup_input::<A>(p, a, f, tag, q, c, frame)();
    ens [1/2](*p |-> a) &*& <A>.own(c.thread, a);
{
    let pre = cleanup_input::<A>(p, a, f, tag, q, c, frame);
    let post = recovered::<A>(c.thread, p, a, f);
    produce_lem_ptr_chunk atomic_block(pre, post)() {
        open cleanup_input::<A>(p, a, f, tag, q, c, frame)();
        assert std::mem::verifast::is_close_allocator_scope::<A>(?restore, p, a, f, tag, q, c, frame);
        restore();
        leak std::mem::verifast::is_close_allocator_scope::<A>(restore, p, a, f, tag, q, c, frame);
        close recovered::<A>(c.thread, p, a, f)();
    } {
        perform_atomically();
        open recovered::<A>(c.thread, p, a, f)();
    }
}
@*/
RS
check scope-cleanup.rs
sed '/^        restore();$/d' scope-cleanup.rs > missing-recovery.rs
negative_vf missing-recovery.rs 'No matching heap chunks: [(1/2 - f)]points_to<A>(p, a)'
sed 's/std::mem::verifast::is_close_allocator_scope/[_]std::mem::verifast::is_close_allocator_scope/g' scope-cleanup.rs > shared-recovery.rs
negative_vf shared-recovery.rs 'Full lemma function pointer chunk required.'

cat > unsupported-item.rs <<'RS'
#![no_std]
fn marker<T>() {}
unsafe fn take<F>(_: F)
/*@ req true; @*/ /*@ ens true; @*/ /*@ on_unwind_ens false; @*/
{}
pub unsafe fn erased_pointer()
/*@ req true; @*/ /*@ ens true; @*/ /*@ on_unwind_ens false; @*/
{ unsafe { take(marker::<*const u8>) } }
RS
negative_vf unsupported-item.rs 'Unsupported nominal callable type argument'

cat > borrowed.rs <<'RS'
#![no_std]
#![feature(fn_traits)]
pub unsafe fn borrowed<'a>(p: &'a u32) -> *const u32
/*@ req thread_token(?t); @*/
/*@ ens thread_token(t) &*& result == p; @*/
/*@ on_unwind_ens false; @*/
{
    core::ops::FnOnce::call_once(move |_: ()|
        /*@ req true; @*/ /*@ ens result == self.0; @*/ /*@ on_unwind_ens false; @*/
        p as *const u32, ((),))
}
RS
check borrowed.rs

cat > checked-allocation.rs <<'RS'
#![no_std]
#![feature(allocator_api)]
extern crate alloc as std;
use std::alloc::{AllocError, Allocator, Global, Layout};
use core::ptr::NonNull;
/*@
type Args = std_tuple_1_<std::alloc::Layout>;
type Allocation = std::result::Result<std::ptr::NonNull<[u8]>, std::alloc::AllocError>;
pred_ctor ready()(t: thread_id_t, s: i32, args: Args) = true;
pred_ctor allocated()(t: thread_id_t, s: i32, args: Args, r: Allocation) =
    exists::<option<Allocation>>(some(r)) &*& match r { Result::Ok(p) => std::alloc::alloc_block_in(std::alloc::Global_alloc_id, p.as_ptr() as *u8, args.0) &*&
        array_at_lft(std::alloc::Global_alloc_id.lft, p.as_ptr() as *u8, args.0.size(), ?bs) &*& forall(bs,(eq)(0)) == true, Result::Err(e) => true };
pred_ctor interrupted()(t: thread_id_t, s: i32, args: Args) = exists::<option<Allocation>>(none);
fix allocation_contract() -> std::ops::once_contract<Args, Allocation> {
    std::ops::OnceContract(ready(), allocated(), some(interrupted()))
}
@*/
unsafe fn invoke<F: FnOnce(Layout) -> Result<NonNull<[u8]>, AllocError>>(f: F, layout: Layout) -> Result<NonNull<[u8]>, AllocError>
/*@ req thread_token(?t) &*& (<F>.verifast_fn_once)(f) == std::ops::once_signature::<Args, Allocation>(allocation_contract()); @*/
/*@ ens thread_token(t) &*& exists::<option<Allocation>>(some(result)) &*& allocated()(t, 0, std_tuple_1_::<std::alloc::Layout>{ 0:layout }, result); @*/
/*@ on_unwind_ens thread_token(t) &*& exists::<option<Allocation>>(none) &*& interrupted()(t, 0, std_tuple_1_::<std::alloc::Layout>{ 0:layout }); @*/
{
    //@ std::ops::begin_once::<F, Args, Allocation>(f, 0, allocation_contract());
    //@ close ready()(t, 0, std_tuple_1_::<std::alloc::Layout>{ 0:layout });
    f(layout)
}
pub unsafe fn checked(layout: Layout) -> Result<NonNull<[u8]>, AllocError>
/*@ req thread_token(?t); @*/
/*@ ens thread_token(t) &*& exists::<option<Allocation>>(some(result)) &*& allocated()(t, 0, std_tuple_1_::<std::alloc::Layout>{0:layout}, result); @*/
/*@ on_unwind_ens thread_token(t) &*& exists::<option<Allocation>>(none) &*& interrupted()(t, 0, std_tuple_1_::<std::alloc::Layout>{0:layout}); @*/
{
    unsafe { invoke(|l|
      /*@ fn_once std::ops::OnceContract(ready(), allocated(), some(interrupted())); @*/
      /*@ req thread_token(?t); @*/
      /*@ ens thread_token(t) &*& exists::<option<Allocation>>(some(result)) &*& match result { Result::Ok(p) => std::alloc::alloc_block_in(std::alloc::Global_alloc_id, p.as_ptr() as *u8, l) &*&
           array_at_lft(std::alloc::Global_alloc_id.lft, p.as_ptr() as *u8, l.size(), ?bs) &*& forall(bs,(eq)(0)) == true, Result::Err(e) => true }; @*/
      /*@ on_unwind_ens thread_token(t) &*& exists::<option<Allocation>>(none); @*/
      /*@ safety_proof { leak <std::alloc::Layout>.own(_t, l); let o = call(); open exists::<option<Allocation>>(_); match o {
          returning(r) => { match r {
              Result::Ok(p) => { leak std::alloc::alloc_block_in(_,_,_); leak array_at_lft(_,_,_,_); std::ptr::close_NonNull_own(_t,p); }
              Result::Err(e) => { close <std::alloc::AllocError>.own(_t,e); }
          } close <std::result::Result<std::ptr::NonNull<[u8]>, std::alloc::AllocError>>.own(_t,r); }
          unwinding => {}
      } } @*/
      Global.allocate_zeroed(l), layout) }
}
RS
check checked-allocation.rs -allow_dead_code
sed 's/Global.allocate_zeroed(l)/Global.allocate(l)/' checked-allocation.rs > missing-zeroes.rs
negative_vf missing-zeroes.rs 'No matching heap chunks: array_at_lft' -allow_dead_code
# The forwarder must derive the effect from the callback's actual contract.
sed '0,/p.as_ptr() as \*u8, args.0/s//p.as_ptr() as *u8 + 1, args.0/' checked-allocation.rs > wrong-effect.rs
negative_vf wrong-effect.rs 'No matching heap chunks: std::alloc::alloc_block_in' -allow_dead_code

sed 's/some(interrupted())/none/g' checked-allocation.rs > wrong-unwind.rs
negative_vf wrong-unwind.rs 'Cannot prove false' -allow_dead_code

cat > checked-item.rs <<'RS'
#![no_std]
unsafe fn invoke<U, F: FnOnce(*mut u8) -> *mut U>(f: F, p: *mut u8) -> *mut U
/*@ req thread_token(?t) &*& (<F>.verifast_fn_once)(f) ==
        std::ops::once_signature::<std_tuple_1_<*u8>, *U>(std::ops::cast_contract::<u8,U>()); @*/
/*@ ens thread_token(t) &*& result as pointer == strip_pointer_metadata(p as pointer); @*/
/*@ on_unwind_ens thread_token(t) &*& false; @*/
{
    //@ std::ops::begin_once::<F,std_tuple_1_<*u8>,*U>(f, 0, std::ops::cast_contract::<u8,U>());
    //@ close std::ops::cast_input::<u8,U>()(t, 0, std_tuple_1_::<*u8>{0:p});
    let r = f(p);
    //@ open exists::<option<*U>>(some(r));
    //@ open std::ops::cast_output::<u8,U>()(t, 0, _, r);
    r
}
pub unsafe fn cast<U>(p: *mut u8) -> *mut U
/*@ req thread_token(?t); @*/
/*@ ens thread_token(t) &*& result as pointer == strip_pointer_metadata(p as pointer); @*/
/*@ on_unwind_ens thread_token(t) &*& false; @*/
{ unsafe { invoke(<*mut u8>::cast::<U>, p) } }
RS
check checked-item.rs -allow_dead_code -extern_spec "$pointer_model"
cat > forged-once.rs <<'RS'
#![no_std]
pub struct Forged;
pub unsafe fn checked() /*@ req true; @*/ /*@ ens true; @*/ {}
/*@ pred <Forged>.verifast_fn_once(f) = true; @*/
RS
negative_vf forged-once.rs 'Only checked closure contracts may define verifast_fn_once'

cat > allocator-bytes.rs <<'RS'
#![no_std]
#![feature(allocator_api)]
use core::{alloc::{AllocError, Allocator, Layout}, ptr::NonNull};

pub unsafe fn allocate<'a, A: Allocator>(a: &'a A, layout: Layout) -> Result<NonNull<[u8]>, AllocError>
/*@ req thread_token(?t) &*& std::alloc::Allocator::<&'a A>(t, a, ?id) &*& [_]frac_borrow('a, ref_initialized_(a)) &*& [?q]lifetime_token('a); @*/
/*@ ens thread_token(t) &*& std::alloc::Allocator::<&'a A>(t, a, id) &*& [q]lifetime_token('a) &*& exists::<option<std::result::Result<std::ptr::NonNull<[u8]>, std::alloc::AllocError>>>(some(result)) &*& match result {
        Result::Ok(p) => std::alloc::alloc_block_in(id, p.as_ptr() as *u8, layout) &*&
            array_at_lft(id.lft, p.as_ptr() as *u8, layout.size(), ?bs) &*& forall(bs, (eq)(0)) == true,
        Result::Err(e) => true
    }; @*/
/*@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<&'a A>(t, a, id) &*& [q]lifetime_token('a) &*& exists::<option<std::result::Result<std::ptr::NonNull<[u8]>, std::alloc::AllocError>>>(none); @*/
{
    /*@ std::alloc::arc_ref_share::<'a,A>(a); @*/
    /*@ std::alloc::close_Allocator_ref::<'a,A>(t,a); @*/
    a.allocate_zeroed/*@::<A, 'a>@*/(layout)
}
RS
check allocator-bytes.rs
sed 's/a\.allocate_zeroed/a.allocate/' allocator-bytes.rs > wrong-bytes.rs
negative_vf wrong-bytes.rs 'No matching heap chunks: array_at_lft'

cat > unchecked-allocation.rs <<'RS'
#![no_std]
#![feature(allocator_api)]
use core::{alloc::{AllocError, Layout}, ptr::NonNull};

pub unsafe fn unchecked<F: FnOnce(Layout) -> Result<NonNull<[u8]>, AllocError>>(
    f: F, layout: Layout,
) -> Result<NonNull<[u8]>, AllocError>
/*@ req thread_token(?t) &*& <F>.own(t, f) &*& <std::alloc::Layout>.own(t, layout); @*/
/*@ ens thread_token(t) &*& <std::result::Result<std::ptr::NonNull<[u8]>, std::alloc::AllocError>>.own(t, result) &*& match result {
        Result::Ok(p) => std::alloc::alloc_block_in(std::alloc::Global_alloc_id, p.as_ptr() as *u8, layout),
        Result::Err(e) => true
    }; @*/
/*@ on_unwind_ens thread_token(t); @*/
{
    /*@ close <std_tuple_1_<std::alloc::Layout>>.own(t, std_tuple_1_::<std::alloc::Layout> { 0: layout }); @*/
    //@ std::ops::ordinary_once::<std_tuple_1_<std::alloc::Layout>, std::result::Result<std::ptr::NonNull<[u8]>, std::alloc::AllocError>>();
    f(layout)
}
RS
negative_vf unchecked-allocation.rs 'No matching heap chunks: std::alloc::alloc_block_in'

mkdir original verified
cat >original/lib.rs <<'RS'
#![no_std]
use core::sync::atomic::AtomicUsize;
static A: AtomicUsize = AtomicUsize::new(1);
static B: AtomicUsize = AtomicUsize::new(1);
pub fn counter() -> &'static AtomicUsize { &A }
RS
sed 's/{ \&A }/{ \/\* same object \*\/ \&A }/' original/lib.rs > verified/lib.rs
"$bin/refinement-checker" --rustc-args '--edition 2024' original/lib.rs verified/lib.rs > native.log 2>&1
grep -Fx 'No refinement errors found' native.log
((++refinements))
sed 's/{ \&A }/{ \&B }/' original/lib.rs > verified/lib.rs
reject 'are not equal' "$bin/refinement-checker" --rustc-args '--edition 2024' original/lib.rs verified/lib.rs

cat > original/lib.rs <<'RS'
#![no_std]
pub unsafe fn field(p: *mut (usize, usize)) -> *const usize {
    unsafe { &raw mut (*p).0 }
}
RS
sed 's/{ \&raw/{ \/\* first field \*\/ \&raw/' original/lib.rs > verified/lib.rs
native=("$bin/refinement-checker" --rustc-args '--edition 2024' original/lib.rs verified/lib.rs)
"${native[@]}" > native.log 2>&1
grep -Fx 'No refinement errors found' native.log
((++refinements))
sed 's/).0/).1/' original/lib.rs > verified/lib.rs
reject 'Field indices do not match' "${native[@]}"
sed 's/raw mut/raw const/' original/lib.rs > verified/lib.rs
reject 'RawPtr: mutability does not match' "${native[@]}"

cat > original/lib.rs <<'RS'
#![no_std]
fn call<F: FnOnce() -> u32>(f: F) -> u32 { f() }
pub fn choose(n: u32) -> u32 {
    let first = move || n;
    let second = move || n;
    call(first)
}
RS
sed 's/let first/\/\* capture \*\/ let first/' original/lib.rs > verified/lib.rs
"${native[@]}" > native.log 2>&1
grep -Fx 'No refinement errors found' native.log
((++refinements))
sed 's/call(first)/call(second)/' original/lib.rs > verified/lib.rs
reject 'FnDef call [Type Closure choose::{closure#0}' "${native[@]}"
grep -Fq 'FnDef call [Type Closure choose::{closure#1}' negative.log

cat > original/lib.rs <<'RS'
#![no_std]
fn marker<T>() {}
fn use_item<F>(_: F) {}
pub fn check() { use_item(marker::<fn(u8) -> u32>) }
RS
sed 's/fn(u8) -> u32/fn(u16) -> u32/' original/lib.rs > verified/lib.rs
reject 'are not equal' "${native[@]}"
sed 's/fn(u8) -> u32/*const u8/' original/lib.rs > different.rs
cp different.rs original/lib.rs
sed 's/\*const u8/*mut u8/' original/lib.rs > verified/lib.rs
reject 'are not equal' "${native[@]}"

printf 'Controls passed: %d positive VeriFast, %d expected rejections, %d positive refinement\n' "$positives" "$negatives" "$refinements"
