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
