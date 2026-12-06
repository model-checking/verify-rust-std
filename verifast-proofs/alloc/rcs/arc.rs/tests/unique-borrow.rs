// Two references can borrow the same counted handle.
use std::sync::{Arc, Barrier};
use std::thread;

fn main() {
    let handle = Arc::new(37usize);
    let barrier = Barrier::new(2);
    thread::scope(|scope| {
        scope.spawn(|| {
            let view: &usize = &handle;
            barrier.wait();
            barrier.wait();
            assert_eq!(*view, 37);
        });
        barrier.wait();
        let was_unique = Arc::is_unique(&handle);
        barrier.wait();
        assert!(was_unique);
    });

    let mut owner = handle;
    assert!(Arc::is_unique(&owner));
    let peer = owner.clone();
    assert!(Arc::get_mut(&mut owner).is_none());
    drop(peer);
    *Arc::get_mut(&mut owner).unwrap() = 41;
    let peer = Arc::clone(&owner);
    assert_eq!(thread::spawn(move || *peer).join().unwrap(), 41);
    assert_eq!(Arc::try_unwrap(owner), Ok(41));

    let user = Arc::<[u8]>::default();
    assert_eq!(Arc::strong_count(&user), 2);
    let weak = Arc::downgrade(&user);
    drop(user);
    let mut upgraded = thread::spawn(move || {
        let mut upgraded = weak.upgrade().unwrap();
        drop(weak);
        assert_eq!(Arc::strong_count(&upgraded), 2);
        assert!(Arc::get_mut(&mut upgraded).is_none());
        upgraded
    }).join().unwrap();
    assert!(Arc::get_mut(&mut upgraded).is_none());
}

#[cfg(check_exclusive_borrow)]
fn exclusive_while_shared(mut handle: Arc<usize>) {
    let view = &*handle;
    let _ = Arc::get_mut(&mut handle);
    std::hint::black_box(view);
}

// The proof gate also checks this write against the actual Arc module's private ownership predicates.
#[cfg(arc_heap_proof)]
unsafe fn check_heap_write_and_republish(p: *mut ArcInner<u8>)
/*@ req thread_token(?t) &*& exists::<*std::sync::atomic::AtomicUsize>(?sp) &*& exists::<*std::sync::atomic::AtomicUsize>(?wp) &*&
        unpublished_payload::<u8>(t, p as pointer, sp, wp)(); @*/
/*@ ens thread_token(t) &*& strong_handle::<u8>(p as pointer, t); @*/
/*@ on_unwind_ens false; @*/
{
    /*@ let k = begin_lifetime(); @*/
    /*@ let owner = unpublished_payload::<u8>(t, p as pointer, sp, wp); @*/
    /*@ let tail = (<u8>.full_borrow_content)(t, &(*p).data); @*/
    /*@ borrow(k, owner); @*/
    /*@ let in_ = sep(full_borrow_(k, owner), lifetime_token_(1, k)); @*/
    /*@ let out = sep(full_borrow_(k, tail), lifetime_token_(1, k)); @*/
    /*@ {
        produce_lem_ptr_chunk atomic_block(in_, out)() {
            open sep(full_borrow_(k, owner), lifetime_token_(1, k))();
            open full_borrow_(k, owner)();
            open lifetime_token_(1, k)();
            lend_unpublished_payload::<u8>(k, t, p, sp, wp);
            close full_borrow_(k, tail)();
            close lifetime_token_(1, k)();
            close sep(full_borrow_(k, tail), lifetime_token_(1, k))();
        } {
            close full_borrow_(k, owner)();
            close lifetime_token_(1, k)();
            close sep(full_borrow_(k, owner), lifetime_token_(1, k))();
            perform_atomically();
        }
    } @*/
    /*@ open sep(full_borrow_(k, tail), lifetime_token_(1, k))(); @*/
    /*@ open full_borrow_(k, tail)(); @*/
    /*@ open lifetime_token_(1, k)(); @*/
    /*@ open_full_borrow(1, k, tail); @*/
    /*@ open_full_borrow_content::<u8>(t, &(*p).data); @*/
    /*@ open u8_own(t, _); @*/
    /*@ points_to_limits(&(*p).data); @*/
    let place = unsafe { &raw mut (*p).data };
    unsafe { *place = 41; }
    /*@ assert *(&(*p).data) |-> 41; @*/
    /*@ close u8_own(t, 41); @*/
    /*@ close_full_borrow_content::<u8>(t, &(*p).data); @*/
    /*@ close_full_borrow(tail); @*/
    /*@ end_lifetime(k); @*/
    /*@ leak full_borrow(k, tail); @*/
    /*@ borrow_end(k, owner); @*/
    /*@ assert unpublished_payload::<u8>(t, p as pointer, sp, wp)(); @*/
    /*@ publish_unique_heap::<u8>(t, p, sp, wp); @*/
}
