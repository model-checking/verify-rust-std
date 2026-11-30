use crate::atomic::{Atomic, AtomicPrimitive};
#[stable(feature = "atomic_from_ptr", since = "1.75.0")]
#[rustc_const_stable(feature = "const_atomic_from_ptr", since = "1.84.0")]
pub(crate) const unsafe fn atomic_from_ptr__VeriFast_wrapper<'a, T: AtomicPrimitive>(ptr: *mut T) -> &'a Atomic<T>
//@ req [?q]lifetime_token('a) &*& [_]frac_borrow('a, <T>.atomic_content(ptr)) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_](<atomic::Atomic<T>>.share('a, currentThread, result)) &*& ref_origin(result) == ptr as *atomic::Atomic<T> &*& [_]frac_borrow('a, ref_initialized_(result));
//@ on_unwind_ens false;
{
    unsafe {
        //@ let t = currentThread;
        //@ close atomic::Atomic_share::<T>('a, t, ptr as *atomic::Atomic<T>);
        //@ leak atomic::Atomic_share::<T>('a, t, ptr as *atomic::Atomic<T>);
        //@ produce_type_interp::<atomic::Atomic<T>>();
        //@ let p = precreate_ref(ptr as *atomic::Atomic<T>);
        //@ init_ref_share('a, t, p);
        //@ leak type_interp::<atomic::Atomic<T>>();
        //@ open_frac_borrow('a, ref_initialized_(p), q);
        //@ open [?f]ref_initialized_::<atomic::Atomic<T>>(p)();
        let r = &*ptr.cast();
        //@ close [f]ref_initialized_::<atomic::Atomic<T>>(p)();
        //@ close_frac_borrow(f, ref_initialized_(p));
        r
    }
}
