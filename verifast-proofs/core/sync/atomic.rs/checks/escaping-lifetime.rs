unsafe fn invalid_escaping_lifetime(ptr: *mut u8) -> &'static AtomicU8
//@ req [_]lifetime_token('static) &*& *ptr |-> ?value &*& ref_origin(ptr) == ptr &*& ptr as usize % intrinsics::atomic_align_of::<u8>() == 0;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ let k = begin_lifetime();
    //@ close Primitive_content::<u8>(ptr)();
    //@ borrow(k, Primitive_content::<u8>(ptr));
    //@ prepare_atomic_integer(ptr, k);
    unsafe { AtomicU8::from_ptr/*@::<'static>@*/(ptr) }
}
