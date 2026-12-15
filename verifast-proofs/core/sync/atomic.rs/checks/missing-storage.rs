unsafe fn invalid_missing_storage(ptr: *mut u8)
//@ req ref_origin(ptr) == ptr;
//@ ens true;
//@ on_unwind_ens false;
{
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'a = k;
        let _ = unsafe { AtomicU8::from_ptr/*@::<'a>@*/(ptr) };
    }
}
