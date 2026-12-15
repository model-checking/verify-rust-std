// Source-normalized specialization; explicitly consumes the caller's
// initialized array and proves conversion to the write-bytes input resource.
pub unsafe fn ch28_spec_fill_leaf<'a>(s: &'a mut [u8], value: u8)
//@ req thread_token(?t) &*& slice_ptr_valid::<u8>(s as *u8, s.len()) == true &*& (s as *u8)[..s.len()] |-> ?input;
//@ ens thread_token(t) &*& (s as *u8)[..s.len()] |-> repeat(nat_of_int(s.len()), value);
//@ on_unwind_ens false;
{
    let p = s as *mut [u8] as *mut u8;
    let n = s.len();
    //@ assert p == s as *u8;
    //@ assert n == s.len();
    //@ assert (p as usize) != 0;
    //@ assert std::mem::size_of::<u8>() == 1;
    //@ assert std::mem::align_of::<u8>() == 1;
    //@ assert (p as usize) % std::mem::align_of::<u8>() == 0;
    //@ assert n <= isize::MAX;
    /*@
    if n > 0 {
        assert pointer_within_limits(p) == true;
        assert pointer_within_limits(p + n) == true;
    }
    @*/
    //@ array_to_array_::<u8>(p);
    unsafe { core::ptr::write_bytes(p, value, n) };
}
