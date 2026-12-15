/*@
lem fill_model_lift_valid_suffix(p: *u8,n: usize,start: usize)
    req slice_ptr_valid::<u8>(p,n) == true &*& 0 <= n &*& 0 <= start &*& start <= n &*& pointer_within_limits(p) == true &*& pointer_within_limits(p+n) == true;
    ens slice_ptr_valid::<u8>(p+start,n-start) == true;
{
    assert std::mem::size_of::<u8>() == 1;
    assert std::mem::align_of::<u8>() == 1;
    assert 0 <= p as usize;
    assert 0 < p as usize;
    assert (p+start) as usize == p as usize+start;
    assert (p+start) as usize != 0;
    div_rem_nonneg((p+start) as usize,1);
    assert (p+start) as usize % 1 == 0;
    assert n-start <= isize::MAX;
    assert pointer_within_limits(p+start) == true;
    assert pointer_within_limits(p+start+(n-start)) == true;
}
@*/

// For every valid slice, including length zero, consume the stronger contract
// through the actual standard-library method dispatch (no alternate body call).
pub unsafe fn ch28_fill_full_client<'a>(s: &'a mut [u8], value: u8)
//@ req thread_token(?t) &*& slice_ptr_valid::<u8>(s as *u8,s.len()) == true &*& (s as *u8)[..s.len()] |-> ?before;
//@ ens thread_token(t) &*& (s as *u8)[..s.len()] |-> repeat(nat_of_int(s.len()),value);
//@ on_unwind_ens false;
{
    s.fill(value);
}

// A round_up shaped caller. The positive parent includes the one-past suffix
// start=s.len(), whose empty slice still delegates to the same std method.
pub unsafe fn ch28_fill_suffix_client<'a>(s: &'a mut [u8], start: usize, value: u8)
//@ req thread_token(?t) &*& slice_ptr_valid::<u8>(s as *u8,s.len()) == true &*& (s as *u8)[..s.len()] |-> ?before &*& 0 < s.len() &*& 0 <= start &*& start <= s.len();
//@ ens thread_token(t) &*& (s as *u8)[..s.len()] |-> append(take(start,before),repeat(nat_of_int(s.len()-start),value));
//@ on_unwind_ens thread_token(t) &*& (s as *u8)[..s.len()] |-> before;
{
    let tail = &mut s[start..];
    //@ array_split(s as *u8,start);
    //@ fill_model_lift_valid_suffix(s as *u8,s.len(),start);
    tail.fill(value);
    //@ array_join(s as *u8);
}
