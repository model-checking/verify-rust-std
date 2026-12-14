
// Non-vacuity client proof for `impl<T: TrivialClone> <Vec<T, A> as SpecExtendWith<T>>::spec_extend_with`
// (staged into `$STAGE/client_trivial/vec/spec_extend_with.rs`). Starts from a real
// ordinary safe-Rust caller (`thread_token(currentThread)` + `<A>.own`, zero `assume`).
fn verifast_non_vacuity_client_trivial_spec_extend_with<A: Allocator>(alloc: A) -> Vec<u8, A>
//@ req thread_token(?t) &*& t == currentThread &*& <A>.own(t, alloc);
//@ ens thread_token(t) &*& <vec::Vec<u8, A>>.own(t, result);
{
    //@ std::alloc::open_Allocator_own(alloc);
    let mut v: Vec<u8, A> = Vec::new_in(alloc);
    //@ close_points_to(&v);
    //@ assert vec::Vec(t, ?v0, ?alloc_id0, ?base0, ?cap0, 0);
    //@ close array_at_lft::<u8>(alloc_id0.lft, base0, 0, []);
    //@ close foreach::<u8>([], own::<u8>(t));
    //@ close <vec::Vec<u8, A>>.own(t, v0);
    //@ close u8_own(t, 42);
    v.spec_extend_with(3, 42u8);
    //@ open_points_to(&v);
    v
}
