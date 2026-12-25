
// Non-vacuity client proof for `impl<T: TrivialClone> <Vec<T, A> as SpecExtendWith<T>>::spec_extend_with`
// plus `Vec::{truncate, clear, drop}` (staged into `$STAGE/client_trivial/vec/spec_extend_with.rs`).
// Starts from a real ordinary safe-Rust caller (`thread_token(currentThread)` + `<A>.own`, zero `assume`).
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

fn verifast_non_vacuity_client_trivial_drop<A: Allocator>(alloc: A)
//@ req thread_token(?t) &*& t == currentThread &*& <A>.own(t, alloc);
//@ ens thread_token(t);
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

    //@ assert <vec::Vec<u8, A>>.own(t, ?v_tr);
    //@ open <vec::Vec<u8, A>>.own(t, v_tr);
    //@ assert vec::Vec(t, v_tr, ?alloc_id_tr, ?base_tr, ?cap_tr, ?len_tr);
    //@ if 1 < len_tr { array_at_lft_split(base_tr, 1); assert foreach(?vs_tr, _); foreach_split(vs_tr, own(t), 1); }
    v.truncate(1);
    //@ if 1 < len_tr { array_at_lft__join(base_tr + 1); }

    v.clear();
    //@ array_at_lft__join(base_tr);
    //@ assert vec::Vec(t, ?v_cl, alloc_id_tr, base_tr, cap_tr, 0);
    //@ close array_at_lft::<u8>(alloc_id_tr.lft, base_tr, 0, []);
    //@ close foreach::<u8>([], own::<u8>(t));
    //@ close <vec::Vec<u8, A>>.own(t, v_cl);

    //@ close u8_own(t, 7);
    v.spec_extend_with(2, 7u8);
    //@ open_points_to(&v);
    core::mem::drop(v);
}
