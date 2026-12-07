
// Non-vacuity client proof for `default <Vec<T, A> as SpecExtendWith<T>>::spec_extend_with`
// (staged into `$STAGE/client/vec/spec_extend_with.rs` so VeriFast's `fn_specializer`
// resolves the trait-impl symbol in `mod spec_extend_with`). Starts from a real
// ordinary safe-Rust caller (`thread_token(currentThread)` + `<A>.own`, zero `assume`).
struct VerifastSpecExtendWithElem(u8);

/*@
pred <vec::spec_extend_with::VerifastSpecExtendWithElem>.own(t, v) = true;
@*/

impl Clone for VerifastSpecExtendWithElem {
    fn clone(&self) -> Self {
        VerifastSpecExtendWithElem(self.0)
    }
}

fn verifast_non_vacuity_client_spec_extend_with<A: Allocator>(
    alloc: A,
) -> Vec<VerifastSpecExtendWithElem, A>
//@ req thread_token(?t) &*& t == currentThread &*& <A>.own(t, alloc);
//@ ens thread_token(t) &*& <vec::Vec<vec::spec_extend_with::VerifastSpecExtendWithElem, A>>.own(t, result);
{
    //@ std::alloc::open_Allocator_own(alloc);
    let mut v: Vec<VerifastSpecExtendWithElem, A> = Vec::new_in(alloc);
    //@ close_points_to(&v);
    //@ assert vec::Vec(t, ?v0, ?alloc_id0, ?base0, ?cap0, 0);
    //@ close array_at_lft::<vec::spec_extend_with::VerifastSpecExtendWithElem>(alloc_id0.lft, base0, 0, []);
    //@ close foreach::<vec::spec_extend_with::VerifastSpecExtendWithElem>([], own::<vec::spec_extend_with::VerifastSpecExtendWithElem>(t));
    //@ close <vec::Vec<vec::spec_extend_with::VerifastSpecExtendWithElem, A>>.own(t, v0);
    let elem = VerifastSpecExtendWithElem(42);
    //@ close <vec::spec_extend_with::VerifastSpecExtendWithElem>.own(t, vec::spec_extend_with::VerifastSpecExtendWithElem { 0: 42 });
    v.spec_extend_with(3, elem);
    //@ open_points_to(&v);
    v
}
