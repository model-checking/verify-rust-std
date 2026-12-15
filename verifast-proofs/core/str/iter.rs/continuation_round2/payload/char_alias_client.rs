// Exercise the constructive view with two simultaneous initialized Rust aliases
// and recover the actual native slot and the same admissible envelope afterward.
unsafe fn char_refined_two_aliases<'a>(s: &mut CharSearcher<'a>) -> &'a str
/*@
req thread_token(?t) &*& [?qa]lifetime_token('a) &*& *s |-> ?s0 &*&
    Char_refined_state::<'a>(t, s0, ?h, ?hb, ?front, ?back);
@*/
/*@
ens thread_token(t) &*& [qa]lifetime_token('a) &*& *s |-> ?s1 &*&
    Char_refined_state::<'a>(t, s1, h, hb, front, back) &*& result == h;
@*/
//@ on_unwind_ens false;
{
    //@ produce_type_interp::<CharSearcher<'a>>();
    //@ let k = begin_lifetime();
    //@ close Char_refined_slot::<'a>(t, s, h, hb, front, back)();
    //@ borrow(k, Char_refined_slot::<'a>(t, s, h, hb, front, back));
    //@ Char_refined_share_runtime::<'a>(k, t, s, h, hb, front, back);
    let result;
    {
        //@ let_lft 'k = k;
        //@ let r1 = precreate_ref(s);
        //@ Char_refined_init_ref_runtime::<'a>(k, t, r1, h, hb);
        //@ let f1 = open_frac_borrow(k, ref_initialized_(r1), 1/4);
        //@ open [f1]ref_initialized_::<CharSearcher<'a>>(r1)();
        let first = &*s;
        //@ close [f1]ref_initialized_::<CharSearcher<'a>>(r1)();
        //@ close_frac_borrow(f1, ref_initialized_(r1));
        //@ let r2 = precreate_ref(s);
        //@ Char_refined_init_ref_runtime::<'a>(k, t, r2, h, hb);
        //@ let f2 = open_frac_borrow(k, ref_initialized_(r2), 1/4);
        //@ open [f2]ref_initialized_::<CharSearcher<'a>>(r2)();
        let second = &*s;
        //@ close [f2]ref_initialized_::<CharSearcher<'a>>(r2)();
        //@ close_frac_borrow(f2, ref_initialized_(r2));
        result = unsafe { char_refined_haystack/*@::<'a, 'k>@*/(first) };
        let _right = unsafe { char_refined_haystack/*@::<'a, 'k>@*/(second) };
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, Char_refined_slot::<'a>(t, s, h, hb, front, back));
    //@ open Char_refined_slot::<'a>(t, s, h, hb, front, back)();
    //@ leak type_interp::<CharSearcher<'a>>();
    result
}
