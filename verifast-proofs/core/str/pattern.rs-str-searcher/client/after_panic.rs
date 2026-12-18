// A small client, not part of the library: it uses a searcher again after a step has panicked. `verify.sh` adds it as a module to a copy of
// `verified/`, because the refinement checker accepts no function there that `original/` does not have.
//
// The panic is modelled, not caught: VeriFast has no contract for `catch_unwind`. The precondition of `search_after_panic` is what
// `Searcher::next` says it leaves behind when it panics (its `on_unwind_ens`, where `s0` is the searcher before that call), and nothing
// more. From there every method of both traits can be called again, also if one of these calls panics in turn.

use crate::str::pattern::ReverseSearcher;

unsafe fn search_after_panic<'a, S: ReverseSearcher<'a>>(searcher: &mut S)
/*@
req exists::<S>(?s0) &*&
    thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *searcher |-> ?s1 &*& <S>.own(t, s1) &*&
    (<S>.hay)(s1) == (<S>.hay)(s0) &*& (<S>.may_panic)(s1) == (<S>.may_panic)(s0) &*& [_](<S>.may_panic)(s0)();
@*/
//@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& *searcher |-> ?s2 &*& <S>.own(t, s2) &*& (<S>.hay)(s2) == (<S>.hay)(s0);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *searcher |-> ?s2 &*& <S>.own(t, s2) &*& (<S>.hay)(s2) == (<S>.hay)(s0);
{
    //@ open exists(s0);
    let step = searcher.next();
    //@ leak <str::pattern::SearchStep>.own(t, _);
    let step_back = searcher.next_back();
    //@ leak <str::pattern::SearchStep>.own(t, _);
    let found = searcher.next_match();
    //@ leak <std::option::Option<(usize, usize)>>.own(t, _);
    let found_back = searcher.next_match_back();
    //@ leak <std::option::Option<(usize, usize)>>.own(t, _);
    let rejected = searcher.next_reject();
    //@ leak <std::option::Option<(usize, usize)>>.own(t, _);
    let rejected_back = searcher.next_reject_back();
    //@ leak <std::option::Option<(usize, usize)>>.own(t, _);
}
