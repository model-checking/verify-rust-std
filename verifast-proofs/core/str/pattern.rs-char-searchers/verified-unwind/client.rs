// A client that goes on with a searcher after a panic in user code (README.md, "Panics").
//
// VeriFast has no spec for `catch_unwind`, so the catch is modelled by contracts: `first` is the search that panics, and
// the precondition of `again` and of `drop_it` is, word for word, what `first` promises when it unwinds (`s1` is the
// searcher as the panic left it). Nothing else is known about the searcher, so this is what any catching caller can do.

use crate::str::pattern::{SearchStep, Searcher};

pub unsafe fn first<'a, S: Searcher<'a>>(s: &mut S) -> SearchStep
//@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *s |-> ?s0 &*& <S>.own(t, s0);
/*@
ens thread_token(t) &*& [qa]lifetime_token('a) &*& *s |-> ?s1 &*& <S>.own(t, s1) &*& <str::pattern::SearchStep>.own(t, result) &*&
    (<S>.hay)(s1) == (<S>.hay)(s0);
@*/
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *s |-> ?s1 &*& <S>.own(t, s1) &*& (<S>.hay)(s1) == (<S>.hay)(s0);
{
    s.next()
}

// The searcher can be searched again, with the same guarantees about what it returns.
pub unsafe fn again<'a, S: Searcher<'a>>(s: &mut S) -> SearchStep
//@ req thread_token(?t) &*& t == currentThread &*& [?qa]lifetime_token('a) &*& *s |-> ?s1 &*& <S>.own(t, s1);
/*@
ens thread_token(t) &*& [qa]lifetime_token('a) &*& *s |-> ?s2 &*& <S>.own(t, s2) &*& <str::pattern::SearchStep>.own(t, result) &*&
    (<S>.hay)(s2) == (<S>.hay)(s1) &*& [_](<S>.hay)(s1)(?hb) &*& str::pattern::step_ok(result, hb) == true;
@*/
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a) &*& *s |-> ?s2 &*& <S>.own(t, s2) &*& (<S>.hay)(s2) == (<S>.hay)(s1);
{
    s.next()
}

// Or it can be dropped.
pub unsafe fn drop_it<'a, S: Searcher<'a>>(s: *mut S)
//@ req thread_token(?t) &*& t == currentThread &*& *s |-> ?s1 &*& <S>.own(t, s1);
//@ ens thread_token(t) &*& *s |-> _;
//@ on_unwind_ens thread_token(t) &*& *s |-> _;
{
    core::ptr::drop_in_place(s);
}
