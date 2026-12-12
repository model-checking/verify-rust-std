// Extra proof clients for the unchanged native CH22 implementations.
use super::{pattern, iter, split, rsplit, matches, rmatches, match_indices, rmatch_indices};

fn iterator_take_step<I: Iterator>(mut it: I) -> (I, Option<I::Item>)
//@ req thread_token(?t) &*& <I>.own(t, it);
//@ ens thread_token(t) &*& <(I, std::option::Option< <I as std::iter::Iterator>::Item>)>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    //@ close_points_to(&it);
    let first = it.next();
    //@ open_points_to(&it);
    let result = (it, first);
    //@ close_tuple_2_own::<I, std::option::Option< <I as std::iter::Iterator>::Item>>(t, result);
    result
}

// The count is symbolic, with checked arithmetic; normal and exceptional drops
// must preserve ownership. This tests composition, not functional match semantics.
fn iterator_advance_owned<'a, I: Iterator<Item = &'a str>>(mut it: I, mut count: usize) -> I
//@ req thread_token(?t) &*& <I>.own(t, it);
//@ ens thread_token(t) &*& <I>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    //@ close_points_to(&it);
    loop {
        //@ inv thread_token(t) &*& lifetime_token(func_lft) &*& it |-> ?current &*& <I>.own(t, current);
        if count == 0 { break; }
        let step = it.next();
        //@ leak <std::option::Option<&'a str>>.own(t, step);
        count -= 1;
    }
    //@ open_points_to(&it);
    it
}

fn indices_advance_owned<'a, I: Iterator<Item = (usize, &'a str)>>(mut it: I, mut count: usize) -> I
//@ req thread_token(?t) &*& <I>.own(t, it);
//@ ens thread_token(t) &*& <I>.own(t, result);
//@ on_unwind_ens thread_token(t);
{
    //@ close_points_to(&it);
    loop {
        //@ inv thread_token(t) &*& lifetime_token(func_lft) &*& it |-> ?current &*& <I>.own(t, current);
        if count == 0 { break; }
        let step = it.next();
        //@ leak <std::option::Option<(usize, &'a str)>>.own(t, step);
        count -= 1;
    }
    //@ open_points_to(&it);
    it
}

fn constructed_split_steps<'a, P: pattern::Pattern>(haystack: &'a str, pat: P, count: usize) -> (iter::Split<'a, P>, Option<&'a str>)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, haystack);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <(str::iter::Split<'a, P>, std::option::Option<&'a str>)>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let it = split/*@::<P, 'a>@*/(haystack, pat);
    //@ close <str::iter::Split<'a, P>>.own(t, it);
    let it = iterator_advance_owned(it, count);
    iterator_take_step(it)
} //~allow_dead_code

fn constructed_rsplit_steps<'a, P: pattern::Pattern>(haystack: &'a str, pat: P, count: usize) -> (iter::RSplit<'a, P>, Option<&'a str>)
where for<'b> P::Searcher<'b>: pattern::ReverseSearcher<'b>,
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, haystack);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <(str::iter::RSplit<'a, P>, std::option::Option<&'a str>)>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let it = rsplit/*@::<P, 'a>@*/(haystack, pat);
    let it = iterator_advance_owned(it, count);
    iterator_take_step(it)
}

fn constructed_matches_steps<'a, P: pattern::Pattern>(haystack: &'a str, pat: P, count: usize) -> (iter::Matches<'a, P>, Option<&'a str>)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, haystack);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <(str::iter::Matches<'a, P>, std::option::Option<&'a str>)>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let it = matches/*@::<P, 'a>@*/(haystack, pat);
    //@ close <str::iter::Matches<'a, P>>.own(t, it);
    let it = iterator_advance_owned(it, count);
    iterator_take_step(it)
} //~allow_dead_code

fn constructed_rmatches_steps<'a, P: pattern::Pattern>(haystack: &'a str, pat: P, count: usize) -> (iter::RMatches<'a, P>, Option<&'a str>)
where for<'b> P::Searcher<'b>: pattern::ReverseSearcher<'b>,
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, haystack);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <(str::iter::RMatches<'a, P>, std::option::Option<&'a str>)>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let it = rmatches/*@::<P, 'a>@*/(haystack, pat);
    let it = iterator_advance_owned(it, count);
    iterator_take_step(it)
}

fn constructed_match_indices_steps<'a, P: pattern::Pattern>(haystack: &'a str, pat: P, count: usize) -> (iter::MatchIndices<'a, P>, Option<(usize, &'a str)>)
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, haystack);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <(str::iter::MatchIndices<'a, P>, std::option::Option<(usize, &'a str)>)>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let it = match_indices/*@::<P, 'a>@*/(haystack, pat);
    //@ close <str::iter::MatchIndices<'a, P>>.own(t, it);
    let it = indices_advance_owned(it, count);
    iterator_take_step(it)
} //~allow_dead_code

fn constructed_rmatch_indices_steps<'a, P: pattern::Pattern>(haystack: &'a str, pat: P, count: usize) -> (iter::RMatchIndices<'a, P>, Option<(usize, &'a str)>)
where for<'b> P::Searcher<'b>: pattern::ReverseSearcher<'b>,
//@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <P>.own(t, pat) &*& [_]str_share('a, t, haystack);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <(str::iter::RMatchIndices<'a, P>, std::option::Option<(usize, &'a str)>)>.own(t, result);
//@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a);
{
    let it = rmatch_indices/*@::<P, 'a>@*/(haystack, pat);
    let it = indices_advance_owned(it, count);
    iterator_take_step(it)
}

