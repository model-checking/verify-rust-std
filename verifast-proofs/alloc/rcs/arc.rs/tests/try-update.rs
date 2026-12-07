#![no_std]
use core::sync::atomic::{AtomicUsize, Ordering};

trait Retry {
    unsafe fn checked_loop<'a, F: FnMut(usize) -> Option<usize>>(
        &'a self, set_order: Ordering, fetch_order: Ordering, f: F,
    ) -> Result<usize, usize>;
}

/*@
lem owned_callback<F>(t: thread_id_t, f: F)
    req <F>.own(t, f) &*& typeid(<F as std::ops::FnOnce<std_tuple_1_<usize>>>::Output) == typeid(std::option::Option<usize>);
    ens std::sync::atomic::update_callback(t, f);
{
    close exists::<bool>(false);
    close std::sync::atomic::update_callback(t, f);
}

lem arm_proposal<F>(t: thread_id_t, a: *std::sync::atomic::AtomicUsize, guard: pred(), reserve: list<std::sync::atomic::ticket>,
                    gain: fix(usize, usize, list<std::sync::atomic::ticket>),
                    claim: fix(usize, usize, usize, list<pred()>, std::sync::atomic::reply, bool), old: usize, next: usize)
    req [_]std::sync::atomic::retry_session::<F>(t, a, guard, reserve, gain, claim) &*& std::sync::atomic::tickets(reserve) &*&
        std::sync::atomic::proposed::<F>(old, std::option::Option::Some(next)) == true;
    ens std::sync::atomic::weak_before(t, a, old, next, std::sync::atomic::CasAcquire(old, next, true), (std::sync::atomic::retry_tickets)(reserve, gain, next), (claim)(old, next));
{
    open [_]std::sync::atomic::retry_session::<F>(t, a, guard, reserve, gain, claim);
    close exists::<bool>(true);
    close std::sync::atomic::weak_before(t, a, old, next, std::sync::atomic::CasAcquire(old, next, true), (std::sync::atomic::retry_tickets)(reserve, gain, next), (claim)(old, next));
}

lem fold_retry_result<F>(t: thread_id_t, a: *std::sync::atomic::AtomicUsize, r: std::result::Result<usize, usize>,
                         reserve: list<std::sync::atomic::ticket>, gain: fix(usize, usize, list<std::sync::atomic::ticket>),
                         claim: fix(usize, usize, usize, list<pred()>, std::sync::atomic::reply, bool))
    req if std::result::update_succeeded(r) {
            exists::<usize>(?next) &*&
            std::sync::atomic::after(t, a, std::sync::atomic::CasAcquire(std::result::update_observed(r), next, true), ?reply,
                (std::sync::atomic::retry_tickets)(reserve, gain, next), (claim)(std::result::update_observed(r), next)) &*&
            std::sync::atomic::cas_return(r, reply) &*&
            std::sync::atomic::proposed::<F>(std::result::update_observed(r), std::option::Option::Some(next)) == true
        } else { std::sync::atomic::tickets(reserve) &*& std::sync::atomic::proposed::<F>(std::result::update_observed(r), std::option::Option::None) == true };
    ens std::sync::atomic::retry_returned::<F>(t, a, r, reserve, gain, claim);
{
    close std::sync::atomic::retry_returned::<F>(t, a, r, reserve, gain, claim);
}
@*/

impl Retry for AtomicUsize {
    unsafe fn checked_loop<'a, F: FnMut(usize) -> Option<usize>>(
        &'a self, set_order: Ordering, fetch_order: Ordering, mut f: F,
    ) -> Result<usize, usize>
    /*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(self)) &*&
            std::sync::atomic::update_callback(t, f) &*& set_order == std::sync::atomic::Ordering::Acquire &*& fetch_order == std::sync::atomic::Ordering::Relaxed &*&
            [_]std::sync::atomic::retry_session::<F>(t, self, ?guard, ?reserve, ?gain, ?claim) &*&
            std::sync::atomic::before(t, self, std::sync::atomic::Observe, (std::sync::atomic::keep_reserve)(reserve), std::sync::atomic::observation); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& exists::<option<pair<usize, usize>>>(?attempt) &*& if std::result::update_succeeded(result) {
                exists::<usize>(?proposal) &*&
                attempt == some(pair(std::result::update_observed(result), proposal)) &*&
                std::sync::atomic::after(t, self, std::sync::atomic::CasAcquire(std::result::update_observed(result), proposal, true), ?reply,
                    (std::sync::atomic::retry_tickets)(reserve, gain, proposal), (claim)(std::result::update_observed(result), proposal)) &*&
                std::sync::atomic::cas_return(result, reply) &*&
                std::sync::atomic::proposed::<F>(std::result::update_observed(result), std::option::Option::Some(proposal)) == true
            } else { attempt == none &*& std::sync::atomic::tickets(reserve) &*& std::sync::atomic::proposed::<F>(std::result::update_observed(result), std::option::Option::None) == true }; @*/
    /*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& exists::<option<pair<usize, usize>>>(?attempt) &*&
            match attempt {
                none => std::sync::atomic::tickets(reserve),
                some(proposal) => exists::<usize>(snd(proposal)) &*&
                    std::sync::atomic::after(t, self, std::sync::atomic::CasAcquire(fst(proposal), snd(proposal), true), ?r,
                        (std::sync::atomic::retry_tickets)(reserve, gain, snd(proposal)), (claim)(fst(proposal), snd(proposal))) &*&
                    std::sync::atomic::cas_return(std::result::Result::Ok(fst(proposal)), r)
            }; @*/
    {
                /*@ std::ptr::arc_ordinary_drop(); @*/
                /*@ open std::sync::atomic::update_callback(t, f); @*/
                /*@ open exists::<bool>(?named); @*/
                /*@ if named { std::sync::atomic::named_increment_own::<F>(f, t); } @*/
                let mut prev = self.load(fetch_order);
                /*@ open std::sync::atomic::after(_, _, _, _, _, _); @*/
                /*@ open exists::<usize>(_); @*/
                /*@ open exists::<list<pred()>>(_); @*/
                /*@ close usize_own(t, prev); @*/
                /*@ close <std_tuple_1_<usize>>.own(t, std_tuple_1_::<usize> { 0: prev }); @*/
                /*@ assert std_tuple_1__0_::<usize>(?argument_slot, _); @*/
                /*@ close exists::<option<pair<usize, usize>>>(none); @*/
                while let Some(next) = f(prev) {
                    /*@ leak < <F as std::ops::FnOnce<std_tuple_1_<usize>>>::Output>.own(t, _); @*/
                    /*@ arm_proposal::<F>(t, self, guard, reserve, gain, claim, prev, next); @*/
                    /*@ close exists::<usize>(next); @*/
                    /*@ open exists::<option<pair<usize, usize>>>(none); @*/
                    /*@ close exists::<option<pair<usize, usize>>>(some(pair(prev, next))); @*/
                    match self.compare_exchange_weak(prev, next, set_order, fetch_order) {
                        x @ Ok(_) => return x,
                        Err(next_prev) => prev = next_prev
                    }
                    /*@ open exists::<usize>(_); @*/
                    /*@ open exists::<option<pair<usize, usize>>>(_); @*/
                    /*@ close exists::<option<pair<usize, usize>>>(none); @*/
                    /*@ open std::sync::atomic::cas_return(_, ?r); @*/
                    /*@ open std::sync::atomic::after(_, _, _, r, _, _); @*/
                    /*@ open exists::<usize>(_); @*/
                    /*@ open exists::<list<pred()>>(_); @*/
                    /*@ close usize_own(t, prev); @*/
                    /*@ close <std_tuple_1_<usize>>.own(t, std_tuple_1_::<usize> { 0: prev }); @*/
                    /*@ inv [_]std::ptr::arc_drop_mode(true) &*& thread_token(t) &*& [q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(self)) &*&
                            [_]std::sync::atomic::retry_session::<F>(t, self, guard, reserve, gain, claim) &*&
                            std::sync::atomic::tickets(reserve) &*& exists::<option<pair<usize, usize>>>(none) &*& lifetime_token(func_lft) &*& std_tuple_1__0::<usize>(argument_slot, _) &*&
                            <std_tuple_1_<usize>>.own(t, std_tuple_1_::<usize> { 0: prev }) &*&
                            f |-> ?fv &*& <F>.own(t, fv) &*& set_order == std::sync::atomic::Ordering::Acquire &*&
                            fetch_order == std::sync::atomic::Ordering::Relaxed; @*/
                }
                /*@ leak < <F as std::ops::FnOnce<std_tuple_1_<usize>>>::Output>.own(t, _); @*/
                Err(prev)
    }
}
