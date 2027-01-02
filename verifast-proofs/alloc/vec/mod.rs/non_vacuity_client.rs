// Non-Vacuity Client Proof (ordinary safe-Rust caller starting from `Vec::new_in(alloc)`).
//
// Proves that EVERY VeriFast-verified Challenge 23 target in the unified `alloc::vec`
// crate has a satisfiable precondition reachable from a real ordinary Rust caller
// holding only `thread_token(currentThread)` and an owned `Allocator` (zero custom
// predicates, zero `assume` statements):
//   1. `<Vec<T, A> as SpecExtendWith<T>>::spec_extend_with` (default `T: Clone` impl)
//   2. `Vec::extend_desugared`
//   3. `Vec::retain_mut`
//   4. `Vec::dedup_by`
//   5. `Vec::dedup_tail`
//   6. `Vec::truncate`
//   7. `Vec::clear`
//   8. `<Vec<T, A> as Drop>::drop` (via `core::mem::drop(v)`)
//
// Staged into `$STAGE/client/vec/non_vacuity_client.rs` by `verify.sh` (outside
// `$STAGE/verified/` so `refinement-checker` compares `verified/` byte-for-byte
// against upstream `library/alloc/src/vec/`). Tested by vacuity mutants in
// `../mod.rs-negative/verify.sh` redefining `Vec`, `<Vec>.own`, `RawVec`, or each
// target's precondition as `false`, which MUST make verification of this client fail.

use crate::alloc::Allocator;
use super::Vec;

struct VerifastClientElem(u8);

/*@
pred <vec::non_vacuity_client::VerifastClientElem>.own(t, v) = true;
@*/

impl Clone for VerifastClientElem {
    fn clone(&self) -> Self {
        VerifastClientElem(self.0)
    }
}

struct VerifastClientIter {
    remaining: usize,
}

/*@
pred <vec::non_vacuity_client::VerifastClientIter>.own(t, v) = true;
@*/

impl Iterator for VerifastClientIter {
    type Item = VerifastClientElem;

    fn next(&mut self) -> Option<VerifastClientElem> {
        if self.remaining == 0 {
            None
        } else {
            self.remaining -= 1;
            Some(VerifastClientElem(1))
        }
    }
}

struct VerifastClientKeepPred;

/*@
pred <vec::non_vacuity_client::VerifastClientKeepPred>.own(t, v) = true;
@*/

impl FnOnce<(&mut VerifastClientElem,)> for VerifastClientKeepPred {
    type Output = bool;

    extern "rust-call" fn call_once(self, args: (&mut VerifastClientElem,)) -> bool {
        args.0.0 > 0
    }
}

impl FnMut<(&mut VerifastClientElem,)> for VerifastClientKeepPred {
    extern "rust-call" fn call_mut(&mut self, args: (&mut VerifastClientElem,)) -> bool {
        args.0.0 > 0
    }
}

struct VerifastClientSamePred;

/*@
pred <vec::non_vacuity_client::VerifastClientSamePred>.own(t, v) = true;
@*/

impl FnOnce<(&mut VerifastClientElem, &mut VerifastClientElem)> for VerifastClientSamePred {
    type Output = bool;

    extern "rust-call" fn call_once(
        self,
        args: (&mut VerifastClientElem, &mut VerifastClientElem),
    ) -> bool {
        args.0.0 == args.1.0
    }
}

impl FnMut<(&mut VerifastClientElem, &mut VerifastClientElem)> for VerifastClientSamePred {
    extern "rust-call" fn call_mut(
        &mut self,
        args: (&mut VerifastClientElem, &mut VerifastClientElem),
    ) -> bool {
        args.0.0 == args.1.0
    }
}

pub(super) fn verifast_non_vacuity_client<A: Allocator>(alloc: A) -> Vec<VerifastClientElem, A>
//@ req thread_token(?t) &*& t == currentThread &*& <A>.own(t, alloc);
//@ ens thread_token(t) &*& <vec::Vec<vec::non_vacuity_client::VerifastClientElem, A>>.own(t, result);
{
    //@ std::alloc::open_Allocator_own(alloc);
    let mut v: Vec<VerifastClientElem, A> = Vec::new_in(alloc);
    //@ close_points_to(&v);
    //@ assert vec::Vec(t, ?v0, ?alloc_id0, ?base0, ?cap0, 0);
    //@ close array_at_lft::<vec::non_vacuity_client::VerifastClientElem>(alloc_id0.lft, base0, 0, []);
    //@ close foreach::<vec::non_vacuity_client::VerifastClientElem>([], own::<vec::non_vacuity_client::VerifastClientElem>(t));
    //@ close <vec::Vec<vec::non_vacuity_client::VerifastClientElem, A>>.own(t, v0);

    // 1. `Vec::extend_desugared` with a real concrete `Iterator`.
    //    (Default `T: Clone` `SpecExtendWith::spec_extend_with` is exercised by
    //    `verifast_non_vacuity_client_spec_extend_with` in `non_vacuity_client_spec_extend_with.rs`.)
    let iter = VerifastClientIter { remaining: 2 };
    //@ close <vec::non_vacuity_client::VerifastClientIter>.own(t, vec::non_vacuity_client::VerifastClientIter { remaining: 2 });
    v.extend_desugared(iter);

    // 3. `Vec::retain_mut` with a real concrete `FnMut(&mut T) -> bool`.
    //@ assert <vec::Vec<vec::non_vacuity_client::VerifastClientElem, A>>.own(t, ?v_ret);
    //@ open <vec::Vec<vec::non_vacuity_client::VerifastClientElem, A>>.own(t, v_ret);
    let keep = VerifastClientKeepPred;
    //@ close <vec::non_vacuity_client::VerifastClientKeepPred>.own(t, vec::non_vacuity_client::VerifastClientKeepPred {});
    v.retain_mut(keep);

    // 4. `Vec::dedup_by` with a real concrete `FnMut(&mut T, &mut T) -> bool`.
    let same1 = VerifastClientSamePred;
    //@ close <vec::non_vacuity_client::VerifastClientSamePred>.own(t, vec::non_vacuity_client::VerifastClientSamePred {});
    v.dedup_by(same1);

    // 5. `Vec::dedup_tail` directly when `v.len() >= 2` (establishes `1 <= 1 < len0`).
    //@ assert vec::Vec(t, ?v_dt, ?alloc_id_dt, ?base_dt, ?cap_dt, ?len_dt);
    //@ let k_len = begin_lifetime();
    //@ vec::share_Vec(k_len, &v);
    //@ let v_ref = precreate_ref(&v);
    //@ vec::init_ref_Vec_(v_ref);
    //@ open_frac_borrow(k_len, ref_initialized_(v_ref), 1/4);
    //@ open [?f1]ref_initialized_::<vec::Vec<vec::non_vacuity_client::VerifastClientElem, A>>(v_ref)();
    //@ vec::Vec_share__inv();
    //@ open vec::Vec_share_(k_len, t, v_ref, alloc_id_dt, base_dt, cap_dt, len_dt);
    //@ open_frac_borrow(k_len, vec::Vec_frac_borrow_content(v_ref, len_dt), 1/8);
    //@ open [?flen]vec::Vec_frac_borrow_content::<vec::non_vacuity_client::VerifastClientElem, A>(v_ref, len_dt)();
    let cur_len = v.len();
    //@ close [flen]vec::Vec_frac_borrow_content::<vec::non_vacuity_client::VerifastClientElem, A>(v_ref, len_dt)();
    //@ close_frac_borrow(flen, vec::Vec_frac_borrow_content(v_ref, len_dt));
    //@ close [f1]ref_initialized_::<vec::Vec<vec::non_vacuity_client::VerifastClientElem, A>>(v_ref)();
    //@ close_frac_borrow(f1, ref_initialized_(v_ref));
    //@ end_lifetime(k_len);
    //@ vec::end_share_Vec(&v);
    if cur_len >= 2 {
        let same2 = VerifastClientSamePred;
        //@ close <vec::non_vacuity_client::VerifastClientSamePred>.own(t, vec::non_vacuity_client::VerifastClientSamePred {});
        unsafe { v.dedup_tail(same2, 1) };
    }
    //@ assert vec::Vec(t, ?v_end, ?alloc_id_e, ?base_e, ?cap_e, ?len_e);
    //@ close <vec::Vec<vec::non_vacuity_client::VerifastClientElem, A>>.own(t, v_end);
    //@ open_points_to(&v);
    v
}

pub(super) fn verifast_non_vacuity_client_drop<A: Allocator>(alloc: A)
//@ req thread_token(?t) &*& t == currentThread &*& <A>.own(t, alloc);
//@ ens thread_token(t);
{
    //@ std::alloc::open_Allocator_own(alloc);
    let mut v: Vec<VerifastClientElem, A> = Vec::new_in(alloc);
    //@ close_points_to(&v);
    //@ assert vec::Vec(t, ?v0, ?alloc_id0, ?base0, ?cap0, 0);
    //@ close array_at_lft::<vec::non_vacuity_client::VerifastClientElem>(alloc_id0.lft, base0, 0, []);
    //@ close foreach::<vec::non_vacuity_client::VerifastClientElem>([], own::<vec::non_vacuity_client::VerifastClientElem>(t));
    //@ close <vec::Vec<vec::non_vacuity_client::VerifastClientElem, A>>.own(t, v0);

    let iter = VerifastClientIter { remaining: 2 };
    //@ close <vec::non_vacuity_client::VerifastClientIter>.own(t, vec::non_vacuity_client::VerifastClientIter { remaining: 2 });
    v.extend_desugared(iter);

    // 6. `Vec::truncate` (exercises both `len < length` drop path and `len >= length` no-op path).
    //@ assert <vec::Vec<vec::non_vacuity_client::VerifastClientElem, A>>.own(t, ?v_tr);
    //@ open <vec::Vec<vec::non_vacuity_client::VerifastClientElem, A>>.own(t, v_tr);
    //@ assert vec::Vec(t, v_tr, ?alloc_id_tr, ?base_tr, ?cap_tr, ?len_tr);
    //@ if 1 < len_tr { array_at_lft_split(base_tr, 1); assert foreach(?vs_tr, _); foreach_split(vs_tr, own(t), 1); }
    v.truncate(1);
    //@ if 1 < len_tr { array_at_lft__join(base_tr + 1); }

    // 7. `Vec::clear`.
    v.clear();
    //@ array_at_lft__join(base_tr);
    //@ assert vec::Vec(t, ?v_cl, alloc_id_tr, base_tr, cap_tr, 0);
    //@ close array_at_lft::<vec::non_vacuity_client::VerifastClientElem>(alloc_id_tr.lft, base_tr, 0, []);
    //@ close foreach::<vec::non_vacuity_client::VerifastClientElem>([], own::<vec::non_vacuity_client::VerifastClientElem>(t));
    //@ close <vec::Vec<vec::non_vacuity_client::VerifastClientElem, A>>.own(t, v_cl);

    // 8. Re-populate and drop `v` (`<Vec<T, A> as Drop>::drop` + `<RawVec<T, A> as Drop>::drop`).
    let iter2 = VerifastClientIter { remaining: 2 };
    //@ close <vec::non_vacuity_client::VerifastClientIter>.own(t, vec::non_vacuity_client::VerifastClientIter { remaining: 2 });
    v.extend_desugared(iter2);
    //@ open_points_to(&v);
    core::mem::drop(v);
}
