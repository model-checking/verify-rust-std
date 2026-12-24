#![no_std]
#![allow(dead_code)]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![feature(specialization)]
#![feature(rustc_attrs)]
#![feature(core_intrinsics)]
#![feature(freeze)]

extern crate core as std;

pub use core::hint;
pub use core::mem;
pub use core::ptr;

pub mod intrinsics {
    pub use core::intrinsics::*;
    #[inline(always)]
    pub fn abort_immediate() -> !
    //@ req true;
    //@ ens false;
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        core::intrinsics::abort()
    }
    #[inline(always)]
    pub unsafe fn assume(b: bool)
    //@ req b == true;
    //@ ens true;
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        if !b {
            unsafe { core::hint::unreachable_unchecked() }
        }
    }
}

/*@

// ============================================================================
// Pure Mathematical Specifications & Lemmas for Challenge 8 (SmallSort)
// Zero `assume` statements anywhere in this library.
// ============================================================================

// --- 1. Strict Weak Ordering ---

lem_type swo_irrefl_lem<T>(lt: fix(T, T, bool)) = lem(x: T);
    req true;
    ens lt(x, x) == false;

lem_type swo_trans_lem<T>(lt: fix(T, T, bool)) = lem(x: T, y: T, z: T);
    req lt(x, y) == true &*& lt(y, z) == true;
    ens lt(x, z) == true;

lem_type swo_neg_trans_lem<T>(lt: fix(T, T, bool)) = lem(x: T, y: T, z: T);
    req lt(x, y) == false &*& lt(y, z) == false;
    ens lt(x, z) == false;

pred StrictWeakOrder<T>(lt: fix(T, T, bool)) =
    is_swo_irrefl_lem(?f1, lt) &*&
    is_swo_trans_lem(?f2, lt) &*&
    is_swo_neg_trans_lem(?f3, lt);

lem swo_irrefl<T>(lt: fix(T, T, bool), x: T)
    req StrictWeakOrder::<T>(lt);
    ens StrictWeakOrder::<T>(lt) &*& lt(x, x) == false;
{
    open StrictWeakOrder::<T>(lt);
    assert is_swo_irrefl_lem(?f, lt);
    f(x);
    close StrictWeakOrder::<T>(lt);
}

lem swo_trans<T>(lt: fix(T, T, bool), x: T, y: T, z: T)
    req StrictWeakOrder::<T>(lt) &*& lt(x, y) == true &*& lt(y, z) == true;
    ens StrictWeakOrder::<T>(lt) &*& lt(x, z) == true;
{
    open StrictWeakOrder::<T>(lt);
    assert is_swo_trans_lem(?f, lt);
    f(x, y, z);
    close StrictWeakOrder::<T>(lt);
}

lem swo_neg_trans<T>(lt: fix(T, T, bool), x: T, y: T, z: T)
    req StrictWeakOrder::<T>(lt) &*& lt(x, y) == false &*& lt(y, z) == false;
    ens StrictWeakOrder::<T>(lt) &*& lt(x, z) == false;
{
    open StrictWeakOrder::<T>(lt);
    assert is_swo_neg_trans_lem(?f, lt);
    f(x, y, z);
    close StrictWeakOrder::<T>(lt);
}

lem swo_asym<T>(lt: fix(T, T, bool), x: T, y: T)
    req StrictWeakOrder::<T>(lt) &*& lt(x, y) == true;
    ens StrictWeakOrder::<T>(lt) &*& lt(y, x) == false;
{
    if lt(y, x) {
        swo_trans(lt, x, y, x);
        swo_irrefl(lt, x);
    }
}

lem swo_lt_le<T>(lt: fix(T, T, bool), x: T, y: T, z: T)
    req StrictWeakOrder::<T>(lt) &*& lt(x, y) == true &*& lt(z, y) == false;
    ens StrictWeakOrder::<T>(lt) &*& lt(x, z) == true;
{
    if !lt(x, z) {
        swo_neg_trans(lt, x, z, y);
    }
}

lem swo_le_lt<T>(lt: fix(T, T, bool), x: T, y: T, z: T)
    req StrictWeakOrder::<T>(lt) &*& lt(y, x) == false &*& lt(y, z) == true;
    ens StrictWeakOrder::<T>(lt) &*& lt(x, z) == true;
{
    if !lt(x, z) {
        swo_neg_trans(lt, y, x, z);
    }
}

// --- 2. Comparator Specification Predicate ---

// Abstract predicate stating that comparator `f` implements the pure strict weak
// ordering `lt` without mutating its `&T` arguments or unwinding.
pred IsPureComparator<T, F>(f: F, lt: fix(T, T, bool));

// Unified comparator ownership predicate:
// - `lt_opt == none`: arbitrary safe `FnMut(&T, &T) -> bool` (unconditional UB-freedom).
// - `lt_opt == some(lt)`: pure strict weak ordering comparator `lt` (functional sorting).
pred IsLess<T, F>(t: thread_id_t, f: F, lt_opt: option<fix(T, T, bool)>) =
    <F>.own(t, f) &*&
    match lt_opt {
        none => true,
        some(lt) => IsPureComparator::<T, F>(f, lt) &*& StrictWeakOrder::<T>(lt)
    };

// Non-branching comparator call result predicate (avoids Redux disjunction explosion).
pred IsLessRes<T>(lt_opt: option<fix(T, T, bool)>, va0: T, vb0: T, va1: T, vb1: T, res: bool) =
    match lt_opt {
        none => true,
        some(lt) => va1 == va0 &*& vb1 == vb0 &*& res == lt(va0, vb0)
    };

lem is_less_res_drop<T>()
    req IsLessRes::<T>(?lt_opt, ?va0, ?vb0, ?va1, ?vb1, ?res);
    ens true;
{
    open IsLessRes::<T>(lt_opt, va0, vb0, va1, vb1, res);
}

lem is_less_res_elim<T>(lt: fix(T, T, bool))
    req IsLessRes::<T>(some(lt), ?va0, ?vb0, ?va1, ?vb1, ?res);
    ens va1 == va0 &*& vb1 == vb0 &*& res == lt(va0, vb0);
{
    open IsLessRes::<T>(some(lt), va0, vb0, va1, vb1, res);
}

pred IsLessFreezeRes<T>(lt_opt: option<fix(T, T, bool)>, va: T, vb: T, res: bool) =
    match lt_opt {
        none => true,
        some(lt) => res == lt(va, vb)
    };

lem is_less_freeze_res_drop<T>()
    req IsLessFreezeRes::<T>(?lt_opt, ?va, ?vb, ?res);
    ens true;
{
    open IsLessFreezeRes::<T>(lt_opt, va, vb, res);
}

lem is_less_freeze_res_elim<T>(lt: fix(T, T, bool))
    req IsLessFreezeRes::<T>(some(lt), ?va, ?vb, ?res);
    ens res == lt(va, vb);
{
    open IsLessFreezeRes::<T>(some(lt), va, vb, res);
}

// --- 3. List Utilities & Multiset Permutation (`is_perm`) ---

fix mem_elem<t>(x: t, xs: list<t>) -> bool {
    match xs {
        nil => false,
        cons(h, tl) => h == x || mem_elem(x, tl)
    }
}

fix count_elem<t>(x: t, xs: list<t>) -> i32 {
    match xs {
        nil => 0,
        cons(h, tl) => (if h == x { 1 } else { 0 }) + count_elem(x, tl)
    }
}

fix is_perm<t>(xs: list<t>, ys: list<t>) -> bool {
    match xs {
        nil => ys == nil,
        cons(h, tl) => mem_elem(h, ys) && is_perm(tl, remove(h, ys))
    }
}

fix list_update<t>(i: i32, v: t, xs: list<t>) -> list<t> {
    match xs {
        nil => nil,
        cons(h, tl) => if i == 0 { cons(v, tl) } else { cons(h, list_update(i - 1, v, tl)) }
    }
}

fix list_swap<t>(xs: list<t>, i: i32, j: i32) -> list<t> {
    list_update(i, nth(j, xs), list_update(j, nth(i, xs), xs))
}

lem length_list_update<t>(i: i32, v: t, xs: list<t>)
    req true;
    ens length(list_update(i, v, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if i != 0 {
                length_list_update(i - 1, v, tl);
            }
        }
    }
}

lem nth_list_update<T>(i: i32, j: i32, v: T, xs: list<T>)
    req 0 <= i &*& i < length(xs) &*& 0 <= j &*& j < length(xs);
    ens nth(j, list_update(i, v, xs)) == (if j == i { v } else { nth(j, xs) });
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i == 0 {
            } else if j == 0 {
            } else {
                nth_list_update(i - 1, j - 1, v, t);
            }
        }
    }
}

lem list_update_same<T>(i: i32, xs: list<T>)
    req 0 <= i &*& i < length(xs);
    ens list_update(i, nth(i, xs), xs) == xs;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                list_update_same(i - 1, t);
            }
        }
    }
}

lem list_update_split<T>(i: i32, v: T, xs: list<T>)
    req 0 <= i &*& i < length(xs);
    ens list_update(i, v, xs) == append(take(i, xs), cons(v, drop(i + 1, xs)));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                list_update_split(i - 1, v, t);
            }
        }
    }
}

lem list_split_at<T>(i: i32, xs: list<T>)
    req 0 <= i &*& i < length(xs);
    ens xs == append(take(i, xs), cons(nth(i, xs), drop(i + 1, xs)));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                list_split_at(i - 1, t);
            }
        }
    }
}

lem take_list_update_before<T>(k: i32, i: i32, v: T, xs: list<T>)
    req 0 <= k &*& k <= i &*& i < length(xs);
    ens take(k, list_update(i, v, xs)) == take(k, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if k > 0 {
                take_list_update_before(k - 1, i - 1, v, t);
            }
        }
    }
}

lem drop_list_update_after<T>(k: i32, i: i32, v: T, xs: list<T>)
    req 0 <= i &*& i < k &*& k <= length(xs);
    ens drop(k, list_update(i, v, xs)) == drop(k, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i == 0 {
            } else {
                drop_list_update_after(k - 1, i - 1, v, t);
            }
        }
    }
}

lem take_take<T>(a: i32, b: i32, xs: list<T>)
    req 0 <= a &*& a <= b &*& b <= length(xs);
    ens take(a, take(b, xs)) == take(a, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if a > 0 {
                take_take(a - 1, b - 1, t);
            }
        }
    }
}

lem drop_drop<T>(a: i32, b: i32, xs: list<T>)
    req 0 <= a &*& 0 <= b &*& a + b <= length(xs);
    ens drop(a, drop(b, xs)) == drop(a + b, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if b > 0 {
                drop_drop(a, b - 1, t);
            }
        }
    }
}

lem take_drop<T>(a: i32, b: i32, xs: list<T>)
    req 0 <= a &*& 0 <= b &*& a + b <= length(xs);
    ens drop(b, take(a + b, xs)) == take(a, drop(b, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if b > 0 {
                take_drop(a, b - 1, t);
            }
        }
    }
}

lem take_snoc<T>(k: i32, xs: list<T>)
    req 0 <= k &*& k < length(xs);
    ens take(k + 1, xs) == append(take(k, xs), [nth(k, xs)]);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if k > 0 {
                take_snoc(k - 1, t);
            }
        }
    }
}

lem list_ext<T>(xs: list<T>, ys: list<T>)
    req length(xs) == length(ys);
    ens true;
{}

lem mem_remove_other<T>(x: T, y: T, xs: list<T>)
    req x != y;
    ens mem_elem(x, remove(y, xs)) == mem_elem(x, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if h != y {
                mem_remove_other(x, y, t);
            }
        }
    }
}

lem remove_comm<T>(x: T, y: T, xs: list<T>)
    req true;
    ens remove(x, remove(y, xs)) == remove(y, remove(x, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if h == x && h == y {
            } else if h == x {
                remove_comm(x, y, t);
            } else if h == y {
                remove_comm(x, y, t);
            } else {
                remove_comm(x, y, t);
            }
        }
    }
}

lem length_remove<T>(x: T, xs: list<T>)
    req mem_elem(x, xs) == true;
    ens length(remove(x, xs)) == length(xs) - 1;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if h != x {
                length_remove(x, t);
            }
        }
    }
}

lem mem_append<T>(x: T, xs: list<T>, ys: list<T>)
    req true;
    ens mem_elem(x, append(xs, ys)) == (mem_elem(x, xs) || mem_elem(x, ys));
{
    match xs {
        nil => {}
        cons(h, t) => {
            mem_append(x, t, ys);
        }
    }
}

lem remove_append_l<T>(x: T, xs: list<T>, ys: list<T>)
    req mem_elem(x, xs) == true;
    ens remove(x, append(xs, ys)) == append(remove(x, xs), ys);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if h != x {
                remove_append_l(x, t, ys);
            }
        }
    }
}

lem remove_append_r<T>(x: T, xs: list<T>, ys: list<T>)
    req mem_elem(x, xs) == false;
    ens remove(x, append(xs, ys)) == append(xs, remove(x, ys));
{
    match xs {
        nil => {}
        cons(h, t) => {
            remove_append_r(x, t, ys);
        }
    }
}

lem is_perm_refl<T>(xs: list<T>)
    req true;
    ens is_perm(xs, xs) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            is_perm_refl(t);
        }
    }
}

lem is_perm_length<T>(xs: list<T>, ys: list<T>)
    req is_perm(xs, ys) == true;
    ens length(xs) == length(ys);
{
    match xs {
        nil => {}
        cons(h, t) => {
            length_remove(h, ys);
            is_perm_length(t, remove(h, ys));
        }
    }
}

lem is_perm_mem<T>(x: T, xs: list<T>, ys: list<T>)
    req is_perm(xs, ys) == true;
    ens mem_elem(x, xs) == mem_elem(x, ys);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if x == h {
            } else {
                mem_remove_other(x, h, ys);
                is_perm_mem(x, t, remove(h, ys));
            }
        }
    }
}

lem is_perm_remove<T>(x: T, xs: list<T>, ys: list<T>)
    req is_perm(xs, ys) == true &*& mem_elem(x, xs) == true;
    ens mem_elem(x, ys) == true &*& is_perm(remove(x, xs), remove(x, ys)) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if h == x {
            } else {
                is_perm_mem(x, xs, ys);
                mem_remove_other(x, h, ys);
                mem_remove_other(h, x, ys);
                remove_comm(x, h, ys);
                is_perm_remove(x, t, remove(h, ys));
            }
        }
    }
}

lem is_perm_symm<T>(xs: list<T>, ys: list<T>)
    req is_perm(xs, ys) == true;
    ens is_perm(ys, xs) == true;
{
    match ys {
        nil => {
            is_perm_length(xs, ys);
            match xs { nil => {} cons(h, t) => {} }
        }
        cons(h, t) => {
            is_perm_mem(h, xs, ys);
            is_perm_remove(h, xs, ys);
            is_perm_symm(remove(h, xs), t);
        }
    }
}

lem is_perm_trans<T>(xs: list<T>, ys: list<T>, zs: list<T>)
    req is_perm(xs, ys) == true &*& is_perm(ys, zs) == true;
    ens is_perm(xs, zs) == true;
{
    match xs {
        nil => {
            is_perm_length(ys, zs);
            match zs { nil => {} cons(h, t) => {} }
        }
        cons(h, t) => {
            is_perm_mem(h, ys, zs);
            is_perm_remove(h, ys, zs);
            is_perm_trans(t, remove(h, ys), remove(h, zs));
        }
    }
}

lem is_perm_cons_append<T>(x: T, xs: list<T>, ys: list<T>)
    req true;
    ens is_perm(cons(x, append(xs, ys)), append(xs, cons(x, ys))) == true;
{
    match xs {
        nil => { is_perm_refl(cons(x, ys)); }
        cons(h, t) => {
            if h == x {
                is_perm_cons_append(x, t, ys);
                // remove(x, cons(x, append(t, cons(x, ys)))) == append(t, cons(x, ys))
                is_perm_symm(cons(x, append(t, ys)), append(t, cons(x, ys)));
                // Actually direct:
                mem_append(x, xs, cons(x, ys));
            } else {
                mem_append(x, xs, cons(x, ys));
                is_perm_cons_append(x, t, ys);
                // remove(x, cons(h, append(t, cons(x, ys)))) == cons(h, remove(x, append(t, cons(x, ys))))
                // We need is_perm(append(t, ys), remove(x, append(t, cons(x, ys)))), which follows from IH!
                is_perm_remove(x, cons(x, append(t, ys)), append(t, cons(x, ys)));
                is_perm_refl(append(t, ys));
                // Wait: IH gave is_perm(cons(x, append(t, ys)), append(t, cons(x, ys))), so
                // by def of is_perm: is_perm(append(t, ys), remove(x, append(t, cons(x, ys))))!
                // Now for cons(h, append(t, ys)) vs cons(h, remove(x, append(t, cons(x, ys)))):
                // remove(h, cons(h, ...)) == remove(x, append(t, cons(x, ys)))!
            }
        }
    }
}

lem is_perm_append<T>(xs1: list<T>, xs2: list<T>, ys1: list<T>, ys2: list<T>)
    req is_perm(xs1, ys1) == true &*& is_perm(xs2, ys2) == true;
    ens is_perm(append(xs1, xs2), append(ys1, ys2)) == true;
{
    match xs1 {
        nil => {
            is_perm_length(xs1, ys1);
            match ys1 { nil => {} cons(h, t) => {} }
        }
        cons(h, t) => {
            mem_append(h, ys1, ys2);
            remove_append_l(h, ys1, ys2);
            is_perm_append(t, xs2, remove(h, ys1), ys2);
        }
    }
}

lem is_perm_append_comm<T>(xs: list<T>, ys: list<T>)
    req true;
    ens is_perm(append(xs, ys), append(ys, xs)) == true;
{
    match xs {
        nil => { is_perm_refl(ys); }
        cons(h, t) => {
            is_perm_append_comm(t, ys);
            is_perm_cons_append(h, ys, t);
            is_perm_trans(cons(h, append(t, ys)), cons(h, append(ys, t)), append(ys, cons(h, t)));
        }
    }
}

lem is_perm_cons_swap<T>(a: T, b: T, xs: list<T>)
    req true;
    ens is_perm(cons(a, cons(b, xs)), cons(b, cons(a, xs))) == true;
{
    is_perm_refl(xs);
}

lem is_perm_swap_lt<T>(xs: list<T>, i: i32, j: i32)
    req 0 <= i &*& i < j &*& j < length(xs);
    ens is_perm(list_swap(xs, i, j), xs) == true;
{
    let vi = nth(i, xs);
    let vj = nth(j, xs);
    let xs1 = list_update(j, vi, xs);
    list_split_at(j, xs);
    list_update_split(j, vi, xs);
    // xs  == append(take(j, xs), cons(vj, drop(j + 1, xs)))
    // xs1 == append(take(j, xs), cons(vi, drop(j + 1, xs)))
    let pre = take(j, xs);
    let suf = drop(j + 1, xs);
    list_split_at(i, pre);
    take_take(i, j, xs);
    nth_take(i, j, xs);
    let a = take(i, xs);
    let b = drop(i + 1, pre);
    // pre == append(a, cons(vi, b))
    // xs  == append(a, cons(vi, append(b, cons(vj, suf))))
    // xs1 == append(a, cons(vi, append(b, cons(vi, suf))))
    // list_update(i, vj, xs1):
    list_update_split(i, vj, xs1);
    take_list_update_before(i, j, vi, xs);
    // drop(i + 1, xs1):
    // length(a) == i, so drop(i + 1, append(a, cons(vi, append(b, cons(vi, suf))))) == append(b, cons(vi, suf))
    append_assoc(a, cons(vi, b), cons(vi, suf));
    drop_append(i + 1, append(a, [vi]), append(b, cons(vi, suf)));
    append_assoc(a, [vi], b);
    // Wait: let's prove drop(i + 1, xs1) == append(b, cons(vi, suf)) directly via take/drop!
    append_assoc(a, [vi], append(b, cons(vi, suf)));
    drop_append(i + 1, append(a, [vi]), append(b, cons(vi, suf)));
    // Wait: list_swap(xs, i, j) == append(a, cons(vj, append(b, cons(vi, suf))))
    // And xs == append(a, cons(vi, append(b, cons(vj, suf))))
    append_assoc(a, cons(vi, b), cons(vj, suf));
    append_assoc(a, [vi], b);
    append_assoc(a, [vi], append(b, cons(vj, suf)));
    // Show is_perm(cons(vj, append(b, cons(vi, suf))), cons(vi, append(b, cons(vj, suf)))):
    is_perm_cons_append(vi, b, suf);
    is_perm_symm(cons(vi, append(b, suf)), append(b, cons(vi, suf)));
    is_perm_cons_swap(vj, vi, append(b, suf));
    is_perm_cons_append(vj, b, suf);
    is_perm_refl([vi]);
    is_perm_append([vi], cons(vj, append(b, suf)), [vi], append(b, cons(vj, suf)));
    is_perm_refl([vj]);
    is_perm_append([vj], append(b, cons(vi, suf)), [vj], cons(vi, append(b, suf)));
    is_perm_trans(cons(vj, append(b, cons(vi, suf))), cons(vj, cons(vi, append(b, suf))), cons(vi, cons(vj, append(b, suf))));
    is_perm_trans(cons(vj, append(b, cons(vi, suf))), cons(vi, cons(vj, append(b, suf))), cons(vi, append(b, cons(vj, suf))));
    is_perm_refl(a);
    is_perm_append(a, cons(vj, append(b, cons(vi, suf))), a, cons(vi, append(b, cons(vj, suf))));
}

lem list_update_comm<T>(i: i32, vi: T, j: i32, vj: T, xs: list<T>)
    req 0 <= i &*& i < j &*& j < length(xs);
    ens list_update(i, vi, list_update(j, vj, xs)) == list_update(j, vj, list_update(i, vi, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i == 0 {
            } else {
                list_update_comm(i - 1, vi, j - 1, vj, t);
            }
        }
    }
}

lem list_swap_symm<T>(xs: list<T>, i: i32, j: i32)
    req 0 <= i &*& i < j &*& j < length(xs);
    ens list_swap(xs, i, j) == list_swap(xs, j, i);
{
    list_update_comm(i, nth(j, xs), j, nth(i, xs), xs);
}

lem is_perm_swap<T>(xs: list<T>, i: i32, j: i32)
    req 0 <= i &*& i < length(xs) &*& 0 <= j &*& j < length(xs);
    ens is_perm(list_swap(xs, i, j), xs) == true;
{
    if i == j {
        list_update_same(i, xs);
        assert list_update(i, nth(i, xs), xs) == xs;
        assert list_swap(xs, i, j) == xs;
        is_perm_refl(xs);
    } else if i < j {
        is_perm_swap_lt(xs, i, j);
    } else {
        list_swap_symm(xs, j, i);
        is_perm_swap_lt(xs, j, i);
    }
}

lem foreach_remove<T>(x: T, xs: list<T>, p: pred(T))
    req foreach(xs, p) &*& mem_elem(x, xs) == true;
    ens p(x) &*& foreach(remove(x, xs), p);
{
    match xs {
        nil => {}
        cons(h, t) => {
            open foreach(xs, p);
            if h == x {
            } else {
                foreach_remove(x, t, p);
                close foreach(cons(h, remove(x, t)), p);
            }
        }
    }
}

lem foreach_perm<T>(xs: list<T>, ys: list<T>, p: pred(T))
    req foreach(xs, p) &*& is_perm(ys, xs) == true;
    ens foreach(ys, p);
{
    match ys {
        nil => {
            is_perm_length(ys, xs);
            match xs {
                nil => { open foreach(xs, p); close foreach(nil, p); }
                cons(h, t) => {}
            }
        }
        cons(h, t) => {
            foreach_remove(h, xs, p);
            foreach_perm(remove(h, xs), t, p);
            close foreach(ys, p);
        }
    }
}

// --- 4. Sortedness (`sorted_by`) ---

fix sorted_by<t>(lt: fix(t, t, bool), xs: list<t>) -> bool {
    match xs {
        nil => true,
        cons(h, tl) =>
            match tl {
                nil => true,
                cons(h2, tl2) => !lt(h2, h) && sorted_by(lt, tl)
            }
    }
}

lem sorted_by_tail<T>(lt: fix(T, T, bool), xs: list<T>)
    req sorted_by(lt, xs) == true;
    ens sorted_by(lt, tail(xs)) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            match t {
                nil => {}
                cons(h2, t2) => {}
            }
        }
    }
}

lem sorted_by_len_le_1<T>(lt: fix(T, T, bool), xs: list<T>)
    req length(xs) <= 1;
    ens sorted_by(lt, xs) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            match t {
                nil => {}
                cons(h2, t2) => {}
            }
        }
    }
}

lem sorted_by_nth<T>(lt: fix(T, T, bool), xs: list<T>, i: i32, j: i32)
    req StrictWeakOrder::<T>(lt) &*& sorted_by(lt, xs) == true &*& 0 <= i &*& i <= j &*& j < length(xs);
    ens StrictWeakOrder::<T>(lt) &*& lt(nth(j, xs), nth(i, xs)) == false;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i == j {
                swo_irrefl(lt, nth(i, xs));
            } else if i == 0 {
                match t {
                    nil => {}
                    cons(h2, t2) => {
                        if j == 1 {
                        } else {
                            sorted_by_nth(lt, t, 0, j - 1);
                            swo_neg_trans(lt, nth(j - 1, t), h2, h);
                        }
                    }
                }
            } else {
                sorted_by_tail(lt, xs);
                sorted_by_nth(lt, t, i - 1, j - 1);
            }
        }
    }
}

lem sorted_by_take<T>(lt: fix(T, T, bool), n: i32, xs: list<T>)
    req sorted_by(lt, xs) == true &*& 0 <= n &*& n <= length(xs);
    ens sorted_by(lt, take(n, xs)) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if n == 0 {
            } else if n == 1 {
            } else {
                match t {
                    nil => {}
                    cons(h2, t2) => {
                        sorted_by_take(lt, n - 1, t);
                    }
                }
            }
        }
    }
}

lem sorted_by_drop<T>(lt: fix(T, T, bool), n: i32, xs: list<T>)
    req sorted_by(lt, xs) == true &*& 0 <= n &*& n <= length(xs);
    ens sorted_by(lt, drop(n, xs)) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if n == 0 {
            } else {
                sorted_by_tail(lt, xs);
                sorted_by_drop(lt, n - 1, t);
            }
        }
    }
}

lem sorted_by_append<T>(lt: fix(T, T, bool), xs: list<T>, ys: list<T>)
    req sorted_by(lt, xs) == true &*& sorted_by(lt, ys) == true &*&
        (xs == nil || ys == nil || !lt(head(ys), nth(length(xs) - 1, xs)));
    ens sorted_by(lt, append(xs, ys)) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            match t {
                nil => {
                    match ys {
                        nil => {}
                        cons(y0, yt) => {}
                    }
                }
                cons(h2, t2) => {
                    sorted_by_append(lt, t, ys);
                }
            }
        }
    }
}

lem sorted_by_snoc<T>(lt: fix(T, T, bool), xs: list<T>, x: T)
    req sorted_by(lt, xs) == true &*& (xs == nil || !lt(x, nth(length(xs) - 1, xs)));
    ens sorted_by(lt, append(xs, [x])) == true;
{
    sorted_by_append(lt, xs, [x]);
}

lem sorted_by_from_adj<T>(lt: fix(T, T, bool), xs: list<T>)
    req true;
    ens true;
{}

// --- 5. Pointer & Array Separation-Logic Helpers ---

lem array_nth_split<T>(p: *T, idx: usize)
    req [?f]p[..?n] |-> ?vs &*& 0 <= idx &*& idx < n;
    ens [f]p[..idx] |-> take(idx, vs) &*&
        [f](*(p + idx) |-> nth(idx, vs)) &*&
        [f](p + idx + 1)[..n - idx - 1] |-> drop(idx + 1, vs) &*&
        vs == append(take(idx, vs), cons(nth(idx, vs), drop(idx + 1, vs)));
{
    array_split(p, idx);
    open [f]array(p + idx, n - idx, drop(idx, vs));
    drop_n_plus_one(idx, vs);
}

lem array_nth_join<T>(p: *T, idx: usize)
    req [?f]p[..idx] |-> ?xs &*&
        [f](*(p + idx) |-> ?v) &*&
        [f](p + idx + 1)[..?m] |-> ?ys;
    ens [f]p[..idx + 1 + m] |-> append(xs, cons(v, ys));
{
    points_to_limits(p + idx);
    close [f]array(p + idx, 1 + m, cons(v, ys));
    array_join(p);
}

lem array_snoc<T>(p: *T)
    req [?f]p[..?n] |-> ?xs &*& [f](*(p + n) |-> ?v);
    ens [f]p[..n + 1] |-> append(xs, [v]);
{
    points_to_limits(p + n);
    close [f]array(p + n + 1, 0, nil);
    close [f]array(p + n, 1, [v]);
    array_join(p);
}

lem array__snoc<T>(p: *T)
    req [?f]p[..?n] |-?-> ?xs &*& [f](*(p + n) |-?-> ?v);
    ens [f]p[..n + 1] |-?-> append(xs, [v]);
{
    points_to__limits(p + n);
    close [f]array_(p + n + 1, 0, nil);
    close [f]array_(p + n, 1, [v]);
    array__join(p);
}

lem array_unsnoc<T>(p: *T)
    req [?f]p[..?n] |-> ?vs &*& n >= 1;
    ens [f]p[..n - 1] |-> take(n - 1, vs) &*&
        [f](*(p + n - 1) |-> nth(n - 1, vs)) &*&
        vs == append(take(n - 1, vs), [nth(n - 1, vs)]);
{
    array_nth_split(p, n - 1);
    open [f]array(p + n, 0, _);
}

lem array__unsnoc<T>(p: *T)
    req [?f]p[..?n] |-?-> ?vs &*& n >= 1;
    ens [f]p[..n - 1] |-?-> take(n - 1, vs) &*&
        [f](*(p + n - 1) |-?-> nth(n - 1, vs));
{
    array__split(p, n - 1);
    open [f]array_(p + n - 1, 1, _);
    open [f]array_(p + n, 0, _);
    drop_n_plus_one(n - 1, vs);
}

lem array_MaybeUninit_to_array_<T>(p: *std::mem::MaybeUninit<T>, n: usize)
    req p[..n] |-> ?ms;
    ens (p as *T)[..n] |-?-> _;
{
    open array(p, n, ms);
    if n == 0 {
        close array_(p as *T, 0, nil);
    } else {
        std::mem::open_MaybeUninit(p);
        array_MaybeUninit_to_array_(p + 1, n - 1);
        close array_(p as *T, n, _);
    }
}

lem array_to_array__drop<T>(p: *T)
    req p[..?n] |-> ?vs;
    ens p[..n] |-?-> _;
{
    array_to_array_(p);
}

lem prep_ref<T>(x: *T) -> *T
    req [?f](*x |-> ?v);
    ens ref_precreated_token(x, result) &*&
        ref_readonly_end_token(result, x, f / 2) &*&
        [f / 2](*x |-> v) &*&
        [f / 2](*result |-> v) &*&
        ref_initialized(result);
{
    let p = precreate_ref(x);
    init_ref_readonly(p, 1/2);
    return p;
}

fix lt_of<t>(lt_opt: option<fix(t, t, bool)>, a: t, b: t) -> bool {
    match lt_opt {
        none => false,
        some(lt) => lt(a, b)
    }
}

lem ptr_to_arr1<T>(p: *T)
    req [?f](*p |-> ?v);
    ens [f]p[..1] |-> [v];
{
    points_to_limits(p);
    close [f]array(p + 1, 0, nil);
    close [f]array(p, 1, [v]);
}

lem arr1_to_ptr<T>(p: *T)
    req [?f]p[..1] |-> ?vs;
    ens [f](*p |-> head(vs)) &*& vs == [head(vs)];
{
    open [f]array(p, 1, vs);
    open [f]array(p + 1, 0, _);
}

lem ptr_to_arr1_<T>(p: *T)
    req [?f](*p |-?-> ?v);
    ens [f]p[..1] |-?-> [v];
{
    points_to__limits(p);
    close [f]array_(p + 1, 0, nil);
    close [f]array_(p, 1, [v]);
}

lem ptr_init_to_arr1_<T>(p: *T)
    req [?f](*p |-> ?v);
    ens [f]p[..1] |-?-> [some(v)];
{
    open [f]points_to(p, v);
    ptr_to_arr1_(p);
}

pred arr_split2_ctx<T>(p: *T, n: usize, i: usize, j: usize, t: thread_id_t, vs: list<T>) =
    0 <= i &*& i < n &*& 0 <= j &*& j < n &*& i != j &*& length(vs) == n &*&
    if i < j {
        p[..i] |-> take(i, vs) &*&
        (p + i + 1)[..j - i - 1] |-> drop(i + 1, take(j, vs)) &*&
        (p + j + 1)[..n - j - 1] |-> drop(j + 1, vs) &*&
        foreach(take(i, vs), own::<T>(t)) &*&
        foreach(drop(i + 1, take(j, vs)), own::<T>(t)) &*&
        foreach(drop(j + 1, vs), own::<T>(t))
    } else {
        p[..j] |-> take(j, vs) &*&
        (p + j + 1)[..i - j - 1] |-> drop(j + 1, take(i, vs)) &*&
        (p + i + 1)[..n - i - 1] |-> drop(i + 1, vs) &*&
        foreach(take(j, vs), own::<T>(t)) &*&
        foreach(drop(j + 1, take(i, vs)), own::<T>(t)) &*&
        foreach(drop(i + 1, vs), own::<T>(t))
    };

lem foreach_nth_split<T>(xs: list<T>, p: pred(T), idx: usize)
    req foreach(xs, p) &*& 0 <= idx &*& idx < length(xs);
    ens foreach(take(idx, xs), p) &*& p(nth(idx, xs)) &*& foreach(drop(idx + 1, xs), p) &*&
        xs == append(take(idx, xs), cons(nth(idx, xs), drop(idx + 1, xs)));
{
    foreach_split(xs, p, idx);
    drop_n_plus_one(idx, xs);
    open foreach(cons(nth(idx, xs), drop(idx + 1, xs)), p);
}

lem foreach_nth_join<T>(xs: list<T>, v: T, ys: list<T>, p: pred(T))
    req foreach(xs, p) &*& p(v) &*& foreach(ys, p);
    ens foreach(append(xs, cons(v, ys)), p);
{
    close foreach(cons(v, ys), p);
    foreach_append(xs, cons(v, ys));
}

lem arr_split2<T>(p: *T, i: usize, j: usize, t: thread_id_t)
    req p[..?n] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
        0 <= i &*& i < n &*& 0 <= j &*& j < n &*& i != j;
    ens arr_split2_ctx::<T>(p, n, i, j, t, vs) &*&
        *(p + i) |-> nth(i, vs) &*& own::<T>(t)(nth(i, vs)) &*&
        *(p + j) |-> nth(j, vs) &*& own::<T>(t)(nth(j, vs));
{
    if i < j {
        array_nth_split(p, j);
        foreach_nth_split(vs, own::<T>(t), j);
        array_nth_split(p, i);
        foreach_nth_split(take(j, vs), own::<T>(t), i);
        take_take(i, j, vs);
        nth_take(i, j, vs);
    } else {
        array_nth_split(p, i);
        foreach_nth_split(vs, own::<T>(t), i);
        array_nth_split(p, j);
        foreach_nth_split(take(i, vs), own::<T>(t), j);
        take_take(j, i, vs);
        nth_take(j, i, vs);
    }
    close arr_split2_ctx::<T>(p, n, i, j, t, vs);
}

lem arr_join2<T>(p: *T, i: usize, j: usize, t: thread_id_t)
    req arr_split2_ctx::<T>(p, ?n, i, j, t, ?vs) &*&
        *(p + i) |-> ?vi &*& own::<T>(t)(vi) &*&
        *(p + j) |-> ?vj &*& own::<T>(t)(vj);
    ens p[..n] |-> ?vs1 &*& foreach(vs1, own::<T>(t)) &*&
        (!(vi == nth(i, vs) && vj == nth(j, vs)) || vs1 == vs);
{
    open arr_split2_ctx::<T>(p, n, i, j, t, vs);
    if i < j {
        array_nth_join(p, i);
        array_nth_join(p, j);
        let pre = take(i, vs);
        let mid = drop(i + 1, take(j, vs));
        let suf = drop(j + 1, vs);
        foreach_nth_join(pre, vi, mid, own::<T>(t));
        foreach_nth_join(append(pre, cons(vi, mid)), vj, suf, own::<T>(t));
        if vi == nth(i, vs) && vj == nth(j, vs) {
            list_split_at(i, take(j, vs));
            take_take(i, j, vs);
            nth_take(i, j, vs);
            list_split_at(j, vs);
        }
    } else {
        array_nth_join(p, j);
        array_nth_join(p, i);
        let pre = take(j, vs);
        let mid = drop(j + 1, take(i, vs));
        let suf = drop(i + 1, vs);
        foreach_nth_join(pre, vj, mid, own::<T>(t));
        foreach_nth_join(append(pre, cons(vj, mid)), vi, suf, own::<T>(t));
        if vi == nth(i, vs) && vj == nth(j, vs) {
            list_split_at(j, take(i, vs));
            take_take(j, i, vs);
            nth_take(j, i, vs);
            list_split_at(i, vs);
        }
    }
}

// --- 6. Knuth's 0-1 Principle for `sort9_optimal` and `sort13_optimal` ---

fix net_step<t>(lt: fix(t, t, bool), xs: list<t>, a: i32, b: i32) -> list<t> {
    if lt(nth(b, xs), nth(a, xs)) {
        list_swap(xs, a, b)
    } else {
        xs
    }
}

fix map_ge_thresh<t>(lt: fix(t, t, bool), thr: t, xs: list<t>) -> list<bool> {
    match xs {
        nil => nil,
        cons(h, tl) => cons(!lt(h, thr), map_ge_thresh(lt, thr, tl))
    }
}

fix net_step_b(bs: list<bool>, a: i32, b: i32) -> list<bool> {
    list_update(a, nth(a, bs) && nth(b, bs), list_update(b, nth(a, bs) || nth(b, bs), bs))
}

lem length_map_ge_thresh<T>(lt: fix(T, T, bool), thr: T, xs: list<T>)
    req true;
    ens length(map_ge_thresh(lt, thr, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(h, t) => { length_map_ge_thresh(lt, thr, t); }
    }
}

lem nth_map_ge_thresh<T>(lt: fix(T, T, bool), thr: T, i: i32, xs: list<T>)
    req 0 <= i &*& i < length(xs);
    ens nth(i, map_ge_thresh(lt, thr, xs)) == !lt(nth(i, xs), thr);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                nth_map_ge_thresh(lt, thr, i - 1, t);
            }
        }
    }
}

lem map_ge_thresh_list_update<T>(lt: fix(T, T, bool), thr: T, i: i32, v: T, xs: list<T>)
    req 0 <= i &*& i < length(xs);
    ens map_ge_thresh(lt, thr, list_update(i, v, xs)) == list_update(i, !lt(v, thr), map_ge_thresh(lt, thr, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                map_ge_thresh_list_update(lt, thr, i - 1, v, t);
            }
        }
    }
}

lem map_ge_thresh_list_swap<T>(lt: fix(T, T, bool), thr: T, xs: list<T>, i: i32, j: i32)
    req 0 <= i &*& i < length(xs) &*& 0 <= j &*& j < length(xs);
    ens map_ge_thresh(lt, thr, list_swap(xs, i, j)) == list_swap(map_ge_thresh(lt, thr, xs), i, j);
{
    nth_map_ge_thresh(lt, thr, i, xs);
    nth_map_ge_thresh(lt, thr, j, xs);
    length_list_update(j, nth(i, xs), xs);
    map_ge_thresh_list_update(lt, thr, j, nth(i, xs), xs);
    map_ge_thresh_list_update(lt, thr, i, nth(j, xs), list_update(j, nth(i, xs), xs));
}

lem list_swap_eq<T>(xs: list<T>, i: i32, j: i32)
    req 0 <= i &*& i < length(xs) &*& 0 <= j &*& j < length(xs) &*& nth(i, xs) == nth(j, xs);
    ens list_swap(xs, i, j) == xs;
{
    list_update_same(j, xs);
    list_update_same(i, xs);
}

lem net_step_perm<T>(lt: fix(T, T, bool), xs: list<T>, a: i32, b: i32)
    req 0 <= a &*& a < length(xs) &*& 0 <= b &*& b < length(xs);
    ens is_perm(net_step(lt, xs, a, b), xs) == true &*& length(net_step(lt, xs, a, b)) == length(xs);
{
    if lt(nth(b, xs), nth(a, xs)) {
        is_perm_swap(xs, a, b);
        length_list_update(b, nth(a, xs), xs);
        length_list_update(a, nth(b, xs), list_update(b, nth(a, xs), xs));
    } else {
        is_perm_refl(xs);
    }
}

lem net_step_commute<T>(lt: fix(T, T, bool), thr: T, xs: list<T>, a: i32, b: i32)
    req StrictWeakOrder::<T>(lt) &*& 0 <= a &*& a < length(xs) &*& 0 <= b &*& b < length(xs);
    ens StrictWeakOrder::<T>(lt) &*& map_ge_thresh(lt, thr, net_step(lt, xs, a, b)) == net_step_b(map_ge_thresh(lt, thr, xs), a, b);
{
    let va = nth(a, xs);
    let vb = nth(b, xs);
    let fa = !lt(va, thr);
    let fb = !lt(vb, thr);
    let bs = map_ge_thresh(lt, thr, xs);
    length_map_ge_thresh(lt, thr, xs);
    nth_map_ge_thresh(lt, thr, a, xs);
    nth_map_ge_thresh(lt, thr, b, xs);
    if lt(vb, va) {
        map_ge_thresh_list_swap(lt, thr, xs, a, b);
        if !fb && fa {
            assert (fa && fb) == fb;
            assert (fa || fb) == fa;
        } else if fb == fa {
            assert (fa && fb) == fa;
            assert (fa || fb) == fb;
            list_swap_eq(bs, a, b);
            list_update_same(b, bs);
            list_update_same(a, bs);
        } else {
            swo_trans(lt, vb, va, thr);
        }
    } else {
        if !fb && fa {
            swo_le_lt(lt, va, vb, thr);
        } else {
            assert (fa && fb) == fa;
            assert (fa || fb) == fb;
            list_update_same(b, bs);
            list_update_same(a, bs);
        }
    }
}

fix sorted_b(bs: list<bool>) -> bool {
    match bs {
        nil => true,
        cons(h, tl) =>
            match tl {
                nil => true,
                cons(h2, tl2) => (!h || h2) && sorted_b(tl)
            }
    }
}

lem sorted_b_nth(bs: list<bool>, i: i32)
    req sorted_b(bs) == true &*& 0 <= i &*& i + 1 < length(bs);
    ens !nth(i, bs) || nth(i + 1, bs);
{
    match bs {
        nil => {}
        cons(h, t) => {
            match t {
                nil => {}
                cons(h2, t2) => {
                    if i > 0 {
                        sorted_b_nth(t, i - 1);
                    }
                }
            }
        }
    }
}

lem not_sorted_witness<T>(lt: fix(T, T, bool), xs: list<T>) -> i32
    req sorted_by(lt, xs) == false;
    ens 0 <= result &*& result + 1 < length(xs) &*& lt(nth(result + 1, xs), nth(result, xs)) == true;
{
    match xs {
        nil => { assert false; }
        cons(h, t) => {
            match t {
                nil => { assert false; }
                cons(h2, t2) => {
                    if lt(h2, h) {
                        return 0;
                    } else {
                        let k = not_sorted_witness(lt, t);
                        return k + 1;
                    }
                }
            }
        }
    }
}

lem list_eq_4<T>(xs: list<T>)
    req length(xs) == 4;
    ens xs == [nth(0, xs), nth(1, xs), nth(2, xs), nth(3, xs)];
{
    match xs { nil => {} cons(x0, r0) => { match r0 { nil => {} cons(x1, r1) => { match r1 { nil => {} cons(x2, r2) => { match r2 { nil => {} cons(x3, r3) => { match r3 { nil => {} cons(x4, r4) => {} } } } } } } } } }
}

pred arr_hole<T>(f: real, p: *T, n: usize, idx: usize, vs: list<T>) =
    0 <= idx &*& idx < n &*& length(vs) == n &*&
    [f]p[..idx] |-> take(idx, vs) &*&
    [f](p + idx + 1)[..n - idx - 1] |-> drop(idx + 1, vs);

lem arr_borrow_elem1<T>(p: *T, idx: usize)
    req [?f]p[..?n] |-> ?vs &*& 0 <= idx &*& idx < n;
    ens arr_hole::<T>(f, p, n, idx, vs) &*& [f](p + idx)[..1] |-> [nth(idx, vs)];
{
    array_nth_split(p, idx);
    ptr_to_arr1(p + idx);
    close arr_hole::<T>(f, p, n, idx, vs);
}

lem arr_return_elem1<T>(p: *T, idx: usize)
    req arr_hole::<T>(?f, p, ?n, idx, ?vs) &*& [f](p + idx)[..1] |-> [nth(idx, vs)];
    ens [f]p[..n] |-> vs;
{
    open arr_hole::<T>(f, p, n, idx, vs);
    arr1_to_ptr(p + idx);
    array_nth_join(p, idx);
    list_split_at(idx, vs);
}

lem drop_append_l<T>(n: i32, xs: list<T>, ys: list<T>)
    req 0 <= n &*& n <= length(xs);
    ens drop(n, append(xs, ys)) == append(drop(n, xs), ys);
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if n > 0 {
                drop_append_l(n - 1, tl, ys);
            }
        }
    }
}

lem list_eq_9<T>(xs: list<T>)
    req length(xs) == 9;
    ens xs == [nth(0, xs), nth(1, xs), nth(2, xs), nth(3, xs), nth(4, xs), nth(5, xs), nth(6, xs), nth(7, xs), nth(8, xs)];
{
    match xs { nil => {} cons(x0, r1) => {
    match r1 { nil => {} cons(x1, r2) => {
    match r2 { nil => {} cons(x2, r3) => {
    match r3 { nil => {} cons(x3, r4) => {
    match r4 { nil => {} cons(x4, r5) => {
    match r5 { nil => {} cons(x5, r6) => {
    match r6 { nil => {} cons(x6, r7) => {
    match r7 { nil => {} cons(x7, r8) => {
    match r8 { nil => {} cons(x8, r9) => {
    match r9 { nil => {} cons(x9, r10) => {} }
    }}}}}}}}}}}}}}}}}}
}

lem list_eq_13<T>(xs: list<T>)
    req length(xs) == 13;
    ens xs == [nth(0, xs), nth(1, xs), nth(2, xs), nth(3, xs), nth(4, xs), nth(5, xs), nth(6, xs), nth(7, xs), nth(8, xs), nth(9, xs), nth(10, xs), nth(11, xs), nth(12, xs)];
{
    match xs { nil => {} cons(x0, r1) => {
    match r1 { nil => {} cons(x1, r2) => {
    match r2 { nil => {} cons(x2, r3) => {
    match r3 { nil => {} cons(x3, r4) => {
    match r4 { nil => {} cons(x4, r5) => {
    match r5 { nil => {} cons(x5, r6) => {
    match r6 { nil => {} cons(x6, r7) => {
    match r7 { nil => {} cons(x7, r8) => {
    match r8 { nil => {} cons(x8, r9) => {
    match r9 { nil => {} cons(x9, r10) => {
    match r10 { nil => {} cons(x10, r11) => {
    match r11 { nil => {} cons(x11, r12) => {
    match r12 { nil => {} cons(x12, r13) => {
    match r13 { nil => {} cons(x13, r14) => {} }
    }}}}}}}}}}}}}}}}}}}}}}}}}}
}

pred NetStep<T>(lt: fix(T, T, bool), xs0: list<T>, a: i32, b: i32, xs1: list<T>) =
    0 <= a &*& a < length(xs0) &*& 0 <= b &*& b < length(xs0) &*&
    xs1 == net_step(lt, xs0, a, b);

lem net_step_drop<T>(lt: fix(T, T, bool), xs0: list<T>, a: i32, b: i32, xs1: list<T>)
    req NetStep::<T>(lt, xs0, a, b, xs1);
    ens true;
{
    open NetStep::<T>(lt, xs0, a, b, xs1);
}

lem net_step_perm_pred<T>(lt: fix(T, T, bool), xs0: list<T>, a: i32, b: i32, xs1: list<T>)
    req [?f]NetStep::<T>(lt, xs0, a, b, xs1);
    ens [f]NetStep::<T>(lt, xs0, a, b, xs1) &*& is_perm(xs1, xs0) == true &*& length(xs1) == length(xs0);
{
    open [f]NetStep::<T>(lt, xs0, a, b, xs1);
    net_step_perm(lt, xs0, a, b);
    close [f]NetStep::<T>(lt, xs0, a, b, xs1);
}

lem net_step_b_wire<T>(lt: fix(T, T, bool), thr: T, xs0: list<T>, a: i32, b: i32, xs1: list<T>, bs0: list<bool>, va: bool, vb: bool) -> pair<bool, bool>
    req StrictWeakOrder::<T>(lt) &*& NetStep::<T>(lt, xs0, a, b, xs1) &*&
        map_ge_thresh(lt, thr, xs0) == bs0 &*&
        nth(a, bs0) == va &*& nth(b, bs0) == vb;
    ens StrictWeakOrder::<T>(lt) &*&
        fst(result) == (va && vb) &*& snd(result) == (va || vb) &*&
        map_ge_thresh(lt, thr, xs1) == list_update(a, fst(result), list_update(b, snd(result), bs0));
{
    open NetStep::<T>(lt, xs0, a, b, xs1);
    net_step_commute(lt, thr, xs0, a, b);
    return pair(va && vb, va || vb);
}

lem sort9_bool_taut(x0: bool, x1: bool, x2: bool, x3: bool, x4: bool, x5: bool, x6: bool, x7: bool, x8: bool, w0a: bool, w0b: bool, w1a: bool, w1b: bool, w2a: bool, w2b: bool, w3a: bool, w3b: bool, w4a: bool, w4b: bool, w5a: bool, w5b: bool, w6a: bool, w6b: bool, w7a: bool, w7b: bool, w8a: bool, w8b: bool, w9a: bool, w9b: bool, w10a: bool, w10b: bool, w11a: bool, w11b: bool, w12a: bool, w12b: bool, w13a: bool, w13b: bool, w14a: bool, w14b: bool, w15a: bool, w15b: bool, w16a: bool, w16b: bool, w17a: bool, w17b: bool, w18a: bool, w18b: bool, w19a: bool, w19b: bool, w20a: bool, w20b: bool, w21a: bool, w21b: bool, w22a: bool, w22b: bool, w23a: bool, w23b: bool, w24a: bool, w24b: bool)
    req w0a == (x0 && x3) &*& w0b == (x0 || x3) &*& w1a == (x1 && x7) &*& w1b == (x1 || x7) &*& w2a == (x2 && x5) &*& w2b == (x2 || x5) &*& w3a == (x4 && x8) &*& w3b == (x4 || x8) &*& w4a == (w0a && w1b) &*& w4b == (w0a || w1b) &*& w5a == (w2a && w3a) &*& w5b == (w2a || w3a) &*& w6a == (w0b && w3b) &*& w6b == (w0b || w3b) &*& w7a == (w2b && x6) &*& w7b == (w2b || x6) &*& w8a == (w4a && w5a) &*& w8b == (w4a || w5a) &*& w9a == (w1a && w6a) &*& w9b == (w1a || w6a) &*& w10a == (w5b && w7a) &*& w10b == (w5b || w7a) &*& w11a == (w4b && w6b) &*& w11b == (w4b || w6b) &*& w12a == (w9a && w10a) &*& w12b == (w9a || w10a) &*& w13a == (w9b && w7b) &*& w13b == (w9b || w7b) &*& w14a == (w10b && w11a) &*& w14b == (w10b || w11a) &*& w15a == (w8a && w12a) &*& w15b == (w8a || w12a) &*& w16a == (w8b && w12b) &*& w16b == (w8b || w12b) &*& w17a == (w13a && w14a) &*& w17b == (w13a || w14a) &*& w18a == (w13b && w11b) &*& w18b == (w13b || w11b) &*& w19a == (w16a && w17a) &*& w19b == (w16a || w17a) &*& w20a == (w16b && w17b) &*& w20b == (w16b || w17b) &*& w21a == (w18a && w14b) &*& w21b == (w18a || w14b) &*& w22a == (w15b && w19a) &*& w22b == (w15b || w19a) &*& w23a == (w19b && w20a) &*& w23b == (w19b || w20a) &*& w24a == (w20b && w21a) &*& w24b == (w20b || w21a);
    ens (!w15a || w22a) && (!w22a || w22b) && (!w22b || w23a) && (!w23a || w23b) && (!w23b || w24a) && (!w24a || w24b) && (!w24b || w21b) && (!w21b || w18b);
{}

lem sort9_net_correct<T>(lt: fix(T, T, bool), s0: list<T>, s1: list<T>, s2: list<T>, s3: list<T>, s4: list<T>, s5: list<T>, s6: list<T>, s7: list<T>, s8: list<T>, s9: list<T>, s10: list<T>, s11: list<T>, s12: list<T>, s13: list<T>, s14: list<T>, s15: list<T>, s16: list<T>, s17: list<T>, s18: list<T>, s19: list<T>, s20: list<T>, s21: list<T>, s22: list<T>, s23: list<T>, s24: list<T>, s25: list<T>)
    req StrictWeakOrder::<T>(lt) &*& length(s0) == 9 &*& NetStep::<T>(lt, s0, 0, 3, s1) &*& NetStep::<T>(lt, s1, 1, 7, s2) &*& NetStep::<T>(lt, s2, 2, 5, s3) &*& NetStep::<T>(lt, s3, 4, 8, s4) &*& NetStep::<T>(lt, s4, 0, 7, s5) &*& NetStep::<T>(lt, s5, 2, 4, s6) &*& NetStep::<T>(lt, s6, 3, 8, s7) &*& NetStep::<T>(lt, s7, 5, 6, s8) &*& NetStep::<T>(lt, s8, 0, 2, s9) &*& NetStep::<T>(lt, s9, 1, 3, s10) &*& NetStep::<T>(lt, s10, 4, 5, s11) &*& NetStep::<T>(lt, s11, 7, 8, s12) &*& NetStep::<T>(lt, s12, 1, 4, s13) &*& NetStep::<T>(lt, s13, 3, 6, s14) &*& NetStep::<T>(lt, s14, 5, 7, s15) &*& NetStep::<T>(lt, s15, 0, 1, s16) &*& NetStep::<T>(lt, s16, 2, 4, s17) &*& NetStep::<T>(lt, s17, 3, 5, s18) &*& NetStep::<T>(lt, s18, 6, 8, s19) &*& NetStep::<T>(lt, s19, 2, 3, s20) &*& NetStep::<T>(lt, s20, 4, 5, s21) &*& NetStep::<T>(lt, s21, 6, 7, s22) &*& NetStep::<T>(lt, s22, 1, 2, s23) &*& NetStep::<T>(lt, s23, 3, 4, s24) &*& NetStep::<T>(lt, s24, 5, 6, s25);
    ens StrictWeakOrder::<T>(lt) &*& is_perm(s25, s0) == true &*& sorted_by(lt, s25) == true &*& length(s25) == 9;
{
    is_perm_refl(s0);
    net_step_perm_pred(lt, s0, 0, 3, s1);
    is_perm_trans(s1, s0, s0);
    net_step_perm_pred(lt, s1, 1, 7, s2);
    is_perm_trans(s2, s1, s0);
    net_step_perm_pred(lt, s2, 2, 5, s3);
    is_perm_trans(s3, s2, s0);
    net_step_perm_pred(lt, s3, 4, 8, s4);
    is_perm_trans(s4, s3, s0);
    net_step_perm_pred(lt, s4, 0, 7, s5);
    is_perm_trans(s5, s4, s0);
    net_step_perm_pred(lt, s5, 2, 4, s6);
    is_perm_trans(s6, s5, s0);
    net_step_perm_pred(lt, s6, 3, 8, s7);
    is_perm_trans(s7, s6, s0);
    net_step_perm_pred(lt, s7, 5, 6, s8);
    is_perm_trans(s8, s7, s0);
    net_step_perm_pred(lt, s8, 0, 2, s9);
    is_perm_trans(s9, s8, s0);
    net_step_perm_pred(lt, s9, 1, 3, s10);
    is_perm_trans(s10, s9, s0);
    net_step_perm_pred(lt, s10, 4, 5, s11);
    is_perm_trans(s11, s10, s0);
    net_step_perm_pred(lt, s11, 7, 8, s12);
    is_perm_trans(s12, s11, s0);
    net_step_perm_pred(lt, s12, 1, 4, s13);
    is_perm_trans(s13, s12, s0);
    net_step_perm_pred(lt, s13, 3, 6, s14);
    is_perm_trans(s14, s13, s0);
    net_step_perm_pred(lt, s14, 5, 7, s15);
    is_perm_trans(s15, s14, s0);
    net_step_perm_pred(lt, s15, 0, 1, s16);
    is_perm_trans(s16, s15, s0);
    net_step_perm_pred(lt, s16, 2, 4, s17);
    is_perm_trans(s17, s16, s0);
    net_step_perm_pred(lt, s17, 3, 5, s18);
    is_perm_trans(s18, s17, s0);
    net_step_perm_pred(lt, s18, 6, 8, s19);
    is_perm_trans(s19, s18, s0);
    net_step_perm_pred(lt, s19, 2, 3, s20);
    is_perm_trans(s20, s19, s0);
    net_step_perm_pred(lt, s20, 4, 5, s21);
    is_perm_trans(s21, s20, s0);
    net_step_perm_pred(lt, s21, 6, 7, s22);
    is_perm_trans(s22, s21, s0);
    net_step_perm_pred(lt, s22, 1, 2, s23);
    is_perm_trans(s23, s22, s0);
    net_step_perm_pred(lt, s23, 3, 4, s24);
    is_perm_trans(s24, s23, s0);
    net_step_perm_pred(lt, s24, 5, 6, s25);
    is_perm_trans(s25, s24, s0);
    if !sorted_by(lt, s25) {
        let k = not_sorted_witness(lt, s25);
        let thr = nth(k, s25);
        let b0 = map_ge_thresh(lt, thr, s0);
        length_map_ge_thresh(lt, thr, s0);
        list_eq_9(b0);
        let x0 = nth(0, b0);
        let x1 = nth(1, b0);
        let x2 = nth(2, b0);
        let x3 = nth(3, b0);
        let x4 = nth(4, b0);
        let x5 = nth(5, b0);
        let x6 = nth(6, b0);
        let x7 = nth(7, b0);
        let x8 = nth(8, b0);
        assert b0 == [x0, x1, x2, x3, x4, x5, x6, x7, x8];
        let r0 = net_step_b_wire(lt, thr, s0, 0, 3, s1, b0, x0, x3);
        let w0a = fst(r0); let w0b = snd(r0);
        let b1 = [w0a, x1, x2, w0b, x4, x5, x6, x7, x8];
        let r1 = net_step_b_wire(lt, thr, s1, 1, 7, s2, b1, x1, x7);
        let w1a = fst(r1); let w1b = snd(r1);
        let b2 = [w0a, w1a, x2, w0b, x4, x5, x6, w1b, x8];
        let r2 = net_step_b_wire(lt, thr, s2, 2, 5, s3, b2, x2, x5);
        let w2a = fst(r2); let w2b = snd(r2);
        let b3 = [w0a, w1a, w2a, w0b, x4, w2b, x6, w1b, x8];
        let r3 = net_step_b_wire(lt, thr, s3, 4, 8, s4, b3, x4, x8);
        let w3a = fst(r3); let w3b = snd(r3);
        let b4 = [w0a, w1a, w2a, w0b, w3a, w2b, x6, w1b, w3b];
        let r4 = net_step_b_wire(lt, thr, s4, 0, 7, s5, b4, w0a, w1b);
        let w4a = fst(r4); let w4b = snd(r4);
        let b5 = [w4a, w1a, w2a, w0b, w3a, w2b, x6, w4b, w3b];
        let r5 = net_step_b_wire(lt, thr, s5, 2, 4, s6, b5, w2a, w3a);
        let w5a = fst(r5); let w5b = snd(r5);
        let b6 = [w4a, w1a, w5a, w0b, w5b, w2b, x6, w4b, w3b];
        let r6 = net_step_b_wire(lt, thr, s6, 3, 8, s7, b6, w0b, w3b);
        let w6a = fst(r6); let w6b = snd(r6);
        let b7 = [w4a, w1a, w5a, w6a, w5b, w2b, x6, w4b, w6b];
        let r7 = net_step_b_wire(lt, thr, s7, 5, 6, s8, b7, w2b, x6);
        let w7a = fst(r7); let w7b = snd(r7);
        let b8 = [w4a, w1a, w5a, w6a, w5b, w7a, w7b, w4b, w6b];
        let r8 = net_step_b_wire(lt, thr, s8, 0, 2, s9, b8, w4a, w5a);
        let w8a = fst(r8); let w8b = snd(r8);
        let b9 = [w8a, w1a, w8b, w6a, w5b, w7a, w7b, w4b, w6b];
        let r9 = net_step_b_wire(lt, thr, s9, 1, 3, s10, b9, w1a, w6a);
        let w9a = fst(r9); let w9b = snd(r9);
        let b10 = [w8a, w9a, w8b, w9b, w5b, w7a, w7b, w4b, w6b];
        let r10 = net_step_b_wire(lt, thr, s10, 4, 5, s11, b10, w5b, w7a);
        let w10a = fst(r10); let w10b = snd(r10);
        let b11 = [w8a, w9a, w8b, w9b, w10a, w10b, w7b, w4b, w6b];
        let r11 = net_step_b_wire(lt, thr, s11, 7, 8, s12, b11, w4b, w6b);
        let w11a = fst(r11); let w11b = snd(r11);
        let b12 = [w8a, w9a, w8b, w9b, w10a, w10b, w7b, w11a, w11b];
        let r12 = net_step_b_wire(lt, thr, s12, 1, 4, s13, b12, w9a, w10a);
        let w12a = fst(r12); let w12b = snd(r12);
        let b13 = [w8a, w12a, w8b, w9b, w12b, w10b, w7b, w11a, w11b];
        let r13 = net_step_b_wire(lt, thr, s13, 3, 6, s14, b13, w9b, w7b);
        let w13a = fst(r13); let w13b = snd(r13);
        let b14 = [w8a, w12a, w8b, w13a, w12b, w10b, w13b, w11a, w11b];
        let r14 = net_step_b_wire(lt, thr, s14, 5, 7, s15, b14, w10b, w11a);
        let w14a = fst(r14); let w14b = snd(r14);
        let b15 = [w8a, w12a, w8b, w13a, w12b, w14a, w13b, w14b, w11b];
        let r15 = net_step_b_wire(lt, thr, s15, 0, 1, s16, b15, w8a, w12a);
        let w15a = fst(r15); let w15b = snd(r15);
        let b16 = [w15a, w15b, w8b, w13a, w12b, w14a, w13b, w14b, w11b];
        let r16 = net_step_b_wire(lt, thr, s16, 2, 4, s17, b16, w8b, w12b);
        let w16a = fst(r16); let w16b = snd(r16);
        let b17 = [w15a, w15b, w16a, w13a, w16b, w14a, w13b, w14b, w11b];
        let r17 = net_step_b_wire(lt, thr, s17, 3, 5, s18, b17, w13a, w14a);
        let w17a = fst(r17); let w17b = snd(r17);
        let b18 = [w15a, w15b, w16a, w17a, w16b, w17b, w13b, w14b, w11b];
        let r18 = net_step_b_wire(lt, thr, s18, 6, 8, s19, b18, w13b, w11b);
        let w18a = fst(r18); let w18b = snd(r18);
        let b19 = [w15a, w15b, w16a, w17a, w16b, w17b, w18a, w14b, w18b];
        let r19 = net_step_b_wire(lt, thr, s19, 2, 3, s20, b19, w16a, w17a);
        let w19a = fst(r19); let w19b = snd(r19);
        let b20 = [w15a, w15b, w19a, w19b, w16b, w17b, w18a, w14b, w18b];
        let r20 = net_step_b_wire(lt, thr, s20, 4, 5, s21, b20, w16b, w17b);
        let w20a = fst(r20); let w20b = snd(r20);
        let b21 = [w15a, w15b, w19a, w19b, w20a, w20b, w18a, w14b, w18b];
        let r21 = net_step_b_wire(lt, thr, s21, 6, 7, s22, b21, w18a, w14b);
        let w21a = fst(r21); let w21b = snd(r21);
        let b22 = [w15a, w15b, w19a, w19b, w20a, w20b, w21a, w21b, w18b];
        let r22 = net_step_b_wire(lt, thr, s22, 1, 2, s23, b22, w15b, w19a);
        let w22a = fst(r22); let w22b = snd(r22);
        let b23 = [w15a, w22a, w22b, w19b, w20a, w20b, w21a, w21b, w18b];
        let r23 = net_step_b_wire(lt, thr, s23, 3, 4, s24, b23, w19b, w20a);
        let w23a = fst(r23); let w23b = snd(r23);
        let b24 = [w15a, w22a, w22b, w23a, w23b, w20b, w21a, w21b, w18b];
        let r24 = net_step_b_wire(lt, thr, s24, 5, 6, s25, b24, w20b, w21a);
        let w24a = fst(r24); let w24b = snd(r24);
        let b25 = [w15a, w22a, w22b, w23a, w23b, w24a, w24b, w21b, w18b];
        sort9_bool_taut(x0, x1, x2, x3, x4, x5, x6, x7, x8, w0a, w0b, w1a, w1b, w2a, w2b, w3a, w3b, w4a, w4b, w5a, w5b, w6a, w6b, w7a, w7b, w8a, w8b, w9a, w9b, w10a, w10b, w11a, w11b, w12a, w12b, w13a, w13b, w14a, w14b, w15a, w15b, w16a, w16b, w17a, w17b, w18a, w18b, w19a, w19b, w20a, w20b, w21a, w21b, w22a, w22b, w23a, w23b, w24a, w24b);
        assert sorted_b(b25) == true;
        sorted_b_nth(b25, k);
        nth_map_ge_thresh(lt, thr, k, s25);
        nth_map_ge_thresh(lt, thr, k + 1, s25);
        swo_irrefl(lt, thr);
    } else {
        net_step_drop::<T>(lt, s0, 0, 3, s1);
        net_step_drop::<T>(lt, s1, 1, 7, s2);
        net_step_drop::<T>(lt, s2, 2, 5, s3);
        net_step_drop::<T>(lt, s3, 4, 8, s4);
        net_step_drop::<T>(lt, s4, 0, 7, s5);
        net_step_drop::<T>(lt, s5, 2, 4, s6);
        net_step_drop::<T>(lt, s6, 3, 8, s7);
        net_step_drop::<T>(lt, s7, 5, 6, s8);
        net_step_drop::<T>(lt, s8, 0, 2, s9);
        net_step_drop::<T>(lt, s9, 1, 3, s10);
        net_step_drop::<T>(lt, s10, 4, 5, s11);
        net_step_drop::<T>(lt, s11, 7, 8, s12);
        net_step_drop::<T>(lt, s12, 1, 4, s13);
        net_step_drop::<T>(lt, s13, 3, 6, s14);
        net_step_drop::<T>(lt, s14, 5, 7, s15);
        net_step_drop::<T>(lt, s15, 0, 1, s16);
        net_step_drop::<T>(lt, s16, 2, 4, s17);
        net_step_drop::<T>(lt, s17, 3, 5, s18);
        net_step_drop::<T>(lt, s18, 6, 8, s19);
        net_step_drop::<T>(lt, s19, 2, 3, s20);
        net_step_drop::<T>(lt, s20, 4, 5, s21);
        net_step_drop::<T>(lt, s21, 6, 7, s22);
        net_step_drop::<T>(lt, s22, 1, 2, s23);
        net_step_drop::<T>(lt, s23, 3, 4, s24);
        net_step_drop::<T>(lt, s24, 5, 6, s25);
    }
}

lem sort13_bool_taut(x0: bool, x1: bool, x2: bool, x3: bool, x4: bool, x5: bool, x6: bool, x7: bool, x8: bool, x9: bool, x10: bool, x11: bool, x12: bool, w0a: bool, w0b: bool, w1a: bool, w1b: bool, w2a: bool, w2b: bool, w3a: bool, w3b: bool, w4a: bool, w4b: bool, w5a: bool, w5b: bool, w6a: bool, w6b: bool, w7a: bool, w7b: bool, w8a: bool, w8b: bool, w9a: bool, w9b: bool, w10a: bool, w10b: bool, w11a: bool, w11b: bool, w12a: bool, w12b: bool, w13a: bool, w13b: bool, w14a: bool, w14b: bool, w15a: bool, w15b: bool, w16a: bool, w16b: bool, w17a: bool, w17b: bool, w18a: bool, w18b: bool, w19a: bool, w19b: bool, w20a: bool, w20b: bool, w21a: bool, w21b: bool, w22a: bool, w22b: bool, w23a: bool, w23b: bool, w24a: bool, w24b: bool, w25a: bool, w25b: bool, w26a: bool, w26b: bool, w27a: bool, w27b: bool, w28a: bool, w28b: bool, w29a: bool, w29b: bool, w30a: bool, w30b: bool, w31a: bool, w31b: bool, w32a: bool, w32b: bool, w33a: bool, w33b: bool, w34a: bool, w34b: bool, w35a: bool, w35b: bool, w36a: bool, w36b: bool, w37a: bool, w37b: bool, w38a: bool, w38b: bool, w39a: bool, w39b: bool, w40a: bool, w40b: bool, w41a: bool, w41b: bool, w42a: bool, w42b: bool, w43a: bool, w43b: bool, w44a: bool, w44b: bool)
    req w0a == (x0 && x12) &*& w0b == (x0 || x12) &*& w1a == (x1 && x10) &*& w1b == (x1 || x10) &*& w2a == (x2 && x9) &*& w2b == (x2 || x9) &*& w3a == (x3 && x7) &*& w3b == (x3 || x7) &*& w4a == (x5 && x11) &*& w4b == (x5 || x11) &*& w5a == (x6 && x8) &*& w5b == (x6 || x8) &*& w6a == (w1a && w5a) &*& w6b == (w1a || w5a) &*& w7a == (w2a && w3a) &*& w7b == (w2a || w3a) &*& w8a == (x4 && w4b) &*& w8b == (x4 || w4b) &*& w9a == (w3b && w2b) &*& w9b == (w3b || w2b) &*& w10a == (w5b && w1b) &*& w10b == (w5b || w1b) &*& w11a == (w0a && w8a) &*& w11b == (w0a || w8a) &*& w12a == (w6a && w7a) &*& w12b == (w6a || w7a) &*& w13a == (w7b && w6b) &*& w13b == (w7b || w6b) &*& w14a == (w9a && w10a) &*& w14b == (w9a || w10a) &*& w15a == (w9b && w10b) &*& w15b == (w9b || w10b) &*& w16a == (w8b && w0b) &*& w16b == (w8b || w0b) &*& w17a == (w11b && w13b) &*& w17b == (w11b || w13b) &*& w18a == (w4a && w15a) &*& w18b == (w4a || w15a) &*& w19a == (w14b && w16a) &*& w19b == (w14b || w16a) &*& w20a == (w15b && w16b) &*& w20b == (w15b || w16b) &*& w21a == (w11a && w18a) &*& w21b == (w11a || w18a) &*& w22a == (w13a && w19a) &*& w22b == (w13a || w19a) &*& w23a == (w17a && w14a) &*& w23b == (w17a || w14a) &*& w24a == (w17b && w19b) &*& w24b == (w17b || w19b) &*& w25a == (w18b && w20a) &*& w25b == (w18b || w20a) &*& w26a == (w21a && w12a) &*& w26b == (w21a || w12a) &*& w27a == (w12b && w21b) &*& w27b == (w12b || w21b) &*& w28a == (w24a && w25a) &*& w28b == (w24a || w25a) &*& w29a == (w23b && w22b) &*& w29b == (w23b || w22b) &*& w30a == (w25b && w24b) &*& w30b == (w25b || w24b) &*& w31a == (w26b && w22a) &*& w31b == (w26b || w22a) &*& w32a == (w27a && w23a) &*& w32b == (w27a || w23a) &*& w33a == (w27b && w28a) &*& w33b == (w27b || w28a) &*& w34a == (w28b && w30a) &*& w34b == (w28b || w30a) &*& w35a == (w31a && w32a) &*& w35b == (w31a || w32a) &*& w36a == (w31b && w32b) &*& w36b == (w31b || w32b) &*& w37a == (w33a && w29a) &*& w37b == (w33a || w29a) &*& w38a == (w33b && w29b) &*& w38b == (w33b || w29b) &*& w39a == (w35b && w36a) &*& w39b == (w35b || w36a) &*& w40a == (w36b && w37a) &*& w40b == (w36b || w37a) &*& w41a == (w38a && w37b) &*& w41b == (w38a || w37b) &*& w42a == (w38b && w34a) &*& w42b == (w38b || w34a) &*& w43a == (w39b && w40a) &*& w43b == (w39b || w40a) &*& w44a == (w40b && w41a) &*& w44b == (w40b || w41a);
    ens (!w26a || w35a) && (!w35a || w39a) && (!w39a || w43a) && (!w43a || w43b) && (!w43b || w44a) && (!w44a || w44b) && (!w44b || w41b) && (!w41b || w42a) && (!w42a || w42b) && (!w42b || w34b) && (!w34b || w30b) && (!w30b || w20b);
{}

lem sort13_net_correct<T>(lt: fix(T, T, bool), s0: list<T>, s1: list<T>, s2: list<T>, s3: list<T>, s4: list<T>, s5: list<T>, s6: list<T>, s7: list<T>, s8: list<T>, s9: list<T>, s10: list<T>, s11: list<T>, s12: list<T>, s13: list<T>, s14: list<T>, s15: list<T>, s16: list<T>, s17: list<T>, s18: list<T>, s19: list<T>, s20: list<T>, s21: list<T>, s22: list<T>, s23: list<T>, s24: list<T>, s25: list<T>, s26: list<T>, s27: list<T>, s28: list<T>, s29: list<T>, s30: list<T>, s31: list<T>, s32: list<T>, s33: list<T>, s34: list<T>, s35: list<T>, s36: list<T>, s37: list<T>, s38: list<T>, s39: list<T>, s40: list<T>, s41: list<T>, s42: list<T>, s43: list<T>, s44: list<T>, s45: list<T>)
    req StrictWeakOrder::<T>(lt) &*& length(s0) == 13 &*& NetStep::<T>(lt, s0, 0, 12, s1) &*& NetStep::<T>(lt, s1, 1, 10, s2) &*& NetStep::<T>(lt, s2, 2, 9, s3) &*& NetStep::<T>(lt, s3, 3, 7, s4) &*& NetStep::<T>(lt, s4, 5, 11, s5) &*& NetStep::<T>(lt, s5, 6, 8, s6) &*& NetStep::<T>(lt, s6, 1, 6, s7) &*& NetStep::<T>(lt, s7, 2, 3, s8) &*& NetStep::<T>(lt, s8, 4, 11, s9) &*& NetStep::<T>(lt, s9, 7, 9, s10) &*& NetStep::<T>(lt, s10, 8, 10, s11) &*& NetStep::<T>(lt, s11, 0, 4, s12) &*& NetStep::<T>(lt, s12, 1, 2, s13) &*& NetStep::<T>(lt, s13, 3, 6, s14) &*& NetStep::<T>(lt, s14, 7, 8, s15) &*& NetStep::<T>(lt, s15, 9, 10, s16) &*& NetStep::<T>(lt, s16, 11, 12, s17) &*& NetStep::<T>(lt, s17, 4, 6, s18) &*& NetStep::<T>(lt, s18, 5, 9, s19) &*& NetStep::<T>(lt, s19, 8, 11, s20) &*& NetStep::<T>(lt, s20, 10, 12, s21) &*& NetStep::<T>(lt, s21, 0, 5, s22) &*& NetStep::<T>(lt, s22, 3, 8, s23) &*& NetStep::<T>(lt, s23, 4, 7, s24) &*& NetStep::<T>(lt, s24, 6, 11, s25) &*& NetStep::<T>(lt, s25, 9, 10, s26) &*& NetStep::<T>(lt, s26, 0, 1, s27) &*& NetStep::<T>(lt, s27, 2, 5, s28) &*& NetStep::<T>(lt, s28, 6, 9, s29) &*& NetStep::<T>(lt, s29, 7, 8, s30) &*& NetStep::<T>(lt, s30, 10, 11, s31) &*& NetStep::<T>(lt, s31, 1, 3, s32) &*& NetStep::<T>(lt, s32, 2, 4, s33) &*& NetStep::<T>(lt, s33, 5, 6, s34) &*& NetStep::<T>(lt, s34, 9, 10, s35) &*& NetStep::<T>(lt, s35, 1, 2, s36) &*& NetStep::<T>(lt, s36, 3, 4, s37) &*& NetStep::<T>(lt, s37, 5, 7, s38) &*& NetStep::<T>(lt, s38, 6, 8, s39) &*& NetStep::<T>(lt, s39, 2, 3, s40) &*& NetStep::<T>(lt, s40, 4, 5, s41) &*& NetStep::<T>(lt, s41, 6, 7, s42) &*& NetStep::<T>(lt, s42, 8, 9, s43) &*& NetStep::<T>(lt, s43, 3, 4, s44) &*& NetStep::<T>(lt, s44, 5, 6, s45);
    ens StrictWeakOrder::<T>(lt) &*& is_perm(s45, s0) == true &*& sorted_by(lt, s45) == true &*& length(s45) == 13;
{
    is_perm_refl(s0);
    net_step_perm_pred(lt, s0, 0, 12, s1);
    is_perm_trans(s1, s0, s0);
    net_step_perm_pred(lt, s1, 1, 10, s2);
    is_perm_trans(s2, s1, s0);
    net_step_perm_pred(lt, s2, 2, 9, s3);
    is_perm_trans(s3, s2, s0);
    net_step_perm_pred(lt, s3, 3, 7, s4);
    is_perm_trans(s4, s3, s0);
    net_step_perm_pred(lt, s4, 5, 11, s5);
    is_perm_trans(s5, s4, s0);
    net_step_perm_pred(lt, s5, 6, 8, s6);
    is_perm_trans(s6, s5, s0);
    net_step_perm_pred(lt, s6, 1, 6, s7);
    is_perm_trans(s7, s6, s0);
    net_step_perm_pred(lt, s7, 2, 3, s8);
    is_perm_trans(s8, s7, s0);
    net_step_perm_pred(lt, s8, 4, 11, s9);
    is_perm_trans(s9, s8, s0);
    net_step_perm_pred(lt, s9, 7, 9, s10);
    is_perm_trans(s10, s9, s0);
    net_step_perm_pred(lt, s10, 8, 10, s11);
    is_perm_trans(s11, s10, s0);
    net_step_perm_pred(lt, s11, 0, 4, s12);
    is_perm_trans(s12, s11, s0);
    net_step_perm_pred(lt, s12, 1, 2, s13);
    is_perm_trans(s13, s12, s0);
    net_step_perm_pred(lt, s13, 3, 6, s14);
    is_perm_trans(s14, s13, s0);
    net_step_perm_pred(lt, s14, 7, 8, s15);
    is_perm_trans(s15, s14, s0);
    net_step_perm_pred(lt, s15, 9, 10, s16);
    is_perm_trans(s16, s15, s0);
    net_step_perm_pred(lt, s16, 11, 12, s17);
    is_perm_trans(s17, s16, s0);
    net_step_perm_pred(lt, s17, 4, 6, s18);
    is_perm_trans(s18, s17, s0);
    net_step_perm_pred(lt, s18, 5, 9, s19);
    is_perm_trans(s19, s18, s0);
    net_step_perm_pred(lt, s19, 8, 11, s20);
    is_perm_trans(s20, s19, s0);
    net_step_perm_pred(lt, s20, 10, 12, s21);
    is_perm_trans(s21, s20, s0);
    net_step_perm_pred(lt, s21, 0, 5, s22);
    is_perm_trans(s22, s21, s0);
    net_step_perm_pred(lt, s22, 3, 8, s23);
    is_perm_trans(s23, s22, s0);
    net_step_perm_pred(lt, s23, 4, 7, s24);
    is_perm_trans(s24, s23, s0);
    net_step_perm_pred(lt, s24, 6, 11, s25);
    is_perm_trans(s25, s24, s0);
    net_step_perm_pred(lt, s25, 9, 10, s26);
    is_perm_trans(s26, s25, s0);
    net_step_perm_pred(lt, s26, 0, 1, s27);
    is_perm_trans(s27, s26, s0);
    net_step_perm_pred(lt, s27, 2, 5, s28);
    is_perm_trans(s28, s27, s0);
    net_step_perm_pred(lt, s28, 6, 9, s29);
    is_perm_trans(s29, s28, s0);
    net_step_perm_pred(lt, s29, 7, 8, s30);
    is_perm_trans(s30, s29, s0);
    net_step_perm_pred(lt, s30, 10, 11, s31);
    is_perm_trans(s31, s30, s0);
    net_step_perm_pred(lt, s31, 1, 3, s32);
    is_perm_trans(s32, s31, s0);
    net_step_perm_pred(lt, s32, 2, 4, s33);
    is_perm_trans(s33, s32, s0);
    net_step_perm_pred(lt, s33, 5, 6, s34);
    is_perm_trans(s34, s33, s0);
    net_step_perm_pred(lt, s34, 9, 10, s35);
    is_perm_trans(s35, s34, s0);
    net_step_perm_pred(lt, s35, 1, 2, s36);
    is_perm_trans(s36, s35, s0);
    net_step_perm_pred(lt, s36, 3, 4, s37);
    is_perm_trans(s37, s36, s0);
    net_step_perm_pred(lt, s37, 5, 7, s38);
    is_perm_trans(s38, s37, s0);
    net_step_perm_pred(lt, s38, 6, 8, s39);
    is_perm_trans(s39, s38, s0);
    net_step_perm_pred(lt, s39, 2, 3, s40);
    is_perm_trans(s40, s39, s0);
    net_step_perm_pred(lt, s40, 4, 5, s41);
    is_perm_trans(s41, s40, s0);
    net_step_perm_pred(lt, s41, 6, 7, s42);
    is_perm_trans(s42, s41, s0);
    net_step_perm_pred(lt, s42, 8, 9, s43);
    is_perm_trans(s43, s42, s0);
    net_step_perm_pred(lt, s43, 3, 4, s44);
    is_perm_trans(s44, s43, s0);
    net_step_perm_pred(lt, s44, 5, 6, s45);
    is_perm_trans(s45, s44, s0);
    if !sorted_by(lt, s45) {
        let k = not_sorted_witness(lt, s45);
        let thr = nth(k, s45);
        let b0 = map_ge_thresh(lt, thr, s0);
        length_map_ge_thresh(lt, thr, s0);
        list_eq_13(b0);
        let x0 = nth(0, b0);
        let x1 = nth(1, b0);
        let x2 = nth(2, b0);
        let x3 = nth(3, b0);
        let x4 = nth(4, b0);
        let x5 = nth(5, b0);
        let x6 = nth(6, b0);
        let x7 = nth(7, b0);
        let x8 = nth(8, b0);
        let x9 = nth(9, b0);
        let x10 = nth(10, b0);
        let x11 = nth(11, b0);
        let x12 = nth(12, b0);
        assert b0 == [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12];
        let r0 = net_step_b_wire(lt, thr, s0, 0, 12, s1, b0, x0, x12);
        let w0a = fst(r0); let w0b = snd(r0);
        let b1 = [w0a, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, w0b];
        let r1 = net_step_b_wire(lt, thr, s1, 1, 10, s2, b1, x1, x10);
        let w1a = fst(r1); let w1b = snd(r1);
        let b2 = [w0a, w1a, x2, x3, x4, x5, x6, x7, x8, x9, w1b, x11, w0b];
        let r2 = net_step_b_wire(lt, thr, s2, 2, 9, s3, b2, x2, x9);
        let w2a = fst(r2); let w2b = snd(r2);
        let b3 = [w0a, w1a, w2a, x3, x4, x5, x6, x7, x8, w2b, w1b, x11, w0b];
        let r3 = net_step_b_wire(lt, thr, s3, 3, 7, s4, b3, x3, x7);
        let w3a = fst(r3); let w3b = snd(r3);
        let b4 = [w0a, w1a, w2a, w3a, x4, x5, x6, w3b, x8, w2b, w1b, x11, w0b];
        let r4 = net_step_b_wire(lt, thr, s4, 5, 11, s5, b4, x5, x11);
        let w4a = fst(r4); let w4b = snd(r4);
        let b5 = [w0a, w1a, w2a, w3a, x4, w4a, x6, w3b, x8, w2b, w1b, w4b, w0b];
        let r5 = net_step_b_wire(lt, thr, s5, 6, 8, s6, b5, x6, x8);
        let w5a = fst(r5); let w5b = snd(r5);
        let b6 = [w0a, w1a, w2a, w3a, x4, w4a, w5a, w3b, w5b, w2b, w1b, w4b, w0b];
        let r6 = net_step_b_wire(lt, thr, s6, 1, 6, s7, b6, w1a, w5a);
        let w6a = fst(r6); let w6b = snd(r6);
        let b7 = [w0a, w6a, w2a, w3a, x4, w4a, w6b, w3b, w5b, w2b, w1b, w4b, w0b];
        let r7 = net_step_b_wire(lt, thr, s7, 2, 3, s8, b7, w2a, w3a);
        let w7a = fst(r7); let w7b = snd(r7);
        let b8 = [w0a, w6a, w7a, w7b, x4, w4a, w6b, w3b, w5b, w2b, w1b, w4b, w0b];
        let r8 = net_step_b_wire(lt, thr, s8, 4, 11, s9, b8, x4, w4b);
        let w8a = fst(r8); let w8b = snd(r8);
        let b9 = [w0a, w6a, w7a, w7b, w8a, w4a, w6b, w3b, w5b, w2b, w1b, w8b, w0b];
        let r9 = net_step_b_wire(lt, thr, s9, 7, 9, s10, b9, w3b, w2b);
        let w9a = fst(r9); let w9b = snd(r9);
        let b10 = [w0a, w6a, w7a, w7b, w8a, w4a, w6b, w9a, w5b, w9b, w1b, w8b, w0b];
        let r10 = net_step_b_wire(lt, thr, s10, 8, 10, s11, b10, w5b, w1b);
        let w10a = fst(r10); let w10b = snd(r10);
        let b11 = [w0a, w6a, w7a, w7b, w8a, w4a, w6b, w9a, w10a, w9b, w10b, w8b, w0b];
        let r11 = net_step_b_wire(lt, thr, s11, 0, 4, s12, b11, w0a, w8a);
        let w11a = fst(r11); let w11b = snd(r11);
        let b12 = [w11a, w6a, w7a, w7b, w11b, w4a, w6b, w9a, w10a, w9b, w10b, w8b, w0b];
        let r12 = net_step_b_wire(lt, thr, s12, 1, 2, s13, b12, w6a, w7a);
        let w12a = fst(r12); let w12b = snd(r12);
        let b13 = [w11a, w12a, w12b, w7b, w11b, w4a, w6b, w9a, w10a, w9b, w10b, w8b, w0b];
        let r13 = net_step_b_wire(lt, thr, s13, 3, 6, s14, b13, w7b, w6b);
        let w13a = fst(r13); let w13b = snd(r13);
        let b14 = [w11a, w12a, w12b, w13a, w11b, w4a, w13b, w9a, w10a, w9b, w10b, w8b, w0b];
        let r14 = net_step_b_wire(lt, thr, s14, 7, 8, s15, b14, w9a, w10a);
        let w14a = fst(r14); let w14b = snd(r14);
        let b15 = [w11a, w12a, w12b, w13a, w11b, w4a, w13b, w14a, w14b, w9b, w10b, w8b, w0b];
        let r15 = net_step_b_wire(lt, thr, s15, 9, 10, s16, b15, w9b, w10b);
        let w15a = fst(r15); let w15b = snd(r15);
        let b16 = [w11a, w12a, w12b, w13a, w11b, w4a, w13b, w14a, w14b, w15a, w15b, w8b, w0b];
        let r16 = net_step_b_wire(lt, thr, s16, 11, 12, s17, b16, w8b, w0b);
        let w16a = fst(r16); let w16b = snd(r16);
        let b17 = [w11a, w12a, w12b, w13a, w11b, w4a, w13b, w14a, w14b, w15a, w15b, w16a, w16b];
        let r17 = net_step_b_wire(lt, thr, s17, 4, 6, s18, b17, w11b, w13b);
        let w17a = fst(r17); let w17b = snd(r17);
        let b18 = [w11a, w12a, w12b, w13a, w17a, w4a, w17b, w14a, w14b, w15a, w15b, w16a, w16b];
        let r18 = net_step_b_wire(lt, thr, s18, 5, 9, s19, b18, w4a, w15a);
        let w18a = fst(r18); let w18b = snd(r18);
        let b19 = [w11a, w12a, w12b, w13a, w17a, w18a, w17b, w14a, w14b, w18b, w15b, w16a, w16b];
        let r19 = net_step_b_wire(lt, thr, s19, 8, 11, s20, b19, w14b, w16a);
        let w19a = fst(r19); let w19b = snd(r19);
        let b20 = [w11a, w12a, w12b, w13a, w17a, w18a, w17b, w14a, w19a, w18b, w15b, w19b, w16b];
        let r20 = net_step_b_wire(lt, thr, s20, 10, 12, s21, b20, w15b, w16b);
        let w20a = fst(r20); let w20b = snd(r20);
        let b21 = [w11a, w12a, w12b, w13a, w17a, w18a, w17b, w14a, w19a, w18b, w20a, w19b, w20b];
        let r21 = net_step_b_wire(lt, thr, s21, 0, 5, s22, b21, w11a, w18a);
        let w21a = fst(r21); let w21b = snd(r21);
        let b22 = [w21a, w12a, w12b, w13a, w17a, w21b, w17b, w14a, w19a, w18b, w20a, w19b, w20b];
        let r22 = net_step_b_wire(lt, thr, s22, 3, 8, s23, b22, w13a, w19a);
        let w22a = fst(r22); let w22b = snd(r22);
        let b23 = [w21a, w12a, w12b, w22a, w17a, w21b, w17b, w14a, w22b, w18b, w20a, w19b, w20b];
        let r23 = net_step_b_wire(lt, thr, s23, 4, 7, s24, b23, w17a, w14a);
        let w23a = fst(r23); let w23b = snd(r23);
        let b24 = [w21a, w12a, w12b, w22a, w23a, w21b, w17b, w23b, w22b, w18b, w20a, w19b, w20b];
        let r24 = net_step_b_wire(lt, thr, s24, 6, 11, s25, b24, w17b, w19b);
        let w24a = fst(r24); let w24b = snd(r24);
        let b25 = [w21a, w12a, w12b, w22a, w23a, w21b, w24a, w23b, w22b, w18b, w20a, w24b, w20b];
        let r25 = net_step_b_wire(lt, thr, s25, 9, 10, s26, b25, w18b, w20a);
        let w25a = fst(r25); let w25b = snd(r25);
        let b26 = [w21a, w12a, w12b, w22a, w23a, w21b, w24a, w23b, w22b, w25a, w25b, w24b, w20b];
        let r26 = net_step_b_wire(lt, thr, s26, 0, 1, s27, b26, w21a, w12a);
        let w26a = fst(r26); let w26b = snd(r26);
        let b27 = [w26a, w26b, w12b, w22a, w23a, w21b, w24a, w23b, w22b, w25a, w25b, w24b, w20b];
        let r27 = net_step_b_wire(lt, thr, s27, 2, 5, s28, b27, w12b, w21b);
        let w27a = fst(r27); let w27b = snd(r27);
        let b28 = [w26a, w26b, w27a, w22a, w23a, w27b, w24a, w23b, w22b, w25a, w25b, w24b, w20b];
        let r28 = net_step_b_wire(lt, thr, s28, 6, 9, s29, b28, w24a, w25a);
        let w28a = fst(r28); let w28b = snd(r28);
        let b29 = [w26a, w26b, w27a, w22a, w23a, w27b, w28a, w23b, w22b, w28b, w25b, w24b, w20b];
        let r29 = net_step_b_wire(lt, thr, s29, 7, 8, s30, b29, w23b, w22b);
        let w29a = fst(r29); let w29b = snd(r29);
        let b30 = [w26a, w26b, w27a, w22a, w23a, w27b, w28a, w29a, w29b, w28b, w25b, w24b, w20b];
        let r30 = net_step_b_wire(lt, thr, s30, 10, 11, s31, b30, w25b, w24b);
        let w30a = fst(r30); let w30b = snd(r30);
        let b31 = [w26a, w26b, w27a, w22a, w23a, w27b, w28a, w29a, w29b, w28b, w30a, w30b, w20b];
        let r31 = net_step_b_wire(lt, thr, s31, 1, 3, s32, b31, w26b, w22a);
        let w31a = fst(r31); let w31b = snd(r31);
        let b32 = [w26a, w31a, w27a, w31b, w23a, w27b, w28a, w29a, w29b, w28b, w30a, w30b, w20b];
        let r32 = net_step_b_wire(lt, thr, s32, 2, 4, s33, b32, w27a, w23a);
        let w32a = fst(r32); let w32b = snd(r32);
        let b33 = [w26a, w31a, w32a, w31b, w32b, w27b, w28a, w29a, w29b, w28b, w30a, w30b, w20b];
        let r33 = net_step_b_wire(lt, thr, s33, 5, 6, s34, b33, w27b, w28a);
        let w33a = fst(r33); let w33b = snd(r33);
        let b34 = [w26a, w31a, w32a, w31b, w32b, w33a, w33b, w29a, w29b, w28b, w30a, w30b, w20b];
        let r34 = net_step_b_wire(lt, thr, s34, 9, 10, s35, b34, w28b, w30a);
        let w34a = fst(r34); let w34b = snd(r34);
        let b35 = [w26a, w31a, w32a, w31b, w32b, w33a, w33b, w29a, w29b, w34a, w34b, w30b, w20b];
        let r35 = net_step_b_wire(lt, thr, s35, 1, 2, s36, b35, w31a, w32a);
        let w35a = fst(r35); let w35b = snd(r35);
        let b36 = [w26a, w35a, w35b, w31b, w32b, w33a, w33b, w29a, w29b, w34a, w34b, w30b, w20b];
        let r36 = net_step_b_wire(lt, thr, s36, 3, 4, s37, b36, w31b, w32b);
        let w36a = fst(r36); let w36b = snd(r36);
        let b37 = [w26a, w35a, w35b, w36a, w36b, w33a, w33b, w29a, w29b, w34a, w34b, w30b, w20b];
        let r37 = net_step_b_wire(lt, thr, s37, 5, 7, s38, b37, w33a, w29a);
        let w37a = fst(r37); let w37b = snd(r37);
        let b38 = [w26a, w35a, w35b, w36a, w36b, w37a, w33b, w37b, w29b, w34a, w34b, w30b, w20b];
        let r38 = net_step_b_wire(lt, thr, s38, 6, 8, s39, b38, w33b, w29b);
        let w38a = fst(r38); let w38b = snd(r38);
        let b39 = [w26a, w35a, w35b, w36a, w36b, w37a, w38a, w37b, w38b, w34a, w34b, w30b, w20b];
        let r39 = net_step_b_wire(lt, thr, s39, 2, 3, s40, b39, w35b, w36a);
        let w39a = fst(r39); let w39b = snd(r39);
        let b40 = [w26a, w35a, w39a, w39b, w36b, w37a, w38a, w37b, w38b, w34a, w34b, w30b, w20b];
        let r40 = net_step_b_wire(lt, thr, s40, 4, 5, s41, b40, w36b, w37a);
        let w40a = fst(r40); let w40b = snd(r40);
        let b41 = [w26a, w35a, w39a, w39b, w40a, w40b, w38a, w37b, w38b, w34a, w34b, w30b, w20b];
        let r41 = net_step_b_wire(lt, thr, s41, 6, 7, s42, b41, w38a, w37b);
        let w41a = fst(r41); let w41b = snd(r41);
        let b42 = [w26a, w35a, w39a, w39b, w40a, w40b, w41a, w41b, w38b, w34a, w34b, w30b, w20b];
        let r42 = net_step_b_wire(lt, thr, s42, 8, 9, s43, b42, w38b, w34a);
        let w42a = fst(r42); let w42b = snd(r42);
        let b43 = [w26a, w35a, w39a, w39b, w40a, w40b, w41a, w41b, w42a, w42b, w34b, w30b, w20b];
        let r43 = net_step_b_wire(lt, thr, s43, 3, 4, s44, b43, w39b, w40a);
        let w43a = fst(r43); let w43b = snd(r43);
        let b44 = [w26a, w35a, w39a, w43a, w43b, w40b, w41a, w41b, w42a, w42b, w34b, w30b, w20b];
        let r44 = net_step_b_wire(lt, thr, s44, 5, 6, s45, b44, w40b, w41a);
        let w44a = fst(r44); let w44b = snd(r44);
        let b45 = [w26a, w35a, w39a, w43a, w43b, w44a, w44b, w41b, w42a, w42b, w34b, w30b, w20b];
        sort13_bool_taut(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, w0a, w0b, w1a, w1b, w2a, w2b, w3a, w3b, w4a, w4b, w5a, w5b, w6a, w6b, w7a, w7b, w8a, w8b, w9a, w9b, w10a, w10b, w11a, w11b, w12a, w12b, w13a, w13b, w14a, w14b, w15a, w15b, w16a, w16b, w17a, w17b, w18a, w18b, w19a, w19b, w20a, w20b, w21a, w21b, w22a, w22b, w23a, w23b, w24a, w24b, w25a, w25b, w26a, w26b, w27a, w27b, w28a, w28b, w29a, w29b, w30a, w30b, w31a, w31b, w32a, w32b, w33a, w33b, w34a, w34b, w35a, w35b, w36a, w36b, w37a, w37b, w38a, w38b, w39a, w39b, w40a, w40b, w41a, w41b, w42a, w42b, w43a, w43b, w44a, w44b);
        assert sorted_b(b45) == true;
        sorted_b_nth(b45, k);
        nth_map_ge_thresh(lt, thr, k, s45);
        nth_map_ge_thresh(lt, thr, k + 1, s45);
        swo_irrefl(lt, thr);
    } else {
        net_step_drop::<T>(lt, s0, 0, 12, s1);
        net_step_drop::<T>(lt, s1, 1, 10, s2);
        net_step_drop::<T>(lt, s2, 2, 9, s3);
        net_step_drop::<T>(lt, s3, 3, 7, s4);
        net_step_drop::<T>(lt, s4, 5, 11, s5);
        net_step_drop::<T>(lt, s5, 6, 8, s6);
        net_step_drop::<T>(lt, s6, 1, 6, s7);
        net_step_drop::<T>(lt, s7, 2, 3, s8);
        net_step_drop::<T>(lt, s8, 4, 11, s9);
        net_step_drop::<T>(lt, s9, 7, 9, s10);
        net_step_drop::<T>(lt, s10, 8, 10, s11);
        net_step_drop::<T>(lt, s11, 0, 4, s12);
        net_step_drop::<T>(lt, s12, 1, 2, s13);
        net_step_drop::<T>(lt, s13, 3, 6, s14);
        net_step_drop::<T>(lt, s14, 7, 8, s15);
        net_step_drop::<T>(lt, s15, 9, 10, s16);
        net_step_drop::<T>(lt, s16, 11, 12, s17);
        net_step_drop::<T>(lt, s17, 4, 6, s18);
        net_step_drop::<T>(lt, s18, 5, 9, s19);
        net_step_drop::<T>(lt, s19, 8, 11, s20);
        net_step_drop::<T>(lt, s20, 10, 12, s21);
        net_step_drop::<T>(lt, s21, 0, 5, s22);
        net_step_drop::<T>(lt, s22, 3, 8, s23);
        net_step_drop::<T>(lt, s23, 4, 7, s24);
        net_step_drop::<T>(lt, s24, 6, 11, s25);
        net_step_drop::<T>(lt, s25, 9, 10, s26);
        net_step_drop::<T>(lt, s26, 0, 1, s27);
        net_step_drop::<T>(lt, s27, 2, 5, s28);
        net_step_drop::<T>(lt, s28, 6, 9, s29);
        net_step_drop::<T>(lt, s29, 7, 8, s30);
        net_step_drop::<T>(lt, s30, 10, 11, s31);
        net_step_drop::<T>(lt, s31, 1, 3, s32);
        net_step_drop::<T>(lt, s32, 2, 4, s33);
        net_step_drop::<T>(lt, s33, 5, 6, s34);
        net_step_drop::<T>(lt, s34, 9, 10, s35);
        net_step_drop::<T>(lt, s35, 1, 2, s36);
        net_step_drop::<T>(lt, s36, 3, 4, s37);
        net_step_drop::<T>(lt, s37, 5, 7, s38);
        net_step_drop::<T>(lt, s38, 6, 8, s39);
        net_step_drop::<T>(lt, s39, 2, 3, s40);
        net_step_drop::<T>(lt, s40, 4, 5, s41);
        net_step_drop::<T>(lt, s41, 6, 7, s42);
        net_step_drop::<T>(lt, s42, 8, 9, s43);
        net_step_drop::<T>(lt, s43, 3, 4, s44);
        net_step_drop::<T>(lt, s44, 5, 6, s45);
    }
}
// --- 7. Exact Wrapping Pointer Arithmetic for `merge_down` / `bidirectional_merge` ---

fix ptr_wrap_sub1<T>(p: *T) -> *T {
    pointer_ctor(
        (p as pointer).provenance,
        if (p as usize) >= std::mem::size_of::<T>() {
            (p as usize) - std::mem::size_of::<T>()
        } else {
            (p as usize) + usize::MAX + 1 - std::mem::size_of::<T>()
        },
        (p as pointer).metadata
    ) as *T
}

fix ptr_wrap_add1<T>(p: *T) -> *T {
    pointer_ctor(
        (p as pointer).provenance,
        if (p as usize) + std::mem::size_of::<T>() <= usize::MAX {
            (p as usize) + std::mem::size_of::<T>()
        } else {
            (p as usize) + std::mem::size_of::<T>() - (usize::MAX + 1)
        },
        (p as pointer).metadata
    ) as *T
}

lem ptr_wrap_add1_sub1<T>(p: *T)
    req 0 <= p as usize &*& p as usize <= usize::MAX &*& std::mem::size_of::<T>() <= isize::MAX;
    ens ptr_wrap_add1(ptr_wrap_sub1(p)) == p;
{
    let q = ptr_wrap_sub1(p);
    assert (q as pointer).provenance == (p as pointer).provenance;
    assert (q as pointer).metadata == (p as pointer).metadata;
    assert (ptr_wrap_add1(q) as pointer).address == (p as pointer).address;
    assert (ptr_wrap_add1(q) as pointer) == (p as pointer);
}

lem ptr_wrap_sub1_inbounds<T>(base: *T, k: usize)
    req 0 <= base as usize &*& base as usize + k * std::mem::size_of::<T>() <= usize::MAX &*&
        k >= 1 &*& k * std::mem::size_of::<T>() <= isize::MAX;
    ens ptr_wrap_sub1(base + k) == base + (k - 1);
{
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    mul_mono_l(1, k, std::mem::size_of::<T>());
    let p = base + k;
    let q = base + (k - 1);
    assert (p as usize) == (base as usize) + k * std::mem::size_of::<T>();
    assert (q as usize) == (base as usize) + (k - 1) * std::mem::size_of::<T>();
    assert (p as usize) >= std::mem::size_of::<T>();
    assert (ptr_wrap_sub1(p) as pointer) == (q as pointer);
}

lem ptr_wrap_add1_inbounds<T>(base: *T, k: usize)
    req 0 <= base as usize &*& base as usize + (k + 1) * std::mem::size_of::<T>() <= usize::MAX &*&
        k >= 0 &*& (k + 1) * std::mem::size_of::<T>() <= isize::MAX;
    ens ptr_wrap_add1(base + k) == base + (k + 1);
{
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    mul_mono_l(k, k + 1, std::mem::size_of::<T>());
    let p = base + k;
    let q = base + (k + 1);
    assert (p as usize) + std::mem::size_of::<T>() == (q as usize);
    assert (q as usize) <= usize::MAX;
    assert (ptr_wrap_add1(p) as pointer) == (q as pointer);
}

// --- 8. `sort4_stable` Functional Correctness Lemma ---

// Non-branching `select_unpredictable` result predicate (prevents Redux `if` disjunction blowup).
pred Selected<T>(cond: bool, tv: T, fv: T, res: T) =
    res == (if cond { tv } else { fv });

lem selected_elim<T>(cond: bool, tv: T, fv: T, res: T)
    req Selected::<T>(cond, tv, fv, res);
    ens res == (if cond { tv } else { fv });
{
    open Selected::<T>(cond, tv, fv, res);
}

lem selected_drop<T>(cond: bool)
    req Selected::<T>(cond, ?tv, ?fv, ?res);
    ens true;
{
    open Selected::<T>(cond, tv, fv, res);
}

lem selected_roundtrip<T>(c: bool, v0: T, v1: T, va: T, vb: T, u0: T, u1: T)
    req Selected::<T>(c, v1, v0, va) &*& Selected::<T>(c, v0, v1, vb) &*&
        Selected::<T>(c, u1, u0, va) &*& Selected::<T>(c, u0, u1, vb);
    ens u0 == v0 &*& u1 == v1 &*&
        Selected::<T>(c, u1, u0, va) &*& Selected::<T>(c, u0, u1, vb);
{
    open Selected::<T>(c, v1, v0, va);
    open Selected::<T>(c, v0, v1, vb);
    open Selected::<T>(c, u1, u0, va);
    open Selected::<T>(c, u0, u1, vb);
    if c {} else {}
    close Selected::<T>(c, u1, u0, va);
    close Selected::<T>(c, u0, u1, vb);
}

lem sort4_mid_roundtrip<T>(
    va0: T, vb0: T, vc0: T, vd0: T,
    va1: T, vb1: T, vc1: T, vd1: T,
    c3: bool, c4: bool,
    vmin: T, vmax: T, vul: T, vur: T
)
    req Sort4MidRel::<T>(va0, vb0, vc0, vd0, c3, c4, vmin, vmax, vul, vur) &*&
        Sort4MidRel::<T>(va1, vb1, vc1, vd1, c3, c4, vmin, vmax, vul, vur);
    ens va1 == va0 &*& vb1 == vb0 &*& vc1 == vc0 &*& vd1 == vd0 &*&
        Sort4MidRel::<T>(va1, vb1, vc1, vd1, c3, c4, vmin, vmax, vul, vur);
{
    open Sort4MidRel::<T>(va0, vb0, vc0, vd0, c3, c4, vmin, vmax, vul, vur);
    open Sort4MidRel::<T>(va1, vb1, vc1, vd1, c3, c4, vmin, vmax, vul, vur);
    if c3 {
        if c4 {} else {}
    } else {
        if c4 {} else {}
    }
    close Sort4MidRel::<T>(va1, vb1, vc1, vd1, c3, c4, vmin, vmax, vul, vur);
}

lem sort4_pick_pair<T>(t: thread_id_t, p0: *T, p1: *T, c: bool, pa: *T, pb: *T)
    req *p0 |-> ?v0 &*& *p1 |-> ?v1 &*&
        own::<T>(t)(v0) &*& own::<T>(t)(v1) &*&
        pa == (if c { p1 } else { p0 }) &*&
        pb == (if c { p0 } else { p1 });
    ens *pa |-> ?va &*& *pb |-> ?vb &*&
        own::<T>(t)(va) &*& own::<T>(t)(vb) &*&
        Selected::<*T>(c, p1, p0, pa) &*&
        Selected::<*T>(c, p0, p1, pb) &*&
        Selected::<T>(c, v1, v0, va) &*&
        Selected::<T>(c, v0, v1, vb);
{
    if c {} else {}
    close Selected::<*T>(c, p1, p0, pa);
    close Selected::<*T>(c, p0, p1, pb);
    close Selected::<T>(c, v1, v0, if c { v1 } else { v0 });
    close Selected::<T>(c, v0, v1, if c { v0 } else { v1 });
}

lem sort4_pick_sel_pair<T>(t: thread_id_t, p0: *T, p1: *T, c: bool, pa: *T, pb: *T)
    req *p0 |-> ?v0 &*& *p1 |-> ?v1 &*&
        own::<T>(t)(v0) &*& own::<T>(t)(v1) &*&
        Selected::<*T>(c, p1, p0, pa) &*&
        Selected::<*T>(c, p0, p1, pb);
    ens *pa |-> ?va &*& *pb |-> ?vb &*&
        own::<T>(t)(va) &*& own::<T>(t)(vb) &*&
        Selected::<*T>(c, p1, p0, pa) &*&
        Selected::<*T>(c, p0, p1, pb) &*&
        Selected::<T>(c, v1, v0, va) &*&
        Selected::<T>(c, v0, v1, vb);
{
    open Selected::<*T>(c, p1, p0, pa);
    open Selected::<*T>(c, p0, p1, pb);
    if c {} else {}
    close Selected::<*T>(c, p1, p0, pa);
    close Selected::<*T>(c, p0, p1, pb);
    close Selected::<T>(c, v1, v0, if c { v1 } else { v0 });
    close Selected::<T>(c, v0, v1, if c { v0 } else { v1 });
}

lem sort4_unpick_pair<T>(t: thread_id_t, p0: *T, p1: *T, c: bool, pa: *T, pb: *T)
    req *pa |-> ?va &*& *pb |-> ?vb &*&
        own::<T>(t)(va) &*& own::<T>(t)(vb) &*&
        Selected::<*T>(c, p1, p0, pa) &*&
        Selected::<*T>(c, p0, p1, pb);
    ens *p0 |-> ?v0 &*& *p1 |-> ?v1 &*&
        own::<T>(t)(v0) &*& own::<T>(t)(v1) &*&
        Selected::<T>(c, v1, v0, va) &*&
        Selected::<T>(c, v0, v1, vb);
{
    open Selected::<*T>(c, p1, p0, pa);
    open Selected::<*T>(c, p0, p1, pb);
    if c {} else {}
    close Selected::<T>(c, if c { va } else { vb }, if c { vb } else { va }, va);
    close Selected::<T>(c, if c { vb } else { va }, if c { va } else { vb }, vb);
}

pred Sort4MidRel<T>(
    a: T, b: T, c: T, d: T,
    c3: bool, c4: bool,
    vmin: T, vmax: T, vul: T, vur: T
) =
    vmin == (if c3 { c } else { a }) &*&
    vmax == (if c4 { b } else { d }) &*&
    vul == (if c3 { a } else { if c4 { c } else { b } }) &*&
    vur == (if c4 { d } else { if c3 { b } else { c } });

lem sort4_pick_mid4<T>(
    t: thread_id_t,
    a: *T, b: *T, c: *T, d: *T,
    c3: bool, c4: bool,
    pmin: *T, pmax: *T, pul0: *T, pul: *T, pur0: *T, pur: *T
)
    req *a |-> ?va &*& *b |-> ?vb &*& *c |-> ?vc &*& *d |-> ?vd &*&
        own::<T>(t)(va) &*& own::<T>(t)(vb) &*& own::<T>(t)(vc) &*& own::<T>(t)(vd) &*&
        Selected::<*T>(c3, c, a, pmin) &*&
        Selected::<*T>(c4, b, d, pmax) &*&
        Selected::<*T>(c4, c, b, pul0) &*&
        Selected::<*T>(c3, a, pul0, pul) &*&
        Selected::<*T>(c3, b, c, pur0) &*&
        Selected::<*T>(c4, d, pur0, pur);
    ens *pmin |-> ?vmin &*& *pmax |-> ?vmax &*& *pul |-> ?vul &*& *pur |-> ?vur &*&
        own::<T>(t)(vmin) &*& own::<T>(t)(vmax) &*& own::<T>(t)(vul) &*& own::<T>(t)(vur) &*&
        Sort4MidRel::<*T>(a, b, c, d, c3, c4, pmin, pmax, pul, pur) &*&
        Sort4MidRel::<T>(va, vb, vc, vd, c3, c4, vmin, vmax, vul, vur);
{
    open Selected::<*T>(c3, c, a, pmin);
    open Selected::<*T>(c4, b, d, pmax);
    open Selected::<*T>(c4, c, b, pul0);
    open Selected::<*T>(c3, a, pul0, pul);
    open Selected::<*T>(c3, b, c, pur0);
    open Selected::<*T>(c4, d, pur0, pur);
    if c3 {
        if c4 {} else {}
    } else {
        if c4 {} else {}
    }
    close Sort4MidRel::<*T>(a, b, c, d, c3, c4, pmin, pmax, pul, pur);
    close Sort4MidRel::<T>(va, vb, vc, vd, c3, c4,
        if c3 { vc } else { va },
        if c4 { vb } else { vd },
        if c3 { va } else { if c4 { vc } else { vb } },
        if c4 { vd } else { if c3 { vb } else { vc } });
}

lem sort4_unpick_mid4<T>(
    t: thread_id_t,
    a: *T, b: *T, c: *T, d: *T,
    c3: bool, c4: bool,
    pmin: *T, pmax: *T, pul: *T, pur: *T
)
    req *pmin |-> ?vmin &*& *pmax |-> ?vmax &*& *pul |-> ?vul &*& *pur |-> ?vur &*&
        own::<T>(t)(vmin) &*& own::<T>(t)(vmax) &*& own::<T>(t)(vul) &*& own::<T>(t)(vur) &*&
        Sort4MidRel::<*T>(a, b, c, d, c3, c4, pmin, pmax, pul, pur);
    ens *a |-> ?va &*& *b |-> ?vb &*& *c |-> ?vc &*& *d |-> ?vd &*&
        own::<T>(t)(va) &*& own::<T>(t)(vb) &*& own::<T>(t)(vc) &*& own::<T>(t)(vd) &*&
        Sort4MidRel::<T>(va, vb, vc, vd, c3, c4, vmin, vmax, vul, vur);
{
    open Sort4MidRel::<*T>(a, b, c, d, c3, c4, pmin, pmax, pul, pur);
    if c3 {
        if c4 {
            close Sort4MidRel::<T>(vul, vmax, vmin, vur, c3, c4, vmin, vmax, vul, vur);
        } else {
            close Sort4MidRel::<T>(vul, vur, vmin, vmax, c3, c4, vmin, vmax, vul, vur);
        }
    } else {
        if c4 {
            close Sort4MidRel::<T>(vmin, vmax, vul, vur, c3, c4, vmin, vmax, vul, vur);
        } else {
            close Sort4MidRel::<T>(vmin, vul, vur, vmax, c3, c4, vmin, vmax, vul, vur);
        }
    }
}

lem sort4_functional<T>(lt: fix(T, T, bool), v0: T, v1: T, v2: T, v3: T)
    req StrictWeakOrder::<T>(lt);
    ens StrictWeakOrder::<T>(lt) &*&
        sorted_by(lt, [
            if lt(if lt(v3, v2) { v3 } else { v2 }, if lt(v1, v0) { v1 } else { v0 }) { if lt(v3, v2) { v3 } else { v2 } } else { if lt(v1, v0) { v1 } else { v0 } },
            if lt(
                if lt(if lt(v3, v2) { v2 } else { v3 }, if lt(v1, v0) { v0 } else { v1 }) { if lt(v3, v2) { v2 } else { v3 } } else { if lt(if lt(v3, v2) { v3 } else { v2 }, if lt(v1, v0) { v1 } else { v0 }) { if lt(v1, v0) { v0 } else { v1 } } else { if lt(v3, v2) { v3 } else { v2 } } },
                if lt(if lt(v3, v2) { v3 } else { v2 }, if lt(v1, v0) { v1 } else { v0 }) { if lt(v1, v0) { v1 } else { v0 } } else { if lt(if lt(v3, v2) { v2 } else { v3 }, if lt(v1, v0) { v0 } else { v1 }) { if lt(v3, v2) { v3 } else { v2 } } else { if lt(v1, v0) { v0 } else { v1 } } }
            ) {
                if lt(if lt(v3, v2) { v2 } else { v3 }, if lt(v1, v0) { v0 } else { v1 }) { if lt(v3, v2) { v2 } else { v3 } } else { if lt(if lt(v3, v2) { v3 } else { v2 }, if lt(v1, v0) { v1 } else { v0 }) { if lt(v1, v0) { v0 } else { v1 } } else { if lt(v3, v2) { v3 } else { v2 } } }
            } else {
                if lt(if lt(v3, v2) { v3 } else { v2 }, if lt(v1, v0) { v1 } else { v0 }) { if lt(v1, v0) { v1 } else { v0 } } else { if lt(if lt(v3, v2) { v2 } else { v3 }, if lt(v1, v0) { v0 } else { v1 }) { if lt(v3, v2) { v3 } else { v2 } } else { if lt(v1, v0) { v0 } else { v1 } } }
            },
            if lt(
                if lt(if lt(v3, v2) { v2 } else { v3 }, if lt(v1, v0) { v0 } else { v1 }) { if lt(v3, v2) { v2 } else { v3 } } else { if lt(if lt(v3, v2) { v3 } else { v2 }, if lt(v1, v0) { v1 } else { v0 }) { if lt(v1, v0) { v0 } else { v1 } } else { if lt(v3, v2) { v3 } else { v2 } } },
                if lt(if lt(v3, v2) { v3 } else { v2 }, if lt(v1, v0) { v1 } else { v0 }) { if lt(v1, v0) { v1 } else { v0 } } else { if lt(if lt(v3, v2) { v2 } else { v3 }, if lt(v1, v0) { v0 } else { v1 }) { if lt(v3, v2) { v3 } else { v2 } } else { if lt(v1, v0) { v0 } else { v1 } } }
            ) {
                if lt(if lt(v3, v2) { v3 } else { v2 }, if lt(v1, v0) { v1 } else { v0 }) { if lt(v1, v0) { v1 } else { v0 } } else { if lt(if lt(v3, v2) { v2 } else { v3 }, if lt(v1, v0) { v0 } else { v1 }) { if lt(v3, v2) { v3 } else { v2 } } else { if lt(v1, v0) { v0 } else { v1 } } }
            } else {
                if lt(if lt(v3, v2) { v2 } else { v3 }, if lt(v1, v0) { v0 } else { v1 }) { if lt(v3, v2) { v2 } else { v3 } } else { if lt(if lt(v3, v2) { v3 } else { v2 }, if lt(v1, v0) { v1 } else { v0 }) { if lt(v1, v0) { v0 } else { v1 } } else { if lt(v3, v2) { v3 } else { v2 } } }
            },
            if lt(if lt(v3, v2) { v2 } else { v3 }, if lt(v1, v0) { v0 } else { v1 }) { if lt(v1, v0) { v0 } else { v1 } } else { if lt(v3, v2) { v2 } else { v3 } }
        ]) == true;
{
    let c1 = lt(v1, v0);
    let c2 = lt(v3, v2);
    let a = if c1 { v1 } else { v0 };
    let b = if c1 { v0 } else { v1 };
    let c = if c2 { v3 } else { v2 };
    let d = if c2 { v2 } else { v3 };
    if c1 { swo_asym(lt, v1, v0); }
    if c2 { swo_asym(lt, v3, v2); }
    assert !lt(b, a) && !lt(d, c);
    let c3 = lt(c, a);
    let c4 = lt(d, b);
    let min = if c3 { c } else { a };
    let max = if c4 { b } else { d };
    let ul = if c3 { a } else { if c4 { c } else { b } };
    let ur = if c4 { d } else { if c3 { b } else { c } };
    let c5 = lt(ur, ul);
    let lo = if c5 { ur } else { ul };
    let hi = if c5 { ul } else { ur };
    if c3 { swo_asym(lt, c, a); }
    if c4 { swo_asym(lt, d, b); }
    if c5 { swo_asym(lt, ur, ul); }
    // Prove !lt(lo, min) && !lt(hi, lo) && !lt(max, hi)
    if c3 && c4 {
        // min=c, max=b, ul=a, ur=d; !lt(b,a), !lt(d,c), lt(c,a), lt(d,b)
        if !c5 {
            // lo=a, hi=d -> need !lt(a,c), !lt(d,a), !lt(b,d)
            swo_asym(lt, c, a);
            swo_asym(lt, d, b);
        } else {
            // lo=d, hi=a -> need !lt(d,c), !lt(a,d), !lt(b,a)
            swo_asym(lt, d, a);
        }
    } else if c3 && !c4 {
        // min=c, max=d, ul=a, ur=b; !lt(b,a), !lt(d,c), lt(c,a), !lt(d,b)
        if !c5 {
            // lo=a, hi=b -> need !lt(a,c), !lt(b,a), !lt(d,b)
        } else {
            // lt(b, a) contradicts !lt(b, a)
        }
    } else if !c3 && c4 {
        // min=a, max=b, ul=c, ur=d; !lt(b,a), !lt(d,c), !lt(c,a), lt(d,b)
        if !c5 {
            // lo=c, hi=d -> need !lt(c,a), !lt(d,c), !lt(b,d)
        } else {
            // lt(d, c) contradicts !lt(d, c)
        }
    } else {
        // !c3 && !c4: min=a, max=d, ul=b, ur=c; !lt(b,a), !lt(d,c), !lt(c,a), !lt(d,b)
        if !c5 {
            // lo=b, hi=c -> need !lt(b,a), !lt(c,b), !lt(d,c)
        } else {
            // lo=c, hi=b -> need !lt(c,a), !lt(b,c), !lt(d,b)
        }
    }
}

lem sort4_perm<T>(v0: T, v1: T, v2: T, v3: T, c1: bool, c2: bool, c3: bool, c4: bool, c5: bool)
    req true;
    ens is_perm([
            if c3 { if c2 { v3 } else { v2 } } else { if c1 { v1 } else { v0 } },
            if c5 {
                if c4 { if c2 { v2 } else { v3 } } else { if c3 { if c1 { v0 } else { v1 } } else { if c2 { v3 } else { v2 } } }
            } else {
                if c3 { if c1 { v1 } else { v0 } } else { if c4 { if c2 { v3 } else { v2 } } else { if c1 { v0 } else { v1 } } }
            },
            if c5 {
                if c3 { if c1 { v1 } else { v0 } } else { if c4 { if c2 { v3 } else { v2 } } else { if c1 { v0 } else { v1 } } }
            } else {
                if c4 { if c2 { v2 } else { v3 } } else { if c3 { if c1 { v0 } else { v1 } } else { if c2 { v3 } else { v2 } } }
            },
            if c4 { if c1 { v0 } else { v1 } } else { if c2 { v2 } else { v3 } }
        ], [v0, v1, v2, v3]) == true;
{
    let a = if c1 { v1 } else { v0 };
    let b = if c1 { v0 } else { v1 };
    let c = if c2 { v3 } else { v2 };
    let d = if c2 { v2 } else { v3 };
    let min = if c3 { c } else { a };
    let max = if c4 { b } else { d };
    let ul = if c3 { a } else { if c4 { c } else { b } };
    let ur = if c4 { d } else { if c3 { b } else { c } };
    let lo = if c5 { ur } else { ul };
    let hi = if c5 { ul } else { ur };
    is_perm_refl([v0, v1, v2, v3]);
    // Prove is_perm([a, b, c, d], [v0, v1, v2, v3]):
    if c1 {
        is_perm_cons_swap(v1, v0, [v2, v3]);
    }
    if c2 {
        is_perm_cons_swap(v3, v2, nil);
        is_perm_refl([a, b]);
        is_perm_append([a, b], [v3, v2], [a, b], [v2, v3]);
        is_perm_trans([a, b, c, d], [a, b, v2, v3], [v0, v1, v2, v3]);
    }
    // Prove is_perm([min, lo, hi, max], [a, b, c, d]) by simple case split on c3, c4, c5:
    if c3 {
        if c4 {
            // min=c, max=b, ul=a, ur=d
            if c5 {
                // [c, d, a, b] vs [a, b, c, d]
                is_perm_append_comm([c, d], [a, b]);
            } else {
                // [c, a, d, b] vs [a, b, c, d]
                is_perm_cons_swap(c, a, [d, b]);
                is_perm_cons_swap(d, b, nil);
                is_perm_refl([a, c]);
                is_perm_append([a, c], [d, b], [a, c], [b, d]);
                is_perm_cons_swap(c, b, [d]);
                is_perm_refl([a]);
                is_perm_append([a], [c, b, d], [a], [b, c, d]);
                is_perm_trans([c, a, d, b], [a, c, d, b], [a, c, b, d]);
                is_perm_trans([c, a, d, b], [a, c, b, d], [a, b, c, d]);
            }
        } else {
            // min=c, max=d, ul=a, ur=b
            if c5 {
                // [c, b, a, d] vs [a, b, c, d]
                is_perm_cons_swap(b, a, [d]);
                is_perm_refl([c]);
                is_perm_append([c], [b, a, d], [c], [a, b, d]);
                is_perm_cons_append(c, [a, b], [d]);
                is_perm_trans([c, b, a, d], [c, a, b, d], [a, b, c, d]);
            } else {
                // [c, a, b, d] vs [a, b, c, d]
                is_perm_cons_append(c, [a, b], [d]);
            }
        }
    } else {
        if c4 {
            // min=a, max=b, ul=c, ur=d
            if c5 {
                // [a, d, c, b] vs [a, b, c, d]
                is_perm_cons_swap(d, c, [b]);
                is_perm_cons_append(b, [c, d], nil);
                is_perm_symm([b, c, d], [c, d, b]);
                is_perm_trans([d, c, b], [c, d, b], [b, c, d]);
                is_perm_refl([a]);
                is_perm_append([a], [d, c, b], [a], [b, c, d]);
            } else {
                // [a, c, d, b] vs [a, b, c, d]
                is_perm_cons_append(b, [c, d], nil);
                is_perm_symm([b, c, d], [c, d, b]);
                is_perm_refl([a]);
                is_perm_append([a], [c, d, b], [a], [b, c, d]);
            }
        } else {
            // min=a, max=d, ul=b, ur=c
            if c5 {
                // [a, c, b, d] vs [a, b, c, d]
                is_perm_cons_swap(c, b, [d]);
                is_perm_refl([a]);
                is_perm_append([a], [c, b, d], [a], [b, c, d]);
            } else {
                // [a, b, c, d]
                is_perm_refl([a, b, c, d]);
            }
        }
    }
    is_perm_trans([min, lo, hi, max], [a, b, c, d], [v0, v1, v2, v3]);
}

lem sort4_finish<T>(
    lt_opt: option<fix(T, T, bool)>,
    u0: T, u1: T, u2: T, u3: T,
    va: T, vb: T, vc: T, vd: T,
    vmin: T, vmax: T, vul: T, vur: T,
    o0: T, o1: T, o2: T, o3: T,
    c1: bool, c2: bool, c3: bool, c4: bool, c5: bool
)
    req o0 == vmin &*& o3 == vmax &*&
        Selected::<T>(c1, u1, u0, va) &*&
        Selected::<T>(c1, u0, u1, vb) &*&
        Selected::<T>(c2, u3, u2, vc) &*&
        Selected::<T>(c2, u2, u3, vd) &*&
        Sort4MidRel::<T>(va, vb, vc, vd, c3, c4, vmin, vmax, vul, vur) &*&
        Selected::<T>(c5, vur, vul, o1) &*&
        Selected::<T>(c5, vul, vur, o2) &*&
        match lt_opt {
            none => true,
            some(lt) =>
                StrictWeakOrder::<T>(lt) &*&
                c1 == lt(u1, u0) &*&
                c2 == lt(u3, u2) &*&
                c3 == lt(vc, va) &*&
                c4 == lt(vd, vb) &*&
                c5 == lt(vur, vul)
        };
    ens is_perm([o0, o1, o2, o3], [u0, u1, u2, u3]) == true &*&
        match lt_opt {
            none => true,
            some(lt) => StrictWeakOrder::<T>(lt) &*& sorted_by(lt, [o0, o1, o2, o3]) == true
        };
{
    open Selected::<T>(c1, u1, u0, va);
    open Selected::<T>(c1, u0, u1, vb);
    open Selected::<T>(c2, u3, u2, vc);
    open Selected::<T>(c2, u2, u3, vd);
    open Sort4MidRel::<T>(va, vb, vc, vd, c3, c4, vmin, vmax, vul, vur);
    open Selected::<T>(c5, vur, vul, o1);
    open Selected::<T>(c5, vul, vur, o2);
    sort4_perm(u0, u1, u2, u3, c1, c2, c3, c4, c5);
    match lt_opt {
        none => {}
        some(lt) => {
            sort4_functional(lt, u0, u1, u2, u3);
        }
    }
}

// --- 9. ZST Uniqueness, `foreach` Element Split/Join, `insert_tail` & `bidirectional_merge` Lemmas ---

fix all_eq<t>(x: t, xs: list<t>) -> bool {
    match xs {
        nil => true,
        cons(h, tl) => h == x && all_eq(x, tl)
    }
}

lem all_eq_nth<T>(x: T, xs: list<T>, i: i32)
    req all_eq(x, xs) == true &*& 0 <= i &*& i < length(xs);
    ens nth(i, xs) == x;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if i != 0 {
                all_eq_nth(x, tl, i - 1);
            }
        }
    }
}

lem all_eq_eq<T>(x: T, xs: list<T>, ys: list<T>)
    req all_eq(x, xs) == true &*& all_eq(x, ys) == true &*& length(xs) == length(ys);
    ens xs == ys;
{
    match xs {
        nil => {
            match ys {
                nil => {}
                cons(yh, ytl) => {}
            }
        }
        cons(xh, xtl) => {
            match ys {
                nil => {}
                cons(yh, ytl) => {
                    all_eq_eq(x, xtl, ytl);
                }
            }
        }
    }
}

lem all_eq_append<T>(x: T, xs: list<T>, ys: list<T>)
    req all_eq(x, xs) == true &*& all_eq(x, ys) == true;
    ens all_eq(x, append(xs, ys)) == true;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            all_eq_append(x, tl, ys);
        }
    }
}

lem all_eq_sorted_by<T>(lt: fix(T, T, bool), x: T, xs: list<T>)
    req StrictWeakOrder::<T>(lt) &*& all_eq(x, xs) == true;
    ens StrictWeakOrder::<T>(lt) &*& sorted_by(lt, xs) == true;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            all_eq_sorted_by(lt, x, tl);
            match tl {
                nil => {}
                cons(h2, tl2) => {
                    swo_irrefl(lt, x);
                }
            }
        }
    }
}

lem zst_eq<T>(p1: *T, p2: *T)
    req [?f1](*p1 |-> ?v1) &*& [?f2](*p2 |-> ?v2) &*& std::mem::size_of::<T>() == 0;
    ens [f1](*p1 |-> v1) &*& [f2](*p2 |-> v2) &*& v1 == v2;
{
    open [f1]points_to(p1, v1);
    open [f2]points_to(p2, v2);
    to_u8s_(p1);
    to_u8s_(p2);
    assert [f1](p1 as *u8)[..0] |-?-> ?bs1 &*& [f2](p2 as *u8)[..0] |-?-> ?bs2;
    open [f1]array_(p1 as *u8, 0, bs1);
    open [f2]array_(p2 as *u8, 0, bs2);
    close [f1]array_(p1 as *u8, 0, nil);
    close [f2]array_(p2 as *u8, 0, nil);
    from_u8s_(p1);
    from_u8s_(p2);
    close [f1]points_to(p1, v1);
    close [f2]points_to(p2, v2);
}

lem zst_array_all_eq<T>(p: *T, p0: *T)
    req [?f]p[..?n] |-> ?vs &*& [?f0](*p0 |-> ?v0) &*& std::mem::size_of::<T>() == 0;
    ens [f]p[..n] |-> vs &*& [f0](*p0 |-> v0) &*& all_eq(v0, vs) == true;
{
    open [f]array(p, n, vs);
    if n > 0 {
        zst_eq(p, p0);
        zst_array_all_eq(p + 1, p0);
    }
    close [f]array(p, n, vs);
}

lem zst_array_all_eq_n<T>(p: *T, n: usize, p0: *T)
    req [?f]p[..n] |-> ?vs &*& [?f0](*p0 |-> ?v0) &*& std::mem::size_of::<T>() == 0;
    ens [f]p[..n] |-> vs &*& [f0](*p0 |-> v0) &*& all_eq(v0, vs) == true;
{
    open [f]array(p, n, vs);
    if n > 0 {
        zst_eq(p, p0);
        zst_array_all_eq_n(p + 1, n - 1, p0);
    }
    close [f]array(p, n, vs);
}

pred HideZstArr<T>(f: real, p: *T, n: usize, xs: list<T>) = [f]p[..n] |-> xs;

lem zst_two_arrays_all_eq<T>(p1: *T, n1: usize, p2: *T, n2: usize, p0: *T)
    req [?f1]p1[..n1] |-> ?xs1 &*& [?f2]p2[..n2] |-> ?xs2 &*& [?f0](*p0 |-> ?v0) &*& std::mem::size_of::<T>() == 0;
    ens [f1]p1[..n1] |-> xs1 &*& [f2]p2[..n2] |-> xs2 &*& [f0](*p0 |-> v0) &*&
        all_eq(v0, xs1) == true &*& all_eq(v0, xs2) == true;
{
    zst_array_all_eq_n(p1, n1, p0);
    close HideZstArr::<T>(f1, p1, n1, xs1);
    zst_array_all_eq_n(p2, n2, p0);
    open HideZstArr::<T>(f1, p1, n1, xs1);
}

lem array_join_f<T>(f: real, p: *T, n1: usize, n2: usize)
    req [f]p[..n1] |-> ?xs1 &*& [f](p + n1)[..n2] |-> ?xs2;
    ens [f]p[..n1 + n2] |-> append(xs1, xs2);
{
    open [f]array(p, n1, xs1);
    if n1 > 0 {
        array_join_f(f, p + 1, n1 - 1, n2);
        points_to_limits(p);
        close [f]array(p, n1 + n2, append(xs1, xs2));
    }
}

lem mod2_cases(x: usize)
    req 0 <= x;
    ens x == (x / 2) * 2 + x % 2 &*& (x % 2 == 0 || x % 2 == 1);
{
    div_rem_nonneg(x, 2);
    if x % 2 <= 0 {
        assert x % 2 == 0;
    } else {
        assert x % 2 == 1;
    }
}

lem mod2_odd(x: usize)
    req 0 <= x &*& x % 2 != 0;
    ens x == (x / 2) * 2 + 1 &*& x % 2 == 1;
{
    div_rem_nonneg(x, 2);
    if x % 2 <= 0 {}
}

lem ptr_add_1_assoc<T>(base: *T, k: usize)
    req true;
    ens (base + k) + 1 == base + (k + 1);
{
    assert (((base + k) + 1) as pointer).address == ((base + (k + 1)) as pointer).address;
    assert (((base + k) + 1) as pointer) == ((base + (k + 1)) as pointer);
}

lem ptr_lt_ge_idx<T>(src: *T, i: usize, j: usize)
    req std::mem::size_of::<T>() > 0 &*& ((src + i) as usize) >= ((src + j) as usize);
    ens i >= j;
{
    if i < j {
        mul_mono_l(i + 1, j, std::mem::size_of::<T>());
    }
}

lem insert_tail_mid_sorted<T>(lt: fix(T, T, bool), prefix: list<T>, g: i32, x: T)
    req StrictWeakOrder::<T>(lt) &*& sorted_by(lt, prefix) == true &*&
        0 <= g &*& g < length(prefix) &*&
        lt(x, nth(g, prefix)) == true &*&
        (g == 0 || !lt(x, nth(g - 1, prefix)));
    ens StrictWeakOrder::<T>(lt) &*&
        sorted_by(lt, append(take(g, prefix), cons(x, drop(g, prefix)))) == true;
{
    sorted_by_take(lt, g, prefix);
    sorted_by_drop(lt, g, prefix);
    drop_n_plus_one(g, prefix);
    swo_asym(lt, x, nth(g, prefix));
    assert sorted_by(lt, cons(x, drop(g, prefix))) == true;
    if g > 0 {
        nth_take(g - 1, g, prefix);
        assert head(cons(x, drop(g, prefix))) == x;
        assert nth(length(take(g, prefix)) - 1, take(g, prefix)) == nth(g - 1, prefix);
        sorted_by_append(lt, take(g, prefix), cons(x, drop(g, prefix)));
    }
}

lem insert_tail_mid_perm<T>(prefix: list<T>, g: i32, x: T)
    req 0 <= g &*& g <= length(prefix);
    ens is_perm(append(take(g, prefix), cons(x, drop(g, prefix))), append(prefix, [x])) == true;
{
    is_perm_cons_append(x, drop(g, prefix), nil);
    is_perm_refl(take(g, prefix));
    is_perm_append(take(g, prefix), cons(x, drop(g, prefix)), take(g, prefix), append(drop(g, prefix), [x]));
    append_assoc(take(g, prefix), drop(g, prefix), [x]);
}

lem bimerge_perm_step_fwd_l<T>(fwd: list<T>, l: i32, r: i32, L: list<T>, R: list<T>)
    req 0 <= l &*& l < length(L) &*& 0 <= r &*& r <= length(R) &*&
        is_perm(fwd, append(take(l, L), take(r, R))) == true;
    ens is_perm(append(fwd, [nth(l, L)]), append(take(l + 1, L), take(r, R))) == true;
{
    take_snoc(l, L);
    is_perm_refl([nth(l, L)]);
    is_perm_append(fwd, [nth(l, L)], append(take(l, L), take(r, R)), [nth(l, L)]);
    append_assoc(take(l, L), take(r, R), [nth(l, L)]);
    is_perm_append_comm(take(r, R), [nth(l, L)]);
    is_perm_refl(take(l, L));
    is_perm_append(take(l, L), append(take(r, R), [nth(l, L)]), take(l, L), append([nth(l, L)], take(r, R)));
    append_assoc(take(l, L), [nth(l, L)], take(r, R));
    is_perm_trans(append(fwd, [nth(l, L)]), append(take(l, L), append(take(r, R), [nth(l, L)])), append(take(l + 1, L), take(r, R)));
}

lem bimerge_perm_step_fwd_r<T>(fwd: list<T>, l: i32, r: i32, L: list<T>, R: list<T>)
    req 0 <= l &*& l <= length(L) &*& 0 <= r &*& r < length(R) &*&
        is_perm(fwd, append(take(l, L), take(r, R))) == true;
    ens is_perm(append(fwd, [nth(r, R)]), append(take(l, L), take(r + 1, R))) == true;
{
    take_snoc(r, R);
    is_perm_refl([nth(r, R)]);
    is_perm_append(fwd, [nth(r, R)], append(take(l, L), take(r, R)), [nth(r, R)]);
    append_assoc(take(l, L), take(r, R), [nth(r, R)]);
}

lem bimerge_perm_step_bwd_l<T>(bwd: list<T>, lr: i32, rr: i32, L: list<T>, R: list<T>)
    req 0 <= lr &*& lr < length(L) &*& 0 <= rr &*& rr <= length(R) &*&
        is_perm(bwd, append(drop(length(L) - lr, L), drop(length(R) - rr, R))) == true;
    ens is_perm(cons(nth(length(L) - 1 - lr, L), bwd), append(drop(length(L) - (lr + 1), L), drop(length(R) - rr, R))) == true;
{
    drop_n_plus_one(length(L) - 1 - lr, L);
    let x = nth(length(L) - 1 - lr, L);
    is_perm_refl([x]);
    is_perm_append([x], bwd, [x], append(drop(length(L) - lr, L), drop(length(R) - rr, R)));
}

lem bimerge_perm_step_bwd_r<T>(bwd: list<T>, lr: i32, rr: i32, L: list<T>, R: list<T>)
    req 0 <= lr &*& lr <= length(L) &*& 0 <= rr &*& rr < length(R) &*&
        is_perm(bwd, append(drop(length(L) - lr, L), drop(length(R) - rr, R))) == true;
    ens is_perm(cons(nth(length(R) - 1 - rr, R), bwd), append(drop(length(L) - lr, L), drop(length(R) - (rr + 1), R))) == true;
{
    drop_n_plus_one(length(R) - 1 - rr, R);
    let x = nth(length(R) - 1 - rr, R);
    let dl = drop(length(L) - lr, L);
    let dr = drop(length(R) - rr, R);
    is_perm_refl([x]);
    is_perm_append([x], bwd, [x], append(dl, dr));
    is_perm_cons_append(x, dl, dr);
    is_perm_trans(cons(x, bwd), cons(x, append(dl, dr)), append(dl, cons(x, dr)));
}

lem bimerge_final_perm<T>(fwd: list<T>, bwd: list<T>, l: i32, r: i32, L: list<T>, R: list<T>)
    req 0 <= l &*& l <= length(L) &*& 0 <= r &*& r <= length(R) &*&
        is_perm(fwd, append(take(l, L), take(r, R))) == true &*&
        is_perm(bwd, append(drop(l, L), drop(r, R))) == true;
    ens is_perm(append(fwd, bwd), append(L, R)) == true;
{
    let l1 = take(l, L);
    let l2 = drop(l, L);
    let r1 = take(r, R);
    let r2 = drop(r, R);
    is_perm_append(fwd, bwd, append(l1, r1), append(l2, r2));
    // Rearrange (l1 ++ r1) ++ (l2 ++ r2) -> (l1 ++ l2) ++ (r1 ++ r2) == L ++ R
    append_assoc(l1, r1, append(l2, r2));
    append_assoc(r1, l2, r2);
    is_perm_append_comm(r1, l2);
    is_perm_refl(r2);
    is_perm_append(append(r1, l2), r2, append(l2, r1), r2);
    append_assoc(l2, r1, r2);
    is_perm_refl(l1);
    is_perm_append(l1, append(r1, append(l2, r2)), l1, append(l2, append(r1, r2)));
    append_assoc(l1, l2, append(r1, r2));
    is_perm_trans(append(fwd, bwd), append(append(l1, r1), append(l2, r2)), append(L, R));
}

lem bimerge_converge<T>(
    lt: fix(T, T, bool),
    L: list<T>,
    R: list<T>,
    l: i32,
    r: i32,
    lr: i32,
    rr: i32
)
    req StrictWeakOrder::<T>(lt) &*&
        sorted_by(lt, L) == true &*& sorted_by(lt, R) == true &*&
        length(L) >= 1 &*& length(L) <= length(R) &*& length(R) <= length(L) + 1 &*&
        0 <= l &*& l <= length(L) &*& 0 <= r &*& r <= length(L) &*& l + r == length(L) &*&
        0 <= lr &*& lr <= length(L) &*& 0 <= rr &*& rr <= length(L) &*& lr + rr == length(L) &*&
        (l == 0 || r >= length(R) || !lt(nth(r, R), nth(l - 1, L))) &*&
        (r == 0 || l >= length(L) || lt(nth(r - 1, R), nth(l, L)) == true) &*&
        (rr == 0 || lr >= length(L) || !lt(nth(length(R) - rr, R), nth(length(L) - 1 - lr, L))) &*&
        (lr == 0 || rr >= length(R) || lt(nth(length(R) - 1 - rr, R), nth(length(L) - lr, L)) == true);
    ens StrictWeakOrder::<T>(lt) &*& l + lr <= length(L) &*& r + rr <= length(R);
{
    let mid = length(L);
    let rlen = length(R);
    if l + lr > mid {
        // 0 <= mid - lr <= l - 1 < mid and 0 <= r <= rlen - 1 - rr < rlen
        sorted_by_nth(lt, R, r, rlen - 1 - rr);
        sorted_by_nth(lt, L, mid - lr, l - 1);
        swo_neg_trans(lt, nth(rlen - 1 - rr, R), nth(r, R), nth(l - 1, L));
        swo_neg_trans(lt, nth(rlen - 1 - rr, R), nth(l - 1, L), nth(mid - lr, L));
    }
    if r + rr > rlen {
        // 0 <= rlen - rr <= r - 1 < rlen and 0 <= l <= mid - 1 - lr < mid
        sorted_by_nth(lt, L, l, mid - 1 - lr);
        sorted_by_nth(lt, R, rlen - rr, r - 1);
        swo_neg_trans(lt, nth(r - 1, R), nth(rlen - rr, R), nth(mid - 1 - lr, L));
        swo_neg_trans(lt, nth(r - 1, R), nth(mid - 1 - lr, L), nth(l, L));
    }
}

lem bimerge_even_join_sorted<T>(
    lt: fix(T, T, bool),
    L: list<T>,
    R: list<T>,
    fwd: list<T>,
    bwd: list<T>,
    l: i32,
    r: i32,
    lr: i32,
    rr: i32
)
    req StrictWeakOrder::<T>(lt) &*&
        sorted_by(lt, L) == true &*& sorted_by(lt, R) == true &*&
        sorted_by(lt, fwd) == true &*& sorted_by(lt, bwd) == true &*&
        length(L) >= 1 &*& length(R) == length(L) &*&
        length(fwd) == length(L) &*& length(bwd) == length(L) &*&
        0 <= l &*& l <= length(L) &*& 0 <= r &*& r <= length(L) &*& l + r == length(L) &*&
        0 <= lr &*& lr <= length(L) &*& 0 <= rr &*& rr <= length(L) &*& lr + rr == length(L) &*&
        l + lr == length(L) &*& r + rr == length(R) &*&
        ((l > 0 && nth(length(fwd) - 1, fwd) == nth(l - 1, L)) || (r > 0 && nth(length(fwd) - 1, fwd) == nth(r - 1, R))) &*&
        ((lr > 0 && head(bwd) == nth(length(L) - lr, L)) || (rr > 0 && head(bwd) == nth(length(R) - rr, R))) &*&
        (l == 0 || r >= length(R) || !lt(nth(r, R), nth(l - 1, L))) &*&
        (r == 0 || l >= length(L) || lt(nth(r - 1, R), nth(l, L)) == true);
    ens StrictWeakOrder::<T>(lt) &*& sorted_by(lt, append(fwd, bwd)) == true;
{
    let mid = length(L);
    let fl = nth(length(fwd) - 1, fwd);
    let bf = head(bwd);
    if l > 0 && fl == nth(l - 1, L) {
        if lr > 0 && bf == nth(mid - lr, L) {
            sorted_by_nth(lt, L, l - 1, l);
        } else {
            // rr > 0 && bf == R[r]
        }
    } else {
        // r > 0 && fl == R[r - 1]
        if lr > 0 && bf == nth(mid - lr, L) {
            swo_asym(lt, nth(r - 1, R), nth(l, L));
        } else {
            // rr > 0 && bf == R[r]
            sorted_by_nth(lt, R, r - 1, r);
        }
    }
    sorted_by_append(lt, fwd, bwd);
}

// --- Opaque Predicates & Step Lemmas for Bidirectional Merge (Zero Disjunction Blowup) ---

inductive bimerge_post<T> = bimerge_post(usize, usize, usize, bool, T);

pred BimergeOddRel<T>(
    len: usize, len_div_2: usize, rlen: usize,
    l: usize, r: usize, lr: usize, rr: usize,
    l_fin: usize, r_fin: usize, fwd_len: usize, ln_fin: bool, mid_fin: T,
    L: list<T>, R: list<T>
) =
    0 <= l_fin &*& l_fin <= len_div_2 &*& 0 <= r_fin &*& r_fin <= rlen &*&
    fwd_len == (if len % 2 == 0 { len_div_2 } else { len_div_2 + 1 }) &*&
    fwd_len + len_div_2 == len &*&
    if len % 2 == 0 {
        l_fin == l &*& r_fin == r
    } else if ln_fin {
        l_fin == l + 1 &*& r_fin == r &*& l < len_div_2 - lr &*& l < len_div_2 &*& mid_fin == nth(l, L)
    } else {
        l_fin == l &*& r_fin == r + 1 &*& r < rlen &*& mid_fin == nth(r, R) &*&
        (std::mem::size_of::<T>() == 0 || l >= len_div_2 - lr)
    };

pred BimergeCounts(l: usize, r: usize, lr: usize, rr: usize;) = true;

pred WrapAdd1Res<T>(p: *T, res: *T) = res == ptr_wrap_add1(p);

pred MergeUpRes<T>(is_l: bool, ls: *T, rs: *T, vl: T, vr: T, r0: *T, r1: *T, out: T) =
    if is_l {
        r0 == ls + 1 &*& r1 == rs &*& out == vl
    } else {
        r0 == ls &*& r1 == rs + 1 &*& out == vr
    };

pred MergeDownRes<T>(is_l: bool, ls: *T, rs: *T, vl: T, vr: T, r0: *T, r1: *T, out: T) =
    if is_l {
        r0 == ls &*& r1 == ptr_wrap_sub1(rs) &*& out == vr
    } else {
        r0 == ptr_wrap_sub1(ls) &*& r1 == rs &*& out == vl
    };

pred BimergeRevPtrs<T>(src: *T, len_div_2: usize, rlen: usize, lr: usize, rr: usize, left_rev: *T, right_rev: *T) =
    left_rev == (if lr < len_div_2 { src + (len_div_2 - 1 - lr) } else { ptr_wrap_sub1(src) }) &*&
    right_rev == (if rr < rlen { src + len_div_2 + (rlen - 1 - rr) } else { ptr_wrap_sub1(src + len_div_2) });

lem bimerge_rev_ptrs_get<T>(src: *T, len_div_2: usize, rlen: usize, lr: usize, rr: usize, left_rev: *T, right_rev: *T)
    req BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev) &*&
        lr < len_div_2 &*& rr < rlen;
    ens BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev) &*&
        left_rev == src + (len_div_2 - 1 - lr) &*&
        right_rev == src + len_div_2 + (rlen - 1 - rr);
{
    open BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev);
    close BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev);
}

lem bimerge_rev_ptrs_step<T>(
    src: *T,
    len_div_2: usize,
    rlen: usize,
    lr: usize,
    rr: usize,
    left_rev: *T,
    right_rev: *T,
    is_l_dn: bool,
    left_rev1: *T,
    right_rev1: *T
)
    req BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev) &*&
        0 <= lr &*& lr < len_div_2 &*& 0 <= rr &*& rr < rlen &*&
        std::mem::size_of::<T>() <= isize::MAX &*&
        0 <= src as usize &*& src as usize + len_div_2 * std::mem::size_of::<T>() <= usize::MAX &*&
        len_div_2 * std::mem::size_of::<T>() <= isize::MAX &*&
        0 <= (src + len_div_2) as usize &*& (src + len_div_2) as usize + rlen * std::mem::size_of::<T>() <= usize::MAX &*&
        rlen * std::mem::size_of::<T>() <= isize::MAX &*&
        (if is_l_dn {
            left_rev1 == left_rev && right_rev1 == ptr_wrap_sub1(right_rev)
        } else {
            left_rev1 == ptr_wrap_sub1(left_rev) && right_rev1 == right_rev
        });
    ens BimergeRevPtrs::<T>(
            src, len_div_2, rlen,
            if is_l_dn { lr } else { lr + 1 },
            if is_l_dn { rr + 1 } else { rr },
            left_rev1, right_rev1
        );
{
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    mul_mono_l(0, len_div_2, std::mem::size_of::<T>());
    mul_mono_l(0, rlen, std::mem::size_of::<T>());
    open BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev);
    if is_l_dn {
        if rr + 1 < rlen {
            mul_mono_l(rlen - 1 - rr, rlen, std::mem::size_of::<T>());
            ptr_wrap_sub1_inbounds(src + len_div_2, rlen - 1 - rr);
        }
    } else {
        if lr + 1 < len_div_2 {
            mul_mono_l(len_div_2 - 1 - lr, len_div_2, std::mem::size_of::<T>());
            ptr_wrap_sub1_inbounds(src, len_div_2 - 1 - lr);
        }
    }
    close BimergeRevPtrs::<T>(
        src, len_div_2, rlen,
        if is_l_dn { lr } else { lr + 1 },
        if is_l_dn { rr + 1 } else { rr },
        left_rev1, right_rev1
    );
}

lem bimerge_rev_ptrs_bounds<T>(src: *T, len_div_2: usize, rlen: usize, lr: usize, rr: usize, left_rev: *T, right_rev: *T)
    req BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev) &*&
        0 <= lr &*& lr <= len_div_2 &*& 0 <= rr &*& rr <= rlen &*&
        std::mem::size_of::<T>() <= isize::MAX &*&
        0 <= src as usize &*& src as usize + len_div_2 * std::mem::size_of::<T>() <= usize::MAX &*&
        len_div_2 * std::mem::size_of::<T>() <= isize::MAX &*&
        0 <= (src + len_div_2) as usize &*& (src + len_div_2) as usize + rlen * std::mem::size_of::<T>() <= usize::MAX &*&
        rlen * std::mem::size_of::<T>() <= isize::MAX;
    ens BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev) &*&
        0 <= left_rev as usize &*& left_rev as usize <= usize::MAX &*&
        0 <= right_rev as usize &*& right_rev as usize <= usize::MAX;
{
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    mul_mono_l(0, len_div_2, std::mem::size_of::<T>());
    mul_mono_l(0, rlen, std::mem::size_of::<T>());
    open BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev);
    if lr < len_div_2 {
        mul_mono_l(0, len_div_2 - 1 - lr, std::mem::size_of::<T>());
        mul_mono_l(len_div_2 - 1 - lr, len_div_2, std::mem::size_of::<T>());
    }
    if rr < rlen {
        mul_mono_l(0, rlen - 1 - rr, std::mem::size_of::<T>());
        mul_mono_l(rlen - 1 - rr, rlen, std::mem::size_of::<T>());
    }
    close BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev);
}

lem bimerge_rev_ptrs_finish<T>(src: *T, len_div_2: usize, rlen: usize, lr: usize, rr: usize, left_rev: *T, right_rev: *T, left_end: *T, right_end: *T)
    req BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev) &*&
        WrapAdd1Res::<T>(left_rev, left_end) &*&
        WrapAdd1Res::<T>(right_rev, right_end) &*&
        0 <= lr &*& lr <= len_div_2 &*& 0 <= rr &*& rr <= rlen &*&
        std::mem::size_of::<T>() <= isize::MAX &*&
        0 <= src as usize &*& src as usize + len_div_2 * std::mem::size_of::<T>() <= usize::MAX &*&
        len_div_2 * std::mem::size_of::<T>() <= isize::MAX &*&
        0 <= (src + len_div_2) as usize &*& (src + len_div_2) as usize + rlen * std::mem::size_of::<T>() <= usize::MAX &*&
        rlen * std::mem::size_of::<T>() <= isize::MAX;
    ens left_end == src + (len_div_2 - lr) &*&
        right_end == src + len_div_2 + (rlen - rr);
{
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    mul_mono_l(0, len_div_2, std::mem::size_of::<T>());
    mul_mono_l(0, rlen, std::mem::size_of::<T>());
    open BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, left_rev, right_rev);
    open WrapAdd1Res::<T>(left_rev, left_end);
    open WrapAdd1Res::<T>(right_rev, right_end);
    if lr < len_div_2 {
        mul_mono_l(len_div_2 - lr, len_div_2, std::mem::size_of::<T>());
        ptr_wrap_add1_inbounds(src, len_div_2 - 1 - lr);
    } else {
        ptr_wrap_add1_sub1(src);
    }
    if rr < rlen {
        mul_mono_l(rlen - rr, rlen, std::mem::size_of::<T>());
        ptr_wrap_add1_inbounds(src + len_div_2, rlen - 1 - rr);
    } else {
        ptr_wrap_add1_sub1(src + len_div_2);
    }
}

pred BimergeFwdInv<T>(
    lt_opt: option<fix(T, T, bool)>,
    L: list<T>,
    R: list<T>,
    fwd: list<T>,
    k: usize,
    l: usize,
    r: usize
) =
    0 <= l &*& l <= length(L) &*& 0 <= r &*& r <= length(R) &*& l + r == k &*&
    length(fwd) == k &*&
    is_perm(fwd, append(take(l, L), take(r, R))) == true &*&
    match lt_opt {
        none => true,
        some(lt) =>
            sorted_by(lt, L) == true &*& sorted_by(lt, R) == true &*&
            sorted_by(lt, fwd) == true &*&
            (k == 0 || (l > 0 && nth(k - 1, fwd) == nth(l - 1, L)) || (r > 0 && nth(k - 1, fwd) == nth(r - 1, R))) &*&
            (k == 0 || l >= length(L) || !lt(nth(l, L), nth(k - 1, fwd))) &*&
            (k == 0 || r >= length(R) || !lt(nth(r, R), nth(k - 1, fwd))) &*&
            (l == 0 || r >= length(R) || !lt(nth(r, R), nth(l - 1, L))) &*&
            (r == 0 || l >= length(L) || lt(nth(r - 1, R), nth(l, L)) == true)
    };

pred BimergeBwdInv<T>(
    lt_opt: option<fix(T, T, bool)>,
    L: list<T>,
    R: list<T>,
    bwd: list<T>,
    k: usize,
    lr: usize,
    rr: usize
) =
    0 <= lr &*& lr <= length(L) &*& 0 <= rr &*& rr <= length(R) &*& lr + rr == k &*&
    length(bwd) == k &*&
    is_perm(bwd, append(drop(length(L) - lr, L), drop(length(R) - rr, R))) == true &*&
    match lt_opt {
        none => true,
        some(lt) =>
            sorted_by(lt, L) == true &*& sorted_by(lt, R) == true &*&
            sorted_by(lt, bwd) == true &*&
            (k == 0 || (lr > 0 && head(bwd) == nth(length(L) - lr, L)) || (rr > 0 && head(bwd) == nth(length(R) - rr, R))) &*&
            (k == 0 || lr >= length(L) || !lt(head(bwd), nth(length(L) - 1 - lr, L))) &*&
            (k == 0 || rr >= length(R) || !lt(head(bwd), nth(length(R) - 1 - rr, R))) &*&
            (rr == 0 || lr >= length(L) || !lt(nth(length(R) - rr, R), nth(length(L) - 1 - lr, L))) &*&
            (lr == 0 || rr >= length(R) || lt(nth(length(R) - 1 - rr, R), nth(length(L) - lr, L)) == true)
    };

lem bimerge_fwd_step<T, F>(
    t: thread_id_t,
    f: F,
    lt_opt: option<fix(T, T, bool)>,
    L: list<T>,
    R: list<T>,
    fwd: list<T>,
    k: usize,
    l: usize,
    r: usize,
    is_l_up: bool,
    out: T
)
    req BimergeFwdInv::<T>(lt_opt, L, R, fwd, k, l, r) &*&
        IsLess::<T, F>(t, f, lt_opt) &*&
        l < length(L) &*& r < length(R) &*&
        IsLessFreezeRes::<T>(lt_opt, nth(r, R), nth(l, L), !is_l_up) &*&
        out == (if is_l_up { nth(l, L) } else { nth(r, R) });
    ens BimergeFwdInv::<T>(
            lt_opt, L, R, append(fwd, [out]), k + 1,
            if is_l_up { l + 1 } else { l },
            if is_l_up { r } else { r + 1 }
        ) &*&
        IsLess::<T, F>(t, f, lt_opt);
{
    open BimergeFwdInv::<T>(lt_opt, L, R, fwd, k, l, r);
    match fwd { nil => {} cons(fh, ft) => {} }
    if is_l_up {
        bimerge_perm_step_fwd_l(fwd, l, r, L, R);
    } else {
        bimerge_perm_step_fwd_r(fwd, l, r, L, R);
    }
    match lt_opt {
        none => {
            is_less_freeze_res_drop::<T>();
        }
        some(lt) => {
            is_less_freeze_res_elim::<T>(lt);
            open IsLess::<T, F>(t, f, some(lt));
            if is_l_up {
                sorted_by_snoc(lt, fwd, nth(l, L));
                nth_append_r(fwd, [nth(l, L)], 0);
                if l + 1 < length(L) {
                    sorted_by_nth(lt, L, l, l + 1);
                    if r > 0 {
                        swo_lt_le(lt, nth(r - 1, R), nth(l, L), nth(l + 1, L));
                    }
                }
            } else {
                sorted_by_snoc(lt, fwd, nth(r, R));
                nth_append_r(fwd, [nth(r, R)], 0);
                swo_asym(lt, nth(r, R), nth(l, L));
                if r + 1 < length(R) {
                    sorted_by_nth(lt, R, r, r + 1);
                    if l > 0 {
                        swo_neg_trans(lt, nth(r + 1, R), nth(r, R), nth(l - 1, L));
                    }
                }
            }
            close IsLess::<T, F>(t, f, some(lt));
        }
    }
    close BimergeFwdInv::<T>(
        lt_opt, L, R, append(fwd, [out]), k + 1,
        if is_l_up { l + 1 } else { l },
        if is_l_up { r } else { r + 1 }
    );
}

lem bimerge_bwd_step<T, F>(
    t: thread_id_t,
    f: F,
    lt_opt: option<fix(T, T, bool)>,
    L: list<T>,
    R: list<T>,
    bwd: list<T>,
    k: usize,
    lr: usize,
    rr: usize,
    is_l_dn: bool,
    out: T
)
    req BimergeBwdInv::<T>(lt_opt, L, R, bwd, k, lr, rr) &*&
        IsLess::<T, F>(t, f, lt_opt) &*&
        lr < length(L) &*& rr < length(R) &*&
        IsLessFreezeRes::<T>(lt_opt, nth(length(R) - 1 - rr, R), nth(length(L) - 1 - lr, L), !is_l_dn) &*&
        out == (if is_l_dn { nth(length(R) - 1 - rr, R) } else { nth(length(L) - 1 - lr, L) });
    ens BimergeBwdInv::<T>(
            lt_opt, L, R, cons(out, bwd), k + 1,
            if is_l_dn { lr } else { lr + 1 },
            if is_l_dn { rr + 1 } else { rr }
        ) &*&
        IsLess::<T, F>(t, f, lt_opt);
{
    open BimergeBwdInv::<T>(lt_opt, L, R, bwd, k, lr, rr);
    match bwd { nil => {} cons(bh, bt) => {} }
    let l_idx = length(L) - 1 - lr;
    let r_idx = length(R) - 1 - rr;
    if is_l_dn {
        bimerge_perm_step_bwd_r(bwd, lr, rr, L, R);
    } else {
        bimerge_perm_step_bwd_l(bwd, lr, rr, L, R);
    }
    match lt_opt {
        none => {
            is_less_freeze_res_drop::<T>();
        }
        some(lt) => {
            is_less_freeze_res_elim::<T>(lt);
            open IsLess::<T, F>(t, f, some(lt));
            if is_l_dn {
                if rr + 1 < length(R) {
                    sorted_by_nth(lt, R, r_idx - 1, r_idx);
                    if lr > 0 {
                        swo_le_lt(lt, nth(r_idx - 1, R), nth(r_idx, R), nth(length(L) - lr, L));
                    }
                }
            } else {
                swo_asym(lt, nth(r_idx, R), nth(l_idx, L));
                if lr + 1 < length(L) {
                    sorted_by_nth(lt, L, l_idx - 1, l_idx);
                    if rr > 0 {
                        swo_neg_trans(lt, nth(length(R) - rr, R), nth(l_idx, L), nth(l_idx - 1, L));
                    }
                }
            }
            close IsLess::<T, F>(t, f, some(lt));
        }
    }
    close BimergeBwdInv::<T>(
        lt_opt, L, R, cons(out, bwd), k + 1,
        if is_l_dn { lr } else { lr + 1 },
        if is_l_dn { rr + 1 } else { rr }
    );
}

lem bimerge_fwd_step_res<T, F>(
    t: thread_id_t,
    f: F,
    lt_opt: option<fix(T, T, bool)>,
    src: *T,
    len_div_2: usize,
    L: list<T>,
    R: list<T>,
    fwd: list<T>,
    k: usize,
    l: usize,
    r: usize,
    is_l_up: bool,
    r0: *T,
    r1: *T,
    out_up: T
) -> pair<usize, usize>
    req BimergeFwdInv::<T>(lt_opt, L, R, fwd, k, l, r) &*&
        IsLess::<T, F>(t, f, lt_opt) &*&
        0 <= l &*& l <= k &*& 0 <= r &*& r <= k &*& l + r == k &*&
        length(L) == len_div_2 &*& l < len_div_2 &*& r < length(R) &*&
        IsLessFreezeRes::<T>(lt_opt, nth(r, R), nth(l, L), !is_l_up) &*&
        MergeUpRes::<T>(is_l_up, src + l, src + len_div_2 + r, nth(l, L), nth(r, R), r0, r1, out_up);
    ens BimergeFwdInv::<T>(lt_opt, L, R, append(fwd, [out_up]), k + 1, fst(result), snd(result)) &*&
        IsLess::<T, F>(t, f, lt_opt) &*&
        0 <= fst(result) &*& fst(result) <= k + 1 &*&
        0 <= snd(result) &*& snd(result) <= k + 1 &*&
        fst(result) + snd(result) == k + 1 &*&
        r0 == src + fst(result) &*&
        r1 == src + len_div_2 + snd(result);
{
    open MergeUpRes::<T>(is_l_up, src + l, src + len_div_2 + r, nth(l, L), nth(r, R), r0, r1, out_up);
    bimerge_fwd_step(t, f, lt_opt, L, R, fwd, k, l, r, is_l_up, out_up);
    if is_l_up {
        assert (r0 as pointer) == ((src + (l + 1)) as pointer);
        return pair(l + 1, r);
    } else {
        assert (r1 as pointer) == ((src + len_div_2 + (r + 1)) as pointer);
        return pair(l, r + 1);
    }
}

lem bimerge_bwd_step_res<T, F>(
    t: thread_id_t,
    f: F,
    lt_opt: option<fix(T, T, bool)>,
    src: *T,
    len_div_2: usize,
    rlen: usize,
    L: list<T>,
    R: list<T>,
    bwd: list<T>,
    k: usize,
    lr: usize,
    rr: usize,
    old_lr: *T,
    old_rr: *T,
    is_l_dn: bool,
    r0: *T,
    r1: *T,
    out_dn: T
) -> pair<usize, usize>
    req BimergeBwdInv::<T>(lt_opt, L, R, bwd, k, lr, rr) &*&
        BimergeRevPtrs::<T>(src, len_div_2, rlen, lr, rr, old_lr, old_rr) &*&
        IsLess::<T, F>(t, f, lt_opt) &*&
        0 <= lr &*& lr <= k &*& 0 <= rr &*& rr <= k &*& lr + rr == k &*&
        length(L) == len_div_2 &*& length(R) == rlen &*&
        lr < len_div_2 &*& rr < rlen &*&
        std::mem::size_of::<T>() <= isize::MAX &*&
        0 <= src as usize &*& src as usize + len_div_2 * std::mem::size_of::<T>() <= usize::MAX &*&
        len_div_2 * std::mem::size_of::<T>() <= isize::MAX &*&
        0 <= (src + len_div_2) as usize &*& (src + len_div_2) as usize + rlen * std::mem::size_of::<T>() <= usize::MAX &*&
        rlen * std::mem::size_of::<T>() <= isize::MAX &*&
        IsLessFreezeRes::<T>(lt_opt, nth(rlen - 1 - rr, R), nth(len_div_2 - 1 - lr, L), !is_l_dn) &*&
        MergeDownRes::<T>(is_l_dn, old_lr, old_rr, nth(len_div_2 - 1 - lr, L), nth(rlen - 1 - rr, R), r0, r1, out_dn);
    ens BimergeBwdInv::<T>(lt_opt, L, R, cons(out_dn, bwd), k + 1, fst(result), snd(result)) &*&
        BimergeRevPtrs::<T>(src, len_div_2, rlen, fst(result), snd(result), r0, r1) &*&
        IsLess::<T, F>(t, f, lt_opt) &*&
        0 <= fst(result) &*& fst(result) <= k + 1 &*&
        0 <= snd(result) &*& snd(result) <= k + 1 &*&
        fst(result) + snd(result) == k + 1;
{
    open MergeDownRes::<T>(is_l_dn, old_lr, old_rr, nth(len_div_2 - 1 - lr, L), nth(rlen - 1 - rr, R), r0, r1, out_dn);
    bimerge_rev_ptrs_step(src, len_div_2, rlen, lr, rr, old_lr, old_rr, is_l_dn, r0, r1);
    bimerge_bwd_step(t, f, lt_opt, L, R, bwd, k, lr, rr, is_l_dn, out_dn);
    if is_l_dn {
        return pair(lr, rr + 1);
    } else {
        return pair(lr + 1, rr);
    }
}

lem bimerge_check_converge<T, F>(
    t: thread_id_t,
    f: F,
    lt_opt: option<fix(T, T, bool)>,
    L: list<T>,
    R: list<T>,
    fwd: list<T>,
    bwd: list<T>,
    l: usize,
    r: usize,
    lr: usize,
    rr: usize
)
    req BimergeFwdInv::<T>(lt_opt, L, R, fwd, length(L), l, r) &*&
        BimergeBwdInv::<T>(lt_opt, L, R, bwd, length(L), lr, rr) &*&
        IsLess::<T, F>(t, f, lt_opt) &*&
        length(L) >= 1 &*& length(L) <= length(R) &*& length(R) <= length(L) + 1;
    ens BimergeFwdInv::<T>(lt_opt, L, R, fwd, length(L), l, r) &*&
        BimergeBwdInv::<T>(lt_opt, L, R, bwd, length(L), lr, rr) &*&
        IsLess::<T, F>(t, f, lt_opt) &*&
        match lt_opt {
            none => true,
            some(lt) => l + lr <= length(L) &*& r + rr <= length(R)
        };
{
    open BimergeFwdInv::<T>(lt_opt, L, R, fwd, length(L), l, r);
    open BimergeBwdInv::<T>(lt_opt, L, R, bwd, length(L), lr, rr);
    match lt_opt {
        none => {}
        some(lt) => {
            open IsLess::<T, F>(t, f, some(lt));
            bimerge_converge(lt, L, R, l, r, lr, rr);
            close IsLess::<T, F>(t, f, some(lt));
        }
    }
    close BimergeFwdInv::<T>(lt_opt, L, R, fwd, length(L), l, r);
    close BimergeBwdInv::<T>(lt_opt, L, R, bwd, length(L), lr, rr);
}

lem bimerge_finish_even<T, F>(
    t: thread_id_t,
    f: F,
    lt_opt: option<fix(T, T, bool)>,
    L: list<T>,
    R: list<T>,
    fwd: list<T>,
    bwd: list<T>,
    l: usize,
    r: usize,
    lr: usize,
    rr: usize
)
    req BimergeFwdInv::<T>(lt_opt, L, R, fwd, length(L), l, r) &*&
        BimergeBwdInv::<T>(lt_opt, L, R, bwd, length(L), lr, rr) &*&
        IsLess::<T, F>(t, f, lt_opt) &*&
        length(L) >= 1 &*& length(R) == length(L) &*&
        l + lr == length(L) &*& r + rr == length(R);
    ens IsLess::<T, F>(t, f, lt_opt) &*&
        is_perm(append(fwd, bwd), append(L, R)) == true &*&
        match lt_opt {
            none => true,
            some(lt) => sorted_by(lt, append(fwd, bwd)) == true
        };
{
    open BimergeFwdInv::<T>(lt_opt, L, R, fwd, length(L), l, r);
    open BimergeBwdInv::<T>(lt_opt, L, R, bwd, length(L), lr, rr);
    bimerge_final_perm(fwd, bwd, l, r, L, R);
    match lt_opt {
        none => {}
        some(lt) => {
            open IsLess::<T, F>(t, f, some(lt));
            bimerge_even_join_sorted(lt, L, R, fwd, bwd, l, r, lr, rr);
            close IsLess::<T, F>(t, f, some(lt));
        }
    }
}

lem bimerge_finish_odd<T, F>(
    t: thread_id_t,
    f: F,
    lt_opt: option<fix(T, T, bool)>,
    L: list<T>,
    R: list<T>,
    fwd_pre: list<T>,
    mid_val: T,
    bwd: list<T>,
    l: usize,
    r: usize,
    lr: usize,
    rr: usize,
    left_nonempty: bool
)
    req BimergeFwdInv::<T>(lt_opt, L, R, fwd_pre, length(L), l, r) &*&
        BimergeBwdInv::<T>(lt_opt, L, R, bwd, length(L), lr, rr) &*&
        IsLess::<T, F>(t, f, lt_opt) &*&
        length(L) >= 1 &*& length(R) == length(L) + 1 &*&
        (if left_nonempty {
            l < length(L) && l + 1 + lr == length(L) && r + rr == length(R) && mid_val == nth(l, L)
        } else {
            r < length(R) && l + lr == length(L) && r + 1 + rr == length(R) && mid_val == nth(r, R)
        });
    ens IsLess::<T, F>(t, f, lt_opt) &*&
        is_perm(append(append(fwd_pre, [mid_val]), bwd), append(L, R)) == true &*&
        match lt_opt {
            none => true,
            some(lt) => sorted_by(lt, append(append(fwd_pre, [mid_val]), bwd)) == true
        };
{
    open BimergeFwdInv::<T>(lt_opt, L, R, fwd_pre, length(L), l, r);
    open BimergeBwdInv::<T>(lt_opt, L, R, bwd, length(L), lr, rr);
    let fwd_all = append(fwd_pre, [mid_val]);
    if left_nonempty {
        bimerge_perm_step_fwd_l(fwd_pre, l, r, L, R);
        bimerge_final_perm(fwd_all, bwd, l + 1, r, L, R);
    } else {
        bimerge_perm_step_fwd_r(fwd_pre, l, r, L, R);
        bimerge_final_perm(fwd_all, bwd, l, r + 1, L, R);
    }
    match lt_opt {
        none => {}
        some(lt) => {
            open IsLess::<T, F>(t, f, some(lt));
            sorted_by_snoc(lt, fwd_pre, mid_val);
            nth_append_r(fwd_pre, [mid_val], 0);
            sorted_by_append(lt, fwd_all, bwd);
            close IsLess::<T, F>(t, f, some(lt));
        }
    }
}

lem bimerge_panic_unreachable<T>(
    lt: fix(T, T, bool),
    src: *T,
    len: usize,
    len_div_2: usize,
    rlen: usize,
    l: usize,
    r: usize,
    lr: usize,
    rr: usize,
    l_fin: usize,
    r_fin: usize,
    fwd_len: usize,
    ln_fin: bool,
    mid_fin: T,
    L: list<T>,
    R: list<T>,
    left: *T,
    left_end: *T,
    right: *T,
    right_end: *T
)
    req BimergeOddRel::<T>(len, len_div_2, rlen, l, r, lr, rr, l_fin, r_fin, fwd_len, ln_fin, mid_fin, L, R) &*&
        len >= 2 &*& len_div_2 == len / 2 &*& rlen == len - len_div_2 &*&
        l + r == len_div_2 &*& lr + rr == len_div_2 &*&
        l + lr <= len_div_2 &*& r + rr <= rlen &*&
        left == src + l_fin &*& left_end == src + (len_div_2 - lr) &*&
        right == src + len_div_2 + r_fin &*& right_end == src + len_div_2 + (rlen - rr) &*&
        (left != left_end || right != right_end);
    ens false;
{
    open BimergeOddRel::<T>(len, len_div_2, rlen, l, r, lr, rr, l_fin, r_fin, fwd_len, ln_fin, mid_fin, L, R);
}

lem bimerge_post_finish<T, F>(
    t: thread_id_t,
    f: F,
    lt_opt: option<fix(T, T, bool)>,
    fv: real,
    src: *T,
    dst_base: *T,
    len: usize,
    len_div_2: usize,
    rlen: usize,
    vs: list<T>,
    L: list<T>,
    R: list<T>,
    fwd: list<T>,
    bwd: list<T>,
    l: usize,
    r: usize,
    lr: usize,
    rr: usize,
    l_fin: usize,
    r_fin: usize,
    fwd_len: usize,
    ln_fin: bool,
    mid_fin: T,
    left: *T,
    left_end: *T,
    right: *T,
    right_end: *T
)
    req len >= 2 &*& len_div_2 == len / 2 &*& rlen == len - len_div_2 &*&
        length(vs) == len &*& L == take(len_div_2, vs) &*& R == drop(len_div_2, vs) &*&
        length(L) == len_div_2 &*& length(R) == rlen &*&
        len_div_2 <= rlen &*& rlen <= len_div_2 + 1 &*&
        0 <= lr &*& lr <= len_div_2 &*& 0 <= rr &*& rr <= rlen &*&
        left == src + l_fin &*& left_end == src + (len_div_2 - lr) &*&
        right == src + len_div_2 + r_fin &*& right_end == src + len_div_2 + (rlen - rr) &*&
        left == left_end &*& right == right_end &*&
        BimergeOddRel::<T>(len, len_div_2, rlen, l, r, lr, rr, l_fin, r_fin, fwd_len, ln_fin, mid_fin, L, R) &*&
        [fv]src[..len_div_2] |-> ?sL &*&
        [fv](src + len_div_2)[..rlen] |-> ?sR &*&
        ((sL == L && sR == R) || (std::mem::size_of::<T>() == 0 && sL == R && sR == L)) &*&
        foreach(vs, own::<T>(t)) &*&
        dst_base[..fwd_len] |-> ?dF &*&
        (dst_base + fwd_len)[..len_div_2] |-> ?dB &*&
        (std::mem::size_of::<T>() == 0 || (dF == (if len % 2 == 0 { fwd } else { append(fwd, [mid_fin]) }) && dB == bwd)) &*&
        BimergeFwdInv::<T>(lt_opt, L, R, fwd, len_div_2, l, r) &*&
        BimergeBwdInv::<T>(lt_opt, L, R, bwd, len_div_2, lr, rr) &*&
        IsLess::<T, F>(t, f, lt_opt);
    ens [fv]src[..len] |-> vs &*&
        dst_base[..len] |-> ?out &*&
        foreach(out, own::<T>(t)) &*&
        is_perm(out, vs) == true &*&
        IsLess::<T, F>(t, f, lt_opt) &*&
        match lt_opt {
            none => true,
            some(lt) => sorted_by(lt, out) == true
        };
{
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    open BimergeOddRel::<T>(len, len_div_2, rlen, l, r, lr, rr, l_fin, r_fin, fwd_len, ln_fin, mid_fin, L, R);
    if std::mem::size_of::<T>() == 0 {
        array_join_f(1, dst_base, fwd_len, len_div_2);
        assert dst_base[..len] |-> ?out_zst;
        array_nth_split(dst_base, 0);
        assert *dst_base |-> ?z0;
        zst_array_all_eq_n(dst_base + 1, len - 1, dst_base);
        zst_two_arrays_all_eq(src, len_div_2, src + len_div_2, rlen, dst_base);
        array_nth_join(dst_base, 0);
        list_split_at(0, out_zst);
        array_join_f(fv, src, len_div_2, rlen);
        assert [fv]src[..len] |-> ?src_zst;
        open BimergeFwdInv::<T>(lt_opt, L, R, fwd, len_div_2, l, r);
        open BimergeBwdInv::<T>(lt_opt, L, R, bwd, len_div_2, lr, rr);
        all_eq_append(z0, L, R);
        append_take_drop_n(vs, len_div_2);
        all_eq_append(z0, R, L);
        all_eq_eq(z0, out_zst, vs);
        all_eq_eq(z0, src_zst, vs);
        is_perm_refl(vs);
        match lt_opt {
            none => {}
            some(lt) => {
                open IsLess::<T, F>(t, f, some(lt));
                all_eq_sorted_by(lt, z0, vs);
                close IsLess::<T, F>(t, f, some(lt));
            }
        }
    } else {
        assert sL == L &*& sR == R &*& dB == bwd;
        mul_mono_l(1, len_div_2, std::mem::size_of::<T>());
        mul_mono_l(1, fwd_len, std::mem::size_of::<T>());
        array_join_f(fv, src, len_div_2, rlen);
        append_take_drop_n(vs, len_div_2);
        let fwd_all = if len % 2 == 0 { fwd } else { append(fwd, [mid_fin]) };
        array_join_f(1, dst_base, fwd_len, len_div_2);
        if l_fin < len_div_2 - lr {
            mul_mono_l(1, len_div_2 - lr - l_fin, std::mem::size_of::<T>());
        }
        if l_fin > len_div_2 - lr {
            mul_mono_l(1, l_fin - (len_div_2 - lr), std::mem::size_of::<T>());
        }
        if r_fin < rlen - rr {
            mul_mono_l(1, rlen - rr - r_fin, std::mem::size_of::<T>());
        }
        if r_fin > rlen - rr {
            mul_mono_l(1, r_fin - (rlen - rr), std::mem::size_of::<T>());
        }
        assert l_fin == len_div_2 - lr &*& r_fin == rlen - rr;
        if len % 2 == 0 {
            bimerge_finish_even(t, f, lt_opt, L, R, fwd_all, bwd, l, r, lr, rr);
        } else {
            bimerge_finish_odd(t, f, lt_opt, L, R, fwd, mid_fin, bwd, l, r, lr, rr, ln_fin);
        }
        foreach_perm(vs, append(fwd_all, bwd), own::<T>(t));
    }
}

lem ptr_add_aligned_list<T>(xs: list<i32>, p: *T)
    req p != 0 &*& p as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= p as usize &*&
        p as usize + length(xs) * std::mem::size_of::<T>() <= usize::MAX;
    ens (p + length(xs)) != 0 &*& (p + length(xs)) as usize % std::mem::align_of::<T>() == 0;
{
    match xs {
        nil => {
            assert (p + 0) as pointer == p as pointer;
        }
        cons(x, xs0) => {
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            size_align::<T>();
            let a = std::mem::align_of::<T>();
            let sz = std::mem::size_of::<T>();
            mul_mono_l(1, length(xs), sz);
            div_rem_nonneg(p as usize, a);
            div_rem_nonneg(sz, a);
            div_rem_nonneg_unique((p + 1) as usize, a, (p as usize) / a + sz / a, 0);
            if sz == 0 {
                assert (p + 1) as pointer == p as pointer;
            } else {
                assert (p + 1) as usize > 0;
            }
            ptr_add_1_assoc(p, length(xs0));
            ptr_add_aligned_list::<T>(xs0, p + 1);
        }
    }
}

lem ptr_add_aligned<T>(p: *T, k: usize)
    req p != 0 &*& p as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= p as usize &*& 0 <= k &*&
        p as usize + k * std::mem::size_of::<T>() <= usize::MAX;
    ens (p + k) != 0 &*& (p + k) as usize % std::mem::align_of::<T>() == 0;
{
    ptr_add_aligned_list::<T>(repeat(nat_of_int(k), 0), p);
}

lem array__to_u8s_uninit<T>(p: *T, n: usize)
    req p[..n] |-?-> _ &*& 0 <= n &*&
        p as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= p as usize &*& p as usize + n * std::mem::size_of::<T>() <= usize::MAX &*&
        n * std::mem::size_of::<T>() <= isize::MAX;
    ens (p as *u8)[..n * std::mem::size_of::<T>()] |-?-> _;
{
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    size_align::<T>();
    if n == 0 {
        open array_(p, 0, _);
        close array_(p as *u8, 0, nil);
    } else {
        open array_(p, n, _);
        to_u8s_::<T>(p);
        mul_mono_l(1, n, std::mem::size_of::<T>());
        div_rem_nonneg(p as usize, std::mem::align_of::<T>());
        div_rem_nonneg(std::mem::size_of::<T>(), std::mem::align_of::<T>());
        let a = std::mem::align_of::<T>();
        div_rem_nonneg_unique((p + 1) as usize, a, (p as usize) / a + std::mem::size_of::<T>() / a, 0);
        array__to_u8s_uninit::<T>(p + 1, n - 1);
        array__join(p as *u8);
    }
}

lem array_from_u8s_<U, T>(p: *U, elem: *T, n: usize)
    req (elem as *u8)[..n * std::mem::size_of::<T>()] |-?-> _ &*&
        (p as pointer) == (elem as pointer) &*&
        std::mem::size_of::<U>() == n * std::mem::size_of::<T>() &*&
        p as usize % std::mem::align_of::<U>() == 0;
    ens *p |-?-> _;
{
    assert (p as *u8)[..std::mem::size_of::<U>()] |-?-> _;
    from_u8s_::<U>(p);
}

@*/

pub mod slice {
    #[inline(always)]
    pub unsafe fn from_raw_parts_mut<'a, T>(data: *mut T, len: usize) -> &'a mut [T]
    /*@
    req data[..len] |-> ?vs &*& data != 0 &*&
        data as usize % std::mem::align_of::<T>() == 0 &*&
        len * std::mem::size_of::<T>() <= isize::MAX;
    @*/
    /*@
    ens data[..len] |-> vs &*&
        strip_pointer_metadata(result as pointer) as *T == data &*&
        result.len() == len;
    @*/
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        unsafe { core::slice::from_raw_parts_mut(data, len) }
    }

    #[inline(always)]
    pub unsafe fn from_raw_parts<'a, T>(data: *const T, len: usize) -> &'a [T]
    /*@
    req [?f]data[..len] |-> ?vs &*& data != 0 &*&
        data as usize % std::mem::align_of::<T>() == 0 &*&
        len * std::mem::size_of::<T>() <= isize::MAX;
    @*/
    /*@
    ens [f]data[..len] |-> vs &*&
        strip_pointer_metadata(result as pointer) as *T == data &*&
        result.len() == len;
    @*/
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        unsafe { core::slice::from_raw_parts(data, len) }
    }

    pub mod sort {
        pub mod shared {
            use core::marker::Freeze;

            #[unsafe(rustc_allow_lifetime_dependent_specialization)]
            pub(crate) trait FreezeMarker {}

            impl<T: Freeze> FreezeMarker for T {}

            pub(crate) mod smallsort;
        }
    }
}
