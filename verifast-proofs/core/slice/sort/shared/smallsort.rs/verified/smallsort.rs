//! This module contains a variety of sort implementations that are optimized for small lengths.

use crate::mem::{self, ManuallyDrop, MaybeUninit};
use crate::slice::sort::shared::FreezeMarker;
use crate::{hint, intrinsics, ptr, slice};

/*@

// === SHARED_SPEC_BEGIN ===
// Strict weak ordering witness (constructive, axiom-free via a single lemma function type;
// preserving `w: *_` lets callers construct `strict_weak_order` with `produce_lem_ptr_chunk`
// and cleanly exit the `produce_lem_ptr_chunk` scope after the sort call returns).
lem_type swo_witness<t>(lt: fix(t, t, bool)) = lem(x: t, y: t, z: t);
    req true;
    ens !lt(x, x) &*&
        (!(lt(x, y) && lt(y, z)) || lt(x, z)) &*&
        (!(!lt(x, y) && !lt(y, x) && !lt(y, z) && !lt(z, y)) || (!lt(x, z) && !lt(z, x)));

pred strict_weak_order<t>(lt: fix(t, t, bool), w: *_) =
    is_swo_witness::<t>(w, lt);

fix sorted_by<t>(lt: fix(t, t, bool), xs: list<t>) -> bool {
    match xs {
        nil => true,
        cons(x, xs0) =>
            match xs0 {
                nil => true,
                cons(y, ys0) => !lt(y, x) && sorted_by(lt, xs0)
            }
    }
}

// Multiset permutation defined via element removal so `is_perm(ys, xs)` needs no quantifier axioms.
fix remove_one<t>(v: t, xs: list<t>) -> option<list<t>> {
    match xs {
        nil => none,
        cons(x, xs0) =>
            if x == v {
                some(xs0)
            } else {
                match remove_one(v, xs0) {
                    none => none,
                    some(rest) => some(cons(x, rest))
                }
            }
    }
}

fix is_perm<t>(xs: list<t>, ys: list<t>) -> bool {
    match xs {
        nil => ys == nil,
        cons(x, xs0) =>
            match remove_one(x, ys) {
                none => false,
                some(ys0) => is_perm(xs0, ys0)
            }
    }
}

pred is_less_model<T, F>(f: F, lt: fix(T, T, bool));

pred comparator<T, F>(t: thread_id_t, is_less: *mut F, ord: option<fix(T, T, bool)>, swo_w: *_) =
    *is_less |-> ?f &*& <F>.own(t, f) &*&
    match ord {
        none => swo_w == 0 as *_,
        some(lt) => is_less_model::<T, F>(f, lt) &*& strict_weak_order::<T>(lt, swo_w)
    };
// === SHARED_SPEC_END ===

lem swo_asymm<t>(lt: fix(t, t, bool), x: t, y: t)
    req strict_weak_order::<t>(lt, ?swo_w) &*& lt(x, y) == true;
    ens strict_weak_order::<t>(lt, swo_w) &*& !lt(y, x);
{
    open strict_weak_order::<t>(lt, swo_w);
    assert is_swo_witness::<t>(?wf, lt);
    if lt(y, x) {
        wf(x, y, x);
    }
    close strict_weak_order::<t>(lt, swo_w);
}

lem swo_le_trans<t>(lt: fix(t, t, bool), x: t, y: t, z: t)
    req strict_weak_order::<t>(lt, ?swo_w) &*& !lt(y, x) &*& !lt(z, y);
    ens strict_weak_order::<t>(lt, swo_w) &*& !lt(z, x);
{
    open strict_weak_order::<t>(lt, swo_w);
    assert is_swo_witness::<t>(?wf, lt);
    if lt(z, x) {
        if lt(x, y) {
            wf(z, x, y);
        } else if lt(y, z) {
            wf(y, z, x);
        } else {
            wf(x, y, z);
        }
    }
    close strict_weak_order::<t>(lt, swo_w);
}

fix count_eq<t>(v: t, xs: list<t>) -> i32 {
    match xs {
        nil => 0,
        cons(x, xs0) => (if x == v { 1 } else { 0 }) + count_eq(v, xs0)
    }
}

fix update_list<t>(idx: i32, val: t, xs: list<t>) -> list<t> {
    match xs {
        nil => nil,
        cons(x, xs0) =>
            if idx == 0 {
                cons(val, xs0)
            } else {
                cons(x, update_list(idx - 1, val, xs0))
            }
    }
}

fix swap_list<t>(vs: list<t>, a: i32, b: i32) -> list<t> {
    update_list(b, nth(a, vs), update_list(a, nth(b, vs), vs))
}

fix swap_if_less_list<t>(lt: fix(t, t, bool), vs: list<t>, a: i32, b: i32) -> list<t> {
    if lt(nth(b, vs), nth(a, vs)) {
        swap_list(vs, a, b)
    } else {
        vs
    }
}

lem_auto(length(update_list(idx, val, xs))) length_update_list<t>(idx: i32, val: t, xs: list<t>)
    req true;
    ens length(update_list(idx, val, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if idx != 0 {
                length_update_list(idx - 1, val, xs0);
            }
        }
    }
}

lem nth_update_list<t>(i: i32, idx: i32, val: t, xs: list<t>)
    req 0 <= i &*& i < length(xs) &*& 0 <= idx &*& idx < length(xs);
    ens nth(i, update_list(idx, val, xs)) == (if i == idx { val } else { nth(i, xs) });
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if idx == 0 {
            } else if i == 0 {
            } else {
                nth_update_list(i - 1, idx - 1, val, xs0);
            }
        }
    }
}

lem update_list_id<t>(idx: i32, xs: list<t>)
    req 0 <= idx &*& idx < length(xs);
    ens update_list(idx, nth(idx, xs), xs) == xs;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if idx != 0 {
                update_list_id(idx - 1, xs0);
            }
        }
    }
}

lem update_list_twice<t>(idx: i32, v1: t, v2: t, xs: list<t>)
    req 0 <= idx &*& idx < length(xs);
    ens update_list(idx, v2, update_list(idx, v1, xs)) == update_list(idx, v2, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if idx != 0 {
                update_list_twice(idx - 1, v1, v2, xs0);
            }
        }
    }
}

lem update_list_comm<t>(i: i32, vi: t, j: i32, vj: t, xs: list<t>)
    req 0 <= i &*& i < length(xs) &*& 0 <= j &*& j < length(xs) &*& i != j;
    ens update_list(j, vj, update_list(i, vi, xs)) == update_list(i, vi, update_list(j, vj, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if i == 0 {
            } else if j == 0 {
            } else {
                update_list_comm(i - 1, vi, j - 1, vj, xs0);
            }
        }
    }
}

lem update_list_decomp<t>(idx: i32, val: t, xs: list<t>)
    req 0 <= idx &*& idx < length(xs);
    ens update_list(idx, val, xs) == append(take(idx, xs), cons(val, drop(idx + 1, xs)));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if idx != 0 {
                update_list_decomp(idx - 1, val, xs0);
            }
        }
    }
}

lem is_perm_refl<t>(xs: list<t>)
    req true;
    ens is_perm(xs, xs) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            is_perm_refl(xs0);
        }
    }
}

lem remove_one_comm<t>(a: t, b: t, ys: list<t>)
    req remove_one(a, ys) == some(?ys_a) &*& remove_one(b, ys_a) == some(?ys_ab);
    ens remove_one(b, ys) == some(?ys_b) &*& remove_one(a, ys_b) == some(ys_ab);
{
    match ys {
        nil => {}
        cons(y, ys0) => {
            if y == a {
                if y == b {
                } else {
                }
            } else {
                assert remove_one(a, ys0) == some(?ys0_a);
                if y == b {
                } else {
                    remove_one_comm(a, b, ys0);
                }
            }
        }
    }
}

lem is_perm_remove_one<t>(v: t, xs: list<t>, ys: list<t>)
    req is_perm(xs, ys) == true &*& remove_one(v, xs) == some(?xs0);
    ens remove_one(v, ys) == some(?ys0) &*& is_perm(xs0, ys0) == true;
{
    match xs {
        nil => {}
        cons(x, xs_rest) => {
            assert remove_one(x, ys) == some(?ys_rest);
            if x == v {
            } else {
                assert remove_one(v, xs_rest) == some(?xs_rest_v);
                is_perm_remove_one(v, xs_rest, ys_rest);
                remove_one_comm(x, v, ys);
            }
        }
    }
}

lem is_perm_trans<t>(xs: list<t>, ys: list<t>, zs: list<t>)
    req is_perm(xs, ys) == true &*& is_perm(ys, zs) == true;
    ens is_perm(xs, zs) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            assert remove_one(x, ys) == some(?ys0);
            is_perm_remove_one(x, ys, zs);
            assert remove_one(x, zs) == some(?zs0);
            is_perm_trans(xs0, ys0, zs0);
        }
    }
}

lem remove_one_append_l<t>(v: t, ys1: list<t>, ys2: list<t>)
    req remove_one(v, ys1) == some(?ys10);
    ens remove_one(v, append(ys1, ys2)) == some(append(ys10, ys2));
{
    match ys1 {
        nil => {}
        cons(y, ys1_rest) => {
            if y != v {
                remove_one_append_l(v, ys1_rest, ys2);
            }
        }
    }
}

lem is_perm_append<t>(xs1: list<t>, ys1: list<t>, xs2: list<t>, ys2: list<t>)
    req is_perm(xs1, ys1) == true &*& is_perm(xs2, ys2) == true;
    ens is_perm(append(xs1, xs2), append(ys1, ys2)) == true;
{
    match xs1 {
        nil => {}
        cons(x, xs10) => {
            assert remove_one(x, ys1) == some(?ys10);
            remove_one_append_l(x, ys1, ys2);
            is_perm_append(xs10, ys10, xs2, ys2);
        }
    }
}

lem is_perm_insert_removed<t>(x: t, ys: list<t>, ys0: list<t>, xs0: list<t>)
    req remove_one(x, ys) == some(ys0) &*& is_perm(ys0, xs0) == true;
    ens is_perm(ys, cons(x, xs0)) == true;
{
    match ys {
        nil => {}
        cons(y, ys_rest) => {
            if y == x {
            } else {
                assert remove_one(x, ys_rest) == some(?ys_rest0);
                assert remove_one(y, xs0) == some(?xs0_no_y);
                is_perm_insert_removed(x, ys_rest, ys_rest0, xs0_no_y);
            }
        }
    }
}

lem is_perm_symm<t>(xs: list<t>, ys: list<t>)
    req is_perm(xs, ys) == true;
    ens is_perm(ys, xs) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            assert remove_one(x, ys) == some(?ys0);
            is_perm_symm(xs0, ys0);
            is_perm_insert_removed(x, ys, ys0, xs0);
        }
    }
}

lem is_perm_move_to_front<t>(v: t, mid: list<t>, suffix: list<t>)
    req true;
    ens is_perm(append(mid, cons(v, suffix)), cons(v, append(mid, suffix))) == true;
{
    match mid {
        nil => {
            is_perm_refl(cons(v, suffix));
        }
        cons(m, mid0) => {
            is_perm_move_to_front(v, mid0, suffix);
        }
    }
}

lem is_perm_swap_adjacent_blocks<t>(a: t, mid: list<t>, b: t, suffix: list<t>)
    req true;
    ens is_perm(cons(b, append(mid, cons(a, suffix))), cons(a, append(mid, cons(b, suffix)))) == true;
{
    is_perm_refl(cons(b, nil));
    is_perm_move_to_front(a, mid, suffix);
    is_perm_append(cons(b, nil), cons(b, nil), append(mid, cons(a, suffix)), cons(a, append(mid, suffix)));
    is_perm_move_to_front(b, cons(a, mid), suffix);
    is_perm_symm(append(cons(a, mid), cons(b, suffix)), cons(b, append(cons(a, mid), suffix)));
    is_perm_trans(
        cons(b, append(mid, cons(a, suffix))),
        cons(b, cons(a, append(mid, suffix))),
        cons(a, append(mid, cons(b, suffix)))
    );
}

lem array_extract_one<T>(p: *mut T, idx: usize)
    req p[..?len] |-> ?vs &*& foreach(vs, ?pred_) &*& 0 <= idx &*& idx < len;
    ens
        p[..idx] |-> take(idx, vs) &*&
        *(p + idx) |-> nth(idx, vs) &*& pred_(nth(idx, vs)) &*&
        (p + idx + 1)[..len - idx - 1] |-> drop(idx + 1, vs) &*&
        foreach(take(idx, vs), pred_) &*&
        foreach(drop(idx + 1, vs), pred_);
{
    array_split(p, idx);
    foreach_split(vs, pred_, idx);
    drop_n_plus_one(idx, vs);
    open array(p + idx, len - idx, drop(idx, vs));
    open foreach(drop(idx, vs), pred_);
}

lem array_put_one<T>(p: *mut T, len: usize, idx: usize, vs: list<T>, new_val: T, pred_: pred(T))
    req
        length(vs) == len &*& 0 <= idx &*& idx < len &*&
        p[..idx] |-> take(idx, vs) &*&
        *(p + idx) |-> new_val &*& pred_(new_val) &*&
        (p + idx + 1)[..len - idx - 1] |-> drop(idx + 1, vs) &*&
        foreach(take(idx, vs), pred_) &*&
        foreach(drop(idx + 1, vs), pred_);
    ens
        p[..len] |-> update_list(idx, new_val, vs) &*&
        foreach(update_list(idx, new_val, vs), pred_);
{
    close array(p + idx, len - idx, cons(new_val, drop(idx + 1, vs)));
    array_join(p);
    close foreach(cons(new_val, drop(idx + 1, vs)), pred_);
    foreach_append(take(idx, vs), cons(new_val, drop(idx + 1, vs)));
    update_list_decomp(idx, new_val, vs);
}

lem list_decomp_two<t>(vs: list<t>, i: i32, j: i32)
    req 0 <= i &*& i < j &*& j < length(vs);
    ens
        vs == append(take(i, vs), cons(nth(i, vs), append(take(j - i - 1, drop(i + 1, vs)), cons(nth(j, vs), drop(j + 1, vs))))) &*&
        swap_list(vs, i, j) == append(take(i, vs), cons(nth(j, vs), append(take(j - i - 1, drop(i + 1, vs)), cons(nth(i, vs), drop(j + 1, vs)))));
{
    match vs {
        nil => {}
        cons(v, vs0) => {
            if i == 0 {
                drop_n_plus_one(j - 1, vs0);
                append_take_drop_n(vs0, j - 1);
                nth_drop(0, j - 1, vs0);
                update_list_decomp(j - 1, v, vs0);
            } else {
                list_decomp_two(vs0, i - 1, j - 1);
            }
        }
    }
}

lem is_perm_swap_list_lt<t>(vs: list<t>, i: i32, j: i32)
    req 0 <= i &*& i < j &*& j < length(vs);
    ens is_perm(swap_list(vs, i, j), vs) == true;
{
    list_decomp_two(vs, i, j);
    let prefix = take(i, vs);
    let mid = take(j - i - 1, drop(i + 1, vs));
    let suffix = drop(j + 1, vs);
    let vi = nth(i, vs);
    let vj = nth(j, vs);
    assert vs == append(prefix, cons(vi, append(mid, cons(vj, suffix))));
    assert swap_list(vs, i, j) == append(prefix, cons(vj, append(mid, cons(vi, suffix))));
    is_perm_refl(prefix);
    is_perm_swap_adjacent_blocks(vi, mid, vj, suffix);
    is_perm_append(
        prefix,
        prefix,
        cons(vj, append(mid, cons(vi, suffix))),
        cons(vi, append(mid, cons(vj, suffix)))
    );
}

lem is_perm_swap_list<t>(vs: list<t>, a: i32, b: i32)
    req 0 <= a &*& a < length(vs) &*& 0 <= b &*& b < length(vs);
    ens is_perm(swap_list(vs, a, b), vs) == true;
{
    if a == b {
        update_list_id(a, vs);
        assert swap_list(vs, a, b) == vs;
        is_perm_refl(vs);
    } else if a < b {
        is_perm_swap_list_lt(vs, a, b);
    } else {
        update_list_comm(a, nth(b, vs), b, nth(a, vs), vs);
        is_perm_swap_list_lt(vs, b, a);
        assert swap_list(vs, a, b) == swap_list(vs, b, a);
    }
}

lem take_take<t>(a: i32, b: i32, xs: list<t>)
    req 0 <= a &*& a <= b &*& b <= length(xs);
    ens take(a, take(b, xs)) == take(a, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if a != 0 {
                take_take(a - 1, b - 1, xs0);
            }
        }
    }
}

lem take_plus_one<t>(k: i32, xs: list<t>)
    req 0 <= k &*& k < length(xs);
    ens take(k + 1, xs) == append(take(k, xs), cons(nth(k, xs), nil));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if k != 0 {
                take_plus_one(k - 1, xs0);
            }
        }
    }
}

lem drop_cons_nth<t>(k: i32, xs: list<t>)
    req 0 <= k &*& k < length(xs);
    ens drop(k, xs) == cons(nth(k, xs), drop(k + 1, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if k != 0 {
                drop_cons_nth(k - 1, xs0);
            }
        }
    }
}

lem sorted_by_snoc<t>(lt: fix(t, t, bool), xs: list<t>, v: t)
    req sorted_by(lt, xs) == true &*& 1 <= length(xs) &*& !lt(v, nth(length(xs) - 1, xs));
    ens sorted_by(lt, append(xs, cons(v, nil))) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            match xs0 {
                nil => {}
                cons(y, ys0) => {
                    sorted_by_snoc(lt, xs0, v);
                }
            }
        }
    }
}

lem sorted_by_insert<t>(lt: fix(t, t, bool), xs: list<t>, g: i32, v: t)
    req
        sorted_by(lt, xs) == true &*&
        0 <= g &*& g < length(xs) &*&
        !lt(nth(g, xs), v) &*&
        (g == 0 || !lt(v, nth(g - 1, xs)));
    ens sorted_by(lt, append(take(g, xs), cons(v, drop(g, xs)))) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if g == 0 {
            } else if g == 1 {
                match xs0 {
                    nil => {}
                    cons(y, ys0) => {}
                }
            } else {
                match xs0 {
                    nil => {}
                    cons(y, ys0) => {
                        sorted_by_insert(lt, xs0, g - 1, v);
                    }
                }
            }
        }
    }
}

lem is_perm_cons_snoc<t>(v: t, xs: list<t>)
    req true;
    ens is_perm(cons(v, xs), append(xs, cons(v, nil))) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if x == v {
                is_perm_cons_snoc(v, xs0);
            } else {
                is_perm_cons_snoc(v, xs0);
                match remove_one(v, append(xs0, cons(v, nil))) {
                    none => {}
                    some(rest) => {
                        assert remove_one(v, append(xs, cons(v, nil))) == some(cons(x, rest));
                        assert remove_one(x, cons(x, rest)) == some(rest);
                    }
                }
            }
        }
    }
}

lem is_perm_insert_last<t>(pref: list<t>, g: i32, v: t)
    req 0 <= g &*& g <= length(pref);
    ens is_perm(append(take(g, pref), cons(v, drop(g, pref))), append(pref, cons(v, nil))) == true;
{
    append_take_drop_n(pref, g);
    append_assoc(take(g, pref), drop(g, pref), cons(v, nil));
    is_perm_refl(take(g, pref));
    is_perm_cons_snoc(v, drop(g, pref));
    is_perm_append(take(g, pref), take(g, pref), cons(v, drop(g, pref)), append(drop(g, pref), cons(v, nil)));
}

pred array_two_hole<T>(p: *mut T, len: usize, vs: list<T>, a_pos: usize, b_pos: usize, pred_: pred(T)) =
    length(vs) == len &*& 0 <= a_pos &*& a_pos < len &*& 0 <= b_pos &*& b_pos < len &*&
    if a_pos == b_pos {
        p[..a_pos] |-> take(a_pos, vs) &*&
        (p + a_pos + 1)[..len - a_pos - 1] |-> drop(a_pos + 1, vs) &*&
        foreach(take(a_pos, vs), pred_) &*&
        foreach(drop(a_pos + 1, vs), pred_)
    } else if a_pos < b_pos {
        p[..a_pos] |-> take(a_pos, vs) &*&
        (p + a_pos + 1)[..b_pos - a_pos - 1] |-> take(b_pos - a_pos - 1, drop(a_pos + 1, vs)) &*&
        (p + b_pos + 1)[..len - b_pos - 1] |-> drop(b_pos - a_pos, drop(a_pos + 1, vs)) &*&
        foreach(take(a_pos, vs), pred_) &*&
        foreach(take(b_pos - a_pos - 1, drop(a_pos + 1, vs)), pred_) &*&
        foreach(drop(b_pos - a_pos, drop(a_pos + 1, vs)), pred_)
    } else {
        p[..b_pos] |-> take(b_pos, vs) &*&
        (p + b_pos + 1)[..a_pos - b_pos - 1] |-> take(a_pos - b_pos - 1, drop(b_pos + 1, vs)) &*&
        (p + a_pos + 1)[..len - a_pos - 1] |-> drop(a_pos - b_pos, drop(b_pos + 1, vs)) &*&
        foreach(take(b_pos, vs), pred_) &*&
        foreach(take(a_pos - b_pos - 1, drop(b_pos + 1, vs)), pred_) &*&
        foreach(drop(a_pos - b_pos, drop(b_pos + 1, vs)), pred_)
    };

lem array_open_two<T>(p: *mut T, a_pos: usize, b_pos: usize)
    req p[..?len] |-> ?vs &*& foreach(vs, ?pred_) &*& 0 <= a_pos &*& a_pos < len &*& 0 <= b_pos &*& b_pos < len;
    ens
        array_two_hole::<T>(p, len, vs, a_pos, b_pos, pred_) &*&
        pointer_within_limits(p) == true &*&
        pointer_within_limits(p + a_pos) == true &*&
        pointer_within_limits(p + b_pos) == true &*&
        a_pos * std::mem::size_of::<T>() <= isize::MAX &*&
        b_pos * std::mem::size_of::<T>() <= isize::MAX &*&
        *(p + a_pos) |-> nth(a_pos, vs) &*& pred_(nth(a_pos, vs)) &*&
        if a_pos == b_pos {
            true
        } else {
            *(p + b_pos) |-> nth(b_pos, vs) &*& pred_(nth(b_pos, vs))
        };
{
    array_inv::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(a_pos, len, std::mem::size_of::<T>());
    mul_mono_l(b_pos, len, std::mem::size_of::<T>());
    if a_pos == b_pos {
        array_extract_one(p, a_pos);
        points_to_limits(p + a_pos);
    } else if a_pos < b_pos {
        array_extract_one(p, a_pos);
        points_to_limits(p + a_pos);
        array_extract_one(p + a_pos + 1, b_pos - a_pos - 1);
        nth_drop(b_pos - a_pos - 1, a_pos + 1, vs);
        points_to_limits(p + b_pos);
    } else {
        array_extract_one(p, b_pos);
        points_to_limits(p + b_pos);
        array_extract_one(p + b_pos + 1, a_pos - b_pos - 1);
        nth_drop(a_pos - b_pos - 1, b_pos + 1, vs);
        points_to_limits(p + a_pos);
    }
    close array_two_hole::<T>(p, len, vs, a_pos, b_pos, pred_);
}

lem take_drop_update_list_gt<t>(i: i32, j: i32, vj: t, vs: list<t>)
    req 0 <= i &*& i < j &*& j < length(vs);
    ens
        take(i, update_list(j, vj, vs)) == take(i, vs) &*&
        drop(i + 1, update_list(j, vj, vs)) == update_list(j - i - 1, vj, drop(i + 1, vs));
{
    match vs {
        nil => {}
        cons(v, vs0) => {
            if i == 0 {
            } else {
                take_drop_update_list_gt(i - 1, j - 1, vj, vs0);
            }
        }
    }
}

lem array_close_two<T>(p: *mut T, a_pos: usize, b_pos: usize, new_a: T, new_b: T)
    req
        array_two_hole::<T>(p, ?len, ?vs, a_pos, b_pos, ?pred_) &*&
        *(p + a_pos) |-> new_a &*& pred_(new_a) &*&
        if a_pos == b_pos {
            new_b == new_a
        } else {
            *(p + b_pos) |-> new_b &*& pred_(new_b)
        };
    ens
        length(vs) == len &*& 0 <= a_pos &*& a_pos < len &*& 0 <= b_pos &*& b_pos < len &*&
        p[..len] |-> update_list(b_pos, new_b, update_list(a_pos, new_a, vs)) &*&
        foreach(update_list(b_pos, new_b, update_list(a_pos, new_a, vs)), pred_);
{
    open array_two_hole::<T>(p, len, vs, a_pos, b_pos, pred_);
    if a_pos == b_pos {
        array_put_one(p, len, a_pos, vs, new_a, pred_);
        update_list_twice(a_pos, new_a, new_a, vs);
    } else if a_pos < b_pos {
        array_put_one(p + a_pos + 1, len - a_pos - 1, b_pos - a_pos - 1, drop(a_pos + 1, vs), new_b, pred_);
        take_drop_update_list_gt(a_pos, b_pos, new_b, vs);
        array_put_one(p, len, a_pos, update_list(b_pos, new_b, vs), new_a, pred_);
        update_list_comm(b_pos, new_b, a_pos, new_a, vs);
    } else {
        array_put_one(p + b_pos + 1, len - b_pos - 1, a_pos - b_pos - 1, drop(b_pos + 1, vs), new_a, pred_);
        take_drop_update_list_gt(b_pos, a_pos, new_a, vs);
        array_put_one(p, len, b_pos, update_list(a_pos, new_a, vs), new_b, pred_);
    }
}

// ===== BEGIN TRUSTED COMPARATOR & STD WRAPPERS =====

lem foreach_remove_one<T>(x: T, xs: list<T>, xs0: list<T>, p: pred(T))
    req foreach(xs, p) &*& remove_one(x, xs) == some(xs0);
    ens p(x) &*& foreach(xs0, p);
{
    match xs {
        nil => {}
        cons(h, t) => {
            open foreach(xs, p);
            if h == x {
            } else {
                match remove_one(x, t) {
                    none => {}
                    some(rest) => {
                        foreach_remove_one(x, t, rest, p);
                        close foreach(cons(h, rest), p);
                    }
                }
            }
        }
    }
}

lem foreach_perm<T>(ys: list<T>, xs: list<T>, p: pred(T))
    req foreach(xs, p) &*& is_perm(ys, xs) == true;
    ens foreach(ys, p);
{
    match ys {
        nil => {
            open foreach(xs, p);
            close foreach(nil, p);
        }
        cons(y, ys0) => {
            match remove_one(y, xs) {
                none => {}
                some(xs0) => {
                    foreach_remove_one(y, xs, xs0, p);
                    foreach_perm(ys0, xs0, p);
                    close foreach(ys, p);
                }
            }
        }
    }
}

lem array_join_n<T>(p: *T, n1: usize, n2: usize)
    req [?f]array::<T>(p, n1, ?vs1) &*& [f]array::<T>(p + n1, n2, ?vs2);
    ens [f]array::<T>(p, n1 + n2, append(vs1, vs2));
{
    if n1 == 0 {
        open [f]array::<T>(p, 0, _);
    } else {
        open [f]array::<T>(p, n1, _);
        array_join_n::<T>(p + 1, n1 - 1, n2);
        close [f]array::<T>(p, n1 + n2, append(vs1, vs2));
    }
}

lem array_ptr_limits<T>(p: *T, len: usize, k: usize)
    req [?f]p[..len] |-> ?vs &*& 0 <= k &*& k <= len;
    ens [f]p[..len] |-> vs &*& pointer_within_limits(p + k) == true &*& k * std::mem::size_of::<T>() <= isize::MAX;
{
    array_inv::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(k, len, std::mem::size_of::<T>());
    array_split::<T>(p, k);
    array_inv::<T>();
    array_join::<T>(p);
}

lem array__ptr_limits<T>(p: *T, len: usize, k: usize)
    req [?f]array_::<T>(p, len, ?vs) &*& 0 <= k &*& k <= len;
    ens [f]array_::<T>(p, len, vs) &*& pointer_within_limits(p + k) == true &*& k * std::mem::size_of::<T>() <= isize::MAX;
{
    array__inv::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(k, len, std::mem::size_of::<T>());
    array__split::<T>(p, k);
    array__inv::<T>();
    array__join::<T>(p);
}

lem zst_array_sorted_from<T>(p: *T, len: usize, lt: fix(T, T, bool), prev: T)
    req
        p[..len] |-> ?vs &*&
        std::mem::size_of::<T>() == 0 &*&
        some(prev) == of_u8s_(nil) &*&
        strict_weak_order::<T>(lt, ?swo_w);
    ens
        p[..len] |-> vs &*&
        strict_weak_order::<T>(lt, swo_w) &*&
        sorted_by(lt, cons(prev, vs)) == true;
{
    open array::<T>(p, len, vs);
    if len == 0 {
        close array::<T>(p, 0, nil);
    } else {
        assert *p |-> ?x &*& (p + 1)[..len - 1] |-> ?rest;
        open points_to::<T>(p, x);
        to_u8s_::<T>(p);
        assert (p as *u8)[..0] |-?-> ?bs;
        open array_::<u8>(p as *u8, 0, bs);
        close array_::<u8>(p as *u8, 0, nil);
        from_u8s_::<T>(p);
        close points_to::<T>(p, x);
        assert some(x) == some(prev);
        assert x == prev;
        open strict_weak_order::<T>(lt, swo_w);
        assert is_swo_witness::<T>(?wf, lt);
        wf(prev, prev, prev);
        close strict_weak_order::<T>(lt, swo_w);
        zst_array_sorted_from::<T>(p + 1, len - 1, lt, x);
        close array::<T>(p, len, vs);
    }
}

lem zst_array_sorted<T>(p: *T, len: usize, lt: fix(T, T, bool))
    req
        p[..len] |-> ?vs &*&
        std::mem::size_of::<T>() == 0 &*&
        strict_weak_order::<T>(lt, ?swo_w);
    ens
        p[..len] |-> vs &*&
        strict_weak_order::<T>(lt, swo_w) &*&
        sorted_by(lt, vs) == true;
{
    open array::<T>(p, len, vs);
    if len == 0 {
        close array::<T>(p, 0, nil);
    } else {
        assert *p |-> ?x &*& (p + 1)[..len - 1] |-> ?rest;
        open points_to::<T>(p, x);
        to_u8s_::<T>(p);
        assert (p as *u8)[..0] |-?-> ?bs;
        open array_::<u8>(p as *u8, 0, bs);
        close array_::<u8>(p as *u8, 0, nil);
        from_u8s_::<T>(p);
        close points_to::<T>(p, x);
        zst_array_sorted_from::<T>(p + 1, len - 1, lt, x);
        close array::<T>(p, len, vs);
    }
}

fix all_zst_nil<T>(xs: list<T>) -> bool {
    match xs {
        nil => true,
        cons(x, xs0) => some(x) == of_u8s_(nil) && all_zst_nil(xs0)
    }
}

lem zst_array_all_nil<T>(p: *T, len: usize)
    req p[..len] |-> ?vs &*& std::mem::size_of::<T>() == 0;
    ens p[..len] |-> vs &*& all_zst_nil(vs) == true;
{
    open array::<T>(p, len, vs);
    if len == 0 {
        close array::<T>(p, 0, nil);
    } else {
        assert *p |-> ?x &*& (p + 1)[..len - 1] |-> ?rest;
        open points_to::<T>(p, x);
        to_u8s_::<T>(p);
        assert (p as *u8)[..0] |-?-> ?bs;
        open array_::<u8>(p as *u8, 0, bs);
        close array_::<u8>(p as *u8, 0, nil);
        from_u8s_::<T>(p);
        close points_to::<T>(p, x);
        zst_array_all_nil::<T>(p + 1, len - 1);
        close array::<T>(p, len, vs);
    }
}

lem all_zst_nil_eq<T>(xs: list<T>, ys: list<T>)
    req all_zst_nil(xs) == true &*& all_zst_nil(ys) == true &*& length(xs) == length(ys);
    ens xs == ys;
{
    match xs {
        nil => { match ys { nil => {} cons(y, ys0) => {} } }
        cons(x, xs0) => {
            match ys {
                nil => {}
                cons(y, ys0) => {
                    assert some(x) == some(y);
                    all_zst_nil_eq(xs0, ys0);
                }
            }
        }
    }
}

lem array_valid_slice_ptr<T>(p: *T, len: usize)
    req [?f]p[..len] |-> ?vs &*& 1 <= len;
    ens [f]p[..len] |-> vs &*& p != 0 &*& p as usize % std::mem::align_of::<T>() == 0 &*& len * std::mem::size_of::<T>() <= isize::MAX;
{
    array_inv::<T>();
    open [f]array::<T>(p, len, vs);
    assert [f](*p |-> ?v0);
    points_to_limits(p);
    open [f]points_to::<T>(p, v0);
    to_u8s_::<T>(p);
    from_u8s_::<T>(p);
    close [f]points_to::<T>(p, v0);
    close [f]array::<T>(p, len, vs);
}

lem array_snoc<T>(p: *T, n: usize, v: T)
    req p[..n] |-> ?vs &*& *(p + n) |-> v;
    ens p[..n + 1] |-> append(vs, cons(v, nil));
{
    points_to_limits(p + n);
    close array::<T>(p + n + 1, 0, nil);
    close array::<T>(p + n, 1, cons(v, nil));
    array_join_n::<T>(p, n, 1);
}

pred cmp_two_guard<T>(
    t: thread_id_t,
    ord: option<fix(T, T, bool)>,
    p1: *T,
    p2: *T,
    r1: *T,
    r2: *T,
    k: lifetime_t,
    fr1: real,
    fr2: real,
    v1: T,
    v2: T
) =
    match ord {
        none =>
            borrow_end_token(k, <T>.full_borrow_content(t, p1)) &*&
            borrow_end_token(k, <T>.full_borrow_content(t, p2)) &*&
            close_frac_borrow_token(fr1, ref_initialized_(r1), 1/4, k) &*&
            close_frac_borrow_token(fr2, ref_initialized_(r2), 1/4, k),
        some(lt) =>
            fr1 == 1 &*& fr2 == 1 &*&
            lifetime_token(k) &*&
            ref_readonly_end_token(r1, p1, 1/2) &*& [1/2](*p1 |-> v1) &*&
            ref_readonly_end_token(r2, p2, 1/2) &*& [1/2](*p2 |-> v2)
    };

lem cmp_two_begin<T>(t: thread_id_t, ord: option<fix(T, T, bool)>, p1: *T, p2: *T, r1: *T, r2: *T)
    nonghost_callers_only
    req
        *p1 |-> ?v1 &*& <T>.own(t, v1) &*&
        *p2 |-> ?v2 &*& <T>.own(t, v2) &*&
        ref_init_perm::<T>(r1, p1) &*&
        ref_init_perm::<T>(r2, p2);
    ens
        cmp_two_guard::<T>(t, ord, p1, p2, r1, r2, ?k, ?fr1, ?fr2, v1, v2) &*&
        [fr1]ref_initialized::<T>(r1) &*& [fr2]ref_initialized::<T>(r2) &*&
        match ord {
            none =>
                [1/2]lifetime_token(k) &*&
                [_](<T>.share(k, t, r1)) &*& [_](<T>.share(k, t, r2)),
            some(lt) =>
                fr1 == 1 &*& fr2 == 1 &*&
                exists::<bool>(false) &*&
                [1/2](*r1 |-> v1) &*& [1/2](*r2 |-> v2) &*&
                <T>.own(t, v1) &*& <T>.own(t, v2)
        };
{
    let k = begin_lifetime();
    match ord {
        none => {
            produce_type_interp::<T>();
            close_full_borrow_content::<T>(t, p1);
            close_full_borrow_content::<T>(t, p2);
            borrow(k, <T>.full_borrow_content(t, p1));
            borrow(k, <T>.full_borrow_content(t, p2));
            share_full_borrow::<T>(k, t, p1);
            share_full_borrow::<T>(k, t, p2);
            init_ref_share::<T>(k, t, r1);
            init_ref_share::<T>(k, t, r2);
            leak type_interp::<T>();
            merge_fractions lifetime_token(k);
            open_frac_borrow(k, ref_initialized_(r1), 1/4);
            open [?fr1]ref_initialized_::<T>(r1)();
            open_frac_borrow(k, ref_initialized_(r2), 1/4);
            open [?fr2]ref_initialized_::<T>(r2)();
            close cmp_two_guard::<T>(t, ord, p1, p2, r1, r2, k, fr1, fr2, v1, v2);
        }
        some(lt) => {
            init_ref_readonly(r1, 1/2);
            init_ref_readonly(r2, 1/2);
            close exists::<bool>(false);
            close cmp_two_guard::<T>(t, ord, p1, p2, r1, r2, k, 1, 1, v1, v2);
        }
    }
}

lem cmp_two_end<T>(t: thread_id_t, ord: option<fix(T, T, bool)>, p1: *T, p2: *T, r1: *T, r2: *T)
    nonghost_callers_only
    req
        cmp_two_guard::<T>(t, ord, p1, p2, r1, r2, ?k, ?fr1, ?fr2, ?v1, ?v2) &*&
        [fr1]ref_initialized::<T>(r1) &*& [fr2]ref_initialized::<T>(r2) &*&
        match ord {
            none => [1/2]lifetime_token(k),
            some(lt) =>
                [1/2](*r1 |-> v1) &*& [1/2](*r2 |-> v2) &*&
                <T>.own(t, v1) &*& <T>.own(t, v2)
        };
    ens
        match ord {
            none =>
                *p1 |-> ?v1_ &*& <T>.own(t, v1_) &*&
                *p2 |-> ?v2_ &*& <T>.own(t, v2_),
            some(lt) =>
                *p1 |-> v1 &*& <T>.own(t, v1) &*&
                *p2 |-> v2 &*& <T>.own(t, v2)
        };
{
    open cmp_two_guard::<T>(t, ord, p1, p2, r1, r2, k, fr1, fr2, v1, v2);
    match ord {
        none => {
            close [fr1]ref_initialized_::<T>(r1)();
            close_frac_borrow(fr1, ref_initialized_(r1));
            close [fr2]ref_initialized_::<T>(r2)();
            close_frac_borrow(fr2, ref_initialized_(r2));
            merge_fractions lifetime_token(k);
            end_lifetime(k);
            borrow_end(k, <T>.full_borrow_content(t, p1));
            borrow_end(k, <T>.full_borrow_content(t, p2));
            open_full_borrow_content::<T>(t, p1);
            open_full_borrow_content::<T>(t, p2);
        }
        some(lt) => {
            end_ref_readonly(r1);
            end_ref_readonly(r2);
            end_lifetime(k);
        }
    }
}

lem array_cmp_begin<T>(t: thread_id_t, ord: option<fix(T, T, bool)>, p: *T, i: usize, j: usize, r1: *T, r2: *T)
    nonghost_callers_only
    req
        p[..?len] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
        0 <= i &*& i < len &*& 0 <= j &*& j < len &*& i != j &*&
        ref_init_perm::<T>(r1, p + i) &*&
        ref_init_perm::<T>(r2, p + j);
    ens
        array_two_hole::<T>(p, len, vs, i, j, own::<T>(t)) &*&
        pointer_within_limits(p) == true &*&
        pointer_within_limits(p + i) == true &*&
        pointer_within_limits(p + j) == true &*&
        i * std::mem::size_of::<T>() <= isize::MAX &*&
        j * std::mem::size_of::<T>() <= isize::MAX &*&
        cmp_two_guard::<T>(t, ord, p + i, p + j, r1, r2, ?k, ?fr1, ?fr2, nth(i, vs), nth(j, vs)) &*&
        [fr1]ref_initialized::<T>(r1) &*& [fr2]ref_initialized::<T>(r2) &*&
        match ord {
            none =>
                [1/2]lifetime_token(k) &*&
                [_](<T>.share(k, t, r1)) &*& [_](<T>.share(k, t, r2)),
            some(lt) =>
                fr1 == 1 &*& fr2 == 1 &*&
                exists::<bool>(false) &*&
                [1/2](*r1 |-> nth(i, vs)) &*& [1/2](*r2 |-> nth(j, vs)) &*&
                <T>.own(t, nth(i, vs)) &*& <T>.own(t, nth(j, vs))
        };
{
    array_open_two::<T>(p, i, j);
    open own::<T>(t)(nth(i, vs));
    open own::<T>(t)(nth(j, vs));
    cmp_two_begin::<T>(t, ord, p + i, p + j, r1, r2);
}

lem array_cmp_end<T>(t: thread_id_t, ord: option<fix(T, T, bool)>, p: *T, i: usize, j: usize, r1: *T, r2: *T)
    nonghost_callers_only
    req
        array_two_hole::<T>(p, ?len, ?vs, i, j, own::<T>(t)) &*& i != j &*&
        cmp_two_guard::<T>(t, ord, p + i, p + j, r1, r2, ?k, ?fr1, ?fr2, nth(i, vs), nth(j, vs)) &*&
        [fr1]ref_initialized::<T>(r1) &*& [fr2]ref_initialized::<T>(r2) &*&
        match ord {
            none => [1/2]lifetime_token(k),
            some(lt) =>
                [1/2](*r1 |-> nth(i, vs)) &*& [1/2](*r2 |-> nth(j, vs)) &*&
                <T>.own(t, nth(i, vs)) &*& <T>.own(t, nth(j, vs))
        };
    ens
        match ord {
            none => p[..len] |-> ?vs1 &*& foreach(vs1, own::<T>(t)),
            some(lt) => p[..len] |-> vs &*& foreach(vs, own::<T>(t))
        };
{
    cmp_two_end::<T>(t, ord, p + i, p + j, r1, r2);
    match ord {
        none => {
            assert *(p + i) |-> ?vi &*& *(p + j) |-> ?vj;
            close own::<T>(t)(vi);
            close own::<T>(t)(vj);
            array_close_two::<T>(p, i, j, vi, vj);
        }
        some(lt) => {
            close own::<T>(t)(nth(i, vs));
            close own::<T>(t)(nth(j, vs));
            array_close_two::<T>(p, i, j, nth(i, vs), nth(j, vs));
            update_list_id(i, vs);
            update_list_id(j, vs);
        }
    }
}

lem nth_ite<t>(cond: bool, i: i32, j: i32, xs: list<t>)
    req true;
    ens nth(if cond { i } else { j }, xs) == (if cond { nth(i, xs) } else { nth(j, xs) });
{
    if cond {} else {}
}

lem ptr_add_ite<T>(p: *T, cond: bool, i: usize, j: usize)
    req true;
    ens (if cond { p + i } else { p + j }) == p + (if cond { i } else { j });
{
    if cond {} else {}
}

pred ptr_eq_if<T>(p: *const T, cond: bool, t: *const T, f: *const T) =
    p == (if cond { t } else { f });

pred sort4_step2_rel(
    ia: usize, ib: usize, ic: usize, id: usize,
    imin: usize, iul: usize, iur: usize, imax: usize,
    c3: bool, c4: bool
) =
    imin == (if c3 { ic } else { ia }) &*&
    imax == (if c4 { ib } else { id }) &*&
    iul == (if c3 { ia } else if c4 { ic } else { ib }) &*&
    iur == (if c4 { id } else if c3 { ib } else { ic });

pred sort4_step3_rel(iul: usize, iur: usize, ilo: usize, ihi: usize, c5: bool) =
    ilo == (if c5 { iur } else { iul }) &*&
    ihi == (if c5 { iul } else { iur });

lem drop_sort4_rels(
    ia: usize, ib: usize, ic: usize, id: usize,
    imin: usize, iul: usize, iur: usize, imax: usize,
    ilo: usize, ihi: usize,
    c3: bool, c4: bool, c5: bool
)
    req
        sort4_step2_rel(ia, ib, ic, id, imin, iul, iur, imax, c3, c4) &*&
        sort4_step3_rel(iul, iur, ilo, ihi, c5);
    ens true;
{
    open sort4_step2_rel(ia, ib, ic, id, imin, iul, iur, imax, c3, c4);
    open sort4_step3_rel(iul, iur, ilo, ihi, c5);
}

lem resolve_sort4_step2<T>(
    v_base: *const T,
    ia: usize, ib: usize, ic: usize, id: usize,
    c3: bool, c4: bool,
    p_min: *const T, p_max: *const T, p_ul_inner: *const T, p_ul: *const T, p_ur_inner: *const T, p_ur: *const T
)
    req
        (ia == 0 || ia == 1) &*& (ib == 0 || ib == 1) &*& ia != ib &*&
        (ic == 2 || ic == 3) &*& (id == 2 || id == 3) &*& ic != id &*&
        ptr_eq_if::<T>(p_min, c3, v_base + ic, v_base + ia) &*&
        ptr_eq_if::<T>(p_max, c4, v_base + ib, v_base + id) &*&
        ptr_eq_if::<T>(p_ul_inner, c4, v_base + ic, v_base + ib) &*&
        ptr_eq_if::<T>(p_ul, c3, v_base + ia, p_ul_inner) &*&
        ptr_eq_if::<T>(p_ur_inner, c3, v_base + ib, v_base + ic) &*&
        ptr_eq_if::<T>(p_ur, c4, v_base + id, p_ur_inner);
    ens
        sort4_step2_rel(ia, ib, ic, id, ?imin, ?iul, ?iur, ?imax, c3, c4) &*&
        p_min == v_base + imin &*&
        p_max == v_base + imax &*&
        p_ul == v_base + iul &*&
        p_ur == v_base + iur &*&
        0 <= imin &*& imin < 4 &*&
        0 <= iul &*& iul < 4 &*&
        0 <= iur &*& iur < 4 &*&
        0 <= imax &*& imax < 4 &*&
        iur != iul;
{
    open ptr_eq_if::<T>(p_min, c3, v_base + ic, v_base + ia);
    open ptr_eq_if::<T>(p_max, c4, v_base + ib, v_base + id);
    open ptr_eq_if::<T>(p_ul_inner, c4, v_base + ic, v_base + ib);
    open ptr_eq_if::<T>(p_ul, c3, v_base + ia, p_ul_inner);
    open ptr_eq_if::<T>(p_ur_inner, c3, v_base + ib, v_base + ic);
    open ptr_eq_if::<T>(p_ur, c4, v_base + id, p_ur_inner);
    if c3 {
        if c4 {
            close sort4_step2_rel(ia, ib, ic, id, ic, ia, id, ib, c3, c4);
        } else {
            close sort4_step2_rel(ia, ib, ic, id, ic, ia, ib, id, c3, c4);
        }
    } else {
        if c4 {
            close sort4_step2_rel(ia, ib, ic, id, ia, ic, id, ib, c3, c4);
        } else {
            close sort4_step2_rel(ia, ib, ic, id, ia, ib, ic, id, c3, c4);
        }
    }
}

lem resolve_sort4_step3<T>(
    v_base: *const T,
    iul: usize, iur: usize,
    c5: bool,
    p_lo: *const T, p_hi: *const T
)
    req
        0 <= iul &*& iul < 4 &*& 0 <= iur &*& iur < 4 &*& iur != iul &*&
        ptr_eq_if::<T>(p_lo, c5, v_base + iur, v_base + iul) &*&
        ptr_eq_if::<T>(p_hi, c5, v_base + iul, v_base + iur);
    ens
        sort4_step3_rel(iul, iur, ?ilo, ?ihi, c5) &*&
        p_lo == v_base + ilo &*&
        p_hi == v_base + ihi &*&
        0 <= ilo &*& ilo < 4 &*&
        0 <= ihi &*& ihi < 4;
{
    open ptr_eq_if::<T>(p_lo, c5, v_base + iur, v_base + iul);
    open ptr_eq_if::<T>(p_hi, c5, v_base + iul, v_base + iur);
    if c5 {
        close sort4_step3_rel(iul, iur, iur, iul, c5);
    } else {
        close sort4_step3_rel(iul, iur, iul, iur, c5);
    }
}

lem is_perm_4_perm<t>(a: t, b: t, c: t, d: t, c3: bool, c4: bool, c5: bool)
    req true;
    ens
        is_perm(
            cons(
                if c3 { c } else { a },
                cons(
                    if c5 { if c4 { d } else if c3 { b } else { c } } else { if c3 { a } else if c4 { c } else { b } },
                    cons(
                        if c5 { if c3 { a } else if c4 { c } else { b } } else { if c4 { d } else if c3 { b } else { c } },
                        cons(if c4 { b } else { d }, nil)
                    )
                )
            ),
            cons(a, cons(b, cons(c, cons(d, nil))))
        ) == true;
{
    let abcd = cons(a, cons(b, cons(c, cons(d, nil))));
    let vmin = if c3 { c } else { a };
    let vmax = if c4 { b } else { d };
    let vul = if c3 { a } else if c4 { c } else { b };
    let vur = if c4 { d } else if c3 { b } else { c };
    let res0 = cons(vmin, cons(vul, cons(vur, cons(vmax, nil))));
    if c3 {
        if c4 {
            let t1 = cons(c, cons(b, cons(a, cons(d, nil))));
            is_perm_swap_list(abcd, 0, 2);
            assert swap_list(abcd, 0, 2) == t1;
            let t2 = cons(c, cons(a, cons(b, cons(d, nil))));
            is_perm_swap_list(t1, 1, 2);
            assert swap_list(t1, 1, 2) == t2;
            is_perm_trans(t2, t1, abcd);
            is_perm_swap_list(t2, 2, 3);
            assert swap_list(t2, 2, 3) == res0;
            is_perm_trans(res0, t2, abcd);
        } else {
            let t1 = cons(c, cons(b, cons(a, cons(d, nil))));
            is_perm_swap_list(abcd, 0, 2);
            assert swap_list(abcd, 0, 2) == t1;
            is_perm_swap_list(t1, 1, 2);
            assert swap_list(t1, 1, 2) == res0;
            is_perm_trans(res0, t1, abcd);
        }
    } else {
        if c4 {
            let t1 = cons(a, cons(c, cons(b, cons(d, nil))));
            is_perm_swap_list(abcd, 1, 2);
            assert swap_list(abcd, 1, 2) == t1;
            is_perm_swap_list(t1, 2, 3);
            assert swap_list(t1, 2, 3) == res0;
            is_perm_trans(res0, t1, abcd);
        } else {
            is_perm_refl(abcd);
        }
    }
    let vlo = if c5 { vur } else { vul };
    let vhi = if c5 { vul } else { vur };
    let res = cons(vmin, cons(vlo, cons(vhi, cons(vmax, nil))));
    if c5 {
        is_perm_swap_list(res0, 1, 2);
        assert swap_list(res0, 1, 2) == res;
        is_perm_trans(res, res0, abcd);
    } else {
        assert res == res0;
    }
}

lem sort4_perm_helper<t>(
    vs: list<t>,
    ia: usize, ib: usize, ic: usize, id: usize,
    imin: usize, iul: usize, iur: usize, imax: usize,
    ilo: usize, ihi: usize,
    c1: bool, c2: bool, c3: bool, c4: bool, c5: bool
)
    req
        length(vs) == 4 &*&
        ia == (if c1 { 1 } else { 0 }) &*&
        ib == (if c1 { 0 } else { 1 }) &*&
        ic == 2 + (if c2 { 1 } else { 0 }) &*&
        id == 2 + (if c2 { 0 } else { 1 }) &*&
        sort4_step2_rel(ia, ib, ic, id, imin, iul, iur, imax, c3, c4) &*&
        sort4_step3_rel(iul, iur, ilo, ihi, c5);
    ens
        sort4_step2_rel(ia, ib, ic, id, imin, iul, iur, imax, c3, c4) &*&
        sort4_step3_rel(iul, iur, ilo, ihi, c5) &*&
        is_perm(
            cons(nth(imin, vs), cons(nth(ilo, vs), cons(nth(ihi, vs), cons(nth(imax, vs), nil)))),
            vs
        ) == true;
{
    open sort4_step2_rel(ia, ib, ic, id, imin, iul, iur, imax, c3, c4);
    open sort4_step3_rel(iul, iur, ilo, ihi, c5);
    match vs {
        nil => {}
        cons(v0, vs1) => {
            match vs1 {
                nil => {}
                cons(v1, vs2) => {
                    match vs2 {
                        nil => {}
                        cons(v2, vs3) => {
                            match vs3 {
                                nil => {}
                                cons(v3, vs4) => {
                                    match vs4 {
                                        nil => {
                                            let va = if c1 { v1 } else { v0 };
                                            let vb = if c1 { v0 } else { v1 };
                                            let vc = if c2 { v3 } else { v2 };
                                            let vd = if c2 { v2 } else { v3 };
                                            nth_ite(c1, 1, 0, vs);
                                            nth_ite(c1, 0, 1, vs);
                                            if c2 {
                                                assert ic == 3 &*& id == 2;
                                            } else {
                                                assert ic == 2 &*& id == 3;
                                            }
                                            assert nth(ia, vs) == va &*& nth(ib, vs) == vb;
                                            assert nth(ic, vs) == vc &*& nth(id, vs) == vd;
                                            nth_ite(c3, ic, ia, vs);
                                            nth_ite(c4, ib, id, vs);
                                            nth_ite(c4, ic, ib, vs);
                                            nth_ite(c3, ia, if c4 { ic } else { ib }, vs);
                                            nth_ite(c3, ib, ic, vs);
                                            nth_ite(c4, id, if c3 { ib } else { ic }, vs);
                                            nth_ite(c5, iur, iul, vs);
                                            nth_ite(c5, iul, iur, vs);

                                            let ab = cons(va, cons(vb, nil));
                                            let p01 = cons(v0, cons(v1, nil));
                                            if c1 {
                                                is_perm_swap_list(p01, 0, 1);
                                                assert swap_list(p01, 0, 1) == ab;
                                            } else {
                                                is_perm_refl(p01);
                                            }
                                            let cd = cons(vc, cons(vd, nil));
                                            let p23 = cons(v2, cons(v3, nil));
                                            if c2 {
                                                is_perm_swap_list(p23, 0, 1);
                                                assert swap_list(p23, 0, 1) == cd;
                                            } else {
                                                is_perm_refl(p23);
                                            }
                                            is_perm_append(ab, p01, cd, p23);
                                            let abcd = cons(va, cons(vb, cons(vc, cons(vd, nil))));
                                            assert append(ab, cd) == abcd;
                                            assert append(p01, p23) == vs;
                                            is_perm_4_perm(va, vb, vc, vd, c3, c4, c5);
                                            let vmin = if c3 { vc } else { va };
                                            let vmax = if c4 { vb } else { vd };
                                            let vul = if c3 { va } else if c4 { vc } else { vb };
                                            let vur = if c4 { vd } else if c3 { vb } else { vc };
                                            let vlo = if c5 { vur } else { vul };
                                            let vhi = if c5 { vul } else { vur };
                                            let res = cons(vmin, cons(vlo, cons(vhi, cons(vmax, nil))));
                                            is_perm_trans(res, abcd, vs);
                                        }
                                        cons(v4, vs5) => {}
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    close sort4_step2_rel(ia, ib, ic, id, imin, iul, iur, imax, c3, c4);
    close sort4_step3_rel(iul, iur, ilo, ihi, c5);
}

pred array_one_hole<T>(p: *T, len: usize, idx: usize, vs: list<T>, pred_: pred(T)) =
    length(vs) == len &*& 0 <= idx &*& idx < len &*&
    p[..idx] |-> take(idx, vs) &*&
    (p + idx + 1)[..len - idx - 1] |-> drop(idx + 1, vs) &*&
    foreach(take(idx, vs), pred_) &*&
    foreach(drop(idx + 1, vs), pred_) &*&
    pred_(nth(idx, vs));

lem array_copy_one_prep<T>(p: *T, len: usize, idx: usize, dst: *T)
    req
        p[..len] |-> ?vs &*& foreach(vs, ?pred_) &*&
        0 <= idx &*& idx < len &*&
        points_to_::<T>(dst, _);
    ens
        array_one_hole::<T>(p, len, idx, vs, pred_) &*&
        array::<T>(p + idx, 1, cons(nth(idx, vs), nil)) &*&
        array_::<T>(dst, 1, _);
{
    array_extract_one::<T>(p, idx);
    points_to_limits(p + idx);
    close array(p + idx + 1, 0, nil);
    close array(p + idx, 1, cons(nth(idx, vs), nil));
    points_to__limits(dst);
    close array_(dst + 1, 0, nil);
    close array_(dst, 1, _);
    close array_one_hole::<T>(p, len, idx, vs, pred_);
}

lem array_copy_one_done<T>(p: *T, len: usize, idx: usize, vs: list<T>, dst: *T, pred_: pred(T))
    req
        array_one_hole::<T>(p, len, idx, vs, pred_) &*&
        array::<T>(p + idx, 1, cons(nth(idx, vs), nil)) &*&
        array::<T>(dst, 1, cons(nth(idx, vs), nil));
    ens
        p[..len] |-> vs &*& foreach(vs, pred_) &*&
        *dst |-> nth(idx, vs);
{
    open array_one_hole::<T>(p, len, idx, vs, pred_);
    open array(p + idx, 1, _);
    open array(p + idx + 1, 0, _);
    array_put_one::<T>(p, len, idx, vs, nth(idx, vs), pred_);
    update_list_id(idx, vs);
    open array(dst, 1, _);
    open array(dst + 1, 0, _);
}

lem sort4_pair_ordered<t>(lt: fix(t, t, bool), x0: t, x1: t, c: bool)
    req strict_weak_order::<t>(lt, ?swo_w) &*& c == lt(x1, x0);
    ens strict_weak_order::<t>(lt, swo_w) &*& !lt(if c { x0 } else { x1 }, if c { x1 } else { x0 });
{
    if c {
        swo_asymm(lt, x1, x0);
    }
}

lem sort4_sorted_helper<t>(
    lt: fix(t, t, bool),
    va: t,
    vb: t,
    vc: t,
    vd: t,
    c3: bool,
    c4: bool,
    c5: bool
)
    req
        strict_weak_order::<t>(lt, ?swo_w) &*&
        !lt(vb, va) &*& !lt(vd, vc) &*&
        c3 == lt(vc, va) &*&
        c4 == lt(vd, vb) &*&
        c5 == lt(
            if c4 { vd } else if c3 { vb } else { vc },
            if c3 { va } else if c4 { vc } else { vb }
        );
    ens
        strict_weak_order::<t>(lt, swo_w) &*&
        sorted_by(
            lt,
            cons(
                if c3 { vc } else { va },
                cons(
                    if c5 { if c4 { vd } else if c3 { vb } else { vc } } else { if c3 { va } else if c4 { vc } else { vb } },
                    cons(
                        if c5 { if c3 { va } else if c4 { vc } else { vb } } else { if c4 { vd } else if c3 { vb } else { vc } },
                        cons(if c4 { vb } else { vd }, nil)
                    )
                )
            )
        ) == true;
{
    let vmin = if c3 { vc } else { va };
    let vmax = if c4 { vb } else { vd };
    let vul = if c3 { va } else if c4 { vc } else { vb };
    let vur = if c4 { vd } else if c3 { vb } else { vc };
    if c3 {
        swo_asymm(lt, vc, va);
    }
    if c4 {
        swo_asymm(lt, vd, vb);
    }
    if c3 {
        if c4 {
            // vmin = vc, vul = va, vur = vd, vmax = vb
            // !lt(va, vc), !lt(vd, vc), !lt(vb, va), !lt(vb, vd)
        } else {
            // vmin = vc, vul = va, vur = vb, vmax = vd
            swo_le_trans(lt, vc, va, vb);
            swo_le_trans(lt, va, vb, vd);
        }
    } else {
        if c4 {
            // vmin = va, vul = vc, vur = vd, vmax = vb
            swo_le_trans(lt, va, vc, vd);
            swo_le_trans(lt, vc, vd, vb);
        } else {
            // vmin = va, vul = vb, vur = vc, vmax = vd
        }
    }
    assert !lt(vul, vmin) &*& !lt(vur, vmin) &*& !lt(vmax, vul) &*& !lt(vmax, vur);
    if c5 {
        swo_asymm(lt, vur, vul);
    }
}

lem sort4_sorted_from_rel<t>(
    lt: fix(t, t, bool),
    vs: list<t>,
    ia: usize, ib: usize, ic: usize, id: usize,
    imin: usize, iul: usize, iur: usize, imax: usize,
    ilo: usize, ihi: usize,
    c1: bool, c2: bool, c3: bool, c4: bool, c5: bool
)
    req
        strict_weak_order::<t>(lt, ?swo_w) &*&
        length(vs) == 4 &*&
        ia == (if c1 { 1 } else { 0 }) &*&
        ib == (if c1 { 0 } else { 1 }) &*&
        ic == 2 + (if c2 { 1 } else { 0 }) &*&
        id == 2 + (if c2 { 0 } else { 1 }) &*&
        c1 == lt(nth(1, vs), nth(0, vs)) &*&
        c2 == lt(nth(3, vs), nth(2, vs)) &*&
        c3 == lt(nth(ic, vs), nth(ia, vs)) &*&
        c4 == lt(nth(id, vs), nth(ib, vs)) &*&
        c5 == lt(nth(iur, vs), nth(iul, vs)) &*&
        sort4_step2_rel(ia, ib, ic, id, imin, iul, iur, imax, c3, c4) &*&
        sort4_step3_rel(iul, iur, ilo, ihi, c5);
    ens
        strict_weak_order::<t>(lt, swo_w) &*&
        sorted_by(
            lt,
            cons(nth(imin, vs), cons(nth(ilo, vs), cons(nth(ihi, vs), cons(nth(imax, vs), nil))))
        ) == true;
{
    open sort4_step2_rel(ia, ib, ic, id, imin, iul, iur, imax, c3, c4);
    open sort4_step3_rel(iul, iur, ilo, ihi, c5);
    nth_ite(c1, 1, 0, vs);
    nth_ite(c1, 0, 1, vs);
    sort4_pair_ordered(lt, nth(0, vs), nth(1, vs), c1);
    if c2 {
        assert ic == 3 &*& id == 2;
    } else {
        assert ic == 2 &*& id == 3;
    }
    sort4_pair_ordered(lt, nth(2, vs), nth(3, vs), c2);
    nth_ite(c3, ic, ia, vs);
    nth_ite(c4, ib, id, vs);
    nth_ite(c4, ic, ib, vs);
    nth_ite(c3, ia, if c4 { ic } else { ib }, vs);
    nth_ite(c3, ib, ic, vs);
    nth_ite(c4, id, if c3 { ib } else { ic }, vs);
    nth_ite(c5, iur, iul, vs);
    nth_ite(c5, iul, iur, vs);
    sort4_sorted_helper(lt, nth(ia, vs), nth(ib, vs), nth(ic, vs), nth(id, vs), c3, c4, c5);
}

// ===== Zero-One Principle & Sorting Network Proofs (sort9_optimal, sort13_optimal) =====

fix lt_bool(a: bool, b: bool) -> bool { !a && b }

fix map_thresh<t>(lt: fix(t, t, bool), p: t, xs: list<t>) -> list<bool> {
    match xs {
        nil => nil,
        cons(x, xs0) => cons(!lt(x, p), map_thresh(lt, p, xs0))
    }
}

lem length_map_thresh<t>(lt: fix(t, t, bool), p: t, xs: list<t>)
    req true;
    ens length(map_thresh(lt, p, xs)) == length(xs);
{
    match xs { nil => {} cons(x, xs0) => { length_map_thresh(lt, p, xs0); } }
}

lem nth_map_thresh<t>(lt: fix(t, t, bool), p: t, i: i32, xs: list<t>)
    req 0 <= i &*& i < length(xs);
    ens nth(i, map_thresh(lt, p, xs)) == !lt(nth(i, xs), p);
{
    match xs { nil => {} cons(x, xs0) => { if i != 0 { nth_map_thresh(lt, p, i - 1, xs0); } } }
}

lem map_thresh_update<t>(lt: fix(t, t, bool), p: t, idx: i32, val: t, xs: list<t>)
    req 0 <= idx &*& idx < length(xs);
    ens map_thresh(lt, p, update_list(idx, val, xs)) == update_list(idx, !lt(val, p), map_thresh(lt, p, xs));
{
    match xs { nil => {} cons(x, xs0) => { if idx != 0 { map_thresh_update(lt, p, idx - 1, val, xs0); } } }
}

fix bswap_list(xs: list<bool>, i: i32, j: i32) -> list<bool> {
    update_list(j, nth(i, xs) || nth(j, xs), update_list(i, nth(i, xs) && nth(j, xs), xs))
}

lem swap_if_less_bool_step(xs: list<bool>, i: i32, j: i32)
    req 0 <= i &*& i < length(xs) &*& 0 <= j &*& j < length(xs) &*& i != j;
    ens swap_if_less_list(lt_bool, xs, i, j) == bswap_list(xs, i, j);
{
    let a = nth(i, xs);
    let b = nth(j, xs);
    if a {
        if b { update_list_id(i, xs); update_list_id(j, xs); } else {}
    } else {
        if b { update_list_id(i, xs); update_list_id(j, xs); }
        else { update_list_id(i, xs); update_list_id(j, xs); }
    }
}

lem thresh_commutes_bswap<t>(lt: fix(t, t, bool), p: t, xs: list<t>, a: i32, b: i32)
    req strict_weak_order::<t>(lt, ?swo_w) &*& 0 <= a &*& a < length(xs) &*& 0 <= b &*& b < length(xs) &*& a != b;
    ens strict_weak_order::<t>(lt, swo_w) &*&
        map_thresh(lt, p, swap_if_less_list(lt, xs, a, b)) ==
        bswap_list(map_thresh(lt, p, xs), a, b);
{
    let x = nth(a, xs);
    let y = nth(b, xs);
    let bs = map_thresh(lt, p, xs);
    length_map_thresh(lt, p, xs);
    nth_map_thresh(lt, p, a, xs);
    nth_map_thresh(lt, p, b, xs);
    let bx = !lt(x, p);
    let by_ = !lt(y, p);
    open strict_weak_order::<t>(lt, swo_w);
    assert is_swo_witness::<t>(?wf, lt);
    if bx == by_ {
        if lt(y, x) {
            map_thresh_update(lt, p, a, y, xs);
            map_thresh_update(lt, p, b, x, update_list(a, y, xs));
            update_list_id(a, bs);
            update_list_id(b, bs);
        }
    } else if !bx && by_ {
        if lt(y, x) { wf(y, x, p); }
    } else {
        if !lt(y, x) {
            if lt(x, y) { wf(x, y, p); }
            else {
                if lt(p, x) { wf(y, p, x); }
                else { wf(y, x, p); }
            }
        }
        assert lt(y, x) == true;
        map_thresh_update(lt, p, a, y, xs);
        map_thresh_update(lt, p, b, x, update_list(a, y, xs));
    }
    close strict_weak_order::<t>(lt, swo_w);
    swap_if_less_bool_step(bs, a, b);
}

lem find_inversion<t>(lt: fix(t, t, bool), xs: list<t>) -> i32
    req sorted_by(lt, xs) == false;
    ens 0 <= result &*& result + 1 < length(xs) &*& lt(nth(result + 1, xs), nth(result, xs)) == true;
{
    match xs {
        nil => { assert false; }
        cons(x, xs0) => {
            match xs0 {
                nil => { assert false; }
                cons(y, ys0) => {
                    if lt(y, x) { return 0; }
                    else { let k = find_inversion(lt, xs0); return k + 1; }
                }
            }
        }
    }
}

lem sorted_by_bool_at(bs: list<bool>, k: i32)
    req sorted_by(lt_bool, bs) == true &*& 0 <= k &*& k + 1 < length(bs);
    ens !nth(k, bs) || nth(k + 1, bs);
{
    match bs {
        nil => {}
        cons(x, xs0) => {
            match xs0 {
                nil => {}
                cons(y, ys0) => { if k != 0 { sorted_by_bool_at(xs0, k - 1); } }
            }
        }
    }
}

pred swap_step_rel<t>(lt: fix(t, t, bool), xs: list<t>, a: i32, b: i32, ys: list<t>) =
    ys == swap_if_less_list(lt, xs, a, b);

pred net_trace<t>(lt: fix(t, t, bool), pairs: list<pair<i32, i32>>, xs: list<t>, ys: list<t>) =
    match pairs {
        nil => ys == xs,
        cons(p, rest) =>
            match p {
                pair(a, b) =>
                    exists::<list<t>>(?mid) &*&
                    swap_step_rel::<t>(lt, xs, a, b, mid) &*&
                    net_trace(lt, rest, mid, ys)
            }
    };

pred net_trace_rev<t>(lt: fix(t, t, bool), rev_pairs: list<pair<i32, i32>>, xs: list<t>, ys: list<t>) =
    match rev_pairs {
        nil => ys == xs,
        cons(p, prev) =>
            match p {
                pair(a, b) =>
                    exists::<list<t>>(?mid) &*&
                    net_trace_rev(lt, prev, xs, mid) &*&
                    swap_step_rel::<t>(lt, mid, a, b, ys)
            }
    };

pred net_acc<t>(ord: option<fix(t, t, bool)>, rev_pairs: list<pair<i32, i32>>, xs: list<t>, cur: list<t>) =
    match ord {
        none => true,
        some(lt) =>
            is_perm(cur, xs) == true &*&
            net_trace_rev::<t>(lt, rev_pairs, xs, cur)
    };

lem net_acc_init<t>(ord: option<fix(t, t, bool)>, xs: list<t>)
    req true;
    ens net_acc::<t>(ord, nil, xs, xs);
{
    match ord {
        none => {}
        some(lt) => {
            is_perm_refl(xs);
            close net_trace_rev::<t>(lt, nil, xs, xs);
        }
    }
    close net_acc::<t>(ord, nil, xs, xs);
}

lem net_acc_step<T>(v_base: *mut T, len: usize, ord: option<fix(T, T, bool)>, a: i32, b: i32)
    req
        v_base[..len] |-> ?nxt &*&
        net_acc::<T>(ord, ?rp, ?xs, ?cur) &*&
        match ord {
            none => true,
            some(lt) => swap_step_rel::<T>(lt, cur, a, b, nxt) &*& is_perm(nxt, cur) == true
        };
    ens
        v_base[..len] |-> nxt &*&
        net_acc::<T>(ord, cons(pair(a, b), rp), xs, nxt);
{
    open net_acc::<T>(ord, rp, xs, cur);
    match ord {
        none => {}
        some(lt) => {
            is_perm_trans(nxt, cur, xs);
            close exists::<list<T>>(cur);
            close net_trace_rev::<T>(lt, cons(pair(a, b), rp), xs, nxt);
        }
    }
    close net_acc::<T>(ord, cons(pair(a, b), rp), xs, nxt);
}

lem net_trace_rev_to_fwd_aux<t>(lt: fix(t, t, bool), rp: list<pair<i32, i32>>, acc_p: list<pair<i32, i32>>, xs: list<t>, mid: list<t>, ys: list<t>)
    req net_trace_rev::<t>(lt, rp, xs, mid) &*& net_trace::<t>(lt, acc_p, mid, ys);
    ens net_trace::<t>(lt, append(reverse(rp), acc_p), xs, ys);
{
    open net_trace_rev::<t>(lt, rp, xs, mid);
    match rp {
        nil => {}
        cons(p, prev) => {
            match p {
                pair(a, b) => {
                    open exists::<list<t>>(?m0);
                    close exists::<list<t>>(mid);
                    close net_trace::<t>(lt, cons(pair(a, b), acc_p), m0, ys);
                    net_trace_rev_to_fwd_aux(lt, prev, cons(pair(a, b), acc_p), xs, m0, ys);
                    append_assoc(reverse(prev), cons(pair(a, b), nil), acc_p);
                }
            }
        }
    }
}

lem net_trace_rev_to_fwd<t>(lt: fix(t, t, bool), rp: list<pair<i32, i32>>, xs: list<t>, ys: list<t>)
    req net_trace_rev::<t>(lt, rp, xs, ys);
    ens net_trace::<t>(lt, reverse(rp), xs, ys);
{
    close net_trace::<t>(lt, nil, ys, ys);
    net_trace_rev_to_fwd_aux(lt, rp, nil, xs, ys, ys);
    append_nil(reverse(rp));
}

pred bnet_trace(pairs: list<pair<i32, i32>>, xs: list<bool>, ys: list<bool>) =
    match pairs {
        nil => ys == xs,
        cons(p, rest) =>
            match p {
                pair(a, b) =>
                    exists::<list<bool>>(?mid) &*&
                    mid == bswap_list(xs, a, b) &*&
                    bnet_trace(rest, mid, ys)
            }
    };

fix valid_net(net: list<pair<i32, i32>>, n: i32) -> bool {
    match net {
        nil => true,
        cons(p, rest) => match p { pair(a, b) => 0 <= a && a < n && 0 <= b && b < n && a != b && valid_net(rest, n) }
    }
}

lem drop_net_trace<t>(lt: fix(t, t, bool), pairs: list<pair<i32, i32>>, xs: list<t>, ys: list<t>)
    req net_trace::<t>(lt, pairs, xs, ys);
    ens true;
{
    open net_trace::<t>(lt, pairs, xs, ys);
    match pairs {
        nil => {}
        cons(p, rest) => { match p { pair(a, b) => { open exists::<list<t>>(?mid); open swap_step_rel::<t>(lt, xs, a, b, mid); drop_net_trace(lt, rest, mid, ys); } } }
    }
}

lem net_trace_to_bnet<t>(lt: fix(t, t, bool), thresh: t, pairs: list<pair<i32, i32>>, xs: list<t>, ys: list<t>)
    req net_trace::<t>(lt, pairs, xs, ys) &*&
        strict_weak_order::<t>(lt, ?swo_w) &*&
        valid_net(pairs, length(xs)) == true;
    ens strict_weak_order::<t>(lt, swo_w) &*&
        length(ys) == length(xs) &*&
        bnet_trace(pairs, map_thresh(lt, thresh, xs), map_thresh(lt, thresh, ys));
{
    open net_trace::<t>(lt, pairs, xs, ys);
    match pairs {
        nil => { close bnet_trace(nil, map_thresh(lt, thresh, xs), map_thresh(lt, thresh, ys)); }
        cons(p, rest) => {
            match p {
                pair(a, b) => {
                    open exists::<list<t>>(?mid);
                    open swap_step_rel::<t>(lt, xs, a, b, mid);
                    thresh_commutes_bswap(lt, thresh, xs, a, b);
                    net_trace_to_bnet(lt, thresh, rest, mid, ys);
                    close exists::<list<bool>>(map_thresh(lt, thresh, mid));
                    close bnet_trace(pairs, map_thresh(lt, thresh, xs), map_thresh(lt, thresh, ys));
                }
            }
        }
    }
}

lem bnet_step_fwd(a: i32, b: i32, xs: list<bool>, ys: list<bool>) -> list<bool>
    req bnet_trace(cons(pair(a, b), ?rest), xs, ys);
    ens bnet_trace(rest, result, ys) &*& result == bswap_list(xs, a, b);
{
    open bnet_trace(cons(pair(a, b), rest), xs, ys);
    open exists::<list<bool>>(?mid);
    return mid;
}

// --- 9-element optimal sorting network (25 comparators) ---
inductive b9 = B9(bool, bool, bool, bool, bool, bool, bool, bool, bool);
fix b9_list(x: b9) -> list<bool> {
    match x { B9(b0, b1, b2, b3, b4, b5, b6, b7, b8) => cons(b0, cons(b1, cons(b2, cons(b3, cons(b4, cons(b5, cons(b6, cons(b7, cons(b8, nil))))))))) }
}
fix bsorted9(x: b9) -> bool {
    match x { B9(b0, b1, b2, b3, b4, b5, b6, b7, b8) => (!b0 || b1) && (!b1 || b2) && (!b2 || b3) && (!b3 || b4) && (!b4 || b5) && (!b5 || b6) && (!b6 || b7) && (!b7 || b8) }
}
fix b9_s1(x: b9) -> b9 { match x { B9(b0, b1, b2, b3, b4, b5, b6, b7, b8) => B9(b0 && b3, b1 && b7, b2 && b5, b0 || b3, b4 && b8, b2 || b5, b6, b1 || b7, b4 || b8) } }
fix b9_s2(x: b9) -> b9 { match x { B9(b0, b1, b2, b3, b4, b5, b6, b7, b8) => B9(b0 && b7, b1, b2 && b4, b3 && b8, b2 || b4, b5 && b6, b5 || b6, b0 || b7, b3 || b8) } }
fix b9_s3(x: b9) -> b9 { match x { B9(b0, b1, b2, b3, b4, b5, b6, b7, b8) => B9(b0 && b2, b1 && b3, b0 || b2, b1 || b3, b4 && b5, b4 || b5, b6, b7 && b8, b7 || b8) } }
fix b9_s4(x: b9) -> b9 { match x { B9(b0, b1, b2, b3, b4, b5, b6, b7, b8) => B9(b0, b1 && b4, b2, b3 && b6, b1 || b4, b5 && b7, b3 || b6, b5 || b7, b8) } }
fix b9_s5(x: b9) -> b9 { match x { B9(b0, b1, b2, b3, b4, b5, b6, b7, b8) => B9(b0 && b1, b0 || b1, b2 && b4, b3 && b5, b2 || b4, b3 || b5, b6 && b8, b7, b6 || b8) } }
fix b9_s6(x: b9) -> b9 { match x { B9(b0, b1, b2, b3, b4, b5, b6, b7, b8) => B9(b0, b1, b2 && b3, b2 || b3, b4 && b5, b4 || b5, b6 && b7, b6 || b7, b8) } }
fix b9_s7(x: b9) -> b9 { match x { B9(b0, b1, b2, b3, b4, b5, b6, b7, b8) => B9(b0, b1 && b2, b1 || b2, b3 && b4, b3 || b4, b5 && b6, b5 || b6, b7, b8) } }

pred b9_rel(k: i32, x: b9, y: b9) =
    if k == 1 { y == b9_s1(x) }
    else if k == 2 { y == b9_s2(x) }
    else if k == 3 { y == b9_s3(x) }
    else if k == 4 { y == b9_s4(x) }
    else if k == 5 { y == b9_s5(x) }
    else if k == 6 { y == b9_s6(x) }
    else { y == b9_s7(x) };

lem b9_adv_l1(x: b9, ys: list<bool>) -> b9
    req bnet_trace(cons(pair(0,3), cons(pair(1,7), cons(pair(2,5), cons(pair(4,8), ?rest)))), b9_list(x), ys);
    ens bnet_trace(rest, b9_list(result), ys) &*& b9_rel(1, x, result);
{
    let m1 = bnet_step_fwd(0, 3, b9_list(x), ys);
    let m2 = bnet_step_fwd(1, 7, m1, ys);
    let m3 = bnet_step_fwd(2, 5, m2, ys);
    let m4 = bnet_step_fwd(4, 8, m3, ys);
    match x { B9(b0,b1,b2,b3,b4,b5,b6,b7,b8) => { close b9_rel(1, x, b9_s1(x)); return b9_s1(x); } }
}
lem b9_adv_l2(x: b9, ys: list<bool>) -> b9
    req bnet_trace(cons(pair(0,7), cons(pair(2,4), cons(pair(3,8), cons(pair(5,6), ?rest)))), b9_list(x), ys);
    ens bnet_trace(rest, b9_list(result), ys) &*& b9_rel(2, x, result);
{
    let m1 = bnet_step_fwd(0, 7, b9_list(x), ys);
    let m2 = bnet_step_fwd(2, 4, m1, ys);
    let m3 = bnet_step_fwd(3, 8, m2, ys);
    let m4 = bnet_step_fwd(5, 6, m3, ys);
    match x { B9(b0,b1,b2,b3,b4,b5,b6,b7,b8) => { close b9_rel(2, x, b9_s2(x)); return b9_s2(x); } }
}
lem b9_adv_l3(x: b9, ys: list<bool>) -> b9
    req bnet_trace(cons(pair(0,2), cons(pair(1,3), cons(pair(4,5), cons(pair(7,8), ?rest)))), b9_list(x), ys);
    ens bnet_trace(rest, b9_list(result), ys) &*& b9_rel(3, x, result);
{
    let m1 = bnet_step_fwd(0, 2, b9_list(x), ys);
    let m2 = bnet_step_fwd(1, 3, m1, ys);
    let m3 = bnet_step_fwd(4, 5, m2, ys);
    let m4 = bnet_step_fwd(7, 8, m3, ys);
    match x { B9(b0,b1,b2,b3,b4,b5,b6,b7,b8) => { close b9_rel(3, x, b9_s3(x)); return b9_s3(x); } }
}
lem b9_adv_l4(x: b9, ys: list<bool>) -> b9
    req bnet_trace(cons(pair(1,4), cons(pair(3,6), cons(pair(5,7), ?rest))), b9_list(x), ys);
    ens bnet_trace(rest, b9_list(result), ys) &*& b9_rel(4, x, result);
{
    let m1 = bnet_step_fwd(1, 4, b9_list(x), ys);
    let m2 = bnet_step_fwd(3, 6, m1, ys);
    let m3 = bnet_step_fwd(5, 7, m2, ys);
    match x { B9(b0,b1,b2,b3,b4,b5,b6,b7,b8) => { close b9_rel(4, x, b9_s4(x)); return b9_s4(x); } }
}
lem b9_adv_l5(x: b9, ys: list<bool>) -> b9
    req bnet_trace(cons(pair(0,1), cons(pair(2,4), cons(pair(3,5), cons(pair(6,8), ?rest)))), b9_list(x), ys);
    ens bnet_trace(rest, b9_list(result), ys) &*& b9_rel(5, x, result);
{
    let m1 = bnet_step_fwd(0, 1, b9_list(x), ys);
    let m2 = bnet_step_fwd(2, 4, m1, ys);
    let m3 = bnet_step_fwd(3, 5, m2, ys);
    let m4 = bnet_step_fwd(6, 8, m3, ys);
    match x { B9(b0,b1,b2,b3,b4,b5,b6,b7,b8) => { close b9_rel(5, x, b9_s5(x)); return b9_s5(x); } }
}
lem b9_adv_l6(x: b9, ys: list<bool>) -> b9
    req bnet_trace(cons(pair(2,3), cons(pair(4,5), cons(pair(6,7), ?rest))), b9_list(x), ys);
    ens bnet_trace(rest, b9_list(result), ys) &*& b9_rel(6, x, result);
{
    let m1 = bnet_step_fwd(2, 3, b9_list(x), ys);
    let m2 = bnet_step_fwd(4, 5, m1, ys);
    let m3 = bnet_step_fwd(6, 7, m2, ys);
    match x { B9(b0,b1,b2,b3,b4,b5,b6,b7,b8) => { close b9_rel(6, x, b9_s6(x)); return b9_s6(x); } }
}
lem b9_adv_l7(x: b9, ys: list<bool>) -> b9
    req bnet_trace(cons(pair(1,2), cons(pair(3,4), cons(pair(5,6), nil))), b9_list(x), ys);
    ens ys == b9_list(result) &*& b9_rel(7, x, result);
{
    let m1 = bnet_step_fwd(1, 2, b9_list(x), ys);
    let m2 = bnet_step_fwd(3, 4, m1, ys);
    let m3 = bnet_step_fwd(5, 6, m2, ys);
    open bnet_trace(nil, m3, ys);
    match x { B9(b0,b1,b2,b3,b4,b5,b6,b7,b8) => { close b9_rel(7, x, b9_s7(x)); return b9_s7(x); } }
}

fix net9_pairs() -> list<pair<i32, i32>> {
    cons(pair(0,3), cons(pair(1,7), cons(pair(2,5), cons(pair(4,8),
    cons(pair(0,7), cons(pair(2,4), cons(pair(3,8), cons(pair(5,6),
    cons(pair(0,2), cons(pair(1,3), cons(pair(4,5), cons(pair(7,8),
    cons(pair(1,4), cons(pair(3,6), cons(pair(5,7),
    cons(pair(0,1), cons(pair(2,4), cons(pair(3,5), cons(pair(6,8),
    cons(pair(2,3), cons(pair(4,5), cons(pair(6,7),
    cons(pair(1,2), cons(pair(3,4), cons(pair(5,6), nil)))))))))))))))))))))))))
}

lem net9_bool_ok(t1: b9, t2: b9, t3: b9, t4: b9, t5: b9, t6: b9, t7: b9)
    req b9_rel(1, ?t0, t1) &*& b9_rel(2, t1, t2) &*& b9_rel(3, t2, t3) &*&
        b9_rel(4, t3, t4) &*& b9_rel(5, t4, t5) &*& b9_rel(6, t5, t6) &*& b9_rel(7, t6, t7);
    ens bsorted9(t7) == true;
{
    open b9_rel(1, t0, t1);
    match t0 { B9(x0,x1,x2,x3,x4,x5,x6,x7,x8) => {
        match t1 { B9(b0,b1,b2,b3,b4,b5,b6,b7,b8) => {
            assert (!b0 || b3) && (!b1 || b7) && (!b2 || b5) && (!b4 || b8);
            if b0 {} else {} if b1 {} else {} if b2 {} else {} if b3 {} else {}
            if b4 {} else {} if b5 {} else {} if b6 {} else {} if b7 {} else {} if b8 {} else {}
            open b9_rel(2, t1, t2);
            open b9_rel(3, t2, t3);
            open b9_rel(4, t3, t4);
            open b9_rel(5, t4, t5);
            open b9_rel(6, t5, t6);
            open b9_rel(7, t6, t7);
        }}
    }}
}

lem bsorted9_to_list(x: b9)
    req bsorted9(x) == true;
    ens sorted_by(lt_bool, b9_list(x)) == true;
{ match x { B9(b0,b1,b2,b3,b4,b5,b6,b7,b8) => {} } }

lem net9_bnet_sorted(xs: list<bool>, ys: list<bool>)
    req bnet_trace(net9_pairs(), xs, ys) &*& length(xs) == 9;
    ens sorted_by(lt_bool, ys) == true;
{
    match xs { nil => {} cons(x0, s1) => {
    match s1 { nil => {} cons(x1, s2) => {
    match s2 { nil => {} cons(x2, s3) => {
    match s3 { nil => {} cons(x3, s4) => {
    match s4 { nil => {} cons(x4, s5) => {
    match s5 { nil => {} cons(x5, s6) => {
    match s6 { nil => {} cons(x6, s7) => {
    match s7 { nil => {} cons(x7, s8) => {
    match s8 { nil => {} cons(x8, s9) => {
    match s9 { cons(u, v) => {} nil => {
        let t0 = B9(x0, x1, x2, x3, x4, x5, x6, x7, x8);
        let t1 = b9_adv_l1(t0, ys);
        let t2 = b9_adv_l2(t1, ys);
        let t3 = b9_adv_l3(t2, ys);
        let t4 = b9_adv_l4(t3, ys);
        let t5 = b9_adv_l5(t4, ys);
        let t6 = b9_adv_l6(t5, ys);
        let t7 = b9_adv_l7(t6, ys);
        net9_bool_ok(t1, t2, t3, t4, t5, t6, t7);
        bsorted9_to_list(t7);
    }}}}}}}}}}}}}}}}}}}}
}

lem net9_sorted<t>(lt: fix(t, t, bool), xs: list<t>, ys: list<t>)
    req net_trace::<t>(lt, net9_pairs(), xs, ys) &*&
        strict_weak_order::<t>(lt, ?swo_w) &*& length(xs) == 9;
    ens strict_weak_order::<t>(lt, swo_w) &*& sorted_by(lt, ys) == true;
{
    if !sorted_by(lt, ys) {
        let k = find_inversion(lt, ys);
        let p = nth(k, ys);
        net_trace_to_bnet(lt, p, net9_pairs(), xs, ys);
        length_map_thresh(lt, p, xs);
        length_map_thresh(lt, p, ys);
        net9_bnet_sorted(map_thresh(lt, p, xs), map_thresh(lt, p, ys));
        sorted_by_bool_at(map_thresh(lt, p, ys), k);
        nth_map_thresh(lt, p, k, ys);
        nth_map_thresh(lt, p, k + 1, ys);
        open strict_weak_order::<t>(lt, swo_w);
        assert is_swo_witness::<t>(?wf, lt);
        wf(p, p, p);
    } else {
        drop_net_trace(lt, net9_pairs(), xs, ys);
    }
}

// --- 13-element optimal sorting network (45 comparators, decomposed at step 17) ---
inductive b13 = B13(bool, bool, bool, bool, bool, bool, bool, bool, bool, bool, bool, bool, bool);
fix b13_list(x: b13) -> list<bool> {
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => cons(b0, cons(b1, cons(b2, cons(b3, cons(b4, cons(b5, cons(b6, cons(b7, cons(b8, cons(b9, cons(b10, cons(b11, cons(b12, nil))))))))))))) }
}
fix bsorted13(x: b13) -> bool {
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => (!b0||b1)&&(!b1||b2)&&(!b2||b3)&&(!b3||b4)&&(!b4||b5)&&(!b5||b6)&&(!b6||b7)&&(!b7||b8)&&(!b8||b9)&&(!b9||b10)&&(!b10||b11)&&(!b11||b12) }
}
fix b13_s1a(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0&&b12, b1&&b10, b2&&b9, b3, b4, b5, b6, b7, b8, b2||b9, b1||b10, b11, b0||b12) } }
fix b13_s1b(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1, b2, b3&&b7, b4, b5&&b11, b6&&b8, b3||b7, b6||b8, b9, b10, b5||b11, b12) } }
fix b13_s1(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0&&b12, b1&&b10, b2&&b9, b3&&b7, b4, b5&&b11, b6&&b8, b3||b7, b6||b8, b2||b9, b1||b10, b5||b11, b0||b12) } }
fix b13_s2a(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1&&b6, b2&&b3, b2||b3, b4, b5, b1||b6, b7, b8, b9, b10, b11, b12) } }
fix b13_s2b(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1, b2, b3, b4&&b11, b5, b6, b7&&b9, b8&&b10, b7||b9, b8||b10, b4||b11, b12) } }
fix b13_s2(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1&&b6, b2&&b3, b2||b3, b4&&b11, b5, b1||b6, b7&&b9, b8&&b10, b7||b9, b8||b10, b4||b11, b12) } }
fix b13_s3a(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0&&b4, b1&&b2, b1||b2, b3&&b6, b0||b4, b5, b3||b6, b7, b8, b9, b10, b11, b12) } }
fix b13_s3b(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1, b2, b3, b4, b5, b6, b7&&b8, b7||b8, b9&&b10, b9||b10, b11&&b12, b11||b12) } }
fix b13_s3(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0&&b4, b1&&b2, b1||b2, b3&&b6, b0||b4, b5, b3||b6, b7&&b8, b7||b8, b9&&b10, b9||b10, b11&&b12, b11||b12) } }
fix b13_s4(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1, b2, b3, b4&&b6, b5&&b9, b4||b6, b7, b8&&b11, b5||b9, b10&&b12, b8||b11, b10||b12) } }
fix b13_s5a(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0&&b5, b1, b2, b3&&b8, b4, b0||b5, b6, b7, b3||b8, b9, b10, b11, b12) } }
fix b13_s5b(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1, b2, b3, b4&&b7, b5, b6&&b11, b4||b7, b8, b9&&b10, b9||b10, b6||b11, b12) } }
fix b13_s5(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0&&b5, b1, b2, b3&&b8, b4&&b7, b0||b5, b6&&b11, b4||b7, b3||b8, b9&&b10, b9||b10, b6||b11, b12) } }
fix b13_s6a(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0&&b1, b0||b1, b2&&b5, b3, b4, b2||b5, b6, b7, b8, b9, b10, b11, b12) } }
fix b13_s6b(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1, b2, b3, b4, b5, b6&&b9, b7&&b8, b7||b8, b6||b9, b10&&b11, b10||b11, b12) } }
fix b13_s6(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0&&b1, b0||b1, b2&&b5, b3, b4, b2||b5, b6&&b9, b7&&b8, b7||b8, b6||b9, b10&&b11, b10||b11, b12) } }
fix b13_s7(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1&&b3, b2&&b4, b1||b3, b2||b4, b5&&b6, b5||b6, b7, b8, b9&&b10, b9||b10, b11, b12) } }
fix b13_s8(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1&&b2, b1||b2, b3&&b4, b3||b4, b5&&b7, b6&&b8, b5||b7, b6||b8, b9, b10, b11, b12) } }
fix b13_s9(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1, b2&&b3, b2||b3, b4&&b5, b4||b5, b6&&b7, b6||b7, b8&&b9, b8||b9, b10, b11, b12) } }
fix b13_s10(x: b13) -> b13 { match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => B13(b0, b1, b2, b3&&b4, b3||b4, b5&&b6, b5||b6, b7, b8, b9, b10, b11, b12) } }

pred b13_rel(k: i32, x: b13, y: b13) =
    if k == 1 { y == b13_s1(x) }
    else if k == 2 { y == b13_s2(x) }
    else if k == 3 { y == b13_s3(x) }
    else if k == 4 { y == b13_s4(x) }
    else if k == 5 { y == b13_s5(x) }
    else if k == 6 { y == b13_s6(x) }
    else if k == 7 { y == b13_s7(x) }
    else if k == 8 { y == b13_s8(x) }
    else if k == 9 { y == b13_s9(x) }
    else { y == b13_s10(x) };

lem b13_adv_l1a(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(0,12), cons(pair(1,10), cons(pair(2,9), ?rest))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& result == b13_s1a(x);
{
    let m1 = bnet_step_fwd(0, 12, b13_list(x), ys);
    let m2 = bnet_step_fwd(1, 10, m1, ys);
    let m3 = bnet_step_fwd(2, 9, m2, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { return b13_s1a(x); } }
}
lem b13_adv_l1b(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(3,7), cons(pair(5,11), cons(pair(6,8), ?rest))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& result == b13_s1b(x);
{
    let m1 = bnet_step_fwd(3, 7, b13_list(x), ys);
    let m2 = bnet_step_fwd(5, 11, m1, ys);
    let m3 = bnet_step_fwd(6, 8, m2, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { return b13_s1b(x); } }
}
lem b13_adv_l1(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(0,12), cons(pair(1,10), cons(pair(2,9), cons(pair(3,7), cons(pair(5,11), cons(pair(6,8), ?rest)))))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& b13_rel(1, x, result);
{
    let mid = b13_adv_l1a(x, ys);
    let res = b13_adv_l1b(mid, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { close b13_rel(1, x, res); return res; } }
}

lem b13_adv_l2a(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(1,6), cons(pair(2,3), ?rest)), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& result == b13_s2a(x);
{
    let m1 = bnet_step_fwd(1, 6, b13_list(x), ys);
    let m2 = bnet_step_fwd(2, 3, m1, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { return b13_s2a(x); } }
}
lem b13_adv_l2b(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(4,11), cons(pair(7,9), cons(pair(8,10), ?rest))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& result == b13_s2b(x);
{
    let m1 = bnet_step_fwd(4, 11, b13_list(x), ys);
    let m2 = bnet_step_fwd(7, 9, m1, ys);
    let m3 = bnet_step_fwd(8, 10, m2, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { return b13_s2b(x); } }
}
lem b13_adv_l2(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(1,6), cons(pair(2,3), cons(pair(4,11), cons(pair(7,9), cons(pair(8,10), ?rest))))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& b13_rel(2, x, result);
{
    let mid = b13_adv_l2a(x, ys);
    let res = b13_adv_l2b(mid, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { close b13_rel(2, x, res); return res; } }
}

lem b13_adv_l3a(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(0,4), cons(pair(1,2), cons(pair(3,6), ?rest))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& result == b13_s3a(x);
{
    let m1 = bnet_step_fwd(0, 4, b13_list(x), ys);
    let m2 = bnet_step_fwd(1, 2, m1, ys);
    let m3 = bnet_step_fwd(3, 6, m2, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { return b13_s3a(x); } }
}
lem b13_adv_l3b(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(7,8), cons(pair(9,10), cons(pair(11,12), ?rest))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& result == b13_s3b(x);
{
    let m1 = bnet_step_fwd(7, 8, b13_list(x), ys);
    let m2 = bnet_step_fwd(9, 10, m1, ys);
    let m3 = bnet_step_fwd(11, 12, m2, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { return b13_s3b(x); } }
}
lem b13_adv_l3(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(0,4), cons(pair(1,2), cons(pair(3,6), cons(pair(7,8), cons(pair(9,10), cons(pair(11,12), ?rest)))))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& b13_rel(3, x, result);
{
    let mid = b13_adv_l3a(x, ys);
    let res = b13_adv_l3b(mid, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { close b13_rel(3, x, res); return res; } }
}

lem b13_adv_l4(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(4,6), cons(pair(5,9), cons(pair(8,11), cons(pair(10,12), ?rest)))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& b13_rel(4, x, result);
{
    let m1 = bnet_step_fwd(4, 6, b13_list(x), ys);
    let m2 = bnet_step_fwd(5, 9, m1, ys);
    let m3 = bnet_step_fwd(8, 11, m2, ys);
    let m4 = bnet_step_fwd(10, 12, m3, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { close b13_rel(4, x, b13_s4(x)); return b13_s4(x); } }
}

lem b13_adv_l5a(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(0,5), cons(pair(3,8), ?rest)), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& result == b13_s5a(x);
{
    let m1 = bnet_step_fwd(0, 5, b13_list(x), ys);
    let m2 = bnet_step_fwd(3, 8, m1, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { return b13_s5a(x); } }
}
lem b13_adv_l5b(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(4,7), cons(pair(6,11), cons(pair(9,10), ?rest))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& result == b13_s5b(x);
{
    let m1 = bnet_step_fwd(4, 7, b13_list(x), ys);
    let m2 = bnet_step_fwd(6, 11, m1, ys);
    let m3 = bnet_step_fwd(9, 10, m2, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { return b13_s5b(x); } }
}
lem b13_adv_l5(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(0,5), cons(pair(3,8), cons(pair(4,7), cons(pair(6,11), cons(pair(9,10), ?rest))))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& b13_rel(5, x, result);
{
    let mid = b13_adv_l5a(x, ys);
    let res = b13_adv_l5b(mid, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { close b13_rel(5, x, res); return res; } }
}

lem b13_adv_l6a(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(0,1), cons(pair(2,5), ?rest)), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& result == b13_s6a(x);
{
    let m1 = bnet_step_fwd(0, 1, b13_list(x), ys);
    let m2 = bnet_step_fwd(2, 5, m1, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { return b13_s6a(x); } }
}
lem b13_adv_l6b(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(6,9), cons(pair(7,8), cons(pair(10,11), ?rest))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& result == b13_s6b(x);
{
    let m1 = bnet_step_fwd(6, 9, b13_list(x), ys);
    let m2 = bnet_step_fwd(7, 8, m1, ys);
    let m3 = bnet_step_fwd(10, 11, m2, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { return b13_s6b(x); } }
}
lem b13_adv_l6(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(0,1), cons(pair(2,5), cons(pair(6,9), cons(pair(7,8), cons(pair(10,11), ?rest))))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& b13_rel(6, x, result);
{
    let mid = b13_adv_l6a(x, ys);
    let res = b13_adv_l6b(mid, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { close b13_rel(6, x, res); return res; } }
}

lem b13_adv_l7(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(1,3), cons(pair(2,4), cons(pair(5,6), cons(pair(9,10), ?rest)))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& b13_rel(7, x, result);
{
    let m1 = bnet_step_fwd(1, 3, b13_list(x), ys);
    let m2 = bnet_step_fwd(2, 4, m1, ys);
    let m3 = bnet_step_fwd(5, 6, m2, ys);
    let m4 = bnet_step_fwd(9, 10, m3, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { close b13_rel(7, x, b13_s7(x)); return b13_s7(x); } }
}
lem b13_adv_l8(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(1,2), cons(pair(3,4), cons(pair(5,7), cons(pair(6,8), ?rest)))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& b13_rel(8, x, result);
{
    let m1 = bnet_step_fwd(1, 2, b13_list(x), ys);
    let m2 = bnet_step_fwd(3, 4, m1, ys);
    let m3 = bnet_step_fwd(5, 7, m2, ys);
    let m4 = bnet_step_fwd(6, 8, m3, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { close b13_rel(8, x, b13_s8(x)); return b13_s8(x); } }
}
lem b13_adv_l9(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(2,3), cons(pair(4,5), cons(pair(6,7), cons(pair(8,9), ?rest)))), b13_list(x), ys);
    ens bnet_trace(rest, b13_list(result), ys) &*& b13_rel(9, x, result);
{
    let m1 = bnet_step_fwd(2, 3, b13_list(x), ys);
    let m2 = bnet_step_fwd(4, 5, m1, ys);
    let m3 = bnet_step_fwd(6, 7, m2, ys);
    let m4 = bnet_step_fwd(8, 9, m3, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { close b13_rel(9, x, b13_s9(x)); return b13_s9(x); } }
}
lem b13_adv_l10(x: b13, ys: list<bool>) -> b13
    req bnet_trace(cons(pair(3,4), cons(pair(5,6), nil)), b13_list(x), ys);
    ens ys == b13_list(result) &*& b13_rel(10, x, result);
{
    let m1 = bnet_step_fwd(3, 4, b13_list(x), ys);
    let m2 = bnet_step_fwd(5, 6, m1, ys);
    open bnet_trace(nil, m2, ys);
    match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => { close b13_rel(10, x, b13_s10(x)); return b13_s10(x); } }
}

fix net13_pairs() -> list<pair<i32, i32>> {
    cons(pair(0,12), cons(pair(1,10), cons(pair(2,9), cons(pair(3,7), cons(pair(5,11), cons(pair(6,8),
    cons(pair(1,6), cons(pair(2,3), cons(pair(4,11), cons(pair(7,9), cons(pair(8,10),
    cons(pair(0,4), cons(pair(1,2), cons(pair(3,6), cons(pair(7,8), cons(pair(9,10), cons(pair(11,12),
    cons(pair(4,6), cons(pair(5,9), cons(pair(8,11), cons(pair(10,12),
    cons(pair(0,5), cons(pair(3,8), cons(pair(4,7), cons(pair(6,11), cons(pair(9,10),
    cons(pair(0,1), cons(pair(2,5), cons(pair(6,9), cons(pair(7,8), cons(pair(10,11),
    cons(pair(1,3), cons(pair(2,4), cons(pair(5,6), cons(pair(9,10),
    cons(pair(1,2), cons(pair(3,4), cons(pair(5,7), cons(pair(6,8),
    cons(pair(2,3), cons(pair(4,5), cons(pair(6,7), cons(pair(8,9),
    cons(pair(3,4), cons(pair(5,6), nil)))))))))))))))))))))))))))))))))))))))))))))
}

fix b13_hasse_ok(x: b13) -> bool {
    match x {
        B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) =>
            (!b0 || b4) && (!b0 || b11) && (!b4 || b12) && (!b5 || b12) && (!b11 || b12) &&
            (!b1 || b2) && (!b1 || b3) && (!b1 || b7) &&
            (!b2 || b6) && (!b2 || b8) &&
            (!b3 || b6) && (!b3 || b9) &&
            (!b7 || b8) && (!b7 || b9) &&
            (!b6 || b10) && (!b8 || b10) && (!b9 || b10)
    }
}

lem net13_head_subA(a0: bool, a4: bool, a5: bool, a11: bool, a12: bool)
    req (!a0 || a12) && (!a5 || a11);
    ens (!(a0 && (a4 && a11)) || (a0 || (a4 && a11))) &&
        (!(a0 && (a4 && a11)) || ((a4 || a11) && a12)) &&
        (!(a0 || (a4 && a11)) || ((a4 || a11) || a12)) &&
        (!a5 || ((a4 || a11) || a12)) &&
        (!((a4 || a11) && a12) || ((a4 || a11) || a12));
{
    if a0 {} else {} if a4 {} else {} if a5 {} else {} if a11 {} else {} if a12 {} else {}
}

lem net13_head_subB(a1: bool, a2: bool, a3: bool, a6: bool, a7: bool, a8: bool, a9: bool, a10: bool)
    req (!a1 || a10) && (!a2 || a9) && (!a3 || a7) && (!a6 || a8);
    ens (!((a1&&a6)&&(a2&&a3)) || ((a1&&a6)||(a2&&a3))) &&
        (!((a1&&a6)&&(a2&&a3)) || ((a2||a3)&&(a1||a6))) &&
        (!((a1&&a6)&&(a2&&a3)) || ((a7&&a9)&&(a8&&a10))) &&
        (!((a1&&a6)||(a2&&a3)) || ((a2||a3)||(a1||a6))) &&
        (!((a1&&a6)||(a2&&a3)) || ((a7&&a9)||(a8&&a10))) &&
        (!((a2||a3)&&(a1||a6)) || ((a2||a3)||(a1||a6))) &&
        (!((a2||a3)&&(a1||a6)) || ((a7||a9)&&(a8||a10))) &&
        (!((a7&&a9)&&(a8&&a10)) || ((a7&&a9)||(a8&&a10))) &&
        (!((a7&&a9)&&(a8&&a10)) || ((a7||a9)&&(a8||a10))) &&
        (!((a2||a3)||(a1||a6)) || ((a7||a9)||(a8||a10))) &&
        (!((a7&&a9)||(a8&&a10)) || ((a7||a9)||(a8||a10))) &&
        (!((a7||a9)&&(a8||a10)) || ((a7||a9)||(a8||a10)));
{
    if a1 {} else {} if a2 {} else {} if a3 {} else {} if a6 {} else {}
    if a7 {} else {} if a8 {} else {} if a9 {} else {} if a10 {} else {}
}

lem net13_head_ok(t0: b13, t1: b13, t2: b13, t3: b13)
    req b13_rel(1, t0, t1) &*& b13_rel(2, t1, t2) &*& b13_rel(3, t2, t3);
    ens b13_hasse_ok(t3) == true;
{
    open b13_rel(1, t0, t1);
    open b13_rel(2, t1, t2);
    open b13_rel(3, t2, t3);
    match t0 { B13(x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12) => {
        match t1 { B13(a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12) => {
            net13_head_subA(a0, a4, a5, a11, a12);
            net13_head_subB(a1, a2, a3, a6, a7, a8, a9, a10);
        }}
    }}
}

lem net13_tail_ok(t3: b13, t4: b13, t5: b13, t6: b13, t7: b13, t8: b13, t9: b13, t10: b13)
    req b13_hasse_ok(t3) == true &*&
        b13_rel(4, t3, t4) &*& b13_rel(5, t4, t5) &*& b13_rel(6, t5, t6) &*&
        b13_rel(7, t6, t7) &*& b13_rel(8, t7, t8) &*& b13_rel(9, t8, t9) &*& b13_rel(10, t9, t10);
    ens bsorted13(t10) == true;
{
    match t3 { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => {
        if b0 {} else {} if b1 {} else {} if b2 {} else {} if b3 {} else {}
        if b4 {} else {} if b5 {} else {} if b6 {} else {} if b7 {} else {}
        if b8 {} else {} if b9 {} else {} if b10 {} else {} if b11 {} else {} if b12 {} else {}
        open b13_rel(4, t3, t4);
        open b13_rel(5, t4, t5);
        open b13_rel(6, t5, t6);
        open b13_rel(7, t6, t7);
        open b13_rel(8, t7, t8);
        open b13_rel(9, t8, t9);
        open b13_rel(10, t9, t10);
    }}
}

lem bsorted13_to_list(x: b13)
    req bsorted13(x) == true;
    ens sorted_by(lt_bool, b13_list(x)) == true;
{ match x { B13(b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12) => {} } }

lem net13_bnet_sorted(xs: list<bool>, ys: list<bool>)
    req bnet_trace(net13_pairs(), xs, ys) &*& length(xs) == 13;
    ens sorted_by(lt_bool, ys) == true;
{
    match xs { nil => {} cons(x0, s1) => {
    match s1 { nil => {} cons(x1, s2) => {
    match s2 { nil => {} cons(x2, s3) => {
    match s3 { nil => {} cons(x3, s4) => {
    match s4 { nil => {} cons(x4, s5) => {
    match s5 { nil => {} cons(x5, s6) => {
    match s6 { nil => {} cons(x6, s7) => {
    match s7 { nil => {} cons(x7, s8) => {
    match s8 { nil => {} cons(x8, s9) => {
    match s9 { nil => {} cons(x9, s10) => {
    match s10 { nil => {} cons(x10, s11) => {
    match s11 { nil => {} cons(x11, s12) => {
    match s12 { nil => {} cons(x12, s13) => {
    match s13 { cons(u, v) => {} nil => {
        let t0 = B13(x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12);
        let t1 = b13_adv_l1(t0, ys);
        let t2 = b13_adv_l2(t1, ys);
        let t3 = b13_adv_l3(t2, ys);
        let t4 = b13_adv_l4(t3, ys);
        let t5 = b13_adv_l5(t4, ys);
        let t6 = b13_adv_l6(t5, ys);
        let t7 = b13_adv_l7(t6, ys);
        let t8 = b13_adv_l8(t7, ys);
        let t9 = b13_adv_l9(t8, ys);
        let t10 = b13_adv_l10(t9, ys);
        net13_head_ok(t0, t1, t2, t3);
        net13_tail_ok(t3, t4, t5, t6, t7, t8, t9, t10);
        bsorted13_to_list(t10);
    }}}}}}}}}}}}}}}}}}}}}}}}}}}}
}

lem net13_sorted<t>(lt: fix(t, t, bool), xs: list<t>, ys: list<t>)
    req net_trace::<t>(lt, net13_pairs(), xs, ys) &*&
        strict_weak_order::<t>(lt, ?swo_w) &*& length(xs) == 13;
    ens strict_weak_order::<t>(lt, swo_w) &*& sorted_by(lt, ys) == true;
{
    if !sorted_by(lt, ys) {
        let k = find_inversion(lt, ys);
        let p = nth(k, ys);
        net_trace_to_bnet(lt, p, net13_pairs(), xs, ys);
        length_map_thresh(lt, p, xs);
        length_map_thresh(lt, p, ys);
        net13_bnet_sorted(map_thresh(lt, p, xs), map_thresh(lt, p, ys));
        sorted_by_bool_at(map_thresh(lt, p, ys), k);
        nth_map_thresh(lt, p, k, ys);
        nth_map_thresh(lt, p, k + 1, ys);
        open strict_weak_order::<t>(lt, swo_w);
        assert is_swo_witness::<t>(?wf, lt);
        wf(p, p, p);
    } else {
        drop_net_trace(lt, net13_pairs(), xs, ys);
    }
}

lem net9_finish<T, F>(t: thread_id_t, is_less: *mut F, ord: option<fix(T, T, bool)>, xs: list<T>, ys: list<T>)
    req
        comparator::<T, F>(t, is_less, ord, ?swo_w) &*&
        net_acc::<T>(ord, ?rp, xs, ys) &*&
        length(xs) == 9 &*&
        reverse(rp) == net9_pairs();
    ens
        comparator::<T, F>(t, is_less, ord, swo_w) &*&
        match ord {
            none => true,
            some(lt) => sorted_by(lt, ys) == true &*& is_perm(ys, xs) == true
        };
{
    open net_acc::<T>(ord, rp, xs, ys);
    match ord {
        none => {}
        some(lt) => {
            net_trace_rev_to_fwd(lt, rp, xs, ys);
            open comparator::<T, F>(t, is_less, ord, swo_w);
            net9_sorted(lt, xs, ys);
            close comparator::<T, F>(t, is_less, ord, swo_w);
        }
    }
}

lem net13_finish<T, F>(t: thread_id_t, is_less: *mut F, ord: option<fix(T, T, bool)>, xs: list<T>, ys: list<T>)
    req
        comparator::<T, F>(t, is_less, ord, ?swo_w) &*&
        net_acc::<T>(ord, ?rp, xs, ys) &*&
        length(xs) == 13 &*&
        reverse(rp) == net13_pairs();
    ens
        comparator::<T, F>(t, is_less, ord, swo_w) &*&
        match ord {
            none => true,
            some(lt) => sorted_by(lt, ys) == true &*& is_perm(ys, xs) == true
        };
{
    open net_acc::<T>(ord, rp, xs, ys);
    match ord {
        none => {}
        some(lt) => {
            net_trace_rev_to_fwd(lt, rp, xs, ys);
            open comparator::<T, F>(t, is_less, ord, swo_w);
            net13_sorted(lt, xs, ys);
            close comparator::<T, F>(t, is_less, ord, swo_w);
        }
    }
}

pred is_freeze<T>();

fix ptr_wrapping_sub_one<T>(p: *const T) -> *const T {
    pointer_ctor(
        (p as pointer).provenance,
        std::num::wrapping_sub_usize(p as usize, std::mem::size_of::<T>()),
        (p as pointer).metadata
    ) as *const T
}

fix wrapping_add_usize(a: usize, b: usize) -> usize {
    if a + b <= usize::MAX { a + b } else { a + b - usize::MAX - 1 }
}

fix ptr_wrapping_add_one<T>(p: *const T) -> *const T {
    pointer_ctor(
        (p as pointer).provenance,
        wrapping_add_usize(p as usize, std::mem::size_of::<T>()),
        (p as pointer).metadata
    ) as *const T
}

lem ptr_wrapping_add_sub_one<T>(p: *const T)
    req (p as pointer).metadata == pointer_metadata_none &*& pointer_within_limits(p) == true;
    ens ptr_wrapping_add_one::<T>(ptr_wrapping_sub_one::<T>(p)) == p;
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
}

lem ptr_wrapping_sub_one_inbounds<T>(base: *const T, k: usize)
    req
        (base as pointer).metadata == pointer_metadata_none &*&
        1 <= k &*&
        pointer_within_limits(base) == true &*&
        pointer_within_limits(base + k) == true &*&
        k * std::mem::size_of::<T>() <= isize::MAX;
    ens ptr_wrapping_sub_one::<T>(base + k) == base + (k - 1);
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(1, k, std::mem::size_of::<T>());
}

lem ptr_wrapping_add_one_inbounds<T>(base: *const T, k: usize)
    req
        (base as pointer).metadata == pointer_metadata_none &*&
        0 <= k &*&
        pointer_within_limits(base) == true &*&
        pointer_within_limits(base + k) == true &*&
        pointer_within_limits(base + (k + 1)) == true &*&
        (k + 1) * std::mem::size_of::<T>() <= isize::MAX;
    ens ptr_wrapping_add_one::<T>(base + k) == base + (k + 1);
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(k, k + 1, std::mem::size_of::<T>());
}

// ===== Bidirectional Merge Pure Lemmas & Invariant =====

lem swo_lt_le_trans<t>(lt: fix(t, t, bool), x: t, y: t, z: t)
    req strict_weak_order::<t>(lt, ?swo_w) &*& lt(x, y) == true &*& !lt(z, y);
    ens strict_weak_order::<t>(lt, swo_w) &*& lt(x, z) == true;
{
    open strict_weak_order::<t>(lt, swo_w);
    assert is_swo_witness::<t>(?wf, lt);
    if !lt(x, z) {
        if lt(y, z) {
            wf(x, y, z);
        } else {
            if lt(z, x) {
                wf(z, x, y);
            } else {
                wf(x, z, y);
            }
        }
    }
    close strict_weak_order::<t>(lt, swo_w);
}

lem swo_le_lt_trans<t>(lt: fix(t, t, bool), x: t, y: t, z: t)
    req strict_weak_order::<t>(lt, ?swo_w) &*& !lt(y, x) &*& lt(y, z) == true;
    ens strict_weak_order::<t>(lt, swo_w) &*& lt(x, z) == true;
{
    open strict_weak_order::<t>(lt, swo_w);
    assert is_swo_witness::<t>(?wf, lt);
    if !lt(x, z) {
        if lt(x, y) {
            wf(x, y, z);
        } else {
            if lt(z, x) {
                wf(y, z, x);
            } else {
                wf(y, x, z);
            }
        }
    }
    close strict_weak_order::<t>(lt, swo_w);
}

lem sorted_by_nth_le<t>(lt: fix(t, t, bool), xs: list<t>, i: i32, j: i32)
    req strict_weak_order::<t>(lt, ?swo_w) &*& sorted_by(lt, xs) == true &*&
        0 <= i &*& i <= j &*& j < length(xs);
    ens strict_weak_order::<t>(lt, swo_w) &*& !lt(nth(j, xs), nth(i, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if i == j {
                open strict_weak_order::<t>(lt, swo_w);
                assert is_swo_witness::<t>(?wf, lt);
                wf(nth(i, xs), nth(i, xs), nth(i, xs));
                close strict_weak_order::<t>(lt, swo_w);
            } else if i == 0 {
                match xs0 {
                    nil => {}
                    cons(y, ys0) => {
                        sorted_by_nth_le(lt, xs0, 0, j - 1);
                        swo_le_trans(lt, x, y, nth(j - 1, xs0));
                    }
                }
            } else {
                match xs0 {
                    nil => {}
                    cons(y, ys0) => {
                        sorted_by_nth_le(lt, xs0, i - 1, j - 1);
                    }
                }
            }
        }
    }
}

lem sorted_by_append<t>(lt: fix(t, t, bool), xs: list<t>, ys: list<t>)
    req sorted_by(lt, xs) == true &*& sorted_by(lt, ys) == true &*&
        (xs == nil || ys == nil || !lt(nth(0, ys), nth(length(xs) - 1, xs)));
    ens sorted_by(lt, append(xs, ys)) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            match xs0 {
                nil => {
                    match ys { nil => {} cons(y, ys0) => {} }
                }
                cons(x1, xs1) => {
                    sorted_by_append(lt, xs0, ys);
                }
            }
        }
    }
}

lem is_perm_append_comm<t>(xs: list<t>, ys: list<t>)
    req true;
    ens is_perm(append(xs, ys), append(ys, xs)) == true;
{
    match xs {
        nil => {
            append_nil(ys);
            is_perm_refl(ys);
        }
        cons(x, xs0) => {
            is_perm_append_comm(xs0, ys);
            is_perm_move_to_front(x, ys, xs0);
            is_perm_symm(append(ys, cons(x, xs0)), cons(x, append(ys, xs0)));
            is_perm_trans(cons(x, append(xs0, ys)), cons(x, append(ys, xs0)), append(ys, cons(x, xs0)));
        }
    }
}

lem is_perm_merge_lo_l<t>(dst_lo: list<t>, l_pref: list<t>, r_pref: list<t>, v: t)
    req is_perm(dst_lo, append(l_pref, r_pref)) == true;
    ens is_perm(append(dst_lo, cons(v, nil)), append(append(l_pref, cons(v, nil)), r_pref)) == true;
{
    is_perm_refl(cons(v, nil));
    is_perm_append(dst_lo, append(l_pref, r_pref), cons(v, nil), cons(v, nil));
    append_assoc(l_pref, r_pref, cons(v, nil));
    is_perm_cons_snoc(v, r_pref);
    is_perm_symm(cons(v, r_pref), append(r_pref, cons(v, nil)));
    is_perm_refl(l_pref);
    is_perm_append(l_pref, l_pref, append(r_pref, cons(v, nil)), cons(v, r_pref));
    append_assoc(l_pref, cons(v, nil), r_pref);
    is_perm_trans(append(dst_lo, cons(v, nil)), append(l_pref, append(r_pref, cons(v, nil))), append(append(l_pref, cons(v, nil)), r_pref));
}

lem is_perm_merge_lo_r<t>(dst_lo: list<t>, l_pref: list<t>, r_pref: list<t>, v: t)
    req is_perm(dst_lo, append(l_pref, r_pref)) == true;
    ens is_perm(append(dst_lo, cons(v, nil)), append(l_pref, append(r_pref, cons(v, nil)))) == true;
{
    is_perm_refl(cons(v, nil));
    is_perm_append(dst_lo, append(l_pref, r_pref), cons(v, nil), cons(v, nil));
    append_assoc(l_pref, r_pref, cons(v, nil));
}

lem is_perm_merge_hi_r<t>(dst_hi: list<t>, l_suf: list<t>, r_suf: list<t>, v: t)
    req is_perm(dst_hi, append(l_suf, r_suf)) == true;
    ens is_perm(cons(v, dst_hi), append(l_suf, cons(v, r_suf))) == true;
{
    is_perm_move_to_front(v, l_suf, r_suf);
    is_perm_symm(append(l_suf, cons(v, r_suf)), cons(v, append(l_suf, r_suf)));
    is_perm_trans(cons(v, dst_hi), cons(v, append(l_suf, r_suf)), append(l_suf, cons(v, r_suf)));
}

lem is_perm_bmerge_combine<t>(dst_lo: list<t>, dst_hi: list<t>, l_pref: list<t>, l_suf: list<t>, r_pref: list<t>, r_suf: list<t>)
    req is_perm(dst_lo, append(l_pref, r_pref)) == true &*& is_perm(dst_hi, append(l_suf, r_suf)) == true;
    ens is_perm(append(dst_lo, dst_hi), append(append(l_pref, l_suf), append(r_pref, r_suf))) == true;
{
    is_perm_append(dst_lo, append(l_pref, r_pref), dst_hi, append(l_suf, r_suf));
    append_assoc(l_pref, r_pref, append(l_suf, r_suf));
    append_assoc(r_pref, l_suf, r_suf);
    is_perm_append_comm(r_pref, l_suf);
    is_perm_refl(r_suf);
    is_perm_append(append(r_pref, l_suf), append(l_suf, r_pref), r_suf, r_suf);
    is_perm_refl(l_pref);
    is_perm_append(l_pref, l_pref, append(append(r_pref, l_suf), r_suf), append(append(l_suf, r_pref), r_suf));
    append_assoc(l_suf, r_pref, r_suf);
    append_assoc(l_pref, l_suf, append(r_pref, r_suf));
    is_perm_trans(append(dst_lo, dst_hi), append(l_pref, append(append(r_pref, l_suf), r_suf)), append(append(l_pref, l_suf), append(r_pref, r_suf)));
}

pred ptr_wsub1<T>(p: *const T, q: *const T) = q == ptr_wrapping_sub_one::<T>(p);

pred ptr_wadd1<T>(p: *const T, q: *const T) = q == ptr_wrapping_add_one::<T>(p);

pred bmerge_left_rev<T>(src: *const T, l_rev: isize, left_rev: *const T) =
    if l_rev == -1 { ptr_wsub1::<T>(src, left_rev) } else { left_rev == src + l_rev };

pred bmerge_idxs(l_idx: usize, r_idx: usize, l_rev: isize, r_rev: usize) = true;

pred bmerge_fin<T>(
    vs: list<T>, len: usize, len_div_2: usize,
    l_idx: usize, r_idx: usize, l_rev: isize, r_rev: usize,
    dst_lo: list<T>, dst_hi: list<T>,
    l_fin: usize, r_fin: usize, dst_lo_fin: list<T>
) =
    bmerge_perm::<T>(vs, len_div_2, l_fin, r_fin, l_rev, r_rev, dst_lo_fin, dst_hi) &*&
    length(dst_lo_fin) == len - len_div_2 &*&
    0 <= l_fin &*& l_fin <= len_div_2 &*&
    len_div_2 <= r_fin &*& r_fin <= len &*&
    if len % 2 == 0 {
        l_fin == l_idx && r_fin == r_idx && dst_lo_fin == dst_lo
    } else {
        if std::mem::size_of::<T>() > 0 {
            if l_idx < l_rev + 1 {
                l_fin == l_idx + 1 && r_fin == r_idx && dst_lo_fin == append(dst_lo, cons(nth(l_idx, vs), nil))
            } else {
                l_fin == l_idx && r_fin == r_idx + 1 && dst_lo_fin == append(dst_lo, cons(nth(r_idx, vs), nil))
            }
        } else {
            l_fin == l_idx && r_fin == r_idx + 1 && dst_lo_fin == append(dst_lo, cons(nth(r_idx, vs), nil))
        }
    };

pred merge_up_rel<T>(
    ord: option<fix(T, T, bool)>,
    left_src: *const T, right_src: *const T,
    vl: T, vr: T,
    res0: *const T, res1: *const T, vdst: T
) =
    match ord {
        none =>
            (res0 == left_src + 1 && res1 == right_src && vdst == vl) ||
            (res0 == left_src && res1 == right_src + 1 && vdst == vr),
        some(lt) =>
            if !lt(vr, vl) {
                res0 == left_src + 1 && res1 == right_src && vdst == vl
            } else {
                res0 == left_src && res1 == right_src + 1 && vdst == vr
            }
    };

pred merge_down_rel<T>(
    ord: option<fix(T, T, bool)>,
    left_src: *const T, right_src: *const T,
    vl: T, vr: T,
    res0: *const T, res1: *const T, vdst: T
) =
    match ord {
        none =>
            exists::<bool>(?pick_r) &*&
            if pick_r {
                res0 == left_src &*& ptr_wsub1::<T>(right_src, res1) &*& vdst == vr
            } else {
                ptr_wsub1::<T>(left_src, res0) &*& res1 == right_src &*& vdst == vl
            },
        some(lt) =>
            if !lt(vr, vl) {
                res0 == left_src &*& ptr_wsub1::<T>(right_src, res1) &*& vdst == vr
            } else {
                ptr_wsub1::<T>(left_src, res0) &*& res1 == right_src &*& vdst == vl
            }
    };

pred bmerge_perm<t>(
    vs: list<t>, len_div_2: usize,
    l_idx: usize, r_idx: usize, l_rev: isize, r_rev: usize,
    dst_lo: list<t>, dst_hi: list<t>
) =
    is_perm(dst_lo, append(take(l_idx, take(len_div_2, vs)), take(r_idx - len_div_2, drop(len_div_2, vs)))) == true &*&
    is_perm(dst_hi, append(drop(l_rev + 1, take(len_div_2, vs)), drop(r_rev + 1 - len_div_2, drop(len_div_2, vs)))) == true;

pred bmerge_ord_inv<t>(
    ord: option<fix(t, t, bool)>,
    vs: list<t>,
    len: usize,
    len_div_2: usize,
    iter: usize,
    l_idx: usize,
    r_idx: usize,
    l_rev: isize,
    r_rev: usize,
    dst_lo: list<t>,
    dst_hi: list<t>
) =
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, take(len_div_2, vs)) == true &*&
            sorted_by(lt, drop(len_div_2, vs)) == true &*&
            l_idx <= l_rev + 1 &*&
            r_idx <= r_rev + 1 &*&
            sorted_by(lt, dst_lo) == true &*&
            sorted_by(lt, dst_hi) == true &*&
            (l_idx == 0 || r_idx == len || !lt(nth(r_idx, vs), nth(l_idx - 1, vs))) &*&
            (r_idx == len_div_2 || l_idx == len_div_2 || lt(nth(r_idx - 1, vs), nth(l_idx, vs)) == true) &*&
            (l_rev == len_div_2 - 1 || r_rev < len_div_2 || lt(nth(r_rev, vs), nth(l_rev + 1, vs)) == true) &*&
            (r_rev == len - 1 || l_rev < 0 || !lt(nth(r_rev + 1, vs), nth(l_rev, vs))) &*&
            (iter == 0 || (
                (l_idx == len_div_2 || !lt(nth(l_idx, vs), nth(iter - 1, dst_lo))) &&
                (r_idx == len || !lt(nth(r_idx, vs), nth(iter - 1, dst_lo))) &&
                !lt(nth(0, dst_hi), nth(iter - 1, dst_lo)) &&
                (l_rev < 0 || !lt(nth(0, dst_hi), nth(l_rev, vs))) &&
                (r_rev < len_div_2 || !lt(nth(0, dst_hi), nth(r_rev, vs)))
            ))
    };

pred bmerge_ord_mid<t>(
    ord: option<fix(t, t, bool)>,
    vs: list<t>,
    len: usize,
    len_div_2: usize,
    iter: usize,
    l_idx: usize,
    r_idx: usize,
    l_rev: isize,
    r_rev: usize,
    dst_lo: list<t>,
    dst_hi: list<t>
) =
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, take(len_div_2, vs)) == true &*&
            sorted_by(lt, drop(len_div_2, vs)) == true &*&
            l_idx <= l_rev + 1 &*&
            r_idx <= r_rev + 1 &*&
            sorted_by(lt, dst_lo) == true &*&
            sorted_by(lt, dst_hi) == true &*&
            (l_idx == 0 || r_idx == len || !lt(nth(r_idx, vs), nth(l_idx - 1, vs))) &*&
            (r_idx == len_div_2 || l_idx == len_div_2 || lt(nth(r_idx - 1, vs), nth(l_idx, vs)) == true) &*&
            (l_rev == len_div_2 - 1 || r_rev < len_div_2 || lt(nth(r_rev, vs), nth(l_rev + 1, vs)) == true) &*&
            (r_rev == len - 1 || l_rev < 0 || !lt(nth(r_rev + 1, vs), nth(l_rev, vs))) &*&
            (l_idx == len_div_2 || !lt(nth(l_idx, vs), nth(iter, dst_lo))) &*&
            (r_idx == len || !lt(nth(r_idx, vs), nth(iter, dst_lo))) &*&
            (iter == 0 || (
                !lt(nth(0, dst_hi), nth(iter, dst_lo)) &&
                (l_rev < 0 || !lt(nth(0, dst_hi), nth(l_rev, vs))) &&
                (r_rev < len_div_2 || !lt(nth(0, dst_hi), nth(r_rev, vs)))
            ))
    };

lem bmerge_ord_up<T, F>(
    t: thread_id_t, is_less: *mut F, ord: option<fix(T, T, bool)>,
    vs: list<T>, len: usize, len_div_2: usize, iter: usize,
    l_idx: usize, r_idx: usize, l_rev: isize, r_rev: usize,
    dst_lo: list<T>, dst_hi: list<T>,
    is_l: bool
)
    req
        comparator::<T, F>(t, is_less, ord, ?swo_w) &*&
        bmerge_ord_inv::<T>(ord, vs, len, len_div_2, iter, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi) &*&
        length(vs) == len &*& len_div_2 == len / 2 &*& 2 <= len &*&
        0 <= iter &*& iter < len_div_2 &*&
        0 <= l_idx &*& l_idx < len_div_2 &*&
        len_div_2 <= r_idx &*& r_idx < len &*&
        l_idx + (r_idx - len_div_2) == iter &*&
        0 <= l_rev &*& l_rev < len_div_2 &*&
        len_div_2 <= r_rev &*& r_rev < len &*&
        (len_div_2 - 1 - l_rev) + (len - 1 - r_rev) == iter &*&
        length(dst_lo) == iter &*& length(dst_hi) == iter &*&
        match ord {
            none => true,
            some(lt) => is_l == !lt(nth(r_idx, vs), nth(l_idx, vs))
        };
    ens
        comparator::<T, F>(t, is_less, ord, swo_w) &*&
        bmerge_ord_mid::<T>(
            ord, vs, len, len_div_2, iter,
            if is_l { l_idx + 1 } else { l_idx },
            if is_l { r_idx } else { r_idx + 1 },
            l_rev, r_rev,
            append(dst_lo, cons(if is_l { nth(l_idx, vs) } else { nth(r_idx, vs) }, nil)),
            dst_hi
        );
{
    open bmerge_ord_inv::<T>(ord, vs, len, len_div_2, iter, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi);
    match ord {
        none => {}
        some(lt) => {
            open comparator::<T, F>(t, is_less, ord, swo_w);
            div_rem_nonneg(len, 2);
            let l_part = take(len_div_2, vs);
            let r_part = drop(len_div_2, vs);
            let vl = nth(l_idx, vs);
            let vr = nth(r_idx, vs);
            let v_lo = if is_l { vl } else { vr };
            let l1 = if is_l { l_idx + 1 } else { l_idx };
            let r1 = if is_l { r_idx } else { r_idx + 1 };
            let dst_lo1 = append(dst_lo, cons(v_lo, nil));
            // Prove no crossing
            if l_idx == l_rev + 1 {
                assert r_idx < r_rev;
                nth_drop(r_idx - len_div_2, len_div_2, vs);
                nth_drop(r_rev - len_div_2, len_div_2, vs);
                sorted_by_nth_le(lt, r_part, r_idx - len_div_2, r_rev - len_div_2);
                swo_le_lt_trans(lt, vr, nth(r_rev, vs), vl);
                assert !is_l;
            }
            if r_idx == r_rev + 1 {
                assert l_idx < l_rev;
                nth_take(l_idx, len_div_2, vs);
                nth_take(l_rev, len_div_2, vs);
                sorted_by_nth_le(lt, l_part, l_idx, l_rev);
                swo_le_trans(lt, vl, nth(l_rev, vs), vr);
                assert is_l;
            }
            // Sortedness of dst_lo1 and last element
            if iter > 0 {
                sorted_by_snoc(lt, dst_lo, v_lo);
            } else {
                match dst_lo { nil => {} cons(h, tl) => {} }
            }
            nth_append_r(dst_lo, cons(v_lo, nil), 0);
            assert nth(iter, dst_lo1) == v_lo;
            // Maintain boundary inequalities
            if is_l {
                if l1 < len_div_2 {
                    nth_take(l_idx, len_div_2, vs);
                    nth_take(l1, len_div_2, vs);
                    sorted_by_nth_le(lt, l_part, l_idx, l1);
                    if r_idx > len_div_2 {
                        swo_lt_le_trans(lt, nth(r_idx - 1, vs), vl, nth(l1, vs));
                    }
                }
                if iter > 0 {
                    assert l_idx <= l_rev;
                    nth_take(l_idx, len_div_2, vs);
                    nth_take(l_rev, len_div_2, vs);
                    sorted_by_nth_le(lt, l_part, l_idx, l_rev);
                    swo_le_trans(lt, vl, nth(l_rev, vs), nth(0, dst_hi));
                }
            } else {
                swo_asymm(lt, vr, vl);
                if r1 < len {
                    nth_drop(r_idx - len_div_2, len_div_2, vs);
                    nth_drop(r1 - len_div_2, len_div_2, vs);
                    sorted_by_nth_le(lt, r_part, r_idx - len_div_2, r1 - len_div_2);
                    if l_idx > 0 {
                        swo_le_trans(lt, nth(l_idx - 1, vs), vr, nth(r1, vs));
                    }
                }
                if iter > 0 {
                    assert r_idx <= r_rev;
                    nth_drop(r_idx - len_div_2, len_div_2, vs);
                    nth_drop(r_rev - len_div_2, len_div_2, vs);
                    sorted_by_nth_le(lt, r_part, r_idx - len_div_2, r_rev - len_div_2);
                    swo_le_trans(lt, vr, nth(r_rev, vs), nth(0, dst_hi));
                }
            }
            close comparator::<T, F>(t, is_less, ord, swo_w);
        }
    }
    close bmerge_ord_mid::<T>(
        ord, vs, len, len_div_2, iter,
        if is_l { l_idx + 1 } else { l_idx },
        if is_l { r_idx } else { r_idx + 1 },
        l_rev, r_rev,
        append(dst_lo, cons(if is_l { nth(l_idx, vs) } else { nth(r_idx, vs) }, nil)),
        dst_hi
    );
}

lem bmerge_ord_down<T, F>(
    t: thread_id_t, is_less: *mut F, ord: option<fix(T, T, bool)>,
    vs: list<T>, len: usize, len_div_2: usize, iter: usize,
    l_idx: usize, r_idx: usize, l_rev: isize, r_rev: usize,
    dst_lo: list<T>, dst_hi: list<T>,
    pick_right: bool
)
    req
        comparator::<T, F>(t, is_less, ord, ?swo_w) &*&
        bmerge_ord_mid::<T>(ord, vs, len, len_div_2, iter, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi) &*&
        length(vs) == len &*& len_div_2 == len / 2 &*& 2 <= len &*&
        0 <= iter &*& iter < len_div_2 &*&
        0 <= l_idx &*& l_idx <= len_div_2 &*&
        len_div_2 <= r_idx &*& r_idx <= len &*&
        l_idx + (r_idx - len_div_2) == iter + 1 &*&
        0 <= l_rev &*& l_rev < len_div_2 &*&
        len_div_2 <= r_rev &*& r_rev < len &*&
        (len_div_2 - 1 - l_rev) + (len - 1 - r_rev) == iter &*&
        length(dst_lo) == iter + 1 &*& length(dst_hi) == iter &*&
        match ord {
            none => true,
            some(lt) => pick_right == !lt(nth(r_rev, vs), nth(l_rev, vs))
        };
    ens
        comparator::<T, F>(t, is_less, ord, swo_w) &*&
        bmerge_ord_inv::<T>(
            ord, vs, len, len_div_2, iter + 1,
            l_idx, r_idx,
            if pick_right { l_rev } else { l_rev - 1 },
            if pick_right { r_rev - 1 } else { r_rev },
            dst_lo,
            cons(if pick_right { nth(r_rev, vs) } else { nth(l_rev, vs) }, dst_hi)
        );
{
    open bmerge_ord_mid::<T>(ord, vs, len, len_div_2, iter, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi);
    match ord {
        none => {}
        some(lt) => {
            open comparator::<T, F>(t, is_less, ord, swo_w);
            div_rem_nonneg(len, 2);
            let l_part = take(len_div_2, vs);
            let r_part = drop(len_div_2, vs);
            let vl = nth(l_rev, vs);
            let vr = nth(r_rev, vs);
            let v_hi = if pick_right { vr } else { vl };
            let lr1 = if pick_right { l_rev } else { l_rev - 1 };
            let rr1 = if pick_right { r_rev - 1 } else { r_rev };
            // Prove no crossing
            if l_idx == l_rev + 1 {
                assert r_idx <= r_rev;
                nth_drop(r_idx - len_div_2, len_div_2, vs);
                nth_drop(r_rev - len_div_2, len_div_2, vs);
                sorted_by_nth_le(lt, r_part, r_idx - len_div_2, r_rev - len_div_2);
                swo_le_trans(lt, vl, nth(r_idx, vs), vr);
                assert pick_right;
            }
            if r_idx == r_rev + 1 {
                assert l_idx <= l_rev;
                nth_take(l_idx, len_div_2, vs);
                nth_take(l_rev, len_div_2, vs);
                sorted_by_nth_le(lt, l_part, l_idx, l_rev);
                swo_lt_le_trans(lt, vr, nth(l_idx, vs), vl);
                assert !pick_right;
            }
            // Sortedness of cons(v_hi, dst_hi)
            match dst_hi { nil => {} cons(dh0, dhr) => {} }
            // Maintain boundary inequalities & last_lo <= v_hi
            if pick_right {
                assert r_idx <= r_rev;
                nth_drop(r_idx - len_div_2, len_div_2, vs);
                nth_drop(r_rev - len_div_2, len_div_2, vs);
                sorted_by_nth_le(lt, r_part, r_idx - len_div_2, r_rev - len_div_2);
                swo_le_trans(lt, nth(iter, dst_lo), nth(r_idx, vs), vr);
                if rr1 >= len_div_2 {
                    nth_drop(rr1 - len_div_2, len_div_2, vs);
                    sorted_by_nth_le(lt, r_part, rr1 - len_div_2, r_rev - len_div_2);
                    if l_rev < len_div_2 - 1 {
                        swo_le_lt_trans(lt, nth(rr1, vs), vr, nth(l_rev + 1, vs));
                    }
                }
            } else {
                swo_asymm(lt, vr, vl);
                assert l_idx <= l_rev;
                nth_take(l_idx, len_div_2, vs);
                nth_take(l_rev, len_div_2, vs);
                sorted_by_nth_le(lt, l_part, l_idx, l_rev);
                swo_le_trans(lt, nth(iter, dst_lo), nth(l_idx, vs), vl);
                if lr1 >= 0 {
                    nth_take(lr1, len_div_2, vs);
                    sorted_by_nth_le(lt, l_part, lr1, l_rev);
                    if r_rev < len - 1 {
                        swo_le_trans(lt, nth(lr1, vs), vl, nth(r_rev + 1, vs));
                    }
                }
            }
            close comparator::<T, F>(t, is_less, ord, swo_w);
        }
    }
    close bmerge_ord_inv::<T>(
        ord, vs, len, len_div_2, iter + 1,
        l_idx, r_idx,
        if pick_right { l_rev } else { l_rev - 1 },
        if pick_right { r_rev - 1 } else { r_rev },
        dst_lo,
        cons(if pick_right { nth(r_rev, vs) } else { nth(l_rev, vs) }, dst_hi)
    );
}

lem bmerge_step_up_ghost<T, F>(
    t: thread_id_t, is_less: *mut F, ord: option<fix(T, T, bool)>,
    src: *const T, vs: list<T>, len: usize, len_div_2: usize, iter: usize,
    l_idx: usize, r_idx: usize, l_rev: isize, r_rev: usize,
    dst_lo: list<T>, dst_hi: list<T>,
    left1: *const T, right1: *const T, v_lo: T
) -> pair<usize, usize>
    req
        comparator::<T, F>(t, is_less, ord, ?swo_w) &*&
        bmerge_ord_inv::<T>(ord, vs, len, len_div_2, iter, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi) &*&
        bmerge_perm::<T>(vs, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi) &*&
        merge_up_rel::<T>(ord, src + l_idx, src + r_idx, nth(l_idx, vs), nth(r_idx, vs), left1, right1, v_lo) &*&
        length(vs) == len &*& len_div_2 == len / 2 &*& 2 <= len &*&
        0 <= iter &*& iter < len_div_2 &*&
        0 <= l_idx &*& l_idx < len_div_2 &*&
        len_div_2 <= r_idx &*& r_idx < len &*&
        l_idx + (r_idx - len_div_2) == iter &*&
        0 <= l_rev &*& l_rev < len_div_2 &*&
        len_div_2 <= r_rev &*& r_rev < len &*&
        (len_div_2 - 1 - l_rev) + (len - 1 - r_rev) == iter &*&
        length(dst_lo) == iter &*& length(dst_hi) == iter;
    ens
        comparator::<T, F>(t, is_less, ord, swo_w) &*&
        0 <= fst(result) &*& fst(result) <= len_div_2 &*&
        len_div_2 <= snd(result) &*& snd(result) <= len &*&
        fst(result) + (snd(result) - len_div_2) == iter + 1 &*&
        left1 == src + fst(result) &*& right1 == src + snd(result) &*&
        bmerge_perm::<T>(vs, len_div_2, fst(result), snd(result), l_rev, r_rev, append(dst_lo, cons(v_lo, nil)), dst_hi) &*&
        bmerge_ord_mid::<T>(ord, vs, len, len_div_2, iter, fst(result), snd(result), l_rev, r_rev, append(dst_lo, cons(v_lo, nil)), dst_hi);
{
    open merge_up_rel::<T>(ord, src + l_idx, src + r_idx, nth(l_idx, vs), nth(r_idx, vs), left1, right1, v_lo);
    open bmerge_perm::<T>(vs, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi);
    let l_part = take(len_div_2, vs);
    let r_part = drop(len_div_2, vs);
    let pick_l = match ord {
        none => left1 == src + (l_idx + 1) && right1 == src + r_idx && v_lo == nth(l_idx, vs),
        some(lt) => !lt(nth(r_idx, vs), nth(l_idx, vs))
    };
    if pick_l {
        nth_take(l_idx, len_div_2, vs);
        take_plus_one(l_idx, l_part);
        is_perm_merge_lo_l(dst_lo, take(l_idx, l_part), take(r_idx - len_div_2, r_part), nth(l_idx, vs));
        bmerge_ord_up::<T, F>(t, is_less, ord, vs, len, len_div_2, iter, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi, true);
        close bmerge_perm::<T>(vs, len_div_2, l_idx + 1, r_idx, l_rev, r_rev, append(dst_lo, cons(v_lo, nil)), dst_hi);
        return pair(l_idx + 1, r_idx);
    } else {
        nth_drop(r_idx - len_div_2, len_div_2, vs);
        take_plus_one(r_idx - len_div_2, r_part);
        is_perm_merge_lo_r(dst_lo, take(l_idx, l_part), take(r_idx - len_div_2, r_part), nth(r_idx, vs));
        bmerge_ord_up::<T, F>(t, is_less, ord, vs, len, len_div_2, iter, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi, false);
        close bmerge_perm::<T>(vs, len_div_2, l_idx, r_idx + 1, l_rev, r_rev, append(dst_lo, cons(v_lo, nil)), dst_hi);
        return pair(l_idx, r_idx + 1);
    }
}

lem bmerge_step_down_ghost<T, F>(
    t: thread_id_t, is_less: *mut F, ord: option<fix(T, T, bool)>,
    src: *const T, vs: list<T>, len: usize, len_div_2: usize, iter: usize,
    l_idx1: usize, r_idx1: usize, l_rev: isize, r_rev: usize,
    dst_lo1: list<T>, dst_hi: list<T>,
    left_rev1: *const T, right_rev1: *const T, v_hi: T
) -> pair<isize, usize>
    req
        (src as *mut T)[..len] |-> vs &*&
        comparator::<T, F>(t, is_less, ord, ?swo_w) &*&
        bmerge_ord_mid::<T>(ord, vs, len, len_div_2, iter, l_idx1, r_idx1, l_rev, r_rev, dst_lo1, dst_hi) &*&
        bmerge_perm::<T>(vs, len_div_2, l_idx1, r_idx1, l_rev, r_rev, dst_lo1, dst_hi) &*&
        merge_down_rel::<T>(ord, src + l_rev, src + r_rev, nth(l_rev, vs), nth(r_rev, vs), left_rev1, right_rev1, v_hi) &*&
        length(vs) == len &*& len_div_2 == len / 2 &*& 2 <= len &*&
        0 <= iter &*& iter < len_div_2 &*&
        0 <= l_idx1 &*& l_idx1 <= len_div_2 &*&
        len_div_2 <= r_idx1 &*& r_idx1 <= len &*&
        l_idx1 + (r_idx1 - len_div_2) == iter + 1 &*&
        0 <= l_rev &*& l_rev < len_div_2 &*&
        len_div_2 <= r_rev &*& r_rev < len &*&
        (len_div_2 - 1 - l_rev) + (len - 1 - r_rev) == iter &*&
        length(dst_lo1) == iter + 1 &*& length(dst_hi) == iter;
    ens
        (src as *mut T)[..len] |-> vs &*&
        comparator::<T, F>(t, is_less, ord, swo_w) &*&
        -1 <= fst(result) &*& fst(result) < len_div_2 &*&
        len_div_2 - 1 <= snd(result) &*& snd(result) < len &*&
        (len_div_2 - 1 - fst(result)) + (len - 1 - snd(result)) == iter + 1 &*&
        bmerge_left_rev::<T>(src, fst(result), left_rev1) &*&
        right_rev1 == src + snd(result) &*&
        bmerge_perm::<T>(vs, len_div_2, l_idx1, r_idx1, fst(result), snd(result), dst_lo1, cons(v_hi, dst_hi)) &*&
        bmerge_ord_inv::<T>(ord, vs, len, len_div_2, iter + 1, l_idx1, r_idx1, fst(result), snd(result), dst_lo1, cons(v_hi, dst_hi));
{
    open merge_down_rel::<T>(ord, src + l_rev, src + r_rev, nth(l_rev, vs), nth(r_rev, vs), left_rev1, right_rev1, v_hi);
    open bmerge_perm::<T>(vs, len_div_2, l_idx1, r_idx1, l_rev, r_rev, dst_lo1, dst_hi);
    let l_part = take(len_div_2, vs);
    let r_part = drop(len_div_2, vs);
    array_ptr_limits::<T>(src, len, r_rev);
    array_ptr_limits::<T>(src, len, l_rev);
    let pick_right = false;
    match ord {
        none => {
            open exists::<bool>(?pr);
            pick_right = pr;
        }
        some(lt) => {
            pick_right = !lt(nth(r_rev, vs), nth(l_rev, vs));
        }
    }
    if pick_right {
        open ptr_wsub1::<T>(src + r_rev, right_rev1);
        ptr_wrapping_sub_one_inbounds::<T>(src, r_rev);
        nth_drop(r_rev - len_div_2, len_div_2, vs);
        drop_cons_nth(r_rev - len_div_2, r_part);
        is_perm_merge_hi_r(dst_hi, drop(l_rev + 1, l_part), drop(r_rev + 1 - len_div_2, r_part), nth(r_rev, vs));
        bmerge_ord_down::<T, F>(t, is_less, ord, vs, len, len_div_2, iter, l_idx1, r_idx1, l_rev, r_rev, dst_lo1, dst_hi, true);
        close bmerge_left_rev::<T>(src, l_rev, left_rev1);
        close bmerge_perm::<T>(vs, len_div_2, l_idx1, r_idx1, l_rev, r_rev - 1, dst_lo1, cons(v_hi, dst_hi));
        return pair(l_rev, r_rev - 1);
    } else {
        if l_rev >= 1 {
            open ptr_wsub1::<T>(src + l_rev, left_rev1);
            ptr_wrapping_sub_one_inbounds::<T>(src, l_rev);
            close bmerge_left_rev::<T>(src, l_rev - 1, left_rev1);
        } else {
            close bmerge_left_rev::<T>(src, -1, left_rev1);
        }
        nth_take(l_rev, len_div_2, vs);
        drop_cons_nth(l_rev, l_part);
        bmerge_ord_down::<T, F>(t, is_less, ord, vs, len, len_div_2, iter, l_idx1, r_idx1, l_rev, r_rev, dst_lo1, dst_hi, false);
        close bmerge_perm::<T>(vs, len_div_2, l_idx1, r_idx1, l_rev - 1, r_rev, dst_lo1, cons(v_hi, dst_hi));
        return pair(l_rev - 1, r_rev);
    }
}

lem bmerge_dst_rev_limits<T>(dst0: *mut T, len: usize, iter: usize, dst_lo1: list<T>)
    req
        dst0[..iter + 1] |-> dst_lo1 &*&
        (dst0 + (iter + 1))[..len - 2 * iter - 2] |-> _ &*&
        0 <= iter &*& 2 * iter + 2 <= len;
    ens
        dst0[..iter + 1] |-> dst_lo1 &*&
        (dst0 + (iter + 1))[..len - 2 * iter - 2] |-> _ &*&
        pointer_within_limits(dst0 + (len - 1 - iter) - 1) == true;
{
    if len - 2 * iter == 2 {
        array_ptr_limits::<T>(dst0, iter + 1, iter);
    } else {
        array__ptr_limits::<T>(dst0 + (iter + 1), len - 2 * iter - 2, len - 2 * iter - 3);
    }
}

lem bmerge_ends_ghost<T>(
    src: *const T, len: usize, l_rev: isize, r_rev: usize,
    left_rev: *const T, right_rev: *const T,
    left_end: *const T, right_end: *const T
)
    req
        (src as *mut T)[..len] |-> ?vs &*&
        bmerge_left_rev::<T>(src, l_rev, left_rev) &*&
        ptr_wadd1::<T>(left_rev, left_end) &*&
        ptr_wadd1::<T>(right_rev, right_end) &*&
        2 <= len &*& -1 <= l_rev &*& l_rev < len / 2 &*&
        len / 2 - 1 <= r_rev &*& r_rev < len &*&
        right_rev == src + r_rev;
    ens
        (src as *mut T)[..len] |-> vs &*&
        left_end == src + (l_rev + 1) &*&
        right_end == src + (r_rev + 1);
{
    div_rem_nonneg(len, 2);
    open bmerge_left_rev::<T>(src, l_rev, left_rev);
    open ptr_wadd1::<T>(left_rev, left_end);
    open ptr_wadd1::<T>(right_rev, right_end);
    if l_rev == -1 {
        open ptr_wsub1::<T>(src, left_rev);
        array_ptr_limits::<T>(src, len, 0);
        ptr_wrapping_add_sub_one::<T>(src);
    } else {
        array_ptr_limits::<T>(src, len, l_rev);
        array_ptr_limits::<T>(src, len, l_rev + 1);
        ptr_wrapping_add_one_inbounds::<T>(src, l_rev);
    }
    array_ptr_limits::<T>(src, len, r_rev);
    array_ptr_limits::<T>(src, len, r_rev + 1);
    ptr_wrapping_add_one_inbounds::<T>(src, r_rev);
}

lem bmerge_odd_left_nonempty_ghost<T>(src: *const T, len: usize, l_idx: usize, l_rev: isize, left_nonempty: bool)
    req
        (src as *mut T)[..len] |-> ?vs &*&
        0 <= l_idx &*& l_idx <= len &*&
        0 <= l_rev + 1 &*& l_rev + 1 <= len &*&
        left_nonempty == (((src + l_idx) as usize) < ((src + (l_rev + 1)) as usize));
    ens
        (src as *mut T)[..len] |-> vs &*&
        (if std::mem::size_of::<T>() > 0 {
            left_nonempty == (l_idx < l_rev + 1)
        } else {
            left_nonempty == false
        });
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    array_ptr_limits::<T>(src, len, l_idx);
    array_ptr_limits::<T>(src, len, l_rev + 1);
    if std::mem::size_of::<T>() > 0 {
        if l_idx < l_rev + 1 {
            mul_mono_l(1, (l_rev + 1) - l_idx, std::mem::size_of::<T>());
        } else {
            mul_mono_l(l_rev + 1, l_idx, std::mem::size_of::<T>());
        }
    }
}

lem bmerge_odd_close_fin<T>(
    vs: list<T>, len: usize, len_div_2: usize,
    l_idx: usize, r_idx: usize, l_rev: isize, r_rev: usize,
    dst_lo: list<T>, dst_hi: list<T>,
    left_nonempty: bool
)
    req
        bmerge_perm::<T>(vs, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi) &*&
        length(vs) == len &*& len == 2 * len_div_2 + 1 &*& len % 2 == 1 &*& 1 <= len_div_2 &*&
        length(dst_lo) == len_div_2 &*&
        0 <= l_idx &*& l_idx <= len_div_2 &*&
        len_div_2 <= r_idx &*& r_idx < len &*&
        -1 <= l_rev &*& l_rev < len_div_2 &*&
        len_div_2 - 1 <= r_rev &*& r_rev < len &*&
        (!left_nonempty || l_idx < l_rev + 1) &*&
        (if std::mem::size_of::<T>() > 0 {
            left_nonempty == (l_idx < l_rev + 1)
        } else {
            left_nonempty == false
        });
    ens
        bmerge_fin::<T>(
            vs, len, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi,
            l_idx + (if left_nonempty { 1 } else { 0 }),
            r_idx + (if left_nonempty { 0 } else { 1 }),
            append(dst_lo, cons(nth(if left_nonempty { l_idx } else { r_idx }, vs), nil))
        );
{
    div_rem_nonneg(len, 2);
    open bmerge_perm::<T>(vs, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi);
    let l_part = take(len_div_2, vs);
    let r_part = drop(len_div_2, vs);
    if left_nonempty {
        nth_take(l_idx, len_div_2, vs);
        take_plus_one(l_idx, l_part);
        is_perm_merge_lo_l(dst_lo, take(l_idx, l_part), take(r_idx - len_div_2, r_part), nth(l_idx, vs));
        close bmerge_perm::<T>(vs, len_div_2, l_idx + 1, r_idx, l_rev, r_rev, append(dst_lo, cons(nth(l_idx, vs), nil)), dst_hi);
        close bmerge_fin::<T>(vs, len, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi, l_idx + 1, r_idx, append(dst_lo, cons(nth(l_idx, vs), nil)));
    } else {
        nth_drop(r_idx - len_div_2, len_div_2, vs);
        take_plus_one(r_idx - len_div_2, r_part);
        is_perm_merge_lo_r(dst_lo, take(l_idx, l_part), take(r_idx - len_div_2, r_part), nth(r_idx, vs));
        close bmerge_perm::<T>(vs, len_div_2, l_idx, r_idx + 1, l_rev, r_rev, append(dst_lo, cons(nth(r_idx, vs), nil)), dst_hi);
        close bmerge_fin::<T>(vs, len, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi, l_idx, r_idx + 1, append(dst_lo, cons(nth(r_idx, vs), nil)));
    }
}

lem bmerge_finish_ghost<T, F>(
    t: thread_id_t, is_less: *mut F, ord: option<fix(T, T, bool)>,
    src: *const T, dst0: *mut T, vs: list<T>, len: usize, len_div_2: usize,
    l_idx: usize, r_idx: usize, l_rev: isize, r_rev: usize,
    l_fin: usize, r_fin: usize,
    dst_lo: list<T>, dst_lo_fin: list<T>, dst_hi: list<T>
)
    req
        (src as *mut T)[..len] |-> vs &*& foreach(vs, own::<T>(t)) &*&
        dst0[..len] |-> append(dst_lo_fin, dst_hi) &*&
        comparator::<T, F>(t, is_less, ord, ?swo_w) &*&
        bmerge_ord_inv::<T>(ord, vs, len, len_div_2, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi) &*&
        bmerge_fin::<T>(vs, len, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi, l_fin, r_fin, dst_lo_fin) &*&
        length(vs) == len &*& 2 <= len &*& len_div_2 == len / 2 &*&
        len == 2 * len_div_2 + len % 2 &*& 0 <= len % 2 &*& len % 2 < 2 &*&
        length(dst_lo) == len_div_2 &*& length(dst_hi) == len_div_2 &*&
        0 <= l_idx &*& l_idx <= len_div_2 &*&
        len_div_2 <= r_idx &*& r_idx <= len &*&
        l_idx + (r_idx - len_div_2) == len_div_2 &*&
        -1 <= l_rev &*& l_rev < len_div_2 &*&
        len_div_2 - 1 <= r_rev &*& r_rev < len &*&
        (len_div_2 - 1 - l_rev) + (len - 1 - r_rev) == len_div_2 &*&
        src + l_fin == src + (l_rev + 1) &*&
        src + r_fin == src + (r_rev + 1);
    ens
        (src as *mut T)[..len] |-> vs &*&
        dst0[..len] |-> append(dst_lo_fin, dst_hi) &*&
        foreach(append(dst_lo_fin, dst_hi), own::<T>(t)) &*&
        length(append(dst_lo_fin, dst_hi)) == len &*&
        is_perm(append(dst_lo_fin, dst_hi), vs) == true &*&
        comparator::<T, F>(t, is_less, ord, swo_w) &*&
        match ord {
            none => true,
            some(lt) => sorted_by(lt, append(dst_lo_fin, dst_hi)) == true
        };
{
    let res = append(dst_lo_fin, dst_hi);
    let l_part = take(len_div_2, vs);
    let r_part = drop(len_div_2, vs);
    open bmerge_fin::<T>(vs, len, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi, l_fin, r_fin, dst_lo_fin);
    open bmerge_perm::<T>(vs, len_div_2, l_fin, r_fin, l_rev, r_rev, dst_lo_fin, dst_hi);
    open bmerge_ord_inv::<T>(ord, vs, len, len_div_2, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi);
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    if std::mem::size_of::<T>() > 0 {
        array_ptr_limits::<T>(src, len, l_fin);
        array_ptr_limits::<T>(src, len, l_rev + 1);
        array_ptr_limits::<T>(src, len, r_fin);
        array_ptr_limits::<T>(src, len, r_rev + 1);
        if l_fin != l_rev + 1 {
            if l_fin < l_rev + 1 {
                mul_mono_l(1, (l_rev + 1) - l_fin, std::mem::size_of::<T>());
            } else {
                mul_mono_l(1, l_fin - (l_rev + 1), std::mem::size_of::<T>());
            }
            assert false;
        }
        assert r_fin == r_rev + 1;
        is_perm_bmerge_combine(
            dst_lo_fin, dst_hi,
            take(l_fin, l_part), drop(l_fin, l_part),
            take(r_fin - len_div_2, r_part), drop(r_fin - len_div_2, r_part)
        );
        append_take_drop_n(l_part, l_fin);
        append_take_drop_n(r_part, r_fin - len_div_2);
        append_take_drop_n(vs, len_div_2);
        foreach_perm::<T>(res, vs, own::<T>(t));
        match ord {
            none => {}
            some(lt) => {
                if len % 2 == 0 {
                    sorted_by_append(lt, dst_lo_fin, dst_hi);
                } else {
                    if l_idx < l_rev + 1 {
                        assert l_idx == l_rev;
                        sorted_by_snoc(lt, dst_lo, nth(l_idx, vs));
                        nth_append_r(dst_lo, cons(nth(l_idx, vs), nil), 0);
                        sorted_by_append(lt, dst_lo_fin, dst_hi);
                    } else {
                        assert r_idx == r_rev;
                        sorted_by_snoc(lt, dst_lo, nth(r_idx, vs));
                        nth_append_r(dst_lo, cons(nth(r_idx, vs), nil), 0);
                        sorted_by_append(lt, dst_lo_fin, dst_hi);
                    }
                }
            }
        }
    } else {
        zst_array_all_nil::<T>(src as *mut T, len);
        zst_array_all_nil::<T>(dst0, len);
        all_zst_nil_eq(res, vs);
        is_perm_refl(vs);
        match ord {
            none => {}
            some(lt) => {
                open comparator::<T, F>(t, is_less, ord, swo_w);
                zst_array_sorted::<T>(dst0, len, lt);
                close comparator::<T, F>(t, is_less, ord, swo_w);
            }
        }
    }
}

@*/

// === TRUSTED_WRAPPERS_BEGIN ===
fn select_unpredictable_ptr_mut__VeriFast_wrapper<T>(
    cond: bool,
    true_val: *mut T,
    false_val: *mut T,
) -> *mut T
//@ req true;
//@ ens result == (if cond { true_val } else { false_val });
//@ on_unwind_ens false;
//@ assume_correct
{
    hint::select_unpredictable(cond, true_val, false_val)
}

unsafe fn select_unpredictable_ptr_const__VeriFast_wrapper<T>(
    cond: bool,
    true_val: *const T,
    false_val: *const T,
) -> *const T
//@ req true;
//@ ens ptr_eq_if::<T>(result, cond, true_val, false_val);
//@ on_unwind_ens false;
//@ assume_correct
{
    hint::select_unpredictable(cond, true_val, false_val)
}

unsafe fn call_is_less__VeriFast_wrapper<T, F: FnMut(&T, &T) -> bool>(
    is_less: &mut F,
    a: &T,
    b: &T,
) -> bool
/*@
req
    thread_token(?t) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w) &*&
    [?fra]ref_initialized::<T>(a) &*& [?frb]ref_initialized::<T>(b) &*&
    match ord {
        none =>
            [_](<T>.share(?k, t, a)) &*& [_](<T>.share(k, t, b)) &*&
            [?q]lifetime_token(k) &*&
            ens
                thread_token(t) &*&
                comparator::<T, F>(t, is_less, ord, swo_w) &*&
                [q]lifetime_token(k) &*&
                [fra]ref_initialized::<T>(a) &*& [frb]ref_initialized::<T>(b),
        some(lt) =>
            exists::<bool>(?same_elem) &*&
            [?fa](*a |-> ?va) &*& [?fb](*b |-> ?vb) &*&
            (if same_elem {
                ref_origin(a) == ref_origin(b) &*& va == vb &*& <T>.own(t, va)
            } else {
                <T>.own(t, va) &*& <T>.own(t, vb)
            }) &*&
            ens
                thread_token(t) &*&
                comparator::<T, F>(t, is_less, ord, swo_w) &*&
                [fra]ref_initialized::<T>(a) &*& [frb]ref_initialized::<T>(b) &*&
                [fa](*a |-> va) &*& [fb](*b |-> vb) &*&
                (if same_elem {
                    <T>.own(t, va)
                } else {
                    <T>.own(t, va) &*& <T>.own(t, vb)
                }) &*&
                result == lt(va, vb)
    };
@*/
//@ ens true;
//@ assume_correct
{
    is_less(a, b)
}

unsafe fn call_is_less_freeze__VeriFast_wrapper<T, F: FnMut(&T, &T) -> bool>(
    is_less: &mut F,
    a: &T,
    b: &T,
) -> bool
/*@
req
    thread_token(?t) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w) &*&
    [_]is_freeze::<T>() &*&
    [?fra]ref_initialized::<T>(a) &*& [?frb]ref_initialized::<T>(b) &*&
    [?fa](*a |-> ?va) &*& <T>.own(t, va) &*&
    [?fb](*b |-> ?vb) &*& <T>.own(t, vb);
@*/
/*@
ens
    thread_token(t) &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    [fra]ref_initialized::<T>(a) &*& [frb]ref_initialized::<T>(b) &*&
    [fa](*a |-> va) &*& <T>.own(t, va) &*&
    [fb](*b |-> vb) &*& <T>.own(t, vb) &*&
    match ord {
        none => true,
        some(lt) => result == lt(va, vb)
    };
@*/
//@ assume_correct
{
    is_less(a, b)
}

fn ptr_const_wrapping_sub__VeriFast_wrapper<T>(p: *const T, count: usize) -> *const T
//@ req true;
//@ ens if count == 0 { result == p } else if count == 1 { ptr_wsub1::<T>(p, result) } else { true };
//@ on_unwind_ens false;
//@ safety_proof { call(); if count == 1 { open ptr_wsub1::<T>(p, _); } }
//@ assume_correct
{
    p.wrapping_sub(count)
}

unsafe fn copy_from_shared_origin__VeriFast_wrapper<T>(
    src: *const T,
    dst: *mut T,
    count: usize,
)
/*@
req
    count == 1 &*&
    exists::<*const T>(?origin) &*&
    ref_origin(src) == ref_origin(origin) &*&
    [?f](*(origin as *mut T) |-> ?v) &*&
    points_to_::<T>(dst, _);
@*/
/*@
ens
    [f](*(origin as *mut T) |-> v) &*&
    *dst |-> v;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::copy_nonoverlapping(src, dst, count); }
}

unsafe fn forget_copy_on_drop__VeriFast_wrapper<T>(guard: CopyOnDrop<T>)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
//@ assume_correct
{
    mem::forget(guard);
}

fn slice_as_mut_ptr__VeriFast_wrapper<T>(v: &mut [T]) -> *mut T
//@ req true;
//@ ens result == strip_pointer_metadata(v as pointer) as *mut T;
//@ on_unwind_ens false;
//@ assume_correct
{
    v.as_mut_ptr()
}

fn slice_as_ptr__VeriFast_wrapper<T>(v: &[T]) -> *const T
//@ req true;
//@ ens result == strip_pointer_metadata(v as pointer) as *const T;
//@ on_unwind_ens false;
//@ assume_correct
{
    v.as_ptr()
}

unsafe fn intrinsics_assume__VeriFast_wrapper(b: bool)
//@ req b;
//@ ens true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { intrinsics::assume(b); }
}

// Trusted bridge: `FreezeMarker` is a crate-private trait implemented exclusively for
// `T: core::marker::Freeze` (see `lib.rs`). VeriFast 26.10 does not expose `core::marker::Freeze`
// as a built-in ghost predicate; rustc enforces the `T: FreezeMarker` bound at every call site.
fn freeze_marker_witness__VeriFast_wrapper<T: FreezeMarker>()
//@ req true;
//@ ens [_]is_freeze::<T>();
//@ on_unwind_ens false;
//@ assume_correct
{}

fn ptr_const_wrapping_add_one__VeriFast_wrapper<T>(p: *const T) -> *const T
//@ req true;
//@ ens ptr_wadd1::<T>(p, result);
//@ on_unwind_ens false;
//@ safety_proof { call(); open ptr_wadd1::<T>(p, _); }
//@ assume_correct
{
    p.wrapping_add(1)
}

fn usize_is_multiple_of_2__VeriFast_wrapper(a: usize) -> bool
//@ req true;
//@ ens if result { a % 2 == 0 } else { a % 2 == 1 };
//@ on_unwind_ens false;
//@ assume_correct
{
    a.is_multiple_of(2)
}

// Models checked arithmetic (`overflow-checks=on`): `len + 16` panics on overflow (ignored
// under `-ignore_unwind_paths`) and returns `len + 16` with `len <= usize::MAX - 16` on normal
// return. For all non-ZST `T`, `len * size_of::<T>() <= isize::MAX` already implies
// `len <= isize::MAX <= usize::MAX - 16` regardless of `overflow-checks`. For ZST slices with
// `len > usize::MAX - 16`, release std builds (`overflow-checks=off`) wrap rather than panicking.
fn usize_checked_add_16__VeriFast_wrapper(len: usize) -> usize
//@ req true;
//@ ens len <= usize::MAX - 16 &*& result == len + 16;
//@ on_unwind_ens true;
//@ assume_correct
{
    len + 16
}

// Models checked arithmetic (`overflow-checks=on`): `x * 48` panics if `x > usize::MAX / 48`
// (in release std builds with `overflow-checks=off`, a huge type with `size_of::<T>() > usize::MAX / 48`
// wraps; if it enters `small_sort_general`, `[T; 48]` exceeds `isize::MAX` and fails to compile).
// === CALLEE_SPEC_BEGIN: usize_checked_mul_48 ===
fn usize_checked_mul_48__VeriFast_wrapper(x: usize) -> usize
//@ req true;
//@ ens x * 48 <= usize::MAX &*& result == x * 48;
//@ on_unwind_ens true;
// === CALLEE_SPEC_END: usize_checked_mul_48 ===
//@ assume_correct
{
    x * SMALL_SORT_GENERAL_SCRATCH_LEN
}

unsafe fn array2_into_iter_0__VeriFast_wrapper(second: usize) -> core::array::IntoIter<usize, 2>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <std::array::IntoIter<usize, 2>>.own(t, result) &*& result.elems() == [0, second];
//@ on_unwind_ens false;
//@ assume_correct
{
    [0, second].into_iter()
}

unsafe fn array2_iter_next__VeriFast_wrapper(it: &mut core::array::IntoIter<usize, 2>) -> Option<usize>
//@ req thread_token(?t) &*& *it |-> ?it0 &*& <std::array::IntoIter<usize, 2>>.own(t, it0);
/*@
ens thread_token(t) &*&
    match it0.elems() {
        nil => *it |-> it0 &*& <std::array::IntoIter<usize, 2>>.own(t, it0) &*& result == std::option::Option::None,
        cons(h, tl) => *it |-> ?it1 &*& <std::array::IntoIter<usize, 2>>.own(t, it1) &*& it1.elems() == tl &*& result == std::option::Option::Some(h)
    };
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    it.next()
}

fn mu_uninit_48__VeriFast_wrapper<T>() -> MaybeUninit<[T; SMALL_SORT_GENERAL_SCRATCH_LEN]>
//@ req true;
//@ ens result == std::mem::MaybeUninit::uninit();
//@ on_unwind_ens false;
//@ safety_proof { let r = call(); MaybeUninit_own_intro::<[T; 48]>(_t, r); }
//@ assume_correct
{
    MaybeUninit::<[T; SMALL_SORT_GENERAL_SCRATCH_LEN]>::uninit()
}

unsafe fn mu_as_mut_ptr_48__VeriFast_wrapper<T>(
    m: &mut MaybeUninit<[T; SMALL_SORT_GENERAL_SCRATCH_LEN]>,
) -> *mut [T; SMALL_SORT_GENERAL_SCRATCH_LEN]
//@ req true;
//@ ens result == m as *mut [T; 48];
//@ on_unwind_ens false;
//@ assume_correct
{
    m.as_mut_ptr()
}

fn mu_uninit_32__VeriFast_wrapper<T>() -> MaybeUninit<[T; SMALL_SORT_NETWORK_SCRATCH_LEN]>
//@ req true;
//@ ens result == std::mem::MaybeUninit::uninit();
//@ on_unwind_ens false;
//@ safety_proof { let r = call(); MaybeUninit_own_intro::<[T; 32]>(_t, r); }
//@ assume_correct
{
    MaybeUninit::<[T; SMALL_SORT_NETWORK_SCRATCH_LEN]>::uninit()
}

unsafe fn mu_as_mut_ptr_32__VeriFast_wrapper<T>(
    m: &mut MaybeUninit<[T; SMALL_SORT_NETWORK_SCRATCH_LEN]>,
) -> *mut [T; SMALL_SORT_NETWORK_SCRATCH_LEN]
//@ req true;
//@ ens result == m as *mut [T; 32];
//@ on_unwind_ens false;
//@ assume_correct
{
    m.as_mut_ptr()
}

/*@
// VeriFast's built-in std/lib.rsspec declares `struct MaybeUninit<T>;` opaquely without
// defining its semantic ownership predicate. In RustBelt, `MaybeUninit<T>` is a union
// `{ uninit: (), value: ManuallyDrop<T> }` with no validity invariant and no drop glue,
// so `<MaybeUninit<T>>.own(t, m) <==> true`.
lem MaybeUninit_own_intro<T>(t: thread_id_t, m: std::mem::MaybeUninit<T>)
    req true;
    ens <std::mem::MaybeUninit<T>>.own(t, m);
{
    assume(false);
}
// === TRUSTED_WRAPPERS_END ===

lem array_MaybeUninit_to_array_<T>(t: thread_id_t, p: *std::mem::MaybeUninit<T>, n: usize)
    req p[..n] |-> ?ms &*& foreach(ms, own::<std::mem::MaybeUninit<T>>(t));
    ens (p as *T)[..n] |-> _;
{
    if n == 0 {
        open array::<std::mem::MaybeUninit<T>>(p, 0, _);
        open foreach(nil, own::<std::mem::MaybeUninit<T>>(t));
        close array_::<T>(p as *T, 0, nil);
    } else {
        open array::<std::mem::MaybeUninit<T>>(p, n, ms);
        open foreach(ms, own::<std::mem::MaybeUninit<T>>(t));
        assert *p |-> ?m0;
        open own::<std::mem::MaybeUninit<T>>(t)(m0);
        leak <std::mem::MaybeUninit<T>>.own(t, m0);
        std::mem::open_MaybeUninit::<T>(p);
        array_MaybeUninit_to_array_::<T>(t, p + 1, n - 1);
        close array_::<T>(p as *T, n, _);
    }
}

lem foreach_MaybeUninit_own_intro<T>(t: thread_id_t, ms: list<std::mem::MaybeUninit<T>>)
    req true;
    ens foreach(ms, own::<std::mem::MaybeUninit<T>>(t));
{
    match ms {
        nil => {
            close foreach(nil, own::<std::mem::MaybeUninit<T>>(t));
        }
        cons(m0, ms0) => {
            MaybeUninit_own_intro::<T>(t, m0);
            close own::<std::mem::MaybeUninit<T>>(t)(m0);
            foreach_MaybeUninit_own_intro::<T>(t, ms0);
            close foreach(ms, own::<std::mem::MaybeUninit<T>>(t));
        }
    }
}

lem array__snoc<T>(p: *mut T, n: usize)
    req p[..n] |-> _ &*& points_to_::<T>(p + n, _);
    ens p[..n + 1] |-> _;
{
    points_to__limits::<T>(p + n);
    close array_::<T>(p + n + 1, 0, nil);
    close array_::<T>(p + n, 1, _);
    array__join::<T>(p);
}

pred ssg_half<T>(
    t: thread_id_t, ord: option<fix(T, T, bool)>,
    v_half: *mut T, s_half: *mut T, half_len: usize, cur_len: usize, orig_elems: list<T>
) =
    1 <= cur_len &*& cur_len <= half_len &*& length(orig_elems) == half_len &*&
    v_half[..cur_len] |-> _ &*&
    (v_half + cur_len)[..half_len - cur_len] |-> drop(cur_len, orig_elems) &*&
    foreach(drop(cur_len, orig_elems), own::<T>(t)) &*&
    s_half[..cur_len] |-> ?s_cur &*& foreach(s_cur, own::<T>(t)) &*&
    (s_half + cur_len)[..half_len - cur_len] |-> _ &*&
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, s_cur) == true &*&
            is_perm(s_cur, take(cur_len, orig_elems)) == true
    };

pred ssg_outer_inv<T>(
    t: thread_id_t, ord: option<fix(T, T, bool)>,
    v_base: *mut T, scratch_base: *mut T,
    len: usize, len_div_2: usize, presorted_len: usize,
    l_part: list<T>, r_part: list<T>,
    rem: list<usize>
) =
    if rem == [0, len_div_2] {
        ssg_half::<T>(t, ord, v_base, scratch_base, len_div_2, presorted_len, l_part) &*&
        ssg_half::<T>(t, ord, v_base + len_div_2, scratch_base + len_div_2, len - len_div_2, presorted_len, r_part)
    } else if rem == [len_div_2] {
        ssg_half::<T>(t, ord, v_base, scratch_base, len_div_2, len_div_2, l_part) &*&
        ssg_half::<T>(t, ord, v_base + len_div_2, scratch_base + len_div_2, len - len_div_2, presorted_len, r_part)
    } else {
        rem == nil &*&
        ssg_half::<T>(t, ord, v_base, scratch_base, len_div_2, len_div_2, l_part) &*&
        ssg_half::<T>(t, ord, v_base + len_div_2, scratch_base + len_div_2, len - len_div_2, len - len_div_2, r_part)
    };

pred ssn_loop_state<T>(
    t: thread_id_t, ord: option<fix(T, T, bool)>,
    v_base: *mut T, len: usize, len_div_2: usize, no_merge: bool,
    vs: list<T>,
    reg_ptr: *mut T, reg_len: usize,
    phase: i32
) =
    if phase == 0 {
        reg_ptr == v_base &*&
        reg_len == (if no_merge { len } else { len_div_2 }) &*&
        if no_merge {
            v_base[..len] |-> vs &*& foreach(vs, own::<T>(t))
        } else {
            v_base[..len_div_2] |-> take(len_div_2, vs) &*&
            foreach(take(len_div_2, vs), own::<T>(t)) &*&
            (v_base + len_div_2)[..len - len_div_2] |-> drop(len_div_2, vs) &*&
            foreach(drop(len_div_2, vs), own::<T>(t))
        }
    } else {
        phase == 1 &*& !no_merge &*&
        reg_ptr == v_base + len_div_2 &*&
        reg_len == len - len_div_2 &*&
        v_base[..len_div_2] |-> ?sl &*& foreach(sl, own::<T>(t)) &*&
        (v_base + len_div_2)[..len - len_div_2] |-> ?sr &*& foreach(sr, own::<T>(t)) &*&
        match ord {
            none => true,
            some(lt) =>
                sorted_by(lt, sl) == true &*&
                is_perm(sl, take(len_div_2, vs)) == true &*&
                is_perm(sr, drop(len_div_2, vs)) == true
        }
    };
@*/

// ===== END TRUSTED COMPARATOR & STD WRAPPERS =====

// It's important to differentiate between SMALL_SORT_THRESHOLD performance for
// small slices and small-sort performance sorting small sub-slices as part of
// the main quicksort loop. For the former, testing showed that the
// representative benchmarks for real-world performance are cold CPU state and
// not single-size hot benchmarks. For the latter the CPU will call them many
// times, so hot benchmarks are fine and more realistic. And it's worth it to
// optimize sorting small sub-slices with more sophisticated solutions than
// insertion sort.

/// Using a trait allows us to specialize on `Freeze` which in turn allows us to make safe
/// abstractions.
pub(crate) trait StableSmallSortTypeImpl: Sized {
    /// For which input length <= return value of this function, is it valid to call `small_sort`.
    fn small_sort_threshold() -> usize;

    /// Sorts `v` using strategies optimized for small sizes.
    fn small_sort<F: FnMut(&Self, &Self) -> bool>(
        v: &mut [Self],
        scratch: &mut [MaybeUninit<Self>],
        is_less: &mut F,
    );
}

// Default specialization impls are verified directly in `../verified-defaults/smallsort.rs`
// (VeriFast 26.10 maps overlapping specialization impls of the same trait to the same symbol name,
// so specialized impls are verified here and default impls are verified in `verified-defaults/`).

impl<T> StableSmallSortTypeImpl for T {
    #[inline(always)]
    default fn small_sort_threshold() -> usize {
        // Optimal number of comparisons, and good perf.
        SMALL_SORT_FALLBACK_THRESHOLD
    }

    #[inline(always)]
    default fn small_sort<F: FnMut(&T, &T) -> bool>(
        v: &mut [T],
        _scratch: &mut [MaybeUninit<T>],
        is_less: &mut F,
    ) {
        if v.len() >= 2 {
            insertion_sort_shift_left(v, 1, is_less);
        }
    }
}

impl<T: FreezeMarker> StableSmallSortTypeImpl for T {
    #[inline(always)]
    fn small_sort_threshold() -> usize
    //@ req true;
    //@ ens result == 32;
    {
        SMALL_SORT_GENERAL_THRESHOLD
    }

    #[inline(always)]
    fn small_sort<F: FnMut(&T, &T) -> bool>(
        v: &mut [T],
        scratch: &mut [MaybeUninit<T>],
        is_less: &mut F,
    )
    /*@
    req
        thread_token(?t) &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
        foreach(vs, own::<T>(t)) &*&
        (strip_pointer_metadata(scratch as pointer) as *std::mem::MaybeUninit<T>)[..scratch.len()] |-> ?ms &*&
        foreach(ms, own::<std::mem::MaybeUninit<T>>(t)) &*&
        comparator::<T, F>(t, is_less, ?ord, ?swo_w);
    @*/
    /*@
    ens
        thread_token(t) &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
        foreach(vs1, own::<T>(t)) &*&
        length(vs1) == v.len() &*&
        (strip_pointer_metadata(scratch as pointer) as *std::mem::MaybeUninit<T>)[..scratch.len()] |-> ?ms1 &*&
        foreach(ms1, own::<std::mem::MaybeUninit<T>>(t)) &*&
        comparator::<T, F>(t, is_less, ord, swo_w) &*&
        match ord {
            none => true,
            some(lt) =>
                sorted_by(lt, vs1) == true &*&
                is_perm(vs1, vs) == true
        };
    @*/
    /*@
    safety_proof {
        close comparator::<T, F>(_t, is_less, none, 0 as *_);
        call();
        open comparator::<T, F>(_t, is_less, none, 0 as *_);
    }
    @*/
    {
        small_sort_general_with_scratch(v, scratch, is_less);
    }
}

/// Using a trait allows us to specialize on `Freeze` which in turn allows us to make safe
/// abstractions.
pub(crate) trait UnstableSmallSortTypeImpl: Sized {
    /// For which input length <= return value of this function, is it valid to call `small_sort`.
    fn small_sort_threshold() -> usize;

    /// Sorts `v` using strategies optimized for small sizes.
    fn small_sort<F: FnMut(&Self, &Self) -> bool>(v: &mut [Self], is_less: &mut F);
}

impl<T> UnstableSmallSortTypeImpl for T {
    #[inline(always)]
    default fn small_sort_threshold() -> usize {
        SMALL_SORT_FALLBACK_THRESHOLD
    }

    #[inline(always)]
    default fn small_sort<F>(v: &mut [T], is_less: &mut F)
    where
        F: FnMut(&T, &T) -> bool,
    {
        small_sort_fallback(v, is_less);
    }
}

// Trait-dispatch bridge for `<T as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold` and
// `::small_sort`. VeriFast 26.10 does not yet support explicit contracts on safe trait required
// methods ("An explicit spec on a safe trait required function is not yet supported").
// Both exhaustive impls of `UnstableSmallSortFreezeTypeImpl` — the default `T: FreezeMarker`
// impl (verified in `../verified-defaults/smallsort.rs`) and the specialized
// `T: FreezeMarker + CopyMarker` impl (verified directly below) — are formally verified against
// these exact postconditions.

// === TRUSTED_FREEZE_DISPATCH_BEGIN ===
fn dispatch_unstable_freeze_threshold__VeriFast_wrapper<T: FreezeMarker>() -> usize
// === DISPATCH_FREEZE_THRESHOLD_SPEC_BEGIN ===
//@ req true;
//@ ens result == (if std::mem::size_of::<T>() * 48 <= 4096 { 32 } else { 16 });
// === DISPATCH_FREEZE_THRESHOLD_SPEC_END ===
//@ assume_correct
{
    <T as UnstableSmallSortFreezeTypeImpl>::small_sort_threshold()
}

fn dispatch_unstable_freeze_small_sort__VeriFast_wrapper<T: FreezeMarker, F>(
    v: &mut [T],
    is_less: &mut F,
)
where
    F: FnMut(&T, &T) -> bool,
// === DISPATCH_FREEZE_SMALL_SORT_SPEC_BEGIN ===
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<T>(t)) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    length(vs1) == v.len() &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, vs1) == true &*&
            is_perm(vs1, vs) == true
    };
@*/
/*@
safety_proof {
    close comparator::<T, F>(_t, is_less, none, 0 as *_);
    call();
    open comparator::<T, F>(_t, is_less, none, 0 as *_);
}
@*/
// === DISPATCH_FREEZE_SMALL_SORT_SPEC_END ===
//@ assume_correct
{
    <T as UnstableSmallSortFreezeTypeImpl>::small_sort(v, is_less);
}
// === TRUSTED_FREEZE_DISPATCH_END ===

impl<T: FreezeMarker> UnstableSmallSortTypeImpl for T {
    #[inline(always)]
    fn small_sort_threshold() -> usize
    //@ req true;
    //@ ens result == (if std::mem::size_of::<T>() * 48 <= 4096 { 32 } else { 16 });
    {
        dispatch_unstable_freeze_threshold__VeriFast_wrapper::<T>()
    }

    #[inline(always)]
    fn small_sort<F>(v: &mut [T], is_less: &mut F)
    where
        F: FnMut(&T, &T) -> bool,
    /*@
    req
        thread_token(?t) &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
        foreach(vs, own::<T>(t)) &*&
        comparator::<T, F>(t, is_less, ?ord, ?swo_w);
    @*/
    /*@
    ens
        thread_token(t) &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
        foreach(vs1, own::<T>(t)) &*&
        length(vs1) == v.len() &*&
        comparator::<T, F>(t, is_less, ord, swo_w) &*&
        match ord {
            none => true,
            some(lt) =>
                sorted_by(lt, vs1) == true &*&
                is_perm(vs1, vs) == true
        };
    @*/
    /*@
    safety_proof {
        close comparator::<T, F>(_t, is_less, none, 0 as *_);
        call();
        open comparator::<T, F>(_t, is_less, none, 0 as *_);
    }
    @*/
    {
        dispatch_unstable_freeze_small_sort__VeriFast_wrapper(v, is_less);
    }
}

/// FIXME(const_trait_impl) use original ipnsort approach with choose_unstable_small_sort,
/// as found here <https://github.com/Voultapher/sort-research-rs/blob/438fad5d0495f65d4b72aa87f0b62fc96611dff3/ipnsort/src/smallsort.rs#L83C10-L83C36>.
pub(crate) trait UnstableSmallSortFreezeTypeImpl: Sized + FreezeMarker {
    fn small_sort_threshold() -> usize;

    fn small_sort<F: FnMut(&Self, &Self) -> bool>(v: &mut [Self], is_less: &mut F);
}

impl<T: FreezeMarker> UnstableSmallSortFreezeTypeImpl for T {
    #[inline(always)]
    default fn small_sort_threshold() -> usize {
        if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {
            SMALL_SORT_GENERAL_THRESHOLD
        } else {
            SMALL_SORT_FALLBACK_THRESHOLD
        }
    }

    #[inline(always)]
    default fn small_sort<F>(v: &mut [T], is_less: &mut F)
    where
        F: FnMut(&T, &T) -> bool,
    {
        if (size_of::<T>() * SMALL_SORT_GENERAL_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE {
            small_sort_general(v, is_less);
        } else {
            small_sort_fallback(v, is_less);
        }
    }
}

/// SAFETY: Only used for run-time optimization heuristic.
#[unsafe(rustc_allow_lifetime_dependent_specialization)]
trait CopyMarker {}

impl<T: Copy> CopyMarker for T {}

impl<T: FreezeMarker + CopyMarker> UnstableSmallSortFreezeTypeImpl for T {
    #[inline(always)]
    fn small_sort_threshold() -> usize
    // === IMPL_FREEZE_THRESHOLD_SPEC_BEGIN ===
    //@ req true;
    //@ ens result == (if std::mem::size_of::<T>() * 48 <= 4096 { 32 } else { 16 });
    // === IMPL_FREEZE_THRESHOLD_SPEC_END ===
    {
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        if has_efficient_in_place_swap::<T>()
            && (size_of::<T>() * SMALL_SORT_NETWORK_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE
        {
            SMALL_SORT_NETWORK_THRESHOLD
        } else if usize_checked_mul_48__VeriFast_wrapper(size_of::<T>()) <= MAX_STACK_ARRAY_SIZE {
            SMALL_SORT_GENERAL_THRESHOLD
        } else {
            SMALL_SORT_FALLBACK_THRESHOLD
        }
    }

    #[inline(always)]
    fn small_sort<F>(v: &mut [T], is_less: &mut F)
    where
        F: FnMut(&T, &T) -> bool,
    // === IMPL_FREEZE_SMALL_SORT_SPEC_BEGIN ===
    /*@
    req
        thread_token(?t) &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
        foreach(vs, own::<T>(t)) &*&
        comparator::<T, F>(t, is_less, ?ord, ?swo_w);
    @*/
    /*@
    ens
        thread_token(t) &*&
        (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
        foreach(vs1, own::<T>(t)) &*&
        length(vs1) == v.len() &*&
        comparator::<T, F>(t, is_less, ord, swo_w) &*&
        match ord {
            none => true,
            some(lt) =>
                sorted_by(lt, vs1) == true &*&
                is_perm(vs1, vs) == true
        };
    @*/
    /*@
    safety_proof {
        close comparator::<T, F>(_t, is_less, none, 0 as *_);
        call();
        open comparator::<T, F>(_t, is_less, none, 0 as *_);
    }
    @*/
    // === IMPL_FREEZE_SMALL_SORT_SPEC_END ===
    {
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        if has_efficient_in_place_swap::<T>()
            && (size_of::<T>() * SMALL_SORT_NETWORK_SCRATCH_LEN) <= MAX_STACK_ARRAY_SIZE
        {
            small_sort_network(v, is_less);
        } else if usize_checked_mul_48__VeriFast_wrapper(size_of::<T>()) <= MAX_STACK_ARRAY_SIZE {
            small_sort_general(v, is_less);
        } else {
            small_sort_fallback(v, is_less);
        }
    }
}

/// Optimal number of comparisons, and good perf.
const SMALL_SORT_FALLBACK_THRESHOLD: usize = 16;

/// From a comparison perspective 20 was ~2% more efficient for fully random input, but for
/// wall-clock performance choosing 32 yielded better performance overall.
///
/// SAFETY: If you change this value, you have to adjust [`small_sort_general`] !
const SMALL_SORT_GENERAL_THRESHOLD: usize = 32;

/// [`small_sort_general`] uses [`sort8_stable`] as primitive and does a kind of ping-pong merge,
/// where the output of the first two [`sort8_stable`] calls is stored at the end of the scratch
/// buffer. This simplifies panic handling and avoids additional copies. This affects the required
/// scratch buffer size.
///
/// SAFETY: If you change this value, you have to adjust [`small_sort_general`] !
pub(crate) const SMALL_SORT_GENERAL_SCRATCH_LEN: usize = SMALL_SORT_GENERAL_THRESHOLD + 16;

/// SAFETY: If you change this value, you have to adjust [`small_sort_network`] !
const SMALL_SORT_NETWORK_THRESHOLD: usize = 32;
const SMALL_SORT_NETWORK_SCRATCH_LEN: usize = SMALL_SORT_NETWORK_THRESHOLD;

/// Using a stack array, could cause a stack overflow if the type `T` is very large. To be
/// conservative we limit the usage of small-sorts that require a stack array to types that fit
/// within this limit.
const MAX_STACK_ARRAY_SIZE: usize = 4096;

fn small_sort_fallback<T, F: FnMut(&T, &T) -> bool>(v: &mut [T], is_less: &mut F)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<T>(t)) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    length(vs1) == v.len() &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, vs1) == true &*&
            is_perm(vs1, vs) == true
    };
@*/
/*@
safety_proof {
    close comparator::<T, F>(_t, is_less, none, 0 as *_);
    call();
    open comparator::<T, F>(_t, is_less, none, 0 as *_);
}
@*/
{
    if v.len() >= 2 {
        /*@
        match ord {
            none => {}
            some(lt) => {
                match vs { nil => {} cons(x, xs0) => {} }
            }
        }
        @*/
        insertion_sort_shift_left(v, 1, is_less);
    } else {
        /*@
        match ord {
            none => {}
            some(lt) => {
                is_perm_refl(vs);
                match vs {
                    nil => {}
                    cons(x, xs0) => {
                        match xs0 { nil => {} cons(y, ys0) => {} }
                    }
                }
            }
        }
        @*/
    }
}

// === CALLEE_SPEC_BEGIN: small_sort_general ===
fn small_sort_general<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(v: &mut [T], is_less: &mut F)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<T>(t)) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    length(vs1) == v.len() &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, vs1) == true &*&
            is_perm(vs1, vs) == true
    };
@*/
/*@
safety_proof {
    close comparator::<T, F>(_t, is_less, none, 0 as *_);
    call();
    open comparator::<T, F>(_t, is_less, none, 0 as *_);
}
@*/
// === CALLEE_SPEC_END: small_sort_general ===
{
    let mut stack_array = mu_uninit_48__VeriFast_wrapper::<T>();

    // SAFETY: The memory is backed by `stack_array`, and the operation is safe as long as the len
    // is the same.
    let scratch = unsafe {
        //@ std::mem::open_MaybeUninit::<[T; 48]>(&stack_array);
        //@ Array__to_array_::<T, 48>(&stack_array as *[T; 48]);
        //@ std::mem::array__to_array_MaybeUninit::<T>(&stack_array as *T);
        //@ assert (&stack_array as *std::mem::MaybeUninit<T>)[..48] |-> ?ms_init;
        //@ foreach_MaybeUninit_own_intro::<T>(t, ms_init);
        //@ array_valid_slice_ptr::<std::mem::MaybeUninit<T>>(&stack_array as *std::mem::MaybeUninit<T>, 48);
        slice::from_raw_parts_mut(
            mu_as_mut_ptr_48__VeriFast_wrapper(&mut stack_array) as *mut MaybeUninit<T>,
            SMALL_SORT_GENERAL_SCRATCH_LEN,
        )
    };

    small_sort_general_with_scratch(v, scratch, is_less);
    //@ array_MaybeUninit_to_array_::<T>(t, &stack_array as *std::mem::MaybeUninit<T>, 48);
    //@ std::array::array__to_Array_::<T, 48>(&stack_array as *[T; 48]);
    //@ std::mem::close_MaybeUninit_::<[T; 48]>(&stack_array);
}

unsafe fn ssg_insert_rest__VeriFast_wrapper<T, F: FnMut(&T, &T) -> bool>(
    src: *mut T,
    dst: *mut T,
    presorted_len: usize,
    desired_len: usize,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w) &*&
    ssg_half::<T>(t, ord, src, dst, desired_len, presorted_len, ?half_elems);
@*/
/*@
ens
    thread_token(t) &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    ssg_half::<T>(t, ord, src, dst, desired_len, desired_len, half_elems);
@*/
{
    //@ open ssg_half::<T>(t, ord, src, dst, desired_len, presorted_len, half_elems);
    //@ close ssg_half::<T>(t, ord, src, dst, desired_len, presorted_len, half_elems);
    let r = presorted_len..desired_len;
    let mut r_iter = r.into_iter();
    loop {
        /*@
        inv
            r_iter |-> ?ri &*& ri.end == desired_len &*&
            presorted_len <= ri.start &*& ri.start <= desired_len &*&
            thread_token(t) &*&
            comparator::<T, F>(t, is_less, ord, swo_w) &*&
            ssg_half::<T>(t, ord, src, dst, desired_len, ri.start, half_elems);
        @*/
        let r_iter_ref = &mut r_iter;
        match r_iter_ref.next() {
            None => {
                break;
            }
            Some(i) => {
                //@ open ssg_half::<T>(t, ord, src, dst, desired_len, i, half_elems);
                //@ assert dst[..i] |-> ?s_cur;
                //@ drop_n_plus_one(i, half_elems);
                //@ open array::<T>(src + i, desired_len - i, drop(i, half_elems));
                //@ open foreach(drop(i, half_elems), own::<T>(t));
                //@ open array_::<T>(dst + i, desired_len - i, _);
                //@ points_to_limits::<T>(src + i);
                //@ points_to__limits::<T>(dst + i);
                //@ close array::<T>(src + i + 1, 0, nil);
                //@ close array::<T>(src + i, 1, cons(nth(i, half_elems), nil));
                //@ close array_::<T>(dst + i + 1, 0, nil);
                //@ close array_::<T>(dst + i, 1, _);
                //@ array__ptr_limits::<T>(src, i, i);
                //@ array_ptr_limits::<T>(dst, i, i);
                unsafe {
                    ptr::copy_nonoverlapping(src.add(i), dst.add(i), 1);
                    //@ open array::<T>(src + i, 1, _);
                    //@ open array::<T>(src + i + 1, 0, _);
                    //@ open points_to::<T>(src + i, _);
                    //@ array__snoc::<T>(src, i);
                    //@ open array::<T>(dst + i, 1, _);
                    //@ open array::<T>(dst + i + 1, 0, _);
                    //@ array_snoc::<T>(dst, i, nth(i, half_elems));
                    //@ close foreach(nil, own::<T>(t));
                    //@ close foreach(cons(nth(i, half_elems), nil), own::<T>(t));
                    //@ foreach_append(s_cur, cons(nth(i, half_elems), nil));
                    //@ take_append(i, s_cur, cons(nth(i, half_elems), nil));
                    insert_tail(dst, dst.add(i), is_less);
                }
                /*@
                {
                    assert dst[..i + 1] |-> ?s_next;
                    match ord {
                        none => {}
                        some(lt) => {
                            is_perm_refl(cons(nth(i, half_elems), nil));
                            is_perm_append(s_cur, take(i, half_elems), cons(nth(i, half_elems), nil), cons(nth(i, half_elems), nil));
                            take_plus_one(i, half_elems);
                            is_perm_trans(s_next, append(s_cur, cons(nth(i, half_elems), nil)), take(i + 1, half_elems));
                        }
                    }
                    close ssg_half::<T>(t, ord, src, dst, desired_len, i + 1, half_elems);
                }
                @*/
            }
        }
    }
}

fn small_sort_general_with_scratch<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v: &mut [T],
    scratch: &mut [MaybeUninit<T>],
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<T>(t)) &*&
    (strip_pointer_metadata(scratch as pointer) as *std::mem::MaybeUninit<T>)[..scratch.len()] |-> ?ms &*&
    foreach(ms, own::<std::mem::MaybeUninit<T>>(t)) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    length(vs1) == v.len() &*&
    (strip_pointer_metadata(scratch as pointer) as *std::mem::MaybeUninit<T>)[..scratch.len()] |-> ?ms1 &*&
    foreach(ms1, own::<std::mem::MaybeUninit<T>>(t)) &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, vs1) == true &*&
            is_perm(vs1, vs) == true
    };
@*/
/*@
safety_proof {
    close comparator::<T, F>(_t, is_less, none, 0 as *_);
    call();
    open comparator::<T, F>(_t, is_less, none, 0 as *_);
}
@*/
{
    let len = v.len();
    if len < 2 {
        /*@
        match ord {
            none => {}
            some(lt) => {
                is_perm_refl(vs);
                match vs {
                    nil => {}
                    cons(x, xs0) => {
                        match xs0 { nil => {} cons(y, ys0) => {} }
                    }
                }
            }
        }
        @*/
        return;
    }

    if scratch.len() < usize_checked_add_16__VeriFast_wrapper(len) {
        intrinsics::abort_immediate();
    }

    let v_base = slice_as_mut_ptr__VeriFast_wrapper(v);
    let len_div_2 = len / 2;
    //@ div_rem_nonneg(len, 2);

    // SAFETY: See individual comments.
    unsafe {
        //@ let scratch_len = scratch.len();
        //@ array_MaybeUninit_to_array_::<T>(t, strip_pointer_metadata(scratch as pointer) as *std::mem::MaybeUninit<T>, scratch_len);
        let scratch_base = slice_as_mut_ptr__VeriFast_wrapper(scratch) as *mut T;
        //@ let l_part = take(len_div_2, vs);
        //@ let r_part = drop(len_div_2, vs);
        //@ array_ptr_limits::<T>(v_base, len, len_div_2);
        //@ array__ptr_limits::<T>(scratch_base, scratch_len, len_div_2);
        //@ array__ptr_limits::<T>(scratch_base, scratch_len, len);
        //@ array__ptr_limits::<T>(scratch_base, scratch_len, len + 8);
        //@ array_split::<T>(v_base, len_div_2);
        //@ foreach_split(vs, own::<T>(t), len_div_2);
        //@ array__split::<T>(scratch_base, len);
        //@ array__split::<T>(scratch_base, len_div_2);

        let presorted_len = if const { size_of::<T>() <= 16 } && len >= 16 {
            //@ array_split::<T>(v_base, 8);
            //@ foreach_split(l_part, own::<T>(t), 8);
            //@ array__split::<T>(scratch_base, 8);
            //@ array__split::<T>(scratch_base + len, 16);
            //@ array__split::<T>(scratch_base + len, 8);
            // SAFETY: scratch_base is valid and has enough space.
            sort8_stable(v_base, scratch_base, scratch_base.add(len), is_less);
            //@ array_to_array_::<T>(v_base);
            //@ array_to_array_::<T>(scratch_base + len);
            //@ close ssg_half::<T>(t, ord, v_base, scratch_base, len_div_2, 8, l_part);
            //@ array_split::<T>(v_base + len_div_2, 8);
            //@ foreach_split(r_part, own::<T>(t), 8);
            //@ array__split::<T>(scratch_base + len_div_2, 8);
            sort8_stable(
                v_base.add(len_div_2),
                scratch_base.add(len_div_2),
                scratch_base.add(len + 8),
                is_less,
            );
            //@ array_to_array_::<T>(v_base + len_div_2);
            //@ array_to_array_::<T>(scratch_base + len + 8);
            //@ array__join::<T>(scratch_base + len);
            //@ array__join::<T>(scratch_base + len);
            //@ close ssg_half::<T>(t, ord, v_base + len_div_2, scratch_base + len_div_2, len - len_div_2, 8, r_part);

            8
        } else if len >= 8 {
            //@ array_split::<T>(v_base, 4);
            //@ foreach_split(l_part, own::<T>(t), 4);
            //@ array__split::<T>(scratch_base, 4);
            // SAFETY: scratch_base is valid and has enough space.
            sort4_stable(v_base, scratch_base, is_less);
            //@ array_to_array_::<T>(v_base);
            //@ close ssg_half::<T>(t, ord, v_base, scratch_base, len_div_2, 4, l_part);
            //@ array_split::<T>(v_base + len_div_2, 4);
            //@ foreach_split(r_part, own::<T>(t), 4);
            //@ array__split::<T>(scratch_base + len_div_2, 4);
            sort4_stable(v_base.add(len_div_2), scratch_base.add(len_div_2), is_less);
            //@ array_to_array_::<T>(v_base + len_div_2);
            //@ close ssg_half::<T>(t, ord, v_base + len_div_2, scratch_base + len_div_2, len - len_div_2, 4, r_part);

            4
        } else {
            //@ array_split::<T>(v_base, 1);
            //@ foreach_split(l_part, own::<T>(t), 1);
            //@ array__split::<T>(scratch_base, 1);
            ptr::copy_nonoverlapping(v_base, scratch_base, 1);
            //@ array_to_array_::<T>(v_base);
            //@ match ord { none => {} some(lt) => { match take(1, l_part) { nil => {} cons(x, xs0) => { match xs0 { nil => {} cons(y, ys0) => {} } } } is_perm_refl(take(1, l_part)); } }
            //@ close ssg_half::<T>(t, ord, v_base, scratch_base, len_div_2, 1, l_part);
            //@ array_split::<T>(v_base + len_div_2, 1);
            //@ foreach_split(r_part, own::<T>(t), 1);
            //@ array__split::<T>(scratch_base + len_div_2, 1);
            ptr::copy_nonoverlapping(v_base.add(len_div_2), scratch_base.add(len_div_2), 1);
            //@ array_to_array_::<T>(v_base + len_div_2);
            //@ match ord { none => {} some(lt) => { match take(1, r_part) { nil => {} cons(x, xs0) => { match xs0 { nil => {} cons(y, ys0) => {} } } } is_perm_refl(take(1, r_part)); } }
            //@ close ssg_half::<T>(t, ord, v_base + len_div_2, scratch_base + len_div_2, len - len_div_2, 1, r_part);

            1
        };

        //@ close ssg_outer_inv::<T>(t, ord, v_base, scratch_base, len, len_div_2, presorted_len, l_part, r_part, [0, len_div_2]);
        {
            let mut offset_iter = array2_into_iter_0__VeriFast_wrapper(len_div_2);
            loop {
                /*@
                inv
                    offset_iter |-> ?oit &*&
                    <std::array::IntoIter<usize, 2>>.own(t, oit) &*&
                    thread_token(t) &*&
                    comparator::<T, F>(t, is_less, ord, swo_w) &*&
                    (scratch_base + len)[..scratch_len - len] |-> _ &*&
                    ssg_outer_inv::<T>(t, ord, v_base, scratch_base, len, len_div_2, presorted_len, l_part, r_part, oit.elems());
                @*/
                let offset_iter_ref = &mut offset_iter;
                match array2_iter_next__VeriFast_wrapper(offset_iter_ref) {
                    None => {
                        break;
                    }
                    Some(offset) => {
                        //@ open ssg_outer_inv::<T>(t, ord, v_base, scratch_base, len, len_div_2, presorted_len, l_part, r_part, oit.elems());
                        // SAFETY: at this point dst is initialized with presorted_len elements.
                        // We extend this to desired_len, src is valid for desired_len elements.
                        let src = v_base.add(offset);
                        let dst = scratch_base.add(offset);
                        let desired_len = if offset == 0 { len_div_2 } else { len - len_div_2 };

                        ssg_insert_rest__VeriFast_wrapper(src, dst, presorted_len, desired_len, is_less);
                        //@ close ssg_outer_inv::<T>(t, ord, v_base, scratch_base, len, len_div_2, presorted_len, l_part, r_part, if offset == 0 { [len_div_2] } else { nil });
                    }
                }
            }
            //@ open ssg_outer_inv::<T>(t, ord, v_base, scratch_base, len, len_div_2, presorted_len, l_part, r_part, oit.elems());
        }
        //@ open ssg_half::<T>(t, ord, v_base, scratch_base, len_div_2, len_div_2, l_part);
        //@ open ssg_half::<T>(t, ord, v_base + len_div_2, scratch_base + len_div_2, len - len_div_2, len - len_div_2, r_part);
        //@ assert scratch_base[..len_div_2] |-> ?sl &*& (scratch_base + len_div_2)[..len - len_div_2] |-> ?sr;
        //@ open array::<T>(v_base + len_div_2, 0, _);
        //@ open foreach(nil, own::<T>(t));
        //@ open array_::<T>(scratch_base + len_div_2, 0, _);
        //@ open array::<T>(v_base + len, 0, _);
        //@ open foreach(nil, own::<T>(t));
        //@ open array_::<T>(scratch_base + len, 0, _);
        //@ array__join::<T>(v_base);
        //@ array_join_n::<T>(scratch_base, len_div_2, len - len_div_2);
        //@ foreach_append(sl, sr);
        /*@
        {
            match ord {
                none => {}
                some(lt) => {
                    take_append(len_div_2, sl, sr);
                    drop_append(len_div_2, sl, sr);
                    is_perm_append(sl, l_part, sr, r_part);
                    append_take_drop_n(vs, len_div_2);
                }
            }
        }
        @*/

        // SAFETY: see comment in `CopyOnDrop::drop`.
        let drop_guard = CopyOnDrop { src: scratch_base, dst: v_base, len };

        // SAFETY: at this point scratch_base is fully initialized, allowing us
        // to use it as the source of our merge back into the original array.
        // If a panic occurs we ensure the original array is restored to a valid
        // permutation of the input through drop_guard. This technique is similar
        // to ping-pong merging.
        //@ array_valid_slice_ptr::<T>(scratch_base, len);
        bidirectional_merge(
            slice::from_raw_parts(drop_guard.src, drop_guard.len),
            drop_guard.dst,
            is_less,
        );
        forget_copy_on_drop__VeriFast_wrapper(drop_guard);
        /*@
        {
            assert v_base[..len] |-> ?res;
            match ord {
                none => {}
                some(lt) => {
                    is_perm_trans(res, append(sl, sr), vs);
                }
            }
            array_to_array_::<T>(scratch_base);
            array__join::<T>(scratch_base);
            std::mem::array__to_array_MaybeUninit::<T>(scratch_base);
            assert (scratch_base as *std::mem::MaybeUninit<T>)[..scratch_len] |-> ?ms1;
            foreach_MaybeUninit_own_intro::<T>(t, ms1);
        }
        @*/
    }
}

struct CopyOnDrop<T> {
    src: *const T,
    dst: *mut T,
    len: usize,
}

/*@

pred_ctor CopyOnDrop_na_inv<T>(id: i32, src: *const T, dst: *mut T, len: usize, elems: list<T>)() =
    [1/2]ghost_cell::<bool>(id, ?dropped) &*&
    [1/2]array::<T>(src as *mut T, len, elems) &*&
    if dropped {
        array::<T>(dst, len, elems)
    } else {
        array_::<T>(dst, len, _)
    };

pred<T> <CopyOnDrop<T>>.own(t, self_) =
    exists::<i32>(?id) &*&
    exists::<list<T>>(?elems) &*&
    [_]na_inv(t, MaskTop, CopyOnDrop_na_inv::<T>(id, self_.src, self_.dst, self_.len, elems)) &*&
    [1/2]ghost_cell::<bool>(id, false);

@*/

impl<T> Drop for CopyOnDrop<T> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& t == currentThread &*& <CopyOnDrop<T>>.full_borrow_content(t, self)();
    //@ ens thread_token(t) &*& struct_CopyOnDrop_padding(self) &*& (*self).src |-> ?src &*& (*self).dst |-> ?dst &*& (*self).len |-> ?len;
    {
        //@ open CopyOnDrop_full_borrow_content::<T>(t, self)();
        //@ open <CopyOnDrop<T>>.own(t, *self);
        //@ assert exists::<i32>(?id) &*& exists::<list<T>>(?elems);
        //@ open thread_token(t);
        //@ open_na_inv(t, MaskTop, CopyOnDrop_na_inv::<T>(id, (*self).src, (*self).dst, (*self).len, elems));
        //@ open CopyOnDrop_na_inv::<T>(id, (*self).src, (*self).dst, (*self).len, elems)();
        // SAFETY: `src` must contain `len` initialized elements, and dst must
        // be valid to write `len` elements.
        unsafe {
            ptr::copy_nonoverlapping(self.src, self.dst, self.len);
        }
        //@ ghost_cell_mutate::<bool>(id, true);
        //@ close CopyOnDrop_na_inv::<T>(id, (*self).src, (*self).dst, (*self).len, elems)();
        //@ close_na_inv(t, MaskTop);
        //@ thread_token_merge(t, mask_diff(MaskTop, MaskTop), MaskTop);
        //@ close thread_token(t);
        //@ ghost_cell_leak::<bool>(id);
    }
}

fn small_sort_network<T, F>(v: &mut [T], is_less: &mut F)
where
    T: FreezeMarker,
    F: FnMut(&T, &T) -> bool,
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<T>(t)) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    length(vs1) == v.len() &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, vs1) == true &*&
            is_perm(vs1, vs) == true
    };
@*/
/*@
safety_proof {
    close comparator::<T, F>(_t, is_less, none, 0 as *_);
    call();
    open comparator::<T, F>(_t, is_less, none, 0 as *_);
}
@*/
{
    // This implementation is tuned to be efficient for integer types.

    let len = v.len();
    if len < 2 {
        /*@
        match ord {
            none => {}
            some(lt) => {
                is_perm_refl(vs);
                match vs {
                    nil => {}
                    cons(x, xs0) => {
                        match xs0 { nil => {} cons(y, ys0) => {} }
                    }
                }
            }
        }
        @*/
        return;
    }

    if len > SMALL_SORT_NETWORK_SCRATCH_LEN {
        intrinsics::abort_immediate();
    }

    let mut stack_array = mu_uninit_32__VeriFast_wrapper::<T>();

    let len_div_2 = len / 2;
    //@ div_rem_nonneg(len, 2);
    let no_merge = len < 18;

    let v_base = slice_as_mut_ptr__VeriFast_wrapper(v);
    let initial_region_len = if no_merge { len } else { len_div_2 };
    //@ array_ptr_limits::<T>(v_base, len, len_div_2);
    /*@
    {
        if !no_merge {
            array_split::<T>(v_base, len_div_2);
            foreach_split(vs, own::<T>(t), len_div_2);
            array_valid_slice_ptr::<T>(v_base, len_div_2);
        } else {
            array_valid_slice_ptr::<T>(v_base, len);
        }
    }
    @*/
    // SAFETY: Both possible values of `initial_region_len` are in-bounds.
    let mut region = unsafe { slice::from_raw_parts_mut(v_base, initial_region_len) };
    //@ close ssn_loop_state::<T>(t, ord, v_base, len, len_div_2, no_merge, vs, strip_pointer_metadata(region as pointer) as *mut T, region.len(), 0);
    //@ close exists::<i32>(0);

    // Avoid compiler unrolling, we *really* don't want that to happen here for binary-size reasons.
    loop {
        /*@
        inv
            exists::<i32>(?phase) &*&
            thread_token(t) &*&
            comparator::<T, F>(t, is_less, ord, swo_w) &*&
            ssn_loop_state::<T>(t, ord, v_base, len, len_div_2, no_merge, vs, strip_pointer_metadata(region as pointer) as *mut T, region.len(), phase);
        @*/
        //@ open exists::<i32>(_);
        //@ open ssn_loop_state::<T>(t, ord, v_base, len, len_div_2, no_merge, vs, strip_pointer_metadata(region as pointer) as *mut T, region.len(), phase);
        //@ assert (strip_pointer_metadata(region as pointer) as *T)[..region.len()] |-> ?reg_vs0;
        let presorted_len = if region.len() >= 13 {
            sort13_optimal(region, is_less);
            13
        } else if region.len() >= 9 {
            sort9_optimal(region, is_less);
            9
        } else {
            /*@
            match ord {
                none => {}
                some(lt) => {
                    is_perm_refl(reg_vs0);
                    match reg_vs0 { nil => {} cons(x, xs0) => {} }
                }
            }
            @*/
            1
        };

        //@ assert (strip_pointer_metadata(region as pointer) as *T)[..region.len()] |-> ?reg_vs1;
        insertion_sort_shift_left(region, presorted_len, is_less);
        //@ assert (strip_pointer_metadata(region as pointer) as *T)[..region.len()] |-> ?reg_vs2;
        //@ match ord { none => {} some(lt) => { is_perm_trans(reg_vs2, reg_vs1, reg_vs0); } }

        if no_merge {
            return;
        }

        if slice_as_ptr__VeriFast_wrapper(region) != v_base {
            /*@
            if phase == 0 {
                assert false;
            }
            @*/
            break;
        }

        /*@
        {
            if phase == 0 {
                array_valid_slice_ptr::<T>(v_base + len_div_2, len - len_div_2);
                match ord {
                    none => {}
                    some(lt) => {
                        is_perm_refl(drop(len_div_2, vs));
                    }
                }
            } else {
                array_valid_slice_ptr::<T>(v_base + len_div_2, len - len_div_2);
                match ord {
                    none => {}
                    some(lt) => {
                        is_perm_trans(reg_vs2, reg_vs0, drop(len_div_2, vs));
                    }
                }
            }
        }
        @*/
        // SAFETY: The right side of `v` based on `len_div_2` is guaranteed in-bounds.
        unsafe { region = slice::from_raw_parts_mut(v_base.add(len_div_2), len - len_div_2) };
        //@ close ssn_loop_state::<T>(t, ord, v_base, len, len_div_2, no_merge, vs, strip_pointer_metadata(region as pointer) as *mut T, region.len(), 1);
        //@ close exists::<i32>(1);
    }

    //@ assert v_base[..len_div_2] |-> ?sl &*& (v_base + len_div_2)[..len - len_div_2] |-> ?sr;
    //@ array_join_n::<T>(v_base, len_div_2, len - len_div_2);
    //@ foreach_append(sl, sr);
    /*@
    {
        match ord {
            none => {}
            some(lt) => {
                is_perm_trans(sr, reg_vs0, drop(len_div_2, vs));
                take_append(len_div_2, sl, sr);
                drop_append(len_div_2, sl, sr);
                is_perm_append(sl, take(len_div_2, vs), sr, drop(len_div_2, vs));
                append_take_drop_n(vs, len_div_2);
            }
        }
    }
    @*/

    // SAFETY: We checked that T is Freeze and thus observation safe.
    // Should is_less panic v was not modified in parity_merge and retains it's original input.
    // scratch and v must not alias and scratch has v.len() space.
    unsafe {
        //@ std::mem::open_MaybeUninit::<[T; 32]>(&stack_array);
        //@ Array__to_array_::<T, 32>(&stack_array as *[T; 32]);
        let scratch_base = mu_as_mut_ptr_32__VeriFast_wrapper(&mut stack_array) as *mut T;
        //@ array__split::<T>(scratch_base, len);
        //@ array_valid_slice_ptr::<T>(v_base, len);
        bidirectional_merge(slice::from_raw_parts_mut(v_base, len), scratch_base, is_less);
        //@ assert scratch_base[..len] |-> ?res;
        //@ array_to_array_::<T>(v_base);
        ptr::copy_nonoverlapping(scratch_base, v_base, len);
        /*@
        {
            match ord {
                none => {}
                some(lt) => {
                    is_perm_trans(res, append(sl, sr), vs);
                }
            }
            array_valid_slice_ptr::<T>(scratch_base, len);
            array_to_array_::<T>(scratch_base);
            array__join::<T>(scratch_base);
            std::array::array__to_Array_::<T, 32>(&stack_array as *[T; 32]);
            std::mem::close_MaybeUninit_::<[T; 32]>(&stack_array);
        }
        @*/
    }
}

/// Swap two values in the slice pointed to by `v_base` at the position `a_pos` and `b_pos` if the
/// value at position `b_pos` is less than the one at position `a_pos`.
///
/// Purposefully not marked `#[inline]`, despite us wanting it to be inlined for integers like
/// types. `is_less` could be a huge function and we want to give the compiler an option to
/// not inline this function. For the same reasons that this function is very perf critical
/// it should be in the same module as the functions that use it.
unsafe fn swap_if_less<T, F>(v_base: *mut T, a_pos: usize, b_pos: usize, is_less: &mut F)
where
    F: FnMut(&T, &T) -> bool,
/*@
req
    thread_token(?t) &*&
    v_base[..?len] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    a_pos < len &*& b_pos < len &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w);
@*/
/*@
ens
    thread_token(t) &*&
    v_base[..len] |-> ?vs1 &*& foreach(vs1, own::<T>(t)) &*&
    length(vs1) == len &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            swap_step_rel::<T>(lt, vs, a_pos, b_pos, vs1) &*&
            is_perm(vs1, vs) == true
    };
@*/
{
    // SAFETY: the caller must guarantee that `a_pos` and `b_pos` each added to `v_base` yield valid
    // pointers into `v_base`, and are properly aligned, and part of the same allocation.
    unsafe {
        //@ array_open_two::<T>(v_base, a_pos, b_pos);
        let v_a = v_base.add(a_pos);
        let v_b = v_base.add(b_pos);

        // PANIC SAFETY: if is_less panics, no scratch memory was created and the slice should still be
        // in a well defined state, without duplicates.

        // Important to only swap if it is more and not if it is equal. is_less should return false for
        // equal, so we don't swap.
        //@ open comparator::<T, F>(t, is_less, ord, swo_w);
        //@ close comparator::<T, F>(t, is_less, ord, swo_w);
        //@ let k = begin_lifetime();
        //@ let p_b = precreate_ref(v_b);
        //@ let p_a = precreate_ref(v_a);
        /*@
        match ord {
            none => {
                produce_type_interp::<T>();
                if a_pos == b_pos {
                    open own::<T>(t)(nth(a_pos, vs));
                    close_full_borrow_content::<T>(t, v_a);
                    borrow(k, <T>.full_borrow_content(t, v_a));
                    share_full_borrow::<T>(k, t, v_a);
                    init_ref_share::<T>(k, t, p_b);
                    init_ref_share::<T>(k, t, p_a);
                } else {
                    open own::<T>(t)(nth(a_pos, vs));
                    open own::<T>(t)(nth(b_pos, vs));
                    close_full_borrow_content::<T>(t, v_b);
                    close_full_borrow_content::<T>(t, v_a);
                    borrow(k, <T>.full_borrow_content(t, v_b));
                    borrow(k, <T>.full_borrow_content(t, v_a));
                    share_full_borrow::<T>(k, t, v_b);
                    share_full_borrow::<T>(k, t, v_a);
                    init_ref_share::<T>(k, t, p_b);
                    init_ref_share::<T>(k, t, p_a);
                }
                leak type_interp::<T>();
                merge_fractions lifetime_token(k);
                open_frac_borrow(k, ref_initialized_(p_b), 1/4);
                open [?fr_b]ref_initialized_::<T>(p_b)();
                open_frac_borrow(k, ref_initialized_(p_a), 1/4);
                open [?fr_a]ref_initialized_::<T>(p_a)();
            }
            some(lt) => {
                if a_pos == b_pos {
                    open own::<T>(t)(nth(a_pos, vs));
                } else {
                    open own::<T>(t)(nth(a_pos, vs));
                    open own::<T>(t)(nth(b_pos, vs));
                }
                init_ref_readonly(p_b, 1/4);
                init_ref_readonly(p_a, 1/3);
                close exists::<bool>(a_pos == b_pos);
            }
        }
        @*/
        let should_swap = call_is_less__VeriFast_wrapper(is_less, &*v_b, &*v_a);
        /*@
        match ord {
            none => {
                assert [?fr_b]ref_initialized::<T>(p_b) &*& close_frac_borrow_token(fr_b, ref_initialized_(p_b), _, k);
                assert [?fr_a]ref_initialized::<T>(p_a) &*& close_frac_borrow_token(fr_a, ref_initialized_(p_a), _, k);
                close [fr_b]ref_initialized_::<T>(p_b)();
                close_frac_borrow(fr_b, ref_initialized_(p_b));
                close [fr_a]ref_initialized_::<T>(p_a)();
                close_frac_borrow(fr_a, ref_initialized_(p_a));
                merge_fractions lifetime_token(k);
            }
            some(lt) => {
                end_ref_readonly(p_a);
                end_ref_readonly(p_b);
            }
        }
        @*/
        //@ end_lifetime(k);
        /*@
        match ord {
            none => {
                if a_pos == b_pos {
                    borrow_end(k, <T>.full_borrow_content(t, v_a));
                    open_full_borrow_content::<T>(t, v_a);
                } else {
                    borrow_end(k, <T>.full_borrow_content(t, v_b));
                    borrow_end(k, <T>.full_borrow_content(t, v_a));
                    open_full_borrow_content::<T>(t, v_b);
                    open_full_borrow_content::<T>(t, v_a);
                }
            }
            some(lt) => {}
        }
        @*/

        // This is a branchless version of swap if.
        // The equivalent code with a branch would be:
        //
        // if should_swap {
        //     ptr::swap(v_a, v_b, 1);
        // }

        // The goal is to generate cmov instructions here.
        let v_a_swap = select_unpredictable_ptr_mut__VeriFast_wrapper(should_swap, v_b, v_a);
        let v_b_swap = select_unpredictable_ptr_mut__VeriFast_wrapper(should_swap, v_a, v_b);

        //@ if should_swap {} else {}
        let mut v_b_swap_tmp = ManuallyDrop::new(ptr::read(v_b_swap));
        /*@
        {
            if a_pos == b_pos {
                close exists::<option<isize>>(some(0));
                to_u8s_::<T>(v_a);
            } else if should_swap {
                close exists::<option<isize>>(none);
                to_u8s_::<T>(v_b);
                to_u8s_::<T>(v_a);
            } else {
                close exists::<option<isize>>(some(0));
                to_u8s_::<T>(v_a);
            }
        }
        @*/
        ptr::copy(v_a_swap, v_a, 1);
        /*@
        if a_pos == b_pos {
            from_u8s_::<T>(v_a);
        } else if should_swap {
            from_u8s_::<T>(v_b);
            from_u8s_::<T>(v_a);
        } else {
            from_u8s_::<T>(v_a);
        }
        @*/
        //@ let p_tmp = precreate_ref(&v_b_swap_tmp);
        //@ init_ref_readonly(p_tmp, 1/2);
        //@ assert [1/2](*p_tmp |-> ?tmp_val);
        //@ points_to_limits(p_tmp);
        //@ points_to_limits(v_b);
        //@ close [1/2]array(p_tmp + 1, 0, nil);
        //@ close [1/2]array(p_tmp, 1, cons(tmp_val, nil));
        ptr::copy_nonoverlapping(&*v_b_swap_tmp, v_b, 1);
        //@ open [1/2]array(p_tmp, 1, _);
        //@ open [1/2]array(p_tmp + 1, 0, _);
        //@ open array(v_b, 1, _);
        //@ open array(v_b + 1, 0, _);
        //@ end_ref_readonly(p_tmp);
        //@ assert *v_a |-> ?final_a;
        /*@
        if a_pos == b_pos {
            close own::<T>(t)(final_a);
            array_close_two::<T>(v_base, a_pos, b_pos, final_a, final_a);
            match ord {
                none => {}
                some(lt) => {
                    update_list_id(a_pos, vs);
                    if should_swap {
                        update_list_twice(a_pos, nth(a_pos, vs), nth(a_pos, vs), vs);
                        update_list_id(a_pos, vs);
                    }
                    is_perm_refl(vs);
                    close swap_step_rel::<T>(lt, vs, a_pos, b_pos, vs);
                }
            }
        } else {
            assert *v_b |-> ?final_b;
            close own::<T>(t)(final_a);
            close own::<T>(t)(final_b);
            array_close_two::<T>(v_base, a_pos, b_pos, final_a, final_b);
            match ord {
                none => {}
                some(lt) => {
                    if should_swap {
                        is_perm_swap_list(vs, a_pos, b_pos);
                        close swap_step_rel::<T>(lt, vs, a_pos, b_pos, swap_list(vs, a_pos, b_pos));
                    } else {
                        update_list_id(a_pos, vs);
                        update_list_id(b_pos, vs);
                        is_perm_refl(vs);
                        close swap_step_rel::<T>(lt, vs, a_pos, b_pos, vs);
                    }
                }
            }
        }
        @*/
    }
}

/// Sorts the first 9 elements of `v` with a fast fixed function.
///
/// Should `is_less` generate substantial amounts of code the compiler can choose to not inline
/// `swap_if_less`. If the code of a sort impl changes so as to call this function in multiple
/// places, `#[inline(never)]` is recommended to keep binary-size in check. The current design of
/// `small_sort_network` makes sure to only call this once.
fn sort9_optimal<T, F>(v: &mut [T], is_less: &mut F)
where
    F: FnMut(&T, &T) -> bool,
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<T>(t)) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    length(vs1) == v.len() &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, take(9, vs1)) == true &*&
            is_perm(vs1, vs) == true &*&
            drop(9, vs1) == drop(9, vs)
    };
@*/
/*@
safety_proof {
    close comparator::<T, F>(_t, is_less, none, 0 as *_);
    call();
    open comparator::<T, F>(_t, is_less, none, 0 as *_);
}
@*/
{
    if v.len() < 9 {
        intrinsics::abort_immediate();
    }

    let v_base = slice_as_mut_ptr__VeriFast_wrapper(v);

    // Optimal sorting network see:
    // https://bertdobbelaere.github.io/sorting_networks.html.

    // SAFETY: We checked the len.
    unsafe {
        //@ array_split::<T>(v_base, 9);
        //@ foreach_split(vs, own::<T>(t), 9);
        //@ assert v_base[..9] |-> ?pref &*& (v_base + 9)[..v.len() - 9] |-> ?suf;
        //@ net_acc_init::<T>(ord, pref);
        swap_if_less(v_base, 0, 3, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 0, 3);
        swap_if_less(v_base, 1, 7, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 1, 7);
        swap_if_less(v_base, 2, 5, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 2, 5);
        swap_if_less(v_base, 4, 8, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 4, 8);
        swap_if_less(v_base, 0, 7, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 0, 7);
        swap_if_less(v_base, 2, 4, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 2, 4);
        swap_if_less(v_base, 3, 8, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 3, 8);
        swap_if_less(v_base, 5, 6, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 5, 6);
        swap_if_less(v_base, 0, 2, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 0, 2);
        swap_if_less(v_base, 1, 3, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 1, 3);
        swap_if_less(v_base, 4, 5, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 4, 5);
        swap_if_less(v_base, 7, 8, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 7, 8);
        swap_if_less(v_base, 1, 4, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 1, 4);
        swap_if_less(v_base, 3, 6, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 3, 6);
        swap_if_less(v_base, 5, 7, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 5, 7);
        swap_if_less(v_base, 0, 1, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 0, 1);
        swap_if_less(v_base, 2, 4, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 2, 4);
        swap_if_less(v_base, 3, 5, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 3, 5);
        swap_if_less(v_base, 6, 8, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 6, 8);
        swap_if_less(v_base, 2, 3, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 2, 3);
        swap_if_less(v_base, 4, 5, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 4, 5);
        swap_if_less(v_base, 6, 7, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 6, 7);
        swap_if_less(v_base, 1, 2, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 1, 2);
        swap_if_less(v_base, 3, 4, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 3, 4);
        swap_if_less(v_base, 5, 6, is_less);
        //@ net_acc_step::<T>(v_base, 9, ord, 5, 6);
        //@ assert v_base[..9] |-> ?res_pref;
        //@ net9_finish::<T, F>(t, is_less, ord, pref, res_pref);
        //@ array_join_n::<T>(v_base, 9, v.len() - 9);
        //@ foreach_append(res_pref, suf);
        /*@
        match ord {
            none => {}
            some(lt) => {
                take_append(9, res_pref, suf);
                drop_append(9, res_pref, suf);
                is_perm_refl(suf);
                is_perm_append(res_pref, pref, suf, suf);
                append_take_drop_n(vs, 9);
            }
        }
        @*/
    }
}

/// Sorts the first 13 elements of `v` with a fast fixed function.
///
/// Should `is_less` generate substantial amounts of code the compiler can choose to not inline
/// `swap_if_less`. If the code of a sort impl changes so as to call this function in multiple
/// places, `#[inline(never)]` is recommended to keep binary-size in check. The current design of
/// `small_sort_network` makes sure to only call this once.
fn sort13_optimal<T, F>(v: &mut [T], is_less: &mut F)
where
    F: FnMut(&T, &T) -> bool,
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<T>(t)) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    length(vs1) == v.len() &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, take(13, vs1)) == true &*&
            is_perm(vs1, vs) == true &*&
            drop(13, vs1) == drop(13, vs)
    };
@*/
/*@
safety_proof {
    close comparator::<T, F>(_t, is_less, none, 0 as *_);
    call();
    open comparator::<T, F>(_t, is_less, none, 0 as *_);
}
@*/
{
    if v.len() < 13 {
        intrinsics::abort_immediate();
    }

    let v_base = slice_as_mut_ptr__VeriFast_wrapper(v);

    // Optimal sorting network see:
    // https://bertdobbelaere.github.io/sorting_networks.html.

    // SAFETY: We checked the len.
    unsafe {
        //@ array_split::<T>(v_base, 13);
        //@ foreach_split(vs, own::<T>(t), 13);
        //@ assert v_base[..13] |-> ?pref &*& (v_base + 13)[..v.len() - 13] |-> ?suf;
        //@ net_acc_init::<T>(ord, pref);
        swap_if_less(v_base, 0, 12, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 0, 12);
        swap_if_less(v_base, 1, 10, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 1, 10);
        swap_if_less(v_base, 2, 9, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 2, 9);
        swap_if_less(v_base, 3, 7, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 3, 7);
        swap_if_less(v_base, 5, 11, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 5, 11);
        swap_if_less(v_base, 6, 8, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 6, 8);
        swap_if_less(v_base, 1, 6, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 1, 6);
        swap_if_less(v_base, 2, 3, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 2, 3);
        swap_if_less(v_base, 4, 11, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 4, 11);
        swap_if_less(v_base, 7, 9, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 7, 9);
        swap_if_less(v_base, 8, 10, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 8, 10);
        swap_if_less(v_base, 0, 4, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 0, 4);
        swap_if_less(v_base, 1, 2, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 1, 2);
        swap_if_less(v_base, 3, 6, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 3, 6);
        swap_if_less(v_base, 7, 8, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 7, 8);
        swap_if_less(v_base, 9, 10, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 9, 10);
        swap_if_less(v_base, 11, 12, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 11, 12);
        swap_if_less(v_base, 4, 6, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 4, 6);
        swap_if_less(v_base, 5, 9, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 5, 9);
        swap_if_less(v_base, 8, 11, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 8, 11);
        swap_if_less(v_base, 10, 12, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 10, 12);
        swap_if_less(v_base, 0, 5, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 0, 5);
        swap_if_less(v_base, 3, 8, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 3, 8);
        swap_if_less(v_base, 4, 7, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 4, 7);
        swap_if_less(v_base, 6, 11, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 6, 11);
        swap_if_less(v_base, 9, 10, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 9, 10);
        swap_if_less(v_base, 0, 1, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 0, 1);
        swap_if_less(v_base, 2, 5, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 2, 5);
        swap_if_less(v_base, 6, 9, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 6, 9);
        swap_if_less(v_base, 7, 8, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 7, 8);
        swap_if_less(v_base, 10, 11, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 10, 11);
        swap_if_less(v_base, 1, 3, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 1, 3);
        swap_if_less(v_base, 2, 4, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 2, 4);
        swap_if_less(v_base, 5, 6, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 5, 6);
        swap_if_less(v_base, 9, 10, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 9, 10);
        swap_if_less(v_base, 1, 2, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 1, 2);
        swap_if_less(v_base, 3, 4, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 3, 4);
        swap_if_less(v_base, 5, 7, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 5, 7);
        swap_if_less(v_base, 6, 8, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 6, 8);
        swap_if_less(v_base, 2, 3, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 2, 3);
        swap_if_less(v_base, 4, 5, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 4, 5);
        swap_if_less(v_base, 6, 7, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 6, 7);
        swap_if_less(v_base, 8, 9, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 8, 9);
        swap_if_less(v_base, 3, 4, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 3, 4);
        swap_if_less(v_base, 5, 6, is_less);
        //@ net_acc_step::<T>(v_base, 13, ord, 5, 6);
        //@ assert v_base[..13] |-> ?res_pref;
        //@ net13_finish::<T, F>(t, is_less, ord, pref, res_pref);
        //@ array_join_n::<T>(v_base, 13, v.len() - 13);
        //@ foreach_append(res_pref, suf);
        /*@
        match ord {
            none => {}
            some(lt) => {
                take_append(13, res_pref, suf);
                drop_append(13, res_pref, suf);
                is_perm_refl(suf);
                is_perm_append(res_pref, pref, suf, suf);
                append_take_drop_n(vs, 13);
            }
        }
        @*/
    }
}

/*@
pred insert_tail_tmp_state<T>(
    t: thread_id_t,
    ord: option<fix(T, T, bool)>,
    tmp_addr: *mut T,
    p_tmp0: *const T,
    k_tmp: lifetime_t,
    tmp_val: T
) =
    ref_origin(p_tmp0) == ref_origin(tmp_addr) &*&
    match ord {
        none =>
            [_](<T>.share(k_tmp, t, tmp_addr)) &*&
            [_](<T>.share(k_tmp, t, p_tmp0)) &*&
            [_]frac_borrow(k_tmp, ref_initialized_(p_tmp0)) &*&
            borrow_end_token(k_tmp, <T>.full_borrow_content(t, tmp_addr)) &*&
            lifetime_token(k_tmp),
        some(lt) =>
            ref_readonly_end_token(p_tmp0, tmp_addr, 1/2) &*&
            [1/2](*(p_tmp0 as *mut T) |-> tmp_val) &*&
            [1/2](*tmp_addr |-> tmp_val) &*&
            ref_initialized::<T>(p_tmp0) &*&
            <T>.own(t, tmp_val)
    };

pred insert_tail_cmp_ids(k_sift: lifetime_t, fr_tmp: real, fr_sift: real) = true;

pred insert_tail_break_info<T>(k_idx: usize, ord: option<fix(T, T, bool)>, pref: list<T>, tmp_val: T) =
    0 <= k_idx &*& k_idx < length(pref) &*&
    match ord {
        none => true,
        some(lt) =>
            lt(tmp_val, nth(k_idx, pref)) == true &*&
            (std::mem::size_of::<T>() == 0 || k_idx == 0 || !lt(tmp_val, nth(k_idx - 1, pref)))
    };

lem insert_tail_cmp_begin<T>(
    t: thread_id_t,
    ord: option<fix(T, T, bool)>,
    tmp_addr: *mut T,
    p_tmp0: *const T,
    k_tmp: lifetime_t,
    tmp_val: T,
    sift_p: *mut T,
    r_tmp: *T,
    r_sift: *T
)
    nonghost_callers_only
    req
        insert_tail_tmp_state::<T>(t, ord, tmp_addr, p_tmp0, k_tmp, tmp_val) &*&
        *sift_p |-> ?vsift &*& <T>.own(t, vsift) &*&
        ref_init_perm::<T>(r_tmp, tmp_addr) &*&
        ref_init_perm::<T>(r_sift, sift_p);
    ens
        match ord {
            none =>
                insert_tail_cmp_ids(?k_sift, ?fr_tmp, ?fr_sift) &*&
                ref_origin(p_tmp0) == ref_origin(tmp_addr) &*&
                [_](<T>.share(k_tmp, t, tmp_addr)) &*&
                [_](<T>.share(k_tmp, t, p_tmp0)) &*&
                [_]frac_borrow(k_tmp, ref_initialized_(p_tmp0)) &*&
                borrow_end_token(k_tmp, <T>.full_borrow_content(t, tmp_addr)) &*&
                borrow_end_token(k_sift, <T>.full_borrow_content(t, sift_p)) &*&
                close_frac_borrow_token(fr_tmp, ref_initialized_(r_tmp), 1/2, k_tmp) &*&
                close_frac_borrow_token(fr_sift, ref_initialized_(r_sift), 1/2, k_sift) &*&
                [1/2]lifetime_token(lifetime_intersection(k_tmp, k_sift)) &*&
                [_](<T>.share(lifetime_intersection(k_tmp, k_sift), t, r_tmp)) &*&
                [_](<T>.share(lifetime_intersection(k_tmp, k_sift), t, r_sift)) &*&
                [fr_tmp]ref_initialized::<T>(r_tmp) &*&
                [fr_sift]ref_initialized::<T>(r_sift),
            some(lt) =>
                exists::<bool>(false) &*&
                ref_origin(p_tmp0) == ref_origin(tmp_addr) &*&
                ref_readonly_end_token(p_tmp0, tmp_addr, 1/2) &*&
                [1/2](*(p_tmp0 as *mut T) |-> tmp_val) &*&
                ref_initialized::<T>(p_tmp0) &*&
                <T>.own(t, tmp_val) &*&
                ref_readonly_end_token(r_tmp, tmp_addr, 1/4) &*&
                [1/4](*tmp_addr |-> tmp_val) &*&
                [1/4](*r_tmp |-> tmp_val) &*&
                ref_initialized::<T>(r_tmp) &*&
                ref_readonly_end_token(r_sift, sift_p, 1/2) &*&
                [1/2](*sift_p |-> vsift) &*&
                [1/2](*r_sift |-> vsift) &*&
                ref_initialized::<T>(r_sift) &*&
                <T>.own(t, vsift)
        };
{
    open insert_tail_tmp_state::<T>(t, ord, tmp_addr, p_tmp0, k_tmp, tmp_val);
    match ord {
        none => {
            let k_sift = begin_lifetime();
            produce_type_interp::<T>();
            close_full_borrow_content::<T>(t, sift_p);
            borrow(k_sift, <T>.full_borrow_content(t, sift_p));
            share_full_borrow::<T>(k_sift, t, sift_p);
            init_ref_share::<T>(k_tmp, t, r_tmp);
            init_ref_share::<T>(k_sift, t, r_sift);
            let k_inter = lifetime_intersection(k_tmp, k_sift);
            share_mono::<T>(k_tmp, k_inter, t, r_tmp);
            lifetime_intersection_symm(k_tmp, k_sift);
            share_mono::<T>(k_sift, k_inter, t, r_sift);
            leak type_interp::<T>();
            merge_fractions lifetime_token(k_tmp);
            merge_fractions lifetime_token(k_sift);
            open_frac_borrow(k_tmp, ref_initialized_(r_tmp), 1/2);
            open [?fr_tmp]ref_initialized_::<T>(r_tmp)();
            open_frac_borrow(k_sift, ref_initialized_(r_sift), 1/2);
            open [?fr_sift]ref_initialized_::<T>(r_sift)();
            close_lifetime_intersection_token(1/2, k_tmp, k_sift);
            close insert_tail_cmp_ids(k_sift, fr_tmp, fr_sift);
        }
        some(lt) => {
            init_ref_readonly(r_tmp, 1/2);
            init_ref_readonly(r_sift, 1/2);
            close exists::<bool>(false);
        }
    }
}

lem insert_tail_cmp_end<T>(
    t: thread_id_t,
    ord: option<fix(T, T, bool)>,
    tmp_addr: *mut T,
    p_tmp0: *const T,
    k_tmp: lifetime_t,
    tmp_val: T,
    sift_p: *mut T,
    vsift: T,
    r_tmp: *T,
    r_sift: *T
)
    nonghost_callers_only
    req
        match ord {
            none =>
                insert_tail_cmp_ids(?k_sift, ?fr_tmp, ?fr_sift) &*&
                ref_origin(p_tmp0) == ref_origin(tmp_addr) &*&
                [_](<T>.share(k_tmp, t, tmp_addr)) &*&
                [_](<T>.share(k_tmp, t, p_tmp0)) &*&
                [_]frac_borrow(k_tmp, ref_initialized_(p_tmp0)) &*&
                borrow_end_token(k_tmp, <T>.full_borrow_content(t, tmp_addr)) &*&
                borrow_end_token(k_sift, <T>.full_borrow_content(t, sift_p)) &*&
                close_frac_borrow_token(fr_tmp, ref_initialized_(r_tmp), 1/2, k_tmp) &*&
                close_frac_borrow_token(fr_sift, ref_initialized_(r_sift), 1/2, k_sift) &*&
                [1/2]lifetime_token(lifetime_intersection(k_tmp, k_sift)) &*&
                [fr_tmp]ref_initialized::<T>(r_tmp) &*&
                [fr_sift]ref_initialized::<T>(r_sift),
            some(lt) =>
                ref_origin(p_tmp0) == ref_origin(tmp_addr) &*&
                ref_readonly_end_token(p_tmp0, tmp_addr, 1/2) &*&
                [1/2](*(p_tmp0 as *mut T) |-> tmp_val) &*&
                ref_initialized::<T>(p_tmp0) &*&
                <T>.own(t, tmp_val) &*&
                ref_readonly_end_token(r_tmp, tmp_addr, 1/4) &*&
                [1/4](*tmp_addr |-> tmp_val) &*&
                [1/4](*r_tmp |-> tmp_val) &*&
                ref_initialized::<T>(r_tmp) &*&
                ref_readonly_end_token(r_sift, sift_p, 1/2) &*&
                [1/2](*sift_p |-> vsift) &*&
                [1/2](*r_sift |-> vsift) &*&
                ref_initialized::<T>(r_sift) &*&
                <T>.own(t, vsift)
        };
    ens
        insert_tail_tmp_state::<T>(t, ord, tmp_addr, p_tmp0, k_tmp, tmp_val) &*&
        match ord {
            none => *sift_p |-> ?vsift1 &*& <T>.own(t, vsift1),
            some(lt) => *sift_p |-> vsift &*& <T>.own(t, vsift)
        };
{
    match ord {
        none => {
            open insert_tail_cmp_ids(?k_sift, ?fr_tmp, ?fr_sift);
            open_lifetime_intersection_token(1/2, k_tmp, k_sift);
            close [fr_tmp]ref_initialized_::<T>(r_tmp)();
            close_frac_borrow(fr_tmp, ref_initialized_(r_tmp));
            merge_fractions lifetime_token(k_tmp);
            close [fr_sift]ref_initialized_::<T>(r_sift)();
            close_frac_borrow(fr_sift, ref_initialized_(r_sift));
            merge_fractions lifetime_token(k_sift);
            end_lifetime(k_sift);
            borrow_end(k_sift, <T>.full_borrow_content(t, sift_p));
            open_full_borrow_content::<T>(t, sift_p);
        }
        some(lt) => {
            end_ref_readonly(r_tmp);
            end_ref_readonly(r_sift);
        }
    }
    close insert_tail_tmp_state::<T>(t, ord, tmp_addr, p_tmp0, k_tmp, tmp_val);
}
@*/

/// Sorts range [begin, tail] assuming [begin, tail) is already sorted.
///
/// # Safety
/// begin < tail and p must be valid and initialized for all begin <= p <= tail.
unsafe fn insert_tail<T, F: FnMut(&T, &T) -> bool>(begin: *mut T, tail: *mut T, is_less: &mut F)
/*@
req
    thread_token(?t) &*&
    begin[..?m] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    2 <= m &*&
    tail == begin + (m - 1) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w) &*&
    match ord {
        none => true,
        some(lt) => sorted_by(lt, take(m - 1, vs)) == true
    };
@*/
/*@
ens
    thread_token(t) &*&
    begin[..m] |-> ?vs1 &*& foreach(vs1, own::<T>(t)) &*&
    length(vs1) == m &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            is_perm(vs1, vs) == true &*&
            sorted_by(lt, vs1) == true
    };
@*/
{
    // SAFETY: see individual comments.
    unsafe {
        //@ match ord { none => {} some(lt) => {} }
        //@ array_ptr_limits::<T>(begin, m, m - 2);
        //@ array_ptr_limits::<T>(begin, m, m - 1);
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        // SAFETY: in-bounds as tail > begin.
        let mut sift = tail.sub(1);
        //@ let r0_a = precreate_ref(begin + (m - 1));
        //@ let r0_b = precreate_ref(begin + (m - 2));
        //@ array_cmp_begin::<T>(t, ord, begin, m - 1, m - 2, r0_a, r0_b);
        if !call_is_less__VeriFast_wrapper(is_less, &*tail, &*sift) {
            //@ array_cmp_end::<T>(t, ord, begin, m - 1, m - 2, r0_a, r0_b);
            /*@
            match ord {
                none => {}
                some(lt) => {
                    take_plus_one(m - 1, vs);
                    assert append(take(m - 1, vs), cons(nth(m - 1, vs), nil)) == vs;
                    nth_take(m - 2, m - 1, vs);
                    sorted_by_snoc(lt, take(m - 1, vs), nth(m - 1, vs));
                    is_perm_refl(vs);
                }
            }
            @*/
            return;
        }
        //@ array_cmp_end::<T>(t, ord, begin, m - 1, m - 2, r0_a, r0_b);
        //@ assert begin[..m] |-> ?vs0;
        //@ let pref = take(m - 1, vs0);
        //@ array_extract_one::<T>(begin, m - 1);
        //@ open array(begin + m, 0, _);
        //@ open foreach(nil, own::<T>(t));
        //@ open own::<T>(t)(nth(m - 1, vs0));
        //@ let tmp_val = nth(m - 1, vs0);

        // SAFETY: after this read tail is never read from again, as we only ever
        // read from sift, sift < tail and we only ever decrease sift. Thus this is
        // effectively a move, not a copy. Should a panic occur, or we have found
        // the correct insertion position, gap_guard ensures the element is moved
        // back into the array.
        let mut tmp = ManuallyDrop::new(tail.read());
        //@ open points_to::<T>(begin + (m - 1), _);
        //@ let k_tmp = begin_lifetime();
        //@ let p_tmp0 = precreate_ref(&tmp);
        /*@
        match ord {
            none => {
                produce_type_interp::<T>();
                close_full_borrow_content::<T>(t, &tmp);
                borrow(k_tmp, <T>.full_borrow_content(t, &tmp));
                share_full_borrow::<T>(k_tmp, t, &tmp);
                init_ref_share::<T>(k_tmp, t, p_tmp0);
                leak type_interp::<T>();
                merge_fractions lifetime_token(k_tmp);
                open_frac_borrow(k_tmp, ref_initialized_(p_tmp0), 1/2);
                open [?fr0]ref_initialized_::<T>(p_tmp0)();
            }
            some(lt) => {
                init_ref_readonly(p_tmp0, 1/2);
            }
        }
        @*/
        let mut gap_guard = CopyOnDrop { src: &*tmp, dst: tail, len: 1 };
        /*@
        match ord {
            none => {
                assert [?fr0]ref_initialized::<T>(p_tmp0) &*& close_frac_borrow_token(fr0, ref_initialized_(p_tmp0), _, k_tmp);
                close [fr0]ref_initialized_::<T>(p_tmp0)();
                close_frac_borrow(fr0, ref_initialized_(p_tmp0));
                merge_fractions lifetime_token(k_tmp);
            }
            some(lt) => {
                end_lifetime(k_tmp);
            }
        }
        @*/
        //@ close insert_tail_tmp_state::<T>(t, ord, &tmp, p_tmp0, k_tmp, tmp_val);
        //@ close array(begin + m, 0, nil);
        //@ close foreach(nil, own::<T>(t));
        //@ close exists::<usize>(m - 2);
        //@ assert drop(m - 1, pref) == nil;
        //@ if ord != none { nth_take(m - 2, m - 1, vs0); }

        loop {
            /*@
            inv
                exists::<usize>(?k_idx) &*&
                0 <= k_idx &*& k_idx <= m - 2 &*&
                sift == begin + k_idx &*&
                gap_guard |-> ?gg &*&
                gg.src == p_tmp0 &*&
                gg.dst == begin + (k_idx + 1) &*&
                gg.len == 1 &*&
                thread_token(t) &*&
                comparator::<T, F>(t, is_less, ord, swo_w) &*&
                insert_tail_tmp_state::<T>(t, ord, &tmp, p_tmp0, k_tmp, tmp_val) &*&
                begin[..k_idx + 1] |-> ?left_elems &*& foreach(left_elems, own::<T>(t)) &*&
                points_to_::<T>(begin + (k_idx + 1), _) &*&
                (begin + k_idx + 2)[..m - k_idx - 2] |-> ?right_elems &*& foreach(right_elems, own::<T>(t)) &*&
                match ord {
                    none => true,
                    some(lt) =>
                        left_elems == take(k_idx + 1, pref) &*&
                        right_elems == drop(k_idx + 1, pref) &*&
                        lt(tmp_val, nth(k_idx, pref)) == true
                };
            @*/
            //@ array_extract_one::<T>(begin, k_idx);
            //@ open array(begin + k_idx + 1, 0, _);
            //@ open foreach(nil, own::<T>(t));
            //@ points_to_limits(begin + k_idx);
            //@ points_to__limits(begin + k_idx + 1);
            //@ close array(begin + k_idx + 1, 0, nil);
            //@ close array(begin + k_idx, 1, cons(nth(k_idx, left_elems), nil));
            //@ close array_(begin + k_idx + 2, 0, nil);
            //@ close array_(begin + k_idx + 1, 1, _);
            // SAFETY: we move sift into the gap (which is valid), and point the
            // gap guard destination at sift, ensuring that if a panic occurs the
            // gap is once again filled.
            ptr::copy_nonoverlapping(sift, gap_guard.dst, 1);
            //@ open array(begin + k_idx, 1, _);
            //@ open array(begin + k_idx + 1, 0, _);
            //@ open points_to::<T>(begin + k_idx, _);
            //@ open array(begin + k_idx + 1, 1, _);
            //@ open array(begin + k_idx + 2, 0, _);
            //@ close array(begin + k_idx + 1, m - k_idx - 1, cons(nth(k_idx, left_elems), right_elems));
            //@ close foreach(cons(nth(k_idx, left_elems), right_elems), own::<T>(t));
            /*@
            match ord {
                none => {}
                some(lt) => {
                    take_take(k_idx, k_idx + 1, pref);
                    nth_take(k_idx, k_idx + 1, pref);
                    drop_cons_nth(k_idx, pref);
                }
            }
            @*/
            gap_guard.dst = sift;

            if sift == begin {
                /*@
                {
                    if std::mem::size_of::<T>() > 0 {
                        if k_idx != 0 {
                            mul_mono_l(1, k_idx, std::mem::size_of::<T>());
                            assert false;
                        }
                    }
                    close insert_tail_break_info::<T>(k_idx, ord, pref, tmp_val);
                }
                @*/
                break;
            }

            //@ assert k_idx >= 1;
            //@ array_ptr_limits::<T>(begin, k_idx, k_idx - 1);
            // SAFETY: we checked that sift != begin, thus this is in-bounds.
            sift = sift.sub(1);
            //@ array_extract_one::<T>(begin, k_idx - 1);
            //@ open array(begin + k_idx, 0, _);
            //@ open foreach(nil, own::<T>(t));
            //@ assert *(begin + k_idx - 1) |-> ?v_prev;
            //@ open own::<T>(t)(v_prev);
            //@ let r_tmp = precreate_ref(&tmp);
            //@ let r_sift = precreate_ref(begin + k_idx - 1);
            //@ insert_tail_cmp_begin::<T>(t, ord, &tmp, p_tmp0, k_tmp, tmp_val, begin + k_idx - 1, r_tmp, r_sift);
            if !call_is_less__VeriFast_wrapper(is_less, &tmp, &*sift) {
                //@ insert_tail_cmp_end::<T>(t, ord, &tmp, p_tmp0, k_tmp, tmp_val, begin + k_idx - 1, v_prev, r_tmp, r_sift);
                //@ assert *(begin + k_idx - 1) |-> ?v_prev1;
                //@ close own::<T>(t)(v_prev1);
                //@ close array(begin + k_idx, 0, nil);
                //@ close foreach(nil, own::<T>(t));
                //@ array_put_one::<T>(begin, k_idx, k_idx - 1, take(k_idx, left_elems), v_prev1, own::<T>(t));
                /*@
                match ord {
                    none => {}
                    some(lt) => {
                        nth_take(k_idx - 1, k_idx, pref);
                        update_list_id(k_idx - 1, take(k_idx, pref));
                    }
                }
                @*/
                //@ close insert_tail_break_info::<T>(k_idx, ord, pref, tmp_val);
                break;
            }
            //@ insert_tail_cmp_end::<T>(t, ord, &tmp, p_tmp0, k_tmp, tmp_val, begin + k_idx - 1, v_prev, r_tmp, r_sift);
            //@ assert *(begin + k_idx - 1) |-> ?v_prev1;
            //@ close own::<T>(t)(v_prev1);
            //@ close array(begin + k_idx, 0, nil);
            //@ close foreach(nil, own::<T>(t));
            //@ array_put_one::<T>(begin, k_idx, k_idx - 1, take(k_idx, left_elems), v_prev1, own::<T>(t));
            /*@
            match ord {
                none => {}
                some(lt) => {
                    nth_take(k_idx - 1, k_idx, pref);
                    update_list_id(k_idx - 1, take(k_idx, pref));
                }
            }
            @*/
            //@ close exists::<usize>(k_idx - 1);
        }
        //@ open insert_tail_break_info::<T>(k_idx, ord, pref, tmp_val);
        /*@
        {
            open insert_tail_tmp_state::<T>(t, ord, &tmp, p_tmp0, k_tmp, tmp_val);
            match ord {
                none => {
                    end_lifetime(k_tmp);
                    borrow_end(k_tmp, <T>.full_borrow_content(t, &tmp));
                    open_full_borrow_content::<T>(t, &tmp);
                    close exists::<*const T>(&tmp);
                }
                some(lt) => {
                    close exists::<*const T>(p_tmp0);
                }
            }
        }
        @*/
        copy_from_shared_origin__VeriFast_wrapper(gap_guard.src, gap_guard.dst, gap_guard.len);
        /*@
        match ord {
            none => {}
            some(lt) => {
                end_ref_readonly(p_tmp0);
            }
        }
        @*/
        forget_copy_on_drop__VeriFast_wrapper(gap_guard);
        //@ assert *(begin + k_idx) |-> ?final_tmp;
        //@ close own::<T>(t)(final_tmp);
        //@ assert begin[..k_idx] |-> ?final_left &*& (begin + k_idx + 1)[..m - k_idx - 1] |-> ?final_right;
        //@ close array(begin + k_idx, m - k_idx, cons(final_tmp, final_right));
        //@ close foreach(cons(final_tmp, final_right), own::<T>(t));
        //@ array_join_n::<T>(begin, k_idx, m - k_idx);
        //@ foreach_append(final_left, cons(final_tmp, final_right));
        /*@
        match ord {
            none => {}
            some(lt) => {
                take_plus_one(m - 1, vs);
                assert vs == append(pref, cons(tmp_val, nil));
                is_perm_insert_last(pref, k_idx, tmp_val);
                if std::mem::size_of::<T>() > 0 {
                    open comparator::<T, F>(t, is_less, ord, swo_w);
                    swo_asymm(lt, tmp_val, nth(k_idx, pref));
                    sorted_by_insert(lt, pref, k_idx, tmp_val);
                    close comparator::<T, F>(t, is_less, ord, swo_w);
                } else {
                    open comparator::<T, F>(t, is_less, ord, swo_w);
                    zst_array_sorted::<T>(begin, m, lt);
                    close comparator::<T, F>(t, is_less, ord, swo_w);
                }
            }
        }
        @*/
    }
}

/// Sort `v` assuming `v[..offset]` is already sorted.
// === CALLEE_SPEC_BEGIN: insertion_sort_shift_left ===
pub fn insertion_sort_shift_left<T, F: FnMut(&T, &T) -> bool>(
    v: &mut [T],
    offset: usize,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<T>(t)) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w) &*&
    match ord {
        none => true,
        some(lt) => offset == 0 || offset > v.len() || sorted_by(lt, take(offset, vs)) == true
    };
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *T)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<T>(t)) &*&
    length(vs1) == v.len() &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, vs1) == true &*&
            is_perm(vs1, vs) == true
    };
@*/
/*@
safety_proof {
    close comparator::<T, F>(_t, is_less, none, 0 as *_);
    call();
    open comparator::<T, F>(_t, is_less, none, 0 as *_);
}
@*/
// === CALLEE_SPEC_END: insertion_sort_shift_left ===
{
    let len = v.len();
    if offset == 0 || offset > len {
        intrinsics::abort_immediate();
    }

    // SAFETY: see individual comments.
    unsafe {
        // We write this basic loop directly using pointers, as when we use a
        // for loop LLVM likes to unroll this loop which we do not want.
        // SAFETY: v_end is the one-past-end pointer, and we checked that
        // offset <= len, thus tail is also in-bounds.
        let v_base = slice_as_mut_ptr__VeriFast_wrapper(v);
        //@ array_ptr_limits::<T>(v_base, len, len);
        //@ array_ptr_limits::<T>(v_base, len, offset);
        let v_end = v_base.add(len);
        let mut tail = v_base.add(offset);
        //@ match ord { none => {} some(lt) => { is_perm_refl(vs); } }
        //@ close exists::<usize>(offset);
        loop {
            /*@
            inv
                exists::<usize>(?i) &*&
                offset <= i &*& i <= len &*&
                tail == v_base + i &*&
                thread_token(t) &*&
                v_base[..len] |-> ?cur &*& foreach(cur, own::<T>(t)) &*&
                comparator::<T, F>(t, is_less, ord, swo_w) &*&
                match ord {
                    none => true,
                    some(lt) =>
                        sorted_by(lt, take(i, cur)) == true &*&
                        is_perm(cur, vs) == true
                };
            @*/
            if tail != v_end {
                //@ assert i < len;
                //@ array_split::<T>(v_base, i + 1);
                //@ foreach_split(cur, own::<T>(t), i + 1);
                //@ match ord { none => {} some(lt) => { take_take(i, i + 1, cur); } }
                // SAFETY: v_base and tail are both valid pointers to elements, and
                // v_base < tail since we checked offset != 0.
                insert_tail(v_base, tail, is_less);
                //@ assert v_base[..i + 1] |-> ?pref1 &*& (v_base + (i + 1))[..len - (i + 1)] |-> ?suf;
                //@ array_join_n::<T>(v_base, i + 1, len - (i + 1));
                //@ foreach_append(pref1, suf);
                /*@
                match ord {
                    none => {}
                    some(lt) => {
                        take_append(i + 1, pref1, suf);
                        is_perm_refl(suf);
                        is_perm_append(pref1, take(i + 1, cur), suf, suf);
                        append_take_drop_n(cur, i + 1);
                        is_perm_trans(append(pref1, suf), cur, vs);
                    }
                }
                @*/

                //@ array_ptr_limits::<T>(v_base, len, i + 1);
                // SAFETY: we checked that tail is not yet the one-past-end pointer.
                tail = tail.add(1);
                //@ close exists::<usize>(i + 1);
            } else {
                break;
            }
        }
        //@ open exists::<usize>(?i_end);
        /*@
        match ord {
            none => {}
            some(lt) => {
                assert v_base[..len] |-> ?final_vs;
                std::alloc::is_valid_layout_size_of_align_of::<T>();
                if std::mem::size_of::<T>() > 0 {
                    if i_end != len {
                        mul_mono_l(1, len - i_end, std::mem::size_of::<T>());
                        assert false;
                    }
                    take_length(final_vs);
                } else {
                    open comparator::<T, F>(t, is_less, ord, swo_w);
                    zst_array_sorted::<T>(v_base, len, lt);
                    close comparator::<T, F>(t, is_less, ord, swo_w);
                }
            }
        }
        @*/
    }
}

/// SAFETY: The caller MUST guarantee that `v_base` is valid for 4 reads and
/// `dst` is valid for 4 writes. The result will be stored in `dst[0..4]`.
pub unsafe fn sort4_stable<T, F: FnMut(&T, &T) -> bool>(
    v_base: *const T,
    dst: *mut T,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (v_base as *mut T)[..4] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    dst[..4] |-> _ &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w);
@*/
/*@
ens
    thread_token(t) &*&
    (v_base as *mut T)[..4] |-> ?vs_after &*&
    dst[..4] |-> ?res &*& foreach(res, own::<T>(t)) &*&
    length(res) == 4 &*&
    is_perm(res, vs_after) == true &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            vs_after == vs &*&
            sorted_by(lt, res) == true &*&
            is_perm(res, vs) == true
    };
@*/
{
    // By limiting select to picking pointers, we are guaranteed good cmov code-gen
    // regardless of type T's size. Further this only does 5 instead of 6
    // comparisons compared to a stable transposition 4 element sorting-network,
    // and always copies each element exactly once.

    // SAFETY: all pointers have offset at most 3 from v_base and dst, and are
    // thus in-bounds by the precondition.
    unsafe {
        //@ match ord { none => {} some(lt) => {} }
        //@ array_ptr_limits::<T>(v_base, 4, 1);
        //@ array_ptr_limits::<T>(v_base, 4, 2);
        //@ array_ptr_limits::<T>(v_base, 4, 3);
        //@ array__ptr_limits::<T>(dst, 4, 1);
        //@ array__ptr_limits::<T>(dst, 4, 2);
        //@ array__ptr_limits::<T>(dst, 4, 3);

        // Stably create two pairs a <= b and c <= d.
        //@ let r1_a = precreate_ref(v_base + 1);
        //@ let r1_b = precreate_ref(v_base);
        //@ array_cmp_begin::<T>(t, ord, v_base, 1, 0, r1_a, r1_b);
        let c1 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(1), &*v_base);
        //@ array_cmp_end::<T>(t, ord, v_base, 1, 0, r1_a, r1_b);

        //@ let r2_a = precreate_ref(v_base + 3);
        //@ let r2_b = precreate_ref(v_base + 2);
        //@ array_cmp_begin::<T>(t, ord, v_base, 3, 2, r2_a, r2_b);
        let c2 = call_is_less__VeriFast_wrapper(is_less, &*v_base.add(3), &*v_base.add(2));
        //@ array_cmp_end::<T>(t, ord, v_base, 3, 2, r2_a, r2_b);

        //@ let ia = if c1 { 1 } else { 0 };
        //@ let ib = if c1 { 0 } else { 1 };
        //@ let ic = 2 + (if c2 { 1 } else { 0 });
        //@ let id = 2 + (if c2 { 0 } else { 1 });
        let a = v_base.add(c1 as usize);
        let b = v_base.add(!c1 as usize);
        let c = v_base.add(2 + c2 as usize);
        let d = v_base.add(2 + (!c2 as usize));

        // Compare (a, c) and (b, d) to identify max/min. We're left with two
        // unknown elements, but because we are a stable sort we must know which
        // one is leftmost and which one is rightmost.
        // c3, c4 | min max unknown_left unknown_right
        //  0,  0 |  a   d    b         c
        //  0,  1 |  a   b    c         d
        //  1,  0 |  c   d    a         b
        //  1,  1 |  c   b    a         d
        //@ let r3_a = precreate_ref(v_base + ic);
        //@ let r3_b = precreate_ref(v_base + ia);
        //@ array_cmp_begin::<T>(t, ord, v_base, ic, ia, r3_a, r3_b);
        let c3 = call_is_less__VeriFast_wrapper(is_less, &*c, &*a);
        //@ array_cmp_end::<T>(t, ord, v_base, ic, ia, r3_a, r3_b);

        //@ let r4_a = precreate_ref(v_base + id);
        //@ let r4_b = precreate_ref(v_base + ib);
        //@ array_cmp_begin::<T>(t, ord, v_base, id, ib, r4_a, r4_b);
        let c4 = call_is_less__VeriFast_wrapper(is_less, &*d, &*b);
        //@ array_cmp_end::<T>(t, ord, v_base, id, ib, r4_a, r4_b);

        let min = select_unpredictable_ptr_const__VeriFast_wrapper(c3, c, a);
        let max = select_unpredictable_ptr_const__VeriFast_wrapper(c4, b, d);
        let unknown_left = select_unpredictable_ptr_const__VeriFast_wrapper(
            c3,
            a,
            select_unpredictable_ptr_const__VeriFast_wrapper(c4, c, b),
        );
        let unknown_right = select_unpredictable_ptr_const__VeriFast_wrapper(
            c4,
            d,
            select_unpredictable_ptr_const__VeriFast_wrapper(c3, b, c),
        );
        //@ assert ptr_eq_if::<T>(unknown_left, c3, a, ?p_ul_inner) &*& ptr_eq_if::<T>(unknown_right, c4, d, ?p_ur_inner);
        //@ resolve_sort4_step2::<T>(v_base, ia, ib, ic, id, c3, c4, min, max, p_ul_inner, unknown_left, p_ur_inner, unknown_right);
        //@ assert sort4_step2_rel(ia, ib, ic, id, ?imin, ?iul, ?iur, ?imax, c3, c4);

        // Sort the last two unknown elements.
        //@ let r5_a = precreate_ref(v_base + iur);
        //@ let r5_b = precreate_ref(v_base + iul);
        //@ array_cmp_begin::<T>(t, ord, v_base, iur, iul, r5_a, r5_b);
        let c5 = call_is_less__VeriFast_wrapper(is_less, &*unknown_right, &*unknown_left);
        //@ array_cmp_end::<T>(t, ord, v_base, iur, iul, r5_a, r5_b);

        let lo = select_unpredictable_ptr_const__VeriFast_wrapper(c5, unknown_right, unknown_left);
        let hi = select_unpredictable_ptr_const__VeriFast_wrapper(c5, unknown_left, unknown_right);
        //@ resolve_sort4_step3::<T>(v_base, iul, iur, c5, lo, hi);
        //@ assert sort4_step3_rel(iul, iur, ?ilo, ?ihi, c5);

        //@ assert (v_base as *mut T)[..4] |-> ?vs_after;
        //@ open array_::<T>(dst, 4, _);
        //@ open array_::<T>(dst + 1, 3, _);
        //@ open array_::<T>(dst + 2, 2, _);
        //@ open array_::<T>(dst + 3, 1, _);
        //@ open array_::<T>(dst + 4, 0, _);

        //@ array_copy_one_prep::<T>(v_base, 4, imin, dst);
        ptr::copy_nonoverlapping(min, dst, 1);
        //@ array_copy_one_done::<T>(v_base, 4, imin, vs_after, dst, own::<T>(t));

        //@ array_copy_one_prep::<T>(v_base, 4, ilo, dst + 1);
        ptr::copy_nonoverlapping(lo, dst.add(1), 1);
        //@ array_copy_one_done::<T>(v_base, 4, ilo, vs_after, dst + 1, own::<T>(t));

        //@ array_copy_one_prep::<T>(v_base, 4, ihi, dst + 2);
        ptr::copy_nonoverlapping(hi, dst.add(2), 1);
        //@ array_copy_one_done::<T>(v_base, 4, ihi, vs_after, dst + 2, own::<T>(t));

        //@ array_copy_one_prep::<T>(v_base, 4, imax, dst + 3);
        ptr::copy_nonoverlapping(max, dst.add(3), 1);
        //@ array_copy_one_done::<T>(v_base, 4, imax, vs_after, dst + 3, own::<T>(t));

        //@ let res = cons(nth(imin, vs_after), cons(nth(ilo, vs_after), cons(nth(ihi, vs_after), cons(nth(imax, vs_after), nil))));
        //@ close array(dst + 4, 0, nil);
        //@ close array(dst + 3, 1, cons(nth(imax, vs_after), nil));
        //@ close array(dst + 2, 2, cons(nth(ihi, vs_after), cons(nth(imax, vs_after), nil)));
        //@ close array(dst + 1, 3, cons(nth(ilo, vs_after), cons(nth(ihi, vs_after), cons(nth(imax, vs_after), nil))));
        //@ close array(dst, 4, res);
        //@ sort4_perm_helper(vs_after, ia, ib, ic, id, imin, iul, iur, imax, ilo, ihi, c1, c2, c3, c4, c5);
        //@ foreach_perm::<T>(res, vs_after, own::<T>(t));
        /*@
        match ord {
            none => {
                drop_sort4_rels(ia, ib, ic, id, imin, iul, iur, imax, ilo, ihi, c3, c4, c5);
            }
            some(lt) => {
                open comparator::<T, F>(t, is_less, ord, swo_w);
                sort4_sorted_from_rel(lt, vs, ia, ib, ic, id, imin, iul, iur, imax, ilo, ihi, c1, c2, c3, c4, c5);
                close comparator::<T, F>(t, is_less, ord, swo_w);
            }
        }
        @*/
    }
}

/// SAFETY: The caller MUST guarantee that `v_base` is valid for 8 reads and
/// writes, `scratch_base` and `dst` MUST be valid for 8 writes. The result will
/// be stored in `dst[0..8]`.
unsafe fn sort8_stable<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v_base: *mut T,
    dst: *mut T,
    scratch_base: *mut T,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    v_base[..8] |-> ?vs &*& foreach(vs, own::<T>(t)) &*&
    scratch_base[..8] |-> _ &*&
    dst[..8] |-> _ &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w);
@*/
/*@
ens
    thread_token(t) &*&
    v_base[..8] |-> ?vs_after &*&
    scratch_base[..8] |-> ?scr_after &*&
    dst[..8] |-> ?res &*& foreach(res, own::<T>(t)) &*&
    length(res) == 8 &*&
    is_perm(res, vs_after) == true &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            vs_after == vs &*&
            sorted_by(lt, res) == true &*&
            is_perm(res, vs) == true
    };
@*/
{
    // SAFETY: these pointers are all in-bounds by the precondition of our function.
    unsafe {
        //@ array_ptr_limits::<T>(v_base, 8, 4);
        //@ array__ptr_limits::<T>(scratch_base, 8, 4);
        //@ array_split::<T>(v_base, 4);
        //@ foreach_split(vs, own::<T>(t), 4);
        //@ array__split::<T>(scratch_base, 4);
        sort4_stable(v_base, scratch_base, is_less);
        sort4_stable(v_base.add(4), scratch_base.add(4), is_less);
        //@ assert v_base[..4] |-> ?va1 &*& (v_base + 4)[..4] |-> ?va2;
        //@ assert scratch_base[..4] |-> ?s1 &*& (scratch_base + 4)[..4] |-> ?s2;
        //@ array_join_n::<T>(v_base, 4, 4);
        //@ array_join_n::<T>(scratch_base, 4, 4);
        //@ foreach_append(s1, s2);
        //@ is_perm_append(s1, va1, s2, va2);
        //@ match ord { none => {} some(lt) => { append_take_drop_n(vs, 4); take_append(4, s1, s2); drop_append(4, s1, s2); } }
    }

    // SAFETY: scratch_base[0..8] is now initialized, allowing us to merge back
    // into dst.
    unsafe {
        //@ assert v_base[..8] |-> ?vs_after &*& scratch_base[..8] |-> ?scr_all;
        //@ array_valid_slice_ptr::<T>(scratch_base, 8);
        bidirectional_merge(slice::from_raw_parts(scratch_base, 8), dst, is_less);
        //@ assert dst[..8] |-> ?res;
        //@ is_perm_trans(res, scr_all, vs_after);
    }
}

#[inline(always)]
unsafe fn merge_up<T, F: FnMut(&T, &T) -> bool>(
    mut left_src: *const T,
    mut right_src: *const T,
    mut dst: *mut T,
    is_less: &mut F,
) -> (*const T, *const T, *mut T)
/*@
req
    thread_token(?t) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w) &*&
    [_]is_freeze::<T>() &*&
    [?fl](*(left_src as *mut T) |-> ?vl) &*& <T>.own(t, vl) &*&
    [?fr](*(right_src as *mut T) |-> ?vr) &*& <T>.own(t, vr) &*&
    points_to_::<T>(dst, _);
@*/
/*@
ens
    thread_token(t) &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    [fl](*(left_src as *mut T) |-> vl) &*& <T>.own(t, vl) &*&
    [fr](*(right_src as *mut T) |-> vr) &*& <T>.own(t, vr) &*&
    *dst |-> ?vdst &*&
    result.2 == dst + 1 &*&
    merge_up_rel::<T>(ord, left_src, right_src, vl, vr, result.0, result.1, vdst);
@*/
{
    // This is a branchless merge utility function.
    // The equivalent code with a branch would be:
    //
    // if !is_less(&*right_src, &*left_src) {
    //     ptr::copy_nonoverlapping(left_src, dst, 1);
    //     left_src = left_src.add(1);
    // } else {
    //     ptr::copy_nonoverlapping(right_src, dst, 1);
    //     right_src = right_src.add(1);
    // }
    // dst = dst.add(1);

    // SAFETY: The caller must guarantee that `left_src`, `right_src` are valid
    // to read and `dst` is valid to write, while not aliasing.
    unsafe {
        //@ let left_src0 = left_src;
        //@ let right_src0 = right_src;
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ points_to_limits(left_src);
        //@ points_to_limits(right_src);
        //@ points_to__limits(dst);
        //@ let r_r = precreate_ref(right_src);
        //@ let r_l = precreate_ref(left_src);
        //@ init_ref_readonly(r_r, 1/2);
        //@ init_ref_readonly(r_l, 1/2);
        let is_l = !call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);
        //@ end_ref_readonly(r_l);
        //@ end_ref_readonly(r_r);
        let src = if is_l { left_src } else { right_src };
        /*@
        {
            if is_l {
                close [fl]array(left_src + 1, 0, nil);
                close [fl]array(left_src, 1, cons(vl, nil));
            } else {
                close [fr]array(right_src + 1, 0, nil);
                close [fr]array(right_src, 1, cons(vr, nil));
            }
            close array_(dst + 1, 0, nil);
            close array_(dst, 1, _);
        }
        @*/
        ptr::copy_nonoverlapping(src, dst, 1);
        /*@
        {
            if is_l {
                open [fl]array(left_src, 1, _);
                open [fl]array(left_src + 1, 0, _);
            } else {
                open [fr]array(right_src, 1, _);
                open [fr]array(right_src + 1, 0, _);
            }
            open array(dst, 1, _);
            open array(dst + 1, 0, _);
        }
        @*/
        right_src = right_src.add(!is_l as usize);
        left_src = left_src.add(is_l as usize);
        dst = dst.add(1);
        //@ close merge_up_rel::<T>(ord, left_src0, right_src0, vl, vr, left_src, right_src, if is_l { vl } else { vr });
    }

    (left_src, right_src, dst)
}

#[inline(always)]
unsafe fn merge_down<T, F: FnMut(&T, &T) -> bool>(
    mut left_src: *const T,
    mut right_src: *const T,
    mut dst: *mut T,
    is_less: &mut F,
) -> (*const T, *const T, *mut T)
/*@
req
    thread_token(?t) &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w) &*&
    [_]is_freeze::<T>() &*&
    [?fl](*(left_src as *mut T) |-> ?vl) &*& <T>.own(t, vl) &*&
    [?fr](*(right_src as *mut T) |-> ?vr) &*& <T>.own(t, vr) &*&
    points_to_::<T>(dst, _) &*&
    pointer_within_limits(dst - 1) == true;
@*/
/*@
ens
    thread_token(t) &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    [fl](*(left_src as *mut T) |-> vl) &*& <T>.own(t, vl) &*&
    [fr](*(right_src as *mut T) |-> vr) &*& <T>.own(t, vr) &*&
    *dst |-> ?vdst &*&
    result.2 == dst - 1 &*&
    merge_down_rel::<T>(ord, left_src, right_src, vl, vr, result.0, result.1, vdst);
@*/
{
    // This is a branchless merge utility function.
    // The equivalent code with a branch would be:
    //
    // if !is_less(&*right_src, &*left_src) {
    //     ptr::copy_nonoverlapping(right_src, dst, 1);
    //     right_src = right_src.wrapping_sub(1);
    // } else {
    //     ptr::copy_nonoverlapping(left_src, dst, 1);
    //     left_src = left_src.wrapping_sub(1);
    // }
    // dst = dst.sub(1);

    // SAFETY: The caller must guarantee that `left_src`, `right_src` are valid
    // to read and `dst` is valid to write, while not aliasing.
    unsafe {
        //@ let left_src0 = left_src;
        //@ let right_src0 = right_src;
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ points_to_limits(left_src);
        //@ points_to_limits(right_src);
        //@ points_to__limits(dst);
        //@ let r_r = precreate_ref(right_src);
        //@ let r_l = precreate_ref(left_src);
        //@ init_ref_readonly(r_r, 1/2);
        //@ init_ref_readonly(r_l, 1/2);
        let is_l = !call_is_less_freeze__VeriFast_wrapper(is_less, &*right_src, &*left_src);
        //@ end_ref_readonly(r_l);
        //@ end_ref_readonly(r_r);
        let src = if is_l { right_src } else { left_src };
        /*@
        {
            if is_l {
                close [fr]array(right_src + 1, 0, nil);
                close [fr]array(right_src, 1, cons(vr, nil));
            } else {
                close [fl]array(left_src + 1, 0, nil);
                close [fl]array(left_src, 1, cons(vl, nil));
            }
            close array_(dst + 1, 0, nil);
            close array_(dst, 1, _);
        }
        @*/
        ptr::copy_nonoverlapping(src, dst, 1);
        /*@
        {
            if is_l {
                open [fr]array(right_src, 1, _);
                open [fr]array(right_src + 1, 0, _);
            } else {
                open [fl]array(left_src, 1, _);
                open [fl]array(left_src + 1, 0, _);
            }
            open array(dst, 1, _);
            open array(dst + 1, 0, _);
        }
        @*/
        right_src = ptr_const_wrapping_sub__VeriFast_wrapper(right_src, is_l as usize);
        left_src = ptr_const_wrapping_sub__VeriFast_wrapper(left_src, !is_l as usize);
        dst = dst.sub(1);
        /*@
        {
            match ord {
                none => { close exists::<bool>(is_l); }
                some(lt) => {}
            }
            close merge_down_rel::<T>(ord, left_src0, right_src0, vl, vr, left_src, right_src, if is_l { vr } else { vl });
        }
        @*/
    }

    (left_src, right_src, dst)
}

/// Merge v assuming v[..len / 2] and v[len / 2..] are sorted.
///
/// Original idea for bi-directional merging by Igor van den Hoven (quadsort),
/// adapted to only use merge up and down. In contrast to the original
/// parity_merge function, it performs 2 writes instead of 4 per iteration.
///
/// # Safety
/// The caller must guarantee that `dst` is valid for v.len() writes.
/// Also `v.as_ptr()` and `dst` must not alias and v.len() must be >= 2.
///
/// Note that T must be Freeze, the comparison function is evaluated on outdated
/// temporary 'copies' that may not end up in the final array.
unsafe fn bidirectional_merge<T: FreezeMarker, F: FnMut(&T, &T) -> bool>(
    v: &[T],
    dst: *mut T,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    2 <= v.len() &*& v.len() <= usize::MAX &*&
    (strip_pointer_metadata(v as pointer) as *mut T)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<T>(t)) &*&
    dst[..v.len()] |-> _ &*&
    comparator::<T, F>(t, is_less, ?ord, ?swo_w) &*&
    match ord {
        none => true,
        some(lt) =>
            sorted_by(lt, take(v.len() / 2, vs)) == true &*&
            sorted_by(lt, drop(v.len() / 2, vs)) == true
    };
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *mut T)[..v.len()] |-> vs &*&
    dst[..v.len()] |-> ?res &*&
    foreach(res, own::<T>(t)) &*&
    length(res) == v.len() &*&
    is_perm(res, vs) == true &*&
    comparator::<T, F>(t, is_less, ord, swo_w) &*&
    match ord {
        none => true,
        some(lt) => sorted_by(lt, res) == true
    };
@*/
{
    // It helps to visualize the merge:
    //
    // Initial:
    //
    //  |dst (in dst)
    //  |left               |right
    //  v                   v
    // [xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx]
    //                     ^                   ^
    //                     |left_rev           |right_rev
    //                                         |dst_rev (in dst)
    //
    // After:
    //
    //                      |dst (in dst)
    //        |left         |           |right
    //        v             v           v
    // [xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx]
    //       ^             ^           ^
    //       |left_rev     |           |right_rev
    //                     |dst_rev (in dst)
    //
    // In each iteration one of left or right moves up one position, and one of
    // left_rev or right_rev moves down one position, whereas dst always moves
    // up one position and dst_rev always moves down one position. Assuming
    // the input was sorted and the comparison function is correctly implemented
    // at the end we will have left == left_rev + 1, and right == right_rev + 1,
    // fully consuming the input having written it to dst.

    let len = v.len();
    let src = slice_as_ptr__VeriFast_wrapper(v);

    let len_div_2 = len / 2;
    //@ div_rem_nonneg(len, 2);

    // SAFETY: The caller has to ensure that len >= 2.
    unsafe {
        intrinsics_assume__VeriFast_wrapper(len_div_2 != 0); // This can avoid useless code-gen.
    }
    freeze_marker_witness__VeriFast_wrapper::<T>();

    // SAFETY: no matter what the result of the user-provided comparison function
    // is, all 4 read pointers will always be in-bounds. Writing `dst` and `dst_rev`
    // will always be in bounds if the caller guarantees that `dst` is valid for
    // `v.len()` writes.
    unsafe {
        //@ let dst0 = dst;
        //@ let l_part = take(len_div_2, vs);
        //@ let r_part = drop(len_div_2, vs);
        //@ array_ptr_limits::<T>(src, len, len_div_2);
        //@ array_ptr_limits::<T>(src, len, len_div_2 - 1);
        //@ array_ptr_limits::<T>(src, len, len - 1);
        //@ array_ptr_limits::<T>(src, len, len);
        //@ array__ptr_limits::<T>(dst0, len, len - 1);
        //@ array__ptr_limits::<T>(dst0, len, len);
        let mut left = src;
        let mut right = src.add(len_div_2);
        let mut dst_cur = dst;

        let mut left_rev = src.add(len_div_2 - 1);
        let mut right_rev = src.add(len - 1);
        let mut dst_rev = dst_cur.add(len - 1);

        //@ close array::<T>(dst0, 0, nil);
        //@ close array::<T>(dst0 + len, 0, nil);
        //@ drop_length(l_part);
        //@ drop_length(r_part);
        //@ close bmerge_perm::<T>(vs, len_div_2, 0, len_div_2, len_div_2 - 1, len - 1, nil, nil);
        //@ close bmerge_ord_inv::<T>(ord, vs, len, len_div_2, 0, 0, len_div_2, len_div_2 - 1, len - 1, nil, nil);
        //@ close bmerge_left_rev::<T>(src, len_div_2 - 1, left_rev);
        //@ close bmerge_idxs(0, len_div_2, len_div_2 - 1, len - 1);
        let r = 0..len_div_2;
        let mut r_iter = r.into_iter();
        loop {
            /*@
            inv
                len == 2 * len_div_2 + len % 2 &*& 0 <= len % 2 &*& len % 2 < 2 &*&
                r_iter |-> ?ri &*& ri.end == len_div_2 &*&
                tmp_up |-> _ &*& tmp_dn |-> _ &*&
                0 <= ri.start &*& ri.start <= len_div_2 &*&
                bmerge_idxs(?l_idx, ?r_idx, ?l_rev, ?r_rev) &*&
                0 <= l_idx &*& l_idx <= len_div_2 &*&
                len_div_2 <= r_idx &*& r_idx <= len &*&
                l_idx + (r_idx - len_div_2) == ri.start &*&
                -1 <= l_rev &*& l_rev < len_div_2 &*&
                len_div_2 - 1 <= r_rev &*& r_rev < len &*&
                (len_div_2 - 1 - l_rev) + (len - 1 - r_rev) == ri.start &*&
                left == src + l_idx &*&
                right == src + r_idx &*&
                bmerge_left_rev::<T>(src, l_rev, left_rev) &*&
                right_rev == src + r_rev &*&
                dst_cur == dst0 + ri.start &*&
                dst_rev == dst0 + (len - 1 - ri.start) &*&
                thread_token(t) &*&
                [_]is_freeze::<T>() &*&
                comparator::<T, F>(t, is_less, ord, swo_w) &*&
                (src as *mut T)[..len] |-> vs &*& foreach(vs, own::<T>(t)) &*&
                dst0[..ri.start] |-> ?dst_lo &*&
                (dst0 + ri.start)[..len - 2 * ri.start] |-> _ &*&
                (dst0 + (len - ri.start))[..ri.start] |-> ?dst_hi &*&
                bmerge_perm::<T>(vs, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi) &*&
                bmerge_ord_inv::<T>(ord, vs, len, len_div_2, ri.start, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi);
            @*/
            let r_iter_ref = &mut r_iter;
            match r_iter_ref.next() {
                None => {
                    break;
                }
                Some(_) => {
                    //@ open bmerge_idxs(l_idx, r_idx, l_rev, r_rev);
                    //@ let iter = ri.start;
                    //@ assert iter < len_div_2;
                    //@ assert l_idx < len_div_2 &*& r_idx < len &*& 0 <= l_rev &*& len_div_2 <= r_rev;
                    //@ open bmerge_left_rev::<T>(src, l_rev, left_rev);
                    // --- Step 1: merge_up ---
                    //@ array_open_two::<T>(src as *mut T, l_idx, r_idx);
                    //@ open own::<T>(t)(nth(l_idx, vs));
                    //@ open own::<T>(t)(nth(r_idx, vs));
                    //@ open array_::<T>(dst0 + iter, len - 2 * iter, _);
                    let mut tmp_up = merge_up(left, right, dst_cur, is_less);
                    left = tmp_up.0;
                    right = tmp_up.1;
                    dst_cur = tmp_up.2;
                    //@ assert *(dst0 + iter) |-> ?v_lo;
                    //@ close own::<T>(t)(nth(l_idx, vs));
                    //@ close own::<T>(t)(nth(r_idx, vs));
                    //@ array_close_two::<T>(src as *mut T, l_idx, r_idx, nth(l_idx, vs), nth(r_idx, vs));
                    //@ update_list_id(l_idx, vs);
                    //@ update_list_id(r_idx, vs);
                    //@ array_snoc::<T>(dst0, iter, v_lo);
                    //@ let p_up = bmerge_step_up_ghost::<T, F>(t, is_less, ord, src, vs, len, len_div_2, iter, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi, left, right, v_lo);
                    //@ let l_idx1 = fst(p_up);
                    //@ let r_idx1 = snd(p_up);

                    // --- Step 2: merge_down ---
                    //@ array_open_two::<T>(src as *mut T, l_rev, r_rev);
                    //@ open own::<T>(t)(nth(l_rev, vs));
                    //@ open own::<T>(t)(nth(r_rev, vs));
                    //@ array__split::<T>(dst0 + (iter + 1), len - 2 * iter - 2);
                    //@ open array_::<T>(dst0 + (len - 1 - iter), 1, _);
                    //@ open array_::<T>(dst0 + (len - iter), 0, _);
                    //@ bmerge_dst_rev_limits::<T>(dst0, len, iter, append(dst_lo, cons(v_lo, nil)));
                    //@ assert pointer_within_limits(dst_rev - 1) == true;
                    let mut tmp_dn = merge_down(left_rev, right_rev, dst_rev, is_less);
                    left_rev = tmp_dn.0;
                    right_rev = tmp_dn.1;
                    dst_rev = tmp_dn.2;
                    //@ assert *(dst0 + (len - 1 - iter)) |-> ?v_hi;
                    //@ close own::<T>(t)(nth(l_rev, vs));
                    //@ close own::<T>(t)(nth(r_rev, vs));
                    //@ array_close_two::<T>(src as *mut T, l_rev, r_rev, nth(l_rev, vs), nth(r_rev, vs));
                    //@ update_list_id(l_rev, vs);
                    //@ update_list_id(r_rev, vs);
                    //@ close array::<T>(dst0 + (len - 1 - iter), iter + 1, cons(v_hi, dst_hi));
                    //@ let p_dn = bmerge_step_down_ghost::<T, F>(t, is_less, ord, src, vs, len, len_div_2, iter, l_idx1, r_idx1, l_rev, r_rev, append(dst_lo, cons(v_lo, nil)), dst_hi, left_rev, right_rev, v_hi);
                    //@ close bmerge_idxs(l_idx1, r_idx1, fst(p_dn), snd(p_dn));
                }
            }
        }
        //@ open bmerge_idxs(l_idx, r_idx, l_rev, r_rev);
        let left_end = ptr_const_wrapping_add_one__VeriFast_wrapper(left_rev);
        let right_end = ptr_const_wrapping_add_one__VeriFast_wrapper(right_rev);
        //@ bmerge_ends_ghost::<T>(src, len, l_rev, r_rev, left_rev, right_rev, left_end, right_end);
        //@ assert left_end == src + (l_rev + 1) &*& right_end == src + (r_rev + 1);

        // Odd length, so one element is left unconsumed in the input.
        if !usize_is_multiple_of_2__VeriFast_wrapper(len) {
            let left_nonempty = left < left_end;
            let last_src = if left_nonempty { left } else { right };
            //@ bmerge_odd_left_nonempty_ghost::<T>(src, len, l_idx, l_rev, left_nonempty);
            //@ let copy_idx = if left_nonempty { l_idx } else { r_idx };
            //@ array_extract_one::<T>(src as *mut T, copy_idx);
            //@ points_to_limits(src + copy_idx);
            //@ close array::<T>(src + copy_idx + 1, 0, nil);
            //@ close array::<T>(src + copy_idx, 1, cons(nth(copy_idx, vs), nil));
            ptr::copy_nonoverlapping(last_src, dst_cur, 1);
            //@ open array::<T>(src + copy_idx, 1, _);
            //@ open array::<T>(src + copy_idx + 1, 0, _);
            //@ array_put_one::<T>(src as *mut T, len, copy_idx, vs, nth(copy_idx, vs), own::<T>(t));
            //@ update_list_id(copy_idx, vs);
            //@ open array::<T>(dst0 + len_div_2, 1, _);
            //@ open array::<T>(dst0 + len_div_2 + 1, 0, _);
            //@ array_snoc::<T>(dst0, len_div_2, nth(copy_idx, vs));
            //@ array_ptr_limits::<T>(src, len, l_idx + (if left_nonempty { 1 } else { 0 }));
            //@ array_ptr_limits::<T>(src, len, r_idx + (if left_nonempty { 0 } else { 1 }));
            left = left.add(left_nonempty as usize);
            right = right.add((!left_nonempty) as usize);
            //@ bmerge_odd_close_fin::<T>(vs, len, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi, left_nonempty);
        } else {
            //@ open array_::<T>(dst0 + len_div_2, 0, _);
            //@ close bmerge_fin::<T>(vs, len, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi, l_idx, r_idx, dst_lo);
        }

        //@ assert bmerge_fin::<T>(vs, len, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi, ?l_fin, ?r_fin, ?dst_lo_fin);
        //@ let lo_len = len - len_div_2;
        //@ array_join_n::<T>(dst0, lo_len, len_div_2);

        // We now should have consumed the full input exactly once. This can only fail if the
        // user-provided comparison function fails to implement a strict weak ordering. In that case
        // we panic and never access the inconsistent state in dst.
        if left != left_end || right != right_end {
            //@ open bmerge_fin::<T>(vs, len, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi, l_fin, r_fin, dst_lo_fin);
            //@ open bmerge_perm::<T>(vs, len_div_2, l_fin, r_fin, l_rev, r_rev, dst_lo_fin, dst_hi);
            //@ open bmerge_ord_inv::<T>(ord, vs, len, len_div_2, len_div_2, l_idx, r_idx, l_rev, r_rev, dst_lo, dst_hi);
            panic_on_ord_violation();
        }

        //@ bmerge_finish_ghost::<T, F>(t, is_less, ord, src, dst0, vs, len, len_div_2, l_idx, r_idx, l_rev, r_rev, l_fin, r_fin, dst_lo, dst_lo_fin, dst_hi);
    }
}

#[cfg_attr(not(panic = "immediate-abort"), inline(never), cold)]
#[cfg_attr(panic = "immediate-abort", inline)]
fn panic_on_ord_violation() -> !
//@ req thread_token(?t);
//@ ens false;
//@ on_unwind_ens thread_token(t);
{
    // This is indicative of a logic bug in the user-provided comparison function or Ord
    // implementation. They are expected to implement a total order as explained in the Ord
    // documentation.
    //
    // By panicking we inform the user, that they have a logic bug in their program. If a strict
    // weak ordering is not given, the concept of comparison based sorting cannot yield a sorted
    // result. E.g.: a < b < c < a
    //
    // The Ord documentation requires users to implement a total order. Arguably that's
    // unnecessarily strict in the context of sorting. Issues only arise if the weaker requirement
    // of a strict weak ordering is violated.
    //
    // The panic message talks about a total order because that's what the Ord documentation talks
    // about and requires, so as to not confuse users.
    panic!("user-provided comparison function does not correctly implement a total order");
}

#[must_use]
pub(crate) const fn has_efficient_in_place_swap<T>() -> bool
//@ req true;
//@ ens result == (std::mem::size_of::<T>() <= 8);
//@ on_unwind_ens false;
{
    // Heuristic that holds true on all tested 64-bit capable architectures.
    size_of::<T>() <= 8 // size_of::<u64>()
}
