// Pure ghost sorting theory shared across both VeriFast verification crates.
// Contains zero executable Rust items (ghost comments only).
//
// Attribution: Written cleanly from first principles for Challenge 8 (`smallsort.rs`),
// targeting unmodified VeriFast 26.10 (KU Leuven, MIT License).

/*@

// ============================================================================
// 1. Strict Weak Order & Comparator Model
// ============================================================================

abstract_type rel_t;
fix lt_of<T>(lt: rel_t, x: T, y: T) -> bool;
fix is_swo<T>(lt: rel_t) -> bool;
fix is_sw_order<T, F>(f: F) -> bool;
fix sw_lt<T, F>(f: F) -> rel_t;

// === BEGIN TRUSTED: STRICT WEAK ORDER AXIOMS ===
// These 4 lemmas axiomatize the mathematical definition of a strict weak order
// (`is_swo::<T>(lt)`) and state that any well-behaved comparator (`is_sw_order(f)`)
// computes a strict weak order (`sw_lt(f)`). They are satisfiable by any strict
// weak order (e.g., `<` on integers); ill-behaved comparators simply have
// `is_sw_order(f) == false`, in which case only memory safety is asserted.

lem is_sw_order_implies_swo<T, F>(f: F)
    req is_sw_order::<T, F>(f) == true;
    ens is_swo::<T>(sw_lt::<T, F>(f)) == true;
{
    assume(is_swo::<T>(sw_lt::<T, F>(f)) == true);
}

lem swo_irrefl<T>(lt: rel_t, x: T)
    req is_swo::<T>(lt) == true;
    ens lt_of(lt, x, x) == false;
{
    assume(lt_of(lt, x, x) == false);
}

lem swo_trans<T>(lt: rel_t, x: T, y: T, z: T)
    req is_swo::<T>(lt) == true &*& lt_of(lt, x, y) == true &*& lt_of(lt, y, z) == true;
    ens lt_of(lt, x, z) == true;
{
    assume(lt_of(lt, x, z) == true);
}

lem swo_neg_trans<T>(lt: rel_t, x: T, y: T, z: T)
    req is_swo::<T>(lt) == true &*& lt_of(lt, x, y) == false &*& lt_of(lt, y, z) == false;
    ens lt_of(lt, x, z) == false;
{
    assume(lt_of(lt, x, z) == false);
}

// === END TRUSTED: STRICT WEAK ORDER AXIOMS ===

// Derived order properties (zero assumes!)

lem swo_asym<T>(lt: rel_t, x: T, y: T)
    req is_swo::<T>(lt) == true &*& lt_of(lt, x, y) == true;
    ens lt_of(lt, y, x) == false;
{
    if lt_of(lt, y, x) {
        swo_trans(lt, x, y, x);
        swo_irrefl(lt, x);
    }
}

lem swo_le_lt<T>(lt: rel_t, x: T, y: T, z: T)
    req is_swo::<T>(lt) == true &*& lt_of(lt, y, x) == false &*& lt_of(lt, y, z) == true;
    ens lt_of(lt, x, z) == true;
{
    if !lt_of(lt, x, z) {
        swo_neg_trans(lt, y, x, z);
    }
}

lem swo_lt_le<T>(lt: rel_t, x: T, y: T, z: T)
    req is_swo::<T>(lt) == true &*& lt_of(lt, x, y) == true &*& lt_of(lt, z, y) == false;
    ens lt_of(lt, x, z) == true;
{
    if !lt_of(lt, x, z) {
        swo_neg_trans(lt, x, z, y);
    }
}

// Compare-exchange commutes with every threshold indicator `x |-> lt_of(lt, c, x)`.
lem swo_threshold_ce<T>(lt: rel_t, c: T, a: T, b: T)
    req is_swo::<T>(lt) == true;
    ens (if lt_of(lt, b, a) { lt_of(lt, c, b) } else { lt_of(lt, c, a) }) == (lt_of(lt, c, a) && lt_of(lt, c, b)) &*&
        (if lt_of(lt, b, a) { lt_of(lt, c, a) } else { lt_of(lt, c, b) }) == (lt_of(lt, c, a) || lt_of(lt, c, b));
{
    if lt_of(lt, b, a) {
        if lt_of(lt, c, b) {
            swo_trans(lt, c, b, a);
        }
    } else {
        if lt_of(lt, c, a) {
            swo_lt_le(lt, c, a, b);
        }
    }
}

// ============================================================================
// 2. Pure List Utilities
// ============================================================================

fix mem_list<T>(x: T, xs: list<T>) -> bool {
    match xs {
        nil => false,
        cons(h, t) => h == x || mem_list(x, t)
    }
}

fix set_nth<T>(i: i32, v: T, xs: list<T>) -> list<T> {
    match xs {
        nil => nil,
        cons(h, t) => if i == 0 { cons(v, t) } else { cons(h, set_nth(i - 1, v, t)) }
    }
}

lem length_set_nth<T>(xs: list<T>, i: i32, v: T)
    req true;
    ens length(set_nth(i, v, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                length_set_nth(t, i - 1, v);
            }
        }
    }
}

lem nth_set_nth<T>(xs: list<T>, i: i32, j: i32, v: T)
    req 0 <= i &*& i < length(xs) &*& 0 <= j &*& j < length(xs);
    ens nth(j, set_nth(i, v, xs)) == if j == i { v } else { nth(j, xs) };
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i == 0 {
            } else if j == 0 {
            } else {
                nth_set_nth(t, i - 1, j - 1, v);
            }
        }
    }
}

lem set_nth_same<T>(xs: list<T>, i: i32)
    req 0 <= i &*& i < length(xs);
    ens set_nth(i, nth(i, xs), xs) == xs;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                set_nth_same(t, i - 1);
            }
        }
    }
}

lem set_nth_overwrite<T>(xs: list<T>, i: i32, v1: T, v2: T)
    req 0 <= i &*& i < length(xs);
    ens set_nth(i, v2, set_nth(i, v1, xs)) == set_nth(i, v2, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                set_nth_overwrite(t, i - 1, v1, v2);
            }
        }
    }
}

lem take_drop_nth<T>(xs: list<T>, i: i32)
    req 0 <= i &*& i < length(xs);
    ens xs == append(take(i, xs), cons(nth(i, xs), drop(i + 1, xs)));
{
    drop_n_plus_one(i, xs);
}

lem take_plus_one<T>(xs: list<T>, i: i32)
    req 0 <= i &*& i < length(xs);
    ens take(i + 1, xs) == append(take(i, xs), cons(nth(i, xs), nil));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                take_plus_one(t, i - 1);
            }
        }
    }
}

lem take_take<T>(n: i32, m: i32, xs: list<T>)
    req 0 <= n &*& n <= m &*& m <= length(xs);
    ens take(n, take(m, xs)) == take(n, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if n > 0 {
                take_take(n - 1, m - 1, t);
            }
        }
    }
}

lem drop_drop<T>(n: i32, m: i32, xs: list<T>)
    req 0 <= n &*& 0 <= m &*& n + m <= length(xs);
    ens drop(n, drop(m, xs)) == drop(n + m, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if m > 0 {
                drop_drop(n, m - 1, t);
            }
        }
    }
}

lem drop_take<T>(k: i32, n: i32, xs: list<T>)
    req 0 <= k &*& k <= n &*& n <= length(xs);
    ens drop(k, take(n, xs)) == take(n - k, drop(k, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if k > 0 {
                drop_take(k - 1, n - 1, t);
            }
        }
    }
}

lem set_nth_split<T>(xs: list<T>, i: i32, v: T)
    req 0 <= i &*& i < length(xs);
    ens set_nth(i, v, xs) == append(take(i, xs), cons(v, drop(i + 1, xs)));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                set_nth_split(t, i - 1, v);
            }
        }
    }
}

lem mem_list_append<T>(x: T, xs: list<T>, ys: list<T>)
    req true;
    ens mem_list(x, append(xs, ys)) == (mem_list(x, xs) || mem_list(x, ys));
{
    match xs {
        nil => {}
        cons(h, t) => {
            mem_list_append(x, t, ys);
        }
    }
}

lem mem_list_nth<T>(xs: list<T>, i: i32)
    req 0 <= i &*& i < length(xs);
    ens mem_list(nth(i, xs), xs) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                mem_list_nth(t, i - 1);
            }
        }
    }
}

lem mem_list_exists_nth<T>(x: T, xs: list<T>) -> i32
    req mem_list(x, xs) == true;
    ens 0 <= result &*& result < length(xs) &*& nth(result, xs) == x;
{
    match xs {
        nil => {
            assert false;
        }
        cons(h, t) => {
            if h == x {
                return 0;
            } else {
                let k = mem_list_exists_nth(x, t);
                return k + 1;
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
            } else if h == y {
            } else {
                remove_comm(x, y, t);
            }
        }
    }
}

lem mem_list_remove_neq<T>(x: T, y: T, xs: list<T>)
    req x != y;
    ens mem_list(x, remove(y, xs)) == mem_list(x, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if h != y {
                mem_list_remove_neq(x, y, t);
            }
        }
    }
}

lem mem_list_remove_imp<T>(x: T, y: T, xs: list<T>)
    req mem_list(x, remove(y, xs)) == true;
    ens mem_list(x, xs) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if h == y {
            } else if h == x {
            } else {
                mem_list_remove_imp(x, y, t);
            }
        }
    }
}

lem remove_append_l<T>(x: T, xs: list<T>, ys: list<T>)
    req mem_list(x, xs) == true;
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
    req mem_list(x, xs) == false;
    ens remove(x, append(xs, ys)) == append(xs, remove(x, ys));
{
    match xs {
        nil => {}
        cons(h, t) => {
            remove_append_r(x, t, ys);
        }
    }
}

lem length_remove<T>(x: T, xs: list<T>)
    req mem_list(x, xs) == true;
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

// ============================================================================
// 3. Permutation Theory (Multiset Equality)
// ============================================================================

fix is_perm<T>(xs: list<T>, ys: list<T>) -> bool {
    match xs {
        nil => ys == nil,
        cons(h, t) => mem_list(h, ys) && is_perm(t, remove(h, ys))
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
            is_perm_length(t, remove(h, ys));
            length_remove(h, ys);
        }
    }
}

lem is_perm_mem<T>(xs: list<T>, ys: list<T>, x: T)
    req is_perm(xs, ys) == true;
    ens mem_list(x, xs) == mem_list(x, ys);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if h == x {
            } else {
                is_perm_mem(t, remove(h, ys), x);
                mem_list_remove_neq(x, h, ys);
            }
        }
    }
}

lem is_perm_remove<T>(xs: list<T>, ys: list<T>, x: T)
    req is_perm(xs, ys) == true;
    ens is_perm(remove(x, xs), remove(x, ys)) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if h == x {
            } else {
                mem_list_remove_neq(h, x, ys);
                remove_comm(h, x, ys);
                is_perm_remove(t, remove(h, ys), x);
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
            match xs { nil => {} cons(a, b) => {} }
        }
        cons(h, t) => {
            is_perm_mem(xs, ys, h);
            is_perm_remove(xs, ys, h);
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
            match zs { nil => {} cons(a, b) => {} }
        }
        cons(h, t) => {
            is_perm_mem(ys, zs, h);
            is_perm_remove(ys, zs, h);
            is_perm_trans(t, remove(h, ys), remove(h, zs));
        }
    }
}

lem is_perm_swap_head<T>(x: T, y: T, zs: list<T>)
    req true;
    ens is_perm(cons(x, cons(y, zs)), cons(y, cons(x, zs))) == true;
{
    if x == y {
        is_perm_refl(zs);
    } else {
        is_perm_refl(zs);
    }
}

lem is_perm_cons_mid<T>(xs: list<T>, x: T, ys: list<T>)
    req true;
    ens is_perm(cons(x, append(xs, ys)), append(xs, cons(x, ys))) == true;
{
    match xs {
        nil => {
            is_perm_refl(cons(x, ys));
        }
        cons(h, t) => {
            is_perm_cons_mid(t, x, ys);
            is_perm_swap_head(x, h, append(t, ys));
            is_perm_trans(
                cons(x, cons(h, append(t, ys))),
                cons(h, cons(x, append(t, ys))),
                cons(h, append(t, cons(x, ys)))
            );
        }
    }
}

lem is_perm_append<T>(xs1: list<T>, xs2: list<T>, ys1: list<T>, ys2: list<T>)
    req is_perm(xs1, xs2) == true &*& is_perm(ys1, ys2) == true;
    ens is_perm(append(xs1, ys1), append(xs2, ys2)) == true;
{
    match xs1 {
        nil => {
            is_perm_length(xs1, xs2);
            match xs2 { nil => {} cons(a, b) => {} }
        }
        cons(h, t) => {
            mem_list_append(h, xs2, ys2);
            remove_append_l(h, xs2, ys2);
            is_perm_append(t, remove(h, xs2), ys1, ys2);
        }
    }
}

lem is_perm_append_comm<T>(xs: list<T>, ys: list<T>)
    req true;
    ens is_perm(append(xs, ys), append(ys, xs)) == true;
{
    match xs {
        nil => {
            is_perm_refl(ys);
        }
        cons(h, t) => {
            is_perm_append_comm(t, ys);
            is_perm_cons_mid(ys, h, t);
            is_perm_trans(cons(h, append(t, ys)), cons(h, append(ys, t)), append(ys, cons(h, t)));
        }
    }
}

lem set_nth_comm<T>(xs: list<T>, a: i32, b: i32, va: T, vb: T)
    req 0 <= a &*& a < length(xs) &*& 0 <= b &*& b < length(xs) &*& a != b;
    ens set_nth(b, vb, set_nth(a, va, xs)) == set_nth(a, va, set_nth(b, vb, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if a == 0 {
            } else if b == 0 {
            } else {
                set_nth_comm(t, a - 1, b - 1, va, vb);
            }
        }
    }
}

lem is_perm_swap_idx_lt<T>(xs: list<T>, a: i32, b: i32)
    req 0 <= a &*& a < b &*& b < length(xs);
    ens is_perm(set_nth(b, nth(a, xs), set_nth(a, nth(b, xs), xs)), xs) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if a > 0 {
                is_perm_swap_idx_lt(t, a - 1, b - 1);
            } else {
                let k = b - 1;
                let vb = nth(k, t);
                let pre = take(k, t);
                let suf = drop(k + 1, t);
                take_drop_nth(t, k);
                set_nth_split(t, k, h);
                // Goal: is_perm(cons(vb, append(pre, cons(h, suf))), cons(h, append(pre, cons(vb, suf))))
                is_perm_cons_mid(pre, h, suf);
                is_perm_symm(cons(h, append(pre, suf)), append(pre, cons(h, suf)));
                is_perm_cons_mid(pre, vb, suf);
                is_perm_swap_head(vb, h, append(pre, suf));
                is_perm_trans(
                    cons(vb, append(pre, cons(h, suf))),
                    cons(vb, cons(h, append(pre, suf))),
                    cons(h, cons(vb, append(pre, suf)))
                );
                is_perm_trans(
                    cons(vb, append(pre, cons(h, suf))),
                    cons(h, cons(vb, append(pre, suf))),
                    cons(h, append(pre, cons(vb, suf)))
                );
            }
        }
    }
}

lem is_perm_swap_idx<T>(xs: list<T>, a: i32, b: i32)
    req 0 <= a &*& a < length(xs) &*& 0 <= b &*& b < length(xs);
    ens is_perm(set_nth(b, nth(a, xs), set_nth(a, nth(b, xs), xs)), xs) == true;
{
    if a == b {
        set_nth_overwrite(xs, a, nth(a, xs), nth(a, xs));
        set_nth_same(xs, a);
        is_perm_refl(xs);
    } else if a < b {
        is_perm_swap_idx_lt(xs, a, b);
    } else {
        is_perm_swap_idx_lt(xs, b, a);
        set_nth_comm(xs, a, b, nth(b, xs), nth(a, xs));
    }
}

lem is_perm_move_left<T>(xs: list<T>, k: i32, tail: i32)
    req 0 <= k &*& k <= tail &*& tail < length(xs);
    ens is_perm(
        append(take(k, xs), cons(nth(tail, xs), append(drop(k, take(tail, xs)), drop(tail + 1, xs)))),
        xs
    ) == true;
{
    let p = take(k, xs);
    let m = drop(k, take(tail, xs));
    let x = nth(tail, xs);
    let s = drop(tail + 1, xs);
    take_drop_nth(xs, tail);
    append_take_drop_n(take(tail, xs), k);
    take_take(k, tail, xs);
    append_assoc(p, m, cons(x, s));
    is_perm_cons_mid(m, x, s);
    is_perm_refl(p);
    is_perm_append(p, p, cons(x, append(m, s)), append(m, cons(x, s)));
}

// Ownership preservation under permutation (`foreach`).
lem foreach_remove<T>(xs: list<T>, x: T, p: pred(T))
    req foreach(xs, p) &*& mem_list(x, xs) == true;
    ens p(x) &*& foreach(remove(x, xs), p);
{
    match xs {
        nil => {}
        cons(h, t) => {
            open foreach(xs, p);
            if h == x {
            } else {
                foreach_remove(t, x, p);
                close foreach(cons(h, remove(x, t)), p);
            }
        }
    }
}

lem foreach_is_perm<T>(xs: list<T>, ys: list<T>, p: pred(T))
    req foreach(xs, p) &*& is_perm(ys, xs) == true;
    ens foreach(ys, p);
{
    match ys {
        nil => {
            is_perm_length(ys, xs);
            open foreach(xs, p);
            close foreach(nil, p);
        }
        cons(h, t) => {
            foreach_remove(xs, h, p);
            foreach_is_perm(remove(h, xs), t, p);
            close foreach(cons(h, t), p);
        }
    }
}

// ============================================================================
// 4. Sortedness Theory
// ============================================================================

fix is_sorted_from<T>(lt: rel_t, prev: T, xs: list<T>) -> bool {
    match xs {
        nil => true,
        cons(x, rest) => !lt_of(lt, x, prev) && is_sorted_from(lt, x, rest)
    }
}

fix is_sorted<T>(lt: rel_t, xs: list<T>) -> bool {
    match xs {
        nil => true,
        cons(x, rest) => is_sorted_from(lt, x, rest)
    }
}

lem is_sorted_cons<T>(lt: rel_t, x: T, xs: list<T>)
    req is_sorted(lt, xs) == true &*& (xs == nil || lt_of(lt, head(xs), x) == false);
    ens is_sorted(lt, cons(x, xs)) == true;
{
    match xs {
        nil => {}
        cons(y, rest) => {}
    }
}

lem is_sorted_tail<T>(lt: rel_t, x: T, xs: list<T>)
    req is_sorted(lt, cons(x, xs)) == true;
    ens is_sorted(lt, xs) == true &*& (xs == nil || lt_of(lt, head(xs), x) == false);
{
    match xs {
        nil => {}
        cons(y, rest) => {}
    }
}

lem is_sorted_nth_le<T>(lt: rel_t, xs: list<T>, i: i32, j: i32)
    req is_swo::<T>(lt) == true &*& is_sorted(lt, xs) == true &*& 0 <= i &*& i <= j &*& j < length(xs);
    ens lt_of(lt, nth(j, xs), nth(i, xs)) == false;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            is_sorted_tail(lt, x, rest);
            if i == j {
                swo_irrefl(lt, nth(i, xs));
            } else if i == 0 {
                match rest {
                    nil => {}
                    cons(y, rest2) => {
                        is_sorted_nth_le(lt, rest, 0, j - 1);
                        swo_neg_trans(lt, nth(j - 1, rest), y, x);
                    }
                }
            } else {
                is_sorted_nth_le(lt, rest, i - 1, j - 1);
            }
        }
    }
}

lem is_sorted_take<T>(lt: rel_t, xs: list<T>, n: i32)
    req is_sorted(lt, xs) == true &*& 0 <= n &*& n <= length(xs);
    ens is_sorted(lt, take(n, xs)) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            is_sorted_tail(lt, x, rest);
            if n == 0 {
            } else if n == 1 {
            } else {
                is_sorted_take(lt, rest, n - 1);
                match rest {
                    nil => {}
                    cons(y, rest2) => {
                        is_sorted_cons(lt, x, take(n - 1, rest));
                    }
                }
            }
        }
    }
}

lem is_sorted_drop<T>(lt: rel_t, xs: list<T>, n: i32)
    req is_sorted(lt, xs) == true &*& 0 <= n &*& n <= length(xs);
    ens is_sorted(lt, drop(n, xs)) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            if n > 0 {
                is_sorted_tail(lt, x, rest);
                is_sorted_drop(lt, rest, n - 1);
            }
        }
    }
}

lem is_sorted_append<T>(lt: rel_t, xs: list<T>, ys: list<T>)
    req is_sorted(lt, xs) == true &*& is_sorted(lt, ys) == true &*&
        (xs == nil || ys == nil || lt_of(lt, head(ys), nth(length(xs) - 1, xs)) == false);
    ens is_sorted(lt, append(xs, ys)) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            is_sorted_tail(lt, x, rest);
            match rest {
                nil => {
                    is_sorted_cons(lt, x, ys);
                }
                cons(z, r2) => {
                    is_sorted_append(lt, rest, ys);
                    is_sorted_cons(lt, x, append(rest, ys));
                }
            }
        }
    }
}

lem is_sorted_snoc<T>(lt: rel_t, xs: list<T>, x: T)
    req is_sorted(lt, xs) == true &*& (xs == nil || lt_of(lt, x, nth(length(xs) - 1, xs)) == false);
    ens is_sorted(lt, append(xs, cons(x, nil))) == true;
{
    is_sorted_append(lt, xs, cons(x, nil));
}

lem is_sorted_insert_at<T>(lt: rel_t, xs: list<T>, k: i32, x: T)
    req is_swo::<T>(lt) == true &*& is_sorted(lt, xs) == true &*& 0 <= k &*& k <= length(xs) &*&
        (k == 0 || lt_of(lt, x, nth(k - 1, xs)) == false) &*&
        (k == length(xs) || lt_of(lt, nth(k, xs), x) == false);
    ens is_sorted(lt, append(take(k, xs), cons(x, drop(k, xs)))) == true;
{
    let pre = take(k, xs);
    let suf = drop(k, xs);
    is_sorted_take(lt, xs, k);
    is_sorted_drop(lt, xs, k);
    if k < length(xs) {
        drop_n_plus_one(k, xs);
    }
    if k > 0 {
        assert nth(k - 1, pre) == nth(k - 1, xs);
    }
    is_sorted_cons(lt, x, suf);
    is_sorted_append(lt, pre, cons(x, suf));
}

// ============================================================================
// 5. ZST Value-Uniqueness (Zero-Assume Proof via `of_u8s_` / `to_u8s_`)
// ============================================================================

lem zst_points_to_eq<T>(p1: *T, p2: *T)
    req std::mem::size_of::<T>() == 0 &*& [?f1](*p1 |-> ?v1) &*& [?f2](*p2 |-> ?v2);
    ens [f1](*p1 |-> v1) &*& [f2](*p2 |-> v2) &*& v1 == v2;
{
    to_u8s_(p1);
    assert [f1](p1 as *u8)[..0] |-?-> ?bs1;
    match bs1 { nil => {} cons(a, b) => {} }
    from_u8s_(p1);
    to_u8s_(p2);
    assert [f2](p2 as *u8)[..0] |-?-> ?bs2;
    match bs2 { nil => {} cons(a, b) => {} }
    from_u8s_(p2);
}

lem zst_array_all_eq<T>(p: *T, n: usize, q: *T, v0: T)
    req [?f]p[..n] |-> ?vs &*& [?f0](*q |-> v0) &*& std::mem::size_of::<T>() == 0;
    ens [f]p[..n] |-> vs &*& [f0](*q |-> v0) &*& forall(vs, (eq)(v0)) == true;
{
    if n == 0 {
        open array(p, n, vs);
        close [f]array(p, n, vs);
    } else {
        open array(p, n, vs);
        assert [f](*p |-> ?h);
        zst_points_to_eq(p, q);
        zst_array_all_eq(p + 1, n - 1, q, v0);
        close [f]array(p, n, vs);
    }
}

lem zst_list_sorted_and_perm<T>(lt: rel_t, xs: list<T>, ys: list<T>, v0: T)
    req is_swo::<T>(lt) == true &*& length(xs) == length(ys) &*&
        forall(xs, (eq)(v0)) == true &*& forall(ys, (eq)(v0)) == true;
    ens xs == ys &*& is_perm(ys, xs) == true &*& is_sorted(lt, ys) == true;
{
    match xs {
        nil => {
            match ys {
                nil => {}
                cons(y0, yt0) => {}
            }
        }
        cons(x, xt) => {
            match ys {
                nil => {}
                cons(y, yt) => {
                    zst_list_sorted_and_perm(lt, xt, yt, v0);
                    swo_irrefl(lt, v0);
                    match yt {
                        nil => {}
                        cons(y2, yt2) => {}
                    }
                }
            }
        }
    }
}

// ============================================================================
// 6. Compare-Exchange & 0-1 Sorting Network Theory (`sort9_optimal`, `sort13_optimal`)
// ============================================================================

fix min2<T>(lt: rel_t, a: T, b: T) -> T { if lt_of(lt, b, a) { b } else { a } }
fix max2<T>(lt: rel_t, a: T, b: T) -> T { if lt_of(lt, b, a) { a } else { b } }
fix ble(a: bool, b: bool) -> bool { !a || b }

pred ce_rel<T>(lt: rel_t, a: T, b: T; lo: T, hi: T) =
    lo == min2(lt, a, b) &*& hi == max2(lt, a, b);

lem ce_rel_gt<T>(lt: rel_t, c: T, a: T, b: T, lo: T, hi: T)
    req is_swo::<T>(lt) == true &*& [_]ce_rel(lt, a, b, lo, hi);
    ens lt_of(lt, c, lo) == (lt_of(lt, c, a) && lt_of(lt, c, b)) &*&
        lt_of(lt, c, hi) == (lt_of(lt, c, a) || lt_of(lt, c, b));
{
    open ce_rel(lt, a, b, lo, hi);
    if lt_of(lt, b, a) {
        if lt_of(lt, c, b) { swo_trans(lt, c, b, a); }
    } else {
        if lt_of(lt, c, a) {
            if !lt_of(lt, c, b) { swo_neg_trans(lt, c, b, a); }
        }
    }
}

lem ce_rel_step<T>(lt: rel_t, c: T, a: T, b: T, lo: T, hi: T, ba: bool, bb: bool) -> pair<bool, bool>
    req is_swo::<T>(lt) == true &*& [_]ce_rel(lt, a, b, lo, hi) &*&
        ba == lt_of(lt, c, a) &*& bb == lt_of(lt, c, b);
    ens fst(result) == lt_of(lt, c, lo) &*& snd(result) == lt_of(lt, c, hi) &*&
        fst(result) == (ba && bb) &*& snd(result) == (ba || bb);
{
    ce_rel_gt(lt, c, a, b, lo, hi);
    return pair(ba && bb, ba || bb);
}

lem ce_rel_ble<T>(lt: rel_t, c: T, a: T, b: T, lo: T, hi: T)
    req is_swo::<T>(lt) == true &*& [_]ce_rel(lt, a, b, lo, hi);
    ens ble(lt_of(lt, c, lo), lt_of(lt, c, hi)) == true &*&
        ble(lt_of(lt, c, lo), lt_of(lt, c, a)) == true &*&
        ble(lt_of(lt, c, lo), lt_of(lt, c, b)) == true &*&
        ble(lt_of(lt, c, a), lt_of(lt, c, hi)) == true &*&
        ble(lt_of(lt, c, b), lt_of(lt, c, hi)) == true;
{
    ce_rel_gt(lt, c, a, b, lo, hi);
}

lem ce_rel_mono<T>(lt: rel_t, c: T, a1: T, b1: T, lo1: T, hi1: T, a2: T, b2: T, lo2: T, hi2: T)
    req is_swo::<T>(lt) == true &*&
        [_]ce_rel(lt, a1, b1, lo1, hi1) &*& [_]ce_rel(lt, a2, b2, lo2, hi2) &*&
        ble(lt_of(lt, c, a1), lt_of(lt, c, a2)) == true &*&
        ble(lt_of(lt, c, b1), lt_of(lt, c, b2)) == true;
    ens ble(lt_of(lt, c, lo1), lt_of(lt, c, lo2)) == true &*&
        ble(lt_of(lt, c, hi1), lt_of(lt, c, hi2)) == true;
{
    ce_rel_gt(lt, c, a1, b1, lo1, hi1);
    ce_rel_gt(lt, c, a2, b2, lo2, hi2);
}

lem ce_rel_mono_swap<T>(lt: rel_t, c: T, a1: T, b1: T, lo1: T, hi1: T, a2: T, b2: T, lo2: T, hi2: T)
    req is_swo::<T>(lt) == true &*&
        [_]ce_rel(lt, a1, b1, lo1, hi1) &*& [_]ce_rel(lt, a2, b2, lo2, hi2) &*&
        ble(lt_of(lt, c, b1), lt_of(lt, c, a2)) == true &*&
        ble(lt_of(lt, c, a1), lt_of(lt, c, b2)) == true;
    ens ble(lt_of(lt, c, lo1), lt_of(lt, c, lo2)) == true &*&
        ble(lt_of(lt, c, hi1), lt_of(lt, c, hi2)) == true;
{
    ce_rel_gt(lt, c, a1, b1, lo1, hi1);
    ce_rel_gt(lt, c, a2, b2, lo2, hi2);
}

lem ble_trans(a: bool, b: bool, c: bool)
    req ble(a, b) == true &*& ble(b, c) == true;
    ens ble(a, c) == true;
{}

lem ce_rel_is_perm_set<T>(lt: rel_t, xs: list<T>, a: i32, b: i32, lo: T, hi: T)
    req 0 <= a &*& a < length(xs) &*& 0 <= b &*& b < length(xs) &*& a != b &*&
        [_]ce_rel(lt, nth(a, xs), nth(b, xs), lo, hi);
    ens is_perm(set_nth(b, hi, set_nth(a, lo, xs)), xs) == true;
{
    open ce_rel(lt, nth(a, xs), nth(b, xs), lo, hi);
    if lt_of(lt, nth(b, xs), nth(a, xs)) {
        is_perm_swap_idx(xs, a, b);
    } else {
        set_nth_same(xs, a);
        set_nth_same(xs, b);
        is_perm_refl(xs);
    }
}

fix is_sorted9(a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, a6: bool, a7: bool, a8: bool) -> bool {
    ble(a0, a1) && ble(a1, a2) && ble(a2, a3) && ble(a3, a4) &&
    ble(a4, a5) && ble(a5, a6) && ble(a6, a7) && ble(a7, a8)
}

lem net9_l0_to_end<T>(
    lt: rel_t, c: T,
    a0: T, a1: T, a2: T, a3: T, a4: T, a5: T, x6: T, a7: T, a8: T,
    b0: T, b7: T, b2: T, b4: T, b3: T, b8: T, b5: T, b6: T,
    c0: T, c2: T, c1: T, c3: T, c4: T, c5: T, c7: T, c8: T,
    d1: T, d4: T, d3: T, d6: T, d5: T, d7: T,
    e0: T, e1: T, e2: T, e4: T, e3: T, e5: T, e6: T, e8: T,
    f2: T, f3: T, f4: T, f5: T, f6: T, f7: T,
    g1: T, g2: T, g3: T, g4: T, g5: T, g6: T
)
    req is_swo::<T>(lt) == true &*&
        ble(lt_of(lt, c, a0), lt_of(lt, c, a3)) == true &*&
        ble(lt_of(lt, c, a1), lt_of(lt, c, a7)) == true &*&
        ble(lt_of(lt, c, a2), lt_of(lt, c, a5)) == true &*&
        ble(lt_of(lt, c, a4), lt_of(lt, c, a8)) == true &*&
        [_]ce_rel(lt, a0, a7, b0, b7) &*& [_]ce_rel(lt, a2, a4, b2, b4) &*&
        [_]ce_rel(lt, a3, a8, b3, b8) &*& [_]ce_rel(lt, a5, x6, b5, b6) &*&
        [_]ce_rel(lt, b0, b2, c0, c2) &*& [_]ce_rel(lt, a1, b3, c1, c3) &*&
        [_]ce_rel(lt, b4, b5, c4, c5) &*& [_]ce_rel(lt, b7, b8, c7, c8) &*&
        [_]ce_rel(lt, c1, c4, d1, d4) &*& [_]ce_rel(lt, c3, b6, d3, d6) &*&
        [_]ce_rel(lt, c5, c7, d5, d7) &*&
        [_]ce_rel(lt, c0, d1, e0, e1) &*& [_]ce_rel(lt, c2, d4, e2, e4) &*&
        [_]ce_rel(lt, d3, d5, e3, e5) &*& [_]ce_rel(lt, d6, c8, e6, e8) &*&
        [_]ce_rel(lt, e2, e3, f2, f3) &*& [_]ce_rel(lt, e4, e5, f4, f5) &*&
        [_]ce_rel(lt, e6, d7, f6, f7) &*&
        [_]ce_rel(lt, e1, f2, g1, g2) &*& [_]ce_rel(lt, f3, f4, g3, g4) &*&
        [_]ce_rel(lt, f5, f6, g5, g6);
    ens is_sorted9(
        lt_of(lt, c, e0), lt_of(lt, c, g1), lt_of(lt, c, g2),
        lt_of(lt, c, g3), lt_of(lt, c, g4), lt_of(lt, c, g5),
        lt_of(lt, c, g6), lt_of(lt, c, f7), lt_of(lt, c, e8)
    ) == true;
{
    let ka0 = lt_of(lt, c, a0); let ka1 = lt_of(lt, c, a1); let ka2 = lt_of(lt, c, a2);
    let ka3 = lt_of(lt, c, a3); let ka4 = lt_of(lt, c, a4); let ka5 = lt_of(lt, c, a5);
    let kx6 = lt_of(lt, c, x6); let ka7 = lt_of(lt, c, a7); let ka8 = lt_of(lt, c, a8);
    if ka0 {} if ka3 {} if ka1 {} if ka7 {} if ka2 {} if ka5 {} if ka4 {} if ka8 {} if kx6 {}
    let pb07 = ce_rel_step(lt, c, a0, a7, b0, b7, ka0, ka7); let kb0 = fst(pb07); let kb7 = snd(pb07);
    let pb24 = ce_rel_step(lt, c, a2, a4, b2, b4, ka2, ka4); let kb2 = fst(pb24); let kb4 = snd(pb24);
    let pb38 = ce_rel_step(lt, c, a3, a8, b3, b8, ka3, ka8); let kb3 = fst(pb38); let kb8 = snd(pb38);
    let pb56 = ce_rel_step(lt, c, a5, x6, b5, b6, ka5, kx6); let kb5 = fst(pb56); let kb6 = snd(pb56);
    let pc02 = ce_rel_step(lt, c, b0, b2, c0, c2, kb0, kb2); let kc0 = fst(pc02); let kc2 = snd(pc02);
    let pc13 = ce_rel_step(lt, c, a1, b3, c1, c3, ka1, kb3); let kc1 = fst(pc13); let kc3 = snd(pc13);
    let pc45 = ce_rel_step(lt, c, b4, b5, c4, c5, kb4, kb5); let kc4 = fst(pc45); let kc5 = snd(pc45);
    let pc78 = ce_rel_step(lt, c, b7, b8, c7, c8, kb7, kb8); let kc7 = fst(pc78); let kc8 = snd(pc78);
    let pd14 = ce_rel_step(lt, c, c1, c4, d1, d4, kc1, kc4); let kd1 = fst(pd14); let kd4 = snd(pd14);
    let pd36 = ce_rel_step(lt, c, c3, b6, d3, d6, kc3, kb6); let kd3 = fst(pd36); let kd6 = snd(pd36);
    let pd57 = ce_rel_step(lt, c, c5, c7, d5, d7, kc5, kc7); let kd5 = fst(pd57); let kd7 = snd(pd57);
    let pe01 = ce_rel_step(lt, c, c0, d1, e0, e1, kc0, kd1); let ke0 = fst(pe01); let ke1 = snd(pe01);
    let pe24 = ce_rel_step(lt, c, c2, d4, e2, e4, kc2, kd4); let ke2 = fst(pe24); let ke4 = snd(pe24);
    let pe35 = ce_rel_step(lt, c, d3, d5, e3, e5, kd3, kd5); let ke3 = fst(pe35); let ke5 = snd(pe35);
    let pe68 = ce_rel_step(lt, c, d6, c8, e6, e8, kd6, kc8); let ke6 = fst(pe68); let ke8 = snd(pe68);
    let pf23 = ce_rel_step(lt, c, e2, e3, f2, f3, ke2, ke3); let kf2 = fst(pf23); let kf3 = snd(pf23);
    let pf45 = ce_rel_step(lt, c, e4, e5, f4, f5, ke4, ke5); let kf4 = fst(pf45); let kf5 = snd(pf45);
    let pf67 = ce_rel_step(lt, c, e6, d7, f6, f7, ke6, kd7); let kf6 = fst(pf67); let kf7 = snd(pf67);
    let pg12 = ce_rel_step(lt, c, e1, f2, g1, g2, ke1, kf2); let kg1 = fst(pg12); let kg2 = snd(pg12);
    let pg34 = ce_rel_step(lt, c, f3, f4, g3, g4, kf3, kf4); let kg3 = fst(pg34); let kg4 = snd(pg34);
    let pg56 = ce_rel_step(lt, c, f5, f6, g5, g6, kf5, kf6); let kg5 = fst(pg56); let kg6 = snd(pg56);
    assert is_sorted9(ke0, kg1, kg2, kg3, kg4, kg5, kg6, kf7, ke8) == true;
}

lem net9_rel_threshold<T>(
    lt: rel_t, c: T,
    x0: T, x1: T, x2: T, x3: T, x4: T, x5: T, x6: T, x7: T, x8: T,
    a0: T, a3: T, a1: T, a7: T, a2: T, a5: T, a4: T, a8: T,
    b0: T, b7: T, b2: T, b4: T, b3: T, b8: T, b5: T, b6: T,
    c0: T, c2: T, c1: T, c3: T, c4: T, c5: T, c7: T, c8: T,
    d1: T, d4: T, d3: T, d6: T, d5: T, d7: T,
    e0: T, e1: T, e2: T, e4: T, e3: T, e5: T, e6: T, e8: T,
    f2: T, f3: T, f4: T, f5: T, f6: T, f7: T,
    g1: T, g2: T, g3: T, g4: T, g5: T, g6: T
)
    req is_swo::<T>(lt) == true &*&
        [_]ce_rel(lt, x0, x3, a0, a3) &*& [_]ce_rel(lt, x1, x7, a1, a7) &*&
        [_]ce_rel(lt, x2, x5, a2, a5) &*& [_]ce_rel(lt, x4, x8, a4, a8) &*&
        [_]ce_rel(lt, a0, a7, b0, b7) &*& [_]ce_rel(lt, a2, a4, b2, b4) &*&
        [_]ce_rel(lt, a3, a8, b3, b8) &*& [_]ce_rel(lt, a5, x6, b5, b6) &*&
        [_]ce_rel(lt, b0, b2, c0, c2) &*& [_]ce_rel(lt, a1, b3, c1, c3) &*&
        [_]ce_rel(lt, b4, b5, c4, c5) &*& [_]ce_rel(lt, b7, b8, c7, c8) &*&
        [_]ce_rel(lt, c1, c4, d1, d4) &*& [_]ce_rel(lt, c3, b6, d3, d6) &*&
        [_]ce_rel(lt, c5, c7, d5, d7) &*&
        [_]ce_rel(lt, c0, d1, e0, e1) &*& [_]ce_rel(lt, c2, d4, e2, e4) &*&
        [_]ce_rel(lt, d3, d5, e3, e5) &*& [_]ce_rel(lt, d6, c8, e6, e8) &*&
        [_]ce_rel(lt, e2, e3, f2, f3) &*& [_]ce_rel(lt, e4, e5, f4, f5) &*&
        [_]ce_rel(lt, e6, d7, f6, f7) &*&
        [_]ce_rel(lt, e1, f2, g1, g2) &*& [_]ce_rel(lt, f3, f4, g3, g4) &*&
        [_]ce_rel(lt, f5, f6, g5, g6);
    ens is_sorted9(
        lt_of(lt, c, e0), lt_of(lt, c, g1), lt_of(lt, c, g2),
        lt_of(lt, c, g3), lt_of(lt, c, g4), lt_of(lt, c, g5),
        lt_of(lt, c, g6), lt_of(lt, c, f7), lt_of(lt, c, e8)
    ) == true;
{
    ce_rel_ble(lt, c, x0, x3, a0, a3);
    ce_rel_ble(lt, c, x1, x7, a1, a7);
    ce_rel_ble(lt, c, x2, x5, a2, a5);
    ce_rel_ble(lt, c, x4, x8, a4, a8);
    net9_l0_to_end(
        lt, c, a0, a1, a2, a3, a4, a5, x6, a7, a8,
        b0, b7, b2, b4, b3, b8, b5, b6,
        c0, c2, c1, c3, c4, c5, c7, c8,
        d1, d4, d3, d6, d5, d7,
        e0, e1, e2, e4, e3, e5, e6, e8,
        f2, f3, f4, f5, f6, f7,
        g1, g2, g3, g4, g5, g6
    );
}

lem net9_rel_sorted<T>(
    lt: rel_t,
    x0: T, x1: T, x2: T, x3: T, x4: T, x5: T, x6: T, x7: T, x8: T,
    a0: T, a3: T, a1: T, a7: T, a2: T, a5: T, a4: T, a8: T,
    b0: T, b7: T, b2: T, b4: T, b3: T, b8: T, b5: T, b6: T,
    c0: T, c2: T, c1: T, c3: T, c4: T, c5: T, c7: T, c8: T,
    d1: T, d4: T, d3: T, d6: T, d5: T, d7: T,
    e0: T, e1: T, e2: T, e4: T, e3: T, e5: T, e6: T, e8: T,
    f2: T, f3: T, f4: T, f5: T, f6: T, f7: T,
    g1: T, g2: T, g3: T, g4: T, g5: T, g6: T
)
    req is_swo::<T>(lt) == true &*&
        [_]ce_rel(lt, x0, x3, a0, a3) &*& [_]ce_rel(lt, x1, x7, a1, a7) &*&
        [_]ce_rel(lt, x2, x5, a2, a5) &*& [_]ce_rel(lt, x4, x8, a4, a8) &*&
        [_]ce_rel(lt, a0, a7, b0, b7) &*& [_]ce_rel(lt, a2, a4, b2, b4) &*&
        [_]ce_rel(lt, a3, a8, b3, b8) &*& [_]ce_rel(lt, a5, x6, b5, b6) &*&
        [_]ce_rel(lt, b0, b2, c0, c2) &*& [_]ce_rel(lt, a1, b3, c1, c3) &*&
        [_]ce_rel(lt, b4, b5, c4, c5) &*& [_]ce_rel(lt, b7, b8, c7, c8) &*&
        [_]ce_rel(lt, c1, c4, d1, d4) &*& [_]ce_rel(lt, c3, b6, d3, d6) &*&
        [_]ce_rel(lt, c5, c7, d5, d7) &*&
        [_]ce_rel(lt, c0, d1, e0, e1) &*& [_]ce_rel(lt, c2, d4, e2, e4) &*&
        [_]ce_rel(lt, d3, d5, e3, e5) &*& [_]ce_rel(lt, d6, c8, e6, e8) &*&
        [_]ce_rel(lt, e2, e3, f2, f3) &*& [_]ce_rel(lt, e4, e5, f4, f5) &*&
        [_]ce_rel(lt, e6, d7, f6, f7) &*&
        [_]ce_rel(lt, e1, f2, g1, g2) &*& [_]ce_rel(lt, f3, f4, g3, g4) &*&
        [_]ce_rel(lt, f5, f6, g5, g6);
    ens is_sorted(lt, [e0, g1, g2, g3, g4, g5, g6, f7, e8]) == true;
{
    net9_rel_threshold(lt, g1, x0, x1, x2, x3, x4, x5, x6, x7, x8, a0, a3, a1, a7, a2, a5, a4, a8, b0, b7, b2, b4, b3, b8, b5, b6, c0, c2, c1, c3, c4, c5, c7, c8, d1, d4, d3, d6, d5, d7, e0, e1, e2, e4, e3, e5, e6, e8, f2, f3, f4, f5, f6, f7, g1, g2, g3, g4, g5, g6); swo_irrefl(lt, g1);
    net9_rel_threshold(lt, g2, x0, x1, x2, x3, x4, x5, x6, x7, x8, a0, a3, a1, a7, a2, a5, a4, a8, b0, b7, b2, b4, b3, b8, b5, b6, c0, c2, c1, c3, c4, c5, c7, c8, d1, d4, d3, d6, d5, d7, e0, e1, e2, e4, e3, e5, e6, e8, f2, f3, f4, f5, f6, f7, g1, g2, g3, g4, g5, g6); swo_irrefl(lt, g2);
    net9_rel_threshold(lt, g3, x0, x1, x2, x3, x4, x5, x6, x7, x8, a0, a3, a1, a7, a2, a5, a4, a8, b0, b7, b2, b4, b3, b8, b5, b6, c0, c2, c1, c3, c4, c5, c7, c8, d1, d4, d3, d6, d5, d7, e0, e1, e2, e4, e3, e5, e6, e8, f2, f3, f4, f5, f6, f7, g1, g2, g3, g4, g5, g6); swo_irrefl(lt, g3);
    net9_rel_threshold(lt, g4, x0, x1, x2, x3, x4, x5, x6, x7, x8, a0, a3, a1, a7, a2, a5, a4, a8, b0, b7, b2, b4, b3, b8, b5, b6, c0, c2, c1, c3, c4, c5, c7, c8, d1, d4, d3, d6, d5, d7, e0, e1, e2, e4, e3, e5, e6, e8, f2, f3, f4, f5, f6, f7, g1, g2, g3, g4, g5, g6); swo_irrefl(lt, g4);
    net9_rel_threshold(lt, g5, x0, x1, x2, x3, x4, x5, x6, x7, x8, a0, a3, a1, a7, a2, a5, a4, a8, b0, b7, b2, b4, b3, b8, b5, b6, c0, c2, c1, c3, c4, c5, c7, c8, d1, d4, d3, d6, d5, d7, e0, e1, e2, e4, e3, e5, e6, e8, f2, f3, f4, f5, f6, f7, g1, g2, g3, g4, g5, g6); swo_irrefl(lt, g5);
    net9_rel_threshold(lt, g6, x0, x1, x2, x3, x4, x5, x6, x7, x8, a0, a3, a1, a7, a2, a5, a4, a8, b0, b7, b2, b4, b3, b8, b5, b6, c0, c2, c1, c3, c4, c5, c7, c8, d1, d4, d3, d6, d5, d7, e0, e1, e2, e4, e3, e5, e6, e8, f2, f3, f4, f5, f6, f7, g1, g2, g3, g4, g5, g6); swo_irrefl(lt, g6);
    net9_rel_threshold(lt, f7, x0, x1, x2, x3, x4, x5, x6, x7, x8, a0, a3, a1, a7, a2, a5, a4, a8, b0, b7, b2, b4, b3, b8, b5, b6, c0, c2, c1, c3, c4, c5, c7, c8, d1, d4, d3, d6, d5, d7, e0, e1, e2, e4, e3, e5, e6, e8, f2, f3, f4, f5, f6, f7, g1, g2, g3, g4, g5, g6); swo_irrefl(lt, f7);
    net9_rel_threshold(lt, e8, x0, x1, x2, x3, x4, x5, x6, x7, x8, a0, a3, a1, a7, a2, a5, a4, a8, b0, b7, b2, b4, b3, b8, b5, b6, c0, c2, c1, c3, c4, c5, c7, c8, d1, d4, d3, d6, d5, d7, e0, e1, e2, e4, e3, e5, e6, e8, f2, f3, f4, f5, f6, f7, g1, g2, g3, g4, g5, g6); swo_irrefl(lt, e8);
}

fix is_sorted13(
    a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, a6: bool,
    a7: bool, a8: bool, a9: bool, a10: bool, a11: bool, a12: bool
) -> bool {
    ble(a0, a1) && ble(a1, a2) && ble(a2, a3) && ble(a3, a4) &&
    ble(a4, a5) && ble(a5, a6) && ble(a6, a7) && ble(a7, a8) &&
    ble(a8, a9) && ble(a9, a10) && ble(a10, a11) && ble(a11, a12)
}

lem net13_l2_to_end<T>(
    lt: rel_t, c: T,
    b0: T, b1: T, b2: T, b3: T, b4: T, y5: T, b6: T, b7: T, b8: T, b9: T, b10: T, b11: T, b12: T,
    c4: T, c6: T, c5: T, c9: T, c8: T, c11: T, c10: T, c12: T,
    d0: T, d5: T, d3: T, d8: T, d4: T, d7: T, d6: T, d11: T, d9: T, d10: T,
    e0: T, e1: T, e2: T, e5: T, e6: T, e9: T, e7: T, e8: T, e10: T, e11: T,
    f1: T, f3: T, f2: T, f4: T, f5: T, f6: T, f9: T, f10: T,
    g1: T, g2: T, g3: T, g4: T, g5: T, g7: T, g6: T, g8: T,
    h2: T, h3: T, h4: T, h5: T, h6: T, h7: T, h8: T, h9: T,
    i3: T, i4: T, i5: T, i6: T
)
    req is_swo::<T>(lt) == true &*&
        ble(lt_of(lt, c, b0), lt_of(lt, c, b4)) == true &*&
        ble(lt_of(lt, c, b0), lt_of(lt, c, b11)) == true &*&
        ble(lt_of(lt, c, b1), lt_of(lt, c, b2)) == true &*&
        ble(lt_of(lt, c, b1), lt_of(lt, c, b3)) == true &*&
        ble(lt_of(lt, c, b1), lt_of(lt, c, b7)) == true &*&
        ble(lt_of(lt, c, b2), lt_of(lt, c, b6)) == true &*&
        ble(lt_of(lt, c, b2), lt_of(lt, c, b8)) == true &*&
        ble(lt_of(lt, c, b3), lt_of(lt, c, b6)) == true &*&
        ble(lt_of(lt, c, b3), lt_of(lt, c, b9)) == true &*&
        ble(lt_of(lt, c, b4), lt_of(lt, c, b12)) == true &*&
        ble(lt_of(lt, c, y5), lt_of(lt, c, b12)) == true &*&
        ble(lt_of(lt, c, b6), lt_of(lt, c, b10)) == true &*&
        ble(lt_of(lt, c, b7), lt_of(lt, c, b8)) == true &*&
        ble(lt_of(lt, c, b7), lt_of(lt, c, b9)) == true &*&
        ble(lt_of(lt, c, b8), lt_of(lt, c, b10)) == true &*&
        ble(lt_of(lt, c, b9), lt_of(lt, c, b10)) == true &*&
        ble(lt_of(lt, c, b11), lt_of(lt, c, b12)) == true &*&
        [_]ce_rel(lt, b4, b6, c4, c6) &*& [_]ce_rel(lt, y5, b9, c5, c9) &*&
        [_]ce_rel(lt, b8, b11, c8, c11) &*& [_]ce_rel(lt, b10, b12, c10, c12) &*&
        [_]ce_rel(lt, b0, c5, d0, d5) &*& [_]ce_rel(lt, b3, c8, d3, d8) &*&
        [_]ce_rel(lt, c4, b7, d4, d7) &*& [_]ce_rel(lt, c6, c11, d6, d11) &*&
        [_]ce_rel(lt, c9, c10, d9, d10) &*&
        [_]ce_rel(lt, d0, b1, e0, e1) &*& [_]ce_rel(lt, b2, d5, e2, e5) &*&
        [_]ce_rel(lt, d6, d9, e6, e9) &*& [_]ce_rel(lt, d7, d8, e7, e8) &*&
        [_]ce_rel(lt, d10, d11, e10, e11) &*&
        [_]ce_rel(lt, e1, d3, f1, f3) &*& [_]ce_rel(lt, e2, d4, f2, f4) &*&
        [_]ce_rel(lt, e5, e6, f5, f6) &*& [_]ce_rel(lt, e9, e10, f9, f10) &*&
        [_]ce_rel(lt, f1, f2, g1, g2) &*& [_]ce_rel(lt, f3, f4, g3, g4) &*&
        [_]ce_rel(lt, f5, e7, g5, g7) &*& [_]ce_rel(lt, f6, e8, g6, g8) &*&
        [_]ce_rel(lt, g2, g3, h2, h3) &*& [_]ce_rel(lt, g4, g5, h4, h5) &*&
        [_]ce_rel(lt, g6, g7, h6, h7) &*& [_]ce_rel(lt, g8, f9, h8, h9) &*&
        [_]ce_rel(lt, h3, h4, i3, i4) &*& [_]ce_rel(lt, h5, h6, i5, i6);
    ens is_sorted13(
        lt_of(lt, c, e0), lt_of(lt, c, g1), lt_of(lt, c, h2),
        lt_of(lt, c, i3), lt_of(lt, c, i4), lt_of(lt, c, i5), lt_of(lt, c, i6),
        lt_of(lt, c, h7), lt_of(lt, c, h8), lt_of(lt, c, h9),
        lt_of(lt, c, f10), lt_of(lt, c, e11), lt_of(lt, c, c12)
    ) == true;
{
    let kb0 = lt_of(lt, c, b0); let kb1 = lt_of(lt, c, b1); let kb2 = lt_of(lt, c, b2);
    let kb3 = lt_of(lt, c, b3); let kb4 = lt_of(lt, c, b4); let ky5 = lt_of(lt, c, y5);
    let kb6 = lt_of(lt, c, b6); let kb7 = lt_of(lt, c, b7); let kb8 = lt_of(lt, c, b8);
    let kb9 = lt_of(lt, c, b9); let kb10 = lt_of(lt, c, b10); let kb11 = lt_of(lt, c, b11);
    let kb12 = lt_of(lt, c, b12);
    if kb1 {} if kb2 {} if kb3 {} if kb6 {} if kb7 {} if kb8 {} if kb9 {} if kb10 {}
    if kb0 {} if kb4 {} if kb11 {} if kb12 {} if ky5 {}
    let pc46 = ce_rel_step(lt, c, b4, b6, c4, c6, kb4, kb6); let kc4 = fst(pc46); let kc6 = snd(pc46);
    let pc59 = ce_rel_step(lt, c, y5, b9, c5, c9, ky5, kb9); let kc5 = fst(pc59); let kc9 = snd(pc59);
    let pc811 = ce_rel_step(lt, c, b8, b11, c8, c11, kb8, kb11); let kc8 = fst(pc811); let kc11 = snd(pc811);
    let pc1012 = ce_rel_step(lt, c, b10, b12, c10, c12, kb10, kb12); let kc10 = fst(pc1012); let kc12 = snd(pc1012);
    let pd05 = ce_rel_step(lt, c, b0, c5, d0, d5, kb0, kc5); let kd0 = fst(pd05); let kd5 = snd(pd05);
    let pd38 = ce_rel_step(lt, c, b3, c8, d3, d8, kb3, kc8); let kd3 = fst(pd38); let kd8 = snd(pd38);
    let pd47 = ce_rel_step(lt, c, c4, b7, d4, d7, kc4, kb7); let kd4 = fst(pd47); let kd7 = snd(pd47);
    let pd611 = ce_rel_step(lt, c, c6, c11, d6, d11, kc6, kc11); let kd6 = fst(pd611); let kd11 = snd(pd611);
    let pd910 = ce_rel_step(lt, c, c9, c10, d9, d10, kc9, kc10); let kd9 = fst(pd910); let kd10 = snd(pd910);
    let pe01 = ce_rel_step(lt, c, d0, b1, e0, e1, kd0, kb1); let ke0 = fst(pe01); let ke1 = snd(pe01);
    let pe25 = ce_rel_step(lt, c, b2, d5, e2, e5, kb2, kd5); let ke2 = fst(pe25); let ke5 = snd(pe25);
    let pe69 = ce_rel_step(lt, c, d6, d9, e6, e9, kd6, kd9); let ke6 = fst(pe69); let ke9 = snd(pe69);
    let pe78 = ce_rel_step(lt, c, d7, d8, e7, e8, kd7, kd8); let ke7 = fst(pe78); let ke8 = snd(pe78);
    let pe1011 = ce_rel_step(lt, c, d10, d11, e10, e11, kd10, kd11); let ke10 = fst(pe1011); let ke11 = snd(pe1011);
    let pf13 = ce_rel_step(lt, c, e1, d3, f1, f3, ke1, kd3); let kf1 = fst(pf13); let kf3 = snd(pf13);
    let pf24 = ce_rel_step(lt, c, e2, d4, f2, f4, ke2, kd4); let kf2 = fst(pf24); let kf4 = snd(pf24);
    let pf56 = ce_rel_step(lt, c, e5, e6, f5, f6, ke5, ke6); let kf5 = fst(pf56); let kf6 = snd(pf56);
    let pf910 = ce_rel_step(lt, c, e9, e10, f9, f10, ke9, ke10); let kf9 = fst(pf910); let kf10 = snd(pf910);
    let pg12 = ce_rel_step(lt, c, f1, f2, g1, g2, kf1, kf2); let kg1 = fst(pg12); let kg2 = snd(pg12);
    let pg34 = ce_rel_step(lt, c, f3, f4, g3, g4, kf3, kf4); let kg3 = fst(pg34); let kg4 = snd(pg34);
    let pg57 = ce_rel_step(lt, c, f5, e7, g5, g7, kf5, ke7); let kg5 = fst(pg57); let kg7 = snd(pg57);
    let pg68 = ce_rel_step(lt, c, f6, e8, g6, g8, kf6, ke8); let kg6 = fst(pg68); let kg8 = snd(pg68);
    let ph23 = ce_rel_step(lt, c, g2, g3, h2, h3, kg2, kg3); let kh2 = fst(ph23); let kh3 = snd(ph23);
    let ph45 = ce_rel_step(lt, c, g4, g5, h4, h5, kg4, kg5); let kh4 = fst(ph45); let kh5 = snd(ph45);
    let ph67 = ce_rel_step(lt, c, g6, g7, h6, h7, kg6, kg7); let kh6 = fst(ph67); let kh7 = snd(ph67);
    let ph89 = ce_rel_step(lt, c, g8, f9, h8, h9, kg8, kf9); let kh8 = fst(ph89); let kh9 = snd(ph89);
    let pi34 = ce_rel_step(lt, c, h3, h4, i3, i4, kh3, kh4); let ki3 = fst(pi34); let ki4 = snd(pi34);
    let pi56 = ce_rel_step(lt, c, h5, h6, i5, i6, kh5, kh6); let ki5 = fst(pi56); let ki6 = snd(pi56);
    assert is_sorted13(ke0, kg1, kh2, ki3, ki4, ki5, ki6, kh7, kh8, kh9, kf10, ke11, kc12) == true;
}

lem net13_rel_threshold<T>(
    lt: rel_t, c: T,
    x0: T, x1: T, x2: T, x3: T, x4: T, x5: T, x6: T, x7: T, x8: T, x9: T, x10: T, x11: T, x12: T,
    y0: T, y12: T, y1: T, y10: T, y2: T, y9: T, y3: T, y7: T, y5: T, y11: T, y6: T, y8: T,
    a1: T, a6: T, a2: T, a3: T, a4: T, a11: T, a7: T, a9: T, a8: T, a10: T,
    b0: T, b4: T, b1: T, b2: T, b3: T, b6: T, b7: T, b8: T, b9: T, b10: T, b11: T, b12: T,
    c4: T, c6: T, c5: T, c9: T, c8: T, c11: T, c10: T, c12: T,
    d0: T, d5: T, d3: T, d8: T, d4: T, d7: T, d6: T, d11: T, d9: T, d10: T,
    e0: T, e1: T, e2: T, e5: T, e6: T, e9: T, e7: T, e8: T, e10: T, e11: T,
    f1: T, f3: T, f2: T, f4: T, f5: T, f6: T, f9: T, f10: T,
    g1: T, g2: T, g3: T, g4: T, g5: T, g7: T, g6: T, g8: T,
    h2: T, h3: T, h4: T, h5: T, h6: T, h7: T, h8: T, h9: T,
    i3: T, i4: T, i5: T, i6: T
)
    req is_swo::<T>(lt) == true &*&
        [_]ce_rel(lt, x0, x12, y0, y12) &*& [_]ce_rel(lt, x1, x10, y1, y10) &*&
        [_]ce_rel(lt, x2, x9, y2, y9) &*& [_]ce_rel(lt, x3, x7, y3, y7) &*&
        [_]ce_rel(lt, x5, x11, y5, y11) &*& [_]ce_rel(lt, x6, x8, y6, y8) &*&
        [_]ce_rel(lt, y1, y6, a1, a6) &*& [_]ce_rel(lt, y2, y3, a2, a3) &*&
        [_]ce_rel(lt, x4, y11, a4, a11) &*& [_]ce_rel(lt, y7, y9, a7, a9) &*&
        [_]ce_rel(lt, y8, y10, a8, a10) &*&
        [_]ce_rel(lt, y0, a4, b0, b4) &*& [_]ce_rel(lt, a1, a2, b1, b2) &*&
        [_]ce_rel(lt, a3, a6, b3, b6) &*& [_]ce_rel(lt, a7, a8, b7, b8) &*&
        [_]ce_rel(lt, a9, a10, b9, b10) &*& [_]ce_rel(lt, a11, y12, b11, b12) &*&
        [_]ce_rel(lt, b4, b6, c4, c6) &*& [_]ce_rel(lt, y5, b9, c5, c9) &*&
        [_]ce_rel(lt, b8, b11, c8, c11) &*& [_]ce_rel(lt, b10, b12, c10, c12) &*&
        [_]ce_rel(lt, b0, c5, d0, d5) &*& [_]ce_rel(lt, b3, c8, d3, d8) &*&
        [_]ce_rel(lt, c4, b7, d4, d7) &*& [_]ce_rel(lt, c6, c11, d6, d11) &*&
        [_]ce_rel(lt, c9, c10, d9, d10) &*&
        [_]ce_rel(lt, d0, b1, e0, e1) &*& [_]ce_rel(lt, b2, d5, e2, e5) &*&
        [_]ce_rel(lt, d6, d9, e6, e9) &*& [_]ce_rel(lt, d7, d8, e7, e8) &*&
        [_]ce_rel(lt, d10, d11, e10, e11) &*&
        [_]ce_rel(lt, e1, d3, f1, f3) &*& [_]ce_rel(lt, e2, d4, f2, f4) &*&
        [_]ce_rel(lt, e5, e6, f5, f6) &*& [_]ce_rel(lt, e9, e10, f9, f10) &*&
        [_]ce_rel(lt, f1, f2, g1, g2) &*& [_]ce_rel(lt, f3, f4, g3, g4) &*&
        [_]ce_rel(lt, f5, e7, g5, g7) &*& [_]ce_rel(lt, f6, e8, g6, g8) &*&
        [_]ce_rel(lt, g2, g3, h2, h3) &*& [_]ce_rel(lt, g4, g5, h4, h5) &*&
        [_]ce_rel(lt, g6, g7, h6, h7) &*& [_]ce_rel(lt, g8, f9, h8, h9) &*&
        [_]ce_rel(lt, h3, h4, i3, i4) &*& [_]ce_rel(lt, h5, h6, i5, i6);
    ens is_sorted13(
        lt_of(lt, c, e0), lt_of(lt, c, g1), lt_of(lt, c, h2),
        lt_of(lt, c, i3), lt_of(lt, c, i4), lt_of(lt, c, i5), lt_of(lt, c, i6),
        lt_of(lt, c, h7), lt_of(lt, c, h8), lt_of(lt, c, h9),
        lt_of(lt, c, f10), lt_of(lt, c, e11), lt_of(lt, c, c12)
    ) == true;
{
    // L0 Hasse facts
    ce_rel_ble(lt, c, x0, x12, y0, y12);
    ce_rel_ble(lt, c, x1, x10, y1, y10);
    ce_rel_ble(lt, c, x2, x9, y2, y9);
    ce_rel_ble(lt, c, x3, x7, y3, y7);
    ce_rel_ble(lt, c, x5, x11, y5, y11);
    ce_rel_ble(lt, c, x6, x8, y6, y8);
    // L1 Hasse facts: (0,12), (1,6), (1,8), (2,3), (2,7), (3,9), (4,11), (5,11), (6,10), (7,9), (8,10)
    ce_rel_ble(lt, c, y1, y6, a1, a6);
    ce_rel_ble(lt, c, y2, y3, a2, a3);
    ce_rel_ble(lt, c, x4, y11, a4, a11);
    ce_rel_ble(lt, c, y7, y9, a7, a9);
    ce_rel_ble(lt, c, y8, y10, a8, a10);
    // Cross-gate monotonicity for L1: (y1<=y10, y6<=y8) => a1<=a8, a6<=a10; (y2<=y9, y3<=y7) => a2<=a7, a3<=a9
    ce_rel_mono_swap(lt, c, y1, y6, a1, a6, y8, y10, a8, a10);
    ce_rel_mono_swap(lt, c, y2, y3, a2, a3, y7, y9, a7, a9);
    ble_trans(lt_of(lt, c, y5), lt_of(lt, c, y11), lt_of(lt, c, a11));
    // L2 Hasse facts: (0,4),(0,11),(1,2),(1,3),(1,7),(2,6),(2,8),(3,6),(3,9),(4,12),(5,12),(6,10),(7,8),(7,9),(8,10),(9,10),(11,12)
    ce_rel_ble(lt, c, y0, a4, b0, b4);
    ce_rel_ble(lt, c, a1, a2, b1, b2);
    ce_rel_ble(lt, c, a3, a6, b3, b6);
    ce_rel_ble(lt, c, a7, a8, b7, b8);
    ce_rel_ble(lt, c, a9, a10, b9, b10);
    ce_rel_ble(lt, c, a11, y12, b11, b12);
    ce_rel_mono_swap(lt, c, y0, a4, b0, b4, a11, y12, b11, b12);
    ce_rel_mono_swap(lt, c, a1, a2, b1, b2, a3, a6, b3, b6);
    ce_rel_mono_swap(lt, c, a1, a2, b1, b2, a7, a8, b7, b8);
    ce_rel_mono(lt, c, a3, a6, b3, b6, a9, a10, b9, b10);
    ce_rel_mono(lt, c, a7, a8, b7, b8, a9, a10, b9, b10);
    ble_trans(lt_of(lt, c, y5), lt_of(lt, c, a11), lt_of(lt, c, b12));
    net13_l2_to_end(
        lt, c, b0, b1, b2, b3, b4, y5, b6, b7, b8, b9, b10, b11, b12,
        c4, c6, c5, c9, c8, c11, c10, c12,
        d0, d5, d3, d8, d4, d7, d6, d11, d9, d10,
        e0, e1, e2, e5, e6, e9, e7, e8, e10, e11,
        f1, f3, f2, f4, f5, f6, f9, f10,
        g1, g2, g3, g4, g5, g7, g6, g8,
        h2, h3, h4, h5, h6, h7, h8, h9,
        i3, i4, i5, i6
    );
}

lem net13_rel_sorted<T>(
    lt: rel_t,
    x0: T, x1: T, x2: T, x3: T, x4: T, x5: T, x6: T, x7: T, x8: T, x9: T, x10: T, x11: T, x12: T,
    y0: T, y12: T, y1: T, y10: T, y2: T, y9: T, y3: T, y7: T, y5: T, y11: T, y6: T, y8: T,
    a1: T, a6: T, a2: T, a3: T, a4: T, a11: T, a7: T, a9: T, a8: T, a10: T,
    b0: T, b4: T, b1: T, b2: T, b3: T, b6: T, b7: T, b8: T, b9: T, b10: T, b11: T, b12: T,
    c4: T, c6: T, c5: T, c9: T, c8: T, c11: T, c10: T, c12: T,
    d0: T, d5: T, d3: T, d8: T, d4: T, d7: T, d6: T, d11: T, d9: T, d10: T,
    e0: T, e1: T, e2: T, e5: T, e6: T, e9: T, e7: T, e8: T, e10: T, e11: T,
    f1: T, f3: T, f2: T, f4: T, f5: T, f6: T, f9: T, f10: T,
    g1: T, g2: T, g3: T, g4: T, g5: T, g7: T, g6: T, g8: T,
    h2: T, h3: T, h4: T, h5: T, h6: T, h7: T, h8: T, h9: T,
    i3: T, i4: T, i5: T, i6: T
)
    req is_swo::<T>(lt) == true &*&
        [_]ce_rel(lt, x0, x12, y0, y12) &*& [_]ce_rel(lt, x1, x10, y1, y10) &*&
        [_]ce_rel(lt, x2, x9, y2, y9) &*& [_]ce_rel(lt, x3, x7, y3, y7) &*&
        [_]ce_rel(lt, x5, x11, y5, y11) &*& [_]ce_rel(lt, x6, x8, y6, y8) &*&
        [_]ce_rel(lt, y1, y6, a1, a6) &*& [_]ce_rel(lt, y2, y3, a2, a3) &*&
        [_]ce_rel(lt, x4, y11, a4, a11) &*& [_]ce_rel(lt, y7, y9, a7, a9) &*&
        [_]ce_rel(lt, y8, y10, a8, a10) &*&
        [_]ce_rel(lt, y0, a4, b0, b4) &*& [_]ce_rel(lt, a1, a2, b1, b2) &*&
        [_]ce_rel(lt, a3, a6, b3, b6) &*& [_]ce_rel(lt, a7, a8, b7, b8) &*&
        [_]ce_rel(lt, a9, a10, b9, b10) &*& [_]ce_rel(lt, a11, y12, b11, b12) &*&
        [_]ce_rel(lt, b4, b6, c4, c6) &*& [_]ce_rel(lt, y5, b9, c5, c9) &*&
        [_]ce_rel(lt, b8, b11, c8, c11) &*& [_]ce_rel(lt, b10, b12, c10, c12) &*&
        [_]ce_rel(lt, b0, c5, d0, d5) &*& [_]ce_rel(lt, b3, c8, d3, d8) &*&
        [_]ce_rel(lt, c4, b7, d4, d7) &*& [_]ce_rel(lt, c6, c11, d6, d11) &*&
        [_]ce_rel(lt, c9, c10, d9, d10) &*&
        [_]ce_rel(lt, d0, b1, e0, e1) &*& [_]ce_rel(lt, b2, d5, e2, e5) &*&
        [_]ce_rel(lt, d6, d9, e6, e9) &*& [_]ce_rel(lt, d7, d8, e7, e8) &*&
        [_]ce_rel(lt, d10, d11, e10, e11) &*&
        [_]ce_rel(lt, e1, d3, f1, f3) &*& [_]ce_rel(lt, e2, d4, f2, f4) &*&
        [_]ce_rel(lt, e5, e6, f5, f6) &*& [_]ce_rel(lt, e9, e10, f9, f10) &*&
        [_]ce_rel(lt, f1, f2, g1, g2) &*& [_]ce_rel(lt, f3, f4, g3, g4) &*&
        [_]ce_rel(lt, f5, e7, g5, g7) &*& [_]ce_rel(lt, f6, e8, g6, g8) &*&
        [_]ce_rel(lt, g2, g3, h2, h3) &*& [_]ce_rel(lt, g4, g5, h4, h5) &*&
        [_]ce_rel(lt, g6, g7, h6, h7) &*& [_]ce_rel(lt, g8, f9, h8, h9) &*&
        [_]ce_rel(lt, h3, h4, i3, i4) &*& [_]ce_rel(lt, h5, h6, i5, i6);
    ens is_sorted(lt, [e0, g1, h2, i3, i4, i5, i6, h7, h8, h9, f10, e11, c12]) == true;
{
    net13_rel_threshold(lt, g1, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, g1);
    net13_rel_threshold(lt, h2, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, h2);
    net13_rel_threshold(lt, i3, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, i3);
    net13_rel_threshold(lt, i4, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, i4);
    net13_rel_threshold(lt, i5, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, i5);
    net13_rel_threshold(lt, i6, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, i6);
    net13_rel_threshold(lt, h7, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, h7);
    net13_rel_threshold(lt, h8, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, h8);
    net13_rel_threshold(lt, h9, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, h9);
    net13_rel_threshold(lt, f10, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, f10);
    net13_rel_threshold(lt, e11, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, e11);
    net13_rel_threshold(lt, c12, x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, y0, y12, y1, y10, y2, y9, y3, y7, y5, y11, y6, y8, a1, a6, a2, a3, a4, a11, a7, a9, a8, a10, b0, b4, b1, b2, b3, b6, b7, b8, b9, b10, b11, b12, c4, c6, c5, c9, c8, c11, c10, c12, d0, d5, d3, d8, d4, d7, d6, d11, d9, d10, e0, e1, e2, e5, e6, e9, e7, e8, e10, e11, f1, f3, f2, f4, f5, f6, f9, f10, g1, g2, g3, g4, g5, g7, g6, g8, h2, h3, h4, h5, h6, h7, h8, h9, i3, i4, i5, i6); swo_irrefl(lt, c12);
}

// ============================================================================
// 7. Array Split/Join & Element Access Helpers
// ============================================================================

lem array_get_elem<T>(p: *T, n: usize, i: usize)
    req [?f]p[..n] |-> ?vs &*& 0 <= i &*& i < n;
    ens [f]p[..i] |-> take(i, vs) &*&
        [f](*(p + i) |-> nth(i, vs)) &*&
        [f](p + i + 1)[..n - i - 1] |-> drop(i + 1, vs);
{
    array_split(p, i);
    open array(p + i, n - i, drop(i, vs));
    drop_n_plus_one(i, vs);
}

lem array_put_elem<T>(p: *T, n: usize, i: usize, v: T)
    req [?f]p[..i] |-> ?pre &*& [f](*(p + i) |-> v) &*& [f](p + i + 1)[..n - i - 1] |-> ?suf &*&
        0 <= i &*& i < n;
    ens [f]p[..n] |-> append(pre, cons(v, suf));
{
    close [f]array(p + i, n - i, cons(v, suf));
    array_join(p);
}

lem array_append_exact<T>(p: *T, n1: usize, n2: usize)
    req p[..n1] |-> ?xs &*& (p + n1)[..n2] |-> ?ys;
    ens p[..n1 + n2] |-> append(xs, ys);
{
    if n1 == 0 {
        open array(p, 0, xs);
    } else {
        open array(p, n1, xs);
        array_append_exact(p + 1, n1 - 1, n2);
        close array(p, n1 + n2, cons(head(xs), append(tail(xs), ys)));
    }
}

lem array_to_array_n<T>(p: *T, n: usize)
    req p[..n] |-> ?xs;
    ens p[..n] |-> _;
{
    if n == 0 {
        open array(p, 0, xs);
        close array_(p, 0, nil);
    } else {
        open array(p, n, xs);
        open points_to(p, _);
        array_to_array_n(p + 1, n - 1);
        close array_(p, n, _);
    }
}

lem array__append_exact<T>(p: *T, n1: usize, n2: usize)
    req p[..n1] |-> _ &*& (p + n1)[..n2] |-> _;
    ens p[..n1 + n2] |-> _;
{
    if n1 == 0 {
        open array_(p, 0, _);
    } else {
        open array_(p, n1, _);
        array__append_exact(p + 1, n1 - 1, n2);
        close array_(p, n1 + n2, _);
    }
}

lem array__snoc<T>(p: *T, n: usize)
    req p[..n] |-> _ &*& points_to_(p + n, _);
    ens p[..n + 1] |-> _;
{
    if n == 0 {
        open array_(p, 0, _);
        points_to__limits(p);
        close array_(p + 1, 0, nil);
        close array_(p, 1, _);
    } else {
        open array_(p, n, _);
        array__snoc(p + 1, n - 1);
        close array_(p, n + 1, _);
    }
}

lem array_snoc<T>(p: *T, n: usize, v: T)
    req p[..n] |-> ?xs &*& *(p + n) |-> v;
    ens p[..n + 1] |-> append(xs, [v]);
{
    if n == 0 {
        open array(p, 0, xs);
        points_to_limits(p);
        close array(p + 1, 0, nil);
        close array(p, 1, [v]);
    } else {
        open array(p, n, xs);
        array_snoc(p + 1, n - 1, v);
        close array(p, n + 1, cons(head(xs), append(tail(xs), [v])));
    }
}

lem open_mu_array<T>(p: *std::mem::MaybeUninit<T>, n: usize)
    req p[..n] |-> ?ms;
    ens (p as *T)[..n] |-> _;
{
    if n == 0 {
        open array(p, 0, ms);
        close array_(p as *T, 0, nil);
    } else {
        open array(p, n, ms);
        std::mem::open_MaybeUninit(p);
        open_mu_array(p + 1, n - 1);
        close array_(p as *T, n, _);
    }
}

lem list_eq_9<T>(xs: list<T>)
    req length(xs) == 9;
    ens xs == [nth(0, xs), nth(1, xs), nth(2, xs), nth(3, xs), nth(4, xs), nth(5, xs), nth(6, xs), nth(7, xs), nth(8, xs)];
{
    match xs { nil => {} cons(v0, r1) => {
    match r1 { nil => {} cons(v1, r2) => {
    match r2 { nil => {} cons(v2, r3) => {
    match r3 { nil => {} cons(v3, r4) => {
    match r4 { nil => {} cons(v4, r5) => {
    match r5 { nil => {} cons(v5, r6) => {
    match r6 { nil => {} cons(v6, r7) => {
    match r7 { nil => {} cons(v7, r8) => {
    match r8 { nil => {} cons(v8, r9) => {
    match r9 { nil => {} cons(u, ur) => {} }
    }}}}}}}}}}}}}}}}}}
}

lem list_eq_13<T>(xs: list<T>)
    req length(xs) == 13;
    ens xs == [nth(0, xs), nth(1, xs), nth(2, xs), nth(3, xs), nth(4, xs), nth(5, xs), nth(6, xs), nth(7, xs), nth(8, xs), nth(9, xs), nth(10, xs), nth(11, xs), nth(12, xs)];
{
    match xs { nil => {} cons(v0, r1) => {
    match r1 { nil => {} cons(v1, r2) => {
    match r2 { nil => {} cons(v2, r3) => {
    match r3 { nil => {} cons(v3, r4) => {
    match r4 { nil => {} cons(v4, r5) => {
    match r5 { nil => {} cons(v5, r6) => {
    match r6 { nil => {} cons(v6, r7) => {
    match r7 { nil => {} cons(v7, r8) => {
    match r8 { nil => {} cons(v8, r9) => {
    match r9 { nil => {} cons(v9, r10) => {
    match r10 { nil => {} cons(v10, r11) => {
    match r11 { nil => {} cons(v11, r12) => {
    match r12 { nil => {} cons(v12, r13) => {
    match r13 { nil => {} cons(u, ur) => {} }
    }}}}}}}}}}}}}}}}}}}}}}}}}}
}

lem array_valid_ptr<T>(p: *T)
    req [?f]p[..?n] |-> ?vs &*& n >= 1;
    ens [f]p[..n] |-> vs &*& p != 0 &*& p as usize % std::mem::align_of::<T>() == 0 &*&
        n * std::mem::size_of::<T>() <= isize::MAX;
{
    open array(p, n, vs);
    points_to_limits(p);
    open points_to(p, ?v0);
    to_u8s_(p);
    from_u8s_(p);
    close [f]points_to(p, v0);
    close [f]array(p, n, vs);
}

lem array__valid_ptr<T>(p: *T)
    req [?f]array_(p, ?n, ?vs) &*& n >= 1;
    ens [f]array_(p, n, vs) &*& p != 0 &*& p as usize % std::mem::align_of::<T>() == 0 &*&
        n * std::mem::size_of::<T>() <= isize::MAX;
{
    open array_(p, n, vs);
    points_to__limits(p);
    to_u8s_(p);
    from_u8s_(p);
    close [f]array_(p, n, vs);
}

lem points_to_to_array1<T>(p: *T)
    req [?f](*p |-> ?v);
    ens [f]array(p, 1, [v]);
{
    points_to_limits(p);
    close [f]array(p + 1, 0, nil);
    close [f]array(p, 1, [v]);
}

lem array1_to_points_to<T>(p: *T)
    req [?f]array(p, 1, cons(?v, nil));
    ens [f](*p |-> v);
{
    open [f]array(p, 1, cons(v, nil));
    open [f]array(p + 1, 0, _);
}

lem points_to__to_array_1<T>(p: *T)
    req [?f]points_to_(p, ?v);
    ens [f]array_(p, 1, [v]);
{
    points_to__limits(p);
    close [f]array_(p + 1, 0, nil);
    close [f]array_(p, 1, [v]);
}

lem array_1_to_points_to_<T>(p: *T)
    req [?f]array_(p, 1, ?vs);
    ens [f]points_to_(p, head(vs));
{
    open [f]array_(p, 1, vs);
    open [f]array_(p + 1, 0, _);
}

lem foreach_own_split<T>(t: thread_id_t, xs: list<T>, k: i32)
    req foreach(xs, own::<T>(t)) &*& 0 <= k &*& k <= length(xs);
    ens foreach(take(k, xs), own::<T>(t)) &*& foreach(drop(k, xs), own::<T>(t));
{
    match xs {
        nil => { close foreach(nil, own::<T>(t)); }
        cons(h, tl) => {
            if k == 0 {
                close foreach(nil, own::<T>(t));
            } else {
                open foreach(xs, own::<T>(t));
                foreach_own_split(t, tl, k - 1);
                close foreach(cons(h, take(k - 1, tl)), own::<T>(t));
            }
        }
    }
}

lem foreach_own_join<T>(t: thread_id_t, xs: list<T>, ys: list<T>)
    req foreach(xs, own::<T>(t)) &*& foreach(ys, own::<T>(t));
    ens foreach(append(xs, ys), own::<T>(t));
{
    match xs {
        nil => { open foreach(nil, own::<T>(t)); }
        cons(h, tl) => {
            open foreach(xs, own::<T>(t));
            foreach_own_join(t, tl, ys);
            close foreach(cons(h, append(tl, ys)), own::<T>(t));
        }
    }
}

lem foreach_own_get_elem<T>(t: thread_id_t, xs: list<T>, i: i32)
    req foreach(xs, own::<T>(t)) &*& 0 <= i &*& i < length(xs);
    ens foreach(take(i, xs), own::<T>(t)) &*& <T>.own(t, nth(i, xs)) &*& foreach(drop(i + 1, xs), own::<T>(t));
{
    foreach_own_split(t, xs, i);
    drop_n_plus_one(i, xs);
    open foreach(drop(i, xs), own::<T>(t));
    open own::<T>(t)(nth(i, xs));
}

lem foreach_own_put_elem<T>(t: thread_id_t, pre: list<T>, v: T, suf: list<T>)
    req foreach(pre, own::<T>(t)) &*& <T>.own(t, v) &*& foreach(suf, own::<T>(t));
    ens foreach(append(pre, cons(v, suf)), own::<T>(t));
{
    close own::<T>(t)(v);
    close foreach(cons(v, suf), own::<T>(t));
    foreach_own_join(t, pre, cons(v, suf));
}

lem foreach_own_remove<T>(t: thread_id_t, xs: list<T>, x: T)
    req foreach(xs, own::<T>(t)) &*& mem_list(x, xs) == true;
    ens <T>.own(t, x) &*& foreach(remove(x, xs), own::<T>(t));
{
    match xs {
        nil => {}
        cons(h, tl) => {
            open foreach(xs, own::<T>(t));
            if h == x {
                open own::<T>(t)(h);
            } else {
                foreach_own_remove(t, tl, x);
                close foreach(cons(h, remove(x, tl)), own::<T>(t));
            }
        }
    }
}

lem is_perm_foreach_own<T>(t: thread_id_t, ys: list<T>, xs: list<T>)
    req is_perm(ys, xs) == true &*& foreach(xs, own::<T>(t));
    ens foreach(ys, own::<T>(t));
{
    match ys {
        nil => {
            is_perm_length(ys, xs);
            match xs { nil => {} cons(h, tl) => {} }
        }
        cons(h, tl) => {
            foreach_own_remove(t, xs, h);
            is_perm_foreach_own(t, tl, remove(h, xs));
            close own::<T>(t)(h);
            close foreach(ys, own::<T>(t));
        }
    }
}

// ============================================================================
// 8. Algorithm-Specific Correctness Lemmas (`sort4_stable`, `bidirectional_merge`)
// ============================================================================

fix sort4_stage3<T>(lt: rel_t, mn: T, ul: T, ur: T, mx: T) -> list<T> {
    if lt_of(lt, ur, ul) { [mn, ur, ul, mx] } else { [mn, ul, ur, mx] }
}
fix sort4_stage2<T>(lt: rel_t, a: T, b: T, c: T, d: T) -> list<T> {
    sort4_stage3(
        lt,
        if lt_of(lt, c, a) { c } else { a },
        if lt_of(lt, c, a) { a } else { if lt_of(lt, d, b) { c } else { b } },
        if lt_of(lt, d, b) { d } else { if lt_of(lt, c, a) { b } else { c } },
        if lt_of(lt, d, b) { b } else { d }
    )
}
fix sort4_out<T>(lt: rel_t, x0: T, x1: T, x2: T, x3: T) -> list<T> {
    sort4_stage2(
        lt,
        if lt_of(lt, x1, x0) { x1 } else { x0 },
        if lt_of(lt, x1, x0) { x0 } else { x1 },
        if lt_of(lt, x3, x2) { x3 } else { x2 },
        if lt_of(lt, x3, x2) { x2 } else { x3 }
    )
}

lem sort4_correct<T>(lt: rel_t, x0: T, x1: T, x2: T, x3: T)
    req is_swo::<T>(lt) == true;
    ens is_perm(sort4_out(lt, x0, x1, x2, x3), [x0, x1, x2, x3]) == true &*&
        is_sorted(lt, sort4_out(lt, x0, x1, x2, x3)) == true;
{
    let c1 = lt_of(lt, x1, x0);
    let c2 = lt_of(lt, x3, x2);
    let a = if c1 { x1 } else { x0 };
    let b = if c1 { x0 } else { x1 };
    let c = if c2 { x3 } else { x2 };
    let d = if c2 { x2 } else { x3 };
    if c1 { swo_asym(lt, x1, x0); }
    if c2 { swo_asym(lt, x3, x2); }
    // Now !lt(b, a) and !lt(d, c), and [a, b] ~ [x0, x1], [c, d] ~ [x2, x3].
    if c1 { is_perm_swap_head(x1, x0, nil); } else { is_perm_refl([x0, x1]); }
    if c2 { is_perm_swap_head(x3, x2, nil); } else { is_perm_refl([x2, x3]); }
    is_perm_append([a, b], [x0, x1], [c, d], [x2, x3]);
    let c3 = lt_of(lt, c, a);
    let c4 = lt_of(lt, d, b);
    let mn = if c3 { c } else { a };
    let mx = if c4 { b } else { d };
    let ul = if c3 { a } else { if c4 { c } else { b } };
    let ur = if c4 { d } else { if c3 { b } else { c } };
    let c5 = lt_of(lt, ur, ul);
    let lo = if c5 { ur } else { ul };
    let hi = if c5 { ul } else { ur };
    if c5 { swo_asym(lt, ur, ul); }
    // Permutation: [mn, ul, ur, mx] is a permutation of [a, b, c, d].
    if !c3 && !c4 {
        // mn=a, ul=b, ur=c, mx=d -> [a, b, c, d]
        is_perm_refl([a, b, c, d]);
        // Order: !lt(b, a), !lt(c, a), !lt(d, b), !lt(d, c)
    } else if !c3 && c4 {
        // mn=a, ul=c, ur=d, mx=b -> [a, c, d, b] ~ [a, b, c, d]
        swo_asym(lt, d, b);
        swo_neg_trans(lt, d, c, a);
        is_perm_cons_mid([c, d], b, nil);
        is_perm_symm([b, c, d], [c, d, b]);
        is_perm_refl([a]);
        is_perm_append([a], [a], [c, d, b], [b, c, d]);
    } else if c3 && !c4 {
        // mn=c, ul=a, ur=b, mx=d -> [c, a, b, d] ~ [a, b, c, d]
        swo_asym(lt, c, a);
        swo_neg_trans(lt, b, a, c);
        swo_neg_trans(lt, d, b, a);
        is_perm_cons_mid([a, b], c, [d]);
    } else {
        // c3 && c4: mn=c, ul=a, ur=d, mx=b -> [c, a, d, b] ~ [a, b, c, d]
        swo_asym(lt, c, a);
        swo_asym(lt, d, b);
        swo_neg_trans(lt, b, d, c);
        is_perm_swap_head(d, b, nil);
        is_perm_refl([a]);
        is_perm_append([a], [a], [d, b], [b, d]);
        is_perm_cons_mid([a, b], c, [d]);
        is_perm_refl([c]);
        is_perm_append([c], [c], [a, d, b], [a, b, d]);
        is_perm_trans([c, a, d, b], [c, a, b, d], [a, b, c, d]);
    }
    if c5 {
        is_perm_swap_head(ur, ul, [mx]);
        is_perm_refl([mn]);
        is_perm_append([mn], [mn], [ur, ul, mx], [ul, ur, mx]);
        is_perm_trans([mn, lo, hi, mx], [mn, ul, ur, mx], [a, b, c, d]);
    }
    is_perm_trans([mn, lo, hi, mx], [a, b, c, d], [x0, x1, x2, x3]);
}

lem bimerge_finish_even<T>(
    lt: rel_t, l_xs: list<T>, r_xs: list<T>,
    up_out: list<T>, dn_out: list<T>,
    l: i32, r: i32, lr: i32, rr: i32
)
    req is_swo::<T>(lt) == true &*&
        is_sorted(lt, l_xs) == true &*& is_sorted(lt, r_xs) == true &*&
        length(l_xs) == length(r_xs) &*& length(l_xs) >= 1 &*&
        0 <= l &*& l <= length(l_xs) &*& 0 <= r &*& r <= length(r_xs) &*& l + r == length(l_xs) &*&
        0 <= lr &*& lr <= length(l_xs) &*& 0 <= rr &*& rr <= length(r_xs) &*& lr + rr == length(l_xs) &*&
        is_perm(up_out, append(take(l, l_xs), take(r, r_xs))) == true &*&
        is_perm(dn_out, append(drop(length(l_xs) - lr, l_xs), drop(length(r_xs) - rr, r_xs))) == true &*&
        is_sorted(lt, up_out) == true &*& is_sorted(lt, dn_out) == true &*&
        (up_out == nil || l == length(l_xs) || lt_of(lt, nth(l, l_xs), nth(length(up_out) - 1, up_out)) == false) &*&
        (up_out == nil || r == length(r_xs) || lt_of(lt, nth(r, r_xs), nth(length(up_out) - 1, up_out)) == false) &*&
        (dn_out == nil || lr == length(l_xs) || lt_of(lt, head(dn_out), nth(length(l_xs) - 1 - lr, l_xs)) == false) &*&
        (dn_out == nil || rr == length(r_xs) || lt_of(lt, head(dn_out), nth(length(r_xs) - 1 - rr, r_xs)) == false) &*&
        (l == 0 || r == length(r_xs) || lt_of(lt, nth(r, r_xs), nth(l - 1, l_xs)) == false) &*&
        (r == 0 || l == length(l_xs) || lt_of(lt, nth(r - 1, r_xs), nth(l, l_xs)) == true) &*&
        (lr == 0 || rr == length(r_xs) || lt_of(lt, nth(length(r_xs) - 1 - rr, r_xs), nth(length(l_xs) - lr, l_xs)) == true) &*&
        (rr == 0 || lr == length(l_xs) || lt_of(lt, nth(length(r_xs) - rr, r_xs), nth(length(l_xs) - 1 - lr, l_xs)) == false);
    ens l + lr == length(l_xs) &*& r + rr == length(r_xs) &*&
        is_perm(append(up_out, dn_out), append(l_xs, r_xs)) == true &*&
        is_sorted(lt, append(up_out, dn_out)) == true;
{
    let m = length(l_xs);
    if l + lr > m {
        // m - lr <= l - 1 and r <= m - 1 - rr
        is_sorted_nth_le(lt, l_xs, m - lr, l - 1);
        is_sorted_nth_le(lt, r_xs, r, m - 1 - rr);
        swo_neg_trans(lt, nth(r, r_xs), nth(l - 1, l_xs), nth(m - lr, l_xs));
        swo_neg_trans(lt, nth(m - 1 - rr, r_xs), nth(r, r_xs), nth(m - lr, l_xs));
        assert false;
    }
    if r + rr > m {
        // m - rr <= r - 1 and l <= m - 1 - lr
        is_sorted_nth_le(lt, l_xs, l, m - 1 - lr);
        is_sorted_nth_le(lt, r_xs, m - rr, r - 1);
        swo_neg_trans(lt, nth(m - rr, r_xs), nth(m - 1 - lr, l_xs), nth(l, l_xs));
        swo_neg_trans(lt, nth(r - 1, r_xs), nth(m - rr, r_xs), nth(l, l_xs));
        assert false;
    }
    // Now l + lr == m and r + rr == m!
    is_perm_length(up_out, append(take(l, l_xs), take(r, r_xs)));
    is_perm_length(dn_out, append(drop(l, l_xs), drop(r, r_xs)));
    // Show perm(up_out ++ dn_out, l_xs ++ r_xs)
    is_perm_append(up_out, append(take(l, l_xs), take(r, r_xs)), dn_out, append(drop(l, l_xs), drop(r, r_xs)));
    is_perm_append_comm(take(r, r_xs), drop(l, l_xs));
    is_perm_refl(take(l, l_xs));
    is_perm_refl(drop(r, r_xs));
    append_assoc(take(l, l_xs), take(r, r_xs), append(drop(l, l_xs), drop(r, r_xs)));
    append_assoc(take(r, r_xs), drop(l, l_xs), drop(r, r_xs));
    append_assoc(drop(l, l_xs), take(r, r_xs), drop(r, r_xs));
    append_assoc(take(l, l_xs), drop(l, l_xs), append(take(r, r_xs), drop(r, r_xs)));
    is_perm_append(append(take(r, r_xs), drop(l, l_xs)), append(drop(l, l_xs), take(r, r_xs)), drop(r, r_xs), drop(r, r_xs));
    is_perm_append(take(l, l_xs), take(l, l_xs), append(append(take(r, r_xs), drop(l, l_xs)), drop(r, r_xs)), append(append(drop(l, l_xs), take(r, r_xs)), drop(r, r_xs)));
    append_take_drop_n(l_xs, l);
    append_take_drop_n(r_xs, r);
    is_perm_trans(
        append(up_out, dn_out),
        append(append(take(l, l_xs), take(r, r_xs)), append(drop(l, l_xs), drop(r, r_xs))),
        append(l_xs, r_xs)
    );
    // Show sorted(up_out ++ dn_out): head(dn_out) is in drop(l, l_xs) ++ drop(r, r_xs)
    match dn_out {
        nil => {}
        cons(dh, dt) => {
            is_perm_mem(dn_out, append(drop(l, l_xs), drop(r, r_xs)), dh);
            mem_list_append(dh, drop(l, l_xs), drop(r, r_xs));
            if mem_list(dh, drop(l, l_xs)) {
                let k = mem_list_exists_nth(dh, drop(l, l_xs));
                nth_drop(k, l, l_xs);
                assert dh == nth(l + k, l_xs);
                is_sorted_nth_le(lt, l_xs, l, l + k);
                swo_neg_trans(lt, dh, nth(l, l_xs), nth(length(up_out) - 1, up_out));
            } else {
                let k = mem_list_exists_nth(dh, drop(r, r_xs));
                nth_drop(k, r, r_xs);
                assert dh == nth(r + k, r_xs);
                is_sorted_nth_le(lt, r_xs, r, r + k);
                swo_neg_trans(lt, dh, nth(r, r_xs), nth(length(up_out) - 1, up_out));
            }
            is_sorted_append(lt, up_out, dn_out);
        }
    }
}

lem bimerge_finish_odd<T>(
    lt: rel_t, l_xs: list<T>, r_xs: list<T>,
    up_out: list<T>, dn_out: list<T>,
    l: i32, r: i32, lr: i32, rr: i32
)
    req is_swo::<T>(lt) == true &*&
        is_sorted(lt, l_xs) == true &*& is_sorted(lt, r_xs) == true &*&
        length(l_xs) >= 1 &*& length(r_xs) == length(l_xs) + 1 &*&
        0 <= l &*& l <= length(l_xs) &*& 0 <= r &*& r <= length(l_xs) &*& l + r == length(l_xs) &*&
        0 <= lr &*& lr <= length(l_xs) &*& 0 <= rr &*& rr <= length(l_xs) &*& lr + rr == length(l_xs) &*&
        is_perm(up_out, append(take(l, l_xs), take(r, r_xs))) == true &*&
        is_perm(dn_out, append(drop(length(l_xs) - lr, l_xs), drop(length(r_xs) - rr, r_xs))) == true &*&
        is_sorted(lt, up_out) == true &*& is_sorted(lt, dn_out) == true &*&
        (up_out == nil || l == length(l_xs) || lt_of(lt, nth(l, l_xs), nth(length(up_out) - 1, up_out)) == false) &*&
        (up_out == nil || r == length(r_xs) || lt_of(lt, nth(r, r_xs), nth(length(up_out) - 1, up_out)) == false) &*&
        (dn_out == nil || lr == length(l_xs) || lt_of(lt, head(dn_out), nth(length(l_xs) - 1 - lr, l_xs)) == false) &*&
        (dn_out == nil || rr == length(r_xs) || lt_of(lt, head(dn_out), nth(length(r_xs) - 1 - rr, r_xs)) == false) &*&
        (l == 0 || r == length(r_xs) || lt_of(lt, nth(r, r_xs), nth(l - 1, l_xs)) == false) &*&
        (r == 0 || l == length(l_xs) || lt_of(lt, nth(r - 1, r_xs), nth(l, l_xs)) == true) &*&
        (lr == 0 || rr == length(r_xs) || lt_of(lt, nth(length(r_xs) - 1 - rr, r_xs), nth(length(l_xs) - lr, l_xs)) == true) &*&
        (rr == 0 || lr == length(l_xs) || lt_of(lt, nth(length(r_xs) - rr, r_xs), nth(length(l_xs) - 1 - lr, l_xs)) == false);
    ens ((l + lr == length(l_xs) - 1 && r + rr == length(r_xs)) || (l + lr == length(l_xs) && r + rr == length(r_xs) - 1)) &*&
        is_perm(
            append(up_out, cons(if l < length(l_xs) - lr { nth(l, l_xs) } else { nth(r, r_xs) }, dn_out)),
            append(l_xs, r_xs)
        ) == true &*&
        is_sorted(
            lt,
            append(up_out, cons(if l < length(l_xs) - lr { nth(l, l_xs) } else { nth(r, r_xs) }, dn_out))
        ) == true;
{
    let m = length(l_xs);
    let rlen = m + 1;
    if l + lr > m {
        is_sorted_nth_le(lt, l_xs, m - lr, l - 1);
        is_sorted_nth_le(lt, r_xs, r, rlen - 1 - rr);
        swo_neg_trans(lt, nth(r, r_xs), nth(l - 1, l_xs), nth(m - lr, l_xs));
        swo_neg_trans(lt, nth(rlen - 1 - rr, r_xs), nth(r, r_xs), nth(m - lr, l_xs));
        assert false;
    }
    if r + rr > rlen {
        is_sorted_nth_le(lt, l_xs, l, m - 1 - lr);
        is_sorted_nth_le(lt, r_xs, rlen - rr, r - 1);
        swo_neg_trans(lt, nth(rlen - rr, r_xs), nth(m - 1 - lr, l_xs), nth(l, l_xs));
        swo_neg_trans(lt, nth(r - 1, r_xs), nth(rlen - rr, r_xs), nth(l, l_xs));
        assert false;
    }
    is_perm_length(up_out, append(take(l, l_xs), take(r, r_xs)));
    is_perm_length(dn_out, append(drop(m - lr, l_xs), drop(rlen - rr, r_xs)));
    if l < m - lr {
        // Case 1: l + lr == m - 1, r + rr == rlen; mid = nth(l, l_xs)
        let mid = nth(l, l_xs);
        // Sorted: up_out <= mid <= dn_out
        is_sorted_cons(lt, mid, dn_out);
        is_sorted_append(lt, up_out, cons(mid, dn_out));
        // Perm: up_out ++ [mid] ++ dn_out ~ (take(l,L) ++ take(r,R)) ++ [mid] ++ (drop(l+1,L) ++ drop(r,R))
        drop_n_plus_one(l, l_xs);
        // Cons mid into drop(l+1, L) ++ drop(r, R) -> drop(l, L) ++ drop(r, R)
        is_perm_refl([mid]);
        is_perm_append([mid], [mid], dn_out, append(drop(l + 1, l_xs), drop(r, r_xs)));
        is_perm_append(up_out, append(take(l, l_xs), take(r, r_xs)), cons(mid, dn_out), append(drop(l, l_xs), drop(r, r_xs)));
        is_perm_append_comm(take(r, r_xs), drop(l, l_xs));
        is_perm_refl(take(l, l_xs));
        is_perm_refl(drop(r, r_xs));
        append_assoc(take(l, l_xs), take(r, r_xs), append(drop(l, l_xs), drop(r, r_xs)));
        append_assoc(take(r, r_xs), drop(l, l_xs), drop(r, r_xs));
        append_assoc(drop(l, l_xs), take(r, r_xs), drop(r, r_xs));
        append_assoc(take(l, l_xs), drop(l, l_xs), append(take(r, r_xs), drop(r, r_xs)));
        is_perm_append(append(take(r, r_xs), drop(l, l_xs)), append(drop(l, l_xs), take(r, r_xs)), drop(r, r_xs), drop(r, r_xs));
        is_perm_append(take(l, l_xs), take(l, l_xs), append(append(take(r, r_xs), drop(l, l_xs)), drop(r, r_xs)), append(append(drop(l, l_xs), take(r, r_xs)), drop(r, r_xs)));
        append_take_drop_n(l_xs, l);
        append_take_drop_n(r_xs, r);
        is_perm_trans(
            append(up_out, cons(mid, dn_out)),
            append(append(take(l, l_xs), take(r, r_xs)), append(drop(l, l_xs), drop(r, r_xs))),
            append(l_xs, r_xs)
        );
    } else {
        // Case 2: l + lr == m, r + rr == rlen - 1; mid = nth(r, r_xs)
        let mid = nth(r, r_xs);
        is_sorted_cons(lt, mid, dn_out);
        is_sorted_append(lt, up_out, cons(mid, dn_out));
        drop_n_plus_one(r, r_xs);
        is_perm_cons_mid(drop(l, l_xs), mid, drop(r + 1, r_xs));
        is_perm_refl([mid]);
        is_perm_append([mid], [mid], dn_out, append(drop(l, l_xs), drop(r + 1, r_xs)));
        is_perm_trans(cons(mid, dn_out), cons(mid, append(drop(l, l_xs), drop(r + 1, r_xs))), append(drop(l, l_xs), drop(r, r_xs)));
        is_perm_append(up_out, append(take(l, l_xs), take(r, r_xs)), cons(mid, dn_out), append(drop(l, l_xs), drop(r, r_xs)));
        is_perm_append_comm(take(r, r_xs), drop(l, l_xs));
        is_perm_refl(take(l, l_xs));
        is_perm_refl(drop(r, r_xs));
        append_assoc(take(l, l_xs), take(r, r_xs), append(drop(l, l_xs), drop(r, r_xs)));
        append_assoc(take(r, r_xs), drop(l, l_xs), drop(r, r_xs));
        append_assoc(drop(l, l_xs), take(r, r_xs), drop(r, r_xs));
        append_assoc(take(l, l_xs), drop(l, l_xs), append(take(r, r_xs), drop(r, r_xs)));
        is_perm_append(append(take(r, r_xs), drop(l, l_xs)), append(drop(l, l_xs), take(r, r_xs)), drop(r, r_xs), drop(r, r_xs));
        is_perm_append(take(l, l_xs), take(l, l_xs), append(append(take(r, r_xs), drop(l, l_xs)), drop(r, r_xs)), append(append(drop(l, l_xs), take(r, r_xs)), drop(r, r_xs)));
        append_take_drop_n(l_xs, l);
        append_take_drop_n(r_xs, r);
        is_perm_trans(
            append(up_out, cons(mid, dn_out)),
            append(append(take(l, l_xs), take(r, r_xs)), append(drop(l, l_xs), drop(r, r_xs))),
            append(l_xs, r_xs)
        );
    }
}

lem bimerge_perm_only<T>(
    l_xs: list<T>, r_xs: list<T>, up_out: list<T>, dn_out: list<T>,
    l: i32, r: i32, lr: i32, rr: i32
)
    req 0 <= l &*& l <= length(l_xs) &*& 0 <= r &*& r <= length(r_xs) &*&
        0 <= lr &*& lr <= length(l_xs) &*& 0 <= rr &*& rr <= length(r_xs) &*&
        l + lr == length(l_xs) &*& r + rr == length(r_xs) &*&
        is_perm(up_out, append(take(l, l_xs), take(r, r_xs))) == true &*&
        is_perm(dn_out, append(drop(length(l_xs) - lr, l_xs), drop(length(r_xs) - rr, r_xs))) == true;
    ens is_perm(append(up_out, dn_out), append(l_xs, r_xs)) == true;
{
    is_perm_append(up_out, append(take(l, l_xs), take(r, r_xs)), dn_out, append(drop(l, l_xs), drop(r, r_xs)));
    is_perm_append_comm(take(r, r_xs), drop(l, l_xs));
    is_perm_refl(take(l, l_xs));
    is_perm_refl(drop(r, r_xs));
    append_assoc(take(l, l_xs), take(r, r_xs), append(drop(l, l_xs), drop(r, r_xs)));
    append_assoc(take(r, r_xs), drop(l, l_xs), drop(r, r_xs));
    append_assoc(drop(l, l_xs), take(r, r_xs), drop(r, r_xs));
    append_assoc(take(l, l_xs), drop(l, l_xs), append(take(r, r_xs), drop(r, r_xs)));
    is_perm_append(append(take(r, r_xs), drop(l, l_xs)), append(drop(l, l_xs), take(r, r_xs)), drop(r, r_xs), drop(r, r_xs));
    is_perm_append(take(l, l_xs), take(l, l_xs), append(append(take(r, r_xs), drop(l, l_xs)), drop(r, r_xs)), append(append(drop(l, l_xs), take(r, r_xs)), drop(r, r_xs)));
    append_take_drop_n(l_xs, l);
    append_take_drop_n(r_xs, r);
    is_perm_trans(
        append(up_out, dn_out),
        append(append(take(l, l_xs), take(r, r_xs)), append(drop(l, l_xs), drop(r, r_xs))),
        append(l_xs, r_xs)
    );
}

lem take_snoc_nth<T>(xs: list<T>, i: i32)
    req 0 <= i &*& i < length(xs);
    ens take(i + 1, xs) == append(take(i, xs), [nth(i, xs)]);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i > 0 {
                take_snoc_nth(t, i - 1);
            }
        }
    }
}

lem zst_list_perm_only<T>(xs: list<T>, ys: list<T>, v0: T)
    req length(xs) == length(ys) &*&
        forall(xs, (eq)(v0)) == true &*& forall(ys, (eq)(v0)) == true;
    ens is_perm(xs, ys) == true;
{
    match xs {
        nil => {
            match ys { nil => {} cons(yh, yt) => {} }
        }
        cons(xh, xt) => {
            match ys {
                nil => {}
                cons(yh, yt) => {
                    zst_list_perm_only(xt, yt, v0);
                }
            }
        }
    }
}

lem forall_eq_nth<T>(xs: list<T>, v0: T, i: i32)
    req forall(xs, (eq)(v0)) == true &*& 0 <= i &*& i < length(xs);
    ens nth(i, xs) == v0;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i > 0 {
                forall_eq_nth(t, v0, i - 1);
            }
        }
    }
}

lem bimerge_up_step<T>(
    lt: rel_t, l_xs: list<T>, r_xs: list<T>, up_out: list<T>,
    l: i32, r: i32, is_l: bool, check_sorted: bool
)
    req 0 <= l &*& l < length(l_xs) &*& 0 <= r &*& r < length(r_xs) &*&
        is_perm(up_out, append(take(l, l_xs), take(r, r_xs))) == true &*&
        (!check_sorted || (
            is_swo::<T>(lt) && is_sorted(lt, l_xs) && is_sorted(lt, r_xs) &&
            is_sorted(lt, up_out) &&
            is_l == !lt_of(lt, nth(r, r_xs), nth(l, l_xs)) &&
            (up_out == nil || lt_of(lt, nth(l, l_xs), nth(length(up_out) - 1, up_out)) == false) &&
            (up_out == nil || lt_of(lt, nth(r, r_xs), nth(length(up_out) - 1, up_out)) == false) &&
            (l == 0 || lt_of(lt, nth(r, r_xs), nth(l - 1, l_xs)) == false) &&
            (r == 0 || lt_of(lt, nth(r - 1, r_xs), nth(l, l_xs)) == true)
        ));
    ens is_perm(
            append(up_out, [if is_l { nth(l, l_xs) } else { nth(r, r_xs) }]),
            append(take(if is_l { l + 1 } else { l }, l_xs), take(if is_l { r } else { r + 1 }, r_xs))
        ) == true &*&
        (!check_sorted || (
            is_sorted(lt, append(up_out, [if is_l { nth(l, l_xs) } else { nth(r, r_xs) }])) &&
            ((if is_l { l + 1 } else { l }) == length(l_xs) ||
             lt_of(lt, nth(if is_l { l + 1 } else { l }, l_xs), nth(length(up_out), append(up_out, [if is_l { nth(l, l_xs) } else { nth(r, r_xs) }]))) == false) &&
            ((if is_l { r } else { r + 1 }) == length(r_xs) ||
             lt_of(lt, nth(if is_l { r } else { r + 1 }, r_xs), nth(length(up_out), append(up_out, [if is_l { nth(l, l_xs) } else { nth(r, r_xs) }]))) == false) &&
            ((if is_l { l + 1 } else { l }) == 0 || (if is_l { r } else { r + 1 }) == length(r_xs) ||
             lt_of(lt, nth(if is_l { r } else { r + 1 }, r_xs), nth((if is_l { l + 1 } else { l }) - 1, l_xs)) == false) &&
            ((if is_l { r } else { r + 1 }) == 0 || (if is_l { l + 1 } else { l }) == length(l_xs) ||
             lt_of(lt, nth((if is_l { r } else { r + 1 }) - 1, r_xs), nth(if is_l { l + 1 } else { l }, l_xs)) == true)
        ));
{
    let v = if is_l { nth(l, l_xs) } else { nth(r, r_xs) };
    let up1 = append(up_out, [v]);
    nth_append_r(up_out, [v], 0);
    if is_l {
        take_snoc_nth(l_xs, l);
        is_perm_refl([v]);
        is_perm_append(up_out, append(take(l, l_xs), take(r, r_xs)), [v], [v]);
        append_assoc(take(l, l_xs), take(r, r_xs), [v]);
        is_perm_append_comm(take(r, r_xs), [v]);
        is_perm_refl(take(l, l_xs));
        is_perm_append(take(l, l_xs), take(l, l_xs), append(take(r, r_xs), [v]), append([v], take(r, r_xs)));
        append_assoc(take(l, l_xs), [v], take(r, r_xs));
        is_perm_trans(up1, append(append(take(l, l_xs), take(r, r_xs)), [v]), append(take(l + 1, l_xs), take(r, r_xs)));
        if check_sorted {
            is_sorted_snoc(lt, up_out, v);
            if l + 1 < length(l_xs) {
                is_sorted_nth_le(lt, l_xs, l, l + 1);
                if r > 0 {
                    if !lt_of(lt, nth(r - 1, r_xs), nth(l + 1, l_xs)) {
                        swo_neg_trans(lt, nth(r - 1, r_xs), nth(l + 1, l_xs), nth(l, l_xs));
                    }
                }
            }
        }
    } else {
        take_snoc_nth(r_xs, r);
        is_perm_refl([v]);
        is_perm_append(up_out, append(take(l, l_xs), take(r, r_xs)), [v], [v]);
        append_assoc(take(l, l_xs), take(r, r_xs), [v]);
        if check_sorted {
            is_sorted_snoc(lt, up_out, v);
            swo_asym(lt, nth(r, r_xs), nth(l, l_xs));
            if r + 1 < length(r_xs) {
                is_sorted_nth_le(lt, r_xs, r, r + 1);
                if l > 0 {
                    swo_neg_trans(lt, nth(r + 1, r_xs), nth(r, r_xs), nth(l - 1, l_xs));
                }
            }
        }
    }
}

lem bimerge_down_step<T>(
    lt: rel_t, l_xs: list<T>, r_xs: list<T>, dn_out: list<T>,
    lr: i32, rr: i32, is_l: bool, check_sorted: bool
)
    req 0 <= lr &*& lr < length(l_xs) &*& 0 <= rr &*& rr < length(r_xs) &*&
        is_perm(dn_out, append(drop(length(l_xs) - lr, l_xs), drop(length(r_xs) - rr, r_xs))) == true &*&
        (!check_sorted || (
            is_swo::<T>(lt) && is_sorted(lt, l_xs) && is_sorted(lt, r_xs) &&
            is_sorted(lt, dn_out) &&
            is_l == !lt_of(lt, nth(length(r_xs) - 1 - rr, r_xs), nth(length(l_xs) - 1 - lr, l_xs)) &&
            (dn_out == nil || lt_of(lt, head(dn_out), nth(length(l_xs) - 1 - lr, l_xs)) == false) &&
            (dn_out == nil || lt_of(lt, head(dn_out), nth(length(r_xs) - 1 - rr, r_xs)) == false) &&
            (lr == 0 || lt_of(lt, nth(length(r_xs) - 1 - rr, r_xs), nth(length(l_xs) - lr, l_xs)) == true) &&
            (rr == 0 || lt_of(lt, nth(length(r_xs) - rr, r_xs), nth(length(l_xs) - 1 - lr, l_xs)) == false)
        ));
    ens is_perm(
            cons(if is_l { nth(length(r_xs) - 1 - rr, r_xs) } else { nth(length(l_xs) - 1 - lr, l_xs) }, dn_out),
            append(
                drop(length(l_xs) - (if is_l { lr } else { lr + 1 }), l_xs),
                drop(length(r_xs) - (if is_l { rr + 1 } else { rr }), r_xs)
            )
        ) == true &*&
        (!check_sorted || (
            is_sorted(lt, cons(if is_l { nth(length(r_xs) - 1 - rr, r_xs) } else { nth(length(l_xs) - 1 - lr, l_xs) }, dn_out)) &&
            ((if is_l { lr } else { lr + 1 }) == length(l_xs) ||
             lt_of(lt, if is_l { nth(length(r_xs) - 1 - rr, r_xs) } else { nth(length(l_xs) - 1 - lr, l_xs) },
                   nth(length(l_xs) - 1 - (if is_l { lr } else { lr + 1 }), l_xs)) == false) &&
            ((if is_l { rr + 1 } else { rr }) == length(r_xs) ||
             lt_of(lt, if is_l { nth(length(r_xs) - 1 - rr, r_xs) } else { nth(length(l_xs) - 1 - lr, l_xs) },
                   nth(length(r_xs) - 1 - (if is_l { rr + 1 } else { rr }), r_xs)) == false) &&
            ((if is_l { lr } else { lr + 1 }) == 0 || (if is_l { rr + 1 } else { rr }) == length(r_xs) ||
             lt_of(lt, nth(length(r_xs) - 1 - (if is_l { rr + 1 } else { rr }), r_xs),
                   nth(length(l_xs) - (if is_l { lr } else { lr + 1 }), l_xs)) == true) &&
            ((if is_l { rr + 1 } else { rr }) == 0 || (if is_l { lr } else { lr + 1 }) == length(l_xs) ||
             lt_of(lt, nth(length(r_xs) - (if is_l { rr + 1 } else { rr }), r_xs),
                   nth(length(l_xs) - 1 - (if is_l { lr } else { lr + 1 }), l_xs)) == false)
        ));
{
    let m = length(l_xs);
    let rlen = length(r_xs);
    let v = if is_l { nth(rlen - 1 - rr, r_xs) } else { nth(m - 1 - lr, l_xs) };
    if is_l {
        drop_n_plus_one(rlen - 1 - rr, r_xs);
        is_perm_refl([v]);
        is_perm_append([v], [v], dn_out, append(drop(m - lr, l_xs), drop(rlen - rr, r_xs)));
        is_perm_cons_mid(drop(m - lr, l_xs), v, drop(rlen - rr, r_xs));
        is_perm_trans(cons(v, dn_out), cons(v, append(drop(m - lr, l_xs), drop(rlen - rr, r_xs))), append(drop(m - lr, l_xs), drop(rlen - (rr + 1), r_xs)));
        if check_sorted {
            is_sorted_cons(lt, v, dn_out);
            if rr + 1 < rlen {
                is_sorted_nth_le(lt, r_xs, rlen - 1 - (rr + 1), rlen - 1 - rr);
                if lr > 0 {
                    if !lt_of(lt, nth(rlen - 1 - (rr + 1), r_xs), nth(m - lr, l_xs)) {
                        swo_neg_trans(lt, nth(rlen - 1 - rr, r_xs), nth(rlen - 1 - (rr + 1), r_xs), nth(m - lr, l_xs));
                    }
                }
            }
        }
    } else {
        drop_n_plus_one(m - 1 - lr, l_xs);
        is_perm_refl([v]);
        is_perm_append([v], [v], dn_out, append(drop(m - lr, l_xs), drop(rlen - rr, r_xs)));
        if check_sorted {
            is_sorted_cons(lt, v, dn_out);
            swo_asym(lt, nth(rlen - 1 - rr, r_xs), nth(m - 1 - lr, l_xs));
            if lr + 1 < m {
                is_sorted_nth_le(lt, l_xs, m - 1 - (lr + 1), m - 1 - lr);
                if rr > 0 {
                    swo_neg_trans(lt, nth(rlen - rr, r_xs), nth(m - 1 - lr, l_xs), nth(m - 1 - (lr + 1), l_xs));
                }
            }
        }
    }
}

lem bimerge_odd_step_perm<T>(
    l_xs: list<T>, r_xs: list<T>, up_out: list<T>,
    l: i32, r: i32, left_nonempty: bool
)
    req 0 <= l &*& 0 <= r &*&
        (if left_nonempty { l < length(l_xs) && r <= length(r_xs) } else { l <= length(l_xs) && r < length(r_xs) }) &*&
        is_perm(up_out, append(take(l, l_xs), take(r, r_xs))) == true;
    ens is_perm(
            append(up_out, [if left_nonempty { nth(l, l_xs) } else { nth(r, r_xs) }]),
            append(take(if left_nonempty { l + 1 } else { l }, l_xs), take(if left_nonempty { r } else { r + 1 }, r_xs))
        ) == true;
{
    let v = if left_nonempty { nth(l, l_xs) } else { nth(r, r_xs) };
    if left_nonempty {
        take_snoc_nth(l_xs, l);
        is_perm_refl([v]);
        is_perm_append(up_out, append(take(l, l_xs), take(r, r_xs)), [v], [v]);
        append_assoc(take(l, l_xs), take(r, r_xs), [v]);
        is_perm_append_comm(take(r, r_xs), [v]);
        is_perm_refl(take(l, l_xs));
        is_perm_append(take(l, l_xs), take(l, l_xs), append(take(r, r_xs), [v]), append([v], take(r, r_xs)));
        append_assoc(take(l, l_xs), [v], take(r, r_xs));
        is_perm_trans(append(up_out, [v]), append(append(take(l, l_xs), take(r, r_xs)), [v]), append(take(l + 1, l_xs), take(r, r_xs)));
    } else {
        take_snoc_nth(r_xs, r);
        is_perm_refl([v]);
        is_perm_append(up_out, append(take(l, l_xs), take(r, r_xs)), [v], [v]);
        append_assoc(take(l, l_xs), take(r, r_xs), [v]);
    }
}

@*/
