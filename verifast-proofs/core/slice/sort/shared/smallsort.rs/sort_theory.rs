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
        nil => { return 0; }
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

fix ce<T>(lt: rel_t, xs: list<T>, a: i32, b: i32) -> list<T> {
    if lt_of(lt, nth(b, xs), nth(a, xs)) {
        set_nth(b, nth(a, xs), set_nth(a, nth(b, xs), xs))
    } else {
        xs
    }
}

lem ce_length<T>(lt: rel_t, xs: list<T>, a: i32, b: i32)
    req true;
    ens length(ce(lt, xs, a, b)) == length(xs);
{
    if lt_of(lt, nth(b, xs), nth(a, xs)) {
        length_set_nth(xs, a, nth(b, xs));
        length_set_nth(set_nth(a, nth(b, xs), xs), b, nth(a, xs));
    }
}

lem ce_is_perm<T>(lt: rel_t, xs: list<T>, a: i32, b: i32)
    req 0 <= a &*& a < length(xs) &*& 0 <= b &*& b < length(xs);
    ens is_perm(ce(lt, xs, a, b), xs) == true;
{
    if lt_of(lt, nth(b, xs), nth(a, xs)) {
        is_perm_swap_idx(xs, a, b);
    } else {
        is_perm_refl(xs);
    }
}

fix set_nth_bool(i: i32, v: bool, bs: list<bool>) -> list<bool> {
    match bs {
        nil => nil,
        cons(h, t) => if i == 0 { cons(v, t) } else { cons(h, set_nth_bool(i - 1, v, t)) }
    }
}

lem set_nth_bool_same(i: i32, bs: list<bool>)
    req 0 <= i &*& i < length(bs);
    ens set_nth_bool(i, nth(i, bs), bs) == bs;
{
    match bs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                set_nth_bool_same(i - 1, t);
            }
        }
    }
}

fix ce_bool(bs: list<bool>, a: i32, b: i32) -> list<bool> {
    set_nth_bool(b, nth(a, bs) || nth(b, bs), set_nth_bool(a, nth(a, bs) && nth(b, bs), bs))
}

fix is_sorted_bool_from(prev: bool, bs: list<bool>) -> bool {
    match bs {
        nil => true,
        cons(x, rest) => (!prev || x) && is_sorted_bool_from(x, rest)
    }
}

fix is_sorted_bool(bs: list<bool>) -> bool {
    match bs {
        nil => true,
        cons(x, rest) => is_sorted_bool_from(x, rest)
    }
}

fix map_gt<T>(lt: rel_t, c: T, xs: list<T>) -> list<bool> {
    match xs {
        nil => nil,
        cons(h, t) => cons(lt_of(lt, c, h), map_gt(lt, c, t))
    }
}

lem length_map_gt<T>(lt: rel_t, c: T, xs: list<T>)
    req true;
    ens length(map_gt(lt, c, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(h, t) => { length_map_gt(lt, c, t); }
    }
}

lem nth_map_gt<T>(lt: rel_t, c: T, xs: list<T>, i: i32)
    req 0 <= i &*& i < length(xs);
    ens nth(i, map_gt(lt, c, xs)) == lt_of(lt, c, nth(i, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                nth_map_gt(lt, c, t, i - 1);
            }
        }
    }
}

lem map_gt_set_nth<T>(lt: rel_t, c: T, xs: list<T>, i: i32, v: T)
    req 0 <= i &*& i < length(xs);
    ens map_gt(lt, c, set_nth(i, v, xs)) == set_nth_bool(i, lt_of(lt, c, v), map_gt(lt, c, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i == 0 {
            } else {
                map_gt_set_nth(lt, c, t, i - 1, v);
            }
        }
    }
}

lem ce_threshold_map<T>(lt: rel_t, c: T, xs: list<T>, a: i32, b: i32)
    req is_swo::<T>(lt) == true &*& 0 <= a &*& a < length(xs) &*& 0 <= b &*& b < length(xs) &*& a != b;
    ens map_gt(lt, c, ce(lt, xs, a, b)) == ce_bool(map_gt(lt, c, xs), a, b);
{
    let va = nth(a, xs);
    let vb = nth(b, xs);
    let bs = map_gt(lt, c, xs);
    length_map_gt(lt, c, xs);
    nth_map_gt(lt, c, xs, a);
    nth_map_gt(lt, c, xs, b);
    swo_threshold_ce(lt, c, va, vb);
    if lt_of(lt, vb, va) {
        let xs1 = set_nth(a, vb, xs);
        length_set_nth(xs, a, vb);
        map_gt_set_nth(lt, c, xs, a, vb);
        map_gt_set_nth(lt, c, xs1, b, va);
    } else {
        set_nth_bool_same(a, bs);
        set_nth_bool_same(b, bs);
    }
}

fix gates_valid(n: i32, gates: list<pair<i32, i32>>) -> bool {
    match gates {
        nil => true,
        cons(g, rest) => 0 <= fst(g) && fst(g) < n && 0 <= snd(g) && snd(g) < n && fst(g) != snd(g) && gates_valid(n, rest)
    }
}

fix run_net<T>(lt: rel_t, xs: list<T>, gates: list<pair<i32, i32>>) -> list<T> {
    match gates {
        nil => xs,
        cons(g, rest) => run_net(lt, ce(lt, xs, fst(g), snd(g)), rest)
    }
}

fix run_net_bool(bs: list<bool>, gates: list<pair<i32, i32>>) -> list<bool> {
    match gates {
        nil => bs,
        cons(g, rest) => run_net_bool(ce_bool(bs, fst(g), snd(g)), rest)
    }
}

lem run_net_length<T>(lt: rel_t, xs: list<T>, gates: list<pair<i32, i32>>)
    req true;
    ens length(run_net(lt, xs, gates)) == length(xs);
{
    match gates {
        nil => {}
        cons(g, rest) => {
            ce_length(lt, xs, fst(g), snd(g));
            run_net_length(lt, ce(lt, xs, fst(g), snd(g)), rest);
        }
    }
}

lem run_net_perm<T>(lt: rel_t, xs: list<T>, gates: list<pair<i32, i32>>)
    req gates_valid(length(xs), gates) == true;
    ens is_perm(run_net(lt, xs, gates), xs) == true;
{
    match gates {
        nil => { is_perm_refl(xs); }
        cons(g, rest) => {
            ce_length(lt, xs, fst(g), snd(g));
            ce_is_perm(lt, xs, fst(g), snd(g));
            run_net_perm(lt, ce(lt, xs, fst(g), snd(g)), rest);
            is_perm_trans(run_net(lt, ce(lt, xs, fst(g), snd(g)), rest), ce(lt, xs, fst(g), snd(g)), xs);
        }
    }
}

lem run_net_threshold<T>(lt: rel_t, c: T, xs: list<T>, gates: list<pair<i32, i32>>)
    req is_swo::<T>(lt) == true &*& gates_valid(length(xs), gates) == true;
    ens map_gt(lt, c, run_net(lt, xs, gates)) == run_net_bool(map_gt(lt, c, xs), gates);
{
    match gates {
        nil => {}
        cons(g, rest) => {
            ce_length(lt, xs, fst(g), snd(g));
            ce_threshold_map(lt, c, xs, fst(g), snd(g));
            run_net_threshold(lt, c, ce(lt, xs, fst(g), snd(g)), rest);
        }
    }
}

lem sorted_bool_nth_adj(bs: list<bool>, i: i32)
    req is_sorted_bool(bs) == true &*& 0 <= i &*& i + 1 < length(bs);
    ens (!nth(i, bs) || nth(i + 1, bs)) == true;
{
    match bs {
        nil => {}
        cons(x, rest) => {
            match rest {
                nil => {}
                cons(y, r2) => {
                    if i != 0 {
                        sorted_bool_nth_adj(rest, i - 1);
                    }
                }
            }
        }
    }
}

lem is_sorted_from_adj<T>(lt: rel_t, xs: list<T>, k: i32)
    req 0 <= k &*& k <= length(xs) &*&
        is_sorted(lt, drop(k, xs)) == true;
    ens is_sorted(lt, drop(k, xs)) == true;
{}

fix net9_gates() -> list<pair<i32, i32>> {
    [
        pair(0, 3), pair(1, 7), pair(2, 5), pair(4, 8),
        pair(0, 7), pair(2, 4), pair(3, 8), pair(5, 6),
        pair(0, 2), pair(1, 3), pair(4, 5), pair(7, 8),
        pair(1, 4), pair(3, 6), pair(5, 7), pair(0, 1),
        pair(2, 4), pair(3, 5), pair(6, 8), pair(2, 3),
        pair(4, 5), pair(6, 7), pair(1, 2), pair(3, 4),
        pair(5, 6)
    ]
}

fix net13_gates() -> list<pair<i32, i32>> {
    [
        pair(0, 12), pair(1, 10), pair(2, 9), pair(3, 7), pair(5, 11),
        pair(6, 8), pair(1, 6), pair(2, 3), pair(4, 11), pair(7, 9),
        pair(8, 10), pair(0, 4), pair(1, 2), pair(3, 6), pair(7, 8),
        pair(9, 10), pair(11, 12), pair(4, 6), pair(5, 9), pair(8, 11),
        pair(10, 12), pair(0, 5), pair(3, 8), pair(4, 7), pair(6, 11),
        pair(9, 10), pair(0, 1), pair(2, 5), pair(6, 9), pair(7, 8),
        pair(10, 11), pair(1, 3), pair(2, 4), pair(5, 6), pair(9, 10),
        pair(1, 2), pair(3, 4), pair(5, 7), pair(6, 8), pair(2, 3),
        pair(4, 5), pair(6, 7), pair(8, 9), pair(3, 4), pair(5, 6)
    ]
}

lem net9_bool_sorts_list(bs: list<bool>)
    req length(bs) == 9;
    ens is_sorted_bool(run_net_bool(bs, net9_gates())) == true;
{
    match bs { nil => {} cons(x0, r1) => {
    match r1 { nil => {} cons(x1, r2) => {
    match r2 { nil => {} cons(x2, r3) => {
    match r3 { nil => {} cons(x3, r4) => {
    match r4 { nil => {} cons(x4, r5) => {
    match r5 { nil => {} cons(x5, r6) => {
    match r6 { nil => {} cons(x6, r7) => {
    match r7 { nil => {} cons(x7, r8) => {
    match r8 { nil => {} cons(x8, r9) => {
        match r9 { cons(u, v) => {} nil => {
            let a0 = x0 && x3; let a3 = x0 || x3;
            let s1 = ce_bool(bs, 0, 3);
            assert s1 == [a0, x1, x2, a3, x4, x5, x6, x7, x8];
            let a1 = x1 && x7; let a7 = x1 || x7;
            let s2 = ce_bool(s1, 1, 7);
            assert s2 == [a0, a1, x2, a3, x4, x5, x6, a7, x8];
            let a2 = x2 && x5; let a5 = x2 || x5;
            let s3 = ce_bool(s2, 2, 5);
            assert s3 == [a0, a1, a2, a3, x4, a5, x6, a7, x8];
            let a4 = x4 && x8; let a8 = x4 || x8;
            let s4 = ce_bool(s3, 4, 8);
            assert s4 == [a0, a1, a2, a3, a4, a5, x6, a7, a8];
            let b0 = a0 && a7; let b7 = a0 || a7;
            let s5 = ce_bool(s4, 0, 7);
            assert s5 == [b0, a1, a2, a3, a4, a5, x6, b7, a8];
            let b2 = a2 && a4; let b4 = a2 || a4;
            let s6 = ce_bool(s5, 2, 4);
            assert s6 == [b0, a1, b2, a3, b4, a5, x6, b7, a8];
            let b3 = a3 && a8; let b8 = a3 || a8;
            let s7 = ce_bool(s6, 3, 8);
            assert s7 == [b0, a1, b2, b3, b4, a5, x6, b7, b8];
            let b5 = a5 && x6; let b6 = a5 || x6;
            let s8 = ce_bool(s7, 5, 6);
            assert s8 == [b0, a1, b2, b3, b4, b5, b6, b7, b8];
            let c0 = b0 && b2; let c2 = b0 || b2;
            let s9 = ce_bool(s8, 0, 2);
            assert s9 == [c0, a1, c2, b3, b4, b5, b6, b7, b8];
            let c1 = a1 && b3; let c3 = a1 || b3;
            let s10 = ce_bool(s9, 1, 3);
            assert s10 == [c0, c1, c2, c3, b4, b5, b6, b7, b8];
            let c4 = b4 && b5; let c5 = b4 || b5;
            let s11 = ce_bool(s10, 4, 5);
            assert s11 == [c0, c1, c2, c3, c4, c5, b6, b7, b8];
            let c7 = b7 && b8; let c8 = b7 || b8;
            let s12 = ce_bool(s11, 7, 8);
            assert s12 == [c0, c1, c2, c3, c4, c5, b6, c7, c8];
            let d1 = c1 && c4; let d4 = c1 || c4;
            let s13 = ce_bool(s12, 1, 4);
            assert s13 == [c0, d1, c2, c3, d4, c5, b6, c7, c8];
            let d3 = c3 && b6; let d6 = c3 || b6;
            let s14 = ce_bool(s13, 3, 6);
            assert s14 == [c0, d1, c2, d3, d4, c5, d6, c7, c8];
            let d5 = c5 && c7; let d7 = c5 || c7;
            let s15 = ce_bool(s14, 5, 7);
            assert s15 == [c0, d1, c2, d3, d4, d5, d6, d7, c8];
            let e0 = c0 && d1; let e1 = c0 || d1;
            let s16 = ce_bool(s15, 0, 1);
            assert s16 == [e0, e1, c2, d3, d4, d5, d6, d7, c8];
            let e2 = c2 && d4; let e4 = c2 || d4;
            let s17 = ce_bool(s16, 2, 4);
            assert s17 == [e0, e1, e2, d3, e4, d5, d6, d7, c8];
            let e3 = d3 && d5; let e5 = d3 || d5;
            let s18 = ce_bool(s17, 3, 5);
            assert s18 == [e0, e1, e2, e3, e4, e5, d6, d7, c8];
            let e6 = d6 && c8; let e8 = d6 || c8;
            let s19 = ce_bool(s18, 6, 8);
            assert s19 == [e0, e1, e2, e3, e4, e5, e6, d7, e8];
            let f2 = e2 && e3; let f3 = e2 || e3;
            let s20 = ce_bool(s19, 2, 3);
            assert s20 == [e0, e1, f2, f3, e4, e5, e6, d7, e8];
            let f4 = e4 && e5; let f5 = e4 || e5;
            let s21 = ce_bool(s20, 4, 5);
            assert s21 == [e0, e1, f2, f3, f4, f5, e6, d7, e8];
            let f6 = e6 && d7; let f7 = e6 || d7;
            let s22 = ce_bool(s21, 6, 7);
            assert s22 == [e0, e1, f2, f3, f4, f5, f6, f7, e8];
            let g1 = e1 && f2; let g2 = e1 || f2;
            let s23 = ce_bool(s22, 1, 2);
            assert s23 == [e0, g1, g2, f3, f4, f5, f6, f7, e8];
            let g3 = f3 && f4; let g4 = f3 || f4;
            let s24 = ce_bool(s23, 3, 4);
            assert s24 == [e0, g1, g2, g3, g4, f5, f6, f7, e8];
            let g5 = f5 && f6; let g6 = f5 || f6;
            let s25 = ce_bool(s24, 5, 6);
            assert s25 == [e0, g1, g2, g3, g4, g5, g6, f7, e8];
            assert (!e0 || g1) && (!g1 || g2) && (!g2 || g3) && (!g3 || g4) &&
                   (!g4 || g5) && (!g5 || g6) && (!g6 || f7) && (!f7 || e8);
        }}
    }} }} }} }} }} }} }} }} }}
}

lem net13_bool_sorts_list(bs: list<bool>)
    req length(bs) == 13;
    ens is_sorted_bool(run_net_bool(bs, net13_gates())) == true;
{
    match bs { nil => {} cons(x0, r1) => {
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
        match r13 { cons(u, v) => {} nil => {
            let y0 = x0 && x12; let y12 = x0 || x12;
            let s1 = ce_bool(bs, 0, 12);
            assert s1 == [y0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, y12];
            let y1 = x1 && x10; let y10 = x1 || x10;
            let s2 = ce_bool(s1, 1, 10);
            assert s2 == [y0, y1, x2, x3, x4, x5, x6, x7, x8, x9, y10, x11, y12];
            let y2 = x2 && x9; let y9 = x2 || x9;
            let s3 = ce_bool(s2, 2, 9);
            assert s3 == [y0, y1, y2, x3, x4, x5, x6, x7, x8, y9, y10, x11, y12];
            let y3 = x3 && x7; let y7 = x3 || x7;
            let s4 = ce_bool(s3, 3, 7);
            assert s4 == [y0, y1, y2, y3, x4, x5, x6, y7, x8, y9, y10, x11, y12];
            let y5 = x5 && x11; let y11 = x5 || x11;
            let s5 = ce_bool(s4, 5, 11);
            assert s5 == [y0, y1, y2, y3, x4, y5, x6, y7, x8, y9, y10, y11, y12];
            let y6 = x6 && x8; let y8 = x6 || x8;
            let s6 = ce_bool(s5, 6, 8);
            assert s6 == [y0, y1, y2, y3, x4, y5, y6, y7, y8, y9, y10, y11, y12];
            let a1 = y1 && y6; let a6 = y1 || y6;
            let s7 = ce_bool(s6, 1, 6);
            assert s7 == [y0, a1, y2, y3, x4, y5, a6, y7, y8, y9, y10, y11, y12];
            let a2 = y2 && y3; let a3 = y2 || y3;
            let s8 = ce_bool(s7, 2, 3);
            assert s8 == [y0, a1, a2, a3, x4, y5, a6, y7, y8, y9, y10, y11, y12];
            let a4 = x4 && y11; let a11 = x4 || y11;
            let s9 = ce_bool(s8, 4, 11);
            assert s9 == [y0, a1, a2, a3, a4, y5, a6, y7, y8, y9, y10, a11, y12];
            let a7 = y7 && y9; let a9 = y7 || y9;
            let s10 = ce_bool(s9, 7, 9);
            assert s10 == [y0, a1, a2, a3, a4, y5, a6, a7, y8, a9, y10, a11, y12];
            let a8 = y8 && y10; let a10 = y8 || y10;
            let s11 = ce_bool(s10, 8, 10);
            assert s11 == [y0, a1, a2, a3, a4, y5, a6, a7, a8, a9, a10, a11, y12];
            let b0 = y0 && a4; let b4 = y0 || a4;
            let s12 = ce_bool(s11, 0, 4);
            assert s12 == [b0, a1, a2, a3, b4, y5, a6, a7, a8, a9, a10, a11, y12];
            let b1 = a1 && a2; let b2 = a1 || a2;
            let s13 = ce_bool(s12, 1, 2);
            assert s13 == [b0, b1, b2, a3, b4, y5, a6, a7, a8, a9, a10, a11, y12];
            let b3 = a3 && a6; let b6 = a3 || a6;
            let s14 = ce_bool(s13, 3, 6);
            assert s14 == [b0, b1, b2, b3, b4, y5, b6, a7, a8, a9, a10, a11, y12];
            let b7 = a7 && a8; let b8 = a7 || a8;
            let s15 = ce_bool(s14, 7, 8);
            assert s15 == [b0, b1, b2, b3, b4, y5, b6, b7, b8, a9, a10, a11, y12];
            let b9 = a9 && a10; let b10 = a9 || a10;
            let s16 = ce_bool(s15, 9, 10);
            assert s16 == [b0, b1, b2, b3, b4, y5, b6, b7, b8, b9, b10, a11, y12];
            let b11 = a11 && y12; let b12 = a11 || y12;
            let s17 = ce_bool(s16, 11, 12);
            assert s17 == [b0, b1, b2, b3, b4, y5, b6, b7, b8, b9, b10, b11, b12];
            let c4 = b4 && b6; let c6 = b4 || b6;
            let s18 = ce_bool(s17, 4, 6);
            assert s18 == [b0, b1, b2, b3, c4, y5, c6, b7, b8, b9, b10, b11, b12];
            let c5 = y5 && b9; let c9 = y5 || b9;
            let s19 = ce_bool(s18, 5, 9);
            assert s19 == [b0, b1, b2, b3, c4, c5, c6, b7, b8, c9, b10, b11, b12];
            let c8 = b8 && b11; let c11 = b8 || b11;
            let s20 = ce_bool(s19, 8, 11);
            assert s20 == [b0, b1, b2, b3, c4, c5, c6, b7, c8, c9, b10, c11, b12];
            let c10 = b10 && b12; let c12 = b10 || b12;
            let s21 = ce_bool(s20, 10, 12);
            assert s21 == [b0, b1, b2, b3, c4, c5, c6, b7, c8, c9, c10, c11, c12];
            let d0 = b0 && c5; let d5 = b0 || c5;
            let s22 = ce_bool(s21, 0, 5);
            assert s22 == [d0, b1, b2, b3, c4, d5, c6, b7, c8, c9, c10, c11, c12];
            let d3 = b3 && c8; let d8 = b3 || c8;
            let s23 = ce_bool(s22, 3, 8);
            assert s23 == [d0, b1, b2, d3, c4, d5, c6, b7, d8, c9, c10, c11, c12];
            let d4 = c4 && b7; let d7 = c4 || b7;
            let s24 = ce_bool(s23, 4, 7);
            assert s24 == [d0, b1, b2, d3, d4, d5, c6, d7, d8, c9, c10, c11, c12];
            let d6 = c6 && c11; let d11 = c6 || c11;
            let s25 = ce_bool(s24, 6, 11);
            assert s25 == [d0, b1, b2, d3, d4, d5, d6, d7, d8, c9, c10, d11, c12];
            let d9 = c9 && c10; let d10 = c9 || c10;
            let s26 = ce_bool(s25, 9, 10);
            assert s26 == [d0, b1, b2, d3, d4, d5, d6, d7, d8, d9, d10, d11, c12];
            let e0 = d0 && b1; let e1 = d0 || b1;
            let s27 = ce_bool(s26, 0, 1);
            assert s27 == [e0, e1, b2, d3, d4, d5, d6, d7, d8, d9, d10, d11, c12];
            let e2 = b2 && d5; let e5 = b2 || d5;
            let s28 = ce_bool(s27, 2, 5);
            assert s28 == [e0, e1, e2, d3, d4, e5, d6, d7, d8, d9, d10, d11, c12];
            let e6 = d6 && d9; let e9 = d6 || d9;
            let s29 = ce_bool(s28, 6, 9);
            assert s29 == [e0, e1, e2, d3, d4, e5, e6, d7, d8, e9, d10, d11, c12];
            let e7 = d7 && d8; let e8 = d7 || d8;
            let s30 = ce_bool(s29, 7, 8);
            assert s30 == [e0, e1, e2, d3, d4, e5, e6, e7, e8, e9, d10, d11, c12];
            let e10 = d10 && d11; let e11 = d10 || d11;
            let s31 = ce_bool(s30, 10, 11);
            assert s31 == [e0, e1, e2, d3, d4, e5, e6, e7, e8, e9, e10, e11, c12];
            let f1 = e1 && d3; let f3 = e1 || d3;
            let s32 = ce_bool(s31, 1, 3);
            assert s32 == [e0, f1, e2, f3, d4, e5, e6, e7, e8, e9, e10, e11, c12];
            let f2 = e2 && d4; let f4 = e2 || d4;
            let s33 = ce_bool(s32, 2, 4);
            assert s33 == [e0, f1, f2, f3, f4, e5, e6, e7, e8, e9, e10, e11, c12];
            let f5 = e5 && e6; let f6 = e5 || e6;
            let s34 = ce_bool(s33, 5, 6);
            assert s34 == [e0, f1, f2, f3, f4, f5, f6, e7, e8, e9, e10, e11, c12];
            let f9 = e9 && e10; let f10 = e9 || e10;
            let s35 = ce_bool(s34, 9, 10);
            assert s35 == [e0, f1, f2, f3, f4, f5, f6, e7, e8, f9, f10, e11, c12];
            let g1 = f1 && f2; let g2 = f1 || f2;
            let s36 = ce_bool(s35, 1, 2);
            assert s36 == [e0, g1, g2, f3, f4, f5, f6, e7, e8, f9, f10, e11, c12];
            let g3 = f3 && f4; let g4 = f3 || f4;
            let s37 = ce_bool(s36, 3, 4);
            assert s37 == [e0, g1, g2, g3, g4, f5, f6, e7, e8, f9, f10, e11, c12];
            let g5 = f5 && e7; let g7 = f5 || e7;
            let s38 = ce_bool(s37, 5, 7);
            assert s38 == [e0, g1, g2, g3, g4, g5, f6, g7, e8, f9, f10, e11, c12];
            let g6 = f6 && e8; let g8 = f6 || e8;
            let s39 = ce_bool(s38, 6, 8);
            assert s39 == [e0, g1, g2, g3, g4, g5, g6, g7, g8, f9, f10, e11, c12];
            let h2 = g2 && g3; let h3 = g2 || g3;
            let s40 = ce_bool(s39, 2, 3);
            assert s40 == [e0, g1, h2, h3, g4, g5, g6, g7, g8, f9, f10, e11, c12];
            let h4 = g4 && g5; let h5 = g4 || g5;
            let s41 = ce_bool(s40, 4, 5);
            assert s41 == [e0, g1, h2, h3, h4, h5, g6, g7, g8, f9, f10, e11, c12];
            let h6 = g6 && g7; let h7 = g6 || g7;
            let s42 = ce_bool(s41, 6, 7);
            assert s42 == [e0, g1, h2, h3, h4, h5, h6, h7, g8, f9, f10, e11, c12];
            let h8 = g8 && f9; let h9 = g8 || f9;
            let s43 = ce_bool(s42, 8, 9);
            assert s43 == [e0, g1, h2, h3, h4, h5, h6, h7, h8, h9, f10, e11, c12];
            let i3 = h3 && h4; let i4 = h3 || h4;
            let s44 = ce_bool(s43, 3, 4);
            assert s44 == [e0, g1, h2, i3, i4, h5, h6, h7, h8, h9, f10, e11, c12];
            let i5 = h5 && h6; let i6 = h5 || h6;
            let s45 = ce_bool(s44, 5, 6);
            assert s45 == [e0, g1, h2, i3, i4, i5, i6, h7, h8, h9, f10, e11, c12];
            assert (!e0 || g1) && (!g1 || h2) && (!h2 || i3) && (!i3 || i4) &&
                   (!i4 || i5) && (!i5 || i6) && (!i6 || h7) && (!h7 || h8) &&
                   (!h8 || h9) && (!h9 || f10) && (!f10 || e11) && (!e11 || c12);
        }}
    }} }} }} }} }} }} }} }} }} }} }} }} }}
}

lem net9_pair_ordered<T>(lt: rel_t, xs: list<T>, i: i32)
    req is_swo::<T>(lt) == true &*& length(xs) == 9 &*& 0 <= i &*& i < 8;
    ens lt_of(lt, nth(i + 1, run_net(lt, xs, net9_gates())), nth(i, run_net(lt, xs, net9_gates()))) == false;
{
    let ys = run_net(lt, xs, net9_gates());
    run_net_length(lt, xs, net9_gates());
    let c = nth(i + 1, ys);
    length_map_gt(lt, c, xs);
    run_net_threshold(lt, c, xs, net9_gates());
    net9_bool_sorts_list(map_gt(lt, c, xs));
    let bs = map_gt(lt, c, ys);
    length_map_gt(lt, c, ys);
    sorted_bool_nth_adj(bs, i);
    nth_map_gt(lt, c, ys, i);
    nth_map_gt(lt, c, ys, i + 1);
    swo_irrefl(lt, c);
}

lem net9_sorts<T>(lt: rel_t, xs: list<T>)
    req is_swo::<T>(lt) == true &*& length(xs) == 9;
    ens is_perm(run_net(lt, xs, net9_gates()), xs) == true &*&
        is_sorted(lt, run_net(lt, xs, net9_gates())) == true;
{
    run_net_perm(lt, xs, net9_gates());
    let ys = run_net(lt, xs, net9_gates());
    run_net_length(lt, xs, net9_gates());
    net9_pair_ordered(lt, xs, 0);
    net9_pair_ordered(lt, xs, 1);
    net9_pair_ordered(lt, xs, 2);
    net9_pair_ordered(lt, xs, 3);
    net9_pair_ordered(lt, xs, 4);
    net9_pair_ordered(lt, xs, 5);
    net9_pair_ordered(lt, xs, 6);
    net9_pair_ordered(lt, xs, 7);
    match ys { nil => {} cons(y0, s1) => {
    match s1 { nil => {} cons(y1, s2) => {
    match s2 { nil => {} cons(y2, s3) => {
    match s3 { nil => {} cons(y3, s4) => {
    match s4 { nil => {} cons(y4, s5) => {
    match s5 { nil => {} cons(y5, s6) => {
    match s6 { nil => {} cons(y6, s7) => {
    match s7 { nil => {} cons(y7, s8) => {
    match s8 { nil => {} cons(y8, s9) => {
    }} }} }} }} }} }} }} }} }}
}

lem net13_pair_ordered<T>(lt: rel_t, xs: list<T>, i: i32)
    req is_swo::<T>(lt) == true &*& length(xs) == 13 &*& 0 <= i &*& i < 12;
    ens lt_of(lt, nth(i + 1, run_net(lt, xs, net13_gates())), nth(i, run_net(lt, xs, net13_gates()))) == false;
{
    let ys = run_net(lt, xs, net13_gates());
    run_net_length(lt, xs, net13_gates());
    let c = nth(i + 1, ys);
    length_map_gt(lt, c, xs);
    run_net_threshold(lt, c, xs, net13_gates());
    net13_bool_sorts_list(map_gt(lt, c, xs));
    let bs = map_gt(lt, c, ys);
    length_map_gt(lt, c, ys);
    sorted_bool_nth_adj(bs, i);
    nth_map_gt(lt, c, ys, i);
    nth_map_gt(lt, c, ys, i + 1);
    swo_irrefl(lt, c);
}

lem net13_sorts<T>(lt: rel_t, xs: list<T>)
    req is_swo::<T>(lt) == true &*& length(xs) == 13;
    ens is_perm(run_net(lt, xs, net13_gates()), xs) == true &*&
        is_sorted(lt, run_net(lt, xs, net13_gates())) == true;
{
    run_net_perm(lt, xs, net13_gates());
    let ys = run_net(lt, xs, net13_gates());
    run_net_length(lt, xs, net13_gates());
    net13_pair_ordered(lt, xs, 0);
    net13_pair_ordered(lt, xs, 1);
    net13_pair_ordered(lt, xs, 2);
    net13_pair_ordered(lt, xs, 3);
    net13_pair_ordered(lt, xs, 4);
    net13_pair_ordered(lt, xs, 5);
    net13_pair_ordered(lt, xs, 6);
    net13_pair_ordered(lt, xs, 7);
    net13_pair_ordered(lt, xs, 8);
    net13_pair_ordered(lt, xs, 9);
    net13_pair_ordered(lt, xs, 10);
    net13_pair_ordered(lt, xs, 11);
    match ys { nil => {} cons(y0, s1) => {
    match s1 { nil => {} cons(y1, s2) => {
    match s2 { nil => {} cons(y2, s3) => {
    match s3 { nil => {} cons(y3, s4) => {
    match s4 { nil => {} cons(y4, s5) => {
    match s5 { nil => {} cons(y5, s6) => {
    match s6 { nil => {} cons(y6, s7) => {
    match s7 { nil => {} cons(y7, s8) => {
    match s8 { nil => {} cons(y8, s9) => {
    match s9 { nil => {} cons(y9, s10) => {
    match s10 { nil => {} cons(y10, s11) => {
    match s11 { nil => {} cons(y11, s12) => {
    match s12 { nil => {} cons(y12, s13) => {
    }} }} }} }} }} }} }} }} }} }} }} }} }}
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

@*/
