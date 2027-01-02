/*@

lem count_agrees_or_absent<T>(support: list<T>, value: T, left: list<T>, right: list<T>)
    req same_counts_on(support, left, right) == true;
    ens occurrence_count(value, support) == 0 ||
        occurrence_count(value, left) == occurrence_count(value, right);
{
    match support {
        nil => {}
        cons(first, rest) => {
            if (value != first) {
                count_agrees_or_absent(rest, value, left, right);
            }
        }
    }
}

lem perm_count<T>(left: list<T>, right: list<T>, value: T)
    req is_perm(left, right) == true;
    ens occurrence_count(value, left) == occurrence_count(value, right);
{
    count_agrees_or_absent(left, value, left, right);
    count_agrees_or_absent(right, value, left, right);
}

lem same_counts_refl<T>(support: list<T>, values: list<T>)
    req true;
    ens same_counts_on(support, values, values) == true;
{
    match support {
        nil => {}
        cons(first, rest) => {
            same_counts_refl(rest, values);
        }
    }
}

lem perm_refl<T>(values: list<T>)
    req true;
    ens is_perm(values, values) == true;
{
    same_counts_refl(values, values);
}

lem perm_equal<T>(a: list<T>, b: list<T>)
    req a == b;
    ens is_perm(a, b) == true;
{
    perm_refl(a);
}

lem perm_sym_on<T>(support: list<T>, left: list<T>, right: list<T>)
    req is_perm(left, right) == true;
    ens same_counts_on(support, right, left) == true;
{
    match support {
        nil => {}
        cons(first, rest) => {
            perm_count(left, right, first);
            perm_sym_on(rest, left, right);
        }
    }
}

lem perm_sym<T>(left: list<T>, right: list<T>)
    req is_perm(left, right) == true;
    ens is_perm(right, left) == true;
{
    perm_sym_on(left, left, right);
    perm_sym_on(right, left, right);
}

lem perm_trans_on<T>(support: list<T>, left: list<T>, mid: list<T>, right: list<T>)
    req is_perm(left, mid) == true && is_perm(mid, right) == true;
    ens same_counts_on(support, left, right) == true;
{
    match support {
        nil => {}
        cons(first, rest) => {
            perm_count(left, mid, first);
            perm_count(mid, right, first);
            perm_trans_on(rest, left, mid, right);
        }
    }
}

lem perm_trans<T>(left: list<T>, mid: list<T>, right: list<T>)
    req is_perm(left, mid) == true && is_perm(mid, right) == true;
    ens is_perm(left, right) == true;
{
    perm_trans_on(left, left, mid, right);
    perm_trans_on(right, left, mid, right);
}

lem count_append<T>(value: T, left: list<T>, right: list<T>)
    req true;
    ens occurrence_count(value, append(left, right)) ==
        occurrence_count(value, left) + occurrence_count(value, right);
{
    match left {
        nil => {}
        cons(first, rest) => {
            count_append(value, rest, right);
        }
    }
}

lem perm_append_on<T>(
    support: list<T>, prefix: list<T>, suffix: list<T>,
    new_prefix: list<T>, new_suffix: list<T>)
    req is_perm(prefix, new_prefix) == true && is_perm(suffix, new_suffix) == true;
    ens same_counts_on(support, append(prefix, suffix), append(new_prefix, new_suffix)) == true;
{
    match support {
        nil => {}
        cons(first, rest) => {
            count_append(first, prefix, suffix);
            count_append(first, new_prefix, new_suffix);
            perm_count(prefix, new_prefix, first);
            perm_count(suffix, new_suffix, first);
            perm_append_on(rest, prefix, suffix, new_prefix, new_suffix);
        }
    }
}

lem perm_append<T>(prefix: list<T>, suffix: list<T>, new_prefix: list<T>, new_suffix: list<T>)
    req is_perm(prefix, new_prefix) == true && is_perm(suffix, new_suffix) == true;
    ens is_perm(append(prefix, suffix), append(new_prefix, new_suffix)) == true;
{
    perm_append_on(append(prefix, suffix), prefix, suffix, new_prefix, new_suffix);
    perm_append_on(append(new_prefix, new_suffix), prefix, suffix, new_prefix, new_suffix);
}

fix replace_at<T>(index: i32, value: T, values: list<T>) -> list<T> {
    match values {
        nil => nil,
        cons(first, rest) =>
            if index == 0 { cons(value, rest) } else { cons(first, replace_at(index - 1, value, rest)) }
    }
}

lem replace_length<T>(index: i32, value: T, values: list<T>)
    req true;
    ens length(replace_at(index, value, values)) == length(values);
{
    match values {
        nil => {}
        cons(first, rest) => {
            if (index != 0) {
                replace_length(index - 1, value, rest);
            }
        }
    }
}

lem count_replace<T>(index: i32, value: T, values: list<T>, probe: T)
    req 0 <= index && index < length(values);
    ens occurrence_count(probe, replace_at(index, value, values)) +
            (if nth(index, values) == probe { 1 } else { 0 }) ==
        occurrence_count(probe, values) + (if value == probe { 1 } else { 0 });
{
    match values {
        nil => {}
        cons(first, rest) => {
            if (index != 0) {
                count_replace(index - 1, value, rest, probe);
            }
        }
    }
}

lem perm_replace_on<T>(
    support: list<T>, left: list<T>, right: list<T>, i: i32, j: i32, value: T)
    req is_perm(left, right) == true && 0 <= i && i < length(left) &&
        0 <= j && j < length(right) && nth(i, left) == nth(j, right);
    ens same_counts_on(support, replace_at(i, value, left), replace_at(j, value, right)) == true;
{
    match support {
        nil => {}
        cons(first, rest) => {
            perm_count(left, right, first);
            count_replace(i, value, left, first);
            count_replace(j, value, right, first);
            perm_replace_on(rest, left, right, i, j, value);
        }
    }
}

lem perm_replace<T>(left: list<T>, right: list<T>, i: i32, j: i32, value: T)
    req is_perm(left, right) == true && 0 <= i && i < length(left) &&
        0 <= j && j < length(right) && nth(i, left) == nth(j, right);
    ens is_perm(replace_at(i, value, left), replace_at(j, value, right)) == true;
{
    replace_length(i, value, left);
    replace_length(j, value, right);
    perm_replace_on(replace_at(i, value, left), left, right, i, j, value);
    perm_replace_on(replace_at(j, value, right), left, right, i, j, value);
}

lem replace_at_other<T>(index: i32, other: i32, value: T, values: list<T>)
    req 0 <= index && index < length(values) &&
        0 <= other && other < length(values) && index != other;
    ens nth(other, replace_at(index, value, values)) == nth(other, values);
{
    match values {
        nil => {}
        cons(first, rest) => {
            if (index != 0 && other != 0) {
                replace_at_other(index - 1, other - 1, value, rest);
            }
        }
    }
}

fix swap_at<T>(i: i32, j: i32, values: list<T>) -> list<T> {
    if i == j {
        values
    } else {
        replace_at(j, nth(i, values), replace_at(i, nth(j, values), values))
    }
}

lem perm_swap_on<T>(support: list<T>, values: list<T>, i: i32, j: i32)
    req 0 <= i && i < length(values) && 0 <= j && j < length(values);
    ens same_counts_on(support, values, swap_at(i, j, values)) == true;
{
    match support {
        nil => {}
        cons(first, rest) => {
            if (i != j) {
                let first_write = replace_at(i, nth(j, values), values);
                replace_length(i, nth(j, values), values);
                replace_at_other(i, j, nth(j, values), values);
                count_replace(i, nth(j, values), values, first);
                count_replace(j, nth(i, values), first_write, first);
            }
            perm_swap_on(rest, values, i, j);
        }
    }
}

lem perm_swap<T>(values: list<T>, i: i32, j: i32)
    req 0 <= i && i < length(values) && 0 <= j && j < length(values);
    ens is_perm(values, swap_at(i, j, values)) == true;
{
    if (i != j) {
        replace_length(i, nth(j, values), values);
        replace_length(j, nth(i, values), replace_at(i, nth(j, values), values));
    }
    perm_swap_on(values, values, i, j);
    perm_swap_on(swap_at(i, j, values), values, i, j);
}

lem forall_at<T>(values: list<T>, condition: fix(T, bool), index: i32)
    req forall(values, condition) == true && 0 <= index && index < length(values);
    ens condition(nth(index, values)) == true;
{
    match values {
        nil => {}
        cons(first, rest) => {
            if (index != 0) {
                forall_at(rest, condition, index - 1);
            }
        }
    }
}

lem swo_at<T>(less: fix(T, T, bool), values: list<T>, i: i32, j: i32, k: i32)
    req is_swo_on_list(less, values) == true &&
        0 <= i && i < length(values) && 0 <= j && j < length(values) && 0 <= k && k < length(values);
    ens !less(nth(i, values), nth(i, values)) &&
        swo_triple(less, nth(i, values), nth(j, values), nth(k, values)) == true;
{
    forall_at(values, (swo_element)(less, values), i);
    forall_at(values, (swo_pair)(less, values, nth(i, values)), j);
    forall_at(values, (swo_triple)(less, nth(i, values), nth(j, values)), k);
}

lem sorted_at<T>(less: fix(T, T, bool), values: list<T>, i: i32, j: i32)
    req is_sorted(less, values) == true && 0 <= i && i < j && j < length(values);
    ens !less(nth(j, values), nth(i, values));
{
    match values {
        nil => {}
        cons(first, rest) => {
            if (i == 0) {
                forall_at(rest, (not_before)(less, first), j - 1);
            } else {
                sorted_at(less, rest, i - 1, j - 1);
            }
        }
    }
}


lem count_index<T>(value: T, values: list<T>) -> i32
    req 0 < occurrence_count(value, values);
    ens 0 <= result && result < length(values) && nth(result, values) == value;
{
    match values {
        nil => {}
        cons(first, rest) => {
            if (value == first) {
                return 0;
            }
            return 1 + count_index(value, rest);
        }
    }
}

lem count_nonnegative<T>(value: T, values: list<T>)
    req true;
    ens 0 <= occurrence_count(value, values);
{
    match values {
        nil => {}
        cons(first, rest) => { count_nonnegative(value, rest); }
    }
}

lem count_at<T>(values: list<T>, i: i32)
    req 0 <= i && i < length(values);
    ens 0 < occurrence_count(nth(i, values), values);
{
    match values {
        nil => {}
        cons(first, rest) => {
            if (i == 0) {
                count_nonnegative(first, rest);
            } else {
                count_at(rest, i - 1);
            }
        }
    }
}

lem swo_on_values<T>(less: fix(T, T, bool), domain: list<T>, a: T, b: T, c: T)
    req is_swo_on_list(less, domain) == true && 0 < occurrence_count(a, domain) &&
        0 < occurrence_count(b, domain) && 0 < occurrence_count(c, domain);
    ens !less(a, a) && swo_triple(less, a, b, c) == true;
{
    let i = count_index(a, domain);
    let j = count_index(b, domain);
    let k = count_index(c, domain);
    swo_at(less, domain, i, j, k);
}

lem swo_weak_trans<T>(less: fix(T, T, bool), domain: list<T>, a: T, b: T, c: T)
    req is_swo_on_list(less, domain) == true && 0 < occurrence_count(a, domain) &&
        0 < occurrence_count(b, domain) && 0 < occurrence_count(c, domain) &&
        !less(b, a) && !less(c, b);
    ens !less(c, a);
{
    swo_on_values(less, domain, c, a, b);
    swo_on_values(less, domain, b, c, a);
    swo_on_values(less, domain, a, b, c);
}

lem map_length<T, U>(f: fix(T, U), values: list<T>)
    req true;
    ens length(map(f, values)) == length(values);
{
    match values {
        nil => {}
        cons(first, rest) => { map_length(f, rest); }
    }
}

lem map_at<T, U>(f: fix(T, U), values: list<T>, i: i32)
    req 0 <= i && i < length(values);
    ens nth(i, map(f, values)) == f(nth(i, values));
{
    match values {
        nil => {}
        cons(first, rest) => {
            if (i != 0) {
                map_at(f, rest, i - 1);
            }
        }
    }
}

lem map_replace_at<T, U>(f: fix(T, U), values: list<T>, i: i32, value: T)
    req 0 <= i && i < length(values);
    ens map(f, replace_at(i, value, values)) == replace_at(i, f(value), map(f, values));
{
    match values {
        nil => {}
        cons(first, rest) => {
            if (i != 0) {
                map_replace_at(f, rest, i - 1, value);
            }
        }
    }
}

lem map_swap_at<T, U>(f: fix(T, U), values: list<T>, i: i32, j: i32)
    req 0 <= i && i < length(values) && 0 <= j && j < length(values);
    ens map(f, swap_at(i, j, values)) == swap_at(i, j, map(f, values));
{
    if (i != j) {
        let first_write = replace_at(i, nth(j, values), values);
        replace_length(i, nth(j, values), values);
        map_at(f, values, i);
        map_at(f, values, j);
        map_replace_at(f, values, i, nth(j, values));
        map_replace_at(f, first_write, j, nth(i, values));
    }
}

lem replace_at_same<T>(values: list<T>, i: i32)
    req 0 <= i && i < length(values);
    ens replace_at(i, nth(i, values), values) == values;
{
    match values {
        nil => {}
        cons(first, rest) => {
            if (i != 0) {
                replace_at_same(rest, i - 1);
            }
        }
    }
}

lem swap_equal<T>(values: list<T>, i: i32, j: i32)
    req 0 <= i && i < length(values) && 0 <= j && j < length(values) &&
        nth(i, values) == nth(j, values);
    ens swap_at(i, j, values) == values;
{
    replace_at_same(values, i);
    replace_at_same(values, j);
}

fix int_less(a: i32, b: i32) -> bool { a < b }

fix threshold_01<T>(less: fix(T, T, bool), pivot: T, value: T) -> i32 {
    if less(value, pivot) { 0 } else { 1 }
}

lem threshold_01_eval<T>(less: fix(T, T, bool), pivot: T, value: T)
    req true;
    ens ((threshold_01)(less, pivot))(value) == (if less(value, pivot) { 0 } else { 1 });
{}

lem threshold_01_at<T>(less: fix(T, T, bool), pivot: T, values: list<T>, k: i32)
    req 0 <= k && k < length(values);
    ens nth(k, map((threshold_01)(less, pivot), values)) == 0 ||
        nth(k, map((threshold_01)(less, pivot), values)) == 1;
{
    let project = (threshold_01)(less, pivot);
    map_at(project, values, k);
    threshold_01_eval(less, pivot, nth(k, values));
}

fix compare_exchange<T>(less: fix(T, T, bool), values: list<T>, i: i32, j: i32) -> list<T> {
    if less(nth(j, values), nth(i, values)) { swap_at(i, j, values) } else { values }
}

lem forall_counterexample<T>(values: list<T>, condition: fix(T, bool)) -> i32
    req !forall(values, condition);
    ens 0 <= result && result < length(values) && !condition(nth(result, values));
{
    match values {
        nil => {}
        cons(first, rest) => {
            if (!condition(first)) {
                return 0;
            }
            return 1 + forall_counterexample(rest, condition);
        }
    }
}

inductive inversion = inversion(i32, i32);

lem unsorted_witness<T>(less: fix(T, T, bool), values: list<T>) -> inversion
    req !is_sorted(less, values);
    ens result == inversion(?i, ?j) &*& 0 <= i &*& i < j &*& j < length(values) &*&
        less(nth(j, values), nth(i, values)) == true;
{
    match values {
        nil => {}
        cons(first, rest) => {
            let ordered = (not_before)(less, first);
            if (!forall(rest, ordered)) {
                let position = forall_counterexample(rest, ordered);
                return inversion(0, position + 1);
            }
            let smaller = unsorted_witness(less, rest);
            match smaller {
                inversion(i, j) => { return inversion(i + 1, j + 1); }
            }
        }
    }
}

pred cswap_step<T>(less: fix(T, T, bool), v_in: list<T>, i: i32, j: i32, v_out: list<T>) =
    v_out == compare_exchange(less, v_in, i, j);

lem cswap_step_drop<T>(less: fix(T, T, bool), v_in: list<T>, i: i32, j: i32, v_out: list<T>)
    req cswap_step(less, v_in, i, j, v_out);
    ens true;
{
    open cswap_step(less, v_in, i, j, v_out);
}

lem length_compare_exchange<T>(less: fix(T, T, bool), values: list<T>, i: i32, j: i32)
    req 0 <= i && i < length(values) && 0 <= j && j < length(values);
    ens length(compare_exchange(less, values, i, j)) == length(values);
{
    if (less(nth(j, values), nth(i, values))) {
        if (i != j) {
            replace_length(i, nth(j, values), values);
            replace_length(j, nth(i, values), replace_at(i, nth(j, values), values));
        }
    }
}

lem cswap_step_perm<T>(less: fix(T, T, bool), base: list<T>, cur: list<T>, i: i32, j: i32, nxt: list<T>)
    req cswap_step(less, cur, i, j, nxt) &*& is_perm(base, cur) == true &&
        0 <= i && i < length(cur) && 0 <= j && j < length(cur);
    ens cswap_step(less, cur, i, j, nxt) &*& is_perm(base, nxt) == true && length(nxt) == length(cur);
{
    open cswap_step(less, cur, i, j, nxt);
    length_compare_exchange(less, cur, i, j);
    if (less(nth(j, cur), nth(i, cur))) {
        perm_swap(cur, i, j);
        perm_trans(base, cur, swap_at(i, j, cur));
    }
    close cswap_step(less, cur, i, j, nxt);
}

lem cswap_step_project<T>(
    less: fix(T, T, bool), domain: list<T>, cur: list<T>, pivot: T, i: i32, j: i32, nxt: list<T>,
    bits_cur: list<i32>, bits_nxt: list<i32>, a: i32, b: i32, lo: i32, hi: i32)
    req cswap_step(less, cur, i, j, nxt) &*&
        is_swo_on_list(less, domain) == true &&
        is_perm(domain, cur) == true &&
        0 < occurrence_count(pivot, domain) &&
        0 <= i && i < j && j < length(cur) &&
        map((threshold_01)(less, pivot), cur) == bits_cur &&
        nth(i, bits_cur) == a && nth(j, bits_cur) == b &&
        lo == (if a <= b { a } else { b }) &&
        hi == (if a <= b { b } else { a }) &&
        bits_nxt == replace_at(j, hi, replace_at(i, lo, bits_cur));
    ens cswap_step(less, cur, i, j, nxt) &*&
        map((threshold_01)(less, pivot), nxt) == bits_nxt;
{
    open cswap_step(less, cur, i, j, nxt);
    let va = nth(i, cur);
    let vb = nth(j, cur);
    let project = (threshold_01)(less, pivot);
    count_at(cur, i);
    count_at(cur, j);
    perm_count(domain, cur, va);
    perm_count(domain, cur, vb);
    map_length(project, cur);
    map_at(project, cur, i);
    map_at(project, cur, j);
    threshold_01_eval(less, pivot, va);
    threshold_01_eval(less, pivot, vb);
    if (less(vb, va)) {
        map_swap_at(project, cur, i, j);
        swo_on_values(less, domain, vb, va, pivot);
        if (a <= b) {
            assert a == b;
            swap_equal(bits_cur, i, j);
            replace_at_same(bits_cur, i);
            replace_at_same(bits_cur, j);
        }
        assert map(project, nxt) == bits_nxt;
    } else {
        if (a > b) {
            swo_weak_trans(less, domain, pivot, va, vb);
            assert false;
        }
        replace_at_same(bits_cur, i);
        replace_at_same(bits_cur, j);
        assert map(project, nxt) == bits_nxt;
    }
    close cswap_step(less, cur, i, j, nxt);
}

lem bit01_minmax(a: i32, b: i32)
    req (a == 0 || a == 1) && (b == 0 || b == 1);
    ens ((if a <= b { a } else { b }) == 0 || (if a <= b { a } else { b }) == 1) &&
        ((if a <= b { b } else { a }) == 0 || (if a <= b { b } else { a }) == 1) &&
        (((if a <= b { a } else { b }) == 1) == ((a == 1) && (b == 1))) &&
        (((if a <= b { b } else { a }) == 1) == ((a == 1) || (b == 1)));
{
    if (a == 1) { if (b == 1) {} else {} } else { if (b == 1) {} else {} }
}

fix int_ge_0(y: i32) -> bool { 0 <= y }
fix int_eq_1(y: i32) -> bool { y == 1 }
fix is_01_nondec(xs: list<i32>) -> bool {
    match xs {
        nil => true,
        cons(h, t) => if h == 1 { forall(t, int_eq_1) } else { h == 0 && is_01_nondec(t) }
    }
}

lem int_not_before_all(x: i32, ys: list<i32>)
    req (x == 0 && forall(ys, int_ge_0) == true) || (x == 1 && forall(ys, int_eq_1) == true);
    ens forall(ys, (not_before)(int_less, x)) == true;
{
    match ys {
        nil => {}
        cons(h, t) => {
            if (x == 0) {
                assert ((not_before)(int_less, 0))(h) == true;
                int_not_before_all(x, t);
            } else {
                assert ((not_before)(int_less, 1))(h) == true;
                int_not_before_all(x, t);
            }
        }
    }
}

lem sorted_01_list(xs: list<i32>, seen_one: bool)
    req if seen_one { forall(xs, int_eq_1) == true } else { is_01_nondec(xs) == true };
    ens is_sorted(int_less, xs) == true && forall(xs, int_ge_0) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if (seen_one) {
                sorted_01_list(t, true);
                int_not_before_all(1, t);
            } else {
                if (h == 1) {
                    sorted_01_list(t, true);
                    int_not_before_all(1, t);
                } else {
                    sorted_01_list(t, false);
                    int_not_before_all(0, t);
                }
            }
        }
    }
}

pred i32_cswap_out(a: i32, b: i32, lo: i32, hi: i32) =
    ((lo == 1) == ((a == 1) && (b == 1))) &*&
    ((hi == 1) == (if a == 1 { true } else { b == 1 }));

lem cswap_step_project_01<T>(
    less: fix(T, T, bool), domain: list<T>, cur: list<T>, pivot: T, i: i32, j: i32, nxt: list<T>,
    bits_cur: list<i32>, a: i32, b: i32)
    req cswap_step(less, cur, i, j, nxt) &*&
        is_swo_on_list(less, domain) == true &*&
        is_perm(domain, cur) == true &*&
        0 < occurrence_count(pivot, domain) &*&
        0 <= i &*& i < j &*& j < length(cur) &*&
        map((threshold_01)(less, pivot), cur) == bits_cur &*&
        nth(i, bits_cur) == a &*& nth(j, bits_cur) == b;
    ens cswap_step(less, cur, i, j, nxt) &*&
        i32_cswap_out(a, b, ?lo, ?hi) &*&
        map((threshold_01)(less, pivot), nxt) == replace_at(j, hi, replace_at(i, lo, bits_cur));
{
    threshold_01_at(less, pivot, cur, i);
    threshold_01_at(less, pivot, cur, j);
    let lo = if a <= b { a } else { b };
    let hi = if a <= b { b } else { a };
    bit01_minmax(a, b);
    cswap_step_project(less, domain, cur, pivot, i, j, nxt, bits_cur,
        replace_at(j, hi, replace_at(i, lo, bits_cur)), a, b, lo, hi);
    if (a == 1) { if (b == 1) {} else {} } else { if (b == 1) {} else {} }
    close i32_cswap_out(a, b, lo, hi);
}

lem unpack_i32_9(xs: list<i32>)
    req length(xs) == 9;
    ens xs == [nth(0, xs), nth(1, xs), nth(2, xs), nth(3, xs), nth(4, xs), nth(5, xs), nth(6, xs), nth(7, xs),
        nth(8, xs)];
{
    match xs { nil => {} cons(x0, r0) => {
        match r0 { nil => {} cons(x1, r1) => {
            match r1 { nil => {} cons(x2, r2) => {
                match r2 { nil => {} cons(x3, r3) => {
                    match r3 { nil => {} cons(x4, r4) => {
                        match r4 { nil => {} cons(x5, r5) => {
                            match r5 { nil => {} cons(x6, r6) => {
                                match r6 { nil => {} cons(x7, r7) => {
                                    match r7 { nil => {} cons(x8, r8) => {
                                        match r8 { nil => {} cons(extra, tail) => {} }
                                    } }
                                } }
                            } }
                        } }
                    } }
                } }
            } }
        } }
    } }
}

lem sorted_i32_spine_9(b0: i32, b1: i32, b2: i32, b3: i32, b4: i32, b5: i32, b6: i32, b7: i32, b8: i32)
    req (b0 == 0 || b0 == 1) &*& (b1 == 0 || b1 == 1) &*& (b2 == 0 || b2 == 1) &*& (b3 == 0 || b3 == 1) &*&
        (b4 == 0 || b4 == 1) &*& (b5 == 0 || b5 == 1) &*& (b6 == 0 || b6 == 1) &*& (b7 == 0 || b7 == 1) &*&
        (b8 == 0 || b8 == 1) &*& (!(b0 == 1) || (b1 == 1)) &*& (!(b1 == 1) || (b2 == 1)) &*&
        (!(b2 == 1) || (b3 == 1)) &*& (!(b3 == 1) || (b4 == 1)) &*& (!(b4 == 1) || (b5 == 1)) &*&
        (!(b5 == 1) || (b6 == 1)) &*& (!(b6 == 1) || (b7 == 1)) &*& (!(b7 == 1) || (b8 == 1));
    ens is_sorted(int_less, [b0, b1, b2, b3, b4, b5, b6, b7, b8]) == true;
{
    if (b0 == 1) {
        assert b1 == 1;
            assert b2 == 1;
                assert b3 == 1;
                    assert b4 == 1;
                        assert b5 == 1;
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8], false);
    } else {
        if (b1 == 1) {
            assert b2 == 1;
                assert b3 == 1;
                    assert b4 == 1;
                        assert b5 == 1;
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8], false);
        } else {
            if (b2 == 1) {
                assert b3 == 1;
                    assert b4 == 1;
                        assert b5 == 1;
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8], false);
            } else {
                if (b3 == 1) {
                    assert b4 == 1;
                        assert b5 == 1;
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8], false);
                } else {
                    if (b4 == 1) {
                        assert b5 == 1;
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8], false);
                    } else {
                        if (b5 == 1) {
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8], false);
                        } else {
                            if (b6 == 1) {
                                assert b7 == 1;
                                    assert b8 == 1;
                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8], false);
                            } else {
                                if (b7 == 1) {
                                    assert b8 == 1;
                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8], false);
                                } else {
                                    if (b8 == 1) {
                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8], false);
                                    } else {
                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8], false);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

fix sort9_inv_5(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool
) -> bool {
    (if p0 {
        (if p2 {
            (p3 && (if p4 { (p5 && (p7 && (p8))) } else { (p5 && (p7)) }))
        } else {
            (p3 && (if p4 { (p7 && (p8)) } else { (p7) }))
        })
    } else {
        (if p1 {
            (if p2 {
                (if p4 { (p5 && (p7 && (p8))) } else { (p5 && (p7)) })
            } else {
                (if p4 { (p7 && (p8)) } else { (p7) })
            })
        } else {
            (if p2 { (if p4 { (p5 && (p8)) } else { (p5) }) } else { (if p4 { (p8) } else { true }) })
        })
    })
}

lem sort9_stage_0_5(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, q0_lo: bool,
    q0_hi: bool, q1_lo: bool, q1_hi: bool, q2_lo: bool, q2_hi: bool, q3_lo: bool, q3_hi: bool, q4_lo: bool,
    q4_hi: bool
)
    req (q0_lo == (p0 && p3)) && (q0_hi == (p0 || p3)) && (q1_lo == (p1 && p7)) && (q1_hi == (p1 || p7)) &&
        (q2_lo == (p2 && p5)) && (q2_hi == (p2 || p5)) && (q3_lo == (p4 && p8)) && (q3_hi == (p4 || p8)) &&
        (q4_lo == (q0_lo && q1_hi)) && (q4_hi == (q0_lo || q1_hi));
    ens sort9_inv_5(q4_lo, q1_lo, q2_lo, q0_hi, q3_lo, q2_hi, p6, q4_hi, q3_hi) == true;
{
    if (p0) {
        if (p1) {
            if (p2) {
                if (p3) {
                } else {
                }
            } else {
                if (p3) {
                } else {
                }
            }
        } else {
            if (p2) {
                if (p3) {
                } else {
                }
            } else {
                if (p3) {
                } else {
                }
            }
        }
    } else {
        if (p1) {
            if (p2) {
                if (p3) {
                } else {
                }
            } else {
                if (p3) {
                } else {
                }
            }
        } else {
            if (p2) {
                if (p3) {
                } else {
                }
            } else {
                if (p3) {
                } else {
                }
            }
        }
    }
}

pred sort9_pred_5(xs: list<i32>) = sort9_inv_5((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1)) == true;

lem sort9_lift_0_5<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v0: list<T>, v1: list<T>, v2: list<T>, v3: list<T>,
    v4: list<T>, v5: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v0) == true &&
        length(v0) == 9 && 0 < occurrence_count(pivot, domain) &*& cswap_step(less, v0, 0, 3, v1) &*&
            cswap_step(less, v1, 1, 7, v2) &*& cswap_step(less, v2, 2, 5, v3) &*&
            cswap_step(less, v3, 4, 8, v4) &*& cswap_step(less, v4, 0, 7, v5);
    ens is_perm(domain, v5) == true && length(v5) == 9 &*& sort9_pred_5(map((threshold_01)(less, pivot), v5));
{
    let project = (threshold_01)(less, pivot);
    let bits_in = map(project, v0);
    map_length(project, v0);
    unpack_i32_9(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8];
    cswap_step_perm(less, domain, v0, 0, 3, v1);
    cswap_step_project_01(less, domain, v0, pivot, 0, 3, v1, [b0, b1, b2, b3, b4, b5, b6, b7, b8], b0, b3);
    open i32_cswap_out(b0, b3, ?w0_lo, ?w0_hi);
    assert map(project, v1) == [w0_lo, b1, b2, w0_hi, b4, b5, b6, b7, b8];
    cswap_step_perm(less, domain, v1, 1, 7, v2);
    cswap_step_project_01(less, domain, v1, pivot, 1, 7, v2, [w0_lo, b1, b2, w0_hi, b4, b5, b6, b7, b8], b1, b7);
    open i32_cswap_out(b1, b7, ?w1_lo, ?w1_hi);
    assert map(project, v2) == [w0_lo, w1_lo, b2, w0_hi, b4, b5, b6, w1_hi, b8];
    cswap_step_perm(less, domain, v2, 2, 5, v3);
    cswap_step_project_01(less, domain, v2, pivot, 2, 5, v3, [w0_lo, w1_lo, b2, w0_hi, b4, b5, b6, w1_hi, b8], b2, b5);
    open i32_cswap_out(b2, b5, ?w2_lo, ?w2_hi);
    assert map(project, v3) == [w0_lo, w1_lo, w2_lo, w0_hi, b4, w2_hi, b6, w1_hi, b8];
    cswap_step_perm(less, domain, v3, 4, 8, v4);
    cswap_step_project_01(less, domain, v3, pivot, 4, 8, v4,
        [w0_lo, w1_lo, w2_lo, w0_hi, b4, w2_hi, b6, w1_hi, b8], b4, b8);
    open i32_cswap_out(b4, b8, ?w3_lo, ?w3_hi);
    assert map(project, v4) == [w0_lo, w1_lo, w2_lo, w0_hi, w3_lo, w2_hi, b6, w1_hi, w3_hi];
    cswap_step_perm(less, domain, v4, 0, 7, v5);
    cswap_step_project_01(less, domain, v4, pivot, 0, 7, v5,
        [w0_lo, w1_lo, w2_lo, w0_hi, w3_lo, w2_hi, b6, w1_hi, w3_hi], w0_lo, w1_hi);
    open i32_cswap_out(w0_lo, w1_hi, ?w4_lo, ?w4_hi);
    assert map(project, v5) == [w4_lo, w1_lo, w2_lo, w0_hi, w3_lo, w2_hi, b6, w4_hi, w3_hi];
    sort9_stage_0_5((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (w0_lo == 1), (w0_hi == 1), (w1_lo == 1), (w1_hi == 1), (w2_lo == 1), (w2_hi == 1),
        (w3_lo == 1), (w3_hi == 1), (w4_lo == 1), (w4_hi == 1));
    close sort9_pred_5(map(project, v5));
    cswap_step_drop(less, v0, 0, 3, v1);
    cswap_step_drop(less, v1, 1, 7, v2);
    cswap_step_drop(less, v2, 2, 5, v3);
    cswap_step_drop(less, v3, 4, 8, v4);
    cswap_step_drop(less, v4, 0, 7, v5);
}

fix sort9_inv_10(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool
) -> bool {
    (if p0 {
        (p2 && (p3 && (p4 && (p6 && (p7 && (p8))))))
    } else {
        (if p1 {
            (p3 && (if p5 { (p6 && (p7 && (p8))) } else { (p7 && (p8)) }))
        } else {
            (if p2 {
                (if p3 {
                    (if p4 {
                        (if p5 { (p6 && (p8)) } else { (if p6 { (p8) } else { (p7 && (p8)) }) })
                    } else {
                        (if p5 { (p6 && (p7 && (p8))) } else { (p7 && (p8)) })
                    })
                } else {
                    (if p4 { (p6 && (p8)) } else { (if p5 { (p6 && (p7 && (p8))) } else { (p7 && (p8)) }) })
                })
            } else {
                (if p3 {
                    (if p4 {
                        (if p5 {
                            (p6 && (if p7 { true } else { (p8) }))
                        } else {
                            (if p6 { (if p7 { true } else { (p8) }) } else { (p8) })
                        })
                    } else {
                        (if p5 {
                            (p6 && (if p7 { true } else { (p8) }))
                        } else {
                            (if p7 { true } else { (p8) })
                        })
                    })
                } else {
                    (if p4 {
                        (if p5 { (p6) } else { (if p6 { true } else { (p8) }) })
                    } else {
                        (if p5 { (p6) } else { true })
                    })
                })
            })
        })
    })
}

lem sort9_stage_5_10(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, q5_lo: bool,
    q5_hi: bool, q6_lo: bool, q6_hi: bool, q7_lo: bool, q7_hi: bool, q8_lo: bool, q8_hi: bool, q9_lo: bool,
    q9_hi: bool
)
    req sort9_inv_5(p0, p1, p2, p3, p4, p5, p6, p7, p8) == true && (q5_lo == (p2 && p4)) &&
        (q5_hi == (p2 || p4)) && (q6_lo == (p3 && p8)) && (q6_hi == (p3 || p8)) && (q7_lo == (p5 && p6)) &&
        (q7_hi == (p5 || p6)) && (q8_lo == (p0 && q5_lo)) && (q8_hi == (p0 || q5_lo)) &&
        (q9_lo == (p1 && q6_lo)) && (q9_hi == (p1 || q6_lo));
    ens sort9_inv_10(q8_lo, q9_lo, q8_hi, q9_hi, q5_hi, q7_lo, q7_hi, p7, q6_hi) == true;
{
    if (p0) {
        if (p1) {
            if (p2) {
            } else {
                    if (p4) {
                    } else {
                    }
            }
        } else {
            if (p2) {
            } else {
                    if (p4) {
                    } else {
                    }
            }
        }
    } else {
        if (p1) {
            if (p2) {
                if (p3) {
                } else {
                }
            } else {
                if (p3) {
                    if (p4) {
                    } else {
                    }
                } else {
                    if (p4) {
                    } else {
                    }
                }
            }
        } else {
            if (p2) {
                if (p3) {
                    if (p4) {
                    } else {
                    }
                } else {
                    if (p4) {
                    } else {
                    }
                }
            } else {
                if (p3) {
                    if (p4) {
                    } else {
                    }
                } else {
                    if (p4) {
                    } else {
                    }
                }
            }
        }
    }
}

pred sort9_pred_10(xs: list<i32>) = sort9_inv_10((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1)) == true;

lem sort9_lift_5_10<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v5: list<T>, v6: list<T>, v7: list<T>, v8: list<T>,
    v9: list<T>, v10: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v5) == true &&
        length(v5) == 9 && 0 < occurrence_count(pivot, domain) &*&
            sort9_pred_5(map((threshold_01)(less, pivot), v5)) &*& cswap_step(less, v5, 2, 4, v6) &*&
            cswap_step(less, v6, 3, 8, v7) &*& cswap_step(less, v7, 5, 6, v8) &*&
            cswap_step(less, v8, 0, 2, v9) &*& cswap_step(less, v9, 1, 3, v10);
    ens is_perm(domain, v10) == true && length(v10) == 9 &*& sort9_pred_10(map((threshold_01)(less, pivot), v10));
{
    let project = (threshold_01)(less, pivot);
    open sort9_pred_5(map(project, v5));
    let bits_in = map(project, v5);
    map_length(project, v5);
    unpack_i32_9(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8];
    cswap_step_perm(less, domain, v5, 2, 4, v6);
    cswap_step_project_01(less, domain, v5, pivot, 2, 4, v6, [b0, b1, b2, b3, b4, b5, b6, b7, b8], b2, b4);
    open i32_cswap_out(b2, b4, ?w5_lo, ?w5_hi);
    assert map(project, v6) == [b0, b1, w5_lo, b3, w5_hi, b5, b6, b7, b8];
    cswap_step_perm(less, domain, v6, 3, 8, v7);
    cswap_step_project_01(less, domain, v6, pivot, 3, 8, v7, [b0, b1, w5_lo, b3, w5_hi, b5, b6, b7, b8], b3, b8);
    open i32_cswap_out(b3, b8, ?w6_lo, ?w6_hi);
    assert map(project, v7) == [b0, b1, w5_lo, w6_lo, w5_hi, b5, b6, b7, w6_hi];
    cswap_step_perm(less, domain, v7, 5, 6, v8);
    cswap_step_project_01(less, domain, v7, pivot, 5, 6, v8, [b0, b1, w5_lo, w6_lo, w5_hi, b5, b6, b7, w6_hi], b5, b6);
    open i32_cswap_out(b5, b6, ?w7_lo, ?w7_hi);
    assert map(project, v8) == [b0, b1, w5_lo, w6_lo, w5_hi, w7_lo, w7_hi, b7, w6_hi];
    cswap_step_perm(less, domain, v8, 0, 2, v9);
    cswap_step_project_01(less, domain, v8, pivot, 0, 2, v9,
        [b0, b1, w5_lo, w6_lo, w5_hi, w7_lo, w7_hi, b7, w6_hi], b0, w5_lo);
    open i32_cswap_out(b0, w5_lo, ?w8_lo, ?w8_hi);
    assert map(project, v9) == [w8_lo, b1, w8_hi, w6_lo, w5_hi, w7_lo, w7_hi, b7, w6_hi];
    cswap_step_perm(less, domain, v9, 1, 3, v10);
    cswap_step_project_01(less, domain, v9, pivot, 1, 3, v10,
        [w8_lo, b1, w8_hi, w6_lo, w5_hi, w7_lo, w7_hi, b7, w6_hi], b1, w6_lo);
    open i32_cswap_out(b1, w6_lo, ?w9_lo, ?w9_hi);
    assert map(project, v10) == [w8_lo, w9_lo, w8_hi, w9_hi, w5_hi, w7_lo, w7_hi, b7, w6_hi];
    sort9_stage_5_10((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (w5_lo == 1), (w5_hi == 1), (w6_lo == 1), (w6_hi == 1), (w7_lo == 1), (w7_hi == 1),
        (w8_lo == 1), (w8_hi == 1), (w9_lo == 1), (w9_hi == 1));
    close sort9_pred_10(map(project, v10));
    cswap_step_drop(less, v5, 2, 4, v6);
    cswap_step_drop(less, v6, 3, 8, v7);
    cswap_step_drop(less, v7, 5, 6, v8);
    cswap_step_drop(less, v8, 0, 2, v9);
    cswap_step_drop(less, v9, 1, 3, v10);
}

fix sort9_inv_15(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool
) -> bool {
    (if p0 {
        (if p1 {
            (p2 && (p3 && (p4 && (p5 && (p6 && (p7 && (p8)))))))
        } else {
            (p2 && (p3 && (p5 && (p6 && (p7 && (p8))))))
        })
    } else {
        (if p1 {
            (p3 && (p4 && (p5 && (p6 && (p7 && (p8))))))
        } else {
            (if p2 {
                (if p3 {
                    (p6 && (p7 && (p8)))
                } else {
                    (if p4 {
                        (p6 && (p7 && (p8)))
                    } else {
                        (if p5 { (p6 && (p7 && (p8))) } else { (p7 && (p8)) })
                    })
                })
            } else {
                (if p3 {
                    (if p4 {
                        (p6 && (p7 && (p8)))
                    } else {
                        (if p5 { (p6 && (p7 && (p8))) } else { (p6 && (p8)) })
                    })
                } else {
                    (if p4 {
                        (if p5 { (p6 && (p7 && (p8))) } else { (p6 && (p7)) })
                    } else {
                        (if p5 {
                            (p7 && (p8))
                        } else {
                            (if p6 { true } else { (if p7 { (p8) } else { true }) })
                        })
                    })
                })
            })
        })
    })
}

lem sort9_stage_10_15(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, q10_lo: bool,
    q10_hi: bool, q11_lo: bool, q11_hi: bool, q12_lo: bool, q12_hi: bool, q13_lo: bool, q13_hi: bool,
    q14_lo: bool, q14_hi: bool
)
    req sort9_inv_10(p0, p1, p2, p3, p4, p5, p6, p7, p8) == true && (q10_lo == (p4 && p5)) &&
        (q10_hi == (p4 || p5)) && (q11_lo == (p7 && p8)) && (q11_hi == (p7 || p8)) &&
        (q12_lo == (p1 && q10_lo)) && (q12_hi == (p1 || q10_lo)) && (q13_lo == (p3 && p6)) &&
        (q13_hi == (p3 || p6)) && (q14_lo == (q10_hi && q11_lo)) && (q14_hi == (q10_hi || q11_lo));
    ens sort9_inv_15(p0, q12_lo, p2, q13_lo, q12_hi, q14_lo, q13_hi, q14_hi, q11_hi) == true;
{
    if (p0) {
    } else {
        if (p1) {
            if (p2) {
            } else {
            }
        } else {
            if (p2) {
                if (p3) {
                } else {
                }
            } else {
                if (p3) {
                    if (p4) {
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                } else {
                    if (p4) {
                        if (p5) {
                        } else {
                        }
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                }
            }
        }
    }
}

pred sort9_pred_15(xs: list<i32>) = sort9_inv_15((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1)) == true;

lem sort9_lift_10_15<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v10: list<T>, v11: list<T>, v12: list<T>, v13: list<T>,
    v14: list<T>, v15: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v10) == true &&
        length(v10) == 9 && 0 < occurrence_count(pivot, domain) &*&
            sort9_pred_10(map((threshold_01)(less, pivot), v10)) &*& cswap_step(less, v10, 4, 5, v11) &*&
            cswap_step(less, v11, 7, 8, v12) &*& cswap_step(less, v12, 1, 4, v13) &*&
            cswap_step(less, v13, 3, 6, v14) &*& cswap_step(less, v14, 5, 7, v15);
    ens is_perm(domain, v15) == true && length(v15) == 9 &*& sort9_pred_15(map((threshold_01)(less, pivot), v15));
{
    let project = (threshold_01)(less, pivot);
    open sort9_pred_10(map(project, v10));
    let bits_in = map(project, v10);
    map_length(project, v10);
    unpack_i32_9(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8];
    cswap_step_perm(less, domain, v10, 4, 5, v11);
    cswap_step_project_01(less, domain, v10, pivot, 4, 5, v11, [b0, b1, b2, b3, b4, b5, b6, b7, b8], b4, b5);
    open i32_cswap_out(b4, b5, ?w10_lo, ?w10_hi);
    assert map(project, v11) == [b0, b1, b2, b3, w10_lo, w10_hi, b6, b7, b8];
    cswap_step_perm(less, domain, v11, 7, 8, v12);
    cswap_step_project_01(less, domain, v11, pivot, 7, 8, v12, [b0, b1, b2, b3, w10_lo, w10_hi, b6, b7, b8], b7, b8);
    open i32_cswap_out(b7, b8, ?w11_lo, ?w11_hi);
    assert map(project, v12) == [b0, b1, b2, b3, w10_lo, w10_hi, b6, w11_lo, w11_hi];
    cswap_step_perm(less, domain, v12, 1, 4, v13);
    cswap_step_project_01(less, domain, v12, pivot, 1, 4, v13,
        [b0, b1, b2, b3, w10_lo, w10_hi, b6, w11_lo, w11_hi], b1, w10_lo);
    open i32_cswap_out(b1, w10_lo, ?w12_lo, ?w12_hi);
    assert map(project, v13) == [b0, w12_lo, b2, b3, w12_hi, w10_hi, b6, w11_lo, w11_hi];
    cswap_step_perm(less, domain, v13, 3, 6, v14);
    cswap_step_project_01(less, domain, v13, pivot, 3, 6, v14,
        [b0, w12_lo, b2, b3, w12_hi, w10_hi, b6, w11_lo, w11_hi], b3, b6);
    open i32_cswap_out(b3, b6, ?w13_lo, ?w13_hi);
    assert map(project, v14) == [b0, w12_lo, b2, w13_lo, w12_hi, w10_hi, w13_hi, w11_lo, w11_hi];
    cswap_step_perm(less, domain, v14, 5, 7, v15);
    cswap_step_project_01(less, domain, v14, pivot, 5, 7, v15,
        [b0, w12_lo, b2, w13_lo, w12_hi, w10_hi, w13_hi, w11_lo, w11_hi], w10_hi, w11_lo);
    open i32_cswap_out(w10_hi, w11_lo, ?w14_lo, ?w14_hi);
    assert map(project, v15) == [b0, w12_lo, b2, w13_lo, w12_hi, w14_lo, w13_hi, w14_hi, w11_hi];
    sort9_stage_10_15((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (w10_lo == 1), (w10_hi == 1), (w11_lo == 1), (w11_hi == 1), (w12_lo == 1), (w12_hi == 1),
        (w13_lo == 1), (w13_hi == 1), (w14_lo == 1), (w14_hi == 1));
    close sort9_pred_15(map(project, v15));
    cswap_step_drop(less, v10, 4, 5, v11);
    cswap_step_drop(less, v11, 7, 8, v12);
    cswap_step_drop(less, v12, 1, 4, v13);
    cswap_step_drop(less, v13, 3, 6, v14);
    cswap_step_drop(less, v14, 5, 7, v15);
}

fix sort9_inv_20(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool
) -> bool {
    (if p0 {
        (p1 && (p2 && (p3 && (p4 && (p5 && (p6 && (p7 && (p8))))))))
    } else {
        (if p1 {
            (p3 && (p4 && (p5 && (p6 && (p7 && (p8))))))
        } else {
            (if p2 {
                (p3 && (p4 && (p5 && (p6 && (p7 && (p8))))))
            } else {
                (if p3 {
                    (if p4 { (p6 && (p7 && (p8))) } else { (p5 && (p6 && (p7 && (p8)))) })
                } else {
                    (if p4 {
                        (if p5 { (p6 && (p7 && (p8))) } else { (p7 && (p8)) })
                    } else {
                        (if p5 {
                            (if p6 { (p8) } else { (p7 && (p8)) })
                        } else {
                            (if p6 { (p8) } else { (if p7 { (p8) } else { true }) })
                        })
                    })
                })
            })
        })
    })
}

lem sort9_stage_15_20(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, q15_lo: bool,
    q15_hi: bool, q16_lo: bool, q16_hi: bool, q17_lo: bool, q17_hi: bool, q18_lo: bool, q18_hi: bool,
    q19_lo: bool, q19_hi: bool
)
    req sort9_inv_15(p0, p1, p2, p3, p4, p5, p6, p7, p8) == true && (q15_lo == (p0 && p1)) &&
        (q15_hi == (p0 || p1)) && (q16_lo == (p2 && p4)) && (q16_hi == (p2 || p4)) &&
        (q17_lo == (p3 && p5)) && (q17_hi == (p3 || p5)) && (q18_lo == (p6 && p8)) &&
        (q18_hi == (p6 || p8)) && (q19_lo == (q16_lo && q17_lo)) && (q19_hi == (q16_lo || q17_lo));
    ens sort9_inv_20(q15_lo, q15_hi, q19_lo, q19_hi, q16_hi, q17_hi, q18_lo, p7, q18_hi) == true;
{
    if (p0) {
    } else {
        if (p1) {
        } else {
            if (p2) {
                if (p3) {
                } else {
                }
            } else {
                if (p3) {
                } else {
                    if (p4) {
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                }
            }
        }
    }
}

pred sort9_pred_20(xs: list<i32>) = sort9_inv_20((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1)) == true;

lem sort9_lift_15_20<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v15: list<T>, v16: list<T>, v17: list<T>, v18: list<T>,
    v19: list<T>, v20: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v15) == true &&
        length(v15) == 9 && 0 < occurrence_count(pivot, domain) &*&
            sort9_pred_15(map((threshold_01)(less, pivot), v15)) &*& cswap_step(less, v15, 0, 1, v16) &*&
            cswap_step(less, v16, 2, 4, v17) &*& cswap_step(less, v17, 3, 5, v18) &*&
            cswap_step(less, v18, 6, 8, v19) &*& cswap_step(less, v19, 2, 3, v20);
    ens is_perm(domain, v20) == true && length(v20) == 9 &*& sort9_pred_20(map((threshold_01)(less, pivot), v20));
{
    let project = (threshold_01)(less, pivot);
    open sort9_pred_15(map(project, v15));
    let bits_in = map(project, v15);
    map_length(project, v15);
    unpack_i32_9(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8];
    cswap_step_perm(less, domain, v15, 0, 1, v16);
    cswap_step_project_01(less, domain, v15, pivot, 0, 1, v16, [b0, b1, b2, b3, b4, b5, b6, b7, b8], b0, b1);
    open i32_cswap_out(b0, b1, ?w15_lo, ?w15_hi);
    assert map(project, v16) == [w15_lo, w15_hi, b2, b3, b4, b5, b6, b7, b8];
    cswap_step_perm(less, domain, v16, 2, 4, v17);
    cswap_step_project_01(less, domain, v16, pivot, 2, 4, v17, [w15_lo, w15_hi, b2, b3, b4, b5, b6, b7, b8], b2, b4);
    open i32_cswap_out(b2, b4, ?w16_lo, ?w16_hi);
    assert map(project, v17) == [w15_lo, w15_hi, w16_lo, b3, w16_hi, b5, b6, b7, b8];
    cswap_step_perm(less, domain, v17, 3, 5, v18);
    cswap_step_project_01(less, domain, v17, pivot, 3, 5, v18,
        [w15_lo, w15_hi, w16_lo, b3, w16_hi, b5, b6, b7, b8], b3, b5);
    open i32_cswap_out(b3, b5, ?w17_lo, ?w17_hi);
    assert map(project, v18) == [w15_lo, w15_hi, w16_lo, w17_lo, w16_hi, w17_hi, b6, b7, b8];
    cswap_step_perm(less, domain, v18, 6, 8, v19);
    cswap_step_project_01(less, domain, v18, pivot, 6, 8, v19,
        [w15_lo, w15_hi, w16_lo, w17_lo, w16_hi, w17_hi, b6, b7, b8], b6, b8);
    open i32_cswap_out(b6, b8, ?w18_lo, ?w18_hi);
    assert map(project, v19) == [w15_lo, w15_hi, w16_lo, w17_lo, w16_hi, w17_hi, w18_lo, b7, w18_hi];
    cswap_step_perm(less, domain, v19, 2, 3, v20);
    cswap_step_project_01(less, domain, v19, pivot, 2, 3, v20,
        [w15_lo, w15_hi, w16_lo, w17_lo, w16_hi, w17_hi, w18_lo, b7, w18_hi], w16_lo, w17_lo);
    open i32_cswap_out(w16_lo, w17_lo, ?w19_lo, ?w19_hi);
    assert map(project, v20) == [w15_lo, w15_hi, w19_lo, w19_hi, w16_hi, w17_hi, w18_lo, b7, w18_hi];
    sort9_stage_15_20((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (w15_lo == 1), (w15_hi == 1), (w16_lo == 1), (w16_hi == 1), (w17_lo == 1), (w17_hi == 1),
        (w18_lo == 1), (w18_hi == 1), (w19_lo == 1), (w19_hi == 1));
    close sort9_pred_20(map(project, v20));
    cswap_step_drop(less, v15, 0, 1, v16);
    cswap_step_drop(less, v16, 2, 4, v17);
    cswap_step_drop(less, v17, 3, 5, v18);
    cswap_step_drop(less, v18, 6, 8, v19);
    cswap_step_drop(less, v19, 2, 3, v20);
}

fix sort9_inv_25(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool
) -> bool {
    (!p0 || p1) && (!p1 || p2) && (!p2 || p3) && (!p3 || p4) && (!p4 || p5) && (!p5 || p6) && (!p6 || p7) &&
        (!p7 || p8)
}

lem sort9_stage_20_25(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, q20_lo: bool,
    q20_hi: bool, q21_lo: bool, q21_hi: bool, q22_lo: bool, q22_hi: bool, q23_lo: bool, q23_hi: bool,
    q24_lo: bool, q24_hi: bool
)
    req sort9_inv_20(p0, p1, p2, p3, p4, p5, p6, p7, p8) == true && (q20_lo == (p4 && p5)) &&
        (q20_hi == (p4 || p5)) && (q21_lo == (p6 && p7)) && (q21_hi == (p6 || p7)) &&
        (q22_lo == (p1 && p2)) && (q22_hi == (p1 || p2)) && (q23_lo == (p3 && q20_lo)) &&
        (q23_hi == (p3 || q20_lo)) && (q24_lo == (q20_hi && q21_lo)) && (q24_hi == (q20_hi || q21_lo));
    ens sort9_inv_25(p0, q22_lo, q22_hi, q23_lo, q23_hi, q24_lo, q24_hi, q21_hi, p8) == true;
{
    if (p0) {
    } else {
        if (p1) {
        } else {
            if (p2) {
            } else {
                if (p3) {
                } else {
                    if (p4) {
                    } else {
                    }
                }
            }
        }
    }
}

lem sort9_lift_20_25<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v20: list<T>, v21: list<T>, v22: list<T>, v23: list<T>,
    v24: list<T>, v25: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v20) == true &&
        length(v20) == 9 && 0 < occurrence_count(pivot, domain) &*&
            sort9_pred_20(map((threshold_01)(less, pivot), v20)) &*& cswap_step(less, v20, 4, 5, v21) &*&
            cswap_step(less, v21, 6, 7, v22) &*& cswap_step(less, v22, 1, 2, v23) &*&
            cswap_step(less, v23, 3, 4, v24) &*& cswap_step(less, v24, 5, 6, v25);
    ens is_perm(domain, v25) == true && length(v25) == 9 &*&
        is_sorted(int_less, map((threshold_01)(less, pivot), v25)) == true;
{
    let project = (threshold_01)(less, pivot);
    open sort9_pred_20(map(project, v20));
    let bits_in = map(project, v20);
    map_length(project, v20);
    unpack_i32_9(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8];
    cswap_step_perm(less, domain, v20, 4, 5, v21);
    cswap_step_project_01(less, domain, v20, pivot, 4, 5, v21, [b0, b1, b2, b3, b4, b5, b6, b7, b8], b4, b5);
    open i32_cswap_out(b4, b5, ?w20_lo, ?w20_hi);
    assert map(project, v21) == [b0, b1, b2, b3, w20_lo, w20_hi, b6, b7, b8];
    cswap_step_perm(less, domain, v21, 6, 7, v22);
    cswap_step_project_01(less, domain, v21, pivot, 6, 7, v22, [b0, b1, b2, b3, w20_lo, w20_hi, b6, b7, b8], b6, b7);
    open i32_cswap_out(b6, b7, ?w21_lo, ?w21_hi);
    assert map(project, v22) == [b0, b1, b2, b3, w20_lo, w20_hi, w21_lo, w21_hi, b8];
    cswap_step_perm(less, domain, v22, 1, 2, v23);
    cswap_step_project_01(less, domain, v22, pivot, 1, 2, v23,
        [b0, b1, b2, b3, w20_lo, w20_hi, w21_lo, w21_hi, b8], b1, b2);
    open i32_cswap_out(b1, b2, ?w22_lo, ?w22_hi);
    assert map(project, v23) == [b0, w22_lo, w22_hi, b3, w20_lo, w20_hi, w21_lo, w21_hi, b8];
    cswap_step_perm(less, domain, v23, 3, 4, v24);
    cswap_step_project_01(less, domain, v23, pivot, 3, 4, v24,
        [b0, w22_lo, w22_hi, b3, w20_lo, w20_hi, w21_lo, w21_hi, b8], b3, w20_lo);
    open i32_cswap_out(b3, w20_lo, ?w23_lo, ?w23_hi);
    assert map(project, v24) == [b0, w22_lo, w22_hi, w23_lo, w23_hi, w20_hi, w21_lo, w21_hi, b8];
    cswap_step_perm(less, domain, v24, 5, 6, v25);
    cswap_step_project_01(less, domain, v24, pivot, 5, 6, v25,
        [b0, w22_lo, w22_hi, w23_lo, w23_hi, w20_hi, w21_lo, w21_hi, b8], w20_hi, w21_lo);
    open i32_cswap_out(w20_hi, w21_lo, ?w24_lo, ?w24_hi);
    assert map(project, v25) == [b0, w22_lo, w22_hi, w23_lo, w23_hi, w24_lo, w24_hi, w21_hi, b8];
    sort9_stage_20_25((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (w20_lo == 1), (w20_hi == 1), (w21_lo == 1), (w21_hi == 1), (w22_lo == 1), (w22_hi == 1),
        (w23_lo == 1), (w23_hi == 1), (w24_lo == 1), (w24_hi == 1));
    map_length(project, v25);
    threshold_01_at(less, pivot, v25, 0);
    threshold_01_at(less, pivot, v25, 1);
    threshold_01_at(less, pivot, v25, 2);
    threshold_01_at(less, pivot, v25, 3);
    threshold_01_at(less, pivot, v25, 4);
    threshold_01_at(less, pivot, v25, 5);
    threshold_01_at(less, pivot, v25, 6);
    threshold_01_at(less, pivot, v25, 7);
    threshold_01_at(less, pivot, v25, 8);
    sorted_i32_spine_9(b0, w22_lo, w22_hi, w23_lo, w23_hi, w24_lo, w24_hi, w21_hi, b8);
    cswap_step_drop(less, v20, 4, 5, v21);
    cswap_step_drop(less, v21, 6, 7, v22);
    cswap_step_drop(less, v22, 1, 2, v23);
    cswap_step_drop(less, v23, 3, 4, v24);
    cswap_step_drop(less, v24, 5, 6, v25);
}

lem sort9_network_sorts<T>(
    less: fix(T, T, bool), v0: list<T>, v1: list<T>, v2: list<T>, v3: list<T>, v4: list<T>, v5: list<T>,
    v6: list<T>, v7: list<T>, v8: list<T>, v9: list<T>, v10: list<T>, v11: list<T>, v12: list<T>,
    v13: list<T>, v14: list<T>, v15: list<T>, v16: list<T>, v17: list<T>, v18: list<T>, v19: list<T>,
    v20: list<T>, v21: list<T>, v22: list<T>, v23: list<T>, v24: list<T>, v25: list<T>
)
    req is_swo_on_list(less, v0) == true && length(v0) == 9 &*& cswap_step(less, v0, 0, 3, v1) &*&
        cswap_step(less, v1, 1, 7, v2) &*& cswap_step(less, v2, 2, 5, v3) &*&
        cswap_step(less, v3, 4, 8, v4) &*& cswap_step(less, v4, 0, 7, v5) &*&
        cswap_step(less, v5, 2, 4, v6) &*& cswap_step(less, v6, 3, 8, v7) &*&
        cswap_step(less, v7, 5, 6, v8) &*& cswap_step(less, v8, 0, 2, v9) &*&
        cswap_step(less, v9, 1, 3, v10) &*& cswap_step(less, v10, 4, 5, v11) &*&
        cswap_step(less, v11, 7, 8, v12) &*& cswap_step(less, v12, 1, 4, v13) &*&
        cswap_step(less, v13, 3, 6, v14) &*& cswap_step(less, v14, 5, 7, v15) &*&
        cswap_step(less, v15, 0, 1, v16) &*& cswap_step(less, v16, 2, 4, v17) &*&
        cswap_step(less, v17, 3, 5, v18) &*& cswap_step(less, v18, 6, 8, v19) &*&
        cswap_step(less, v19, 2, 3, v20) &*& cswap_step(less, v20, 4, 5, v21) &*&
        cswap_step(less, v21, 6, 7, v22) &*& cswap_step(less, v22, 1, 2, v23) &*&
        cswap_step(less, v23, 3, 4, v24) &*& cswap_step(less, v24, 5, 6, v25);
    ens is_perm(v0, v25) == true && is_sorted(less, v25) == true;
{
    perm_refl(v0);
    cswap_step_perm(less, v0, v0, 0, 3, v1);
    cswap_step_perm(less, v0, v1, 1, 7, v2);
    cswap_step_perm(less, v0, v2, 2, 5, v3);
    cswap_step_perm(less, v0, v3, 4, 8, v4);
    cswap_step_perm(less, v0, v4, 0, 7, v5);
    cswap_step_perm(less, v0, v5, 2, 4, v6);
    cswap_step_perm(less, v0, v6, 3, 8, v7);
    cswap_step_perm(less, v0, v7, 5, 6, v8);
    cswap_step_perm(less, v0, v8, 0, 2, v9);
    cswap_step_perm(less, v0, v9, 1, 3, v10);
    cswap_step_perm(less, v0, v10, 4, 5, v11);
    cswap_step_perm(less, v0, v11, 7, 8, v12);
    cswap_step_perm(less, v0, v12, 1, 4, v13);
    cswap_step_perm(less, v0, v13, 3, 6, v14);
    cswap_step_perm(less, v0, v14, 5, 7, v15);
    cswap_step_perm(less, v0, v15, 0, 1, v16);
    cswap_step_perm(less, v0, v16, 2, 4, v17);
    cswap_step_perm(less, v0, v17, 3, 5, v18);
    cswap_step_perm(less, v0, v18, 6, 8, v19);
    cswap_step_perm(less, v0, v19, 2, 3, v20);
    cswap_step_perm(less, v0, v20, 4, 5, v21);
    cswap_step_perm(less, v0, v21, 6, 7, v22);
    cswap_step_perm(less, v0, v22, 1, 2, v23);
    cswap_step_perm(less, v0, v23, 3, 4, v24);
    cswap_step_perm(less, v0, v24, 5, 6, v25);
    if (!is_sorted(less, v25)) {
        let bad = unsorted_witness(less, v25);
        match bad {
            inversion(i, j) => {
                let pivot = nth(i, v25);
                count_at(v25, i);
                perm_count(v0, v25, pivot);
                swo_on_values(less, v0, pivot, pivot, pivot);
                perm_refl(v0);
                sort9_lift_0_5(less, v0, pivot, v0, v1, v2, v3, v4, v5);
                sort9_lift_5_10(less, v0, pivot, v5, v6, v7, v8, v9, v10);
                sort9_lift_10_15(less, v0, pivot, v10, v11, v12, v13, v14, v15);
                sort9_lift_15_20(less, v0, pivot, v15, v16, v17, v18, v19, v20);
                sort9_lift_20_25(less, v0, pivot, v20, v21, v22, v23, v24, v25);
                let project = (threshold_01)(less, pivot);
                let bits_out = map(project, v25);
                map_length(project, v25);
                map_at(project, v25, i);
                map_at(project, v25, j);
                threshold_01_eval(less, pivot, nth(i, v25));
                threshold_01_eval(less, pivot, nth(j, v25));
                sorted_at(int_less, bits_out, i, j);
                assert false;
            }
        }
    } else {
        cswap_step_drop(less, v0, 0, 3, v1);
        cswap_step_drop(less, v1, 1, 7, v2);
        cswap_step_drop(less, v2, 2, 5, v3);
        cswap_step_drop(less, v3, 4, 8, v4);
        cswap_step_drop(less, v4, 0, 7, v5);
        cswap_step_drop(less, v5, 2, 4, v6);
        cswap_step_drop(less, v6, 3, 8, v7);
        cswap_step_drop(less, v7, 5, 6, v8);
        cswap_step_drop(less, v8, 0, 2, v9);
        cswap_step_drop(less, v9, 1, 3, v10);
        cswap_step_drop(less, v10, 4, 5, v11);
        cswap_step_drop(less, v11, 7, 8, v12);
        cswap_step_drop(less, v12, 1, 4, v13);
        cswap_step_drop(less, v13, 3, 6, v14);
        cswap_step_drop(less, v14, 5, 7, v15);
        cswap_step_drop(less, v15, 0, 1, v16);
        cswap_step_drop(less, v16, 2, 4, v17);
        cswap_step_drop(less, v17, 3, 5, v18);
        cswap_step_drop(less, v18, 6, 8, v19);
        cswap_step_drop(less, v19, 2, 3, v20);
        cswap_step_drop(less, v20, 4, 5, v21);
        cswap_step_drop(less, v21, 6, 7, v22);
        cswap_step_drop(less, v22, 1, 2, v23);
        cswap_step_drop(less, v23, 3, 4, v24);
        cswap_step_drop(less, v24, 5, 6, v25);
    }
}

lem unpack_i32_13(xs: list<i32>)
    req length(xs) == 13;
    ens xs == [nth(0, xs), nth(1, xs), nth(2, xs), nth(3, xs), nth(4, xs), nth(5, xs), nth(6, xs), nth(7, xs),
        nth(8, xs), nth(9, xs), nth(10, xs), nth(11, xs), nth(12, xs)];
{
    match xs { nil => {} cons(x0, r0) => {
        match r0 { nil => {} cons(x1, r1) => {
            match r1 { nil => {} cons(x2, r2) => {
                match r2 { nil => {} cons(x3, r3) => {
                    match r3 { nil => {} cons(x4, r4) => {
                        match r4 { nil => {} cons(x5, r5) => {
                            match r5 { nil => {} cons(x6, r6) => {
                                match r6 { nil => {} cons(x7, r7) => {
                                    match r7 { nil => {} cons(x8, r8) => {
                                        match r8 { nil => {} cons(x9, r9) => {
                                            match r9 { nil => {} cons(x10, r10) => {
                                                match r10 { nil => {} cons(x11, r11) => {
                                                    match r11 { nil => {} cons(x12, r12) => {
                                                        match r12 { nil => {} cons(extra, tail) => {} }
                                                    } }
                                                } }
                                            } }
                                        } }
                                    } }
                                } }
                            } }
                        } }
                    } }
                } }
            } }
        } }
    } }
}

lem sorted_i32_spine_13(
    b0: i32, b1: i32, b2: i32, b3: i32, b4: i32, b5: i32, b6: i32, b7: i32, b8: i32, b9: i32, b10: i32,
    b11: i32, b12: i32
)
    req (b0 == 0 || b0 == 1) &*& (b1 == 0 || b1 == 1) &*& (b2 == 0 || b2 == 1) &*& (b3 == 0 || b3 == 1) &*&
        (b4 == 0 || b4 == 1) &*& (b5 == 0 || b5 == 1) &*& (b6 == 0 || b6 == 1) &*& (b7 == 0 || b7 == 1) &*&
        (b8 == 0 || b8 == 1) &*& (b9 == 0 || b9 == 1) &*& (b10 == 0 || b10 == 1) &*&
        (b11 == 0 || b11 == 1) &*& (b12 == 0 || b12 == 1) &*& (!(b0 == 1) || (b1 == 1)) &*&
        (!(b1 == 1) || (b2 == 1)) &*& (!(b2 == 1) || (b3 == 1)) &*& (!(b3 == 1) || (b4 == 1)) &*&
        (!(b4 == 1) || (b5 == 1)) &*& (!(b5 == 1) || (b6 == 1)) &*& (!(b6 == 1) || (b7 == 1)) &*&
        (!(b7 == 1) || (b8 == 1)) &*& (!(b8 == 1) || (b9 == 1)) &*& (!(b9 == 1) || (b10 == 1)) &*&
        (!(b10 == 1) || (b11 == 1)) &*& (!(b11 == 1) || (b12 == 1));
    ens is_sorted(int_less, [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]) == true;
{
    if (b0 == 1) {
        assert b1 == 1;
            assert b2 == 1;
                assert b3 == 1;
                    assert b4 == 1;
                        assert b5 == 1;
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        assert b9 == 1;
                                            assert b10 == 1;
                                                assert b11 == 1;
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
    } else {
        if (b1 == 1) {
            assert b2 == 1;
                assert b3 == 1;
                    assert b4 == 1;
                        assert b5 == 1;
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        assert b9 == 1;
                                            assert b10 == 1;
                                                assert b11 == 1;
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
        } else {
            if (b2 == 1) {
                assert b3 == 1;
                    assert b4 == 1;
                        assert b5 == 1;
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        assert b9 == 1;
                                            assert b10 == 1;
                                                assert b11 == 1;
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
            } else {
                if (b3 == 1) {
                    assert b4 == 1;
                        assert b5 == 1;
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        assert b9 == 1;
                                            assert b10 == 1;
                                                assert b11 == 1;
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
                } else {
                    if (b4 == 1) {
                        assert b5 == 1;
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        assert b9 == 1;
                                            assert b10 == 1;
                                                assert b11 == 1;
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
                    } else {
                        if (b5 == 1) {
                            assert b6 == 1;
                                assert b7 == 1;
                                    assert b8 == 1;
                                        assert b9 == 1;
                                            assert b10 == 1;
                                                assert b11 == 1;
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
                        } else {
                            if (b6 == 1) {
                                assert b7 == 1;
                                    assert b8 == 1;
                                        assert b9 == 1;
                                            assert b10 == 1;
                                                assert b11 == 1;
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
                            } else {
                                if (b7 == 1) {
                                    assert b8 == 1;
                                        assert b9 == 1;
                                            assert b10 == 1;
                                                assert b11 == 1;
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
                                } else {
                                    if (b8 == 1) {
                                        assert b9 == 1;
                                            assert b10 == 1;
                                                assert b11 == 1;
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
                                    } else {
                                        if (b9 == 1) {
                                            assert b10 == 1;
                                                assert b11 == 1;
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
                                        } else {
                                            if (b10 == 1) {
                                                assert b11 == 1;
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
                                            } else {
                                                if (b11 == 1) {
                                                    assert b12 == 1;
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
                                                } else {
                                                    if (b12 == 1) {
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
                                                    } else {
                                                        sorted_01_list([b0, b1, b2, b3, b4, b5, b6, b7, b8,
                                                            b9, b10, b11, b12], false);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

fix sort13_inv_5(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool
) -> bool {
    (if p0 {
        (if p1 {
            (if p2 {
                (if p3 {
                    (if p5 {
                        (p7 && (p9 && (p10 && (p11 && (p12)))))
                    } else {
                        (p7 && (p9 && (p10 && (p12))))
                    })
                } else {
                    (if p5 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p10 && (p12))) })
                })
            } else {
                (if p3 {
                    (if p5 { (p7 && (p10 && (p11 && (p12)))) } else { (p7 && (p10 && (p12))) })
                } else {
                    (if p5 { (p10 && (p11 && (p12))) } else { (p10 && (p12)) })
                })
            })
        } else {
            (if p2 {
                (if p3 {
                    (if p5 { (p7 && (p9 && (p11 && (p12)))) } else { (p7 && (p9 && (p12))) })
                } else {
                    (if p5 { (p9 && (p11 && (p12))) } else { (p9 && (p12)) })
                })
            } else {
                (if p3 {
                    (if p5 { (p7 && (p11 && (p12))) } else { (p7 && (p12)) })
                } else {
                    (if p5 { (p11 && (p12)) } else { (p12) })
                })
            })
        })
    } else {
        (if p1 {
            (if p2 {
                (if p3 {
                    (if p5 { (p7 && (p9 && (p10 && (p11)))) } else { (p7 && (p9 && (p10))) })
                } else {
                    (if p5 { (p9 && (p10 && (p11))) } else { (p9 && (p10)) })
                })
            } else {
                (if p3 {
                    (if p5 { (p7 && (p10 && (p11))) } else { (p7 && (p10)) })
                } else {
                    (if p5 { (p10 && (p11)) } else { (p10) })
                })
            })
        } else {
            (if p2 {
                (if p3 {
                    (if p5 { (p7 && (p9 && (p11))) } else { (p7 && (p9)) })
                } else {
                    (if p5 { (p9 && (p11)) } else { (p9) })
                })
            } else {
                (if p3 { (if p5 { (p7 && (p11)) } else { (p7) }) } else { (if p5 { (p11) } else { true }) })
            })
        })
    })
}

lem sort13_stage_0_5(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool, q0_lo: bool, q0_hi: bool, q1_lo: bool, q1_hi: bool, q2_lo: bool,
    q2_hi: bool, q3_lo: bool, q3_hi: bool, q4_lo: bool, q4_hi: bool
)
    req (q0_lo == (p0 && p12)) && (q0_hi == (p0 || p12)) && (q1_lo == (p1 && p10)) &&
        (q1_hi == (p1 || p10)) && (q2_lo == (p2 && p9)) && (q2_hi == (p2 || p9)) && (q3_lo == (p3 && p7)) &&
        (q3_hi == (p3 || p7)) && (q4_lo == (p5 && p11)) && (q4_hi == (p5 || p11));
    ens sort13_inv_5(q0_lo, q1_lo, q2_lo, q3_lo, p4, q4_lo, p6, q3_hi, p8, q2_hi, q1_hi, q4_hi, q0_hi) == true;
{
}

pred sort13_pred_5(xs: list<i32>) = sort13_inv_5((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1), (nth(9, xs) == 1), (nth(10, xs) == 1), (nth(11, xs) == 1), (nth(12, xs) == 1)) == true;

lem sort13_lift_0_5<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v0: list<T>, v1: list<T>, v2: list<T>, v3: list<T>,
    v4: list<T>, v5: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v0) == true &&
        length(v0) == 13 && 0 < occurrence_count(pivot, domain) &*& cswap_step(less, v0, 0, 12, v1) &*&
            cswap_step(less, v1, 1, 10, v2) &*& cswap_step(less, v2, 2, 9, v3) &*&
            cswap_step(less, v3, 3, 7, v4) &*& cswap_step(less, v4, 5, 11, v5);
    ens is_perm(domain, v5) == true && length(v5) == 13 &*& sort13_pred_5(map((threshold_01)(less, pivot), v5));
{
    let project = (threshold_01)(less, pivot);
    let bits_in = map(project, v0);
    map_length(project, v0);
    unpack_i32_13(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    let b9 = nth(9, bits_in);
    let b10 = nth(10, bits_in);
    let b11 = nth(11, bits_in);
    let b12 = nth(12, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v0, 0, 12, v1);
    cswap_step_project_01(less, domain, v0, pivot, 0, 12, v1,
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12], b0, b12);
    open i32_cswap_out(b0, b12, ?w0_lo, ?w0_hi);
    assert map(project, v1) == [w0_lo, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, w0_hi];
    cswap_step_perm(less, domain, v1, 1, 10, v2);
    cswap_step_project_01(less, domain, v1, pivot, 1, 10, v2,
        [w0_lo, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, w0_hi], b1, b10);
    open i32_cswap_out(b1, b10, ?w1_lo, ?w1_hi);
    assert map(project, v2) == [w0_lo, w1_lo, b2, b3, b4, b5, b6, b7, b8, b9, w1_hi, b11, w0_hi];
    cswap_step_perm(less, domain, v2, 2, 9, v3);
    cswap_step_project_01(less, domain, v2, pivot, 2, 9, v3,
        [w0_lo, w1_lo, b2, b3, b4, b5, b6, b7, b8, b9, w1_hi, b11, w0_hi], b2, b9);
    open i32_cswap_out(b2, b9, ?w2_lo, ?w2_hi);
    assert map(project, v3) == [w0_lo, w1_lo, w2_lo, b3, b4, b5, b6, b7, b8, w2_hi, w1_hi, b11, w0_hi];
    cswap_step_perm(less, domain, v3, 3, 7, v4);
    cswap_step_project_01(less, domain, v3, pivot, 3, 7, v4,
        [w0_lo, w1_lo, w2_lo, b3, b4, b5, b6, b7, b8, w2_hi, w1_hi, b11, w0_hi], b3, b7);
    open i32_cswap_out(b3, b7, ?w3_lo, ?w3_hi);
    assert map(project, v4) == [w0_lo, w1_lo, w2_lo, w3_lo, b4, b5, b6, w3_hi, b8, w2_hi, w1_hi, b11, w0_hi];
    cswap_step_perm(less, domain, v4, 5, 11, v5);
    cswap_step_project_01(less, domain, v4, pivot, 5, 11, v5,
        [w0_lo, w1_lo, w2_lo, w3_lo, b4, b5, b6, w3_hi, b8, w2_hi, w1_hi, b11, w0_hi], b5, b11);
    open i32_cswap_out(b5, b11, ?w4_lo, ?w4_hi);
    assert map(project, v5) == [w0_lo, w1_lo, w2_lo, w3_lo, b4, w4_lo, b6, w3_hi, b8, w2_hi, w1_hi, w4_hi, w0_hi];
    sort13_stage_0_5((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (b9 == 1), (b10 == 1), (b11 == 1), (b12 == 1), (w0_lo == 1), (w0_hi == 1), (w1_lo == 1),
        (w1_hi == 1), (w2_lo == 1), (w2_hi == 1), (w3_lo == 1), (w3_hi == 1), (w4_lo == 1), (w4_hi == 1));
    close sort13_pred_5(map(project, v5));
    cswap_step_drop(less, v0, 0, 12, v1);
    cswap_step_drop(less, v1, 1, 10, v2);
    cswap_step_drop(less, v2, 2, 9, v3);
    cswap_step_drop(less, v3, 3, 7, v4);
    cswap_step_drop(less, v4, 5, 11, v5);
}

fix sort13_inv_11(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool
) -> bool {
    (if p0 {
        (if p1 {
            (if p2 {
                (p3 && (if p4 {
                    (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                } else {
                    (if p5 {
                        (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                    } else {
                        (p6 && (p7 && (p8 && (p9 && (p10 && (p12))))))
                    })
                }))
            } else {
                (if p3 {
                    (if p4 {
                        (p6 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                    } else {
                        (if p5 {
                            (p6 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                        } else {
                            (p6 && (p8 && (p9 && (p10 && (p12)))))
                        })
                    })
                } else {
                    (if p4 {
                        (p6 && (if p7 {
                            (p8 && (p9 && (p10 && (p11 && (p12)))))
                        } else {
                            (p8 && (p10 && (p11 && (p12))))
                        }))
                    } else {
                        (if p5 {
                            (p6 && (if p7 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (p8 && (p10 && (p11 && (p12))))
                            }))
                        } else {
                            (p6 && (if p7 { (p8 && (p9 && (p10 && (p12)))) } else { (p8 && (p10 && (p12))) }))
                        })
                    })
                })
            })
        } else {
            (if p2 {
                (p3 && (if p4 {
                    (if p6 {
                        (p7 && (p9 && (p10 && (p11 && (p12)))))
                    } else {
                        (p7 && (if p8 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p11 && (p12))) }))
                    })
                } else {
                    (if p5 {
                        (if p6 {
                            (p7 && (p9 && (p10 && (p11 && (p12)))))
                        } else {
                            (p7 && (if p8 {
                                (p9 && (p10 && (p11 && (p12))))
                            } else {
                                (p9 && (p11 && (p12)))
                            }))
                        })
                    } else {
                        (if p6 {
                            (p7 && (p9 && (p10 && (p12))))
                        } else {
                            (p7 && (if p8 { (p9 && (p10 && (p12))) } else { (p9 && (p12)) }))
                        })
                    })
                }))
            } else {
                (if p3 {
                    (if p4 {
                        (if p6 {
                            (p9 && (p10 && (p11 && (p12))))
                        } else {
                            (if p8 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p11 && (p12))) })
                        })
                    } else {
                        (if p5 {
                            (if p6 {
                                (p9 && (p10 && (p11 && (p12))))
                            } else {
                                (if p8 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p11 && (p12))) })
                            })
                        } else {
                            (if p6 {
                                (p9 && (p10 && (p12)))
                            } else {
                                (if p8 { (p9 && (p10 && (p12))) } else { (p9 && (p12)) })
                            })
                        })
                    })
                } else {
                    (if p4 {
                        (if p6 {
                            (if p7 { (p9 && (p10 && (p11 && (p12)))) } else { (p10 && (p11 && (p12))) })
                        } else {
                            (if p7 {
                                (if p8 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p11 && (p12))) })
                            } else {
                                (if p8 { (p10 && (p11 && (p12))) } else { (p11 && (p12)) })
                            })
                        })
                    } else {
                        (if p5 {
                            (if p6 {
                                (if p7 { (p9 && (p10 && (p11 && (p12)))) } else { (p10 && (p11 && (p12))) })
                            } else {
                                (if p7 {
                                    (if p8 {
                                        (p9 && (p10 && (p11 && (p12))))
                                    } else {
                                        (p9 && (p11 && (p12)))
                                    })
                                } else {
                                    (if p8 { (p10 && (p11 && (p12))) } else { (p11 && (p12)) })
                                })
                            })
                        } else {
                            (if p6 {
                                (if p7 { (p9 && (p10 && (p12))) } else { (p10 && (p12)) })
                            } else {
                                (if p7 {
                                    (if p8 { (p9 && (p10 && (p12))) } else { (p9 && (p12)) })
                                } else {
                                    (if p8 { (p10 && (p12)) } else { (p12) })
                                })
                            })
                        })
                    })
                })
            })
        })
    } else {
        (if p1 {
            (if p2 {
                (p3 && (if p4 {
                    (p6 && (p7 && (p8 && (p9 && (p10 && (p11))))))
                } else {
                    (if p5 {
                        (p6 && (p7 && (p8 && (p9 && (p10 && (p11))))))
                    } else {
                        (p6 && (p7 && (p8 && (p9 && (p10)))))
                    })
                }))
            } else {
                (if p3 {
                    (if p4 {
                        (p6 && (p8 && (p9 && (p10 && (p11)))))
                    } else {
                        (if p5 {
                            (p6 && (p8 && (p9 && (p10 && (p11)))))
                        } else {
                            (p6 && (p8 && (p9 && (p10))))
                        })
                    })
                } else {
                    (if p4 {
                        (p6 && (if p7 { (p8 && (p9 && (p10 && (p11)))) } else { (p8 && (p10 && (p11))) }))
                    } else {
                        (if p5 {
                            (p6 && (if p7 { (p8 && (p9 && (p10 && (p11)))) } else { (p8 && (p10 && (p11))) }))
                        } else {
                            (p6 && (if p7 { (p8 && (p9 && (p10))) } else { (p8 && (p10)) }))
                        })
                    })
                })
            })
        } else {
            (if p2 {
                (p3 && (if p4 {
                    (if p6 {
                        (p7 && (p9 && (p10 && (p11))))
                    } else {
                        (p7 && (if p8 { (p9 && (p10 && (p11))) } else { (p9 && (p11)) }))
                    })
                } else {
                    (if p5 {
                        (if p6 {
                            (p7 && (p9 && (p10 && (p11))))
                        } else {
                            (p7 && (if p8 { (p9 && (p10 && (p11))) } else { (p9 && (p11)) }))
                        })
                    } else {
                        (if p6 {
                            (p7 && (p9 && (p10)))
                        } else {
                            (p7 && (if p8 { (p9 && (p10)) } else { (p9) }))
                        })
                    })
                }))
            } else {
                (if p3 {
                    (if p4 {
                        (if p6 {
                            (p9 && (p10 && (p11)))
                        } else {
                            (if p8 { (p9 && (p10 && (p11))) } else { (p9 && (p11)) })
                        })
                    } else {
                        (if p5 {
                            (if p6 {
                                (p9 && (p10 && (p11)))
                            } else {
                                (if p8 { (p9 && (p10 && (p11))) } else { (p9 && (p11)) })
                            })
                        } else {
                            (if p6 { (p9 && (p10)) } else { (if p8 { (p9 && (p10)) } else { (p9) }) })
                        })
                    })
                } else {
                    (if p4 {
                        (if p6 {
                            (if p7 { (p9 && (p10 && (p11))) } else { (p10 && (p11)) })
                        } else {
                            (if p7 {
                                (if p8 { (p9 && (p10 && (p11))) } else { (p9 && (p11)) })
                            } else {
                                (if p8 { (p10 && (p11)) } else { (p11) })
                            })
                        })
                    } else {
                        (if p5 {
                            (if p6 {
                                (if p7 { (p9 && (p10 && (p11))) } else { (p10 && (p11)) })
                            } else {
                                (if p7 {
                                    (if p8 { (p9 && (p10 && (p11))) } else { (p9 && (p11)) })
                                } else {
                                    (if p8 { (p10 && (p11)) } else { (p11) })
                                })
                            })
                        } else {
                            (if p6 {
                                (if p7 { (p9 && (p10)) } else { (p10) })
                            } else {
                                (if p7 {
                                    (if p8 { (p9 && (p10)) } else { (p9) })
                                } else {
                                    (if p8 { (p10) } else { true })
                                })
                            })
                        })
                    })
                })
            })
        })
    })
}

lem sort13_stage_5_11(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool, q5_lo: bool, q5_hi: bool, q6_lo: bool, q6_hi: bool, q7_lo: bool,
    q7_hi: bool, q8_lo: bool, q8_hi: bool, q9_lo: bool, q9_hi: bool, q10_lo: bool, q10_hi: bool
)
    req sort13_inv_5(p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12) == true &&
        (q5_lo == (p6 && p8)) && (q5_hi == (p6 || p8)) && (q6_lo == (p1 && q5_lo)) &&
        (q6_hi == (p1 || q5_lo)) && (q7_lo == (p2 && p3)) && (q7_hi == (p2 || p3)) &&
        (q8_lo == (p4 && p11)) && (q8_hi == (p4 || p11)) && (q9_lo == (p7 && p9)) && (q9_hi == (p7 || p9)) &&
        (q10_lo == (q5_hi && p10)) && (q10_hi == (q5_hi || p10));
    ens sort13_inv_11(p0, q6_lo, q7_lo, q7_hi, q8_lo, p5, q6_hi, q9_lo, q10_lo, q9_hi, q10_hi, q8_hi, p12) == true;
{
}

pred sort13_pred_11(xs: list<i32>) = sort13_inv_11((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1), (nth(9, xs) == 1), (nth(10, xs) == 1), (nth(11, xs) == 1), (nth(12, xs) == 1)) == true;

lem sort13_lift_5_11<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v5: list<T>, v6: list<T>, v7: list<T>, v8: list<T>,
    v9: list<T>, v10: list<T>, v11: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v5) == true &&
        length(v5) == 13 && 0 < occurrence_count(pivot, domain) &*&
            sort13_pred_5(map((threshold_01)(less, pivot), v5)) &*& cswap_step(less, v5, 6, 8, v6) &*&
            cswap_step(less, v6, 1, 6, v7) &*& cswap_step(less, v7, 2, 3, v8) &*&
            cswap_step(less, v8, 4, 11, v9) &*& cswap_step(less, v9, 7, 9, v10) &*&
            cswap_step(less, v10, 8, 10, v11);
    ens is_perm(domain, v11) == true && length(v11) == 13 &*& sort13_pred_11(map((threshold_01)(less, pivot), v11));
{
    let project = (threshold_01)(less, pivot);
    open sort13_pred_5(map(project, v5));
    let bits_in = map(project, v5);
    map_length(project, v5);
    unpack_i32_13(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    let b9 = nth(9, bits_in);
    let b10 = nth(10, bits_in);
    let b11 = nth(11, bits_in);
    let b12 = nth(12, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v5, 6, 8, v6);
    cswap_step_project_01(less, domain, v5, pivot, 6, 8, v6,
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12], b6, b8);
    open i32_cswap_out(b6, b8, ?w5_lo, ?w5_hi);
    assert map(project, v6) == [b0, b1, b2, b3, b4, b5, w5_lo, b7, w5_hi, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v6, 1, 6, v7);
    cswap_step_project_01(less, domain, v6, pivot, 1, 6, v7,
        [b0, b1, b2, b3, b4, b5, w5_lo, b7, w5_hi, b9, b10, b11, b12], b1, w5_lo);
    open i32_cswap_out(b1, w5_lo, ?w6_lo, ?w6_hi);
    assert map(project, v7) == [b0, w6_lo, b2, b3, b4, b5, w6_hi, b7, w5_hi, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v7, 2, 3, v8);
    cswap_step_project_01(less, domain, v7, pivot, 2, 3, v8,
        [b0, w6_lo, b2, b3, b4, b5, w6_hi, b7, w5_hi, b9, b10, b11, b12], b2, b3);
    open i32_cswap_out(b2, b3, ?w7_lo, ?w7_hi);
    assert map(project, v8) == [b0, w6_lo, w7_lo, w7_hi, b4, b5, w6_hi, b7, w5_hi, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v8, 4, 11, v9);
    cswap_step_project_01(less, domain, v8, pivot, 4, 11, v9,
        [b0, w6_lo, w7_lo, w7_hi, b4, b5, w6_hi, b7, w5_hi, b9, b10, b11, b12], b4, b11);
    open i32_cswap_out(b4, b11, ?w8_lo, ?w8_hi);
    assert map(project, v9) == [b0, w6_lo, w7_lo, w7_hi, w8_lo, b5, w6_hi, b7, w5_hi, b9, b10, w8_hi, b12];
    cswap_step_perm(less, domain, v9, 7, 9, v10);
    cswap_step_project_01(less, domain, v9, pivot, 7, 9, v10,
        [b0, w6_lo, w7_lo, w7_hi, w8_lo, b5, w6_hi, b7, w5_hi, b9, b10, w8_hi, b12], b7, b9);
    open i32_cswap_out(b7, b9, ?w9_lo, ?w9_hi);
    assert map(project, v10) == [b0, w6_lo, w7_lo, w7_hi, w8_lo, b5, w6_hi, w9_lo, w5_hi, w9_hi, b10, w8_hi, b12];
    cswap_step_perm(less, domain, v10, 8, 10, v11);
    cswap_step_project_01(less, domain, v10, pivot, 8, 10, v11,
        [b0, w6_lo, w7_lo, w7_hi, w8_lo, b5, w6_hi, w9_lo, w5_hi, w9_hi, b10, w8_hi, b12], w5_hi, b10);
    open i32_cswap_out(w5_hi, b10, ?w10_lo, ?w10_hi);
    assert map(project, v11) == [b0, w6_lo, w7_lo, w7_hi, w8_lo, b5, w6_hi, w9_lo, w10_lo, w9_hi, w10_hi, w8_hi, b12];
    sort13_stage_5_11((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (b9 == 1), (b10 == 1), (b11 == 1), (b12 == 1), (w5_lo == 1), (w5_hi == 1), (w6_lo == 1),
        (w6_hi == 1), (w7_lo == 1), (w7_hi == 1), (w8_lo == 1), (w8_hi == 1), (w9_lo == 1), (w9_hi == 1),
        (w10_lo == 1), (w10_hi == 1));
    close sort13_pred_11(map(project, v11));
    cswap_step_drop(less, v5, 6, 8, v6);
    cswap_step_drop(less, v6, 1, 6, v7);
    cswap_step_drop(less, v7, 2, 3, v8);
    cswap_step_drop(less, v8, 4, 11, v9);
    cswap_step_drop(less, v9, 7, 9, v10);
    cswap_step_drop(less, v10, 8, 10, v11);
}

fix sort13_inv_16(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool
) -> bool {
    (if p0 {
        (if p1 {
            (p2 && (p3 && (p4 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))))
        } else {
            (if p2 {
                (if p3 {
                    (p4 && (p6 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                } else {
                    (p4 && (p6 && (if p7 {
                        (p8 && (p9 && (p10 && (p11 && (p12)))))
                    } else {
                        (p8 && (p10 && (p11 && (p12))))
                    })))
                })
            } else {
                (if p3 {
                    (p4 && (p6 && (if p7 {
                        (p8 && (p9 && (p10 && (p11 && (p12)))))
                    } else {
                        (p9 && (p10 && (p11 && (p12))))
                    })))
                } else {
                    (p4 && (if p6 {
                        (if p7 { (p8 && (p9 && (p10 && (p11 && (p12))))) } else { (p10 && (p11 && (p12))) })
                    } else {
                        (if p7 {
                            (p8 && (p9 && (p10 && (p11 && (p12)))))
                        } else {
                            (if p8 {
                                (p10 && (p11 && (p12)))
                            } else {
                                (if p9 { (p10 && (p11 && (p12))) } else { (p11 && (p12)) })
                            })
                        })
                    }))
                })
            })
        })
    } else {
        (if p1 {
            (p2 && (p3 && (if p4 {
                (if p5 {
                    (p6 && (p7 && (p8 && (p9 && (p10 && (p11))))))
                } else {
                    (p6 && (p7 && (p8 && (p9 && (p10 && (if p11 { true } else { (p12) }))))))
                })
            } else {
                (if p5 {
                    (p6 && (p7 && (p8 && (p9 && (p10 && (p11))))))
                } else {
                    (p6 && (p7 && (p8 && (p9 && (p10)))))
                })
            })))
        } else {
            (if p2 {
                (if p3 {
                    (if p4 {
                        (if p5 {
                            (p6 && (p8 && (p9 && (p10 && (p11)))))
                        } else {
                            (p6 && (p8 && (p9 && (p10 && (if p11 { true } else { (p12) })))))
                        })
                    } else {
                        (if p5 {
                            (p6 && (p8 && (p9 && (p10 && (p11)))))
                        } else {
                            (p6 && (p8 && (p9 && (p10))))
                        })
                    })
                } else {
                    (if p4 {
                        (if p5 {
                            (p6 && (if p7 { (p8 && (p9 && (p10 && (p11)))) } else { (p8 && (p10 && (p11))) }))
                        } else {
                            (p6 && (if p7 {
                                (p8 && (p9 && (p10 && (if p11 { true } else { (p12) }))))
                            } else {
                                (p8 && (p10 && (if p11 { true } else { (p12) })))
                            }))
                        })
                    } else {
                        (if p5 {
                            (p6 && (if p7 { (p8 && (p9 && (p10 && (p11)))) } else { (p8 && (p10 && (p11))) }))
                        } else {
                            (p6 && (if p7 { (p8 && (p9 && (p10))) } else { (p8 && (p10)) }))
                        })
                    })
                })
            } else {
                (if p3 {
                    (if p4 {
                        (if p5 {
                            (p6 && (if p7 { (p8 && (p9 && (p10 && (p11)))) } else { (p9 && (p10 && (p11))) }))
                        } else {
                            (p6 && (if p7 {
                                (p8 && (p9 && (p10 && (if p11 { true } else { (p12) }))))
                            } else {
                                (p9 && (p10 && (if p11 { true } else { (p12) })))
                            }))
                        })
                    } else {
                        (if p5 {
                            (p6 && (if p7 { (p8 && (p9 && (p10 && (p11)))) } else { (p9 && (p10 && (p11))) }))
                        } else {
                            (p6 && (if p7 { (p8 && (p9 && (p10))) } else { (p9 && (p10)) }))
                        })
                    })
                } else {
                    (if p4 {
                        (if p5 {
                            (if p6 {
                                (if p7 { (p8 && (p9 && (p10 && (p11)))) } else { (p10 && (p11)) })
                            } else {
                                (if p7 {
                                    (p8 && (p9 && (p10 && (p11))))
                                } else {
                                    (if p8 {
                                        (p10 && (p11))
                                    } else {
                                        (if p9 { (p10 && (p11)) } else { (p11) })
                                    })
                                })
                            })
                        } else {
                            (if p6 {
                                (if p7 {
                                    (p8 && (p9 && (p10 && (if p11 { true } else { (p12) }))))
                                } else {
                                    (p10 && (if p11 { true } else { (p12) }))
                                })
                            } else {
                                (if p7 {
                                    (p8 && (p9 && (p10 && (if p11 { true } else { (p12) }))))
                                } else {
                                    (if p8 {
                                        (p10 && (if p11 { true } else { (p12) }))
                                    } else {
                                        (if p9 {
                                            (p10 && (if p11 { true } else { (p12) }))
                                        } else {
                                            (if p11 { true } else { (p12) })
                                        })
                                    })
                                })
                            })
                        })
                    } else {
                        (if p5 {
                            (if p6 {
                                (if p7 { (p8 && (p9 && (p10 && (p11)))) } else { (p10 && (p11)) })
                            } else {
                                (if p7 {
                                    (p8 && (p9 && (p10 && (p11))))
                                } else {
                                    (if p8 {
                                        (p10 && (p11))
                                    } else {
                                        (if p9 { (p10 && (p11)) } else { (p11) })
                                    })
                                })
                            })
                        } else {
                            (if p6 {
                                (if p7 { (p8 && (p9 && (p10))) } else { (p10) })
                            } else {
                                (if p7 {
                                    (p8 && (p9 && (p10)))
                                } else {
                                    (if p8 { (p10) } else { (if p9 { (p10) } else { true }) })
                                })
                            })
                        })
                    })
                })
            })
        })
    })
}

lem sort13_stage_11_16(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool, q11_lo: bool, q11_hi: bool, q12_lo: bool, q12_hi: bool, q13_lo: bool,
    q13_hi: bool, q14_lo: bool, q14_hi: bool, q15_lo: bool, q15_hi: bool
)
    req sort13_inv_11(p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12) == true &&
        (q11_lo == (p0 && p4)) && (q11_hi == (p0 || p4)) && (q12_lo == (p1 && p2)) &&
        (q12_hi == (p1 || p2)) && (q13_lo == (p3 && p6)) && (q13_hi == (p3 || p6)) &&
        (q14_lo == (p7 && p8)) && (q14_hi == (p7 || p8)) && (q15_lo == (p9 && p10)) &&
        (q15_hi == (p9 || p10));
    ens sort13_inv_16(q11_lo, q12_lo, q12_hi, q13_lo, q11_hi, p5, q13_hi, q14_lo, q14_hi, q15_lo, q15_hi, p11,
        p12) == true;
{
    if (p0) {
        if (p1) {
            if (p2) {
            } else {
                if (p3) {
                    if (p4) {
                    } else {
                    }
                } else {
                    if (p4) {
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                }
            }
        } else {
            if (p2) {
                    if (p4) {
                        if (p5) {
                        } else {
                        }
                    } else {
                        if (p5) {
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
            } else {
                if (p3) {
                    if (p4) {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    } else {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
                } else {
                    if (p4) {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    } else {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
                }
            }
        }
    } else {
        if (p1) {
            if (p2) {
                    if (p4) {
                    } else {
                    }
            } else {
                if (p3) {
                    if (p4) {
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                } else {
                    if (p4) {
                        if (p5) {
                        } else {
                        }
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                }
            }
        } else {
            if (p2) {
                    if (p4) {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    } else {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
            } else {
                if (p3) {
                    if (p4) {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    } else {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
                } else {
                    if (p4) {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    } else {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
                }
            }
        }
    }
}

pred sort13_pred_16(xs: list<i32>) = sort13_inv_16((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1), (nth(9, xs) == 1), (nth(10, xs) == 1), (nth(11, xs) == 1), (nth(12, xs) == 1)) == true;

lem sort13_lift_11_16<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v11: list<T>, v12: list<T>, v13: list<T>, v14: list<T>,
    v15: list<T>, v16: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v11) == true &&
        length(v11) == 13 && 0 < occurrence_count(pivot, domain) &*&
            sort13_pred_11(map((threshold_01)(less, pivot), v11)) &*& cswap_step(less, v11, 0, 4, v12) &*&
            cswap_step(less, v12, 1, 2, v13) &*& cswap_step(less, v13, 3, 6, v14) &*&
            cswap_step(less, v14, 7, 8, v15) &*& cswap_step(less, v15, 9, 10, v16);
    ens is_perm(domain, v16) == true && length(v16) == 13 &*& sort13_pred_16(map((threshold_01)(less, pivot), v16));
{
    let project = (threshold_01)(less, pivot);
    open sort13_pred_11(map(project, v11));
    let bits_in = map(project, v11);
    map_length(project, v11);
    unpack_i32_13(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    let b9 = nth(9, bits_in);
    let b10 = nth(10, bits_in);
    let b11 = nth(11, bits_in);
    let b12 = nth(12, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v11, 0, 4, v12);
    cswap_step_project_01(less, domain, v11, pivot, 0, 4, v12,
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12], b0, b4);
    open i32_cswap_out(b0, b4, ?w11_lo, ?w11_hi);
    assert map(project, v12) == [w11_lo, b1, b2, b3, w11_hi, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v12, 1, 2, v13);
    cswap_step_project_01(less, domain, v12, pivot, 1, 2, v13,
        [w11_lo, b1, b2, b3, w11_hi, b5, b6, b7, b8, b9, b10, b11, b12], b1, b2);
    open i32_cswap_out(b1, b2, ?w12_lo, ?w12_hi);
    assert map(project, v13) == [w11_lo, w12_lo, w12_hi, b3, w11_hi, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v13, 3, 6, v14);
    cswap_step_project_01(less, domain, v13, pivot, 3, 6, v14,
        [w11_lo, w12_lo, w12_hi, b3, w11_hi, b5, b6, b7, b8, b9, b10, b11, b12], b3, b6);
    open i32_cswap_out(b3, b6, ?w13_lo, ?w13_hi);
    assert map(project, v14) == [w11_lo, w12_lo, w12_hi, w13_lo, w11_hi, b5, w13_hi, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v14, 7, 8, v15);
    cswap_step_project_01(less, domain, v14, pivot, 7, 8, v15,
        [w11_lo, w12_lo, w12_hi, w13_lo, w11_hi, b5, w13_hi, b7, b8, b9, b10, b11, b12], b7, b8);
    open i32_cswap_out(b7, b8, ?w14_lo, ?w14_hi);
    assert map(project, v15) == [w11_lo, w12_lo, w12_hi, w13_lo, w11_hi, b5, w13_hi, w14_lo, w14_hi, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v15, 9, 10, v16);
    cswap_step_project_01(less, domain, v15, pivot, 9, 10, v16,
        [w11_lo, w12_lo, w12_hi, w13_lo, w11_hi, b5, w13_hi, w14_lo, w14_hi, b9, b10, b11, b12], b9, b10);
    open i32_cswap_out(b9, b10, ?w15_lo, ?w15_hi);
    assert map(project, v16) == [w11_lo, w12_lo, w12_hi, w13_lo, w11_hi, b5, w13_hi, w14_lo, w14_hi, w15_lo,
        w15_hi, b11, b12];
    sort13_stage_11_16((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (b9 == 1), (b10 == 1), (b11 == 1), (b12 == 1), (w11_lo == 1), (w11_hi == 1), (w12_lo == 1),
        (w12_hi == 1), (w13_lo == 1), (w13_hi == 1), (w14_lo == 1), (w14_hi == 1), (w15_lo == 1),
        (w15_hi == 1));
    close sort13_pred_16(map(project, v16));
    cswap_step_drop(less, v11, 0, 4, v12);
    cswap_step_drop(less, v12, 1, 2, v13);
    cswap_step_drop(less, v13, 3, 6, v14);
    cswap_step_drop(less, v14, 7, 8, v15);
    cswap_step_drop(less, v15, 9, 10, v16);
}

fix sort13_inv_21(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool
) -> bool {
    (if p0 {
        (if p1 {
            (p2 && (p3 && (p4 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))))
        } else {
            (if p2 {
                (if p3 {
                    (p4 && (p6 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                } else {
                    (p4 && (if p5 {
                        (p6 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                    } else {
                        (p6 && (if p7 {
                            (p8 && (p9 && (p10 && (p11 && (p12)))))
                        } else {
                            (p8 && (p10 && (p11 && (p12))))
                        }))
                    }))
                })
            } else {
                (if p3 {
                    (p4 && (p6 && (if p7 {
                        (p8 && (p9 && (p10 && (p11 && (p12)))))
                    } else {
                        (p9 && (p10 && (p11 && (p12))))
                    })))
                } else {
                    (if p4 {
                        (if p5 {
                            (p6 && (if p7 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (p9 && (p10 && (p11 && (p12))))
                            }))
                        } else {
                            (p6 && (if p7 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (p10 && (p11 && (p12)))
                            }))
                        })
                    } else {
                        (if p5 {
                            (p6 && (if p7 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (p9 && (p10 && (p11 && (p12))))
                            }))
                        } else {
                            (p6 && (if p7 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (if p8 { (p10 && (p11 && (p12))) } else { (p11 && (p12)) })
                            }))
                        })
                    })
                })
            })
        })
    } else {
        (if p1 {
            (p2 && (p3 && (if p4 {
                (p6 && (p7 && (p9 && (p10 && (p11 && (p12))))))
            } else {
                (if p5 {
                    (p6 && (p7 && (p9 && (p10 && (p11 && (p12))))))
                } else {
                    (p6 && (p7 && (if p8 {
                        (p9 && (p10 && (p11 && (p12))))
                    } else {
                        (p9 && (p11 && (p12)))
                    })))
                })
            })))
        } else {
            (if p2 {
                (if p3 {
                    (if p4 {
                        (p6 && (p9 && (p10 && (p11 && (p12)))))
                    } else {
                        (if p5 {
                            (p6 && (p9 && (p10 && (p11 && (p12)))))
                        } else {
                            (p6 && (if p8 {
                                (p9 && (p10 && (p11 && (p12))))
                            } else {
                                (p9 && (p11 && (p12)))
                            }))
                        })
                    })
                } else {
                    (if p4 {
                        (if p5 {
                            (p6 && (p9 && (p10 && (p11 && (p12)))))
                        } else {
                            (p6 && (if p7 {
                                (p9 && (p10 && (p11 && (p12))))
                            } else {
                                (p10 && (p11 && (p12)))
                            }))
                        })
                    } else {
                        (if p5 {
                            (p6 && (p9 && (p10 && (p11 && (p12)))))
                        } else {
                            (p6 && (if p7 {
                                (if p8 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p11 && (p12))) })
                            } else {
                                (if p8 { (p10 && (p11 && (p12))) } else { (p11 && (p12)) })
                            }))
                        })
                    })
                })
            } else {
                (if p3 {
                    (if p4 {
                        (p6 && (if p7 {
                            (p9 && (p10 && (p11 && (p12))))
                        } else {
                            (if p8 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p10 && (p12))) })
                        }))
                    } else {
                        (if p5 {
                            (p6 && (if p7 {
                                (p9 && (p10 && (p11 && (p12))))
                            } else {
                                (if p8 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p10 && (p12))) })
                            }))
                        } else {
                            (p6 && (if p7 {
                                (if p8 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p11 && (p12))) })
                            } else {
                                (if p8 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p12)) })
                            }))
                        })
                    })
                } else {
                    (if p4 {
                        (if p5 {
                            (p6 && (if p7 {
                                (p9 && (p10 && (p11 && (p12))))
                            } else {
                                (if p8 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p10 && (p12))) })
                            }))
                        } else {
                            (p6 && (if p7 {
                                (p9 && (p10 && (p11 && (p12))))
                            } else {
                                (if p8 { (p10 && (p11 && (p12))) } else { (p10 && (p12)) })
                            }))
                        })
                    } else {
                        (if p5 {
                            (if p7 {
                                (p9 && (p10 && (p11 && (p12))))
                            } else {
                                (if p8 { (p9 && (p10 && (p11 && (p12)))) } else { (p9 && (p10 && (p12))) })
                            })
                        } else {
                            (if p6 {
                                (if p7 {
                                    (if p8 {
                                        (p9 && (p10 && (p11 && (p12))))
                                    } else {
                                        (p9 && (p11 && (p12)))
                                    })
                                } else {
                                    (if p8 { (p10 && (p11 && (p12))) } else { (p12) })
                                })
                            } else {
                                (if p7 {
                                    (if p8 {
                                        (p9 && (p10 && (p11 && (p12))))
                                    } else {
                                        (p9 && (p11 && (p12)))
                                    })
                                } else {
                                    (if p8 {
                                        (p10 && (p11 && (p12)))
                                    } else {
                                        (if p9 {
                                            (p12)
                                        } else {
                                            (if p10 { (p12) } else { (if p11 { (p12) } else { true }) })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        })
    })
}

lem sort13_stage_16_21(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool, q16_lo: bool, q16_hi: bool, q17_lo: bool, q17_hi: bool, q18_lo: bool,
    q18_hi: bool, q19_lo: bool, q19_hi: bool, q20_lo: bool, q20_hi: bool
)
    req sort13_inv_16(p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12) == true &&
        (q16_lo == (p11 && p12)) && (q16_hi == (p11 || p12)) && (q17_lo == (p4 && p6)) &&
        (q17_hi == (p4 || p6)) && (q18_lo == (p5 && p9)) && (q18_hi == (p5 || p9)) &&
        (q19_lo == (p8 && q16_lo)) && (q19_hi == (p8 || q16_lo)) && (q20_lo == (p10 && q16_hi)) &&
        (q20_hi == (p10 || q16_hi));
    ens sort13_inv_21(p0, p1, p2, p3, q17_lo, q18_lo, q17_hi, p7, q19_lo, q18_hi, q20_lo, q19_hi, q20_hi) == true;
{
    if (p0) {
        if (p1) {
        } else {
            if (p2) {
                if (p3) {
                } else {
                }
            } else {
                if (p3) {
                } else {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                }
            }
        }
    } else {
        if (p1) {
                    if (p4) {
                    } else {
                    }
        } else {
            if (p2) {
                if (p3) {
                    if (p4) {
                        if (p5) {
                        } else {
                        }
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                } else {
                    if (p4) {
                        if (p5) {
                        } else {
                        }
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                }
            } else {
                if (p3) {
                    if (p4) {
                        if (p5) {
                        } else {
                        }
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                } else {
                    if (p4) {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    } else {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
                }
            }
        }
    }
}

pred sort13_pred_21(xs: list<i32>) = sort13_inv_21((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1), (nth(9, xs) == 1), (nth(10, xs) == 1), (nth(11, xs) == 1), (nth(12, xs) == 1)) == true;

lem sort13_lift_16_21<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v16: list<T>, v17: list<T>, v18: list<T>, v19: list<T>,
    v20: list<T>, v21: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v16) == true &&
        length(v16) == 13 && 0 < occurrence_count(pivot, domain) &*&
            sort13_pred_16(map((threshold_01)(less, pivot), v16)) &*& cswap_step(less, v16, 11, 12, v17) &*&
            cswap_step(less, v17, 4, 6, v18) &*& cswap_step(less, v18, 5, 9, v19) &*&
            cswap_step(less, v19, 8, 11, v20) &*& cswap_step(less, v20, 10, 12, v21);
    ens is_perm(domain, v21) == true && length(v21) == 13 &*& sort13_pred_21(map((threshold_01)(less, pivot), v21));
{
    let project = (threshold_01)(less, pivot);
    open sort13_pred_16(map(project, v16));
    let bits_in = map(project, v16);
    map_length(project, v16);
    unpack_i32_13(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    let b9 = nth(9, bits_in);
    let b10 = nth(10, bits_in);
    let b11 = nth(11, bits_in);
    let b12 = nth(12, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v16, 11, 12, v17);
    cswap_step_project_01(less, domain, v16, pivot, 11, 12, v17,
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12], b11, b12);
    open i32_cswap_out(b11, b12, ?w16_lo, ?w16_hi);
    assert map(project, v17) == [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, w16_lo, w16_hi];
    cswap_step_perm(less, domain, v17, 4, 6, v18);
    cswap_step_project_01(less, domain, v17, pivot, 4, 6, v18,
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, w16_lo, w16_hi], b4, b6);
    open i32_cswap_out(b4, b6, ?w17_lo, ?w17_hi);
    assert map(project, v18) == [b0, b1, b2, b3, w17_lo, b5, w17_hi, b7, b8, b9, b10, w16_lo, w16_hi];
    cswap_step_perm(less, domain, v18, 5, 9, v19);
    cswap_step_project_01(less, domain, v18, pivot, 5, 9, v19,
        [b0, b1, b2, b3, w17_lo, b5, w17_hi, b7, b8, b9, b10, w16_lo, w16_hi], b5, b9);
    open i32_cswap_out(b5, b9, ?w18_lo, ?w18_hi);
    assert map(project, v19) == [b0, b1, b2, b3, w17_lo, w18_lo, w17_hi, b7, b8, w18_hi, b10, w16_lo, w16_hi];
    cswap_step_perm(less, domain, v19, 8, 11, v20);
    cswap_step_project_01(less, domain, v19, pivot, 8, 11, v20,
        [b0, b1, b2, b3, w17_lo, w18_lo, w17_hi, b7, b8, w18_hi, b10, w16_lo, w16_hi], b8, w16_lo);
    open i32_cswap_out(b8, w16_lo, ?w19_lo, ?w19_hi);
    assert map(project, v20) == [b0, b1, b2, b3, w17_lo, w18_lo, w17_hi, b7, w19_lo, w18_hi, b10, w19_hi, w16_hi];
    cswap_step_perm(less, domain, v20, 10, 12, v21);
    cswap_step_project_01(less, domain, v20, pivot, 10, 12, v21,
        [b0, b1, b2, b3, w17_lo, w18_lo, w17_hi, b7, w19_lo, w18_hi, b10, w19_hi, w16_hi], b10, w16_hi);
    open i32_cswap_out(b10, w16_hi, ?w20_lo, ?w20_hi);
    assert map(project, v21) == [b0, b1, b2, b3, w17_lo, w18_lo, w17_hi, b7, w19_lo, w18_hi, w20_lo, w19_hi, w20_hi];
    sort13_stage_16_21((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (b9 == 1), (b10 == 1), (b11 == 1), (b12 == 1), (w16_lo == 1), (w16_hi == 1), (w17_lo == 1),
        (w17_hi == 1), (w18_lo == 1), (w18_hi == 1), (w19_lo == 1), (w19_hi == 1), (w20_lo == 1),
        (w20_hi == 1));
    close sort13_pred_21(map(project, v21));
    cswap_step_drop(less, v16, 11, 12, v17);
    cswap_step_drop(less, v17, 4, 6, v18);
    cswap_step_drop(less, v18, 5, 9, v19);
    cswap_step_drop(less, v19, 8, 11, v20);
    cswap_step_drop(less, v20, 10, 12, v21);
}

fix sort13_inv_26(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool
) -> bool {
    (if p0 {
        (if p1 {
            (p2 && (p3 && (p4 && (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))))))
        } else {
            (if p2 {
                (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))
            } else {
                (if p3 {
                    (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))
                } else {
                    (if p4 {
                        (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))
                    } else {
                        (p5 && (p6 && (p9 && (p10 && (p11 && (p12))))))
                    })
                })
            })
        })
    } else {
        (if p1 {
            (p2 && (if p3 {
                (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
            } else {
                (if p4 {
                    (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                } else {
                    (if p5 {
                        (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                    } else {
                        (p6 && (p7 && (p8 && (p10 && (p11 && (p12))))))
                    })
                })
            }))
        } else {
            (if p2 {
                (if p3 {
                    (if p4 {
                        (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                    } else {
                        (p6 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                    })
                } else {
                    (if p4 {
                        (p6 && (p7 && (p9 && (p10 && (p11 && (p12))))))
                    } else {
                        (if p5 {
                            (p6 && (if p7 {
                                (if p8 { (p10 && (p11 && (p12))) } else { (p9 && (p10 && (p11 && (p12)))) })
                            } else {
                                (p9 && (p10 && (p11 && (p12))))
                            }))
                        } else {
                            (p6 && (if p7 {
                                (p10 && (p11 && (p12)))
                            } else {
                                (if p8 {
                                    (p10 && (p11 && (p12)))
                                } else {
                                    (if p9 { (p10 && (p11 && (p12))) } else { (p11 && (p12)) })
                                })
                            }))
                        })
                    })
                })
            } else {
                (if p3 {
                    (if p4 {
                        (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                    } else {
                        (p6 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                    })
                } else {
                    (if p4 {
                        (p6 && (p7 && (p9 && (p10 && (p11 && (p12))))))
                    } else {
                        (if p5 {
                            (if p6 {
                                (if p7 {
                                    (p10 && (p11 && (p12)))
                                } else {
                                    (if p8 {
                                        (p10 && (p11 && (p12)))
                                    } else {
                                        (if p9 { (p10 && (p11 && (p12))) } else { (p11 && (p12)) })
                                    })
                                })
                            } else {
                                (if p7 {
                                    (p9 && (p10 && (p11 && (p12))))
                                } else {
                                    (if p8 {
                                        (p9 && (p10 && (p11 && (p12))))
                                    } else {
                                        (p9 && (p10 && (p12)))
                                    })
                                })
                            })
                        } else {
                            (if p6 {
                                (if p7 {
                                    (p10 && (p11 && (p12)))
                                } else {
                                    (if p8 {
                                        (p10 && (p11 && (p12)))
                                    } else {
                                        (if p9 { (p10 && (p11 && (p12))) } else { (p11 && (p12)) })
                                    })
                                })
                            } else {
                                (if p7 {
                                    (if p8 {
                                        (p9 && (p10 && (p11 && (p12))))
                                    } else {
                                        (p10 && (p11 && (p12)))
                                    })
                                } else {
                                    (if p8 {
                                        (p10 && (p11 && (p12)))
                                    } else {
                                        (if p9 {
                                            (p10 && (p12))
                                        } else {
                                            (if p10 { (p12) } else { (if p11 { (p12) } else { true }) })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        })
    })
}

lem sort13_stage_21_26(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool, q21_lo: bool, q21_hi: bool, q22_lo: bool, q22_hi: bool, q23_lo: bool,
    q23_hi: bool, q24_lo: bool, q24_hi: bool, q25_lo: bool, q25_hi: bool
)
    req sort13_inv_21(p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12) == true &&
        (q21_lo == (p0 && p5)) && (q21_hi == (p0 || p5)) && (q22_lo == (p3 && p8)) &&
        (q22_hi == (p3 || p8)) && (q23_lo == (p4 && p7)) && (q23_hi == (p4 || p7)) &&
        (q24_lo == (p6 && p11)) && (q24_hi == (p6 || p11)) && (q25_lo == (p9 && p10)) &&
        (q25_hi == (p9 || p10));
    ens sort13_inv_26(q21_lo, p1, p2, q22_lo, q23_lo, q21_hi, q24_lo, q23_hi, q22_hi, q25_lo, q25_hi, q24_hi,
        p12) == true;
{
    if (p0) {
        if (p1) {
        } else {
            if (p2) {
                if (p3) {
                } else {
                }
            } else {
                if (p3) {
                } else {
                    if (p4) {
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                }
            }
        }
    } else {
        if (p1) {
                    if (p4) {
                    } else {
                    }
        } else {
            if (p2) {
                if (p3) {
                    if (p4) {
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                } else {
                    if (p4) {
                        if (p5) {
                        } else {
                        }
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                }
            } else {
                if (p3) {
                    if (p4) {
                        if (p5) {
                        } else {
                        }
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                } else {
                    if (p4) {
                        if (p5) {
                        } else {
                        }
                    } else {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
                }
            }
        }
    }
}

pred sort13_pred_26(xs: list<i32>) = sort13_inv_26((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1), (nth(9, xs) == 1), (nth(10, xs) == 1), (nth(11, xs) == 1), (nth(12, xs) == 1)) == true;

lem sort13_lift_21_26<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v21: list<T>, v22: list<T>, v23: list<T>, v24: list<T>,
    v25: list<T>, v26: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v21) == true &&
        length(v21) == 13 && 0 < occurrence_count(pivot, domain) &*&
            sort13_pred_21(map((threshold_01)(less, pivot), v21)) &*& cswap_step(less, v21, 0, 5, v22) &*&
            cswap_step(less, v22, 3, 8, v23) &*& cswap_step(less, v23, 4, 7, v24) &*&
            cswap_step(less, v24, 6, 11, v25) &*& cswap_step(less, v25, 9, 10, v26);
    ens is_perm(domain, v26) == true && length(v26) == 13 &*& sort13_pred_26(map((threshold_01)(less, pivot), v26));
{
    let project = (threshold_01)(less, pivot);
    open sort13_pred_21(map(project, v21));
    let bits_in = map(project, v21);
    map_length(project, v21);
    unpack_i32_13(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    let b9 = nth(9, bits_in);
    let b10 = nth(10, bits_in);
    let b11 = nth(11, bits_in);
    let b12 = nth(12, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v21, 0, 5, v22);
    cswap_step_project_01(less, domain, v21, pivot, 0, 5, v22,
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12], b0, b5);
    open i32_cswap_out(b0, b5, ?w21_lo, ?w21_hi);
    assert map(project, v22) == [w21_lo, b1, b2, b3, b4, w21_hi, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v22, 3, 8, v23);
    cswap_step_project_01(less, domain, v22, pivot, 3, 8, v23,
        [w21_lo, b1, b2, b3, b4, w21_hi, b6, b7, b8, b9, b10, b11, b12], b3, b8);
    open i32_cswap_out(b3, b8, ?w22_lo, ?w22_hi);
    assert map(project, v23) == [w21_lo, b1, b2, w22_lo, b4, w21_hi, b6, b7, w22_hi, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v23, 4, 7, v24);
    cswap_step_project_01(less, domain, v23, pivot, 4, 7, v24,
        [w21_lo, b1, b2, w22_lo, b4, w21_hi, b6, b7, w22_hi, b9, b10, b11, b12], b4, b7);
    open i32_cswap_out(b4, b7, ?w23_lo, ?w23_hi);
    assert map(project, v24) == [w21_lo, b1, b2, w22_lo, w23_lo, w21_hi, b6, w23_hi, w22_hi, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v24, 6, 11, v25);
    cswap_step_project_01(less, domain, v24, pivot, 6, 11, v25,
        [w21_lo, b1, b2, w22_lo, w23_lo, w21_hi, b6, w23_hi, w22_hi, b9, b10, b11, b12], b6, b11);
    open i32_cswap_out(b6, b11, ?w24_lo, ?w24_hi);
    assert map(project, v25) == [w21_lo, b1, b2, w22_lo, w23_lo, w21_hi, w24_lo, w23_hi, w22_hi, b9, b10, w24_hi, b12];
    cswap_step_perm(less, domain, v25, 9, 10, v26);
    cswap_step_project_01(less, domain, v25, pivot, 9, 10, v26,
        [w21_lo, b1, b2, w22_lo, w23_lo, w21_hi, w24_lo, w23_hi, w22_hi, b9, b10, w24_hi, b12], b9, b10);
    open i32_cswap_out(b9, b10, ?w25_lo, ?w25_hi);
    assert map(project, v26) == [w21_lo, b1, b2, w22_lo, w23_lo, w21_hi, w24_lo, w23_hi, w22_hi, w25_lo,
        w25_hi, w24_hi, b12];
    sort13_stage_21_26((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (b9 == 1), (b10 == 1), (b11 == 1), (b12 == 1), (w21_lo == 1), (w21_hi == 1), (w22_lo == 1),
        (w22_hi == 1), (w23_lo == 1), (w23_hi == 1), (w24_lo == 1), (w24_hi == 1), (w25_lo == 1),
        (w25_hi == 1));
    close sort13_pred_26(map(project, v26));
    cswap_step_drop(less, v21, 0, 5, v22);
    cswap_step_drop(less, v22, 3, 8, v23);
    cswap_step_drop(less, v23, 4, 7, v24);
    cswap_step_drop(less, v24, 6, 11, v25);
    cswap_step_drop(less, v25, 9, 10, v26);
}

fix sort13_inv_31(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool
) -> bool {
    (if p0 {
        (p1 && (p2 && (p3 && (p4 && (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))))))
    } else {
        (if p1 {
            (if p2 {
                (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))
            } else {
                (if p3 {
                    (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))
                } else {
                    (if p4 {
                        (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))
                    } else {
                        (p5 && (if p6 {
                            (if p7 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (p9 && (p10 && (p11 && (p12))))
                            })
                        } else {
                            (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                        }))
                    })
                })
            })
        } else {
            (if p2 {
                (if p3 {
                    (if p4 {
                        (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))
                    } else {
                        (p5 && (p6 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                    })
                } else {
                    (if p4 {
                        (p5 && (p6 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                    } else {
                        (p5 && (if p6 {
                            (if p7 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (p9 && (p10 && (p11 && (p12))))
                            })
                        } else {
                            (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                        }))
                    })
                })
            } else {
                (if p3 {
                    (if p4 {
                        (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                    } else {
                        (p6 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                    })
                } else {
                    (if p4 {
                        (p6 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                    } else {
                        (if p5 {
                            (if p6 {
                                (if p7 {
                                    (p8 && (p9 && (p10 && (p11 && (p12)))))
                                } else {
                                    (p9 && (p10 && (p11 && (p12))))
                                })
                            } else {
                                (if p7 {
                                    (p8 && (p9 && (p10 && (p11 && (p12)))))
                                } else {
                                    (if p8 {
                                        (p9 && (p10 && (p11 && (p12))))
                                    } else {
                                        (p9 && (p11 && (p12)))
                                    })
                                })
                            })
                        } else {
                            (if p6 {
                                (if p7 {
                                    (p8 && (p9 && (p10 && (p11 && (p12)))))
                                } else {
                                    (p9 && (p10 && (p11 && (p12))))
                                })
                            } else {
                                (if p7 {
                                    (p8 && (p9 && (p10 && (p11 && (p12)))))
                                } else {
                                    (if p8 {
                                        (p10 && (p11 && (p12)))
                                    } else {
                                        (if p9 {
                                            (p11 && (p12))
                                        } else {
                                            (if p10 {
                                                (p11 && (p12))
                                            } else {
                                                (if p11 { (p12) } else { true })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        })
    })
}

lem sort13_stage_26_31(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool, q26_lo: bool, q26_hi: bool, q27_lo: bool, q27_hi: bool, q28_lo: bool,
    q28_hi: bool, q29_lo: bool, q29_hi: bool, q30_lo: bool, q30_hi: bool
)
    req sort13_inv_26(p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12) == true &&
        (q26_lo == (p0 && p1)) && (q26_hi == (p0 || p1)) && (q27_lo == (p2 && p5)) &&
        (q27_hi == (p2 || p5)) && (q28_lo == (p6 && p9)) && (q28_hi == (p6 || p9)) &&
        (q29_lo == (p7 && p8)) && (q29_hi == (p7 || p8)) && (q30_lo == (p10 && p11)) &&
        (q30_hi == (p10 || p11));
    ens sort13_inv_31(q26_lo, q26_hi, q27_lo, p3, p4, q27_hi, q28_lo, q29_lo, q29_hi, q28_hi, q30_lo, q30_hi,
        p12) == true;
{
    if (p0) {
        if (p1) {
        } else {
            if (p2) {
            } else {
            }
        }
    } else {
        if (p1) {
                if (p3) {
                } else {
                }
        } else {
            if (p2) {
                if (p3) {
                } else {
                    if (p4) {
                    } else {
                        if (p5) {
                        } else {
                        }
                    }
                }
            } else {
                if (p3) {
                } else {
                    if (p4) {
                    } else {
                        if (p5) {
                            if (p6) {
                            } else {
                            }
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
                }
            }
        }
    }
}

pred sort13_pred_31(xs: list<i32>) = sort13_inv_31((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1), (nth(9, xs) == 1), (nth(10, xs) == 1), (nth(11, xs) == 1), (nth(12, xs) == 1)) == true;

lem sort13_lift_26_31<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v26: list<T>, v27: list<T>, v28: list<T>, v29: list<T>,
    v30: list<T>, v31: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v26) == true &&
        length(v26) == 13 && 0 < occurrence_count(pivot, domain) &*&
            sort13_pred_26(map((threshold_01)(less, pivot), v26)) &*& cswap_step(less, v26, 0, 1, v27) &*&
            cswap_step(less, v27, 2, 5, v28) &*& cswap_step(less, v28, 6, 9, v29) &*&
            cswap_step(less, v29, 7, 8, v30) &*& cswap_step(less, v30, 10, 11, v31);
    ens is_perm(domain, v31) == true && length(v31) == 13 &*& sort13_pred_31(map((threshold_01)(less, pivot), v31));
{
    let project = (threshold_01)(less, pivot);
    open sort13_pred_26(map(project, v26));
    let bits_in = map(project, v26);
    map_length(project, v26);
    unpack_i32_13(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    let b9 = nth(9, bits_in);
    let b10 = nth(10, bits_in);
    let b11 = nth(11, bits_in);
    let b12 = nth(12, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v26, 0, 1, v27);
    cswap_step_project_01(less, domain, v26, pivot, 0, 1, v27,
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12], b0, b1);
    open i32_cswap_out(b0, b1, ?w26_lo, ?w26_hi);
    assert map(project, v27) == [w26_lo, w26_hi, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v27, 2, 5, v28);
    cswap_step_project_01(less, domain, v27, pivot, 2, 5, v28,
        [w26_lo, w26_hi, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12], b2, b5);
    open i32_cswap_out(b2, b5, ?w27_lo, ?w27_hi);
    assert map(project, v28) == [w26_lo, w26_hi, w27_lo, b3, b4, w27_hi, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v28, 6, 9, v29);
    cswap_step_project_01(less, domain, v28, pivot, 6, 9, v29,
        [w26_lo, w26_hi, w27_lo, b3, b4, w27_hi, b6, b7, b8, b9, b10, b11, b12], b6, b9);
    open i32_cswap_out(b6, b9, ?w28_lo, ?w28_hi);
    assert map(project, v29) == [w26_lo, w26_hi, w27_lo, b3, b4, w27_hi, w28_lo, b7, b8, w28_hi, b10, b11, b12];
    cswap_step_perm(less, domain, v29, 7, 8, v30);
    cswap_step_project_01(less, domain, v29, pivot, 7, 8, v30,
        [w26_lo, w26_hi, w27_lo, b3, b4, w27_hi, w28_lo, b7, b8, w28_hi, b10, b11, b12], b7, b8);
    open i32_cswap_out(b7, b8, ?w29_lo, ?w29_hi);
    assert map(project, v30) == [w26_lo, w26_hi, w27_lo, b3, b4, w27_hi, w28_lo, w29_lo, w29_hi, w28_hi, b10, b11, b12];
    cswap_step_perm(less, domain, v30, 10, 11, v31);
    cswap_step_project_01(less, domain, v30, pivot, 10, 11, v31,
        [w26_lo, w26_hi, w27_lo, b3, b4, w27_hi, w28_lo, w29_lo, w29_hi, w28_hi, b10, b11, b12], b10, b11);
    open i32_cswap_out(b10, b11, ?w30_lo, ?w30_hi);
    assert map(project, v31) == [w26_lo, w26_hi, w27_lo, b3, b4, w27_hi, w28_lo, w29_lo, w29_hi, w28_hi,
        w30_lo, w30_hi, b12];
    sort13_stage_26_31((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (b9 == 1), (b10 == 1), (b11 == 1), (b12 == 1), (w26_lo == 1), (w26_hi == 1), (w27_lo == 1),
        (w27_hi == 1), (w28_lo == 1), (w28_hi == 1), (w29_lo == 1), (w29_hi == 1), (w30_lo == 1),
        (w30_hi == 1));
    close sort13_pred_31(map(project, v31));
    cswap_step_drop(less, v26, 0, 1, v27);
    cswap_step_drop(less, v27, 2, 5, v28);
    cswap_step_drop(less, v28, 6, 9, v29);
    cswap_step_drop(less, v29, 7, 8, v30);
    cswap_step_drop(less, v30, 10, 11, v31);
}

fix sort13_inv_36(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool
) -> bool {
    (if p0 {
        (p1 && (p2 && (p3 && (p4 && (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))))))
    } else {
        (if p1 {
            (p2 && (p3 && (p4 && (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))))))
        } else {
            (if p2 {
                (if p3 {
                    (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))
                } else {
                    (p4 && (p5 && (p6 && (p8 && (p9 && (p10 && (p11 && (p12))))))))
                })
            } else {
                (if p3 {
                    (if p4 {
                        (if p5 {
                            (p6 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                        } else {
                            (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))
                        })
                    } else {
                        (if p5 {
                            (p6 && (if p7 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (p9 && (p10 && (p11 && (p12))))
                            }))
                        } else {
                            (p6 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                        })
                    })
                } else {
                    (if p4 {
                        (if p5 {
                            (p6 && (if p7 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (p9 && (p10 && (p11 && (p12))))
                            }))
                        } else {
                            (p6 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                        })
                    } else {
                        (if p5 {
                            (p6 && (if p7 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (p9 && (p10 && (p11 && (p12))))
                            }))
                        } else {
                            (if p6 {
                                (if p7 {
                                    (p8 && (p9 && (p10 && (p11 && (p12)))))
                                } else {
                                    (if p8 {
                                        (p9 && (p10 && (p11 && (p12))))
                                    } else {
                                        (p10 && (p11 && (p12)))
                                    })
                                })
                            } else {
                                (if p7 {
                                    (p8 && (p9 && (p10 && (p11 && (p12)))))
                                } else {
                                    (if p8 {
                                        (p10 && (p11 && (p12)))
                                    } else {
                                        (if p9 {
                                            (p10 && (p11 && (p12)))
                                        } else {
                                            (if p10 {
                                                (p11 && (p12))
                                            } else {
                                                (if p11 { (p12) } else { true })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        })
    })
}

lem sort13_stage_31_36(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool, q31_lo: bool, q31_hi: bool, q32_lo: bool, q32_hi: bool, q33_lo: bool,
    q33_hi: bool, q34_lo: bool, q34_hi: bool, q35_lo: bool, q35_hi: bool
)
    req sort13_inv_31(p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12) == true &&
        (q31_lo == (p1 && p3)) && (q31_hi == (p1 || p3)) && (q32_lo == (p2 && p4)) &&
        (q32_hi == (p2 || p4)) && (q33_lo == (p5 && p6)) && (q33_hi == (p5 || p6)) &&
        (q34_lo == (p9 && p10)) && (q34_hi == (p9 || p10)) && (q35_lo == (q31_lo && q32_lo)) &&
        (q35_hi == (q31_lo || q32_lo));
    ens sort13_inv_36(p0, q35_lo, q35_hi, q31_hi, q32_hi, q33_lo, q33_hi, p7, p8, q34_lo, q34_hi, p11, p12) == true;
{
    if (p0) {
    } else {
        if (p1) {
            if (p2) {
            } else {
            }
        } else {
            if (p2) {
                if (p3) {
                } else {
                }
            } else {
                if (p3) {
                } else {
                    if (p4) {
                    } else {
                        if (p5) {
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
                }
            }
        }
    }
}

pred sort13_pred_36(xs: list<i32>) = sort13_inv_36((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1), (nth(9, xs) == 1), (nth(10, xs) == 1), (nth(11, xs) == 1), (nth(12, xs) == 1)) == true;

lem sort13_lift_31_36<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v31: list<T>, v32: list<T>, v33: list<T>, v34: list<T>,
    v35: list<T>, v36: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v31) == true &&
        length(v31) == 13 && 0 < occurrence_count(pivot, domain) &*&
            sort13_pred_31(map((threshold_01)(less, pivot), v31)) &*& cswap_step(less, v31, 1, 3, v32) &*&
            cswap_step(less, v32, 2, 4, v33) &*& cswap_step(less, v33, 5, 6, v34) &*&
            cswap_step(less, v34, 9, 10, v35) &*& cswap_step(less, v35, 1, 2, v36);
    ens is_perm(domain, v36) == true && length(v36) == 13 &*& sort13_pred_36(map((threshold_01)(less, pivot), v36));
{
    let project = (threshold_01)(less, pivot);
    open sort13_pred_31(map(project, v31));
    let bits_in = map(project, v31);
    map_length(project, v31);
    unpack_i32_13(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    let b9 = nth(9, bits_in);
    let b10 = nth(10, bits_in);
    let b11 = nth(11, bits_in);
    let b12 = nth(12, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v31, 1, 3, v32);
    cswap_step_project_01(less, domain, v31, pivot, 1, 3, v32,
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12], b1, b3);
    open i32_cswap_out(b1, b3, ?w31_lo, ?w31_hi);
    assert map(project, v32) == [b0, w31_lo, b2, w31_hi, b4, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v32, 2, 4, v33);
    cswap_step_project_01(less, domain, v32, pivot, 2, 4, v33,
        [b0, w31_lo, b2, w31_hi, b4, b5, b6, b7, b8, b9, b10, b11, b12], b2, b4);
    open i32_cswap_out(b2, b4, ?w32_lo, ?w32_hi);
    assert map(project, v33) == [b0, w31_lo, w32_lo, w31_hi, w32_hi, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v33, 5, 6, v34);
    cswap_step_project_01(less, domain, v33, pivot, 5, 6, v34,
        [b0, w31_lo, w32_lo, w31_hi, w32_hi, b5, b6, b7, b8, b9, b10, b11, b12], b5, b6);
    open i32_cswap_out(b5, b6, ?w33_lo, ?w33_hi);
    assert map(project, v34) == [b0, w31_lo, w32_lo, w31_hi, w32_hi, w33_lo, w33_hi, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v34, 9, 10, v35);
    cswap_step_project_01(less, domain, v34, pivot, 9, 10, v35,
        [b0, w31_lo, w32_lo, w31_hi, w32_hi, w33_lo, w33_hi, b7, b8, b9, b10, b11, b12], b9, b10);
    open i32_cswap_out(b9, b10, ?w34_lo, ?w34_hi);
    assert map(project, v35) == [b0, w31_lo, w32_lo, w31_hi, w32_hi, w33_lo, w33_hi, b7, b8, w34_lo, w34_hi, b11, b12];
    cswap_step_perm(less, domain, v35, 1, 2, v36);
    cswap_step_project_01(less, domain, v35, pivot, 1, 2, v36,
        [b0, w31_lo, w32_lo, w31_hi, w32_hi, w33_lo, w33_hi, b7, b8, w34_lo, w34_hi, b11, b12], w31_lo,
        w32_lo);
    open i32_cswap_out(w31_lo, w32_lo, ?w35_lo, ?w35_hi);
    assert map(project, v36) == [b0, w35_lo, w35_hi, w31_hi, w32_hi, w33_lo, w33_hi, b7, b8, w34_lo, w34_hi, b11, b12];
    sort13_stage_31_36((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (b9 == 1), (b10 == 1), (b11 == 1), (b12 == 1), (w31_lo == 1), (w31_hi == 1), (w32_lo == 1),
        (w32_hi == 1), (w33_lo == 1), (w33_hi == 1), (w34_lo == 1), (w34_hi == 1), (w35_lo == 1),
        (w35_hi == 1));
    close sort13_pred_36(map(project, v36));
    cswap_step_drop(less, v31, 1, 3, v32);
    cswap_step_drop(less, v32, 2, 4, v33);
    cswap_step_drop(less, v33, 5, 6, v34);
    cswap_step_drop(less, v34, 9, 10, v35);
    cswap_step_drop(less, v35, 1, 2, v36);
}

fix sort13_inv_41(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool
) -> bool {
    (if p0 {
        (p1 && (p2 && (p3 && (p4 && (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))))))
    } else {
        (if p1 {
            (p2 && (p3 && (p4 && (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12)))))))))))
        } else {
            (if p2 {
                (p3 && (p4 && (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))))
            } else {
                (if p3 {
                    (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))
                } else {
                    (if p4 {
                        (p5 && (p6 && (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))))
                    } else {
                        (if p5 {
                            (if p6 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (p7 && (p8 && (p9 && (p10 && (p11 && (p12))))))
                            })
                        } else {
                            (if p6 {
                                (p8 && (p9 && (p10 && (p11 && (p12)))))
                            } else {
                                (if p7 {
                                    (p8 && (p9 && (p10 && (p11 && (p12)))))
                                } else {
                                    (if p8 {
                                        (p10 && (p11 && (p12)))
                                    } else {
                                        (if p9 {
                                            (p10 && (p11 && (p12)))
                                        } else {
                                            (if p10 {
                                                (p11 && (p12))
                                            } else {
                                                (if p11 { (p12) } else { true })
                                            })
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        })
    })
}

lem sort13_stage_36_41(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool, q36_lo: bool, q36_hi: bool, q37_lo: bool, q37_hi: bool, q38_lo: bool,
    q38_hi: bool, q39_lo: bool, q39_hi: bool, q40_lo: bool, q40_hi: bool
)
    req sort13_inv_36(p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12) == true &&
        (q36_lo == (p3 && p4)) && (q36_hi == (p3 || p4)) && (q37_lo == (p5 && p7)) &&
        (q37_hi == (p5 || p7)) && (q38_lo == (p6 && p8)) && (q38_hi == (p6 || p8)) &&
        (q39_lo == (p2 && q36_lo)) && (q39_hi == (p2 || q36_lo)) && (q40_lo == (q36_hi && q37_lo)) &&
        (q40_hi == (q36_hi || q37_lo));
    ens sort13_inv_41(p0, p1, q39_lo, q39_hi, q40_lo, q40_hi, q38_lo, q37_hi, q38_hi, p9, p10, p11, p12) == true;
{
    if (p0) {
    } else {
        if (p1) {
        } else {
            if (p2) {
            } else {
                if (p3) {
                } else {
                    if (p4) {
                    } else {
                        if (p5) {
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
                }
            }
        }
    }
}

pred sort13_pred_41(xs: list<i32>) = sort13_inv_41((nth(0, xs) == 1), (nth(1, xs) == 1), (nth(2, xs) == 1),
    (nth(3, xs) == 1), (nth(4, xs) == 1), (nth(5, xs) == 1), (nth(6, xs) == 1), (nth(7, xs) == 1),
    (nth(8, xs) == 1), (nth(9, xs) == 1), (nth(10, xs) == 1), (nth(11, xs) == 1), (nth(12, xs) == 1)) == true;

lem sort13_lift_36_41<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v36: list<T>, v37: list<T>, v38: list<T>, v39: list<T>,
    v40: list<T>, v41: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v36) == true &&
        length(v36) == 13 && 0 < occurrence_count(pivot, domain) &*&
            sort13_pred_36(map((threshold_01)(less, pivot), v36)) &*& cswap_step(less, v36, 3, 4, v37) &*&
            cswap_step(less, v37, 5, 7, v38) &*& cswap_step(less, v38, 6, 8, v39) &*&
            cswap_step(less, v39, 2, 3, v40) &*& cswap_step(less, v40, 4, 5, v41);
    ens is_perm(domain, v41) == true && length(v41) == 13 &*& sort13_pred_41(map((threshold_01)(less, pivot), v41));
{
    let project = (threshold_01)(less, pivot);
    open sort13_pred_36(map(project, v36));
    let bits_in = map(project, v36);
    map_length(project, v36);
    unpack_i32_13(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    let b9 = nth(9, bits_in);
    let b10 = nth(10, bits_in);
    let b11 = nth(11, bits_in);
    let b12 = nth(12, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v36, 3, 4, v37);
    cswap_step_project_01(less, domain, v36, pivot, 3, 4, v37,
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12], b3, b4);
    open i32_cswap_out(b3, b4, ?w36_lo, ?w36_hi);
    assert map(project, v37) == [b0, b1, b2, w36_lo, w36_hi, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v37, 5, 7, v38);
    cswap_step_project_01(less, domain, v37, pivot, 5, 7, v38,
        [b0, b1, b2, w36_lo, w36_hi, b5, b6, b7, b8, b9, b10, b11, b12], b5, b7);
    open i32_cswap_out(b5, b7, ?w37_lo, ?w37_hi);
    assert map(project, v38) == [b0, b1, b2, w36_lo, w36_hi, w37_lo, b6, w37_hi, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v38, 6, 8, v39);
    cswap_step_project_01(less, domain, v38, pivot, 6, 8, v39,
        [b0, b1, b2, w36_lo, w36_hi, w37_lo, b6, w37_hi, b8, b9, b10, b11, b12], b6, b8);
    open i32_cswap_out(b6, b8, ?w38_lo, ?w38_hi);
    assert map(project, v39) == [b0, b1, b2, w36_lo, w36_hi, w37_lo, w38_lo, w37_hi, w38_hi, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v39, 2, 3, v40);
    cswap_step_project_01(less, domain, v39, pivot, 2, 3, v40,
        [b0, b1, b2, w36_lo, w36_hi, w37_lo, w38_lo, w37_hi, w38_hi, b9, b10, b11, b12], b2, w36_lo);
    open i32_cswap_out(b2, w36_lo, ?w39_lo, ?w39_hi);
    assert map(project, v40) == [b0, b1, w39_lo, w39_hi, w36_hi, w37_lo, w38_lo, w37_hi, w38_hi, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v40, 4, 5, v41);
    cswap_step_project_01(less, domain, v40, pivot, 4, 5, v41,
        [b0, b1, w39_lo, w39_hi, w36_hi, w37_lo, w38_lo, w37_hi, w38_hi, b9, b10, b11, b12], w36_hi, w37_lo);
    open i32_cswap_out(w36_hi, w37_lo, ?w40_lo, ?w40_hi);
    assert map(project, v41) == [b0, b1, w39_lo, w39_hi, w40_lo, w40_hi, w38_lo, w37_hi, w38_hi, b9, b10, b11, b12];
    sort13_stage_36_41((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (b9 == 1), (b10 == 1), (b11 == 1), (b12 == 1), (w36_lo == 1), (w36_hi == 1), (w37_lo == 1),
        (w37_hi == 1), (w38_lo == 1), (w38_hi == 1), (w39_lo == 1), (w39_hi == 1), (w40_lo == 1),
        (w40_hi == 1));
    close sort13_pred_41(map(project, v41));
    cswap_step_drop(less, v36, 3, 4, v37);
    cswap_step_drop(less, v37, 5, 7, v38);
    cswap_step_drop(less, v38, 6, 8, v39);
    cswap_step_drop(less, v39, 2, 3, v40);
    cswap_step_drop(less, v40, 4, 5, v41);
}

fix sort13_inv_45(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool
) -> bool {
    (!p0 || p1) && (!p1 || p2) && (!p2 || p3) && (!p3 || p4) && (!p4 || p5) && (!p5 || p6) && (!p6 || p7) &&
        (!p7 || p8) && (!p8 || p9) && (!p9 || p10) && (!p10 || p11) && (!p11 || p12)
}

lem sort13_stage_41_45(
    p0: bool, p1: bool, p2: bool, p3: bool, p4: bool, p5: bool, p6: bool, p7: bool, p8: bool, p9: bool,
    p10: bool, p11: bool, p12: bool, q41_lo: bool, q41_hi: bool, q42_lo: bool, q42_hi: bool, q43_lo: bool,
    q43_hi: bool, q44_lo: bool, q44_hi: bool
)
    req sort13_inv_41(p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12) == true &&
        (q41_lo == (p6 && p7)) && (q41_hi == (p6 || p7)) && (q42_lo == (p8 && p9)) &&
        (q42_hi == (p8 || p9)) && (q43_lo == (p3 && p4)) && (q43_hi == (p3 || p4)) &&
        (q44_lo == (p5 && q41_lo)) && (q44_hi == (p5 || q41_lo));
    ens sort13_inv_45(p0, p1, p2, q43_lo, q43_hi, q44_lo, q44_hi, q41_hi, q42_lo, q42_hi, p10, p11, p12) == true;
{
    if (p0) {
    } else {
        if (p1) {
        } else {
            if (p2) {
            } else {
                if (p3) {
                } else {
                    if (p4) {
                    } else {
                        if (p5) {
                        } else {
                            if (p6) {
                            } else {
                            }
                        }
                    }
                }
            }
        }
    }
}

lem sort13_lift_41_45<T>(
    less: fix(T, T, bool), domain: list<T>, pivot: T, v41: list<T>, v42: list<T>, v43: list<T>, v44: list<T>,
    v45: list<T>
)
    req is_swo_on_list(less, domain) == true && is_perm(domain, v41) == true &&
        length(v41) == 13 && 0 < occurrence_count(pivot, domain) &*&
            sort13_pred_41(map((threshold_01)(less, pivot), v41)) &*& cswap_step(less, v41, 6, 7, v42) &*&
            cswap_step(less, v42, 8, 9, v43) &*& cswap_step(less, v43, 3, 4, v44) &*&
            cswap_step(less, v44, 5, 6, v45);
    ens is_perm(domain, v45) == true && length(v45) == 13 &*&
        is_sorted(int_less, map((threshold_01)(less, pivot), v45)) == true;
{
    let project = (threshold_01)(less, pivot);
    open sort13_pred_41(map(project, v41));
    let bits_in = map(project, v41);
    map_length(project, v41);
    unpack_i32_13(bits_in);
    let b0 = nth(0, bits_in);
    let b1 = nth(1, bits_in);
    let b2 = nth(2, bits_in);
    let b3 = nth(3, bits_in);
    let b4 = nth(4, bits_in);
    let b5 = nth(5, bits_in);
    let b6 = nth(6, bits_in);
    let b7 = nth(7, bits_in);
    let b8 = nth(8, bits_in);
    let b9 = nth(9, bits_in);
    let b10 = nth(10, bits_in);
    let b11 = nth(11, bits_in);
    let b12 = nth(12, bits_in);
    assert bits_in == [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v41, 6, 7, v42);
    cswap_step_project_01(less, domain, v41, pivot, 6, 7, v42,
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12], b6, b7);
    open i32_cswap_out(b6, b7, ?w41_lo, ?w41_hi);
    assert map(project, v42) == [b0, b1, b2, b3, b4, b5, w41_lo, w41_hi, b8, b9, b10, b11, b12];
    cswap_step_perm(less, domain, v42, 8, 9, v43);
    cswap_step_project_01(less, domain, v42, pivot, 8, 9, v43,
        [b0, b1, b2, b3, b4, b5, w41_lo, w41_hi, b8, b9, b10, b11, b12], b8, b9);
    open i32_cswap_out(b8, b9, ?w42_lo, ?w42_hi);
    assert map(project, v43) == [b0, b1, b2, b3, b4, b5, w41_lo, w41_hi, w42_lo, w42_hi, b10, b11, b12];
    cswap_step_perm(less, domain, v43, 3, 4, v44);
    cswap_step_project_01(less, domain, v43, pivot, 3, 4, v44,
        [b0, b1, b2, b3, b4, b5, w41_lo, w41_hi, w42_lo, w42_hi, b10, b11, b12], b3, b4);
    open i32_cswap_out(b3, b4, ?w43_lo, ?w43_hi);
    assert map(project, v44) == [b0, b1, b2, w43_lo, w43_hi, b5, w41_lo, w41_hi, w42_lo, w42_hi, b10, b11, b12];
    cswap_step_perm(less, domain, v44, 5, 6, v45);
    cswap_step_project_01(less, domain, v44, pivot, 5, 6, v45,
        [b0, b1, b2, w43_lo, w43_hi, b5, w41_lo, w41_hi, w42_lo, w42_hi, b10, b11, b12], b5, w41_lo);
    open i32_cswap_out(b5, w41_lo, ?w44_lo, ?w44_hi);
    assert map(project, v45) == [b0, b1, b2, w43_lo, w43_hi, w44_lo, w44_hi, w41_hi, w42_lo, w42_hi, b10, b11, b12];
    sort13_stage_41_45((b0 == 1), (b1 == 1), (b2 == 1), (b3 == 1), (b4 == 1), (b5 == 1), (b6 == 1), (b7 == 1),
        (b8 == 1), (b9 == 1), (b10 == 1), (b11 == 1), (b12 == 1), (w41_lo == 1), (w41_hi == 1), (w42_lo == 1),
        (w42_hi == 1), (w43_lo == 1), (w43_hi == 1), (w44_lo == 1), (w44_hi == 1));
    map_length(project, v45);
    threshold_01_at(less, pivot, v45, 0);
    threshold_01_at(less, pivot, v45, 1);
    threshold_01_at(less, pivot, v45, 2);
    threshold_01_at(less, pivot, v45, 3);
    threshold_01_at(less, pivot, v45, 4);
    threshold_01_at(less, pivot, v45, 5);
    threshold_01_at(less, pivot, v45, 6);
    threshold_01_at(less, pivot, v45, 7);
    threshold_01_at(less, pivot, v45, 8);
    threshold_01_at(less, pivot, v45, 9);
    threshold_01_at(less, pivot, v45, 10);
    threshold_01_at(less, pivot, v45, 11);
    threshold_01_at(less, pivot, v45, 12);
    sorted_i32_spine_13(b0, b1, b2, w43_lo, w43_hi, w44_lo, w44_hi, w41_hi, w42_lo, w42_hi, b10, b11, b12);
    cswap_step_drop(less, v41, 6, 7, v42);
    cswap_step_drop(less, v42, 8, 9, v43);
    cswap_step_drop(less, v43, 3, 4, v44);
    cswap_step_drop(less, v44, 5, 6, v45);
}

lem sort13_network_sorts<T>(
    less: fix(T, T, bool), v0: list<T>, v1: list<T>, v2: list<T>, v3: list<T>, v4: list<T>, v5: list<T>,
    v6: list<T>, v7: list<T>, v8: list<T>, v9: list<T>, v10: list<T>, v11: list<T>, v12: list<T>,
    v13: list<T>, v14: list<T>, v15: list<T>, v16: list<T>, v17: list<T>, v18: list<T>, v19: list<T>,
    v20: list<T>, v21: list<T>, v22: list<T>, v23: list<T>, v24: list<T>, v25: list<T>, v26: list<T>,
    v27: list<T>, v28: list<T>, v29: list<T>, v30: list<T>, v31: list<T>, v32: list<T>, v33: list<T>,
    v34: list<T>, v35: list<T>, v36: list<T>, v37: list<T>, v38: list<T>, v39: list<T>, v40: list<T>,
    v41: list<T>, v42: list<T>, v43: list<T>, v44: list<T>, v45: list<T>
)
    req is_swo_on_list(less, v0) == true && length(v0) == 13 &*& cswap_step(less, v0, 0, 12, v1) &*&
        cswap_step(less, v1, 1, 10, v2) &*& cswap_step(less, v2, 2, 9, v3) &*&
        cswap_step(less, v3, 3, 7, v4) &*& cswap_step(less, v4, 5, 11, v5) &*&
        cswap_step(less, v5, 6, 8, v6) &*& cswap_step(less, v6, 1, 6, v7) &*&
        cswap_step(less, v7, 2, 3, v8) &*& cswap_step(less, v8, 4, 11, v9) &*&
        cswap_step(less, v9, 7, 9, v10) &*& cswap_step(less, v10, 8, 10, v11) &*&
        cswap_step(less, v11, 0, 4, v12) &*& cswap_step(less, v12, 1, 2, v13) &*&
        cswap_step(less, v13, 3, 6, v14) &*& cswap_step(less, v14, 7, 8, v15) &*&
        cswap_step(less, v15, 9, 10, v16) &*& cswap_step(less, v16, 11, 12, v17) &*&
        cswap_step(less, v17, 4, 6, v18) &*& cswap_step(less, v18, 5, 9, v19) &*&
        cswap_step(less, v19, 8, 11, v20) &*& cswap_step(less, v20, 10, 12, v21) &*&
        cswap_step(less, v21, 0, 5, v22) &*& cswap_step(less, v22, 3, 8, v23) &*&
        cswap_step(less, v23, 4, 7, v24) &*& cswap_step(less, v24, 6, 11, v25) &*&
        cswap_step(less, v25, 9, 10, v26) &*& cswap_step(less, v26, 0, 1, v27) &*&
        cswap_step(less, v27, 2, 5, v28) &*& cswap_step(less, v28, 6, 9, v29) &*&
        cswap_step(less, v29, 7, 8, v30) &*& cswap_step(less, v30, 10, 11, v31) &*&
        cswap_step(less, v31, 1, 3, v32) &*& cswap_step(less, v32, 2, 4, v33) &*&
        cswap_step(less, v33, 5, 6, v34) &*& cswap_step(less, v34, 9, 10, v35) &*&
        cswap_step(less, v35, 1, 2, v36) &*& cswap_step(less, v36, 3, 4, v37) &*&
        cswap_step(less, v37, 5, 7, v38) &*& cswap_step(less, v38, 6, 8, v39) &*&
        cswap_step(less, v39, 2, 3, v40) &*& cswap_step(less, v40, 4, 5, v41) &*&
        cswap_step(less, v41, 6, 7, v42) &*& cswap_step(less, v42, 8, 9, v43) &*&
        cswap_step(less, v43, 3, 4, v44) &*& cswap_step(less, v44, 5, 6, v45);
    ens is_perm(v0, v45) == true && is_sorted(less, v45) == true;
{
    perm_refl(v0);
    cswap_step_perm(less, v0, v0, 0, 12, v1);
    cswap_step_perm(less, v0, v1, 1, 10, v2);
    cswap_step_perm(less, v0, v2, 2, 9, v3);
    cswap_step_perm(less, v0, v3, 3, 7, v4);
    cswap_step_perm(less, v0, v4, 5, 11, v5);
    cswap_step_perm(less, v0, v5, 6, 8, v6);
    cswap_step_perm(less, v0, v6, 1, 6, v7);
    cswap_step_perm(less, v0, v7, 2, 3, v8);
    cswap_step_perm(less, v0, v8, 4, 11, v9);
    cswap_step_perm(less, v0, v9, 7, 9, v10);
    cswap_step_perm(less, v0, v10, 8, 10, v11);
    cswap_step_perm(less, v0, v11, 0, 4, v12);
    cswap_step_perm(less, v0, v12, 1, 2, v13);
    cswap_step_perm(less, v0, v13, 3, 6, v14);
    cswap_step_perm(less, v0, v14, 7, 8, v15);
    cswap_step_perm(less, v0, v15, 9, 10, v16);
    cswap_step_perm(less, v0, v16, 11, 12, v17);
    cswap_step_perm(less, v0, v17, 4, 6, v18);
    cswap_step_perm(less, v0, v18, 5, 9, v19);
    cswap_step_perm(less, v0, v19, 8, 11, v20);
    cswap_step_perm(less, v0, v20, 10, 12, v21);
    cswap_step_perm(less, v0, v21, 0, 5, v22);
    cswap_step_perm(less, v0, v22, 3, 8, v23);
    cswap_step_perm(less, v0, v23, 4, 7, v24);
    cswap_step_perm(less, v0, v24, 6, 11, v25);
    cswap_step_perm(less, v0, v25, 9, 10, v26);
    cswap_step_perm(less, v0, v26, 0, 1, v27);
    cswap_step_perm(less, v0, v27, 2, 5, v28);
    cswap_step_perm(less, v0, v28, 6, 9, v29);
    cswap_step_perm(less, v0, v29, 7, 8, v30);
    cswap_step_perm(less, v0, v30, 10, 11, v31);
    cswap_step_perm(less, v0, v31, 1, 3, v32);
    cswap_step_perm(less, v0, v32, 2, 4, v33);
    cswap_step_perm(less, v0, v33, 5, 6, v34);
    cswap_step_perm(less, v0, v34, 9, 10, v35);
    cswap_step_perm(less, v0, v35, 1, 2, v36);
    cswap_step_perm(less, v0, v36, 3, 4, v37);
    cswap_step_perm(less, v0, v37, 5, 7, v38);
    cswap_step_perm(less, v0, v38, 6, 8, v39);
    cswap_step_perm(less, v0, v39, 2, 3, v40);
    cswap_step_perm(less, v0, v40, 4, 5, v41);
    cswap_step_perm(less, v0, v41, 6, 7, v42);
    cswap_step_perm(less, v0, v42, 8, 9, v43);
    cswap_step_perm(less, v0, v43, 3, 4, v44);
    cswap_step_perm(less, v0, v44, 5, 6, v45);
    if (!is_sorted(less, v45)) {
        let bad = unsorted_witness(less, v45);
        match bad {
            inversion(i, j) => {
                let pivot = nth(i, v45);
                count_at(v45, i);
                perm_count(v0, v45, pivot);
                swo_on_values(less, v0, pivot, pivot, pivot);
                perm_refl(v0);
                sort13_lift_0_5(less, v0, pivot, v0, v1, v2, v3, v4, v5);
                sort13_lift_5_11(less, v0, pivot, v5, v6, v7, v8, v9, v10, v11);
                sort13_lift_11_16(less, v0, pivot, v11, v12, v13, v14, v15, v16);
                sort13_lift_16_21(less, v0, pivot, v16, v17, v18, v19, v20, v21);
                sort13_lift_21_26(less, v0, pivot, v21, v22, v23, v24, v25, v26);
                sort13_lift_26_31(less, v0, pivot, v26, v27, v28, v29, v30, v31);
                sort13_lift_31_36(less, v0, pivot, v31, v32, v33, v34, v35, v36);
                sort13_lift_36_41(less, v0, pivot, v36, v37, v38, v39, v40, v41);
                sort13_lift_41_45(less, v0, pivot, v41, v42, v43, v44, v45);
                let project = (threshold_01)(less, pivot);
                let bits_out = map(project, v45);
                map_length(project, v45);
                map_at(project, v45, i);
                map_at(project, v45, j);
                threshold_01_eval(less, pivot, nth(i, v45));
                threshold_01_eval(less, pivot, nth(j, v45));
                sorted_at(int_less, bits_out, i, j);
                assert false;
            }
        }
    } else {
        cswap_step_drop(less, v0, 0, 12, v1);
        cswap_step_drop(less, v1, 1, 10, v2);
        cswap_step_drop(less, v2, 2, 9, v3);
        cswap_step_drop(less, v3, 3, 7, v4);
        cswap_step_drop(less, v4, 5, 11, v5);
        cswap_step_drop(less, v5, 6, 8, v6);
        cswap_step_drop(less, v6, 1, 6, v7);
        cswap_step_drop(less, v7, 2, 3, v8);
        cswap_step_drop(less, v8, 4, 11, v9);
        cswap_step_drop(less, v9, 7, 9, v10);
        cswap_step_drop(less, v10, 8, 10, v11);
        cswap_step_drop(less, v11, 0, 4, v12);
        cswap_step_drop(less, v12, 1, 2, v13);
        cswap_step_drop(less, v13, 3, 6, v14);
        cswap_step_drop(less, v14, 7, 8, v15);
        cswap_step_drop(less, v15, 9, 10, v16);
        cswap_step_drop(less, v16, 11, 12, v17);
        cswap_step_drop(less, v17, 4, 6, v18);
        cswap_step_drop(less, v18, 5, 9, v19);
        cswap_step_drop(less, v19, 8, 11, v20);
        cswap_step_drop(less, v20, 10, 12, v21);
        cswap_step_drop(less, v21, 0, 5, v22);
        cswap_step_drop(less, v22, 3, 8, v23);
        cswap_step_drop(less, v23, 4, 7, v24);
        cswap_step_drop(less, v24, 6, 11, v25);
        cswap_step_drop(less, v25, 9, 10, v26);
        cswap_step_drop(less, v26, 0, 1, v27);
        cswap_step_drop(less, v27, 2, 5, v28);
        cswap_step_drop(less, v28, 6, 9, v29);
        cswap_step_drop(less, v29, 7, 8, v30);
        cswap_step_drop(less, v30, 10, 11, v31);
        cswap_step_drop(less, v31, 1, 3, v32);
        cswap_step_drop(less, v32, 2, 4, v33);
        cswap_step_drop(less, v33, 5, 6, v34);
        cswap_step_drop(less, v34, 9, 10, v35);
        cswap_step_drop(less, v35, 1, 2, v36);
        cswap_step_drop(less, v36, 3, 4, v37);
        cswap_step_drop(less, v37, 5, 7, v38);
        cswap_step_drop(less, v38, 6, 8, v39);
        cswap_step_drop(less, v39, 2, 3, v40);
        cswap_step_drop(less, v40, 4, 5, v41);
        cswap_step_drop(less, v41, 6, 7, v42);
        cswap_step_drop(less, v42, 8, 9, v43);
        cswap_step_drop(less, v43, 3, 4, v44);
        cswap_step_drop(less, v44, 5, 6, v45);
    }
}

@*/

/*@

fix in_sort_domain<T>(domain: list<T>, value: T) -> bool {
    0 < occurrence_count(value, domain)
}

lem perm_append_flip_on<T>(support: list<T>, left: list<T>, right: list<T>)
    req true;
    ens same_counts_on(support, append(left, right), append(right, left)) == true;
{
    match support {
        nil => {}
        cons(value, rest) => {
            count_append(value, left, right);
            count_append(value, right, left);
            perm_append_flip_on(rest, left, right);
        }
    }
}

lem perm_append_flip<T>(left: list<T>, right: list<T>)
    req true;
    ens is_perm(append(left, right), append(right, left)) == true;
{
    perm_append_flip_on(append(left, right), left, right);
    perm_append_flip_on(append(right, left), left, right);
}

lem perm_move_tail<T>(prefix: list<T>, middle: list<T>, value: T)
    req true;
    ens is_perm(append(append(prefix, middle), [value]), append(prefix, cons(value, middle))) == true;
{
    perm_refl(prefix);
    perm_append_flip(middle, [value]);
    perm_append(prefix, append(middle, [value]), prefix, cons(value, middle));
    append_assoc(prefix, middle, [value]);
}

lem sorted_lower_bound_trans<T>(less: fix(T, T, bool), domain: list<T>, a: T, b: T, values: list<T>)
    req is_swo_on_list(less, domain) == true && in_sort_domain(domain, a) &&
        in_sort_domain(domain, b) && forall(values, (in_sort_domain)(domain)) &&
        not_before(less, a, b) && forall(values, (not_before)(less, b));
    ens forall(values, (not_before)(less, a)) == true;
{
    match values {
        nil => {}
        cons(value, rest) => {
            swo_weak_trans(less, domain, a, b, value);
            sorted_lower_bound_trans(less, domain, a, b, rest);
        }
    }
}

lem sorted_cons_from_head<T>(less: fix(T, T, bool), domain: list<T>, value: T, rest: list<T>)
    req is_swo_on_list(less, domain) == true && in_sort_domain(domain, value) &&
        forall(rest, (in_sort_domain)(domain)) && is_sorted(less, rest) &&
        (rest == nil || not_before(less, value, head(rest)));
    ens is_sorted(less, cons(value, rest)) == true;
{
    match rest {
        nil => {}
        cons(first, tail) => {
            sorted_lower_bound_trans(less, domain, value, first, tail);
        }
    }
}

lem forall_sorted_take<T>(values: list<T>, condition: fix(T, bool), n: i32)
    req forall(values, condition) == true && 0 <= n && n <= length(values);
    ens forall(take(n, values), condition) == true;
{
    match values {
        nil => {}
        cons(first, rest) => {
            if n != 0 {
                forall_sorted_take(rest, condition, n - 1);
            }
        }
    }
}

lem sorted_take<T>(less: fix(T, T, bool), values: list<T>, n: i32)
    req is_sorted(less, values) == true && 0 <= n && n <= length(values);
    ens is_sorted(less, take(n, values)) == true;
{
    match values {
        nil => {}
        cons(first, rest) => {
            if n != 0 {
                forall_sorted_take(rest, (not_before)(less, first), n - 1);
                sorted_take(less, rest, n - 1);
            }
        }
    }
}

lem sorted_drop<T>(less: fix(T, T, bool), values: list<T>, n: i32)
    req is_sorted(less, values) == true && 0 <= n && n <= length(values);
    ens is_sorted(less, drop(n, values)) == true;
{
    match values {
        nil => {}
        cons(first, rest) => {
            if n != 0 {
                sorted_drop(less, rest, n - 1);
            }
        }
    }
}

fix precedes_list<T>(less: fix(T, T, bool), right: list<T>, value: T) -> bool {
    forall(right, (not_before)(less, value))
}

lem sorted_append<T>(less: fix(T, T, bool), left: list<T>, right: list<T>)
    req is_sorted(less, left) == true && is_sorted(less, right) &&
        forall(left, (precedes_list)(less, right));
    ens is_sorted(less, append(left, right)) == true;
{
    match left {
        nil => {}
        cons(value, rest) => {
            forall_append(rest, right, (not_before)(less, value));
            sorted_append(less, rest, right);
        }
    }
}

fix ordered_lo<T>(less: fix(T, T, bool), a: T, b: T) -> T {
    if less(b, a) { b } else { a }
}

fix ordered_hi<T>(less: fix(T, T, bool), a: T, b: T) -> T {
    if less(b, a) { a } else { b }
}

lem ordered_pair<T>(less: fix(T, T, bool), domain: list<T>, a: T, b: T)
    req is_swo_on_list(less, domain) == true && in_sort_domain(domain, a) && in_sort_domain(domain, b);
    ens !less(ordered_hi(less, a, b), ordered_lo(less, a, b)) &&
        is_perm([a, b], [ordered_lo(less, a, b), ordered_hi(less, a, b)]) == true;
{
    if less(b, a) {
        swo_on_values(less, domain, a, b, a);
        perm_swap([a, b], 0, 1);
    } else {
        perm_refl([a, b]);
    }
}

fix sort4_middle_left<T>(less: fix(T, T, bool), a: T, b: T, c: T, d: T) -> T {
    if less(c, a) { a } else if less(d, b) { c } else { b }
}

fix sort4_middle_right<T>(less: fix(T, T, bool), a: T, b: T, c: T, d: T) -> T {
    if less(d, b) { d } else if less(c, a) { b } else { c }
}

lem sort4_merge_pairs<T>(
    less: fix(T, T, bool), domain: list<T>, a: T, b: T, c: T, d: T,
    min: T, middle_left: T, middle_right: T, max: T)
    req is_swo_on_list(less, domain) == true && in_sort_domain(domain, a) &&
        in_sort_domain(domain, b) && in_sort_domain(domain, c) && in_sort_domain(domain, d) &&
        !less(b, a) && !less(d, c) &&
        min == ordered_lo(less, a, c) && max == ordered_hi(less, b, d) &&
        middle_left == sort4_middle_left(less, a, b, c, d) &&
        middle_right == sort4_middle_right(less, a, b, c, d);
    ens is_sorted(less, [
            min, ordered_lo(less, middle_left, middle_right), ordered_hi(less, middle_left, middle_right), max
        ]) == true;
{
    ordered_pair(less, domain, a, c);
    ordered_pair(less, domain, b, d);
    swo_on_values(less, domain, min, min, min);
    swo_on_values(less, domain, max, max, max);
    assert !less(a, min) && !less(c, min) && !less(max, b) && !less(max, d);
    swo_weak_trans(less, domain, min, a, b);
    swo_weak_trans(less, domain, min, c, d);
    swo_weak_trans(less, domain, a, b, max);
    swo_weak_trans(less, domain, c, d, max);

    ordered_pair(less, domain, middle_left, middle_right);
}

lem sort4_output_order<T>(less: fix(T, T, bool), domain: list<T>, x0: T, x1: T, x2: T, x3: T,
    a: T, b: T, c: T, d: T, lower: T, upper: T)
    req in_sort_domain(domain, x0) && in_sort_domain(domain, x1) &&
        in_sort_domain(domain, x2) && in_sort_domain(domain, x3) &&
        a == ordered_lo(less, x0, x1) && b == ordered_hi(less, x0, x1) &&
        c == ordered_lo(less, x2, x3) && d == ordered_hi(less, x2, x3) &&
        lower == sort4_middle_left(less, a, b, c, d) &&
        upper == sort4_middle_right(less, a, b, c, d);
    ens !is_swo_on_list(less, domain) ||
        is_sorted(less, [ordered_lo(less, a, c), ordered_lo(less, lower, upper),
            ordered_hi(less, lower, upper), ordered_hi(less, b, d)]);
{
    if is_swo_on_list(less, domain) {
        ordered_pair(less, domain, x0, x1);
        ordered_pair(less, domain, x2, x3);
        sort4_merge_pairs(less, domain, a, b, c, d, ordered_lo(less, a, c), lower, upper, ordered_hi(less, b, d));
    }
}

lem drop_at_cell<T>(values: list<T>, index: i32)
    req 0 <= index && index < length(values);
    ens drop(index, values) == cons(nth(index, values), drop(index + 1, values));
{
    match values {
        nil => {}
        cons(value, rest) => {
            if index != 0 { drop_at_cell(rest, index - 1); }
        }
    }
}

lem array_split_cell<T>(base: *T, index: usize)
    req [?q]base[..?n] |-> ?values &*& 0 <= index && index < n;
    ens [q]base[..index] |-> take(index, values) &*&
        [q](*(base + index) |-> nth(index, values)) &*&
        [q](base + index + 1)[..n - index - 1] |-> drop(index + 1, values);
{
    array_inv::<T>();
    array_split(base, index);
    drop_at_cell(values, index);
    open [q]array(base + index, n - index, _);
}

lem array_join_cell<T>(base: *T, index: usize, values: list<T>)
    req [?q]base[..index] |-> take(index, values) &*&
        [q](*(base + index) |-> nth(index, values)) &*&
        [q](base + index + 1)[..length(values) - index - 1] |-> drop(index + 1, values) &*&
        0 <= index && index < length(values) &*& pointer_within_limits(base + index) == true;
    ens [q]base[..length(values)] |-> values;
{
    drop_at_cell(values, index);
    close [q]array(base + index, length(values) - index, _);
    array_join(base);
}

pred two_cell_frame<T>(base: *T, values: list<T>, i: usize, j: usize, q: real) =
    if i < j {
        [q]base[..i] |-> take(i, values) &*&
        [q](base + i + 1)[..j - i - 1] |-> take(j - i - 1, drop(i + 1, values)) &*&
        [q](base + j + 1)[..length(values) - j - 1] |-> drop(j + 1, values)
    } else {
        [q]base[..j] |-> take(j, values) &*&
        [q](base + j + 1)[..i - j - 1] |-> take(i - j - 1, drop(j + 1, values)) &*&
        [q](base + i + 1)[..length(values) - i - 1] |-> drop(i + 1, values)
    };

lem drop_twice<T>(values: list<T>, first: i32, count: i32)
    req 0 <= first && 0 <= count && first + count <= length(values);
    ens drop(count, drop(first, values)) == drop(first + count, values);
{
    match values {
        nil => {}
        cons(value, rest) => {
            if first != 0 { drop_twice(rest, first - 1, count); }
        }
    }
}

lem array_split_two_cells<T>(base: *T, i: usize, j: usize)
    req [?q]base[..?n] |-> ?values &*& 0 <= i && i < n && 0 <= j && j < n && i != j;
    ens two_cell_frame(base, values, i, j, q) &*&
        [q](*(base + i) |-> nth(i, values)) &*& [q](*(base + j) |-> nth(j, values));
{
    array_inv::<T>();
    if i < j {
        array_split_cell(base, i);
        array_split_cell(base + i + 1, j - i - 1);
        nth_drop(j - i - 1, i + 1, values);
        drop_twice(values, i + 1, j - i);
    } else {
        array_split_cell(base, j);
        array_split_cell(base + j + 1, i - j - 1);
        nth_drop(i - j - 1, j + 1, values);
        drop_twice(values, j + 1, i - j);
    }
    close two_cell_frame(base, values, i, j, q);
}

lem array_join_two_cells<T>(base: *T, values: list<T>, i: usize, j: usize)
    req two_cell_frame(base, values, i, j, ?q) &*&
        0 <= i && i < length(values) && 0 <= j && j < length(values) && i != j &*&
        [q](*(base + i) |-> nth(i, values)) &*& [q](*(base + j) |-> nth(j, values));
    ens [q]base[..length(values)] |-> values;
{
    open two_cell_frame(base, values, i, j, q);
    points_to_limits(base + i);
    points_to_limits(base + j);
    if i < j {
        nth_drop(j - i - 1, i + 1, values);
        drop_twice(values, i + 1, j - i);
        array_join_cell(base + i + 1, j - i - 1, drop(i + 1, values));
        array_join_cell(base, i, values);
    } else {
        nth_drop(i - j - 1, j + 1, values);
        drop_twice(values, j + 1, i - j);
        array_join_cell(base + j + 1, i - j - 1, drop(j + 1, values));
        array_join_cell(base, j, values);
    }
}

lem replace_at_split<T>(values: list<T>, index: i32, value: T)
    req 0 <= index && index < length(values);
    ens replace_at(index, value, values) == append(take(index, values), cons(value, drop(index + 1, values)));
{
    match values {
        nil => {}
        cons(first, rest) => {
            if index != 0 { replace_at_split(rest, index - 1, value); }
        }
    }
}

lem replace_at_append_right<T>(prefix: list<T>, suffix: list<T>, index: i32, value: T)
    req length(prefix) <= index && index < length(prefix) + length(suffix);
    ens replace_at(index, value, append(prefix, suffix)) ==
        append(prefix, replace_at(index - length(prefix), value, suffix));
{
    match prefix {
        nil => {}
        cons(first, rest) => { replace_at_append_right(rest, suffix, index - 1, value); }
    }
}

lem array_join_replaced_cells<T>(base: *T, values: list<T>, i: usize, j: usize, left: T, right: T)
    req two_cell_frame(base, values, i, j, 1) &*& 0 <= i && i < j && j < length(values) &*&
        *(base + i) |-> left &*& *(base + j) |-> right;
    ens base[..length(values)] |-> ?output &*&
        output == replace_at(j, right, replace_at(i, left, values)) &*&
        output == append(take(i, values), cons(left, append(take(j - i - 1, drop(i + 1, values)),
            cons(right, drop(j + 1, values)))));
{
    open two_cell_frame(base, values, i, j, 1);
    points_to_limits(base + i);
    points_to_limits(base + j);
    let n = length(values);
    let prefix = take(i, values);
    let between = take(j - i - 1, drop(i + 1, values));
    let suffix = drop(j + 1, values);
    close array(base + j, n - j, cons(right, suffix));
    array_join(base + i + 1);
    close array(base + i, n - i, cons(left, append(between, cons(right, suffix))));
    array_join(base);

    replace_at_split(values, i, left);
    replace_at_append_right(prefix, cons(left, drop(i + 1, values)), j, right);
    replace_at_split(drop(i + 1, values), j - i - 1, right);
    drop_twice(values, i + 1, j - i);
}

@*/

/*@

fix remove_one<T>(x: T, vs: list<T>) -> list<T> {
    remove(x, vs)
}

lem foreach_remove_one<T>(x: T, vs: list<T>, p: pred(T))
    req foreach(vs, p) &*& 0 < occurrence_count(x, vs);
    ens p(x) &*& foreach(remove_one(x, vs), p) &*& length(remove_one(x, vs)) == length(vs) - 1;
{
    open foreach(vs, p);
    match vs {
        nil => {}
        cons(value, rest) => {
            if value != x {
                foreach_remove_one(x, rest, p);
                close foreach(remove_one(x, vs), p);
            }
        }
    }
}

fix constant_comparison<T>(result: bool, a: T, b: T) -> bool {
    result
}

lem count_remove_one<T>(x: T, vs: list<T>, probe: T)
    req 0 < occurrence_count(x, vs);
    ens occurrence_count(probe, remove_one(x, vs)) + (if probe == x { 1 } else { 0 }) ==
        occurrence_count(probe, vs);
{
    match vs {
        nil => {}
        cons(value, rest) => {
            if value != x {
                count_remove_one(x, rest, probe);
            }
        }
    }
}

lem counts_remove_first<T>(support: list<T>, x: T, src: list<T>, rest: list<T>)
    req is_perm(cons(x, rest), src) == true && 0 < occurrence_count(x, src);
    ens same_counts_on(support, rest, remove_one(x, src)) == true;
{
    match support {
        nil => {}
        cons(probe, tail) => {
            perm_count(cons(x, rest), src, probe);
            count_remove_one(x, src, probe);
            counts_remove_first(tail, x, src, rest);
        }
    }
}

lem foreach_perm<T>(t: thread_id_t, vs0: list<T>, vs1: list<T>)
    req foreach(vs0, own::<T>(t)) &*& is_perm(vs1, vs0) == true;
    ens foreach(vs1, own::<T>(t));
{
    match vs1 {
        nil => {
            match vs0 {
                nil => { open foreach(vs0, own::<T>(t)); }
                cons(value, rest) => { assert false; }
            }
            close foreach(vs1, own::<T>(t));
        }
        cons(x, xs) => {
            count_at(vs1, 0);
            perm_count(vs1, vs0, x);
            foreach_remove_one(x, vs0, own::<T>(t));
            let remaining = remove_one(x, vs0);
            counts_remove_first(xs, x, vs0, xs);
            counts_remove_first(remaining, x, vs0, xs);
            foreach_perm(t, remaining, xs);
            close foreach(vs1, own::<T>(t));
        }
    }
}

fix zst_value<T>(bytes: list<option<u8>>, v: T) -> bool {
    some(v) == of_u8s_::<T>(bytes)
}

lem zst_cell_value<T>(p: *T)
    req [?q](*p |-> ?v) &*& std::mem::size_of::<T>() == 0;
    ens [q](*p |-> v) &*& zst_value(nil, v) == true;
{
    to_u8s_::<T>(p);
    open [q]array_::<u8>(p as *u8, 0, _);
    close [q]array_::<u8>(p as *u8, 0, nil);
    from_u8s_::<T>(p);
}

lem zst_array_values<T>(p: *T, n: usize)
    req [?q]p[..n] |-> ?xs &*& std::mem::size_of::<T>() == 0;
    ens [q]p[..n] |-> xs &*& forall(xs, (zst_value)(nil)) == true;
{
    open [q]array(p, n, xs);
    if n != 0 {
        zst_cell_value(p);
        zst_array_values(p + 1, n - 1);
    }
    close [q]array(p, n, xs);
}

lem zst_values_equal<T>(xs: list<T>, ys: list<T>)
    req length(xs) == length(ys) && forall(xs, (zst_value)(nil)) && forall(ys, (zst_value)(nil));
    ens xs == ys;
{
    match xs {
        nil => {
            match ys {
                nil => {}
                cons(y, yt) => { assert false; }
            }
        }
        cons(x, xt) => {
            match ys {
                nil => { assert false; }
                cons(y, yt) => {
                    assert zst_value(nil, x) && zst_value(nil, y);
                    assert some(x) == some(y);
                    assert x == y;
                    zst_values_equal(xt, yt);
                }
            }
        }
    }
}

lem zst_arrays_perm<T>(p1: *T, p2: *T, n: usize)
    req [?q1]p1[..n] |-> ?xs &*& [?q2]p2[..n] |-> ?ys &*& std::mem::size_of::<T>() == 0;
    ens [q1]p1[..n] |-> xs &*& [q2]p2[..n] |-> ys &*& xs == ys &*& is_perm(ys, xs) == true;
{
    array_inv::<T>();
    zst_array_values(p1, n);
    zst_array_values(p2, n);
    zst_values_equal(xs, ys);
    perm_refl(xs);
}

lem zst_value_precedes<T>(less: fix(T, T, bool), v: T, xs: list<T>)
    req zst_value(nil, v) && !less(v, v) && forall(xs, (zst_value)(nil));
    ens forall(xs, (not_before)(less, v)) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            assert zst_value(nil, x) == true;
            zst_value_precedes(less, v, rest);
        }
    }
}

lem zst_values_sorted<T>(less: fix(T, T, bool), values: list<T>, domain: list<T>)
    req is_swo_on_list(less, domain) && forall(values, (zst_value)(nil)) &&
        forall(values, (in_sort_domain)(domain));
    ens is_sorted(less, values) == true;
{
    match values {
        nil => {}
        cons(v, rest) => {
            swo_on_values(less, domain, v, v, v);
            zst_value_precedes(less, v, rest);
            zst_values_sorted(less, rest, domain);
        }
    }
}

lem count_forall<T>(xs: list<T>, f: fix(T, bool), x: T)
    req forall(xs, f) && 0 < occurrence_count(x, xs);
    ens f(x) == true;
{
    forall_at(xs, f, count_index(x, xs));
}

lem domain_covers_self<T>(xs: list<T>)
    req true;
    ens forall(xs, (in_sort_domain)(xs)) == true;
{
    if !forall(xs, (in_sort_domain)(xs)) {
        let i = forall_counterexample(xs, (in_sort_domain)(xs));
        count_at(xs, i);
    }
}

lem zst_array_sorted<T>(less: fix(T, T, bool), p: *T, n: usize)
    req [?q]p[..n] |-> ?xs &*& std::mem::size_of::<T>() == 0;
    ens [q]p[..n] |-> xs &*& (!is_swo_on_list(less, xs) || is_sorted(less, xs)) == true;
{
    zst_array_values(p, n);
    if is_swo_on_list(less, xs) {
        domain_covers_self(xs);
        zst_values_sorted(less, xs, xs);
    }
}

lem forall_sorted_drop<T>(xs: list<T>, f: fix(T, bool), n: i32)
    req forall(xs, f) && 0 <= n && n <= length(xs);
    ens forall(drop(n, xs), f) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            if n != 0 {
                forall_sorted_drop(rest, f, n - 1);
            }
        }
    }
}

lem array_split_at<T>(base: *T, n: usize, i: usize)
    req [?q]base[..n] |-> ?xs &*& 0 <= i && i <= n;
    ens [q]base[..i] |-> take(i, xs) &*& [q](base + i)[..n - i] |-> drop(i, xs) &*&
        xs == append(take(i, xs), drop(i, xs));
{
    array_split(base, i);
}

lem array_join_at<T>(base: *T, n: usize, m: usize)
    req [?q]base[..n] |-> ?xs &*& [q](base + n)[..m] |-> ?ys;
    ens [q]base[..n + m] |-> append(xs, ys);
{
    array_join(base);
}

lem array_split_cell_at<T>(base: *T, n: usize, i: usize)
    req [?q]base[..n] |-> ?xs &*& 0 <= i && i < n;
    ens [q]base[..i] |-> take(i, xs) &*& [q](*(base + i) |-> nth(i, xs)) &*&
        [q](base + i + 1)[..n - i - 1] |-> drop(i + 1, xs);
{
    array_split_cell(base, i);
}

lem zst_irreflexive_at<T>(less: fix(T, T, bool), base: *T, n: usize, i: usize, j: usize)
    req [?q]base[..n] |-> ?xs &*& 0 <= i && i < n && 0 <= j && j < n;
    ens [q]base[..n] |-> xs &*&
        (std::mem::size_of::<T>() != 0 || !is_swo_on_list(less, xs) || !less(nth(i, xs), nth(j, xs))) == true;
{
    array_inv::<T>();
    if std::mem::size_of::<T>() == 0 && is_swo_on_list(less, xs) {
        zst_array_values(base, n);
        forall_at(xs, (zst_value)(nil), i);
        forall_at(xs, (zst_value)(nil), j);
        assert nth(i, xs) == nth(j, xs);
        count_at(xs, i);
        swo_on_values(less, xs, nth(i, xs), nth(i, xs), nth(i, xs));
    }
}

lem perm_forall<T>(src: list<T>, out: list<T>, f: fix(T, bool))
    req is_perm(out, src) == true && forall(src, f);
    ens forall(out, f) == true;
{
    if !forall(out, f) {
        let i = forall_counterexample(out, f);
        let v = nth(i, out);
        count_at(out, i);
        perm_count(out, src, v);
        count_forall(src, f, v);
    }
}

lem swo_restrict_third<T>(less: fix(T, T, bool), domain: list<T>, sub: list<T>, a: T, b: T)
    req is_swo_on_list(less, domain) && in_sort_domain(domain, a) && in_sort_domain(domain, b) &&
        forall(sub, (in_sort_domain)(domain));
    ens swo_pair(less, sub, a, b) == true;
{
    if !swo_pair(less, sub, a, b) {
        let i = forall_counterexample(sub, (swo_triple)(less, a, b));
        forall_at(sub, (in_sort_domain)(domain), i);
        swo_on_values(less, domain, a, b, nth(i, sub));
    }
}

lem swo_restrict_pairs<T>(less: fix(T, T, bool), domain: list<T>, sub: list<T>, a: T)
    req is_swo_on_list(less, domain) && in_sort_domain(domain, a) &&
        forall(sub, (in_sort_domain)(domain));
    ens swo_element(less, sub, a) == true;
{
    swo_on_values(less, domain, a, a, a);
    if !forall(sub, (swo_pair)(less, sub, a)) {
        let i = forall_counterexample(sub, (swo_pair)(less, sub, a));
        forall_at(sub, (in_sort_domain)(domain), i);
        swo_restrict_third(less, domain, sub, a, nth(i, sub));
    }
}

lem swo_restrict<T>(less: fix(T, T, bool), domain: list<T>, sub: list<T>)
    req is_swo_on_list(less, domain) && forall(sub, (in_sort_domain)(domain));
    ens is_swo_on_list(less, sub) == true;
{
    if !is_swo_on_list(less, sub) {
        let i = forall_counterexample(sub, (swo_element)(less, sub));
        forall_at(sub, (in_sort_domain)(domain), i);
        swo_restrict_pairs(less, domain, sub, nth(i, sub));
    }
}

lem swo_perm<T>(less: fix(T, T, bool), input: list<T>, output: list<T>)
    req is_swo_on_list(less, input) && is_perm(output, input) == true;
    ens is_swo_on_list(less, output) == true;
{
    domain_covers_self(input);
    perm_forall(input, output, (in_sort_domain)(input));
    swo_restrict(less, input, output);
}

lem prefix_swo<T>(less: fix(T, T, bool), input: list<T>, n: usize)
    req is_swo_on_list(less, input) && 0 <= n && n <= length(input);
    ens is_swo_on_list(less, take(n, input)) == true;
{
    domain_covers_self(input);
    forall_sorted_take(input, (in_sort_domain)(input), n);
    swo_restrict(less, input, take(n, input));
}

lem take_one_more<T>(n: i32, xs: list<T>)
    req 0 <= n && n < length(xs);
    ens take(n + 1, xs) == append(take(n, xs), [nth(n, xs)]);
{
    match xs {
        nil => {}
        cons(x, rest) => {
            if n != 0 {
                take_one_more(n - 1, rest);
            }
        }
    }
}

lem split_list_at<T>(xs: list<T>, i: i32)
    req 0 <= i && i <= length(xs);
    ens append(take(i, xs), drop(i, xs)) == xs;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            if i != 0 {
                split_list_at(rest, i - 1);
            }
        }
    }
}

lem sorted_single<T>(less: fix(T, T, bool), xs: list<T>)
    req length(xs) <= 1;
    ens is_sorted(less, xs) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            match rest {
                nil => {}
                cons(y, ys) => { assert false; }
            }
        }
    }
}

lem sorted_before_last<T>(less: fix(T, T, bool), domain: list<T>, xs: list<T>, v: T)
    req is_swo_on_list(less, domain) && in_sort_domain(domain, v) &&
        forall(xs, (in_sort_domain)(domain)) && is_sorted(less, xs) &&
        (xs == nil || !less(v, nth(length(xs) - 1, xs)));
    ens forall(xs, (precedes_list)(less, [v])) == true;
{
    if !forall(xs, (precedes_list)(less, [v])) {
        let i = forall_counterexample(xs, (precedes_list)(less, [v]));
        let last = length(xs) - 1;
        if i < last {
            sorted_at(less, xs, i, last);
            forall_at(xs, (in_sort_domain)(domain), i);
            forall_at(xs, (in_sort_domain)(domain), last);
            swo_weak_trans(less, domain, nth(i, xs), nth(last, xs), v);
        }
    }
}

lem sorted_cut_cross<T>(less: fix(T, T, bool), xs: list<T>, n: i32)
    req is_sorted(less, xs) && 0 <= n && n <= length(xs);
    ens forall(take(n, xs), (precedes_list)(less, drop(n, xs))) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            if n != 0 {
                forall_sorted_drop(rest, (not_before)(less, x), n - 1);
                sorted_cut_cross(less, rest, n - 1);
            }
        }
    }
}

lem append_cross_cons<T>(less: fix(T, T, bool), xs: list<T>, v: T, ys: list<T>)
    req forall(xs, (precedes_list)(less, [v])) && forall(xs, (precedes_list)(less, ys));
    ens forall(xs, (precedes_list)(less, cons(v, ys))) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => { append_cross_cons(less, rest, v, ys); }
    }
}

lem forall_unappend<T>(xs: list<T>, ys: list<T>, f: fix(T, bool))
    req forall(append(xs, ys), f) == true;
    ens forall(xs, f) && forall(ys, f);
{
    match xs {
        nil => {}
        cons(x, rest) => { forall_unappend(rest, ys, f); }
    }
}

lem sorted_insert_position<T>(less: fix(T, T, bool), prefix: list<T>, value: T, i: i32)
    req 0 <= i && i <= length(prefix) &&
        is_swo_on_list(less, append(prefix, [value])) && is_sorted(less, prefix) &&
        (i == 0 || !less(value, nth(i - 1, prefix))) &&
        (i == length(prefix) || !less(nth(i, prefix), value));
    ens is_sorted(less, append(take(i, prefix), cons(value, drop(i, prefix)))) == true;
{
    let input = append(prefix, [value]);
    let left = take(i, prefix);
    let right = drop(i, prefix);
    domain_covers_self(input);
    forall_unappend(prefix, [value], (in_sort_domain)(input));
    forall_sorted_take(prefix, (in_sort_domain)(input), i);
    forall_sorted_drop(prefix, (in_sort_domain)(input), i);
    sorted_take(less, prefix, i);
    sorted_drop(less, prefix, i);
    if i != 0 {
        nth_take(i - 1, i, prefix);
    }
    if i != length(prefix) {
        drop_at_cell(prefix, i);
    }
    sorted_cons_from_head(less, input, value, right);
    sorted_before_last(less, input, left, value);
    sorted_cut_cross(less, prefix, i);
    append_cross_cons(less, left, value, right);
    sorted_append(less, left, cons(value, right));
}

@*/

/*@

fix merge_front_order<T>(less: fix(T, T, bool), left: list<T>, right: list<T>, output: list<T>) -> bool {
    is_sorted(less, output) &&
    forall(output, (precedes_list)(less, left)) &&
    forall(output, (precedes_list)(less, right))
}

fix merge_back_order<T>(less: fix(T, T, bool), left: list<T>, right: list<T>, output: list<T>) -> bool {
    is_sorted(less, output) &&
    forall(left, (precedes_list)(less, output)) &&
    forall(right, (precedes_list)(less, output))
}

lem cross_empty<T>(less: fix(T, T, bool), xs: list<T>)
    req true;
    ens forall(xs, (precedes_list)(less, nil)) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => { cross_empty(less, rest); }
    }
}

lem merge_back_empty<T>(less: fix(T, T, bool), left: list<T>, right: list<T>)
    req true;
    ens merge_back_order(less, left, right, nil) == true;
{
    cross_empty(less, left);
    cross_empty(less, right);
}

lem cross_drop<T>(less: fix(T, T, bool), xs: list<T>, ys: list<T>, n: usize)
    req forall(xs, (precedes_list)(less, ys)) && 0 <= n && n <= length(ys);
    ens forall(xs, (precedes_list)(less, drop(n, ys))) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            forall_sorted_drop(ys, (not_before)(less, x), n);
            cross_drop(less, rest, ys, n);
        }
    }
}

lem cross_head<T>(less: fix(T, T, bool), xs: list<T>, ys: list<T>)
    req forall(xs, (precedes_list)(less, ys)) && 0 < length(ys);
    ens forall(xs, (precedes_list)(less, [head(ys)])) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            drop_at_cell(ys, 0);
            forall_at(ys, (not_before)(less, x), 0);
            cross_head(less, rest, ys);
        }
    }
}

lem cross_perm_join<T>(less: fix(T, T, bool), xs: list<T>, left: list<T>, right: list<T>, out: list<T>)
    req forall(xs, (precedes_list)(less, left)) && forall(xs, (precedes_list)(less, right)) &&
        is_perm(out, append(left, right)) == true;
    ens forall(xs, (precedes_list)(less, out)) == true;
{
    match xs {
        nil => {}
        cons(x, rest) => {
            forall_append(left, right, (not_before)(less, x));
            perm_forall(append(left, right), out, (not_before)(less, x));
            cross_perm_join(less, rest, left, right, out);
        }
    }
}

// Removing the chosen head keeps the forward output ordered before both remainders.
lem merge_front_take<T>(less: fix(T, T, bool), domain: list<T>, left: list<T>, right: list<T>, out: list<T>)
    req is_swo_on_list(less, domain) && 0 < length(left) && 0 < length(right) &&
        is_sorted(less, left) && is_sorted(less, right) &&
        forall(left, (in_sort_domain)(domain)) && forall(right, (in_sort_domain)(domain)) &&
        !less(head(right), head(left)) && merge_front_order(less, left, right, out);
    ens merge_front_order(less, drop(1, left), right, append(out, [head(left)])) == true;
{
    drop_at_cell(left, 0);
    drop_at_cell(right, 0);
    let v = head(left);
    let rest = drop(1, left);
    sorted_lower_bound_trans(less, domain, v, head(right), drop(1, right));
    assert precedes_list(less, right, v) == true;
    cross_head(less, out, left);
    sorted_append(less, out, [v]);
    cross_drop(less, out, left, 1);
    forall_append(out, [v], (precedes_list)(less, rest));
    forall_append(out, [v], (precedes_list)(less, right));
}

// Removing the chosen last element keeps both remainders ordered before the backward output.
lem merge_back_take<T>(less: fix(T, T, bool), domain: list<T>, left: list<T>, right: list<T>, out: list<T>)
    req is_swo_on_list(less, domain) && 0 < length(left) && 0 < length(right) &&
        is_sorted(less, left) && is_sorted(less, right) &&
        forall(left, (in_sort_domain)(domain)) && forall(right, (in_sort_domain)(domain)) &&
        !less(nth(length(left) - 1, left), nth(length(right) - 1, right)) &&
        merge_back_order(less, left, right, out);
    ens merge_back_order(less, take(length(left) - 1, left), right,
        cons(nth(length(left) - 1, left), out)) == true;
{
    let i = length(left) - 1;
    let v = nth(i, left);
    let rest = take(i, left);
    forall_at(left, (precedes_list)(less, out), i);
    forall_at(left, (in_sort_domain)(domain), i);
    forall_sorted_take(left, (precedes_list)(less, out), i);
    drop_at_cell(left, i);
    sorted_cut_cross(less, left, i);
    sorted_before_last(less, domain, right, v);
    append_cross_cons(less, rest, v, out);
    append_cross_cons(less, right, v, out);
}

lem drop_one_more<T>(xs: list<T>, i: usize)
    req 0 <= i && i < length(xs);
    ens drop(1, drop(i, xs)) == drop(i + 1, xs);
{
    drop_at_cell(xs, i);
}

lem take_one_less<T>(xs: list<T>, i: usize)
    req 0 < i && i <= length(xs);
    ens take(i - 1, take(i, xs)) == take(i - 1, xs);
{
    take_one_more(i - 1, xs);
    take_append_l(i - 1, take(i - 1, xs), [nth(i - 1, xs)]);
}

lem merge_front_step<T>(
    less: fix(T, T, bool), domain: list<T>, left: list<T>, right: list<T>,
    i: usize, j: usize, out: list<T>, take_left: bool, ordered: bool)
    req !ordered || is_swo_on_list(less, domain) && 0 <= i && i < length(left) && 0 <= j && j < length(right) &&
        is_sorted(less, left) && is_sorted(less, right) &&
        forall(left, (in_sort_domain)(domain)) && forall(right, (in_sort_domain)(domain)) &&
        merge_front_order(less, drop(i, left), drop(j, right), out) &&
        take_left == !less(nth(j, right), nth(i, left));
    ens !ordered || merge_front_order(less, drop(i + (if take_left { 1 } else { 0 }), left),
        drop(j + (if take_left { 0 } else { 1 }), right),
        append(out, [if take_left { nth(i, left) } else { nth(j, right) }])) == true;
{
    if ordered {
        let l = drop(i, left);
        let r = drop(j, right);
        sorted_drop(less, left, i);
        sorted_drop(less, right, j);
        forall_sorted_drop(left, (in_sort_domain)(domain), i);
        forall_sorted_drop(right, (in_sort_domain)(domain), j);
        drop_at_cell(left, i);
        drop_at_cell(right, j);
        if take_left {
            merge_front_take(less, domain, l, r, out);
        } else {
            forall_at(left, (in_sort_domain)(domain), i);
            forall_at(right, (in_sort_domain)(domain), j);
            swo_on_values(less, domain, nth(j, right), nth(i, left), nth(j, right));
            merge_front_take(less, domain, r, l, out);
        }
    }
}

lem merge_back_step<T>(
    less: fix(T, T, bool), domain: list<T>, left: list<T>, right: list<T>,
    i: usize, j: usize, out: list<T>, take_right: bool, ordered: bool)
    req !ordered || is_swo_on_list(less, domain) && 0 < i && i <= length(left) && 0 < j && j <= length(right) &&
        is_sorted(less, left) && is_sorted(less, right) &&
        forall(left, (in_sort_domain)(domain)) && forall(right, (in_sort_domain)(domain)) &&
        merge_back_order(less, take(i, left), take(j, right), out) &&
        take_right == !less(nth(j - 1, right), nth(i - 1, left));
    ens !ordered || merge_back_order(less, take(i - (if take_right { 0 } else { 1 }), left),
        take(j - (if take_right { 1 } else { 0 }), right),
        cons(if take_right { nth(j - 1, right) } else { nth(i - 1, left) }, out)) == true;
{
    if ordered {
        let l = take(i, left);
        let r = take(j, right);
        sorted_take(less, left, i);
        sorted_take(less, right, j);
        forall_sorted_take(left, (in_sort_domain)(domain), i);
        forall_sorted_take(right, (in_sort_domain)(domain), j);
        nth_take(i - 1, i, left);
        nth_take(j - 1, j, right);
        if take_right {
            merge_back_take(less, domain, r, l, out);
            take_one_less(right, j);
        } else {
            forall_at(left, (in_sort_domain)(domain), i - 1);
            forall_at(right, (in_sort_domain)(domain), j - 1);
            swo_on_values(less, domain, nth(j - 1, right), nth(i - 1, left), nth(j - 1, right));
            merge_back_take(less, domain, l, r, out);
            take_one_less(left, i);
        }
    }
}

lem merge_front_perm<T>(left: list<T>, right: list<T>, i: usize, j: usize, out: list<T>, take_left: bool)
    req 0 <= i && i <= length(left) && 0 <= j && j <= length(right) &&
        (if take_left { i < length(left) } else { j < length(right) }) &&
        is_perm(out, append(take(i, left), take(j, right))) == true;
    ens is_perm(
        append(out, [if take_left { nth(i, left) } else { nth(j, right) }]),
        append(take(i + (if take_left { 1 } else { 0 }), left),
                take(j + (if take_left { 0 } else { 1 }), right))) == true;
{
    let a = take(i, left);
    let b = take(j, right);
    let v = if take_left { nth(i, left) } else { nth(j, right) };
    perm_refl([v]);
    perm_append(out, [v], append(a, b), [v]);
    if take_left {
        take_one_more(i, left);
        perm_move_tail(a, b, v);
        append_assoc(a, [v], b);
        perm_trans(append(out, [v]), append(append(a, b), [v]), append(take(i + 1, left), b));
    } else {
        take_one_more(j, right);
        append_assoc(a, b, [v]);
    }
}

lem merge_back_perm<T>(left: list<T>, right: list<T>, i: usize, j: usize, out: list<T>, take_right: bool)
    req 0 < i && i <= length(left) && 0 < j && j <= length(right) &&
        is_perm(out, append(drop(i, left), drop(j, right))) == true;
    ens is_perm(
        cons(if take_right { nth(j - 1, right) } else { nth(i - 1, left) }, out),
        append(drop(i - (if take_right { 0 } else { 1 }), left),
               drop(j - (if take_right { 1 } else { 0 }), right))) == true;
{
    let a = drop(i, left);
    let b = drop(j, right);
    let v = if take_right { nth(j - 1, right) } else { nth(i - 1, left) };
    perm_refl([v]);
    perm_append([v], out, [v], append(a, b));
    if take_right {
        drop_at_cell(right, j - 1);
        perm_append_flip([v], a);
        perm_refl(b);
        perm_append(cons(v, a), b, append(a, [v]), b);
        append_assoc(a, [v], b);
        perm_trans(cons(v, out), cons(v, append(a, b)), append(a, drop(j - 1, right)));
    } else {
        drop_at_cell(left, i - 1);
    }
}

lem merge_join_perm<T>(left: list<T>, right: list<T>, i: usize, j: usize, lo: list<T>, hi: list<T>)
    req 0 <= i && i <= length(left) && 0 <= j && j <= length(right) &&
        is_perm(lo, append(take(i, left), take(j, right))) == true &&
        is_perm(hi, append(drop(i, left), drop(j, right))) == true;
    ens is_perm(append(lo, hi), append(left, right)) == true;
{
    let a = take(i, left);
    let b = take(j, right);
    let c = drop(i, left);
    let d = drop(j, right);
    perm_append(lo, hi, append(a, b), append(c, d));
    perm_append_flip(b, c);
    perm_refl(a);
    perm_refl(d);
    perm_append(append(b, c), d, append(c, b), d);
    perm_append(a, append(append(b, c), d), a, append(append(c, b), d));
    append_assoc(a, b, append(c, d));
    append_assoc(b, c, d);
    append_assoc(a, c, append(b, d));
    append_assoc(c, b, d);
    split_list_at(left, i);
    split_list_at(right, j);
    perm_trans(append(lo, hi), append(append(a, b), append(c, d)), append(left, right));
}

lem merge_finish_even<T>(less: fix(T, T, bool), left: list<T>, right: list<T>,
    i: usize, j: usize, lo: list<T>, hi: list<T>)
    req merge_front_order(less, drop(i, left), drop(j, right), lo) &&
        is_sorted(less, hi) && is_perm(hi, append(drop(i, left), drop(j, right))) == true;
    ens is_sorted(less, append(lo, hi)) == true;
{
    cross_perm_join(less, lo, drop(i, left), drop(j, right), hi);
    sorted_append(less, lo, hi);
}

lem merge_finish_odd<T>(less: fix(T, T, bool), left: list<T>, right: list<T>,
    i: usize, j: usize, lo: list<T>, hi: list<T>)
    req 0 <= i && i < length(left) &&
        merge_front_order(less, drop(i, left), drop(j, right), lo) &&
        merge_back_order(less, take(i + 1, left), take(j, right), hi) &&
        is_perm(hi, append(drop(i + 1, left), drop(j, right))) == true;
    ens is_sorted(less, append(append(lo, [nth(i, left)]), hi)) == true;
{
    let v = nth(i, left);
    let rest = drop(i, left);
    drop_at_cell(left, i);
    cross_head(less, lo, rest);
    sorted_append(less, lo, [v]);
    cross_drop(less, lo, rest, 1);
    cross_perm_join(less, lo, drop(i + 1, left), drop(j, right), hi);
    forall_at(take(i + 1, left), (precedes_list)(less, hi), i);
    nth_take(i, i + 1, left);
    forall_append(lo, [v], (precedes_list)(less, hi));
    sorted_append(less, append(lo, [v]), hi);
}

@*/

/*@
lem array__split_at<T>(p: *T, n: usize, i: usize)
    req [?q]p[..n] |-?-> ?xs &*& 0 <= i && i <= n;
    ens [q]p[..i] |-?-> take(i, xs) &*& [q](p + i)[..n - i] |-?-> drop(i, xs);
{
    array__split(p, i);
}

lem array__join_at<T>(p: *T, n: usize, m: usize)
    req [?q]p[..n] |-?-> ?xs &*& [q](p + n)[..m] |-?-> ?ys;
    ens [q]p[..n + m] |-?-> append(xs, ys);
{
    array__join(p);
}

lem array_slice_layout<T>(p: *T, n: usize)
    req [?q]p[..n] |-> ?xs &*& 0 < n;
    ens [q]p[..n] |-> xs &*& p != 0 && (p as usize) % std::mem::align_of::<T>() == 0 &&
        n * std::mem::size_of::<T>() <= isize::MAX;
{
    array_inv::<T>();
    open [q]array(p, n, xs);
    points_to_limits(p);
    to_u8s_::<T>(p);
    from_u8s_::<T>(p);
    close [q]array(p, n, xs);
}

lem domain_halves<T>(xs: list<T>, n: usize)
    req 0 <= n && n <= length(xs);
    ens forall(take(n, xs), (in_sort_domain)(xs)) && forall(drop(n, xs), (in_sort_domain)(xs));
{
    domain_covers_self(xs);
    forall_sorted_take(xs, (in_sort_domain)(xs), n);
    forall_sorted_drop(xs, (in_sort_domain)(xs), n);
}

lem prefix_swo_when<T>(less: fix(T, T, bool), input: list<T>, n: usize, ordered: bool)
    req !ordered || is_swo_on_list(less, input) && 0 <= n && n <= length(input);
    ens !ordered || is_swo_on_list(less, take(n, input));
{
    if ordered {
        prefix_swo(less, input, n);
    }
}

lem halves_swo_when<T>(less: fix(T, T, bool), input: list<T>, n: usize, ordered: bool)
    req !ordered || is_swo_on_list(less, input) && 0 <= n && n <= length(input);
    ens !ordered || is_swo_on_list(less, take(n, input)) && is_swo_on_list(less, drop(n, input));
{
    if ordered {
        domain_halves(input, n);
        swo_restrict(less, input, take(n, input));
        swo_restrict(less, input, drop(n, input));
    }
}

lem scratch_prefix_extend<T>(less: fix(T, T, bool), input: list<T>, prefix: list<T>, n: usize, ordered: bool)
    req 0 <= n && n < length(input) && length(prefix) == n &&
        is_perm(prefix, take(n, input)) == true &&
        (!ordered || is_swo_on_list(less, input) && is_sorted(less, prefix));
    ens is_perm(append(prefix, [nth(n, input)]), take(n + 1, input)) == true &&
        (!ordered || is_swo_on_list(less, append(prefix, [nth(n, input)])) &&
            is_sorted(less, take(n, append(prefix, [nth(n, input)]))));
{
    let next = [nth(n, input)];
    take_one_more(n, input);
    perm_refl(next);
    perm_append(prefix, next, take(n, input), next);
    if ordered {
        prefix_swo(less, input, n + 1);
        swo_perm(less, take(n + 1, input), append(prefix, next));
        take_append_l(n, prefix, next);
    }
}

lem scratch_halves_join<T>(less: fix(T, T, bool), input: list<T>, a: list<T>, b: list<T>, n: usize, ordered: bool)
    req 0 <= n && n <= length(input) && length(a) == n &&
        is_perm(a, take(n, input)) == true && is_perm(b, drop(n, input)) == true &&
        (!ordered || is_swo_on_list(less, input) && is_sorted(less, a) && is_sorted(less, b));
    ens is_perm(append(a, b), input) == true &&
        (!ordered || is_swo_on_list(less, append(a, b)) && is_sorted(less, take(n, append(a, b))) &&
            is_sorted(less, drop(n, append(a, b))));
{
    split_list_at(input, n);
    perm_append(a, b, take(n, input), drop(n, input));
    if ordered {
        swo_perm(less, input, append(a, b));
        take_append_l(n, a, b);
        drop_append(n, a, b);
    }
}
@*/
