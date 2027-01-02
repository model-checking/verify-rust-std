use crate::mem::{MaybeUninit, SizedTypeProperties};
use crate::ptr;

type BufType = [usize; 32];

/*@

// ============================================================================
// Pure Arithmetic Lemmas
// ============================================================================

lem int_of_nat_zero()
    req true;
    ens int_of_nat(zero) == 0;
{
    length_repeat(zero, unit);
}

lem int_of_nat_succ(n0: nat)
    req true;
    ens int_of_nat(succ(n0)) == 1 + int_of_nat(n0) &*& 0 <= int_of_nat(n0);
{
    length_repeat(succ(n0), unit);
    length_repeat(n0, unit);
}

lem int_of_nat_nonneg(n: nat)
    req true;
    ens 0 <= int_of_nat(n);
{
    length_repeat(n, unit);
}

lem mul_comm_nat(n: nat, b: i32)
    req true;
    ens int_of_nat(n) * b == b * int_of_nat(n);
{
    match n {
        zero => { int_of_nat_zero(); }
        succ(n0) => {
            int_of_nat_succ(n0);
            mul_comm_nat(n0, b);
        }
    }
}

lem mul_distrib_r_nat(n: nat, a: i32, b: i32)
    req true;
    ens (a + b) * int_of_nat(n) == a * int_of_nat(n) + b * int_of_nat(n);
{
    match n {
        zero => { int_of_nat_zero(); }
        succ(n0) => {
            int_of_nat_succ(n0);
            mul_distrib_r_nat(n0, a, b);
        }
    }
}

lem mul_neg_l_nat(n: nat, b: i32)
    req true;
    ens (-int_of_nat(n)) * b == -(int_of_nat(n) * b);
{
    match n {
        zero => { int_of_nat_zero(); }
        succ(n0) => {
            int_of_nat_succ(n0);
            mul_neg_l_nat(n0, b);
        }
    }
}

lem mul_neg_r_nat(a: i32, n: nat)
    req true;
    ens a * (-int_of_nat(n)) == -(a * int_of_nat(n));
{
    match n {
        zero => { int_of_nat_zero(); }
        succ(n0) => {
            int_of_nat_succ(n0);
            mul_neg_r_nat(a, n0);
        }
    }
}

lem mul_comm(a: i32, b: i32)
    req true;
    ens a * b == b * a;
{
    if a >= 0 {
        mul_comm_nat(nat_of_int(a), b);
    } else {
        mul_neg_l_nat(nat_of_int(-a), b);
        mul_neg_r_nat(b, nat_of_int(-a));
        mul_comm_nat(nat_of_int(-a), b);
    }
}

lem mul_distrib_r(a: i32, b: i32, c: i32)
    req true;
    ens (a + b) * c == a * c + b * c;
{
    if c >= 0 {
        mul_distrib_r_nat(nat_of_int(c), a, b);
    } else {
        mul_neg_r_nat(a + b, nat_of_int(-c));
        mul_neg_r_nat(a, nat_of_int(-c));
        mul_neg_r_nat(b, nat_of_int(-c));
        mul_distrib_r_nat(nat_of_int(-c), a, b);
    }
}

lem mul_distrib_l(a: i32, b: i32, c: i32)
    req true;
    ens a * (b + c) == a * b + a * c;
{
    mul_comm(a, b + c);
    mul_distrib_r(b, c, a);
    mul_comm(b, a);
    mul_comm(c, a);
}

lem mul_assoc_nat(n: nat, b: i32, c: i32)
    req true;
    ens (int_of_nat(n) * b) * c == int_of_nat(n) * (b * c);
{
    match n {
        zero => { int_of_nat_zero(); }
        succ(n0) => {
            int_of_nat_succ(n0);
            mul_assoc_nat(n0, b, c);
            mul_distrib_r(1, int_of_nat(n0), b);
            mul_distrib_r(b, int_of_nat(n0) * b, c);
            mul_distrib_r(1, int_of_nat(n0), b * c);
        }
    }
}

lem mul_assoc(a: i32, b: i32, c: i32)
    req true;
    ens (a * b) * c == a * (b * c);
{
    if a >= 0 {
        mul_assoc_nat(nat_of_int(a), b, c);
    } else {
        mul_neg_l_nat(nat_of_int(-a), b);
        mul_neg_l_nat(nat_of_int(-a), b * c);
        mul_distrib_r(-((-a) * b), (-a) * b, c);
        mul_assoc_nat(nat_of_int(-a), b, c);
    }
}

lem mul_mono_r(x: i32, y: i32, z: i32)
    req 0 <= x &*& y <= z;
    ens x * y <= x * z;
{
    mul_mono_l(y, z, x);
    mul_comm(y, x);
    mul_comm(z, x);
}

lem mul_nonneg(a: i32, b: i32)
    req 0 <= a &*& 0 <= b;
    ens 0 <= a * b;
{
    mul_mono_l(0, a, b);
}

lem mul_pos(a: i32, b: i32)
    req 0 < a &*& 0 < b;
    ens 0 < a * b;
{
    mul_mono_l(1, a, b);
}

lem div_mul_le(a: i32, b: i32, c: i32)
    req 0 <= a &*& 0 <= b &*& 0 < c &*& a <= b / c;
    ens a * c <= b;
{
    div_rem_nonneg(b, c);
    mul_mono_l(a, b / c, c);
}

lem div_exact_mul(a: i32, b: i32)
    req 0 <= a &*& 0 < b &*& a % b == 0;
    ens (a / b) * b == a &*& 0 <= a / b;
{
    div_rem_nonneg(a, b);
}

lem div_exact_pos(a: i32, b: i32)
    req 0 < a &*& 0 < b &*& a % b == 0;
    ens (a / b) * b == a &*& 0 < a / b;
{
    div_rem_nonneg(a, b);
}

lem eq_of_div_le(a: i32, b: i32)
    req 0 < a &*& 0 < b &*& a % b == 0 &*& a <= b;
    ens a == b;
{
    div_exact_pos(a, b);
    mul_mono_l(1, a / b, b);
}

lem mod_add_mul(a: i32, k: i32, m: i32)
    req 0 <= a &*& 0 < m &*& 0 <= a + k * m;
    ens (a + k * m) % m == a % m;
{
    div_rem_nonneg(a, m);
    mul_distrib_r(a / m, k, m);
    mul_comm(a / m + k, m);
    div_rem_nonneg_unique(a + k * m, m, a / m + k, a % m);
}

lem mod_add_l(a: i32, b: i32, m: i32)
    req 0 <= a &*& 0 <= b &*& 0 < m;
    ens ((a % m) + b) % m == (a + b) % m;
{
    div_rem_nonneg(a, m);
    mul_nonneg(a / m, m);
    assert a + b == ((a % m) + b) + (a / m) * m;
    mod_add_mul((a % m) + b, a / m, m);
}

lem mod_mul_l(a: i32, b: i32, m: i32)
    req 0 <= a &*& 0 <= b &*& 0 < m;
    ens ((a % m) * b) % m == (a * b) % m;
{
    div_rem_nonneg(a, m);
    mul_distrib_r((a / m) * m, a % m, b);
    mul_assoc(a / m, m, b);
    mul_comm(m, b);
    mul_assoc(a / m, b, m);
    mul_nonneg(a % m, b);
    mul_nonneg(a, b);
    assert a * b == (a % m) * b + ((a / m) * b) * m;
    mod_add_mul((a % m) * b, (a / m) * b, m);
}

lem mod_mul_r(a: i32, b: i32, m: i32)
    req 0 <= a &*& 0 <= b &*& 0 < m;
    ens (a * (b % m)) % m == (a * b) % m;
{
    mul_comm(a, b % m);
    mul_comm(a, b);
    mod_mul_l(b, a, m);
}

lem mod_sub_self(a: i32, m: i32)
    req m <= a &*& a < 2 * m &*& 0 < m;
    ens a % m == a - m;
{
    div_rem_nonneg_unique(a, m, 1, a - m);
}

lem mod_small(a: i32, m: i32)
    req 0 <= a &*& a < m;
    ens a % m == a;
{
    div_rem_nonneg_unique(a, m, 0, a);
}

lem div_mul_cancel_r(a: i32, b: i32)
    req 0 <= a &*& 0 < b;
    ens (a * b) / b == a &*& (a * b) % b == 0;
{
    mul_nonneg(a, b);
    mul_comm(a, b);
    div_rem_nonneg_unique(a * b, b, a, 0);
}

lem align_of_pos<T>()
    req true;
    ens 0 < std::mem::align_of::<T>();
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    is_power_of_2_pos(std::mem::align_of::<T>());
}

lem aligned_add_mul(addr: i32, k: i32, sz: i32, al: i32)
    req 0 <= addr &*& 0 < al &*& 0 <= sz &*& addr % al == 0 &*& sz % al == 0 &*& 0 <= addr + k * sz;
    ens (addr + k * sz) % al == 0;
{
    div_exact_mul(sz, al);
    mul_assoc(k, sz / al, al);
    assert addr + k * sz == addr + (k * (sz / al)) * al;
    mod_add_mul(addr, k * (sz / al), al);
}

lem ptr_cast_thin_sub<T, W>(mid: *T, left: i32, ratio: i32)
    req 0 <= left &*& std::mem::size_of::<T>() == ratio * std::mem::size_of::<W>();
    ens ((mid - left) as *W) == (mid as *W) - left * ratio;
{
    mul_assoc(left, ratio, std::mem::size_of::<W>());
    assert ((mid - left) as *W) as pointer == ((mid as *W) - left * ratio) as pointer;
}

lem ptr_within_limits_between<T>(p: *T, off: i32, len: i32)
    req pointer_within_limits(p) == true &*& pointer_within_limits(p + len) == true &*&
        0 <= off &*& off <= len;
    ens pointer_within_limits(p + off) == true;
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, off, std::mem::size_of::<T>());
    mul_mono_l(off, len, std::mem::size_of::<T>());
}

// ============================================================================
// Pure List & Rotation Specification Lemmas
// ============================================================================

fix rotate_list<T>(left: i32, xs: list<T>) -> list<T> {
    append(drop(left, xs), take(left, xs))
}

lem rotate_list_0<T>(xs: list<T>)
    req true;
    ens rotate_list(0, xs) == xs;
{
}

lem rotate_list_len<T>(xs: list<T>)
    req true;
    ens rotate_list(length(xs), xs) == xs;
{
}

lem rotate_list_index_spec<T>(left: i32, right: i32, xs: list<T>, j: i32)
    req 0 <= left &*& 0 <= right &*& length(xs) == left + right &*& 0 <= j &*& j < left + right;
    ens nth(j, rotate_list(left, xs)) == nth((j + left) % (left + right), xs);
{
    if j < right {
        nth_append(drop(left, xs), take(left, xs), j);
        nth_drop(j, left, xs);
        mod_small(j + left, left + right);
    } else {
        nth_append_r(drop(left, xs), take(left, xs), j - right);
        nth_take(j - right, left, xs);
        mod_sub_self(j + left, left + right);
    }
}

lem foreach_rotate<T>(xs: list<T>, p: pred(T), left: usize)
    req foreach(xs, p) &*& 0 <= left &*& left <= length(xs);
    ens foreach(rotate_list(left, xs), p);
{
    foreach_split(xs, p, left);
    foreach_append(drop(left, xs), take(left, xs));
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

lem drop_take<T>(a: i32, b: i32, xs: list<T>)
    req 0 <= a &*& a <= b &*& b <= length(xs);
    ens drop(a, take(b, xs)) == take(b - a, drop(a, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if a > 0 {
                drop_take(a - 1, b - 1, t);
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

lem take_drop_split<T>(a: i32, b: i32, xs: list<T>)
    req 0 <= a &*& a <= b &*& b <= length(xs);
    ens append(take(a, xs), append(take(b - a, drop(a, xs)), drop(b, xs))) == xs;
{
    append_take_drop_n(drop(a, xs), b - a);
    drop_drop(b - a, a, xs);
    append_take_drop_n(xs, a);
}

lem take_append_exact<T>(xs: list<T>, ys: list<T>)
    req true;
    ens take(length(xs), append(xs, ys)) == xs;
{
    take_append_l(length(xs), xs, ys);
}

lem drop_append_exact<T>(xs: list<T>, ys: list<T>)
    req true;
    ens drop(length(xs), append(xs, ys)) == ys;
{
    drop_append(length(xs), xs, ys);
}

// ============================================================================
// ZST Rotation Correctness (Zero Axioms: Every Value Equals `of_u8s_([])`)
// ============================================================================

fix all_eq<T>(xs: list<T>, v: T) -> bool {
    match xs {
        nil => true,
        cons(h, t) => h == v && all_eq(t, v)
    }
}

lem all_eq_same_len<T>(xs: list<T>, ys: list<T>, v: T)
    req all_eq(xs, v) == true &*& all_eq(ys, v) == true &*& length(xs) == length(ys);
    ens xs == ys;
{
    match xs {
        nil => {
            match ys {
                nil => {}
                cons(yh, yt) => { assert false; }
            }
        }
        cons(xh, xt) => {
            match ys {
                nil => { assert false; }
                cons(yh, yt) => {
                    all_eq_same_len(xt, yt, v);
                }
            }
        }
    }
}

lem all_eq_take_drop<T>(k: i32, xs: list<T>, v: T)
    req all_eq(xs, v) == true &*& 0 <= k &*& k <= length(xs);
    ens all_eq(take(k, xs), v) == true &*& all_eq(drop(k, xs), v) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            if k > 0 {
                all_eq_take_drop(k - 1, t, v);
            }
        }
    }
}

lem all_eq_append<T>(xs: list<T>, ys: list<T>, v: T)
    req all_eq(xs, v) == true &*& all_eq(ys, v) == true;
    ens all_eq(append(xs, ys), v) == true;
{
    match xs {
        nil => {}
        cons(h, t) => {
            all_eq_append(t, ys, v);
        }
    }
}

lem zst_array_all_eq<T>(p: *T, n: usize, v0: T)
    req p[..n] |-> ?xs &*& std::mem::size_of::<T>() == 0 &*& some(v0) == of_u8s_::<T>(nil);
    ens p[..n] |-> xs &*& all_eq(xs, v0) == true;
{
    open array(p, n, xs);
    if n == 0 {
        close array(p, 0, nil);
    } else {
        assert *p |-> ?v;
        open points_to(p, v);
        to_u8s_(p);
        assert (p as *u8)[..0] |-?-> ?bs;
        open array_(p as *u8, 0, bs);
        assert bs == nil;
        assert v == v0;
        close array_(p as *u8, 0, nil);
        from_u8s_(p);
        close points_to(p, v);
        zst_array_all_eq(p + 1, n - 1, v0);
        close array(p, n, xs);
    }
}

lem zst_array_rotate_noop<T>(p: *T, left: usize, right: usize)
    req p[..left + right] |-> ?xs &*& 0 <= left &*& 0 <= right &*& std::mem::size_of::<T>() == 0;
    ens p[..left + right] |-> rotate_list(left, xs);
{
    if left + right == 0 {
        rotate_list_0(xs);
    } else {
        open array(p, left + right, xs);
        assert *p |-> ?v0;
        open points_to(p, v0);
        to_u8s_(p);
        assert (p as *u8)[..0] |-?-> ?bs0;
        open array_(p as *u8, 0, bs0);
        assert bs0 == nil;
        assert some(v0) == of_u8s_::<T>(nil);
        close array_(p as *u8, 0, nil);
        from_u8s_(p);
        close points_to(p, v0);
        close array(p, left + right, xs);
        zst_array_all_eq(p, left + right, v0);
        all_eq_take_drop(left, xs, v0);
        all_eq_append(drop(left, xs), take(left, xs), v0);
        all_eq_same_len(rotate_list(left, xs), xs, v0);
    }
}

// ============================================================================
// Word-Chunk Rotation Equivalence (Machine-Checked, Zero Axioms)
// ============================================================================

lem elems_to_words_append<T, W>(xs: list<T>, ys: list<T>)
    req true;
    ens rotate_axioms::elems_to_words::<T, W>(append(xs, ys)) ==
        append(rotate_axioms::elems_to_words::<T, W>(xs), rotate_axioms::elems_to_words::<T, W>(ys));
{
    match xs {
        nil => {}
        cons(h, t) => {
            elems_to_words_append::<T, W>(t, ys);
            append_assoc(rotate_axioms::elem_to_words::<T, W>(h), rotate_axioms::elems_to_words::<T, W>(t), rotate_axioms::elems_to_words::<T, W>(ys));
        }
    }
}

lem elems_to_words_length<T, W>(xs: list<T>)
    req std::mem::size_of::<W>() > 0 &*& std::mem::size_of::<T>() % std::mem::size_of::<W>() == 0;
    ens length(rotate_axioms::elems_to_words::<T, W>(xs)) ==
        length(xs) * (std::mem::size_of::<T>() / std::mem::size_of::<W>());
{
    match xs {
        nil => {}
        cons(h, t) => {
            rotate_axioms::elem_to_words_len::<T, W>(h);
            elems_to_words_length::<T, W>(t);
        }
    }
}

lem rotate_elems_to_words<T, W>(left: i32, xs: list<T>)
    req 0 <= left &*& left <= length(xs) &*&
        std::mem::size_of::<W>() > 0 &*&
        std::mem::size_of::<T>() % std::mem::size_of::<W>() == 0;
    ens rotate_list(
            left * (std::mem::size_of::<T>() / std::mem::size_of::<W>()),
            rotate_axioms::elems_to_words::<T, W>(xs))
        == rotate_axioms::elems_to_words::<T, W>(rotate_list(left, xs));
{
    let a = take(left, xs);
    let b = drop(left, xs);
    append_take_drop_n(xs, left);
    elems_to_words_append::<T, W>(a, b);
    elems_to_words_append::<T, W>(b, a);
    elems_to_words_length::<T, W>(a);
    let wa = rotate_axioms::elems_to_words::<T, W>(a);
    let wb = rotate_axioms::elems_to_words::<T, W>(b);
    take_append_exact(wa, wb);
    drop_append_exact(wa, wb);
}

// ============================================================================
// Exact Byte-Array Conversion Lemmas for Stock `std::ptr::copy` (Zero Axioms)
// ============================================================================

fix bytes_encode_list<T>(xs: list<T>, bs: list<option<u8>>) -> bool {
    match xs {
        nil => bs == nil,
        cons(x, xs0) =>
            length(bs) >= std::mem::size_of::<T>() &&
            of_u8s_::<T>(take(std::mem::size_of::<T>(), bs)) == some(x) &&
            bytes_encode_list::<T>(xs0, drop(std::mem::size_of::<T>(), bs))
    }
}

lem array_to_u8s_exact<T>(p: *T, n: usize)
    req p[..n] |-> ?xs &*& std::mem::size_of::<T>() > 0;
    ens (p as *u8)[..n * std::mem::size_of::<T>()] |-?-> ?bs &*&
        bytes_encode_list::<T>(xs, bs) == true &*&
        (n == 0 || (p as usize) % std::mem::align_of::<T>() == 0);
{
    open array(p, n, xs);
    if n == 0 {
        close array_(p as *u8, 0, nil);
    } else {
        assert *p |-> ?x;
        open points_to(p, x);
        to_u8s_(p);
        assert (p as *u8)[..std::mem::size_of::<T>()] |-?-> ?b0;
        array_to_u8s_exact(p + 1, n - 1);
        assert ((p + 1) as *u8)[..(n - 1) * std::mem::size_of::<T>()] |-?-> ?b1;
        array__join(p as *u8);
        take_append_exact(b0, b1);
        drop_append_exact(b0, b1);
    }
}

lem u8s_to_array_exact<T>(p: *T, n: usize, xs: list<T>)
    req (p as *u8)[..n * std::mem::size_of::<T>()] |-?-> ?bs &*&
        length(xs) == n &*&
        bytes_encode_list::<T>(xs, bs) == true &*&
        std::mem::size_of::<T>() > 0 &*&
        (p as usize) % std::mem::align_of::<T>() == 0;
    ens p[..n] |-> xs;
{
    match xs {
        nil => {
            open array_(p as *u8, 0, bs);
            close array(p, 0, nil);
        }
        cons(x, xs0) => {
            let sz = std::mem::size_of::<T>();
            mul_nonneg(n - 1, sz);
            array__split(p as *u8, sz);
            from_u8s_::<T>(p);
            close points_to(p, x);
            size_align::<T>();
            align_of_pos::<T>();
            aligned_add_mul(p as usize, 1, sz, std::mem::align_of::<T>());
            u8s_to_array_exact(p + 1, n - 1, xs0);
            close array(p, n, xs);
        }
    }
}

lem u8s_to_array_uninit_nat<T>(p: *T, n: nat)
    req (p as *u8)[..int_of_nat(n) * std::mem::size_of::<T>()] |-?-> ?bs &*&
        std::mem::size_of::<T>() > 0 &*&
        (p as usize) % std::mem::align_of::<T>() == 0;
    ens p[..int_of_nat(n)] |-?-> _;
{
    match n {
        zero => {
            int_of_nat_zero();
            open array_(p as *u8, 0, bs);
            close array_(p, 0, nil);
        }
        succ(n0) => {
            int_of_nat_succ(n0);
            let sz = std::mem::size_of::<T>();
            mul_distrib_r(1, int_of_nat(n0), sz);
            mul_nonneg(int_of_nat(n0), sz);
            array__split(p as *u8, sz);
            from_u8s_::<T>(p);
            size_align::<T>();
            align_of_pos::<T>();
            aligned_add_mul(p as usize, 1, sz, std::mem::align_of::<T>());
            u8s_to_array_uninit_nat(p + 1, n0);
            close array_(p, int_of_nat(n), _);
        }
    }
}

lem u8s_to_array_uninit<T>(p: *T, n: usize)
    req (p as *u8)[..n * std::mem::size_of::<T>()] |-?-> ?bs &*&
        0 <= n &*&
        std::mem::size_of::<T>() > 0 &*&
        (p as usize) % std::mem::align_of::<T>() == 0;
    ens p[..n] |-?-> _;
{
    u8s_to_array_uninit_nat(p, nat_of_int(n));
}

lem array_to_u8s_uninit<T>(p: *T, n: usize)
    req p[..n] |-?-> ?vs &*& std::mem::size_of::<T>() > 0;
    ens (p as *u8)[..n * std::mem::size_of::<T>()] |-?-> _ &*&
        (n == 0 || (p as usize) % std::mem::align_of::<T>() == 0);
{
    open array_(p, n, vs);
    if n == 0 {
        close array_(p as *u8, 0, nil);
    } else {
        to_u8s_(p);
        array_to_u8s_uninit(p + 1, n - 1);
        array__join(p as *u8);
    }
}

// ============================================================================
// GCD, Bézout's Identity, Cycle Arithmetic & Array-with-Hole for `ptr_rotate_gcd`
// ============================================================================

fix gcd_fuel(fuel: nat, a: i32, b: i32) -> i32 {
    match fuel {
        zero => a,
        succ(f0) => if b == 0 { a } else { gcd_fuel(f0, b, a % b) }
    }
}

fix gcd_pos(a: i32, b: i32) -> i32 {
    gcd_fuel(nat_of_int(b), a, b)
}

lem mod_sum_zero(a: i32, b: i32, g: i32)
    req 0 <= a &*& 0 <= b &*& 0 < g &*& a % g == 0 &*& b % g == 0;
    ens (a + b) % g == 0;
{
    div_exact_mul(a, g);
    div_exact_mul(b, g);
    mul_distrib_r(a / g, b / g, g);
    div_mul_cancel_r(a / g + b / g, g);
}

lem mod_sub_zero(a: i32, b: i32, g: i32)
    req 0 <= b &*& b <= a &*& 0 < g &*& a % g == 0 &*& b % g == 0;
    ens (a - b) % g == 0;
{
    div_exact_mul(a, g);
    div_exact_mul(b, g);
    mul_distrib_r(a / g, -(b / g), g);
    if a / g < b / g {
        mul_mono_l(a / g + 1, b / g, g);
        assert false;
    }
    div_mul_cancel_r(a / g - b / g, g);
}

lem mod_mul_zero(k: i32, b: i32, g: i32)
    req 0 <= k &*& 0 <= b &*& 0 < g &*& b % g == 0;
    ens (k * b) % g == 0;
{
    div_exact_mul(b, g);
    mul_assoc(k, b / g, g);
    mul_nonneg(k, b / g);
    div_mul_cancel_r(k * (b / g), g);
}

lem bezout_fuel(fuel: nat, a: i32, b: i32) -> pair<i32, i32>
    req 0 <= a &*& 0 <= b &*& a + b > 0 &*& b <= int_of_nat(fuel);
    ens fst(result) * a + snd(result) * b == gcd_fuel(fuel, a, b) &*&
        gcd_fuel(fuel, a, b) > 0 &*&
        a % gcd_fuel(fuel, a, b) == 0 &*&
        b % gcd_fuel(fuel, a, b) == 0;
{
    match fuel {
        zero => {
            int_of_nat_zero();
            assert b == 0;
            div_rem_nonneg_unique(a, a, 1, 0);
            div_rem_nonneg_unique(0, a, 0, 0);
            return pair(1, 0);
        }
        succ(f0) => {
            int_of_nat_succ(f0);
            if b == 0 {
                div_rem_nonneg_unique(a, a, 1, 0);
                div_rem_nonneg_unique(0, a, 0, 0);
                return pair(1, 0);
            } else {
                div_rem_nonneg(a, b);
                let uv = bezout_fuel(f0, b, a % b);
                let u = fst(uv);
                let v = snd(uv);
                let g = gcd_fuel(f0, b, a % b);
                let q = a / b;
                // a == q * b + a % b, so a % b == a - q * b
                // u * b + v * (a - q * b) == v * a + (u - v * q) * b
                mul_distrib_l(v, a, -(q * b));
                mul_assoc(v, q, b);
                mul_distrib_r(u, -(v * q), b);
                assert v * a + (u - v * q) * b == g;
                mul_nonneg(q, b);
                mod_mul_zero(q, b, g);
                mod_sum_zero(q * b, a % b, g);
                return pair(v, u - v * q);
            }
        }
    }
}

lem gcd_bezout_inv(left: i32, right: i32) -> i32
    req 0 < left &*& 0 < right;
    ens gcd_pos(left + right, right) > 0 &*&
        (left + right) % gcd_pos(left + right, right) == 0 &*&
        right % gcd_pos(left + right, right) == 0 &*&
        left % gcd_pos(left + right, right) == 0 &*&
        gcd_pos(left + right, right) <= left &*&
        gcd_pos(left + right, right) <= right &*&
        2 <= (left + right) / gcd_pos(left + right, right) &*&
        1 <= result &*& result < (left + right) / gcd_pos(left + right, right) &*&
        (result * (right / gcd_pos(left + right, right))) % ((left + right) / gcd_pos(left + right, right)) == 1;
{
    let n = left + right;
    let uv = bezout_fuel(nat_of_int(right), n, right);
    let u = fst(uv);
    let v = snd(uv);
    let g = gcd_pos(n, right);
    mod_sub_zero(n, right, g);
    div_exact_pos(left, g);
    div_exact_pos(right, g);
    div_exact_pos(n, g);
    let L = n / g;
    let rp = right / g;
    mul_mono_l(1, left / g, g);
    mul_mono_l(1, right / g, g);
    assert g <= left;
    assert g <= right;
    // u * (L * g) + v * (rp * g) == g  =>  (u * L + v * rp) * g == 1 * g  =>  u * L + v * rp == 1
    mul_assoc(u, L, g);
    mul_assoc(v, rp, g);
    mul_distrib_r(u * L, v * rp, g);
    assert (u * L + v * rp) * g == g;
    if u * L + v * rp > 1 {
        mul_mono_l(2, u * L + v * rp, g);
        assert false;
    }
    if u * L + v * rp < 1 {
        mul_mono_l(u * L + v * rp, 0, g);
        assert false;
    }
    assert u * L + v * rp == 1;
    // Reduce v modulo L to get 0 <= inv_r < L
    div_rem(v, L);
    let qv = v / L;
    let rv = v % L;
    let inv_r = if rv < 0 { rv + L } else { rv };
    let q_adj = if rv < 0 { qv - 1 } else { qv };
    mul_distrib_r(qv, -1, L);
    assert v == q_adj * L + inv_r;
    assert 0 <= inv_r &*& inv_r < L;
    // Now (u + q_adj * rp) * L + inv_r * rp == 1, so inv_r * rp == 1 - (u + q_adj * rp) * L
    mul_distrib_r(q_adj * L, inv_r, rp);
    mul_assoc(q_adj, L, rp);
    mul_comm(L, rp);
    mul_assoc(q_adj, rp, L);
    mul_distrib_r(u, q_adj * rp, L);
    assert (u + q_adj * rp) * L + inv_r * rp == 1;
    mul_nonneg(inv_r, rp);
    // So inv_r * rp == (-(u + q_adj * rp)) * L + 1
    let k = -(u + q_adj * rp);
    mul_comm(k, L);
    div_rem_nonneg_unique(inv_r * rp, L, k, 1);
    if inv_r == 0 {
        mod_small(0, L);
        assert false;
    }
    return inv_r;
}

fix cyc_pos(start: i32, k: i32, n: i32, right: i32) -> i32 {
    (start + k * right) % n
}

fix cyc_idx(idx: i32, start: i32, g: i32, L: i32, inv_r: i32) -> i32 {
    (((idx - start) / g) * inv_r) % L
}

lem cyc_pos_decompose(start: i32, k: i32, n: i32, right: i32, g: i32, L: i32)
    req 0 < g &*& 2 <= L &*& n == L * g &*& right % g == 0 &*& 0 <= right &*&
        0 <= start &*& start < g &*& 0 <= k;
    ens cyc_pos(start, k, n, right) == start + ((k * (right / g)) % L) * g &*&
        cyc_pos(start, k, n, right) % g == start &*&
        0 <= cyc_pos(start, k, n, right) &*& cyc_pos(start, k, n, right) < n;
{
    div_exact_mul(right, g);
    mul_nonneg(k, right);
    let rp = right / g;
    mul_nonneg(k, rp);
    div_rem_nonneg(k * rp, L);
    let q = (k * rp) / L;
    let r = (k * rp) % L;
    // k * right == k * (rp * g) == (k * rp) * g == (q * L + r) * g == q * n + r * g
    mul_assoc(k, rp, g);
    mul_distrib_r(q * L, r, g);
    mul_assoc(q, L, g);
    assert start + k * right == q * n + (start + r * g);
    mul_nonneg(r, g);
    mul_mono_l(r, L - 1, g);
    mul_distrib_r(L, -1, g);
    assert 0 <= start + r * g &*& start + r * g < n;
    mul_comm(q, n);
    div_rem_nonneg_unique(start + k * right, n, q, start + r * g);
    mul_comm(r, g);
    div_rem_nonneg_unique(start + r * g, g, r, start);
}

lem cyc_idx_of_pos(start: i32, k: i32, n: i32, right: i32, g: i32, L: i32, inv_r: i32)
    req 0 < g &*& 2 <= L &*& n == L * g &*& right % g == 0 &*& 0 < right &*&
        0 <= start &*& start < g &*& 0 <= k &*& k < L &*&
        1 <= inv_r &*& inv_r < L &*& (inv_r * (right / g)) % L == 1;
    ens cyc_idx(cyc_pos(start, k, n, right), start, g, L, inv_r) == k;
{
    cyc_pos_decompose(start, k, n, right, g, L);
    let rp = right / g;
    div_exact_pos(right, g);
    mul_nonneg(k, rp);
    let r = (k * rp) % L;
    div_rem_nonneg(k * rp, L);
    div_mul_cancel_r(r, g);
    assert (cyc_pos(start, k, n, right) - start) / g == r;
    // (r * inv_r) % L == ((k * rp) * inv_r) % L == (k * (inv_r * rp)) % L == (k * 1) % L == k
    mod_mul_l(k * rp, inv_r, L);
    mul_assoc(k, rp, inv_r);
    mul_comm(rp, inv_r);
    mul_nonneg(inv_r, rp);
    mod_mul_r(k, inv_r * rp, L);
    mod_small(k, L);
}

lem cyc_pos_step(start: i32, k: i32, left: i32, right: i32)
    req 0 < left &*& 0 < right &*& 0 <= start &*& start < left + right &*& 0 <= k;
    ens cyc_pos(start, k + 1, left + right, right) ==
        (if cyc_pos(start, k, left + right, right) >= left {
            cyc_pos(start, k, left + right, right) - left
        } else {
            cyc_pos(start, k, left + right, right) + right
        });
{
    let n = left + right;
    mul_nonneg(k, right);
    div_rem_nonneg(start + k * right, n);
    let cur = cyc_pos(start, k, n, right);
    mul_distrib_r(k, 1, right);
    assert start + (k + 1) * right == (start + k * right) + right;
    mod_add_l(start + k * right, right, n);
    assert cyc_pos(start, k + 1, n, right) == (cur + right) % n;
    if cur >= left {
        mod_sub_self(cur + right, n);
    } else {
        mod_small(cur + right, n);
    }
}

lem cyc_pos_wrap_L(start: i32, n: i32, right: i32, g: i32, L: i32)
    req 0 < g &*& 2 <= L &*& n == L * g &*& right % g == 0 &*& 0 < right &*&
        0 <= start &*& start < g;
    ens cyc_pos(start, L, n, right) == start;
{
    cyc_pos_decompose(start, L, n, right, g, L);
    div_exact_pos(right, g);
    mul_comm(L, right / g);
    div_mul_cancel_r(right / g, L);
}

lem cyc_pos_prev_is_left_shift(start: i32, k: i32, left: i32, right: i32)
    req 0 < left &*& 0 < right &*& 0 <= start &*& start < left + right &*& 1 <= k;
    ens (cyc_pos(start, k, left + right, right) + left) % (left + right) ==
        cyc_pos(start, k - 1, left + right, right);
{
    let n = left + right;
    mul_nonneg(k - 1, right);
    mul_nonneg(k, right);
    mod_add_l(start + k * right, left, n);
    mul_distrib_r(k - 1, 1, right);
    assert (start + k * right) + left == (start + (k - 1) * right) + 1 * n;
    mod_add_mul(start + (k - 1) * right, 1, n);
}

lem cyc_pos_of_inv_r_is_g(n: i32, right: i32, g: i32, L: i32, inv_r: i32)
    req 0 < g &*& 2 <= L &*& n == L * g &*& right % g == 0 &*& 0 < right &*&
        1 <= inv_r &*& inv_r < L &*& (inv_r * (right / g)) % L == 1;
    ens cyc_pos(0, inv_r, n, right) == g;
{
    cyc_pos_decompose(0, inv_r, n, right, g, L);
}

// List update + extensionality + per-index GCD array invariant

fix list_set<T>(i: i32, v: T, xs: list<T>) -> list<T> {
    match xs {
        nil => nil,
        cons(h, t) => if i == 0 { cons(v, t) } else { cons(h, list_set(i - 1, v, t)) }
    }
}

lem_auto(length(list_set(i, v, xs))) length_list_set<T: ?Sized>(i: i32, v: T, xs: list<T>)
    req true;
    ens length(list_set(i, v, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i != 0 {
                length_list_set(i - 1, v, t);
            }
        }
    }
}

lem nth_list_set<T>(i: i32, j: i32, v: T, xs: list<T>)
    req 0 <= i &*& i < length(xs) &*& 0 <= j &*& j < length(xs);
    ens nth(j, list_set(i, v, xs)) == (if j == i { v } else { nth(j, xs) });
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i == 0 {
                if j == 0 {} else {}
            } else {
                if j == 0 {} else {
                    nth_list_set(i - 1, j - 1, v, t);
                }
            }
        }
    }
}

lem list_set_take_drop<T>(i: i32, v: T, xs: list<T>)
    req 0 <= i &*& i < length(xs);
    ens list_set(i, v, xs) == append(take(i, xs), cons(v, drop(i + 1, xs)));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if i > 0 {
                list_set_take_drop(i - 1, v, t);
            }
        }
    }
}

fix gcd_slot_ok<T>(
    xs: list<T>, cur: list<T>, start: i32, k: i32,
    left: i32, right: i32, g: i32, L: i32, inv_r: i32, idx: i32
) -> bool {
    if idx % g < start {
        nth(idx, cur) == nth((idx + left) % (left + right), xs)
    } else if idx % g > start {
        nth(idx, cur) == nth(idx, xs)
    } else {
        if cyc_idx(idx, start, g, L, inv_r) == 0 {
            if k == 0 {
                nth(idx, cur) == nth(idx, xs)
            } else {
                true
            }
        } else if cyc_idx(idx, start, g, L, inv_r) < k {
            nth(idx, cur) == nth((idx + left) % (left + right), xs)
        } else {
            nth(idx, cur) == nth(idx, xs)
        }
    }
}

fix gcd_range_ok<T>(
    xs: list<T>, cur: list<T>, start: i32, k: i32,
    left: i32, right: i32, g: i32, L: i32, inv_r: i32, cnt: nat
) -> bool {
    match cnt {
        zero => true,
        succ(cnt0) =>
            gcd_slot_ok(xs, cur, start, k, left, right, g, L, inv_r, int_of_nat(cnt0)) &&
            gcd_range_ok(xs, cur, start, k, left, right, g, L, inv_r, cnt0)
    }
}

lem gcd_range_ok_get<T>(
    xs: list<T>, cur: list<T>, start: i32, k: i32,
    left: i32, right: i32, g: i32, L: i32, inv_r: i32, cnt: nat, idx: i32
)
    req gcd_range_ok(xs, cur, start, k, left, right, g, L, inv_r, cnt) == true &*&
        0 <= idx &*& idx < int_of_nat(cnt);
    ens gcd_slot_ok(xs, cur, start, k, left, right, g, L, inv_r, idx) == true;
{
    match cnt {
        zero => {}
        succ(cnt0) => {
            int_of_nat_succ(cnt0);
            if idx == int_of_nat(cnt0) {
            } else {
                gcd_range_ok_get(xs, cur, start, k, left, right, g, L, inv_r, cnt0, idx);
            }
        }
    }
}

lem gcd_range_ok_init<T>(xs: list<T>, left: i32, right: i32, g: i32, L: i32, inv_r: i32, cnt: nat)
    req 0 < g &*& 2 <= L &*& 0 <= inv_r;
    ens gcd_range_ok(xs, xs, 0, 1, left, right, g, L, inv_r, cnt) == true;
{
    match cnt {
        zero => { int_of_nat_zero(); }
        succ(cnt0) => {
            int_of_nat_succ(cnt0);
            let idx = int_of_nat(cnt0);
            div_rem_nonneg(idx, g);
            if idx % g == 0 {
                mul_nonneg(idx / g, inv_r);
                div_rem_nonneg((idx / g) * inv_r, L);
            }
            gcd_range_ok_init(xs, left, right, g, L, inv_r, cnt0);
        }
    }
}

lem gcd_range_ok_step<T>(
    xs: list<T>, cur: list<T>, start: i32, k: i32,
    left: i32, right: i32, g: i32, L: i32, inv_r: i32,
    pos_i: i32, new_val: T, cnt: nat
)
    req gcd_range_ok(xs, cur, start, k, left, right, g, L, inv_r, cnt) == true &*&
        0 < left &*& 0 < right &*& 0 < g &*& 2 <= L &*& left + right == L * g &*&
        right % g == 0 &*& 0 <= start &*& start < g &*& 1 <= k &*& k < L &*&
        1 <= inv_r &*& inv_r < L &*& (inv_r * (right / g)) % L == 1 &*&
        pos_i == cyc_pos(start, k, left + right, right) &*&
        new_val == nth((pos_i + left) % (left + right), xs) &*&
        length(cur) == left + right &*&
        int_of_nat(cnt) <= left + right;
    ens gcd_range_ok(xs, list_set(pos_i, new_val, cur), start, k + 1, left, right, g, L, inv_r, cnt) == true;
{
    match cnt {
        zero => {}
        succ(cnt0) => {
            let idx = int_of_nat(cnt0);
            int_of_nat_succ(cnt0);
            let n = left + right;
            cyc_pos_decompose(start, k, n, right, g, L);
            cyc_idx_of_pos(start, k, n, right, g, L, inv_r);
            nth_list_set(pos_i, idx, new_val, cur);
            if idx == pos_i {
                assert idx % g == start;
                assert cyc_idx(idx, start, g, L, inv_r) == k;
            } else {
                // If idx % g == start, could cyc_idx(idx) == k? No, cyc_idx is injective on mod-g class!
                if idx % g == start {
                    div_rem_nonneg(idx, g);
                    // idx == q * g + start, so (idx - start) / g == q < L
                    let q = idx / g;
                    assert idx - start == q * g;
                    div_mul_cancel_r(q, g);
                    if q >= L {
                        mul_mono_l(L, q, g);
                        assert false;
                    }
                    let m = cyc_idx(idx, start, g, L, inv_r);
                    mul_nonneg(q, inv_r);
                    div_rem_nonneg(q * inv_r, L);
                    if m == k {
                        // Show idx == cyc_pos(start, k, n, right) => contradiction!
                        // (q * inv_r) % L == k ==> ((q * inv_r) * rp) % L == (k * rp) % L
                        // ==> (q * (inv_r * rp)) % L == (k * rp) % L ==> q % L == (k * rp) % L
                        div_exact_pos(right, g);
                        let rp = right / g;
                        mod_mul_l(q * inv_r, rp, L);
                        mul_assoc(q, inv_r, rp);
                        mul_nonneg(inv_r, rp);
                        mod_mul_r(q, inv_r * rp, L);
                        mod_small(q, L);
                        assert false;
                    }
                }
            }
            gcd_range_ok_step(xs, cur, start, k, left, right, g, L, inv_r, pos_i, new_val, cnt0);
        }
    }
}

lem gcd_range_ok_open_hole<T>(
    xs: list<T>, cur: list<T>, start: i32,
    left: i32, right: i32, g: i32, L: i32, inv_r: i32, cnt: nat
)
    req gcd_range_ok(xs, cur, start, 0, left, right, g, L, inv_r, cnt) == true &*&
        0 < g &*& 2 <= L &*& 0 <= start &*& start < g &*& 0 <= inv_r;
    ens gcd_range_ok(xs, cur, start, 1, left, right, g, L, inv_r, cnt) == true;
{
    match cnt {
        zero => {}
        succ(cnt0) => {
            let idx = int_of_nat(cnt0);
            int_of_nat_succ(cnt0);
            div_rem_nonneg(idx, g);
            if idx % g == start {
                let q = idx / g;
                assert idx - start == q * g;
                div_mul_cancel_r(q, g);
                mul_nonneg(q, inv_r);
                div_rem_nonneg(q * inv_r, L);
            }
            gcd_range_ok_open_hole(xs, cur, start, left, right, g, L, inv_r, cnt0);
        }
    }
}

lem gcd_range_ok_close_cycle<T>(
    xs: list<T>, cur: list<T>, start: i32,
    left: i32, right: i32, g: i32, L: i32, inv_r: i32,
    new_val: T, cnt: nat
)
    req gcd_range_ok(xs, cur, start, L, left, right, g, L, inv_r, cnt) == true &*&
        0 < left &*& 0 < right &*& 0 < g &*& 2 <= L &*& left + right == L * g &*&
        right % g == 0 &*& 0 <= start &*& start < g &*&
        1 <= inv_r &*& inv_r < L &*& (inv_r * (right / g)) % L == 1 &*&
        new_val == nth((start + left) % (left + right), xs) &*&
        length(cur) == left + right &*&
        int_of_nat(cnt) <= left + right;
    ens gcd_range_ok(xs, list_set(start, new_val, cur), start + 1, 0, left, right, g, L, inv_r, cnt) == true;
{
    match cnt {
        zero => {}
        succ(cnt0) => {
            let idx = int_of_nat(cnt0);
            int_of_nat_succ(cnt0);
            let n = left + right;
            mul_mono_l(1, L, g);
            assert start < n;
            nth_list_set(start, idx, new_val, cur);
            div_rem_nonneg(idx, g);
            if idx == start {
                mod_small(start, g);
                assert idx % g == start;
            } else if idx % g == start {
                let q = idx / g;
                assert idx - start == q * g;
                div_mul_cancel_r(q, g);
                if q >= L {
                    mul_mono_l(L, q, g);
                    assert false;
                }
                if q == 0 {
                    assert false;
                }
                mul_nonneg(q, inv_r);
                div_rem_nonneg(q * inv_r, L);
                let m = cyc_idx(idx, start, g, L, inv_r);
                if m == 0 {
                    div_exact_pos(right, g);
                    let rp = right / g;
                    mod_mul_l(q * inv_r, rp, L);
                    mul_assoc(q, inv_r, rp);
                    mul_nonneg(inv_r, rp);
                    mod_mul_r(q, inv_r * rp, L);
                    mod_small(q, L);
                    mod_small(0, L);
                    assert false;
                }
                assert 0 < m &*& m < L;
            } else if idx % g == start + 1 {
                div_rem_nonneg(idx, g);
                let q = idx / g;
                assert idx - (start + 1) == q * g;
                div_mul_cancel_r(q, g);
                mul_nonneg(q, inv_r);
                div_rem_nonneg(q * inv_r, L);
            }
            gcd_range_ok_close_cycle(xs, cur, start, left, right, g, L, inv_r, new_val, cnt0);
        }
    }
}

lem list_eq_from_nth_nat<T>(rem: nat, xs: list<T>, ys: list<T>, k: i32, left: i32, right: i32, orig: list<T>, g: i32, L: i32, inv_r: i32)
    req length(xs) == length(ys) &*& 0 <= k &*& k + int_of_nat(rem) == length(xs) &*&
        length(orig) == left + right &*& 0 < left &*& 0 < right &*& 0 < g &*&
        length(xs) == left + right &*&
        ys == rotate_list(left, orig) &*&
        gcd_range_ok(orig, xs, g, 0, left, right, g, L, inv_r, nat_of_int(left + right)) == true;
    ens drop(k, xs) == drop(k, ys);
{
    match rem {
        zero => {
            int_of_nat_zero();
        }
        succ(rem0) => {
            int_of_nat_succ(rem0);
            drop_n_plus_one(k, xs);
            drop_n_plus_one(k, ys);
            gcd_range_ok_get(orig, xs, g, 0, left, right, g, L, inv_r, nat_of_int(left + right), k);
            div_rem_nonneg(k, g);
            assert k % g < g;
            rotate_list_index_spec(left, right, orig, k);
            assert nth(k, xs) == nth(k, ys);
            list_eq_from_nth_nat(rem0, xs, ys, k + 1, left, right, orig, g, L, inv_r);
        }
    }
}

lem list_eq_from_nth<T>(xs: list<T>, ys: list<T>, k: i32, left: i32, right: i32, orig: list<T>, g: i32, L: i32, inv_r: i32)
    req length(xs) == length(ys) &*& 0 <= k &*& k <= length(xs) &*&
        length(orig) == left + right &*& 0 < left &*& 0 < right &*& 0 < g &*&
        length(xs) == left + right &*&
        ys == rotate_list(left, orig) &*&
        gcd_range_ok(orig, xs, g, 0, left, right, g, L, inv_r, nat_of_int(left + right)) == true;
    ens drop(k, xs) == drop(k, ys);
{
    list_eq_from_nth_nat(nat_of_int(length(xs) - k), xs, ys, k, left, right, orig, g, L, inv_r);
}

pred array_with_hole<T>(p: *T, n: usize, hole: usize, xs: list<T>) =
    0 <= hole &*& hole < n &*& length(xs) == n &*&
    p[..hole] |-> take(hole, xs) &*&
    *(p + hole) |-?-> _ &*&
    (p + hole + 1)[..n - hole - 1] |-> drop(hole + 1, xs);

lem array_open_hole<T>(p: *T, n: usize, hole: usize)
    req p[..n] |-> ?xs &*& 0 <= hole &*& hole < n;
    ens p[..hole] |-> take(hole, xs) &*& *(p + hole) |-> nth(hole, xs) &*&
        (p + hole + 1)[..n - hole - 1] |-> drop(hole + 1, xs);
{
    array_split(p, hole);
    open array(p + hole, n - hole, drop(hole, xs));
    drop_n_plus_one(hole, xs);
}

lem array_close_hole<T>(p: *T, n: usize, hole: usize, v: T, xs: list<T>)
    req p[..hole] |-> take(hole, xs) &*& *(p + hole) |-> v &*&
        (p + hole + 1)[..n - hole - 1] |-> drop(hole + 1, xs) &*&
        0 <= hole &*& hole < n &*& length(xs) == n;
    ens p[..n] |-> list_set(hole, v, xs);
{
    close array(p + hole, n - hole, cons(v, drop(hole + 1, xs)));
    array_join(p);
    list_set_take_drop(hole, v, xs);
}

lem array_with_hole_extract<T>(p: *T, n: usize, hole: usize, idx: usize)
    req array_with_hole(p, n, hole, ?xs) &*& 0 <= idx &*& idx < n &*& idx != hole;
    ens length(xs) == n &*& *(p + idx) |-> nth(idx, xs) &*&
        if idx < hole {
            p[..idx] |-> take(idx, xs) &*&
            (p + idx + 1)[..hole - idx - 1] |-> take(hole - idx - 1, drop(idx + 1, xs)) &*&
            *(p + hole) |-?-> _ &*&
            (p + hole + 1)[..n - hole - 1] |-> drop(hole + 1, xs)
        } else {
            p[..hole] |-> take(hole, xs) &*&
            *(p + hole) |-?-> _ &*&
            (p + hole + 1)[..idx - hole - 1] |-> take(idx - hole - 1, drop(hole + 1, xs)) &*&
            (p + idx + 1)[..n - idx - 1] |-> drop(idx + 1, xs)
        };
{
    open array_with_hole(p, n, hole, xs);
    if idx < hole {
        array_split(p, idx);
        take_take(idx, hole, xs);
        drop_take(idx, hole, xs);
        open array(p + idx, hole - idx, take(hole - idx, drop(idx, xs)));
        drop_n_plus_one(idx, xs);
    } else {
        let off = idx - hole - 1;
        array_split(p + hole + 1, off);
        drop_drop(off, hole + 1, xs);
        open array(p + idx, n - idx, drop(idx, xs));
        drop_n_plus_one(idx, xs);
    }
}

lem drop_append_mid<T>(a: i32, b: i32, v: T, xs: list<T>)
    req 0 <= a &*& a <= b &*& b < length(xs);
    ens drop(a, append(take(b, xs), cons(v, drop(b + 1, xs)))) ==
        append(take(b - a, drop(a, xs)), cons(v, drop(b + 1, xs)));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if a > 0 {
                drop_append_mid(a - 1, b - 1, v, t);
            }
        }
    }
}

lem array_with_hole_put<T>(p: *T, n: usize, hole: usize, idx: usize, v: T, xs: list<T>)
    req 0 <= hole &*& hole < n &*& 0 <= idx &*& idx < n &*& idx != hole &*& length(xs) == n &*&
        *(p + idx) |-> v &*&
        if idx < hole {
            p[..idx] |-> take(idx, xs) &*&
            (p + idx + 1)[..hole - idx - 1] |-> take(hole - idx - 1, drop(idx + 1, xs)) &*&
            *(p + hole) |-?-> _ &*&
            (p + hole + 1)[..n - hole - 1] |-> drop(hole + 1, xs)
        } else {
            p[..hole] |-> take(hole, xs) &*&
            *(p + hole) |-?-> _ &*&
            (p + hole + 1)[..idx - hole - 1] |-> take(idx - hole - 1, drop(hole + 1, xs)) &*&
            (p + idx + 1)[..n - idx - 1] |-> drop(idx + 1, xs)
        };
    ens array_with_hole(p, n, hole, list_set(idx, v, xs));
{
    let xs1 = list_set(idx, v, xs);
    list_set_take_drop(idx, v, xs);
    if idx < hole {
        close array(p + idx, hole - idx, cons(v, take(hole - idx - 1, drop(idx + 1, xs))));
        array_join(p);
        // Show append(take(idx, xs), cons(v, take(hole - idx - 1, drop(idx + 1, xs)))) == take(hole, xs1)
        // and drop(hole + 1, xs) == drop(hole + 1, xs1)
        take_append(hole, take(idx, xs), cons(v, drop(idx + 1, xs)));
        drop_append(hole + 1, take(idx, xs), cons(v, drop(idx + 1, xs)));
        drop_drop(hole - idx, idx + 1, xs);
        close array_with_hole(p, n, hole, xs1);
    } else {
        close array(p + idx, n - idx, cons(v, drop(idx + 1, xs)));
        array_join(p + hole + 1);
        take_append_l(hole, take(idx, xs), cons(v, drop(idx + 1, xs)));
        take_take(hole, idx, xs);
        drop_append_mid(hole + 1, idx, v, xs);
        close array_with_hole(p, n, hole, xs1);
    }
}

@*/

const fn size_of_buf__VeriFast_wrapper() -> usize
//@ req true;
//@ ens result == 32 * std::mem::size_of::<usize>();
//@ on_unwind_ens false;
//@ assume_correct
{
    size_of::<BufType>()
}

const fn size_of_4_usizes__VeriFast_wrapper() -> usize
//@ req true;
//@ ens result == 4 * std::mem::size_of::<usize>();
//@ on_unwind_ens false;
//@ assume_correct
{
    size_of::<[usize; 4]>()
}

const unsafe fn maybe_uninit_uninit__VeriFast_wrapper<T>() -> MaybeUninit<T>
//@ req true;
//@ ens result == std::mem::MaybeUninit::uninit();
//@ on_unwind_ens false;
//@ assume_correct
{
    MaybeUninit::<T>::uninit()
}

const unsafe fn maybe_uninit_as_mut_ptr__VeriFast_wrapper<T>(m: &mut MaybeUninit<T>) -> *mut T
//@ req *m |-> ?v;
//@ ens *m |-> v &*& result == m as *mut T;
//@ on_unwind_ens false;
//@ assume_correct
{
    m.as_mut_ptr()
}

const unsafe fn ptr_replace__VeriFast_wrapper<T>(p: *mut T, src: T) -> T
//@ req *p |-> ?v;
//@ ens *p |-> src &*& result == v;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { p.replace(src) }
}

const unsafe fn ptr_swap_nonoverlapping__VeriFast_wrapper<T>(x: *mut T, y: *mut T, count: usize)
//@ req x[..count] |-> ?xs &*& y[..count] |-> ?ys;
//@ ens x[..count] |-> ys &*& y[..count] |-> xs;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::swap_nonoverlapping(x, y, count) }
}

/// Rotates the range `[mid-left, mid+right)` such that the element at `mid` becomes the first
/// element. Equivalently, rotates the range `left` elements to the left or `right` elements to the
/// right.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
#[inline]
pub(super) const unsafe fn ptr_rotate<T>(left: usize, mid: *mut T, right: usize)
//@ req left + right <= usize::MAX &*& (mid - left)[..left + right] |-> ?xs;
//@ ens (mid - left)[..left + right] |-> rotate_list(left, xs);
//@ on_unwind_ens false;
{
    if T::IS_ZST {
        //@ zst_array_rotate_noop(mid - left, left, right);
        return;
    }
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    // abort early if the rotate is a no-op
    if (left == 0) || (right == 0) {
        /*@
        if left == 0 {
            rotate_list_0(xs);
        } else {
            rotate_list_len(xs);
        }
        @*/
        return;
    }

    // For huge slices, GCD has poor locality because it jumps by large element-sized
    // strides and carries a large temporary. Since rotation only permutes raw storage,
    // a large element whose size/alignment permits it can instead be viewed as multiple
    // `MaybeUninit<usize>` words. This makes dispatch choose the contiguous swap algorithm,
    // which has much better cache/TLB locality.
    if !cfg!(feature = "optimize_for_size")
        && size_of::<T>() > size_of_4_usizes__VeriFast_wrapper()
        && size_of::<T>() % size_of::<usize>() == 0
        && align_of::<T>() >= align_of::<usize>()
    {
        let ratio = size_of::<T>() / size_of::<usize>();
        //@ let sz_t = std::mem::size_of::<T>();
        //@ let sz_u = std::mem::size_of::<usize>();
        //@ div_exact_pos(sz_t, sz_u);
        //@ assert ratio * sz_u == sz_t;
        //@ assert 0 < ratio;
        //@ assert (left + right) * sz_t <= isize::MAX;
        //@ mul_distrib_r(left, right, sz_t);
        //@ mul_nonneg(left, sz_t);
        //@ mul_nonneg(right, sz_t);
        //@ mul_assoc(left, ratio, sz_u);
        //@ mul_assoc(right, ratio, sz_u);
        //@ mul_mono_r(left * ratio, 1, sz_u);
        //@ mul_mono_r(right * ratio, 1, sz_u);
        //@ mul_pos(left, ratio);
        //@ mul_pos(right, ratio);
        //@ mul_distrib_r(left, right, ratio);
        //@ rotate_axioms::array_to_maybe_uninit_words::<T, std::mem::MaybeUninit<usize>>(mid - left, left + right);
        //@ ptr_cast_thin_sub::<T, std::mem::MaybeUninit<usize>>(mid, left, ratio);

        // SAFETY: this covers exactly the same bytes as `[mid-left, mid+right)` because
        // `ratio * size_of::<usize>() == size_of::<T>()`. The check above guarantees
        // `mid` is aligned for `usize`, and preserving the total byte length introduces
        // no new overflow.
        unsafe { ptr_rotate_dispatch(left * ratio, mid as *mut MaybeUninit<usize>, right * ratio) }
        //@ rotate_elems_to_words::<T, std::mem::MaybeUninit<usize>>(left, xs);
        //@ rotate_axioms::maybe_uninit_words_to_array::<T, std::mem::MaybeUninit<usize>>(mid - left, left + right, rotate_list(left, xs));
    } else {
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_dispatch(left, mid, right) }
    }
}

/// Chooses between the three rotation algorithms. See the algorithm docs below.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
//@ // Side conditions (satisfied by sole caller `ptr_rotate`): `size_of::<T>() > 0`, `left > 0`, `right > 0`.
#[inline]
const unsafe fn ptr_rotate_dispatch<T>(left: usize, mid: *mut T, right: usize)
//@ req std::mem::size_of::<T>() > 0 &*& left > 0 &*& right > 0 &*& (mid - left)[..left + right] |-> ?xs;
//@ ens (mid - left)[..left + right] |-> rotate_list(left, xs);
//@ on_unwind_ens false;
{
    /*@
    mul_mono_r(left + right, 1, std::mem::size_of::<T>());
    @*/
    // `T` is not a zero-sized type, so it's okay to divide by its size.
    if !cfg!(feature = "optimize_for_size")
        // FIXME(const-hack): Use cmp::min when available in const
        && const_min(left, right) <= size_of_buf__VeriFast_wrapper() / size_of::<T>()
    {
        /*@
        div_mul_le(if left <= right { left } else { right }, 32 * std::mem::size_of::<usize>(), std::mem::size_of::<T>());
        @*/
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_memmove(left, mid, right) };
    } else if !cfg!(feature = "optimize_for_size")
        && ((left + right < 24) || (size_of::<T>() > size_of_4_usizes__VeriFast_wrapper()))
    {
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_gcd(left, mid, right) }
    } else {
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_swap(left, mid, right) }
    }
}

/// Algorithm 1 is used if `min(left, right)` is small enough to fit onto a stack buffer. The
/// `min(left, right)` elements are copied onto the buffer, `memmove` is applied to the others, and
/// the ones on the buffer are moved back into the hole on the opposite side of where they
/// originated.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
//@ // Side conditions (satisfied by callers `ptr_rotate_dispatch` and `ptr_rotate_swap`):
//@ // `size_of::<T>() > 0`, `left > 0`, `right > 0`, and `min(left, right) * size_of::<T>() <= size_of::<BufType>()`.
#[inline]
const unsafe fn ptr_rotate_memmove<T>(left: usize, mid: *mut T, right: usize)
/*@
req std::mem::size_of::<T>() > 0 &*& left > 0 &*& right > 0 &*&
    (if left <= right { left } else { right }) * std::mem::size_of::<T>() <= 32 * std::mem::size_of::<usize>() &*&
    (mid - left)[..left + right] |-> ?xs;
@*/
//@ ens (mid - left)[..left + right] |-> rotate_list(left, xs);
//@ on_unwind_ens false;
{
    //@ mul_mono_r(left + right, 1, std::mem::size_of::<T>());
    //@ ptr_within_limits_between(mid - left, right, left + right);
    // The `[T; 0]` here is to ensure this is appropriately aligned for T
    let mut rawarray = unsafe { maybe_uninit_uninit__VeriFast_wrapper::<(BufType, [T; 0])>() };
    let buf = unsafe { maybe_uninit_as_mut_ptr__VeriFast_wrapper(&mut rawarray) } as *mut T;
    // SAFETY: `mid-left <= mid-left+right < mid+right`
    let dim = unsafe { mid.sub(left).add(right) };
    if left <= right {
        //@ std::mem::open_MaybeUninit(&rawarray);
        //@ rotate_axioms::buf_tuple_to_array_::<T>(&rawarray as *([usize; 32], [T; 0]), left);
        //@ array_split(mid - left, left);
        // SAFETY:
        //
        // 1) The `if` condition about the sizes ensures `[mid-left; left]` will fit in
        //    `buf` without overflow and `buf` was created just above and so cannot be
        //    overlapped with any value of `[mid-left; left]`
        // 2) [mid-left, mid+right) are all valid for reading and writing and we don't care
        //    about overlaps here.
        // 3) The `if` condition about `left <= right` ensures writing `left` elements to
        //    `dim = mid-left+right` is valid because:
        //    - `buf` is valid and `left` elements were written in it in 1)
        //    - `dim+left = mid-left+right+left = mid+right` and we write `[dim, dim+left)`
        unsafe {
            // 1)
            ptr::copy_nonoverlapping(mid.sub(left), buf, left);
            //@ array_to_array_(mid - left);
            //@ array_to_u8s_uninit(mid - left, left);
            //@ array_to_u8s_exact(mid, right);
            //@ close exists::<option<isize>>(some(-left));
            // 2)
            ptr::copy(mid, mid.sub(left), right);
            //@ size_align::<T>();
            //@ align_of_pos::<T>();
            //@ aligned_add_mul((mid - left) as usize, right, std::mem::size_of::<T>(), std::mem::align_of::<T>());
            //@ u8s_to_array_exact(mid - left, right, drop(left, xs));
            //@ u8s_to_array_uninit(dim, left);
            // 3)
            ptr::copy_nonoverlapping(buf, dim, left);
        }
        //@ array_join(mid - left);
        //@ array_to_array_(buf);
        //@ rotate_axioms::array__to_buf_tuple::<T>(&rawarray as *([usize; 32], [T; 0]), left);
        //@ std::mem::close_MaybeUninit_(&rawarray);
    } else {
        //@ std::mem::open_MaybeUninit(&rawarray);
        //@ rotate_axioms::buf_tuple_to_array_::<T>(&rawarray as *([usize; 32], [T; 0]), right);
        //@ array_split(mid - left, left);
        // SAFETY: same reasoning as above but with `left` and `right` reversed
        unsafe {
            ptr::copy_nonoverlapping(mid, buf, right);
            //@ array_to_array_(mid);
            //@ array_to_u8s_uninit(mid, right);
            //@ array_to_u8s_exact(mid - left, left);
            //@ close exists::<option<isize>>(some(right));
            ptr::copy(mid.sub(left), dim, left);
            //@ size_align::<T>();
            //@ align_of_pos::<T>();
            //@ aligned_add_mul((mid - left) as usize, right, std::mem::size_of::<T>(), std::mem::align_of::<T>());
            //@ u8s_to_array_exact(dim, left, take(left, xs));
            //@ u8s_to_array_uninit(mid - left, right);
            ptr::copy_nonoverlapping(buf, mid.sub(left), right);
        }
        //@ array_join(mid - left);
        //@ array_to_array_(buf);
        //@ rotate_axioms::array__to_buf_tuple::<T>(&rawarray as *([usize; 32], [T; 0]), right);
        //@ std::mem::close_MaybeUninit_(&rawarray);
    }
}

/// Algorithm 2 is used for small values of `left + right` or for large `T`. The elements
/// are moved into their final positions one at a time starting at `mid - left` and advancing by
/// `right` steps modulo `left + right`, such that only one temporary is needed. Eventually, we
/// arrive back at `mid - left`. However, if `gcd(left + right, right)` is not 1, the above steps
/// skipped over elements. For example:
/// ```text
/// left = 10, right = 6
/// the `^` indicates an element in its final place
/// 6 7 8 9 10 11 12 13 14 15 . 0 1 2 3 4 5
/// after using one step of the above algorithm (The X will be overwritten at the end of the round,
/// and 12 is stored in a temporary):
/// X 7 8 9 10 11 6 13 14 15 . 0 1 12 3 4 5
///               ^
/// after using another step (now 2 is in the temporary):
/// X 7 8 9 10 11 6 13 14 15 . 0 1 12 3 4 5
///               ^                 ^
/// after the third step (the steps wrap around, and 8 is in the temporary):
/// X 7 2 9 10 11 6 13 14 15 . 0 1 12 3 4 5
///     ^         ^                 ^
/// after 7 more steps, the round ends with the temporary 0 getting put in the X:
/// 0 7 2 9 4 11 6 13 8 15 . 10 1 12 3 14 5
/// ^   ^   ^    ^    ^       ^    ^    ^
/// ```
/// Fortunately, the number of skipped over elements between finalized elements is always equal, so
/// we can just offset our starting position and do more rounds (the total number of rounds is the
/// `gcd(left + right, right)` value). The end result is that all elements are finalized once and
/// only once.
///
/// Algorithm 2 can be vectorized by chunking and performing many rounds at once, but there are too
/// few rounds on average until `left + right` is enormous, and the worst case of a single
/// round is always there.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
//@ // Side conditions (satisfied by sole caller `ptr_rotate_dispatch`): `size_of::<T>() > 0`, `left > 0`, `right > 0`.
#[inline]
const unsafe fn ptr_rotate_gcd<T>(left: usize, mid: *mut T, right: usize)
//@ req std::mem::size_of::<T>() > 0 &*& left > 0 &*& right > 0 &*& (mid - left)[..left + right] |-> ?xs;
//@ ens (mid - left)[..left + right] |-> rotate_list(left, xs);
//@ on_unwind_ens false;
{
    //@ let n = left + right;
    //@ mul_mono_r(n, 1, std::mem::size_of::<T>());
    //@ let inv_r = gcd_bezout_inv(left, right);
    //@ let g = gcd_pos(n, right);
    //@ let L = n / g;
    //@ div_exact_pos(n, g);
    //@ div_exact_pos(right, g);
    //@ div_exact_pos(left, g);
    //@ gcd_range_ok_init(xs, left, right, g, L, inv_r, nat_of_int(n));
    // Algorithm 2
    // SAFETY: callers must ensure `mid - left` is valid for reading and writing.
    let x = unsafe { mid.sub(left) };
    // beginning of first round
    //@ array_open_hole(x, n, 0);
    // SAFETY: see previous comment.
    let mut tmp: T = unsafe { x.read() };
    //@ close array_with_hole(x, n, 0, xs);
    let mut i = right;
    // `gcd` can be found before hand by calculating `gcd(left + right, right)`,
    // but it is faster to do one loop which calculates the gcd as a side effect, then
    // doing the rest of the chunk
    let mut gcd = right;
    //@ mod_small(right, n);
    //@ mod_small(0, n);
    /*@
    if inv_r == 1 {
        cyc_pos_of_inv_r_is_g(n, right, g, L, inv_r);
    }
    @*/
    //@ close exists::<i32>(1);
    loop {
        /*@
        inv exists::<i32>(?k) &*&
            1 <= k &*& k < L &*&
            (inv_r * (right / g)) % L == 1 &*&
            i == cyc_pos(0, k, n, right) &*&
            0 < gcd &*& gcd <= right &*& gcd % g == 0 &*&
            (k < inv_r || gcd <= g) &*&
            array_with_hole(x, n, 0, ?cur) &*&
            tmp == nth(cyc_pos(0, k - 1, n, right), xs) &*&
            gcd_range_ok(xs, cur, 0, k, left, right, g, L, inv_r, nat_of_int(n)) == true;
        @*/
        //@ cyc_pos_decompose(0, k, n, right, g, L);
        //@ cyc_idx_of_pos(0, k, n, right, g, L, inv_r);
        /*@
        if i == 0 {
            cyc_idx_of_pos(0, 0, n, right, g, L, inv_r);
            assert false;
        }
        @*/
        //@ gcd_range_ok_get(xs, cur, 0, k, left, right, g, L, inv_r, nat_of_int(n), i);
        //@ array_with_hole_extract(x, n, 0, i);
        // SAFETY: see [long-safety-expl]
        tmp = unsafe { ptr_replace__VeriFast_wrapper(x.add(i), tmp) };
        //@ cyc_pos_prev_is_left_shift(0, k, left, right);
        //@ array_with_hole_put(x, n, 0, i, nth((i + left) % n, xs), cur);
        //@ gcd_range_ok_step(xs, cur, 0, k, left, right, g, L, inv_r, i, nth((i + left) % n, xs), nat_of_int(n));
        //@ cyc_pos_step(0, k, left, right);
        if i >= left {
            i -= left;
            if i == 0 {
                /*@
                if k + 1 < L {
                    cyc_idx_of_pos(0, k + 1, n, right, g, L, inv_r);
                    cyc_idx_of_pos(0, 0, n, right, g, L, inv_r);
                    assert false;
                }
                @*/
                //@ assert k + 1 == L;
                //@ eq_of_div_le(gcd, g);
                //@ open array_with_hole(x, n, 0, ?cur_end);
                // end of first round
                // SAFETY: tmp has been read from a valid source and x is valid for writing
                // according to the caller.
                unsafe { x.write(tmp) };
                //@ cyc_pos_wrap_L(0, n, right, g, L);
                //@ cyc_pos_prev_is_left_shift(0, L, left, right);
                //@ array_close_hole(x, n, 0, tmp, cur_end);
                //@ gcd_range_ok_close_cycle(xs, cur_end, 0, left, right, g, L, inv_r, tmp, nat_of_int(n));
                break;
            }
            //@ mod_sub_zero(i + left, left, g);
            //@ cyc_pos_decompose(0, k + 1, n, right, g, L);
            //@ assert i == cyc_pos(0, k + 1, n, right);
            // this conditional must be here if `left + right >= 15`
            if i < gcd {
                gcd = i;
            }
            /*@
            if k + 1 == L {
                cyc_pos_wrap_L(0, n, right, g, L);
                assert false;
            }
            @*/
            /*@
            if k + 1 == inv_r {
                cyc_pos_of_inv_r_is_g(n, right, g, L, inv_r);
            }
            @*/
            //@ close exists::<i32>(k + 1);
        } else {
            i += right;
            /*@
            if k + 1 == L {
                cyc_pos_wrap_L(0, n, right, g, L);
                assert false;
            }
            @*/
            /*@
            if k + 1 == inv_r {
                cyc_pos_of_inv_r_is_g(n, right, g, L, inv_r);
                assert false;
            }
            @*/
            //@ close exists::<i32>(k + 1);
        }
    }
    // finish the chunk with more rounds
    // FIXME(const-hack): Use `for start in 1..gcd` when available in const
    let mut start = 1;
    loop {
        /*@
        inv 1 <= start &*& start <= g &*& gcd == g &*&
            (inv_r * (right / g)) % L == 1 &*&
            x[..n] |-> ?cur_outer &*&
            gcd_range_ok(xs, cur_outer, start, 0, left, right, g, L, inv_r, nat_of_int(n)) == true;
        @*/
        if !(start < gcd) {
            break;
        }
        //@ gcd_range_ok_get(xs, cur_outer, start, 0, left, right, g, L, inv_r, nat_of_int(n), start);
        //@ mod_small(start, g);
        //@ div_mul_cancel_r(0, g);
        //@ mod_small(0, L);
        //@ assert cyc_idx(start, start, g, L, inv_r) == 0;
        //@ assert nth(start, cur_outer) == nth(start, xs);
        //@ gcd_range_ok_open_hole(xs, cur_outer, start, left, right, g, L, inv_r, nat_of_int(n));
        //@ array_open_hole(x, n, start);
        // SAFETY: `gcd` is at most equal to `right` so all values in `1..gcd` are valid for
        // reading and writing as per the function's safety contract, see [long-safety-expl]
        // above
        tmp = unsafe { x.add(start).read() };
        //@ close array_with_hole(x, n, start, cur_outer);
        // [safety-expl-addition]
        i = start + right + 1; // SEEDED NEGATIVE-CONTROL FAULT (off-by-one)
        //@ mod_small(start + right, n);
        //@ mod_small(start, n);
        //@ close exists::<i32>(1);
        loop {
            /*@
            inv exists::<i32>(?k2) &*&
                1 <= k2 &*& k2 < L &*&
                (inv_r * (right / g)) % L == 1 &*&
                i == cyc_pos(start, k2, n, right) &*&
                array_with_hole(x, n, start, ?cur2) &*&
                tmp == nth(cyc_pos(start, k2 - 1, n, right), xs) &*&
                gcd_range_ok(xs, cur2, start, k2, left, right, g, L, inv_r, nat_of_int(n)) == true;
            @*/
            //@ cyc_pos_decompose(start, k2, n, right, g, L);
            //@ cyc_idx_of_pos(start, k2, n, right, g, L, inv_r);
            //@ gcd_range_ok_get(xs, cur2, start, k2, left, right, g, L, inv_r, nat_of_int(n), i);
            //@ array_with_hole_extract(x, n, start, i);
            // SAFETY: see [long-safety-expl] and [safety-expl-addition]
            tmp = unsafe { ptr_replace__VeriFast_wrapper(x.add(i), tmp) };
            //@ cyc_pos_prev_is_left_shift(start, k2, left, right);
            //@ array_with_hole_put(x, n, start, i, nth((i + left) % n, xs), cur2);
            //@ gcd_range_ok_step(xs, cur2, start, k2, left, right, g, L, inv_r, i, nth((i + left) % n, xs), nat_of_int(n));
            //@ cyc_pos_step(start, k2, left, right);
            if i >= left {
                i -= left;
                if i == start {
                    //@ assert k2 + 1 == L;
                    //@ open array_with_hole(x, n, start, ?cur2_end);
                    // SAFETY: see [long-safety-expl] and [safety-expl-addition]
                    unsafe { x.add(start).write(tmp) };
                    //@ cyc_pos_wrap_L(start, n, right, g, L);
                    //@ cyc_pos_prev_is_left_shift(start, L, left, right);
                    //@ array_close_hole(x, n, start, tmp, cur2_end);
                    //@ gcd_range_ok_close_cycle(xs, cur2_end, start, left, right, g, L, inv_r, tmp, nat_of_int(n));
                    break;
                }
                //@ close exists::<i32>(k2 + 1);
            } else {
                i += right;
                //@ close exists::<i32>(k2 + 1);
            }
        }

        start += 1;
    }
    //@ assert x[..n] |-> ?cur_final;
    //@ list_eq_from_nth(cur_final, rotate_list(left, xs), 0, left, right, xs, g, L, inv_r);
}

/// Algorithm 3 utilizes repeated swapping of `min(left, right)` elements.
///
/// ///
/// ```text
/// left = 11, right = 4
/// [4 5 6 7 8 9 10 11 12 13 14 . 0 1 2 3]
///                  ^  ^  ^  ^   ^ ^ ^ ^ swapping the right most elements with elements to the left
/// [4 5 6 7 8 9 10 . 0 1 2 3] 11 12 13 14
///        ^ ^ ^  ^   ^ ^ ^ ^ swapping these
/// [4 5 6 . 0 1 2 3] 7 8 9 10 11 12 13 14
/// we cannot swap any more, but a smaller rotation problem is left to solve
/// ```
/// when `left < right` the swapping happens from the left instead.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
//@ // Side conditions (satisfied by sole caller `ptr_rotate_dispatch`): `size_of::<T>() > 0`, `left > 0`, `right > 0`.
#[inline]
const unsafe fn ptr_rotate_swap<T>(mut left: usize, mut mid: *mut T, mut right: usize)
//@ req std::mem::size_of::<T>() > 0 &*& left > 0 &*& right > 0 &*& (mid - left)[..left + right] |-> ?xs;
//@ ens (mid - left)[..left + right] |-> rotate_list(left, xs);
//@ on_unwind_ens false;
{
    //@ let left0 = left;
    //@ let right0 = right;
    //@ let mid0 = mid;
    //@ let base = mid0 - left0;
    //@ let total = left0 + right0;
    //@ mul_mono_r(total, 1, std::mem::size_of::<T>());
    //@ close array(base, 0, nil);
    //@ close array(base + total, 0, nil);
    //@ close exists::<i32>(0);
    loop {
        /*@
        inv exists::<i32>(?pre_len) &*&
            0 < left &*& 0 < right &*&
            0 <= pre_len &*& pre_len + left + right <= total &*&
            mid - left == base + pre_len &*&
            base[..pre_len] |-> ?pre &*&
            (mid - left)[..left + right] |-> ?active &*&
            (mid + right)[..total - pre_len - left - right] |-> ?suf &*&
            append(pre, append(rotate_list(left, active), suf)) == rotate_list(left0, xs);
        @*/
        if left >= right {
            // Algorithm 3
            loop {
                /*@
                inv 0 < right &*& right <= left &*&
                    0 <= pre_len &*& pre_len + left + right <= total &*&
                    mid - left == base + pre_len &*&
                    base[..pre_len] |-> ?pre1 &*&
                    (mid - left)[..left + right] |-> ?act1 &*&
                    (mid + right)[..total - pre_len - left - right] |-> ?suf1 &*&
                    append(pre1, append(rotate_list(left, act1), suf1)) == rotate_list(left0, xs);
                @*/
                //@ array_split(mid - left, left - right);
                //@ array_split(mid - right, right);
                //@ let l1 = take(left - right, act1);
                //@ let rest1 = drop(left - right, act1);
                //@ let l2 = take(right, rest1);
                //@ let rseg = drop(right, rest1);
                // SAFETY:
                // `left >= right` so `[mid-right, mid+right)` is valid for reading and writing
                // Subtracting `right` from `mid` each turn is counterbalanced by the addition and
                // check after it.
                unsafe {
                    ptr_swap_nonoverlapping__VeriFast_wrapper(mid.sub(right), mid, right);
                    mid = mid.sub(right);
                }
                left -= right;
                //@ array_join(mid - left);
                //@ array_join(mid + right);
                //@ take_append_exact(l1, rseg);
                //@ drop_append_exact(l1, rseg);
                //@ append_assoc(l1, l2, rseg);
                //@ take_append_exact(append(l1, l2), rseg);
                //@ drop_append_exact(append(l1, l2), rseg);
                //@ append_assoc(rseg, l1, l2);
                //@ append_assoc(append(rseg, l1), l2, suf1);
                //@ append_assoc(rseg, append(l1, l2), suf1);
                if left < right {
                    //@ close exists::<i32>(pre_len);
                    break;
                }
            }
        } else {
            // Algorithm 3, `left < right`
            //@ close exists::<i32>(pre_len);
            loop {
                /*@
                inv exists::<i32>(?pre_len2) &*&
                    0 < left &*& left <= right &*&
                    0 <= pre_len2 &*& pre_len2 + left + right <= total &*&
                    mid - left == base + pre_len2 &*&
                    base[..pre_len2] |-> ?pre2 &*&
                    (mid - left)[..left + right] |-> ?act2 &*&
                    (mid + right)[..total - pre_len2 - left - right] |-> ?suf2 &*&
                    append(pre2, append(rotate_list(left, act2), suf2)) == rotate_list(left0, xs);
                @*/
                //@ array_split(mid - left, left);
                //@ array_split(mid, left);
                //@ let lseg = take(left, act2);
                //@ let rest2 = drop(left, act2);
                //@ let r1 = take(left, rest2);
                //@ let r2 = drop(left, rest2);
                // SAFETY: `[mid-left, mid+left)` is valid for reading and writing because
                // `left < right` so `mid+left < mid+right`.
                // Adding `left` to `mid` each turn is counterbalanced by the subtraction and check
                // after it.
                unsafe {
                    ptr_swap_nonoverlapping__VeriFast_wrapper(mid.sub(left), mid, left);
                    mid = mid.add(left);
                }
                right -= left;
                //@ array_join(base);
                //@ array_join(mid - left);
                //@ take_append_exact(lseg, r2);
                //@ drop_append_exact(lseg, r2);
                //@ append_assoc(r1, r2, lseg);
                //@ append_assoc(pre2, r1, append(append(r2, lseg), suf2));
                //@ append_assoc(r1, append(r2, lseg), suf2);
                //@ close exists::<i32>(pre_len2 + left);
                if right < left {
                    break;
                }
            }
        }
        //@ open exists::<i32>(?pre_len_after);
        if (right == 0) || (left == 0) {
            //@ assert base[..pre_len_after] |-> ?pre_done;
            //@ assert (mid - left)[..left + right] |-> ?act_done;
            //@ assert (mid + right)[..total - pre_len_after - left - right] |-> ?suf_done;
            /*@
            if left == 0 {
                rotate_list_0(act_done);
            } else {
                rotate_list_len(act_done);
            }
            @*/
            //@ array_join(base);
            //@ array_join(base);
            //@ append_assoc(pre_done, act_done, suf_done);
            return;
        }

        // Switch to the buffered algorithm once the smaller side fits in the stack
        // buffer. The swap algorithm is efficient for reducing large blocks, but its
        // tail can degenerate into many small swaps when one side becomes tiny.
        if !cfg!(feature = "optimize_for_size")
            && const_min(left, right) <= size_of_buf__VeriFast_wrapper() / size_of::<T>()
        {
            //@ div_mul_le(if left <= right { left } else { right }, 32 * std::mem::size_of::<usize>(), std::mem::size_of::<T>());
            // SAFETY: the remaining range `[mid-left, mid+right)` is a subrange of the
            // original input, so it is valid for reading and writing.
            unsafe { ptr_rotate_memmove(left, mid, right) };
            //@ assert base[..pre_len_after] |-> ?pre_t;
            //@ assert (mid - left)[..left + right] |-> ?act_t;
            //@ assert (mid + right)[..total - pre_len_after - left - right] |-> ?suf_t;
            //@ array_join(base);
            //@ array_join(base);
            //@ append_assoc(pre_t, act_t, suf_t);
            return;
        }
        //@ close exists::<i32>(pre_len_after);
    }
}

// FIXME(const-hack): Use cmp::min when available in const
const fn const_min(left: usize, right: usize) -> usize
//@ req true;
//@ ens result == (if left <= right { left } else { right });
//@ on_unwind_ens false;
{
    if right < left { right } else { left }
}
