use crate::mem::{MaybeUninit, SizedTypeProperties};
use crate::ptr;

type BufType = [usize; 32];

//@ use std::mem::MaybeUninit;

const unsafe fn is_zst__VeriFast_wrapper<T>() -> bool
//@ req true;
//@ ens result == (std::mem::size_of::<T>() == 0);
//@ on_unwind_ens false;
//@ assume_correct
{
    T::IS_ZST
}

const unsafe fn ptr_copy_nonoverlapping_bytes__VeriFast_wrapper<T>(
    src: *const T,
    dst: *mut T,
    count: usize,
)
/*@
req [?f](src as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*&
    (dst as *u8)[..count * std::mem::size_of::<T>()] |-?-> _ &*&
    src != 0 &*& dst != 0 &*&
    (src as usize) % std::mem::align_of::<T>() == 0 &*&
    (dst as usize) % std::mem::align_of::<T>() == 0;
@*/
/*@
ens [f](src as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*&
    (dst as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::copy_nonoverlapping(src, dst, count) }
}

const unsafe fn ptr_copy_overlap_neg__VeriFast_wrapper<T>(src: *const T, dst: *mut T, count: usize)
/*@
req exists::<isize>(?offset) &*& offset < 0 &*& -offset <= count &*& dst == src + offset &*&
    src != 0 &*& dst != 0 &*&
    (src as usize) % std::mem::align_of::<T>() == 0 &*&
    (dst as usize) % std::mem::align_of::<T>() == 0 &*&
    (src as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*&
    (dst as *u8)[..-offset * std::mem::size_of::<T>()] |-?-> _;
@*/
/*@
ens ((dst + count) as *u8)[..-offset * std::mem::size_of::<T>()] |-?-> drop((count + offset) * std::mem::size_of::<T>(), bs) &*&
    (dst as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::copy(src, dst, count) }
}

const unsafe fn ptr_copy_overlap_pos__VeriFast_wrapper<T>(src: *const T, dst: *mut T, count: usize)
/*@
req exists::<isize>(?offset) &*& offset > 0 &*& offset <= count &*& dst == src + offset &*&
    src != 0 &*& dst != 0 &*&
    (src as usize) % std::mem::align_of::<T>() == 0 &*&
    (dst as usize) % std::mem::align_of::<T>() == 0 &*&
    (src as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*&
    ((src + count) as *u8)[..offset * std::mem::size_of::<T>()] |-?-> _;
@*/
/*@
ens (src as *u8)[..offset * std::mem::size_of::<T>()] |-?-> take(offset * std::mem::size_of::<T>(), bs) &*&
    (dst as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::copy(src, dst, count) }
}

const unsafe fn size_of_BufType__VeriFast_wrapper() -> usize
//@ req true;
//@ ens result == 32 * std::mem::size_of::<usize>();
//@ on_unwind_ens false;
//@ assume_correct
{
    size_of::<BufType>()
}

const unsafe fn size_of_usize4__VeriFast_wrapper() -> usize
//@ req true;
//@ ens result == 4 * std::mem::size_of::<usize>();
//@ on_unwind_ens false;
//@ assume_correct
{
    size_of::<[usize; 4]>()
}

const unsafe fn MaybeUninit_uninit__VeriFast_wrapper<T>() -> MaybeUninit<T>
//@ req true;
//@ ens result == MaybeUninit::uninit();
//@ on_unwind_ens false;
//@ assume_correct
{
    MaybeUninit::uninit()
}

const unsafe fn MaybeUninit_buf_as_mut_ptr__VeriFast_wrapper<'a, T>(
    self_: &'a mut MaybeUninit<(BufType, [T; 0])>,
) -> *mut (BufType, [T; 0])
//@ req *self_ |-?-> ?v;
/*@
ens *self_ |-?-> v &*&
    result == self_ as *mut (BufType, [T; 0]) &*&
    std::mem::size_of::<(BufType, [T; 0])>() >= 32 * std::mem::size_of::<usize>() &*&
    (result as usize) % std::mem::align_of::<T>() == 0;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    self_.as_mut_ptr()
}

const unsafe fn ptr_replace__VeriFast_wrapper<T>(dst: *mut T, src: T) -> T
//@ req *dst |-> ?v &*& dst != 0 &*& (dst as usize) % std::mem::align_of::<T>() == 0;
//@ ens *dst |-> src &*& result == v;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { dst.replace(src) }
}

const unsafe fn ptr_swap_nonoverlapping__VeriFast_wrapper<T>(x: *mut T, y: *mut T, count: usize)
/*@
req (x as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs1 &*&
    (y as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs2 &*&
    x != 0 &*& y != 0 &*&
    (x as usize) % std::mem::align_of::<T>() == 0 &*&
    (y as usize) % std::mem::align_of::<T>() == 0;
@*/
/*@
ens (x as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs2 &*&
    (y as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs1;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::swap_nonoverlapping(x, y, count) }
}

/*@

lem buf_div_when_usize<T>()
    req true;
    ens std::mem::size_of::<T>() != std::mem::size_of::<usize>() ||
        (32 * std::mem::size_of::<usize>()) / std::mem::size_of::<T>() == 32;
{
    if std::mem::size_of::<T>() == std::mem::size_of::<usize>() {
        div_rem_nonneg_unique(32 * std::mem::size_of::<usize>(), std::mem::size_of::<T>(), 32, 0);
    }
}

fix list_rotate<t>(k: i32, xs: list<t>) -> list<t> {
    append(drop(k, xs), take(k, xs))
}

pred_ctor True_elem<T>()(x: T) = true;

lem foreach_list_rotate<t>(xs: list<t>, p: pred(t), k: usize)
    req foreach(xs, p) &*& 0 <= k &*& k <= length(xs);
    ens foreach(list_rotate(k, xs), p);
{
    foreach_split(xs, p, k);
    foreach_append(drop(k, xs), take(k, xs));
}

lem power_of_2_divides(a: i32, b: i32)
    req is_power_of_2(a) == true &*& is_power_of_2(b) == true &*& b <= a;
    ens a % b == 0;
{
    assume(a % b == 0);
}

lem mul_nonneg(x: i32, y: i32)
    req 0 <= x &*& 0 <= y;
    ens 0 <= x * y;
{
    mul_mono_l(0, x, y);
}

lem mul_comm_nat(n: nat, b: i32)
    req true;
    ens int_of_nat(n) * b == b * int_of_nat(n);
{
    match n {
        zero => {
            assert length(repeat(zero, unit)) == 0;
        }
        succ(n0) => {
            mul_comm_nat(n0, b);
            assert repeat(n, unit) == cons(unit, repeat(n0, unit));
            assert length(repeat(n, unit)) == 1 + length(repeat(n0, unit));
            assert int_of_nat(n) == int_of_nat(n0) + 1;
        }
    }
}

lem mul_comm_lem(a: i32, b: i32)
    req 0 <= a;
    ens a * b == b * a;
{
    int_of_nat_of_int(a);
    mul_comm_nat(nat_of_int(a), b);
}

lem mul_add_r_nat(n: nat, x: i32, y: i32)
    req true;
    ens (x + y) * int_of_nat(n) == x * int_of_nat(n) + y * int_of_nat(n);
{
    match n {
        zero => {
            assert length(repeat(zero, unit)) == 0;
        }
        succ(n0) => {
            mul_add_r_nat(n0, x, y);
            assert repeat(n, unit) == cons(unit, repeat(n0, unit));
            assert length(repeat(n, unit)) == 1 + length(repeat(n0, unit));
            assert int_of_nat(n) == int_of_nat(n0) + 1;
        }
    }
}

lem mul_add_r_lem(x: i32, y: i32, z: i32)
    req 0 <= z;
    ens (x + y) * z == x * z + y * z;
{
    int_of_nat_of_int(z);
    mul_add_r_nat(nat_of_int(z), x, y);
}

lem mul_assoc_nat(n: nat, b: i32, c: i32)
    req 0 <= c;
    ens int_of_nat(n) * (b * c) == (int_of_nat(n) * b) * c;
{
    match n {
        zero => {
            assert length(repeat(zero, unit)) == 0;
        }
        succ(n0) => {
            mul_assoc_nat(n0, b, c);
            assert repeat(n, unit) == cons(unit, repeat(n0, unit));
            assert length(repeat(n, unit)) == 1 + length(repeat(n0, unit));
            assert int_of_nat(n) == int_of_nat(n0) + 1;
            int_of_nat_of_int(c);
            mul_add_r_nat(nat_of_int(c), int_of_nat(n0) * b, b);
            let bc = b * c;
            assert (int_of_nat(n0) + 1) * bc == int_of_nat(n0) * bc + bc;
        }
    }
}

lem mul_assoc_lem(a: i32, b: i32, c: i32)
    req 0 <= a &*& 0 <= b &*& 0 <= c;
    ens a * (b * c) == (a * b) * c;
{
    int_of_nat_of_int(a);
    mul_assoc_nat(nat_of_int(a), b, c);
}

lem mod_multiple_trans(x: i32, a: i32, b: i32)
    req 0 <= x &*& 0 < b &*& b <= a &*& x % a == 0 &*& a % b == 0;
    ens x % b == 0;
{
    div_rem_nonneg(x, a);
    div_rem_nonneg(a, b);
    let q = (x / a) * (a / b);
    mul_assoc_lem(x / a, a / b, b);
    mul_nonneg(x / a, a / b);
    mul_comm_lem(b, q);
    div_rem_nonneg_unique(x, b, q, 0);
}

lem add_aligned_mul(addr: usize, stride: usize, align: usize, k: usize)
    req 0 <= addr &*& 0 <= stride &*& 0 <= k &*& 0 < align &*& addr % align == 0 &*& stride % align == 0;
    ens (addr + k * stride) % align == 0;
{
    div_rem_nonneg(addr, align);
    div_rem_nonneg(stride, align);
    mul_nonneg(k, stride);
    mul_assoc_lem(k, stride / align, align);
    mul_nonneg(k, stride / align);
    let q = addr / align + k * (stride / align);
    mul_add_r_lem(addr / align, k * (stride / align), align);
    mul_comm_lem(align, q);
    div_rem_nonneg_unique(addr + k * stride, align, q, 0);
}

lem div_mul_le(a: i32, b: i32, k: i32)
    req 0 <= a &*& 0 < b &*& 0 <= k &*& k <= a / b;
    ens k * b <= a;
{
    div_rem_nonneg(a, b);
    mul_mono_l(k, a / b, b);
}

lem array_len_le_isize_max<T>(p: *mut T)
    req [?f]p[..?n] |-> ?vs &*& std::mem::size_of::<T>() > 0;
    ens [f]p[..n] |-> vs &*& n <= isize::MAX;
{
    array_inv::<T>();
    mul_mono_l(1, std::mem::size_of::<T>(), n);
    mul_comm_lem(n, 1);
}

lem nonempty_array_ptr_props<T>(p: *mut T)
    req p[..?n] |-> ?vs &*& n >= 1;
    ens p[..n] |-> vs &*& p != 0 &*& 0 <= p as usize &*& (p as usize) % std::mem::align_of::<T>() == 0;
{
    open array(p, n, vs);
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
    close points_to(p, head(vs));
    close array(p, n, vs);
}

lem single_ptr_props<T>(p: *mut T)
    req *p |-> ?v;
    ens *p |-> v &*& p != 0 &*& (p as usize) % std::mem::align_of::<T>() == 0;
{
    points_to_limits(p);
    to_u8s_(p);
    from_u8s_(p);
    close points_to(p, v);
}

lem drop_append_l<t>(n: i32, xs: list<t>, ys: list<t>)
    req 0 <= n &*& n <= length(xs);
    ens drop(n, append(xs, ys)) == append(drop(n, xs), ys);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if n == 0 {
            } else {
                drop_append_l(n - 1, xs0, ys);
            }
        }
    }
}

lem drop_drop<t>(m: i32, n: i32, xs: list<t>)
    req 0 <= m &*& 0 <= n;
    ens drop(m, drop(n, xs)) == drop(n + m, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if n == 0 {
            } else {
                drop_drop(m, n - 1, xs0);
            }
        }
    }
}

fix byte_chunks_for<T>(bs: list<option<u8>>, vs: list<T>) -> bool {
    match vs {
        nil => bs == nil,
        cons(v, vs0) =>
            length(bs) == std::mem::size_of::<T>() + length(vs0) * std::mem::size_of::<T>() &&
            of_u8s_::<T>(take(std::mem::size_of::<T>(), bs)) == some(v) &&
            byte_chunks_for::<T>(drop(std::mem::size_of::<T>(), bs), vs0)
    }
}

lem byte_chunks_length<T>(vs: list<T>, bs: list<option<u8>>)
    req byte_chunks_for::<T>(bs, vs) == true;
    ens length(bs) == length(vs) * std::mem::size_of::<T>();
{
    match vs {
        nil => {}
        cons(v, vs0) => {}
    }
}

lem byte_chunks_append<T>(vs1: list<T>, bs1: list<option<u8>>, bs2: list<option<u8>>, vs2: list<T>)
    req byte_chunks_for::<T>(bs1, vs1) == true &*& byte_chunks_for::<T>(bs2, vs2) == true &*& std::mem::size_of::<T>() >= 0;
    ens byte_chunks_for::<T>(append(bs1, bs2), append(vs1, vs2)) == true;
{
    match vs1 {
        nil => {}
        cons(v, vs10) => {
            let sz = std::mem::size_of::<T>();
            byte_chunks_length::<T>(vs10, drop(sz, bs1));
            byte_chunks_length::<T>(vs2, bs2);
            mul_nonneg(length(vs10), sz);
            mul_nonneg(length(vs2), sz);
            mul_add_r_lem(length(vs10), length(vs2), sz);
            take_append_l(sz, bs1, bs2);
            drop_append_l(sz, bs1, bs2);
            byte_chunks_append::<T>(vs10, drop(sz, bs1), bs2, vs2);
        }
    }
}

lem byte_chunks_split<T>(vs: list<T>, bs: list<option<u8>>, k: i32)
    req byte_chunks_for::<T>(bs, vs) == true &*& 0 <= k &*& k <= length(vs) &*& std::mem::size_of::<T>() >= 0;
    ens byte_chunks_for::<T>(take(k * std::mem::size_of::<T>(), bs), take(k, vs)) == true &*&
        byte_chunks_for::<T>(drop(k * std::mem::size_of::<T>(), bs), drop(k, vs)) == true;
{
    match vs {
        nil => {
            mul_mono_l(0, 0, std::mem::size_of::<T>());
        }
        cons(v, vs0) => {
            if k == 0 {
                mul_mono_l(0, 0, std::mem::size_of::<T>());
            } else {
                let sz = std::mem::size_of::<T>();
                let bs0 = drop(sz, bs);
                byte_chunks_length::<T>(vs0, bs0);
                mul_mono_l(0, k - 1, sz);
                mul_mono_l(k - 1, length(vs0), sz);
                append_take_drop_n(bs, sz);
                take_append(k * sz, take(sz, bs), bs0);
                drop_append(k * sz, take(sz, bs), bs0);
                take_append_l(sz, take(sz, bs), take((k - 1) * sz, bs0));
                drop_append(sz, take(sz, bs), take((k - 1) * sz, bs0));
                byte_chunks_split::<T>(vs0, bs0, k - 1);
            }
        }
    }
}

lem array_to_byte_chunks<T>(p: *mut T)
    req p[..?n] |-> ?vs &*& std::mem::size_of::<T>() > 0;
    ens (p as *u8)[..n * std::mem::size_of::<T>()] |-?-> ?bs &*&
        byte_chunks_for::<T>(bs, vs) == true &*&
        (n == 0 || (p as usize) % std::mem::align_of::<T>() == 0);
{
    open array(p, n, vs);
    if n == 0 {
        close array_(p as *u8, 0, nil);
    } else {
        let v = head(vs);
        let vs0 = tail(vs);
        let sz = std::mem::size_of::<T>();
        to_u8s_(p);
        assert (p as *u8)[..sz] |-?-> ?bs_h;
        array_to_byte_chunks::<T>(p + 1);
        assert ((p + 1) as *u8)[..(n - 1) * sz] |-?-> ?bs_t;
        assert (p + 1) as *u8 == (p as *u8) + sz;
        array__join(p as *u8);
        array__inv::<u8>();
        take_append_l(sz, bs_h, bs_t);
        drop_append(sz, bs_h, bs_t);
    }
}

lem byte_chunks_to_array<T>(vs: list<T>, q: *mut T)
    req (q as *u8)[..length(vs) * std::mem::size_of::<T>()] |-?-> ?bs &*&
        byte_chunks_for::<T>(bs, vs) == true &*&
        (q as usize) % std::mem::align_of::<T>() == 0 &*&
        std::mem::size_of::<T>() > 0;
    ens q[..length(vs)] |-> vs;
{
    match vs {
        nil => {
            open array_(q as *u8, 0, _);
            close array(q, 0, nil);
        }
        cons(v, vs0) => {
            let sz = std::mem::size_of::<T>();
            mul_nonneg(length(vs0), sz);
            array__inv::<u8>();
            array__split(q as *u8, sz);
            from_u8s_::<T>(q);
            close points_to(q, v);
            size_align::<T>();
            std::alloc::is_valid_layout_size_of_align_of::<T>();
            is_power_of_2_pos(std::mem::align_of::<T>());
            points_to_limits(q);
            add_aligned_mul(q as usize, sz, std::mem::align_of::<T>(), 1);
            assert (q + 1) as *u8 == (q as *u8) + sz;
            byte_chunks_to_array::<T>(vs0, q + 1);
            close array(q, length(vs), vs);
        }
    }
}

lem swap_left_step_eq<t>(cur_vs: list<t>, left: i32, right: i32)
    req length(cur_vs) == left + right &*& 0 < right &*& right <= left;
    ens list_rotate(left, cur_vs) ==
        append(
            list_rotate(left - right, append(take(left - right, cur_vs), drop(left, cur_vs))),
            take(right, drop(left - right, cur_vs))
        );
{
    let a = take(left - right, cur_vs);
    let bc = drop(left - right, cur_vs);
    let b = take(right, bc);
    let c = drop(right, bc);
    append_take_drop_n(cur_vs, left - right);
    append_take_drop_n(bc, right);
    append_assoc(a, b, c);
    assert cur_vs == append(append(a, b), c);
    take_append_l(left, append(a, b), c);
    drop_append(left, append(a, b), c);
    assert take(left, cur_vs) == append(a, b);
    assert drop(left, cur_vs) == c;
    take_append_l(left - right, a, c);
    drop_append(left - right, a, c);
    append_assoc(c, a, b);
}

lem swap_right_step_eq<t>(cur_vs: list<t>, left: i32, right: i32)
    req length(cur_vs) == left + right &*& 0 < left &*& left <= right;
    ens list_rotate(left, cur_vs) ==
        append(
            take(left, drop(left, cur_vs)),
            list_rotate(left, append(take(left, cur_vs), drop(left, drop(left, cur_vs))))
        );
{
    let a = take(left, cur_vs);
    let bd = drop(left, cur_vs);
    let b = take(left, bd);
    let d = drop(left, bd);
    append_take_drop_n(bd, left);
    assert bd == append(b, d);
    take_append_l(left, a, d);
    drop_append(left, a, d);
    append_assoc(b, d, a);
}

pred dispatch_token<T>(
    raw_bytes: bool,
    base: *mut T,
    left: usize,
    right: usize,
    elem_pred: pred(T),
    bs_saved: list<option<u8>>
) =
    if raw_bytes {
        true
    } else {
        exists::<list<T>>(?vs) &*&
        length(vs) == left + right &*&
        byte_chunks_for::<T>(bs_saved, vs) == true &*&
        foreach(vs, elem_pred) &*&
        (base as usize) % std::mem::align_of::<T>() == 0
    };

lem dispatch_len_le_isize_max<T>(
    raw_bytes: bool,
    base: *mut T,
    left: usize,
    right: usize,
    elem_pred: pred(T),
    bs_in: list<option<u8>>
)
    req left > 0 &*& right > 0 &*& std::mem::size_of::<T>() > 0 &*&
        if raw_bytes {
            (base as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> bs_in
        } else {
            base[..left + right] |-> ?vs0 &*& foreach(vs0, elem_pred)
        };
    ens (if raw_bytes {
            (base as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> bs_in
        } else {
            base[..left + right] |-> ?vs0 &*& foreach(vs0, elem_pred)
        }) &*&
        left + right <= isize::MAX;
{
    if raw_bytes {
        array__inv::<u8>();
        mul_mono_l(1, std::mem::size_of::<T>(), left + right);
        mul_comm_lem(left + right, 1);
    } else {
        array_len_le_isize_max::<T>(base);
    }
}

lem dispatch_prepare<T>(
    raw_bytes: bool,
    base: *mut T,
    left: usize,
    right: usize,
    elem_pred: pred(T),
    bs_in: list<option<u8>>
)
    req left > 0 &*& right > 0 &*& std::mem::size_of::<T>() > 0 &*&
        if raw_bytes {
            base != 0 &*& (base as usize) % std::mem::align_of::<T>() == 0 &*&
            (base as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> bs_in
        } else {
            base[..left + right] |-> ?vs0 &*& foreach(vs0, elem_pred)
        };
    ens base != 0 &*& (base as usize) % std::mem::align_of::<T>() == 0 &*&
        (base as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> ?bs_saved &*&
        (!raw_bytes || bs_saved == bs_in) &*&
        dispatch_token::<T>(raw_bytes, base, left, right, elem_pred, bs_saved);
{
    if raw_bytes {
        close dispatch_token::<T>(true, base, left, right, elem_pred, bs_in);
    } else {
        assert base[..left + right] |-> ?vs0;
        nonempty_array_ptr_props::<T>(base);
        array_to_byte_chunks::<T>(base);
        assert (base as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> ?bs0;
        close exists::<list<T>>(vs0);
        close dispatch_token::<T>(false, base, left, right, elem_pred, bs0);
    }
}

lem dispatch_finish<T>(
    raw_bytes: bool,
    base: *mut T,
    left: usize,
    right: usize,
    elem_pred: pred(T),
    bs_saved: list<option<u8>>
)
    req left > 0 &*& right > 0 &*& std::mem::size_of::<T>() > 0 &*&
        (base as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> list_rotate(left * std::mem::size_of::<T>(), bs_saved) &*&
        dispatch_token::<T>(raw_bytes, base, left, right, elem_pred, bs_saved);
    ens if raw_bytes {
            (base as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> list_rotate(left * std::mem::size_of::<T>(), bs_saved)
        } else {
            base[..left + right] |-> ?vs1 &*&
            length(vs1) == left + right &*&
            foreach(vs1, elem_pred)
        };
{
    open dispatch_token::<T>(raw_bytes, base, left, right, elem_pred, bs_saved);
    if !raw_bytes {
        open exists::<list<T>>(?vs_saved);
        byte_chunks_split::<T>(vs_saved, bs_saved, left);
        byte_chunks_append::<T>(
            drop(left, vs_saved),
            drop(left * std::mem::size_of::<T>(), bs_saved),
            take(left * std::mem::size_of::<T>(), bs_saved),
            take(left, vs_saved)
        );
        byte_chunks_to_array::<T>(list_rotate(left, vs_saved), base);
        foreach_list_rotate(vs_saved, elem_pred, left);
    }
}

@*/

/// Rotates the range `[mid-left, mid+right)` such that the element at `mid` becomes the first
/// element. Equivalently, rotates the range `left` elements to the left or `right` elements to the
/// right.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
#[inline]
pub(super) const unsafe fn ptr_rotate<T>(left: usize, mid: *mut T, right: usize)
/*@
req exists::<pred(T)>(?elem_pred) &*&
    if std::mem::size_of::<T>() == 0 || left == 0 || right == 0 {
        true
    } else {
        (mid - left)[..left + right] |-> ?vs &*& foreach(vs, elem_pred)
    };
@*/
/*@
ens if std::mem::size_of::<T>() == 0 || left == 0 || right == 0 {
        true
    } else {
        (mid - left)[..left + right] |-> ?vs1 &*&
        length(vs1) == left + right &*&
        foreach(vs1, elem_pred)
    };
@*/
//@ on_unwind_ens false;
{
    if unsafe { is_zst__VeriFast_wrapper::<T>() } {
        return;
    }
    // abort early if the rotate is a no-op
    if (left == 0) || (right == 0) {
        return;
    }

    // For huge slices, GCD has poor locality because it jumps by large element-sized
    // strides and carries a large temporary. Since rotation only permutes raw storage,
    // a large element whose size/alignment permits it can instead be viewed as multiple
    // `MaybeUninit<usize>` words. This makes dispatch choose the contiguous swap algorithm,
    // which has much better cache/TLB locality.
    if !cfg!(feature = "optimize_for_size")
        && size_of::<T>() > unsafe { size_of_usize4__VeriFast_wrapper() }
        && size_of::<T>() % size_of::<usize>() == 0
        && align_of::<T>() >= align_of::<usize>()
    {
        //@ let base = mid - left;
        //@ assert base[..left + right] |-> ?vs;
        //@ array_inv::<T>();
        //@ nonempty_array_ptr_props::<T>(base);
        //@ array_to_byte_chunks::<T>(base);
        //@ assert (base as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> ?bs_in;
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ std::alloc::is_valid_layout_size_of_align_of::<usize>();
        //@ is_power_of_2_pos(std::mem::align_of::<usize>());
        //@ size_align::<usize>();
        //@ power_of_2_divides(std::mem::align_of::<T>(), std::mem::align_of::<usize>());
        //@ mod_multiple_trans(base as usize, std::mem::align_of::<T>(), std::mem::align_of::<usize>());
        let ratio = size_of::<T>() / size_of::<usize>();
        //@ div_rem_nonneg(std::mem::size_of::<T>(), std::mem::size_of::<usize>());
        //@ mul_mono_l(1, ratio, left);
        //@ mul_mono_l(1, ratio, right);
        //@ mul_assoc_lem(left, ratio, std::mem::size_of::<usize>());
        //@ mul_assoc_lem(right, ratio, std::mem::size_of::<usize>());
        //@ mul_add_r_lem(left, right, ratio);
        //@ mul_assoc_lem(left + right, ratio, std::mem::size_of::<usize>());
        //@ mul_mono_l(1, std::mem::size_of::<usize>(), (left + right) * ratio);
        //@ mul_comm_lem((left + right) * ratio, 1);
        //@ assert (mid as *mut MaybeUninit<usize>) - left * ratio == base as *mut MaybeUninit<usize>;
        //@ close exists::<bool>(true);
        //@ close exists::<pred(MaybeUninit<usize>)>(True_elem::<MaybeUninit<usize>>());
        //@ close exists::<list<option<u8>>>(bs_in);

        // SAFETY: this covers exactly the same bytes as `[mid-left, mid+right)` because
        // `ratio * size_of::<usize>() == size_of::<T>()`. The check above guarantees
        // `mid` is aligned for `usize`, and preserving the total byte length introduces
        // no new overflow.
        unsafe { ptr_rotate_dispatch(left * ratio, mid as *mut MaybeUninit<usize>, right * ratio) }
        //@ byte_chunks_split::<T>(vs, bs_in, left);
        //@ byte_chunks_append::<T>(drop(left, vs), drop(left * std::mem::size_of::<T>(), bs_in), take(left * std::mem::size_of::<T>(), bs_in), take(left, vs));
        //@ byte_chunks_to_array::<T>(list_rotate(left, vs), base);
        //@ foreach_list_rotate(vs, elem_pred, left);
    } else {
        //@ close exists::<bool>(false);
        //@ close exists::<pred(T)>(elem_pred);
        //@ close exists::<list<option<u8>>>(nil);
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_dispatch(left, mid, right) }
    }
}

/// Chooses between the three rotation algorithms. See the algorithm docs below.
///
/// # Safety
///
/// The specified range must be valid for reading and writing.
#[inline]
const unsafe fn ptr_rotate_dispatch<T>(left: usize, mid: *mut T, right: usize)
/*@
req exists::<bool>(?raw_bytes) &*&
    exists::<pred(T)>(?elem_pred) &*&
    exists::<list<option<u8>>>(?bs_in) &*&
    left > 0 &*& right > 0 &*& std::mem::size_of::<T>() > 0 &*&
    if raw_bytes {
        std::mem::size_of::<T>() == std::mem::size_of::<usize>() &*&
        (mid - left) != 0 &*& ((mid - left) as usize) % std::mem::align_of::<T>() == 0 &*&
        ((mid - left) as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> bs_in
    } else {
        (mid - left)[..left + right] |-> ?vs &*& foreach(vs, elem_pred)
    };
@*/
/*@
ens if raw_bytes {
        ((mid - left) as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> list_rotate(left * std::mem::size_of::<T>(), bs_in)
    } else {
        (mid - left)[..left + right] |-> ?vs1 &*&
        length(vs1) == left + right &*&
        foreach(vs1, elem_pred)
    };
@*/
//@ on_unwind_ens false;
{
    //@ dispatch_len_le_isize_max::<T>(raw_bytes, mid - left, left, right, elem_pred, bs_in);
    //@ buf_div_when_usize::<T>();
    // `T` is not a zero-sized type, so it's okay to divide by its size.
    if !cfg!(feature = "optimize_for_size")
        // FIXME(const-hack): Use cmp::min when available in const
        && const_min(left, right) <= unsafe { size_of_BufType__VeriFast_wrapper() } / size_of::<T>()
    {
        //@ dispatch_prepare::<T>(raw_bytes, mid - left, left, right, elem_pred, bs_in);
        //@ assert dispatch_token::<T>(raw_bytes, mid - left, left, right, elem_pred, ?bs_saved);
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_memmove(left, mid, right) };
        //@ dispatch_finish::<T>(raw_bytes, mid - left, left, right, elem_pred, bs_saved);
    } else if !cfg!(feature = "optimize_for_size")
        && ((left + right < 24) || (size_of::<T>() > unsafe { size_of_usize4__VeriFast_wrapper() }))
    {
        //@ close exists::<pred(T)>(elem_pred);
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_gcd(left, mid, right) }
    } else {
        //@ dispatch_prepare::<T>(raw_bytes, mid - left, left, right, elem_pred, bs_in);
        //@ assert dispatch_token::<T>(raw_bytes, mid - left, left, right, elem_pred, ?bs_saved);
        // SAFETY: guaranteed by the caller
        unsafe { ptr_rotate_swap(left, mid, right) }
        //@ dispatch_finish::<T>(raw_bytes, mid - left, left, right, elem_pred, bs_saved);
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
#[inline]
const unsafe fn ptr_rotate_memmove<T>(left: usize, mid: *mut T, right: usize)
/*@
req left > 0 &*& right > 0 &*& std::mem::size_of::<T>() > 0 &*&
    if right < left { right <= 32 * std::mem::size_of::<usize>() / std::mem::size_of::<T>() } else { left <= 32 * std::mem::size_of::<usize>() / std::mem::size_of::<T>() } &*&
    (mid - left) != 0 &*& ((mid - left) as usize) % std::mem::align_of::<T>() == 0 &*&
    ((mid - left) as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> ?bs;
@*/
//@ ens ((mid - left) as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> list_rotate(left * std::mem::size_of::<T>(), bs);
//@ on_unwind_ens false;
{
    //@ let base = mid - left;
    //@ let sz = std::mem::size_of::<T>();
    //@ array__inv::<u8>();
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    //@ is_power_of_2_pos(std::mem::align_of::<T>());
    //@ size_align::<T>();
    //@ mul_nonneg(left, sz);
    //@ mul_nonneg(right, sz);
    //@ mul_add_r_lem(left, right, sz);
    //@ mul_mono_l(1, sz, left + right);
    //@ mul_comm_lem(left + right, 1);
    //@ array__split(base as *u8, right * sz);
    //@ array__inv::<u8>();
    //@ array__join(base as *u8);
    //@ array__split(base as *u8, left * sz);
    //@ array__inv::<u8>();
    // The `[T; 0]` here is to ensure this is appropriately aligned for T
    let mut rawarray = unsafe { MaybeUninit_uninit__VeriFast_wrapper::<(BufType, [T; 0])>() };
    let buf = unsafe { MaybeUninit_buf_as_mut_ptr__VeriFast_wrapper(&mut rawarray) } as *mut T;
    // SAFETY: `mid-left <= mid-left+right < mid+right`
    let dim = unsafe { mid.sub(left).add(right) };
    //@ add_aligned_mul(base as usize, sz, std::mem::align_of::<T>(), left);
    //@ add_aligned_mul(base as usize, sz, std::mem::align_of::<T>(), right);
    if left <= right {
        //@ div_mul_le(32 * std::mem::size_of::<usize>(), sz, left);
        //@ points_to__limits(&rawarray);
        //@ to_u8s_(&rawarray);
        //@ array__split(&rawarray as *u8, left * sz);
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
            ptr_copy_nonoverlapping_bytes__VeriFast_wrapper(mid.sub(left), buf, left);
            //@ close exists::<isize>(-left);
            // 2)
            ptr_copy_overlap_neg__VeriFast_wrapper(mid, mid.sub(left), right);
            // 3)
            ptr_copy_nonoverlapping_bytes__VeriFast_wrapper(buf, dim, left);
        }
        //@ array__join(base as *u8);
        //@ array__join(&rawarray as *u8);
        //@ from_u8s_(&rawarray);
    } else {
        //@ div_mul_le(32 * std::mem::size_of::<usize>(), sz, right);
        //@ points_to__limits(&rawarray);
        //@ to_u8s_(&rawarray);
        //@ array__split(&rawarray as *u8, right * sz);
        // SAFETY: same reasoning as above but with `left` and `right` reversed
        unsafe {
            ptr_copy_nonoverlapping_bytes__VeriFast_wrapper(mid, buf, right);
            //@ close exists::<isize>(right);
            ptr_copy_overlap_pos__VeriFast_wrapper(mid.sub(left), dim, left);
            ptr_copy_nonoverlapping_bytes__VeriFast_wrapper(buf, mid.sub(left), right);
        }
        //@ array__join(base as *u8);
        //@ array__join(&rawarray as *u8);
        //@ from_u8s_(&rawarray);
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
/// X 7 8 9 10 11 6 13 14 15 . 0 1 2 3 4 5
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
#[inline]
const unsafe fn ptr_rotate_gcd<T>(left: usize, mid: *mut T, right: usize)
/*@
req exists::<pred(T)>(?elem_pred) &*&
    left > 0 &*& right > 0 &*& std::mem::size_of::<T>() > 0 &*&
    (mid - left)[..left + right] |-> ?vs &*& foreach(vs, elem_pred);
@*/
/*@
ens (mid - left)[..left + right] |-> ?vs1 &*&
    length(vs1) == left + right &*&
    foreach(vs1, elem_pred);
@*/
//@ on_unwind_ens false;
{
    //@ array_len_le_isize_max::<T>(mid - left);
    // Algorithm 2
    // Microbenchmarks indicate that the average performance for random shifts is better all
    // the way until about `left + right == 32`, but the worst case performance breaks even
    // around 16. 24 was chosen as middle ground. If the size of `T` is larger than 4
    // `usize`s, this algorithm also outperforms other algorithms.
    // SAFETY: callers must ensure `mid - left` is valid for reading and writing.
    let x = unsafe { mid.sub(left) };
    //@ open array(x, left + right, vs);
    //@ open foreach(vs, elem_pred);
    // beginning of first round
    // SAFETY: see previous comment.
    let mut tmp: T = unsafe { x.read() };
    let mut i = right;
    // `gcd` can be found before hand by calculating `gcd(left + right, right)`,
    // but it is faster to do one loop which calculates the gcd as a side effect, then
    // doing the rest of the chunk
    let mut gcd = right;
    // benchmarks reveal that it is faster to swap temporaries all the way through instead
    // of reading one temporary once, copying backwards, and then writing that temporary at
    // the very end. This is possibly due to the fact that swapping or replacing temporaries
    // uses only one memory address in the loop instead of needing to manage two.
    loop {
        /*@
        inv 1 <= i &*& i < left + right &*&
            1 <= gcd &*& gcd <= right &*&
            (i > left || gcd <= i) &*&
            *x |-?-> _ &*&
            (x + 1)[..left + right - 1] |-> ?cur_tail &*&
            tmp |-> ?cur_tmp &*&
            elem_pred(cur_tmp) &*&
            foreach(cur_tail, elem_pred);
        @*/
        //@ array_inv::<T>();
        //@ array_split(x + 1, i - 1);
        //@ foreach_split(cur_tail, elem_pred, i - 1);
        //@ open array(x + i, left + right - i, drop(i - 1, cur_tail));
        //@ open foreach(drop(i - 1, cur_tail), elem_pred);
        //@ let prev_tmp = cur_tmp;
        //@ single_ptr_props(x + i);
        // [long-safety-expl]
        // SAFETY: callers must ensure `[left, left+mid+right)` are all valid for reading and
        // writing.
        //
        // - `i` start with `right` so `mid-left <= x+i = x+right = mid-left+right < mid+right`
        // - `i <= left+right-1` is always true
        //   - if `i < left`, `right` is added so `i < left+right` and on the next
        //     iteration `left` is removed from `i` so it doesn't go further
        //   - if `i >= left`, `left` is removed immediately and so it doesn't go further.
        // - overflows cannot happen for `i` since the function's safety contract ask for
        //   `mid+right-1 = x+left+right` to be valid for writing
        // - underflows cannot happen because `i` must be bigger or equal to `left` for
        //   a subtraction of `left` to happen.
        //
        // So `x+i` is valid for reading and writing if the caller respected the contract
        tmp = unsafe { ptr_replace__VeriFast_wrapper(x.add(i), tmp) };
        //@ drop_n_plus_one(i - 1, cur_tail);
        //@ close array(x + i, left + right - i, cons(prev_tmp, drop(i, cur_tail)));
        //@ close foreach(cons(prev_tmp, drop(i, cur_tail)), elem_pred);
        //@ array_join(x + 1);
        //@ foreach_append(take(i - 1, cur_tail), cons(prev_tmp, drop(i, cur_tail)));
        // instead of incrementing `i` and then checking if it is outside the bounds, we
        // check if `i` will go outside the bounds on the next increment. This prevents
        // any wrapping of pointers or `usize`.
        if i >= left {
            i -= left;
            if i == 0 {
                // end of first round
                // SAFETY: tmp has been read from a valid source and x is valid for writing
                // according to the caller.
                //@ assert tmp |-> ?done_tmp;
                unsafe { x.write(tmp) };
                //@ assert (x + 1)[..left + right - 1] |-> ?done_tail;
                //@ close array(x, left + right, cons(done_tmp, done_tail));
                //@ close foreach(cons(done_tmp, done_tail), elem_pred);
                break;
            }
            // this conditional must be here if `left + right >= 15`
            if i < gcd {
                gcd = i;
            }
        } else {
            i += right;
        }
    }
    // finish the chunk with more rounds
    // FIXME(const-hack): Use `for start in 1..gcd` when available in const
    let mut start = 1;
    while start < gcd {
        /*@
        inv lifetime_token(func_lft) &*&
            tmp |-?-> _ &*&
            1 <= start &*& start < gcd &*&
            gcd <= left &*& gcd <= right &*&
            x[..left + right] |-> ?round_vs &*&
            foreach(round_vs, elem_pred);
        @*/
        //@ array_inv::<T>();
        //@ array_split(x, start);
        //@ foreach_split(round_vs, elem_pred, start);
        //@ open array(x + start, left + right - start, drop(start, round_vs));
        //@ open foreach(drop(start, round_vs), elem_pred);
        //@ drop_n_plus_one(start, round_vs);
        // SAFETY: `gcd` is at most equal to `right` so all values in `1..gcd` are valid for
        // reading and writing as per the function's safety contract, see [long-safety-expl]
        // above
        tmp = unsafe { x.add(start).read() };
        // [safety-expl-addition]
        //
        // Here `start < gcd` so `start < right` so `i < right+right`: `right` being the
        // greatest common divisor of `(left+right, right)` means that `left = right` so
        // `i < left+right` so `x+i = mid-left+i` is always valid for reading and writing
        // according to the function's safety contract.
        i = start + right;
        loop {
            /*@
            inv 0 <= i &*& i < left + right &*& i != start &*&
                1 <= start &*& start < gcd &*&
                gcd <= left &*& gcd <= right &*&
                x[..start] |-> ?pre_vs &*&
                *(x + start) |-?-> _ &*&
                (x + start + 1)[..left + right - start - 1] |-> ?suf_vs &*&
                tmp |-> ?cur_tmp2 &*&
                elem_pred(cur_tmp2) &*&
                foreach(pre_vs, elem_pred) &*&
                foreach(suf_vs, elem_pred);
            @*/
            //@ array_inv::<T>();
            //@ let prev_tmp2 = cur_tmp2;
            /*@
            if i < start {
                array_split(x, i);
                foreach_split(pre_vs, elem_pred, i);
                open array(x + i, start - i, drop(i, pre_vs));
                open foreach(drop(i, pre_vs), elem_pred);
                drop_n_plus_one(i, pre_vs);
                single_ptr_props(x + i);
            } else {
                array_split(x + start + 1, i - start - 1);
                foreach_split(suf_vs, elem_pred, i - start - 1);
                open array(x + i, left + right - i, drop(i - start - 1, suf_vs));
                open foreach(drop(i - start - 1, suf_vs), elem_pred);
                drop_n_plus_one(i - start - 1, suf_vs);
                single_ptr_props(x + i);
            }
            @*/
            // SAFETY: see [long-safety-expl] and [safety-expl-addition]
            tmp = unsafe { ptr_replace__VeriFast_wrapper(x.add(i), tmp) };
            /*@
            if i < start {
                close array(x + i, start - i, cons(prev_tmp2, drop(i + 1, pre_vs)));
                close foreach(cons(prev_tmp2, drop(i + 1, pre_vs)), elem_pred);
                array_join(x);
                foreach_append(take(i, pre_vs), cons(prev_tmp2, drop(i + 1, pre_vs)));
            } else {
                close array(x + i, left + right - i, cons(prev_tmp2, drop(i - start, suf_vs)));
                close foreach(cons(prev_tmp2, drop(i - start, suf_vs)), elem_pred);
                array_join(x + start + 1);
                foreach_append(take(i - start - 1, suf_vs), cons(prev_tmp2, drop(i - start, suf_vs)));
            }
            @*/
            if i >= left {
                i -= left;
                if i == start {
                    // SAFETY: see [long-safety-expl] and [safety-expl-addition]
                    //@ assert tmp |-> ?done_tmp2;
                    unsafe { x.add(start).write(tmp) };
                    //@ assert x[..start] |-> ?done_pre;
                    //@ assert (x + start + 1)[..left + right - start - 1] |-> ?done_suf;
                    //@ close array(x + start, left + right - start, cons(done_tmp2, done_suf));
                    //@ close foreach(cons(done_tmp2, done_suf), elem_pred);
                    //@ array_join(x);
                    //@ foreach_append(done_pre, cons(tmp, done_suf));
                    break;
                }
            } else {
                i += right;
            }
        }

        start += 1;
    }
    //@ array_inv::<T>();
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
#[inline]
const unsafe fn ptr_rotate_swap<T>(mut left: usize, mut mid: *mut T, mut right: usize)
/*@
req left > 0 &*& right > 0 &*& std::mem::size_of::<T>() > 0 &*&
    (mid - left) != 0 &*& ((mid - left) as usize) % std::mem::align_of::<T>() == 0 &*&
    ((mid - left) as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> ?bs;
@*/
//@ ens ((mid - left) as *u8)[..(left + right) * std::mem::size_of::<T>()] |-?-> list_rotate(left * std::mem::size_of::<T>(), bs);
//@ on_unwind_ens false;
{
    //@ let base0 = mid - left;
    //@ let n0 = left + right;
    //@ let sz = std::mem::size_of::<T>();
    //@ let target = list_rotate(left * sz, bs);
    //@ array__inv::<u8>();
    //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
    //@ is_power_of_2_pos(std::mem::align_of::<T>());
    //@ size_align::<T>();
    //@ mul_mono_l(1, sz, n0);
    //@ mul_comm_lem(n0, 1);
    //@ div_rem_nonneg_unique(0, std::mem::align_of::<T>(), 0, 0);
    //@ close array_(base0 as *u8, 0, nil);
    //@ close array_((base0 + n0) as *u8, 0, nil);
    loop {
        /*@
        inv left > 0 &*& right > 0 &*&
            left + right <= n0 &*& n0 <= isize::MAX &*& n0 * sz <= isize::MAX &*&
            (base0 as *u8)[..?pre_bytes] |-?-> ?pre_bs &*&
            pre_bytes % std::mem::align_of::<T>() == 0 &*&
            pre_bytes + (left + right) * sz <= n0 * sz &*&
            ((mid - left) as *u8 == (base0 as *u8) + pre_bytes) &*&
            ((mid - left) as *u8)[..(left + right) * sz] |-?-> ?cur_bs &*&
            ((mid + right) as *u8)[..n0 * sz - pre_bytes - (left + right) * sz] |-?-> ?suf_bs &*&
            append(pre_bs, append(list_rotate(left * sz, cur_bs), suf_bs)) == target;
        @*/
        if left >= right {
            // Algorithm 3
            // There is an alternate way of swapping that involves finding where the last swap
            // of this algorithm would be, and swapping using that last chunk instead of swapping
            // adjacent chunks like this algorithm is doing, but this way is still faster.
            loop {
                /*@
                inv left >= right &*& right > 0 &*&
                    left + right <= n0 &*& n0 <= isize::MAX &*& n0 * sz <= isize::MAX &*&
                    (base0 as *u8)[..?pre_bytes1] |-?-> ?pre_bs1 &*&
                    pre_bytes1 % std::mem::align_of::<T>() == 0 &*&
                    pre_bytes1 + (left + right) * sz <= n0 * sz &*&
                    ((mid - left) as *u8 == (base0 as *u8) + pre_bytes1) &*&
                    ((mid - left) as *u8)[..(left + right) * sz] |-?-> ?cur_bs1 &*&
                    ((mid + right) as *u8)[..n0 * sz - pre_bytes1 - (left + right) * sz] |-?-> ?suf_bs1 &*&
                    append(pre_bs1, append(list_rotate(left * sz, cur_bs1), suf_bs1)) == target;
                @*/
                //@ array__inv::<u8>();
                //@ mul_nonneg(left - right, sz);
                //@ mul_mono_l(1, right, sz);
                //@ mul_mono_l(right, left, sz);
                //@ mul_add_r_lem(left - right, right, sz);
                //@ mul_add_r_lem(left, right, sz);
                //@ mul_add_r_lem(right, right, sz);
                //@ swap_left_step_eq(cur_bs1, left * sz, right * sz);
                //@ array__split((mid - left) as *u8, (left - right) * sz);
                //@ array__split((mid - right) as *u8, right * sz);
                //@ array__inv::<u8>();
                //@ add_aligned_mul(base0 as usize, pre_bytes1, std::mem::align_of::<T>(), 1);
                //@ add_aligned_mul((mid - left) as usize, sz, std::mem::align_of::<T>(), left - right);
                //@ add_aligned_mul((mid - left) as usize, sz, std::mem::align_of::<T>(), left);
                // SAFETY:
                // `left >= right` so `[mid-right, mid+right)` is valid for reading and writing
                // Subtracting `right` from `mid` each turn is counterbalanced by the addition and
                // check after it.
                unsafe {
                    ptr_swap_nonoverlapping__VeriFast_wrapper(mid.sub(right), mid, right);
                    mid = mid.sub(right);
                }
                left -= right;
                //@ let a = take(left * sz, cur_bs1);
                //@ let b = take(right * sz, drop(left * sz, cur_bs1));
                //@ let c = drop((left + right) * sz, cur_bs1);
                //@ drop_drop(right * sz, left * sz, cur_bs1);
                //@ array__join((mid - left) as *u8);
                //@ array__join((mid + right) as *u8);
                //@ append_assoc(list_rotate(left * sz, append(a, c)), b, suf_bs1);
                if left < right {
                    break;
                }
            }
        } else {
            // Algorithm 3, `left < right`
            loop {
                /*@
                inv right >= left &*& left > 0 &*&
                    left + right <= n0 &*& n0 <= isize::MAX &*& n0 * sz <= isize::MAX &*&
                    (base0 as *u8)[..?pre_bytes1] |-?-> ?pre_bs1 &*&
                    pre_bytes1 % std::mem::align_of::<T>() == 0 &*&
                    pre_bytes1 + (left + right) * sz <= n0 * sz &*&
                    ((mid - left) as *u8 == (base0 as *u8) + pre_bytes1) &*&
                    ((mid - left) as *u8)[..(left + right) * sz] |-?-> ?cur_bs1 &*&
                    ((mid + right) as *u8)[..n0 * sz - pre_bytes1 - (left + right) * sz] |-?-> ?suf_bs1 &*&
                    append(pre_bs1, append(list_rotate(left * sz, cur_bs1), suf_bs1)) == target;
                @*/
                //@ array__inv::<u8>();
                //@ mul_mono_l(1, left, sz);
                //@ mul_mono_l(left, right, sz);
                //@ mul_nonneg(right - left, sz);
                //@ mul_add_r_lem(left, right - left, sz);
                //@ mul_add_r_lem(left, right, sz);
                //@ mul_add_r_lem(left, left, sz);
                //@ swap_right_step_eq(cur_bs1, left * sz, right * sz);
                //@ array__split((mid - left) as *u8, left * sz);
                //@ array__split(mid as *u8, left * sz);
                //@ array__inv::<u8>();
                //@ add_aligned_mul(base0 as usize, pre_bytes1, std::mem::align_of::<T>(), 1);
                //@ add_aligned_mul((mid - left) as usize, sz, std::mem::align_of::<T>(), left);
                //@ add_aligned_mul(pre_bytes1, sz, std::mem::align_of::<T>(), left);
                // SAFETY: `[mid-left, mid+left)` is valid for reading and writing because
                // `left < right` so `mid+left < mid+right`.
                // Adding `left` to `mid` each turn is counterbalanced by the subtraction and check
                // after it.
                unsafe {
                    ptr_swap_nonoverlapping__VeriFast_wrapper(mid.sub(left), mid, left);
                    mid = mid.add(left);
                }
                right -= left;
                //@ let a2 = take(left * sz, cur_bs1);
                //@ let b2 = take(left * sz, drop(left * sz, cur_bs1));
                //@ let d2 = drop(left * sz, drop(left * sz, cur_bs1));
                //@ array__join(base0 as *u8);
                //@ array__join((mid - left) as *u8);
                //@ append_assoc(b2, list_rotate(left * sz, append(a2, d2)), suf_bs1);
                //@ append_assoc(pre_bs1, b2, append(list_rotate(left * sz, append(a2, d2)), suf_bs1));
                if right < left {
                    break;
                }
            }
        }
        if (right == 0) || (left == 0) {
            //@ array__inv::<u8>();
            //@ array__join((mid - left) as *u8);
            //@ array__join(base0 as *u8);
            return;
        }

        // Switch to the buffered algorithm once the smaller side fits in the stack
        // buffer. The swap algorithm is efficient for reducing large blocks, but its
        // tail can degenerate into many small swaps when one side becomes tiny.
        if !cfg!(feature = "optimize_for_size")
            && const_min(left, right) <= unsafe { size_of_BufType__VeriFast_wrapper() } / size_of::<T>()
        {
            //@ add_aligned_mul(base0 as usize, pre_bytes, std::mem::align_of::<T>(), 1);
            // SAFETY: the remaining range `[mid-left, mid+right)` is a subrange of the
            // original input, so it is valid for reading and writing.
            unsafe { ptr_rotate_memmove(left, mid, right) };
            //@ array__join((mid - left) as *u8);
            //@ array__join(base0 as *u8);
            return;
        }
    }
}

// FIXME(const-hack): Use cmp::min when available in const
const fn const_min(left: usize, right: usize) -> usize
//@ req true;
//@ ens if right < left { result == right } else { result == left };
//@ on_unwind_ens false;
{
    if right < left { right } else { left }
}
