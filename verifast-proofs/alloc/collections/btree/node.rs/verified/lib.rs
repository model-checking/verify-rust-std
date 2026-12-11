#![no_std]
#![allow(internal_features)]
#![allow(incomplete_features)]
#![feature(allocator_api)]
#![feature(core_intrinsics)]
#![feature(rustc_attrs)]
#![feature(dropck_eyepatch)]
#![feature(box_into_inner)]
#![feature(new_zeroed_alloc)]
#![feature(slice_ptr_get)]
#![feature(maybe_uninit_slice)]
#![feature(maybe_uninit_array_assume_init)]
#![feature(ptr_as_uninit)]
#![feature(array_ptr_get)]
#![feature(const_option_ops)]
#![feature(const_trait_impl)]

extern crate alloc as std;

pub mod alloc {
    pub use std::alloc::{Allocator, Global, Layout};

    pub trait AllocatorClone: Allocator + Clone {}
    impl<A: Allocator + Clone> AllocatorClone for A {}
}

pub use std::boxed as boxed;

pub mod btree {
    pub mod borrow;
    pub mod mem {
        use core::{intrinsics, mem, ptr};

        #[inline]
        pub fn take_mut<T>(v: &mut T, change: impl FnOnce(T) -> T) {
            replace(v, |value| (change(value), ()))
        }

        pub(crate) struct PanicGuard;
        /*@
        pred <PanicGuard>.own(t, v) = true;
        @*/
        impl Drop for PanicGuard {
            fn drop(&mut self) {
                intrinsics::abort()
            }
        }

        #[inline]
        pub fn replace<T, R>(v: &mut T, change: impl FnOnce(T) -> (T, R)) -> R {
            let guard = PanicGuard;
            let value = unsafe { ptr::read(v) };
            let (new_value, ret) = change(value);
            unsafe {
                ptr::write(v, new_value);
            }
            mem::forget(guard);
            ret
        }
    }
    pub mod node;
}

/*@

pred own_val<T>(t: thread_id_t, v: T) = (<T>.own)(t, v);

fix all_init<T>(ms: list<std::mem::MaybeUninit<T>>) -> bool {
    match ms {
        nil => true,
        cons(m, ms0) => m.inner() != none && all_init(ms0)
    }
}

fix unwrap_opt<t>(o: option<t>) -> t {
    match o {
        some(v) => v,
        none => default_value
    }
}

fix mu_vals<T>(ms: list<std::mem::MaybeUninit<T>>) -> list<T> {
    match ms {
        nil => nil,
        cons(m, ms0) => cons(unwrap_opt(m.inner()), mu_vals(ms0))
    }
}

lem mu_vals_length<T>(ms: list<std::mem::MaybeUninit<T>>)
    req true;
    ens length(mu_vals(ms)) == length(ms);
{
    match ms {
        nil => {}
        cons(m, ms0) => { mu_vals_length(ms0); }
    }
}

lem all_init_append<T>(a: list<std::mem::MaybeUninit<T>>, b: list<std::mem::MaybeUninit<T>>)
    req true;
    ens all_init(append(a, b)) == (all_init(a) && all_init(b)) &*&
        mu_vals(append(a, b)) == append(mu_vals(a), mu_vals(b));
{
    match a {
        nil => {}
        cons(x, a0) => { all_init_append(a0, b); }
    }
}

lem all_init_take_drop<T>(n: i32, ms: list<std::mem::MaybeUninit<T>>)
    req 0 <= n &*& n <= length(ms);
    ens all_init(ms) == (all_init(take(n, ms)) && all_init(drop(n, ms))) &*&
        mu_vals(take(n, ms)) == take(n, mu_vals(ms)) &*&
        mu_vals(drop(n, ms)) == drop(n, mu_vals(ms));
{
    append_take_drop_n(ms, n);
    all_init_append(take(n, ms), drop(n, ms));
    mu_vals_length(take(n, ms));
    take_append_l(n, mu_vals(take(n, ms)), mu_vals(drop(n, ms)));
    drop_append(n, mu_vals(take(n, ms)), mu_vals(drop(n, ms)));
}

lem all_init_nth<T>(i: i32, ms: list<std::mem::MaybeUninit<T>>)
    req 0 <= i &*& i < length(ms) &*& all_init(ms) == true;
    ens nth(i, ms).inner() == some(nth(i, mu_vals(ms)));
{
    match ms {
        nil => {}
        cons(m, ms0) => {
            if i == 0 {
                match m.inner() { none => {} some(v) => {} }
            } else {
                all_init_nth(i - 1, ms0);
            }
        }
    }
}

lem mul_mono_l(a: i32, b: i32, c: i32)
    req a <= b &*& 0 <= c;
    ens a * c <= b * c;
{
    let i = 0;
    while i < c
        inv 0 <= i &*& i <= c &*& a * i <= b * i;
        decreases c - i;
    {
        i = i + 1;
    }
}

lem mul_dist_r(a: i32, b: i32, c: i32)
    req true;
    ens (a + b) * c == a * c + b * c;
{
    if c >= 0 {
        let i = 0;
        while i < c
            inv 0 <= i &*& i <= c &*& (a + b) * i == a * i + b * i;
            decreases c - i;
        {
            i = i + 1;
        }
    } else {
        let i = 0;
        while i > c
            inv c <= i &*& i <= 0 &*& (a + b) * i == a * i + b * i;
            decreases i - c;
        {
            i = i - 1;
        }
    }
}

lem mod_add_mul(a: i32, q: i32, d: i32)
    req 0 < d &*& 0 <= a &*& 0 <= q &*& a % d == 0;
    ens (a + q * d) % d == 0;
{
    div_rem_nonneg(a, d);
    let r = a / d;
    mul_dist_r(r, q, d);
    mul_mono_l(0, q, d);
    div_rem_nonneg(a + q * d, d);
    let rem = (a + q * d) % d;
    let quo = (a + q * d) / d;
    if rem > 0 {
        if quo >= r + q {
            mul_mono_l(r + q, quo, d);
        } else {
            mul_mono_l(quo + 1, r + q, d);
        }
    }
}

lem ptr_add_step_aligned<T>(p: *T)
    req (p as usize) % std::mem::align_of::<T>() == 0 &*&
        0 <= (p as usize) &*& (p as usize) + std::mem::size_of::<T>() <= usize::MAX &*&
        std::mem::size_of::<T>() % std::mem::align_of::<T>() == 0;
    ens ((p + 1) as usize) % std::mem::align_of::<T>() == 0;
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    let sz = std::mem::size_of::<T>();
    let al = std::mem::align_of::<T>();
    div_rem_nonneg(sz, al);
    mod_add_mul(p as usize, sz / al, al);
}



lem drop_cons_nth<t>(i: i32, xs: list<t>)
    req 0 <= i &*& i < length(xs);
    ens drop(i, xs) == cons(nth(i, xs), drop(i + 1, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if i > 0 { drop_cons_nth(i - 1, xs0); }
        }
    }
}

lem append_take_nth_drop<t>(i: i32, xs: list<t>)
    req 0 <= i &*& i < length(xs);
    ens append(take(i, xs), cons(nth(i, xs), drop(i + 1, xs))) == xs;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if i > 0 { append_take_nth_drop(i - 1, xs0); }
        }
    }
}

lem take_plus_one<t>(i: i32, xs: list<t>)
    req 0 <= i &*& i < length(xs);
    ens take(i + 1, xs) == append(take(i, xs), cons(nth(i, xs), nil));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if i > 0 { take_plus_one(i - 1, xs0); }
        }
    }
}

lem take_take<t>(n: i32, m: i32, xs: list<t>)
    req 0 <= n &*& n <= m;
    ens take(n, take(m, xs)) == take(n, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if n > 0 { take_take(n - 1, m - 1, xs0); }
        }
    }
}

lem drop_take<t>(n: i32, m: i32, xs: list<t>)
    req 0 <= n &*& 0 <= m;
    ens drop(n, take(n + m, xs)) == take(m, drop(n, xs));
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if n > 0 { drop_take(n - 1, m, xs0); }
        }
    }
}

lem drop_drop<t>(n: i32, m: i32, xs: list<t>)
    req 0 <= n &*& 0 <= m;
    ens drop(m, drop(n, xs)) == drop(n + m, xs);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if n > 0 { drop_drop(n - 1, m, xs0); }
        }
    }
}

lem drop_append_l<t>(n: i32, xs: list<t>, ys: list<t>)
    req 0 <= n &*& n <= length(xs);
    ens drop(n, append(xs, ys)) == append(drop(n, xs), ys);
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            if n > 0 { drop_append_l(n - 1, xs0, ys); }
        }
    }
}

fix bytes_encode_vals<T>(sz: usize, bs: list<option<u8>>, vs: list<T>) -> bool {
    match vs {
        nil => bs == nil,
        cons(v, vs0) =>
            length(bs) >= sz &&
            of_u8s_::<T>(take(sz, bs)) == some(v) &&
            bytes_encode_vals(sz, drop(sz, bs), vs0)
    }
}

lem bytes_encode_vals_len<T>(vs: list<T>, sz: usize, bs: list<option<u8>>)
    req 0 <= sz &*& bytes_encode_vals(sz, bs, vs) == true;
    ens length(bs) == length(vs) * sz;
{
    match vs {
        nil => {}
        cons(v, vs0) => {
            bytes_encode_vals_len(vs0, sz, drop(sz, bs));
            mul_dist_r(1, length(vs0), sz);
        }
    }
}

lem bytes_encode_vals_take_drop<T>(vs: list<T>, sz: usize, k: i32, bs: list<option<u8>>)
    req 0 <= sz &*& bytes_encode_vals(sz, bs, vs) == true &*& 0 <= k &*& k <= length(vs);
    ens bytes_encode_vals(sz, take(k * sz, bs), take(k, vs)) == true &*&
        bytes_encode_vals(sz, drop(k * sz, bs), drop(k, vs)) == true;
{
    match vs {
        nil => {}
        cons(v, vs0) => {
            if k == 0 {
            } else {
                bytes_encode_vals_len(vs, sz, bs);
                mul_dist_r(1, k - 1, sz);
                mul_mono_l(0, k - 1, sz);
                mul_mono_l(k, length(vs), sz);
                bytes_encode_vals_take_drop(vs0, sz, k - 1, drop(sz, bs));
                take_take(sz, k * sz, bs);
                drop_take(sz, (k - 1) * sz, bs);
                drop_drop(sz, (k - 1) * sz, bs);
            }
        }
    }
}

lem bytes_encode_vals_append<T>(vs1: list<T>, sz: usize, bs1: list<option<u8>>, bs2: list<option<u8>>, vs2: list<T>)
    req 0 <= sz &*& bytes_encode_vals(sz, bs1, vs1) == true &*& bytes_encode_vals(sz, bs2, vs2) == true;
    ens bytes_encode_vals(sz, append(bs1, bs2), append(vs1, vs2)) == true;
{
    match vs1 {
        nil => {}
        cons(v, vs0) => {
            bytes_encode_vals_len(vs1, sz, bs1);
            mul_dist_r(1, length(vs0), sz);
            mul_mono_l(0, length(vs0), sz);
            take_append_l(sz, bs1, bs2);
            drop_append_l(sz, bs1, bs2);
            bytes_encode_vals_append(vs0, sz, drop(sz, bs1), bs2, vs2);
        }
    }
}

lem array_to_u8s_enc<T>(p: *T, n: usize) -> list<option<u8>>
    req array::<T>(p, n, ?vs);
    ens (p as *u8)[..n * std::mem::size_of::<T>()] |-?-> result &*&
        bytes_encode_vals(std::mem::size_of::<T>(), result, vs) == true &*&
        length(result) == n * std::mem::size_of::<T>() &*&
        (n == 0 || (p as usize) % std::mem::align_of::<T>() == 0);
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    let sz = std::mem::size_of::<T>();
    if n == 0 {
        open array::<T>(p, 0, vs);
        close array_::<u8>(p as *u8, 0, nil);
        return nil;
    } else {
        open array::<T>(p, n, vs);
        match vs {
            nil => {}
            cons(v, vs0) => {
                to_u8s_::<T>(p);
                assert (p as *u8)[..sz] |-?-> ?b0;
                let bs_rest = array_to_u8s_enc::<T>(p + 1, n - 1);
                mul_dist_r(1, n - 1, sz);
                mul_mono_l(0, n - 1, sz);
                array__join::<u8>(p as *u8);
                let res = append(b0, bs_rest);
                take_append_l(sz, b0, bs_rest);
                drop_append(sz, b0, bs_rest);
                return res;
            }
        }
    }
}

lem u8s_to_array_enc<T>(vs: list<T>, p: *T)
    req (p as *u8)[..length(vs) * std::mem::size_of::<T>()] |-?-> ?bs &*&
        bytes_encode_vals(std::mem::size_of::<T>(), bs, vs) == true &*&
        (length(vs) == 0 || (p as usize) % std::mem::align_of::<T>() == 0) &*&
        std::mem::size_of::<T>() % std::mem::align_of::<T>() == 0;
    ens array::<T>(p, length(vs), vs);
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    let sz = std::mem::size_of::<T>();
    let n = length(vs);
    let i = 0;
    close array::<T>(p, 0, nil);
    while i < n
        inv 0 <= i &*& i <= n &*&
            array::<T>(p, i, take(i, vs)) &*&
            ((p + i) as *u8)[..(n - i) * sz] |-?-> ?rem_bs &*&
            bytes_encode_vals(sz, rem_bs, drop(i, vs)) == true &*&
            (i == n || ((p + i) as usize) % std::mem::align_of::<T>() == 0);
        decreases n - i;
    {
        drop_cons_nth(i, vs);
        let vi = nth(i, vs);
        let rem_vs = drop(i + 1, vs);
        mul_dist_r(1, n - i - 1, sz);
        mul_mono_l(0, n - i - 1, sz);
        array__split::<u8>((p + i) as *u8, sz);
        from_u8s_::<T>(p + i);
        if i + 1 < n {
            ptr_add_step_aligned::<T>(p + i);
        }
        close array::<T>(p + i + 1, 0, nil);
        close array::<T>(p + i, 1, cons(vi, nil));
        array_join::<T>(p);
        take_plus_one(i, vs);
        i = i + 1;
    }
    open array_::<u8>((p + n) as *u8, 0, _);
}

lem ptr_within_limits_array_subrange<T>(p: *T, n: usize, i: usize)
    req array::<T>(p, n, ?vs) &*& 0 <= i &*& i <= n;
    ens array::<T>(p, n, vs) &*&
        (n == 0 || (pointer_within_limits(p + i) == true && ((p + i) as usize) % std::mem::align_of::<T>() == 0));
{
    if n == 0 {
    } else {
        std::alloc::is_valid_layout_size_of_align_of::<T>();
        std::type_size_align_multiple::<T>();
        if i == n {
            let bs = array_to_u8s_enc::<T>(p, n);
            let sz = std::mem::size_of::<T>();
            let al = std::mem::align_of::<T>();
            mul_mono_l(0, n, sz);
            // pointer_within_limits(p + n) from byte array end!
            array__split::<u8>(p as *u8, n * sz);
            open array_::<u8>((p + n) as *u8, 0, _);
            close array_::<u8>((p + n) as *u8, 0, nil);
            array__join::<u8>(p as *u8);
            div_rem_nonneg(sz, al);
            mul_mono_l(0, n, sz / al);
            // (p + n) % al == 0
            let k = 0;
            while k < n
                inv 0 <= k &*& k <= n &*& ((p + k) as usize) % al == 0 &*&
                    0 <= ((p + k) as usize) &*& ((p + k) as usize) + (n - k) * sz <= usize::MAX;
                decreases n - k;
            {
                mul_dist_r(1, n - k - 1, sz);
                mul_mono_l(0, n - k - 1, sz);
                ptr_add_step_aligned::<T>(p + k);
                k = k + 1;
            }
            u8s_to_array_enc::<T>(vs, p);
        } else {
            array_split::<T>(p, i);
            open array::<T>(p + i, n - i, drop(i, vs));
            to_u8s_::<T>(p + i);
            from_u8s_::<T>(p + i);
            close array::<T>(p + i, n - i, drop(i, vs));
            array_join::<T>(p);
        }
    }
}

lem array_elem_get<T>(p: *T, n: usize, i: usize)
    req [?f]array::<T>(p, n, ?vs) &*& 0 <= i &*& i < n;
    ens [f]array::<T>(p, i, take(i, vs)) &*& [f](*(p + i) |-> nth(i, vs)) &*& [f]array::<T>(p + i + 1, n - i - 1, drop(i + 1, vs));
{
    array_split::<T>(p, i);
    drop_cons_nth(i, vs);
    open [f]array::<T>(p + i, n - i, drop(i, vs));
}

lem array_elem_put<T>(p: *T, i: usize, xs: list<T>, v: T, ys: list<T>)
    req [?f]array::<T>(p, i, xs) &*& [f](*(p + i) |-> v) &*& [f]array::<T>(p + i + 1, length(ys), ys);
    ens [f]array::<T>(p, i + 1 + length(ys), append(xs, cons(v, ys)));
{
    close [f]array::<T>(p + i, 1 + length(ys), cons(v, ys));
    array_join::<T>(p);
}


lem foreach_MaybeUninit_own_intro<T>(t: thread_id_t, ms: list<std::mem::MaybeUninit<T>>)
    req true;
    ens foreach(ms, own::<std::mem::MaybeUninit<T>>(t));
{
    let n = length(ms);
    let i = n;
    close foreach(drop(i, ms), own::<std::mem::MaybeUninit<T>>(t));
    while i > 0
        inv 0 <= i &*& i <= n &*& foreach(drop(i, ms), own::<std::mem::MaybeUninit<T>>(t));
        decreases i;
    {
        drop_cons_nth(i - 1, ms);
        std::mem::close_MaybeUninit_own::<T>(t, nth(i - 1, ms));
        close own::<std::mem::MaybeUninit<T>>(t)(nth(i - 1, ms));
        close foreach(drop(i - 1, ms), own::<std::mem::MaybeUninit<T>>(t));
        i = i - 1;
    }
}

lem foreach_MaybeUninit_own_drop<T>(t: thread_id_t, ms: list<std::mem::MaybeUninit<T>>)
    req foreach(ms, own::<std::mem::MaybeUninit<T>>(t));
    ens true;
{
    let n = length(ms);
    let i = 0;
    while i < n
        inv 0 <= i &*& i <= n &*& foreach(drop(i, ms), own::<std::mem::MaybeUninit<T>>(t));
        decreases n - i;
    {
        drop_cons_nth(i, ms);
        open foreach(drop(i, ms), own::<std::mem::MaybeUninit<T>>(t));
        open own::<std::mem::MaybeUninit<T>>(t)(nth(i, ms));
        std::mem::open_MaybeUninit_own::<T>(t, nth(i, ms));
        i = i + 1;
    }
    open foreach(drop(n, ms), own::<std::mem::MaybeUninit<T>>(t));
}



pred hold_array<T>(f: real, p: *T, n: usize, xs: list<T>) = [f]p[..n] |-> xs;

lem array_elems_roundtrip<T, N>(p: *[T; N])
    req [?f](p as *T)[..int_of_const(typeid(N))] |-> ?elems;
    ens [f](p as *T)[..int_of_const(typeid(N))] |-> elems &*&
        Array_elems::<T, N>(Array_of_elems::<T, N>(elems)) == elems;
{
    close hold_array::<T>(f / 2, p as *T, int_of_const(typeid(N)), elems);
    array_to_Array::<T, N>(p);
    Array_to_array::<T, N>(p);
    open hold_array::<T>(f / 2, p as *T, int_of_const(typeid(N)), elems);
}

lem all_init_to_mu_all_init<T>(xs: list<std::mem::MaybeUninit<T>>)
    req all_init(xs) == true;
    ens std::mu_all_init(xs) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            all_init_to_mu_all_init(xs0);
        }
    }
}

lem foreach_split_at<t>(n: i32, xs: list<t>, p: pred(t))
    req foreach(xs, p) &*& 0 <= n &*& n <= length(xs);
    ens foreach(take(n, xs), p) &*& foreach(drop(n, xs), p);
{
    if n == 0 {
        close foreach(nil, p);
    } else {
        open foreach(xs, p);
        match xs {
            nil => {}
            cons(x, xs0) => {
                foreach_split_at(n - 1, xs0, p);
                close foreach(cons(x, take(n - 1, xs0)), p);
            }
        }
    }
}

lem foreach_join_lists<t>(xs: list<t>, ys: list<t>, p: pred(t))
    req foreach(xs, p) &*& foreach(ys, p);
    ens foreach(append(xs, ys), p);
{
    open foreach(xs, p);
    match xs {
        nil => {}
        cons(x, xs0) => {
            foreach_join_lists(xs0, ys, p);
            close foreach(cons(x, append(xs0, ys)), p);
        }
    }
}

lem all_init_slice_insert<T>(ms: list<std::mem::MaybeUninit<T>>, len: i32, idx: i32, v: T)
    req 0 <= idx &*& idx <= len &*& len < length(ms) &*& all_init(take(len, ms)) == true;
    ens all_init(append(take(idx, ms), cons(std::mem::MaybeUninit::new(v), take(len - idx, drop(idx, ms))))) == true &*&
        mu_vals(append(take(idx, ms), cons(std::mem::MaybeUninit::new(v), take(len - idx, drop(idx, ms))))) ==
            append(take(idx, mu_vals(take(len, ms))), cons(v, drop(idx, mu_vals(take(len, ms))))) &*&
        nth(idx, append(append(take(idx, ms), cons(std::mem::MaybeUninit::new(v), take(len - idx, drop(idx, ms)))), drop(len + 1, ms))) == std::mem::MaybeUninit::new(v);
{
    take_take(idx, len, ms);
    drop_take(idx, len - idx, ms);
    all_init_take_drop(idx, take(len, ms));
    all_init_append(take(idx, ms), cons(std::mem::MaybeUninit::new(v), take(len - idx, drop(idx, ms))));
    nth_append_r(take(idx, ms), cons(std::mem::MaybeUninit::new(v), take(len - idx, drop(idx, ms))), 0);
    nth_append(append(take(idx, ms), cons(std::mem::MaybeUninit::new(v), take(len - idx, drop(idx, ms)))), drop(len + 1, ms), idx);
}

lem all_init_slice_remove<T>(ms: list<std::mem::MaybeUninit<T>>, ms1: list<std::mem::MaybeUninit<T>>, len: i32, idx: i32)
    req 0 <= idx &*& idx < len &*& len <= length(ms) &*&
        all_init(take(len, ms)) == true &*&
        take(len - 1, ms1) == append(take(idx, take(len, ms)), drop(idx + 1, take(len, ms)));
    ens all_init(take(len - 1, ms1)) == true &*&
        mu_vals(take(len - 1, ms1)) == append(take(idx, mu_vals(take(len, ms))), drop(idx + 1, mu_vals(take(len, ms))));
{
    all_init_take_drop(idx, take(len, ms));
    all_init_take_drop(idx + 1, take(len, ms));
    all_init_append(take(idx, take(len, ms)), drop(idx + 1, take(len, ms)));
}

lem finalize_remove_array<T>(
    t: thread_id_t,
    p: *std::mem::MaybeUninit<T>,
    cap: usize,
    len: usize,
    idx: usize,
    old_ms: list<std::mem::MaybeUninit<T>>,
    removed: T
)
    req 0 <= idx &*& idx < len &*& len <= cap &*& length(old_ms) == cap &*&
        array::<std::mem::MaybeUninit<T>>(p, len, ?pref) &*&
        array::<std::mem::MaybeUninit<T>>(p + len, cap - len, ?suf) &*&
        take(len - 1, pref) == append(take(idx, take(len, old_ms)), drop(idx + 1, take(len, old_ms))) &*&
        all_init(take(len, old_ms)) == true &*&
        nth(idx, old_ms).inner() == some(removed) &*&
        foreach(mu_vals(take(len, old_ms)), own::<T>(t));
    ens array::<std::mem::MaybeUninit<T>>(p, cap, ?new_ms) &*&
        all_init(take(len - 1, new_ms)) == true &*&
        foreach(mu_vals(take(len - 1, new_ms)), own::<T>(t)) &*&
        <T>.own(t, removed);
{
    array_join::<std::mem::MaybeUninit<T>>(p);
    let new_ms = append(pref, suf);
    take_append_l(len - 1, pref, suf);
    all_init_slice_remove::<T>(old_ms, new_ms, len, idx);
    mu_vals_length(take(len, old_ms));
    all_init_nth(idx, take(len, old_ms));
    nth_take(idx, len, old_ms);
    foreach_split_at::<T>(idx, mu_vals(take(len, old_ms)), own::<T>(t));
    drop_cons_nth(idx, mu_vals(take(len, old_ms)));
    open foreach(drop(idx, mu_vals(take(len, old_ms))), own::<T>(t));
    open own::<T>(t)(removed);
    foreach_join_lists::<T>(take(idx, mu_vals(take(len, old_ms))), drop(idx + 1, mu_vals(take(len, old_ms))), own::<T>(t));
}

lem finalize_append_one_and_slice<T>(
    t: thread_id_t,
    p: *std::mem::MaybeUninit<T>,
    cap: usize,
    llen: usize,
    rlen: usize,
    old_l: list<std::mem::MaybeUninit<T>>,
    old_r: list<std::mem::MaybeUninit<T>>,
    mid_val: T
)
    req 0 <= llen &*& 0 <= rlen &*& llen + 1 + rlen <= cap &*&
        length(old_l) == cap &*& length(old_r) == cap &*&
        array::<std::mem::MaybeUninit<T>>(p, llen + 1, take(llen + 1, take(llen + 1 + rlen, append(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), drop(llen + 1, old_l)))))) &*&
        array::<std::mem::MaybeUninit<T>>(p + (llen + 1), rlen, take(rlen, old_r)) &*&
        array::<std::mem::MaybeUninit<T>>(p + (llen + 1 + rlen), cap - (llen + 1 + rlen), ?suf) &*&
        all_init(take(llen, old_l)) == true &*&
        foreach(mu_vals(take(llen, old_l)), own::<T>(t)) &*&
        <T>.own(t, mid_val) &*&
        all_init(take(rlen, old_r)) == true &*&
        foreach(mu_vals(take(rlen, old_r)), own::<T>(t));
    ens array::<std::mem::MaybeUninit<T>>(p, cap, ?new_ms) &*&
        all_init(take(llen + 1 + rlen, new_ms)) == true &*&
        foreach(mu_vals(take(llen + 1 + rlen, new_ms)), own::<T>(t));
{
    let lk_mu1 = append(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), drop(llen + 1, old_l)));
    array_join::<std::mem::MaybeUninit<T>>(p);
    array_join::<std::mem::MaybeUninit<T>>(p);
    take_take(llen + 1, llen + 1 + rlen, lk_mu1);
    append_assoc(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), nil), drop(llen + 1, old_l));
    take_append_l(llen + 1, append(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), nil)), drop(llen + 1, old_l));
    let pref = append(append(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), nil)), take(rlen, old_r));
    take_append_l(llen + 1 + rlen, pref, suf);
    all_init_append(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), nil));
    all_init_append(append(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), nil)), take(rlen, old_r));
    close own::<T>(t)(mid_val);
    close foreach(nil, own::<T>(t));
    close foreach(cons(mid_val, nil), own::<T>(t));
    foreach_join_lists::<T>(mu_vals(take(llen, old_l)), cons(mid_val, nil), own::<T>(t));
    foreach_join_lists::<T>(append(mu_vals(take(llen, old_l)), cons(mid_val, nil)), mu_vals(take(rlen, old_r)), own::<T>(t));
}

lem own_after_slice_remove<T>(
    t: thread_id_t,
    old_ms: list<std::mem::MaybeUninit<T>>,
    new_ms: list<std::mem::MaybeUninit<T>>,
    len: usize,
    idx: usize,
    removed: T
)
    req 0 <= idx &*& idx < len &*& len <= length(old_ms) &*&
        take(len - 1, new_ms) == append(take(idx, take(len, old_ms)), drop(idx + 1, take(len, old_ms))) &*&
        all_init(take(len, old_ms)) == true &*&
        nth(idx, old_ms).inner() == some(removed) &*&
        foreach(mu_vals(take(len, old_ms)), own::<T>(t));
    ens all_init(take(len - 1, new_ms)) == true &*&
        foreach(mu_vals(take(len - 1, new_ms)), own::<T>(t)) &*&
        <T>.own(t, removed);
{
    all_init_slice_remove::<T>(old_ms, new_ms, len, idx);
    mu_vals_length(take(len, old_ms));
    all_init_nth(idx, take(len, old_ms));
    nth_take(idx, len, old_ms);
    foreach_split_at::<T>(idx, mu_vals(take(len, old_ms)), own::<T>(t));
    drop_cons_nth(idx, mu_vals(take(len, old_ms)));
    open foreach(drop(idx, mu_vals(take(len, old_ms))), own::<T>(t));
    open own::<T>(t)(removed);
    foreach_join_lists::<T>(take(idx, mu_vals(take(len, old_ms))), drop(idx + 1, mu_vals(take(len, old_ms))), own::<T>(t));
}

lem own_after_append_one_and_slice<T>(
    t: thread_id_t,
    old_l: list<std::mem::MaybeUninit<T>>,
    old_r: list<std::mem::MaybeUninit<T>>,
    new_l: list<std::mem::MaybeUninit<T>>,
    llen: usize,
    rlen: usize,
    mid_val: T
)
    req 0 <= llen &*& 0 <= rlen &*& llen + 1 + rlen <= length(old_l) &*& rlen <= length(old_r) &*&
        new_l == append(
            take(llen + 1, append(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), drop(llen + 1, old_l)))),
            append(take(rlen, drop(0, old_r)), drop(llen + 1 + rlen, append(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), drop(llen + 1, old_l)))))
        ) &*&
        all_init(take(llen, old_l)) == true &*&
        foreach(mu_vals(take(llen, old_l)), own::<T>(t)) &*&
        <T>.own(t, mid_val) &*&
        all_init(take(rlen, old_r)) == true &*&
        foreach(mu_vals(take(rlen, old_r)), own::<T>(t));
    ens all_init(take(llen + 1 + rlen, new_l)) == true &*&
        foreach(mu_vals(take(llen + 1 + rlen, new_l)), own::<T>(t));
{
    let lk1 = append(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), drop(llen + 1, old_l)));
    append_assoc(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), nil), drop(llen + 1, old_l));
    let p1 = append(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), nil));
    take_append_l(llen + 1, p1, drop(llen + 1, old_l));
    append_assoc(p1, take(rlen, old_r), drop(llen + 1 + rlen, lk1));
    take_append_l(llen + 1 + rlen, append(p1, take(rlen, old_r)), drop(llen + 1 + rlen, lk1));
    all_init_append(take(llen, old_l), cons(std::mem::MaybeUninit::new(mid_val), nil));
    all_init_append(p1, take(rlen, old_r));
    close own::<T>(t)(mid_val);
    close foreach(nil, own::<T>(t));
    close foreach(cons(mid_val, nil), own::<T>(t));
    foreach_join_lists::<T>(mu_vals(take(llen, old_l)), cons(mid_val, nil), own::<T>(t));
    foreach_join_lists::<T>(append(mu_vals(take(llen, old_l)), cons(mid_val, nil)), mu_vals(take(rlen, old_r)), own::<T>(t));
}

lem own_after_replace_at<T>(
    t: thread_id_t,
    ms: list<std::mem::MaybeUninit<T>>,
    len: usize,
    idx: usize,
    new_val: T,
    old_val: T
)
    req 0 <= idx &*& idx < len &*& len <= length(ms) &*&
        all_init(take(len, ms)) == true &*&
        foreach(mu_vals(take(len, ms)), own::<T>(t)) &*&
        nth(idx, ms).inner() == some(old_val) &*&
        <T>.own(t, new_val);
    ens all_init(take(len, append(take(idx, ms), cons(std::mem::MaybeUninit::new(new_val), drop(idx + 1, ms))))) == true &*&
        foreach(mu_vals(take(len, append(take(idx, ms), cons(std::mem::MaybeUninit::new(new_val), drop(idx + 1, ms))))), own::<T>(t)) &*&
        <T>.own(t, old_val);
{
    let ms1 = append(take(idx, ms), cons(std::mem::MaybeUninit::new(new_val), drop(idx + 1, ms)));
    take_take(idx, len, ms);
    drop_take(idx + 1, len - idx - 1, ms);
    take_append(len, take(idx, ms), cons(std::mem::MaybeUninit::new(new_val), drop(idx + 1, ms)));
    all_init_take_drop(idx, take(len, ms));
    all_init_take_drop(idx + 1, take(len, ms));
    all_init_append(take(idx, ms), cons(std::mem::MaybeUninit::new(new_val), drop(idx + 1, take(len, ms))));
    mu_vals_length(take(len, ms));
    all_init_nth(idx, take(len, ms));
    nth_take(idx, len, ms);
    foreach_split_at::<T>(idx, mu_vals(take(len, ms)), own::<T>(t));
    drop_cons_nth(idx, mu_vals(take(len, ms)));
    open foreach(drop(idx, mu_vals(take(len, ms))), own::<T>(t));
    open own::<T>(t)(old_val);
    close own::<T>(t)(new_val);
    close foreach(cons(new_val, drop(idx + 1, mu_vals(take(len, ms)))), own::<T>(t));
    foreach_join_lists::<T>(take(idx, mu_vals(take(len, ms))), cons(new_val, drop(idx + 1, mu_vals(take(len, ms)))), own::<T>(t));
}

lem own_split_steal_left<T>(
    t: thread_id_t,
    ms: list<std::mem::MaybeUninit<T>>,
    llen: usize,
    count: usize,
    stolen: T
)
    req 0 < count &*& count <= llen &*& llen <= length(ms) &*&
        all_init(take(llen, ms)) == true &*&
        foreach(mu_vals(take(llen, ms)), own::<T>(t)) &*&
        nth(llen - count, ms).inner() == some(stolen);
    ens all_init(take(llen - count, ms)) == true &*&
        foreach(mu_vals(take(llen - count, ms)), own::<T>(t)) &*&
        <T>.own(t, stolen) &*&
        all_init(take(count - 1, drop(llen - count + 1, ms))) == true &*&
        foreach(mu_vals(take(count - 1, drop(llen - count + 1, ms))), own::<T>(t));
{
    let n = llen - count;
    take_take(n, llen, ms);
    drop_take(n + 1, count - 1, ms);
    all_init_take_drop(n, take(llen, ms));
    all_init_take_drop(n + 1, take(llen, ms));
    mu_vals_length(take(llen, ms));
    all_init_nth(n, take(llen, ms));
    nth_take(n, llen, ms);
    foreach_split_at::<T>(n, mu_vals(take(llen, ms)), own::<T>(t));
    drop_cons_nth(n, mu_vals(take(llen, ms)));
    open foreach(drop(n, mu_vals(take(llen, ms))), own::<T>(t));
    open own::<T>(t)(stolen);
}

lem own_join_steal_left<T>(
    t: thread_id_t,
    lk_mu: list<std::mem::MaybeUninit<T>>,
    rk_mu: list<std::mem::MaybeUninit<T>>,
    rk_mu1: list<std::mem::MaybeUninit<T>>,
    rk_mu2: list<std::mem::MaybeUninit<T>>,
    rk_mu3: list<std::mem::MaybeUninit<T>>,
    llen: usize,
    rlen: usize,
    count: usize,
    par_val: T
)
    req 0 < count &*& count <= llen &*& llen <= length(lk_mu) &*&
        0 <= rlen &*& rlen + count <= length(rk_mu) &*&
        length(rk_mu1) == length(rk_mu) &*&
        drop(count, take(rlen + count, rk_mu1)) == take(rlen, rk_mu) &*&
        rk_mu2 == append(take(0, rk_mu1), append(take(count - 1, drop(llen - count + 1, lk_mu)), drop(0 + (count - 1), rk_mu1))) &*&
        rk_mu3 == append(take(count - 1, rk_mu2), cons(std::mem::MaybeUninit::new(par_val), drop((count - 1) + 1, rk_mu2))) &*&
        all_init(take(count - 1, drop(llen - count + 1, lk_mu))) == true &*&
        foreach(mu_vals(take(count - 1, drop(llen - count + 1, lk_mu))), own::<T>(t)) &*&
        <T>.own(t, par_val) &*&
        all_init(take(rlen, rk_mu)) == true &*&
        foreach(mu_vals(take(rlen, rk_mu)), own::<T>(t));
    ens all_init(take(rlen + count, rk_mu3)) == true &*&
        foreach(mu_vals(take(rlen + count, rk_mu3)), own::<T>(t));
{
    let stolen_tail = take(count - 1, drop(llen - count + 1, lk_mu));
    length_drop(llen - count + 1, lk_mu);
    length_take(count - 1, drop(llen - count + 1, lk_mu));
    drop_take(llen - count + 1, count - 1, lk_mu);
    assert rk_mu2 == append(stolen_tail, drop(count - 1, rk_mu1));
    take_append_l(count - 1, stolen_tail, drop(count - 1, rk_mu1));
    drop_append(count, stolen_tail, drop(count - 1, rk_mu1));
    drop_drop(count - 1, 1, rk_mu1);
    assert drop(count, rk_mu2) == drop(count, rk_mu1);
    drop_take(count, rlen, rk_mu1);
    take_append(rlen + count, stolen_tail, cons(std::mem::MaybeUninit::new(par_val), drop(count, rk_mu1)));
    assert take(rlen + 1, cons(std::mem::MaybeUninit::new(par_val), drop(count, rk_mu1))) == cons(std::mem::MaybeUninit::new(par_val), take(rlen, drop(count, rk_mu1)));
    all_init_append(stolen_tail, cons(std::mem::MaybeUninit::new(par_val), take(rlen, rk_mu)));
    close own::<T>(t)(par_val);
    close foreach(cons(par_val, mu_vals(take(rlen, rk_mu))), own::<T>(t));
    foreach_join_lists::<T>(mu_vals(stolen_tail), cons(par_val, mu_vals(take(rlen, rk_mu))), own::<T>(t));
}

lem own_split_steal_right<T>(
    t: thread_id_t,
    ms: list<std::mem::MaybeUninit<T>>,
    rlen: usize,
    count: usize,
    stolen: T
)
    req 0 < count &*& count <= rlen &*& rlen <= length(ms) &*&
        all_init(take(rlen, ms)) == true &*&
        foreach(mu_vals(take(rlen, ms)), own::<T>(t)) &*&
        nth(count - 1, ms).inner() == some(stolen);
    ens all_init(take(count - 1, ms)) == true &*&
        foreach(mu_vals(take(count - 1, ms)), own::<T>(t)) &*&
        <T>.own(t, stolen) &*&
        all_init(take(rlen - count, drop(count, ms))) == true &*&
        foreach(mu_vals(take(rlen - count, drop(count, ms))), own::<T>(t));
{
    let n = count - 1;
    take_take(n, rlen, ms);
    drop_take(count, rlen - count, ms);
    all_init_take_drop(n, take(rlen, ms));
    all_init_take_drop(count, take(rlen, ms));
    mu_vals_length(take(rlen, ms));
    all_init_nth(n, take(rlen, ms));
    nth_take(n, rlen, ms);
    foreach_split_at::<T>(n, mu_vals(take(rlen, ms)), own::<T>(t));
    drop_cons_nth(n, mu_vals(take(rlen, ms)));
    open foreach(drop(n, mu_vals(take(rlen, ms))), own::<T>(t));
    open own::<T>(t)(stolen);
}

lem edges_after_steal_left<T>(
    le_mu: list<std::mem::MaybeUninit<T>>,
    re_mu: list<std::mem::MaybeUninit<T>>,
    re_mu1: list<std::mem::MaybeUninit<T>>,
    re_mu2: list<std::mem::MaybeUninit<T>>,
    llen: usize,
    rlen: usize,
    count: usize
)
    req 0 < count &*& count <= llen &*& llen + 1 <= length(le_mu) &*&
        0 <= rlen &*& rlen + count + 1 <= length(re_mu) &*&
        length(re_mu1) == length(re_mu) &*&
        all_init(take(llen + 1, le_mu)) == true &*&
        all_init(take(rlen + 1, re_mu)) == true &*&
        drop(count, take(rlen + count + 1, re_mu1)) == take(rlen + 1, re_mu) &*&
        re_mu2 == append(take(0, re_mu1), append(take(count, drop(llen - count + 1, le_mu)), drop(0 + count, re_mu1)));
    ens all_init(take(llen - count + 1, le_mu)) == true &*&
        all_init(take(rlen + count + 1, re_mu2)) == true &*&
        mu_vals(take(llen - count + 1, le_mu)) == take(llen - count + 1, mu_vals(take(llen + 1, le_mu))) &*&
        mu_vals(take(rlen + count + 1, re_mu2)) == append(drop(llen - count + 1, mu_vals(take(llen + 1, le_mu))), mu_vals(take(rlen + 1, re_mu)));
{
    let new_llen = llen - count;
    take_take(new_llen + 1, llen + 1, le_mu);
    drop_take(new_llen + 1, count, le_mu);
    all_init_take_drop(new_llen + 1, take(llen + 1, le_mu));
    drop_take(count, rlen + 1, re_mu1);
    take_append(rlen + count + 1, take(count, drop(new_llen + 1, le_mu)), drop(count, re_mu1));
    all_init_append(take(count, drop(new_llen + 1, le_mu)), take(rlen + 1, re_mu));
}

lem edges_after_steal_right<T>(
    le_mu: list<std::mem::MaybeUninit<T>>,
    le_mu1: list<std::mem::MaybeUninit<T>>,
    re_mu: list<std::mem::MaybeUninit<T>>,
    re_mu1: list<std::mem::MaybeUninit<T>>,
    llen: usize,
    rlen: usize,
    count: usize
)
    req 0 < count &*& count <= rlen &*& rlen + 1 <= length(re_mu) &*&
        0 <= llen &*& llen + count + 1 <= length(le_mu) &*&
        all_init(take(llen + 1, le_mu)) == true &*&
        all_init(take(rlen + 1, re_mu)) == true &*&
        le_mu1 == append(take(llen + 1, le_mu), append(take(count, drop(0, re_mu)), drop((llen + 1) + count, le_mu))) &*&
        take(rlen - count + 1, re_mu1) == take(rlen - count + 1, drop(count, re_mu));
    ens all_init(take(llen + count + 1, le_mu1)) == true &*&
        all_init(take(rlen - count + 1, re_mu1)) == true &*&
        mu_vals(take(llen + count + 1, le_mu1)) == append(mu_vals(take(llen + 1, le_mu)), take(count, mu_vals(take(rlen + 1, re_mu)))) &*&
        mu_vals(take(rlen - count + 1, re_mu1)) == drop(count, mu_vals(take(rlen + 1, re_mu)));
{
    take_take(count, rlen + 1, re_mu);
    drop_take(count, rlen - count + 1, re_mu);
    all_init_take_drop(count, take(rlen + 1, re_mu));
    append_assoc(take(llen + 1, le_mu), take(count, re_mu), drop(llen + count + 1, le_mu));
    take_append_l(llen + count + 1, append(take(llen + 1, le_mu), take(count, re_mu)), drop(llen + count + 1, le_mu));
    all_init_append(take(llen + 1, le_mu), take(count, re_mu));
}

@*/
