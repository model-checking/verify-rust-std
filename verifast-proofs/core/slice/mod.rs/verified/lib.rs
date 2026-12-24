// Proof of functions of library/core/src/slice/mod.rs (Challenge 17) and the two `cast_array` of library/core/src/ptr/, which
// they call. original/lib.rs has the library's text of each function; this file adds the contracts and the ghost code, and the
// refinement checker checks that its code refines original/lib.rs (see README.md for where the two differ).

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unexpected_cfgs)]
#![allow(unstable_name_collisions)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![feature(core_intrinsics)]
#![feature(panic_internals)]
#![rustc_coherence_is_core]
#![stable(feature = "rust1", since = "1.0.0")]

//@ use std::option::Option;

// A copy of core's `assert_unsafe_precondition!`, which is private to core. The check only runs if `check_library_ub()` is true;
// VeriFast's spec of `ub_checks()` says that it is false (verifast#931), so the check is not covered.
mod ub_checks {
    macro_rules! assert_unsafe_precondition {
        ($kind:ident, $message:expr, ($($name:ident:$ty:ty = $arg:expr),*$(,)?) => $e:expr $(,)?) => {
            {
                #[rustc_no_mir_inline]
                #[inline]
                #[rustc_nounwind]
                #[track_caller]
                const fn precondition_check($($name:$ty),*) {
                    if !$e {
                        ::core::panicking::panic_nounwind($message);
                    }
                }
                if crate::ub_checks::$kind() {
                    precondition_check($($arg,)*);
                }
            }
        };
    }
    pub(crate) use assert_unsafe_precondition;
    pub(crate) use core::intrinsics::ub_checks as check_library_ub;
}

/*@

// ---- Arithmetic

// `x * z` is an opaque term for the prover unless x is syntactically a sum; this moves between the two forms.
lem mul_subst(x: i32, y: i32, z: i32)
    req x == y;
    ens x * z == y * z;
{}

lem mul_assoc_len(l: list<bool>, q: i32, a: i32, s: i32)
    req s == q * a;
    ens length(l) * s == (length(l) * q) * a;
{
    match l {
        nil => {
            mul_subst(length(l), 0, s);
            mul_subst(length(l), 0, q);
            mul_subst(length(l) * q, 0, a);
        }
        cons(h, l0) => {
            mul_assoc_len(l0, q, a, s);
            mul_subst(length(l), length(l0) + 1, s);
            mul_subst(length(l), length(l0) + 1, q);
            mul_subst(length(l) * q, length(l0) * q + q, a);
        }
    }
}

lem mul_assoc(m: i32, q: i32, a: i32, s: i32)
    req s == q * a &*& 0 <= m;
    ens m * s == a * (m * q);
{
    let l = repeat(nat_of_int(m), true);
    mul_assoc_len(l, q, a, s);
    mul_subst(length(l), m, s);
    mul_subst(length(l), m, q);
    mul_subst(length(l) * q, m * q, a);
}

lem ptr_add_aligned<T>(p: *T, m: usize)
    req p as usize % std::mem::align_of::<T>() == 0 &*& 0 <= m &*& 0 <= p as usize;
    ens (p + m) as usize % std::mem::align_of::<T>() == 0;
{
    let a = std::mem::align_of::<T>();
    let s = std::mem::size_of::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    size_align::<T>();
    div_rem_nonneg(p as usize, a);
    div_rem_nonneg(s, a);
    mul_mono_l(0, m, s);
    mul_assoc(m, s / a, a, s);
    div_rem_nonneg_unique((p as usize) + m * s, a, (p as usize) / a + m * (s / a), 0);
}

// `m` elements of a slice, from index `i`: what `from_raw_parts` and `ptr::add` need. `p` is a real pointer, so it is within limits
// (`produce_limits`), also if the elements take no bytes.
lem subslice_valid<T>(p: *T, n: usize, i: usize, m: usize)
    req slice_ptr_valid::<T>(p, n) == true &*& pointer_within_limits(p) == true &*& 0 <= i &*& 0 <= m &*& i + m <= n;
    ens slice_ptr_valid::<T>(p + i, m) == true &*& pointer_within_limits(p + i) == true &*&
        0 <= i * std::mem::size_of::<T>() &*& i * std::mem::size_of::<T>() <= isize::MAX;
{
    let s = std::mem::size_of::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, i, s);
    mul_mono_l(0, m, s);
    mul_mono_l(i, n, s);
    mul_mono_l(m, n, s);
    mul_mono_l(i + m, n, s);
    ptr_add_aligned::<T>(p, i);
}

// ---- Shared elements: they can be split and, being shared, also kept whole.

lem array_share_split<T>(l: *T, i: usize)
    req [_]array_share::<T>(?k, ?t, l, ?n) &*& 0 <= i &*& i <= n;
    ens [_]array_share::<T>(k, t, l, i) &*& [_]array_share::<T>(k, t, l + i, n - i);
{
    if i != 0 {
        open array_share::<T>(k, t, l, n);
        array_share_split::<T>(l + 1, i - 1);
    }
    close array_share::<T>(k, t, l, i);
    leak array_share::<T>(k, t, l, i);
}

// ---- A new shared slice of elements that are shared for k, for `from_raw_parts`. It needs k's token: k must not have ended, or
// the memory could be gone.

pred slice_ref_initialized_borrow<T>(k: lifetime_t, p: *T, n: i32) =
    if n <= 0 { true } else { [_]frac_borrow(k, ref_initialized_::<T>(p)) &*& slice_ref_initialized_borrow::<T>(k, p + 1, n - 1) };

lem init_slice_ref_share<T>(k: lifetime_t, t: thread_id_t, p: *T)
    nonghost_callers_only
    req slice_ref_init_perm::<T>(p, ?x, ?n) &*& type_interp::<T>() &*& [_]array_share::<T>(k, t, x, n) &*& [?q]lifetime_token(k) &*& 0 <= n;
    ens type_interp::<T>() &*& [q]lifetime_token(k) &*& [_]array_share::<T>(k, t, p, n) &*& slice_ref_initialized_borrow::<T>(k, p, n);
{
    open slice_ref_init_perm::<T>(p, x, n);
    open array_share::<T>(k, t, x, n);
    if n > 0 {
        init_ref_share::<T>(k, t, p);
        init_slice_ref_share::<T>(k, t, p + 1);
    }
    close array_share::<T>(k, t, p, n);
    leak array_share::<T>(k, t, p, n);
    close slice_ref_initialized_borrow::<T>(k, p, n);
}

// The new slice's pointer has the same address and limits.
lem slice_ptr_valid_origin<T>(p: *T, x: *T, n: usize)
    req ref_origin(p) == ref_origin(x) &*& slice_ptr_valid::<T>(x, n) == true;
    ens slice_ptr_valid::<T>(p, n) == true;
{
    assert (ref_origin(p) as pointer).address == (p as pointer).address;
    assert (ref_origin(x) as pointer).address == (x as pointer).address;
    assert pointer_within_limits(ref_origin(p)) == pointer_within_limits(p);
    assert pointer_within_limits(ref_origin(x)) == pointer_within_limits(x);
    assert pointer_within_limits(ref_origin(p) + n) == pointer_within_limits(p + n);
    assert pointer_within_limits(ref_origin(x) + n) == pointer_within_limits(x + n);
}

// What is left when all n borrows are open and a fraction f of each element's chunk is in use.
pred slice_ref_opened<T>(k: lifetime_t, p: *T, n: i32, f: real, q: real) =
    if n <= 0 { [q]lifetime_token(k) } else {
        close_frac_borrow_token(?f1, ref_initialized_::<T>(p), q/2, k) &*& f < f1 &*& [f1 - f]ref_initialized::<T>(p) &*&
        slice_ref_opened::<T>(k, p + 1, n - 1, ?f2, q/2) &*& f < f2 &*& [f2 - f]slice_ref_initialized::<T>(p + 1, n - 1)
    };

lem open_slice_ref<T>(k: lifetime_t, p: *T, n: i32, q: real) -> real
    nonghost_callers_only
    req slice_ref_initialized_borrow::<T>(k, p, n) &*& [q]lifetime_token(k) &*& 0 < q &*& 0 <= n;
    ens 0 < result &*& [result]slice_ref_initialized::<T>(p, n) &*& slice_ref_opened::<T>(k, p, n, result, q);
{
    open slice_ref_initialized_borrow::<T>(k, p, n);
    if n <= 0 {
        close [1]slice_ref_initialized::<T>(p, n);
        close slice_ref_opened::<T>(k, p, n, 1, q);
        return 1;
    } else {
        let f1 = open_frac_borrow(k, ref_initialized_::<T>(p), q/2);
        open [f1]ref_initialized_::<T>(p)();
        let f2 = open_slice_ref::<T>(k, p + 1, n - 1, q/2);
        let f = if f1 < f2 { f1/2 } else { f2/2 };
        close [f]slice_ref_initialized::<T>(p, n);
        close slice_ref_opened::<T>(k, p, n, f, q);
        return f;
    }
}

lem close_slice_ref<T>(k: lifetime_t, p: *T, n: i32, f: real)
    nonghost_callers_only
    req [f]slice_ref_initialized::<T>(p, n) &*& slice_ref_opened::<T>(k, p, n, f, ?q) &*& 0 <= n;
    ens [q]lifetime_token(k);
{
    open slice_ref_opened::<T>(k, p, n, f, q);
    open [f]slice_ref_initialized::<T>(p, n);
    if n > 0 {
        assert close_frac_borrow_token(?f1, ref_initialized_::<T>(p), q/2, k);
        close [f1]ref_initialized_::<T>(p)();
        close_frac_borrow(f1, ref_initialized_::<T>(p));
        assert slice_ref_opened::<T>(k, p + 1, n - 1, ?f2, q/2);
        close_slice_ref::<T>(k, p + 1, n - 1, f2);
    }
}

// Before `from_raw_parts(x, n)`. The result is the pointer of the slice to be made.
lem new_slice_begin<T>(k: lifetime_t, t: thread_id_t, x: *T, n: usize) -> *T
    nonghost_callers_only
    req type_interp::<T>() &*& [_]array_share::<T>(k, t, x, n) &*& [?q]lifetime_token(k) &*& slice_ptr_valid::<T>(x, n) == true &*& 0 <= n;
    ens type_interp::<T>() &*& slice_ref_precreated_token::<T>(x, n, result) &*& [?f]slice_ref_initialized::<T>(result, n) &*& slice_ref_opened::<T>(k, result, n, f, q) &*&
        [_]array_share::<T>(k, t, result, n) &*& slice_ptr_valid::<T>(result, n) == true &*& ref_origin(result) == ref_origin(x);
{
    let p = precreate_slice_ref::<T>(x, n);
    slice_ptr_valid_origin::<T>(p, x, n);
    init_slice_ref_share::<T>(k, t, p);
    open_slice_ref::<T>(k, p, n, q);
    return p;
}

// After it: the new slice is shared for k.
lem new_slice_end<T>(k: lifetime_t, t: thread_id_t, r: *[T])
    nonghost_callers_only
    req [?f]slice_ref_initialized::<T>(r as *T, r.len()) &*& slice_ref_opened::<T>(k, r as *T, r.len(), f, ?q) &*& [_]array_share::<T>(k, t, r as *T, r.len()) &*&
        slice_ptr_valid::<T>(r as *T, r.len()) == true &*& 0 <= r.len();
    ens [q]lifetime_token(k) &*& [_](<[T]>.share)(k, t, r);
{
    close_slice_ref::<T>(k, r as *T, r.len(), f);
    assert [?g]array_share::<T>(k, t, r as *T, r.len());
    close [g]slice_share::<T>()(k, t, r);
    leak [g]slice_share::<T>()(k, t, r);
}

// ---- A new `&[T; N]` for the first N elements of a shared slice. `new_array_ref` sets it up, then comes `&*p`, then
// `array_ref_done`.

// N shared elements are a shared array.
lem array_share_to_Array_share<T, N>(k: lifetime_t, t: thread_id_t, l: *[T; N])
    req [_]array_share::<T>(k, t, l as *T, int_of_const(typeid(N))) &*& slice_ptr_valid::<T>(l as *T, int_of_const(typeid(N))) == true;
    ens [_](<[T; N]>.share)(k, t, l);
{
    assert [?f]array_share::<T>(k, t, l as *T, int_of_const(typeid(N)));
    close [f]Array_share::<T, N>()(k, t, l);
    leak [f]Array_share::<T, N>()(k, t, l);
}

pred array_ref_opened<T, N>(k: lifetime_t, p: *[T; N], f: real, q: real) = close_frac_borrow_token(f, ref_initialized_::<[T; N]>(p), q, k);

lem new_array_ref<T, N>(k: lifetime_t, t: thread_id_t, s: *[T]) -> real
    nonghost_callers_only
    req type_interp::<[T; N]>() &*& [_](<[T]>.share)(k, t, s) &*& pointer_within_limits(s as *T) == true &*& [?q]lifetime_token(k) &*& 0 <= int_of_const(typeid(N)) &*& int_of_const(typeid(N)) <= s.len();
    ens type_interp::<[T; N]>() &*& ref_precreated_token::<[T; N]>(s as *T as *[T; N], ?p) &*& [_](<[T; N]>.share)(k, t, p) &*& [_]frac_borrow(k, ref_initialized_::<[T; N]>(p)) &*&
        [result]ref_initialized::<[T; N]>(p) &*& array_ref_opened::<T, N>(k, p, result, q);
{
    let a = s as *T as *[T; N];
    open [_]slice_share::<T>()(k, t, s);
    assert pointer_within_limits(s as *T) == true;
    subslice_valid::<T>(s as *T, s.len(), 0, int_of_const(typeid(N)));
    array_share_split::<T>(s as *T, int_of_const(typeid(N)));
    array_share_to_Array_share::<T, N>(k, t, a);
    let p = precreate_ref::<[T; N]>(a);
    init_ref_share::<[T; N]>(k, t, p);
    let f = open_frac_borrow(k, ref_initialized_::<[T; N]>(p), q);
    open [f]ref_initialized_::<[T; N]>(p)();
    close array_ref_opened::<T, N>(k, p, f, q);
    return f;
}

lem array_ref_done<T, N>(p: *[T; N])
    nonghost_callers_only
    req array_ref_opened::<T, N>(?k, p, ?f, ?q) &*& [f]ref_initialized::<[T; N]>(p);
    ens [q]lifetime_token(k);
{
    open array_ref_opened::<T, N>(k, p, f, q);
    close [f]ref_initialized_::<[T; N]>(p)();
    close_frac_borrow(f, ref_initialized_::<[T; N]>(p));
}

// Nothing, or an array that is shared for 'a: what an Option of a `&'a [T; N]` owns.
lem close_array_ref_option_own<'a, T, N>(t: thread_id_t, o: Option<&'a [T; N]>)
    req match o { Option::None => true, Option::Some(r) => [_](<[T; N]>.share)('a, t, r) };
    ens <Option<&'a [T; N]>>.own(t, o);
{
    match o {
        Option::None => {}
        Option::Some(r) => { close Shared_ref_own::<'a, [T; N]>()(t, r); }
    }
    close std::option::Option_own::<&'a [T; N]>(t, o);
}

// ---- Mutably borrowed elements

// The borrow of a mutable slice is a borrow of its elements.
lem slice_borrow_to_elems<T>(k: lifetime_t, t: thread_id_t, s: *[T])
    nonghost_callers_only
    req full_borrow(k, <[T]>.full_borrow_content(t, s)) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& full_borrow(k, slice_elems_fbc::<T>(t, s as *T, s.len())) &*& slice_ptr_valid::<T>(s as *T, s.len()) == true;
{
    let p = s as *T;
    open_full_borrow(q, k, <[T]>.full_borrow_content(t, s));
    open slice_full_borrow_content::<T>(t, s)();
    close slice_full_borrow_content::<T>(t, s)();
    close_full_borrow(<[T]>.full_borrow_content(t, s));
    produce_lem_ptr_chunk implies(<[T]>.full_borrow_content(t, s), slice_elems_fbc::<T>(t, p, s.len()))() {
        open slice_full_borrow_content::<T>(t, s)();
        close slice_elems_fbc::<T>(t, p, s.len())();
    } {
        produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t, p, s.len()), <[T]>.full_borrow_content(t, s))() {
            open slice_elems_fbc::<T>(t, p, s.len())();
            close slice_full_borrow_content::<T>(t, s)();
        } {
            full_borrow_implies(k, <[T]>.full_borrow_content(t, s), slice_elems_fbc::<T>(t, p, s.len()));
        }
    }
}

lem elems_borrow_split<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, i: usize)
    nonghost_callers_only
    req full_borrow(k, slice_elems_fbc::<T>(t, p, n)) &*& 0 <= i &*& i <= n;
    ens full_borrow(k, slice_elems_fbc::<T>(t, p, i)) &*& full_borrow(k, slice_elems_fbc::<T>(t, p + i, n - i));
{
    produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t, p, n), sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i)))() {
        open slice_elems_fbc::<T>(t, p, n)();
        assert array::<T>(p, n, ?vs);
        array_split(p, i);
        foreach_split(vs, own::<T>(t), i);
        close slice_elems_fbc::<T>(t, p, i)();
        close slice_elems_fbc::<T>(t, p + i, n - i)();
        close sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i))();
    } {
        produce_lem_ptr_chunk implies(sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i)), slice_elems_fbc::<T>(t, p, n))() {
            open sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i))();
            open slice_elems_fbc::<T>(t, p, i)();
            assert array::<T>(p, i, ?vs1) &*& foreach(vs1, own::<T>(t));
            open slice_elems_fbc::<T>(t, p + i, n - i)();
            assert array::<T>(p + i, n - i, ?vs2) &*& foreach(vs2, own::<T>(t));
            array_join(p);
            foreach_append(vs1, vs2);
            close slice_elems_fbc::<T>(t, p, n)();
        } {
            full_borrow_implies(k, slice_elems_fbc::<T>(t, p, n), sep(slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i)));
        }
    }
    full_borrow_split(k, slice_elems_fbc::<T>(t, p, i), slice_elems_fbc::<T>(t, p + i, n - i));
}

// A borrow of N elements at an aligned address is a borrow of an array.
lem elems_borrow_to_Array<T, N>(k: lifetime_t, t: thread_id_t, l: *[T; N])
    req full_borrow(k, slice_elems_fbc::<T>(t, l as *T, int_of_const(typeid(N)))) &*& 0 <= int_of_const(typeid(N)) &*&
        l as usize != 0 &*& l as usize % std::mem::align_of::<T>() == 0;
    ens full_borrow(k, <[T; N]>.full_borrow_content(t, l));
{
    let n = int_of_const(typeid(N));
    produce_lem_ptr_chunk implies(slice_elems_fbc::<T>(t, l as *T, n), <[T; N]>.full_borrow_content(t, l))() {
        open slice_elems_fbc::<T>(t, l as *T, n)();
        assert array::<T>(l as *T, n, ?vs);
        array_to_Array::<T, N>(l);
        close Array_own::<T, N>()(t, Array_of_elems::<T, N>(vs));
        close_full_borrow_content::<[T; N]>(t, l);
    } {
        produce_lem_ptr_chunk implies(<[T; N]>.full_borrow_content(t, l), slice_elems_fbc::<T>(t, l as *T, n))() {
            open_full_borrow_content::<[T; N]>(t, l);
            assert *l |-> ?v;
            open Array_own::<T, N>()(t, v);
            Array_to_array::<T, N>(l);
            close slice_elems_fbc::<T>(t, l as *T, n)();
        } {
            full_borrow_implies(k, slice_elems_fbc::<T>(t, l as *T, n), <[T; N]>.full_borrow_content(t, l));
        }
    }
}

// Nothing, or an array that is mutably borrowed for 'a: what an Option of a `&'a mut [T; N]` owns.
lem close_array_ref_mut_option_own<'a, T, N>(t: thread_id_t, o: Option<&'a mut [T; N]>)
    req match o { Option::None => true, Option::Some(r) => full_borrow('a, <[T; N]>.full_borrow_content(t, r)) };
    ens <Option<&'a mut [T; N]>>.own(t, o);
{
    match o {
        Option::None => {}
        Option::Some(r) => { close_ref_mut_own::<'a, [T; N]>(t, r); }
    }
    close std::option::Option_own::<&'a mut [T; N]>(t, o);
}

@*/

mod ptr {
impl<T> *const T {
    #[inline]
    #[unstable(feature = "ptr_cast_array", issue = "144514")]
    pub const fn cast_array<const N: usize>(self) -> *const [T; N]
    //@ req true;
    //@ ens result == self as *[T; N];
    //@ on_unwind_ens false;
    //@ safety_proof { call(); }
    {
        self.cast()
    }
}
impl<T> *mut T {
    #[inline]
    #[unstable(feature = "ptr_cast_array", issue = "144514")]
    pub const fn cast_array<const N: usize>(self) -> *mut [T; N]
    //@ req true;
    //@ ens result == self as *[T; N];
    //@ on_unwind_ens false;
    //@ safety_proof { call(); }
    {
        self.cast()
    }
}
}
mod slice {
use core::intrinsics::unchecked_sub;
use core::slice::{from_raw_parts, from_raw_parts_mut};
use crate::ub_checks::assert_unsafe_precondition;
impl<T> [T] {
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn first_chunk<const N: usize>(&self) -> Option<&[T; N]>
    //@ req [_](<[T]>.share)(?k, ?t, self) &*& [?q]lifetime_token(k);
    /*@
    ens [q]lifetime_token(k) &*&
        match result {
            Option::None => self.len() < int_of_const(typeid(N)),
            Option::Some(r) => int_of_const(typeid(N)) <= self.len() &*& [_](<[T; N]>.share)(k, t, r) &*& (r as *T as pointer).address == (self as *T as pointer).address
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        let result = call();
        close_array_ref_option_own(_t, result);
    }
    @*/
    {
        if self.len() < N {
            None
        } else {
            //@ produce_limits(self);
            //@ produce_type_interp::<[T; N]>();
            //@ new_array_ref::<T, N>(k, t, self);
            //@ leak type_interp::<[T; N]>();
            Some(unsafe {
                let r = &*(self.as_ptr().cast_array());
                //@ array_ref_done::<T, N>(r);
                r
            })
        }
    }
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "const_slice_first_last_chunk", since = "1.83.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn first_chunk_mut<const N: usize>(&mut self) -> Option<&mut [T; N]>
    //@ req thread_token(?t) &*& full_borrow(?k, <[T]>.full_borrow_content(t, self)) &*& [?q]lifetime_token(k);
    /*@
    ens thread_token(t) &*& [q]lifetime_token(k) &*&
        match result {
            Option::None => self.len() < int_of_const(typeid(N)),
            Option::Some(r) => int_of_const(typeid(N)) <= self.len() &*& full_borrow(k, <[T; N]>.full_borrow_content(t, r)) &*& (r as *T as pointer).address == (self as *T as pointer).address
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        let result = call();
        close_array_ref_mut_option_own(_t, result);
    }
    @*/
    {
        //@ slice_borrow_to_elems::<T>(k, t, self);
        //@ open_full_borrow(q, k, slice_elems_fbc::<T>(t, self as *T, self.len()));
        //@ open slice_elems_fbc::<T>(t, self as *T, self.len())();
        if self.len() < N {
            //@ close slice_elems_fbc::<T>(t, self as *T, self.len())();
            //@ close_full_borrow(slice_elems_fbc::<T>(t, self as *T, self.len()));
            //@ leak full_borrow(k, _);
            None
        } else {
            // `as_mut_ptr` asks for the elements, so the borrow is closed after it.
            Some(unsafe {
                let p = self.as_mut_ptr();
                //@ close slice_elems_fbc::<T>(t, self as *T, self.len())();
                //@ close_full_borrow(slice_elems_fbc::<T>(t, self as *T, self.len()));
                //@ let n = int_of_const(typeid(N));
                //@ elems_borrow_split::<T>(k, t, self as *T, self.len(), n);
                //@ leak full_borrow(k, slice_elems_fbc::<T>(t, self as *T + n, self.len() - n));
                //@ elems_borrow_to_Array::<T, N>(k, t, self as *T as *[T; N]);
                &mut *(p.cast_array())
            })
        }
    }
    #[stable(feature = "slice_split_at_unchecked", since = "1.79.0")]
    #[rustc_const_stable(feature = "const_slice_split_at_unchecked", since = "1.77.0")]
    #[inline]
    #[must_use]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(ValidNum(mid, [0,self.len()])))]
    pub const unsafe fn split_at_unchecked(&self, mid: usize) -> (&[T], &[T])
    //@ req [_](<[T]>.share)(?k, ?t, self) &*& [?q]lifetime_token(k) &*& mid <= self.len();
    /*@
    ens [q]lifetime_token(k) &*& [_](<[T]>.share)(k, t, result.0) &*& [_](<[T]>.share)(k, t, result.1) &*&
        result.0.len() == mid &*& result.1.len() == self.len() - mid &*&
        (result.0 as *T as pointer).address == (self as *T as pointer).address &*&
        (result.1 as *T as pointer).address == ((self as *T + mid) as pointer).address;
    @*/
    //@ on_unwind_ens false;
    {
        //@ open [_]slice_share::<T>()(k, t, self);
        let len = self.len();
        let ptr = self.as_ptr();

        assert_unsafe_precondition!(
            check_library_ub,
            "slice::split_at_unchecked requires the index to be within the slice",
            (mid: usize = mid, len: usize = len) => mid <= len,
        );

        //@ produce_limits(ptr);
        //@ produce_limits(len);
        //@ produce_limits(mid);
        //@ subslice_valid::<T>(ptr, len, 0, mid);
        //@ subslice_valid::<T>(ptr, len, mid, len - mid);
        //@ array_share_split::<T>(ptr, mid);
        //@ produce_type_interp::<T>();
        unsafe {
            //@ new_slice_begin::<T>(k, t, ptr, mid);
            let r0: &[T] = &*from_raw_parts(ptr, mid);
            //@ new_slice_end::<T>(k, t, r0);
            //@ new_slice_begin::<T>(k, t, ptr + mid, len - mid);
            let r1: &[T] = &*from_raw_parts(ptr.add(mid), unchecked_sub(len, mid));
            //@ new_slice_end::<T>(k, t, r1);
            //@ leak type_interp::<T>();
            (r0, r1)
        }
    }
    #[stable(feature = "slice_split_at_unchecked", since = "1.79.0")]
    #[rustc_const_stable(feature = "const_slice_split_at_mut", since = "1.83.0")]
    #[inline]
    #[must_use]
    #[track_caller]
    #[cfg_attr(rapx, rapx::verify)]
    #[cfg_attr(rapx, rapx::requires(ValidNum(mid, [0,self.len()])))]
    pub const unsafe fn split_at_mut_unchecked(&mut self, mid: usize) -> (&mut [T], &mut [T])
    // The elements move to the two new slices, which can end (slice_mut_ends) to give them back, as for from_raw_parts_mut.
    //@ req (self as *T)[..self.len()] |-> ?vs &*& slice_ptr_valid::<T>(self as *T, self.len()) == true &*& mid <= self.len();
    /*@
    ens (result.0 as *T)[..mid] |-> take(mid, vs) &*& result.0.len() == mid &*&
        slice_mut_ends::<T>(result.0 as *T, self as *T, mid) &*&
        (result.0 as *T as pointer).address == (self as *T as pointer).address &*&
        (result.1 as *T)[..self.len() - mid] |-> drop(mid, vs) &*& result.1.len() == self.len() - mid &*&
        slice_mut_ends::<T>(result.1 as *T, self as *T + mid, self.len() - mid) &*&
        (result.1 as *T as pointer).address == ((self as *T + mid) as pointer).address;
    @*/
    //@ on_unwind_ens false;
    {
        let len = self.len();
        let ptr = self.as_mut_ptr();

        assert_unsafe_precondition!(
            check_library_ub,
            "slice::split_at_mut_unchecked requires the index to be within the slice",
            (mid: usize = mid, len: usize = len) => mid <= len,
        );

        //@ produce_limits(ptr);
        //@ produce_limits(len);
        //@ produce_limits(mid);
        //@ subslice_valid::<T>(ptr, len, 0, mid);
        //@ subslice_valid::<T>(ptr, len, mid, len - mid);
        //@ array_split(ptr, mid);
        unsafe {
            (
                from_raw_parts_mut(ptr, mid),
                from_raw_parts_mut(ptr.add(mid), unchecked_sub(len, mid)),
            )
        }
    }
}
}
