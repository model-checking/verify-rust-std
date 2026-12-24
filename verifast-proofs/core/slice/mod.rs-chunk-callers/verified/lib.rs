// Proof of split_first_chunk and split_first_chunk_mut of library/core/src/slice/mod.rs (Challenge 17), and of the two `cast_array`
// of library/core/src/ptr/, which they call. The two call core's split_at_checked and split_at_mut_checked, whose contracts are in
// ../mod.rs-callers/linked.rsspec: the contracts that ../mod.rs-callers proves for its copies of those two functions (see
// README.md). original/lib.rs has the library's text of each function; this file adds the contracts and the ghost code, and the
// refinement checker checks that its code refines original/lib.rs.

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unexpected_cfgs)]
#![allow(unstable_name_collisions)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![rustc_coherence_is_core]
#![stable(feature = "rust1", since = "1.0.0")]

//@ use std::option::Option;

/*@

// ---- Arithmetic (as in ../mod.rs)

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

// ---- A new `&[T; N]` for the first N elements of a shared slice, as in ../mod.rs. `new_array_ref` sets it up, then comes `&*p`,
// then `array_ref_done`.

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

// Nothing, or an array and a slice that are shared for 'a: what an Option of a pair of `&'a [T; N]` and `&'a [T]` owns.
lem close_array_slice_pair_option_own<'a, T, N>(t: thread_id_t, o: Option<(&'a [T; N], &'a [T])>)
    req match o { Option::None => true, Option::Some(r) => [_](<[T; N]>.share)('a, t, r.0) &*& [_](<[T]>.share)('a, t, r.1) };
    ens <Option<(&'a [T; N], &'a [T])>>.own(t, o);
{
    match o {
        Option::None => {}
        Option::Some(r) => {
            close Shared_ref_own::<'a, [T; N]>()(t, r.0);
            close Shared_ref_own::<'a, [T]>()(t, r.1);
            close_tuple_2_own::<&'a [T; N], &'a [T]>(t, r);
        }
    }
    close std::option::Option_own::<(&'a [T; N], &'a [T])>(t, o);
}

// ---- Mutably borrowed elements, as in ../mod.rs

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

// Nothing, or an array and a slice that are mutably borrowed for 'a: what an Option of a pair of `&'a mut [T; N]` and `&'a mut [T]`
// owns.
lem close_array_slice_pair_mut_option_own<'a, T, N>(t: thread_id_t, o: Option<(&'a mut [T; N], &'a mut [T])>)
    req match o {
        Option::None => true,
        Option::Some(r) => full_borrow('a, <[T; N]>.full_borrow_content(t, r.0)) &*& full_borrow('a, <[T]>.full_borrow_content(t, r.1))
    };
    ens <Option<(&'a mut [T; N], &'a mut [T])>>.own(t, o);
{
    match o {
        Option::None => {}
        Option::Some(r) => {
            close_ref_mut_own::<'a, [T; N]>(t, r.0);
            close_ref_mut_own::<'a, [T]>(t, r.1);
            close_tuple_2_own::<&'a mut [T; N], &'a mut [T]>(t, r);
        }
    }
    close std::option::Option_own::<(&'a mut [T; N], &'a mut [T])>(t, o);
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
impl<T> [T] {
    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn split_first_chunk<const N: usize>(&self) -> Option<(&[T; N], &[T])>
    //@ req [_](<[T]>.share)(?k, ?t, self) &*& [?q]lifetime_token(k);
    /*@
    ens [q]lifetime_token(k) &*&
        match result {
            Option::None => self.len() < int_of_const(typeid(N)),
            Option::Some(r) => int_of_const(typeid(N)) <= self.len() &*&
                [_](<[T; N]>.share)(k, t, r.0) &*& [_](<[T]>.share)(k, t, r.1) &*& r.1.len() == self.len() - int_of_const(typeid(N)) &*&
                (r.0 as *T as pointer).address == (self as *T as pointer).address &*&
                (r.1 as *T as pointer).address == ((self as *T + int_of_const(typeid(N))) as pointer).address
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        let result = call();
        close_array_slice_pair_option_own(_t, result);
    }
    @*/
    {
        let Some((first, tail)) = self.split_at_checked(N) else { return None };

        // SAFETY: We explicitly check for the correct number of elements,
        //   and do not let the references outlive the slice.
        //@ produce_limits(first);
        //@ produce_type_interp::<[T; N]>();
        //@ new_array_ref::<T, N>(k, t, first);
        //@ leak type_interp::<[T; N]>();
        Some((unsafe {
            let r = &*(first.as_ptr().cast_array());
            //@ array_ref_done::<T, N>(r);
            r
        }, tail))
    }

    #[inline]
    #[stable(feature = "slice_first_last_chunk", since = "1.77.0")]
    #[rustc_const_stable(feature = "const_slice_first_last_chunk", since = "1.83.0")]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn split_first_chunk_mut<const N: usize>(
        &mut self,
    ) -> Option<(&mut [T; N], &mut [T])>
    //@ req thread_token(?t) &*& full_borrow(?k, <[T]>.full_borrow_content(t, self)) &*& [?q]lifetime_token(k);
    /*@
    ens thread_token(t) &*& [q]lifetime_token(k) &*&
        match result {
            Option::None => self.len() < int_of_const(typeid(N)),
            Option::Some(r) => int_of_const(typeid(N)) <= self.len() &*&
                full_borrow(k, <[T; N]>.full_borrow_content(t, r.0)) &*& full_borrow(k, <[T]>.full_borrow_content(t, r.1)) &*&
                r.1.len() == self.len() - int_of_const(typeid(N)) &*&
                (r.0 as *T as pointer).address == (self as *T as pointer).address &*&
                (r.1 as *T as pointer).address == ((self as *T + int_of_const(typeid(N))) as pointer).address
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        let result = call();
        close_array_slice_pair_mut_option_own(_t, result);
    }
    @*/
    {
        let Some((first, tail)) = self.split_at_mut_checked(N) else { return None };

        // SAFETY: We explicitly check for the correct number of elements,
        //   do not let the reference outlive the slice,
        //   and enforce exclusive mutability of the chunk by the split.
        //@ slice_borrow_to_elems::<T>(k, t, first);
        //@ open_full_borrow(q, k, slice_elems_fbc::<T>(t, first as *T, first.len()));
        //@ open slice_elems_fbc::<T>(t, first as *T, first.len())();
        // `as_mut_ptr` asks for the elements, so the borrow is closed after it.
        Some((unsafe {
            let p = first.as_mut_ptr();
            //@ close slice_elems_fbc::<T>(t, first as *T, first.len())();
            //@ close_full_borrow(slice_elems_fbc::<T>(t, first as *T, first.len()));
            //@ elems_borrow_to_Array::<T, N>(k, t, first as *T as *[T; N]);
            &mut *(p.cast_array())
        }, tail))
    }

}
}
