// Proof of split_at_checked and split_at_mut_checked of library/core/src/slice/mod.rs (Challenge 17). They call core's
// split_at_unchecked and split_at_mut_unchecked, whose contracts are in ../linked.rsspec: the contracts that ../mod.rs proves for
// its copies of those two functions (see README.md). original/lib.rs has the library's text of each function; this file adds the
// contracts and the ghost code, and the refinement checker checks that its code refines original/lib.rs.

#![no_std]
#![allow(internal_features)]
#![allow(dead_code)]
#![allow(unexpected_cfgs)]
#![feature(staged_api)]
#![feature(rustc_attrs)]
#![rustc_coherence_is_core]
#![stable(feature = "rust1", since = "1.0.0")]

//@ use std::option::Option;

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


// ---- Shared slices

// Nothing, or two slices that are shared for 'a: what an Option of a pair of `&'a [T]` owns.
lem close_slice_pair_option_own<'a, T>(t: thread_id_t, o: Option<(&'a [T], &'a [T])>)
    req match o { Option::None => true, Option::Some(r) => [_](<[T]>.share)('a, t, r.0) &*& [_](<[T]>.share)('a, t, r.1) };
    ens <Option<(&'a [T], &'a [T])>>.own(t, o);
{
    match o {
        Option::None => {}
        Option::Some(r) => {
            close Shared_ref_own::<'a, [T]>()(t, r.0);
            close Shared_ref_own::<'a, [T]>()(t, r.1);
            close_tuple_2_own::<&'a [T], &'a [T]>(t, r);
        }
    }
    close std::option::Option_own::<(&'a [T], &'a [T])>(t, o);
}

// ---- Mutably borrowed slices

// An array is within the limits of its pointer at both ends.
lem array_end_limits<T>(p: *T, n: usize)
    req array::<T>(p, n, ?vs) &*& 0 <= n;
    ens array::<T>(p, n, vs) &*& pointer_within_limits(p) == true &*& pointer_within_limits(p + n) == true;
{
    open array::<T>(p, n, vs);
    if n != 0 {
        array_end_limits::<T>(p + 1, n - 1);
    }
    close array::<T>(p, n, vs);
}

// array_join, with the two lengths given.
lem array_join_at<T>(p: *T, m: usize, n: usize)
    req array::<T>(p, m, ?vs1) &*& array::<T>(p + m, n, ?vs2);
    ens array::<T>(p, m + n, append(vs1, vs2));
{
    array_join::<T>(p);
}

// The right to end the two slices that split_at_mut_unchecked makes from the n elements at x.
pred_ctor halves_ends<T>(r0: *[T], r1: *[T], x: *T, n: i32)() =
    slice_mut_ends::<T>(r0 as *T, x, r0.len()) &*& slice_mut_ends::<T>(r1 as *T, x + r0.len(), r1.len()) &*& n == r0.len() + r1.len();

// After split_at_mut_unchecked on the opened borrow of `s`: the two slices are mutably borrowed for k, and when k ends, `s` has its
// elements again (they end, slice_mut_ends).
lem lend_halves<T>(k: lifetime_t, t: thread_id_t, s: *[T], r0: *[T], r1: *[T])
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, <[T]>.full_borrow_content(t, s), ?q) &*& slice_ptr_valid::<T>(s as *T, s.len()) == true &*&
        foreach(?vs, own::<T>(t)) &*& length(vs) == s.len() &*& 0 <= r0.len() &*& r0.len() <= s.len() &*&
        (r0 as *T)[..r0.len()] |-> take(r0.len(), vs) &*& slice_mut_ends::<T>(r0 as *T, s as *T, r0.len()) &*&
        (r0 as *T as pointer).address == (s as *T as pointer).address &*&
        (r1 as *T)[..s.len() - r0.len()] |-> drop(r0.len(), vs) &*& r1.len() == s.len() - r0.len() &*&
        slice_mut_ends::<T>(r1 as *T, s as *T + r0.len(), r1.len()) &*&
        (r1 as *T as pointer).address == ((s as *T + r0.len()) as pointer).address;
    ens [q]lifetime_token(k) &*& full_borrow(k, <[T]>.full_borrow_content(t, r0)) &*& full_borrow(k, <[T]>.full_borrow_content(t, r1));
{
    let x = s as *T;
    let n = s.len();
    let m = r0.len();
    let p0 = r0 as *T;
    let p1 = r1 as *T;
    foreach_split(vs, own::<T>(t), m);
    array_end_limits::<T>(p0, m);
    array_end_limits::<T>(p1, n - m);
    open slice_mut_ends::<T>(p0, x, m);
    close slice_mut_ends::<T>(p0, x, m);
    subslice_valid::<T>(x, n, 0, m);
    subslice_valid::<T>(x, n, m, n - m);
    assert p0 as usize == x as usize;
    assert p1 as usize == (x + m) as usize;
    close slice_full_borrow_content::<T>(t, r0)();
    close slice_full_borrow_content::<T>(t, r1)();
    close halves_ends::<T>(r0, r1, x, n)();
    close sep(slice_full_borrow_content::<T>(t, r0), slice_full_borrow_content::<T>(t, r1))();
    produce_lem_ptr_chunk restore_full_borrow_(halves_ends::<T>(r0, r1, x, n), sep(slice_full_borrow_content::<T>(t, r0), slice_full_borrow_content::<T>(t, r1)), <[T]>.full_borrow_content(t, s))() {
        open halves_ends::<T>(r0, r1, x, n)();
        open sep(slice_full_borrow_content::<T>(t, r0), slice_full_borrow_content::<T>(t, r1))();
        open slice_full_borrow_content::<T>(t, r0)();
        assert array::<T>(p0, m, ?ws0) &*& foreach(ws0, own::<T>(t));
        open slice_full_borrow_content::<T>(t, r1)();
        assert array::<T>(p1, n - m, ?ws1) &*& foreach(ws1, own::<T>(t));
        end_slice_mut::<T>(p0, x, m);
        end_slice_mut::<T>(p1, x + m, n - m);
        array_join_at::<T>(x, m, n - m);
        foreach_append(ws0, ws1);
        close slice_full_borrow_content::<T>(t, s)();
    } {
        close_full_borrow_strong_();
        full_borrow_split(k, slice_full_borrow_content::<T>(t, r0), slice_full_borrow_content::<T>(t, r1));
    }
}

// Nothing, or two slices that are mutably borrowed for 'a: what an Option of a pair of `&'a mut [T]` owns.
lem close_slice_pair_mut_option_own<'a, T>(t: thread_id_t, o: Option<(&'a mut [T], &'a mut [T])>)
    req match o {
        Option::None => true,
        Option::Some(r) => full_borrow('a, <[T]>.full_borrow_content(t, r.0)) &*& full_borrow('a, <[T]>.full_borrow_content(t, r.1))
    };
    ens <Option<(&'a mut [T], &'a mut [T])>>.own(t, o);
{
    match o {
        Option::None => {}
        Option::Some(r) => {
            close_ref_mut_own::<'a, [T]>(t, r.0);
            close_ref_mut_own::<'a, [T]>(t, r.1);
            close_tuple_2_own::<&'a mut [T], &'a mut [T]>(t, r);
        }
    }
    close std::option::Option_own::<(&'a mut [T], &'a mut [T])>(t, o);
}

@*/

mod slice {
impl<T> [T] {
    #[stable(feature = "split_at_checked", since = "1.80.0")]
    #[rustc_const_stable(feature = "split_at_checked", since = "1.80.0")]
    #[inline]
    #[must_use]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn split_at_checked(&self, mid: usize) -> Option<(&[T], &[T])>
    //@ req [_](<[T]>.share)(?k, ?t, self) &*& [?q]lifetime_token(k);
    /*@
    ens [q]lifetime_token(k) &*&
        match result {
            Option::None => self.len() < mid,
            Option::Some(r) => mid <= self.len() &*& [_](<[T]>.share)(k, t, r.0) &*& [_](<[T]>.share)(k, t, r.1) &*&
                r.0.len() == mid &*& r.1.len() == self.len() - mid &*&
                (r.0 as *T as pointer).address == (self as *T as pointer).address &*&
                (r.1 as *T as pointer).address == ((self as *T + mid) as pointer).address
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        let result = call();
        close_slice_pair_option_own(_t, result);
    }
    @*/
    {
        if mid <= self.len() {
            // SAFETY: `[ptr; mid]` and `[mid; len]` are inside `self`, which
            // fulfills the requirements of `split_at_unchecked`.
            Some(unsafe { self.split_at_unchecked(mid) })
        } else {
            None
        }
    }

    #[stable(feature = "split_at_checked", since = "1.80.0")]
    #[rustc_const_stable(feature = "const_slice_split_at_mut", since = "1.83.0")]
    #[inline]
    #[must_use]
    #[cfg_attr(rapx, rapx::verify)]
    pub const fn split_at_mut_checked(&mut self, mid: usize) -> Option<(&mut [T], &mut [T])>
    //@ req thread_token(?t) &*& full_borrow(?k, <[T]>.full_borrow_content(t, self)) &*& [?q]lifetime_token(k);
    /*@
    ens thread_token(t) &*& [q]lifetime_token(k) &*&
        match result {
            Option::None => self.len() < mid,
            Option::Some(r) => mid <= self.len() &*&
                full_borrow(k, <[T]>.full_borrow_content(t, r.0)) &*& full_borrow(k, <[T]>.full_borrow_content(t, r.1)) &*&
                r.0.len() == mid &*& r.1.len() == self.len() - mid &*&
                (r.0 as *T as pointer).address == (self as *T as pointer).address &*&
                (r.1 as *T as pointer).address == ((self as *T + mid) as pointer).address
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        let result = call();
        close_slice_pair_mut_option_own(_t, result);
    }
    @*/
    {
        // `len` asks for the elements, so the borrow is open for it.
        //@ open_full_borrow(q, k, <[T]>.full_borrow_content(t, self));
        //@ open slice_full_borrow_content::<T>(t, self)();
        if mid <= self.len() {
            // SAFETY: `[ptr; mid]` and `[mid; len]` are inside `self`, which
            // fulfills the requirements of `split_at_unchecked`.
            //@ close slice_full_borrow_content::<T>(t, self)();
            //@ close_full_borrow(<[T]>.full_borrow_content(t, self));
            //@ open_full_borrow_strong_(k, <[T]>.full_borrow_content(t, self));
            //@ open slice_full_borrow_content::<T>(t, self)();
            Some(unsafe {
                let r = self.split_at_mut_unchecked(mid);
                //@ lend_halves::<T>(k, t, self, r.0, r.1);
                r
            })
        } else {
            //@ close slice_full_borrow_content::<T>(t, self)();
            //@ close_full_borrow(<[T]>.full_borrow_content(t, self));
            //@ leak full_borrow(k, _);
            None
        }
    }

}
}
