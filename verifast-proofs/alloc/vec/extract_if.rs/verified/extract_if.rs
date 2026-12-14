use core::ops::{Range, RangeBounds};
use core::{fmt, ptr, slice};

use super::Vec;
use crate::alloc::{Allocator, Global};

//@ use std::alloc::{Allocator, Global};
//@ use std::option::{Option, Option::None, Option::Some};
//@ use raw_vec::{RawVec, RawVec_inv, RawVec_send_, RawVec_share_, share_RawVec, end_share_RawVec, init_ref_RawVec_};

/// An iterator which uses a closure to determine if an element should be removed.
///
/// This struct is created by [`Vec::extract_if`].
/// See its documentation for more.
///
/// # Example
///
/// ```
/// let mut v = vec![0, 1, 2];
/// let iter: std::vec::ExtractIf<'_, _, _> = v.extract_if(.., |x| *x % 2 == 0);
/// ```
#[stable(feature = "extract_if", since = "1.87.0")]
#[must_use = "iterators are lazy and do nothing unless consumed; \
    use `retain_mut` or `extract_if().for_each(drop)` to remove and discard elements"]
pub struct ExtractIf<
    'a,
    T,
    F,
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")] A: Allocator = Global,
> {
    vec: &'a mut Vec<T, A>,
    /// The index of the item that will be inspected by the next call to `next`.
    idx: usize,
    /// Elements at and beyond this point will be retained. Must be equal or smaller than `old_len`.
    end: usize,
    /// The number of items that have been drained (removed) thus far.
    del: usize,
    /// The original length of `vec` prior to draining.
    old_len: usize,
    /// The filter test predicate.
    pred: F,
}

/*@

pred_ctor ExtractIf_fbc<T, A>(
    t: thread_id_t,
    vec: *Vec<T, A>,
    ghost_cell_id: i32,
    end: usize,
    old_len: usize
)() =
    type_interp::<T>() &*&
    type_interp::<A>() &*&
    type_interp::<Vec<T, A>>() &*&
    [1/2]ghost_cell::<option<pair<usize, usize>>>(ghost_cell_id, ?state) &*&
    match state {
        none =>
            *vec |-> ?v &*&
            <Vec<T, A>>.own(t, v),
        some(p) =>
            struct_Vec_padding::<T, A>(vec) &*&
            (*vec).buf |-> ?rv &*&
            (*vec).len |-> 0 &*&
            RawVec(t, rv, ?alloc_id, ?buf, ?cap) &*&
            0 <= snd(p) &*& snd(p) <= fst(p) &*& fst(p) <= end &*& end <= old_len &*& old_len <= cap &*&
            cap * std::mem::size_of::<T>() <= isize::MAX &*&
            0 <= buf as usize &*& buf as usize % std::mem::align_of::<T>() == 0 &*&
            array_at_lft(alloc_id.lft, buf, fst(p) - snd(p), ?retained) &*& foreach(retained, own::<T>(t)) &*&
            array_at_lft_(alloc_id.lft, buf + (fst(p) - snd(p)), snd(p), _) &*&
            array_at_lft(alloc_id.lft, buf + fst(p), old_len - fst(p), ?tail) &*& foreach(tail, own::<T>(t)) &*&
            array_at_lft_(alloc_id.lft, buf + old_len, cap - old_len, _)
    };

pred<'a, T, F, A> <ExtractIf<'a, T, F, A>>.own(t, ex) =
    <F>.own(t, ex.`pred`) &*&
    0 <= ex.del &*& ex.del <= ex.idx &*& ex.idx <= ex.end &*& ex.end <= ex.old_len &*&
    [1/2]ghost_cell::<option<pair<usize, usize>>>(?ghost_cell_id, some(pair(ex.idx, ex.del))) &*&
    full_borrow('a, ExtractIf_fbc::<T, A>(t, ex.vec, ghost_cell_id, ex.end, ex.old_len));

lem ExtractIf_drop<'a, T, F, A>()
    req ExtractIf_own::<'a, T, F, A>(?_t, ?_v);
    ens <F>.own(_t, _v.`pred`);
{
    open <ExtractIf<'a, T, F, A>>.own(_t, _v);
    leak full_borrow(_, _);
    leak [1/2]ghost_cell(_, _);
}

lem foreach_own_send<T>(t0: thread_id_t, t1: thread_id_t)
    req foreach(?xs, own::<T>(t0)) &*& type_interp::<T>() &*& is_Send(typeid(T)) == true;
    ens foreach(xs, own::<T>(t1)) &*& type_interp::<T>();
{
    open foreach(xs, own::<T>(t0));
    match xs {
        nil => {}
        cons(x, xs0) => {
            open own::<T>(t0)(x);
            Send::send::<T>(t0, t1, x);
            close own::<T>(t1)(x);
            foreach_own_send::<T>(t0, t1);
        }
    }
    close foreach(xs, own::<T>(t1));
}

lem ExtractIf_fbc_send<T, A>(t0: thread_id_t, t1: thread_id_t, vec: *Vec<T, A>, id: i32, end: usize, old_len: usize)
    req is_Send(typeid(T)) == true &*& is_Send(typeid(A)) == true &*& is_Send(typeid(Vec<T, A>)) == true &*&
        ExtractIf_fbc::<T, A>(t0, vec, id, end, old_len)();
    ens ExtractIf_fbc::<T, A>(t1, vec, id, end, old_len)();
{
    open ExtractIf_fbc::<T, A>(t0, vec, id, end, old_len)();
    assert [1/2]ghost_cell(id, ?state);
    match state {
        none => {
            assert *vec |-> ?v;
            Send::send::<Vec<T, A>>(t0, t1, v);
        }
        some(p) => {
            RawVec_send_::<T, A>(t1);
            foreach_own_send::<T>(t0, t1);
            foreach_own_send::<T>(t0, t1);
        }
    }
    close ExtractIf_fbc::<T, A>(t1, vec, id, end, old_len)();
}

lem ExtractIf_send<'a, T, F, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<F>() &*& type_interp::<A>() &*&
        is_Send(typeid(ExtractIf<'a, T, F, A>)) == true &*&
        ExtractIf_own::<'a, T, F, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<F>() &*& type_interp::<A>() &*&
        ExtractIf_own::<'a, T, F, A>(t1, v);
{
    open <ExtractIf<'a, T, F, A>>.own(t0, v);
    assert [1/2]ghost_cell(?id, _);
    Send::send::<F>(t0, t1, v.`pred`);
    // `ExtractIf<'a, T, F, A>: Send` implies `&'a mut Vec<T, A>: Send`, hence `Vec<T, A>: Send`,
    // hence `T: Send && A: Send` (`unsafe impl<T: Send, A: Allocator + Send> Send for Vec<T, A>`).
    assume(is_Send(typeid(T)) == true && is_Send(typeid(A)) == true && is_Send(typeid(Vec<T, A>)) == true);
    {
        produce_lem_ptr_chunk implies(
            ExtractIf_fbc::<T, A>(t0, v.vec, id, v.end, v.old_len),
            ExtractIf_fbc::<T, A>(t1, v.vec, id, v.end, v.old_len)
        )() {
            ExtractIf_fbc_send::<T, A>(t0, t1, v.vec, id, v.end, v.old_len);
        } {
            produce_lem_ptr_chunk implies(
                ExtractIf_fbc::<T, A>(t1, v.vec, id, v.end, v.old_len),
                ExtractIf_fbc::<T, A>(t0, v.vec, id, v.end, v.old_len)
            )() {
                ExtractIf_fbc_send::<T, A>(t1, t0, v.vec, id, v.end, v.old_len);
            } {
                full_borrow_implies(
                    'a,
                    ExtractIf_fbc::<T, A>(t0, v.vec, id, v.end, v.old_len),
                    ExtractIf_fbc::<T, A>(t1, v.vec, id, v.end, v.old_len)
                );
            }
        }
    }
    close <ExtractIf<'a, T, F, A>>.own(t1, v);
}

lem ExtractIf_own_mono<'a0, 'a1, T, F0, F1, A>()
    req type_interp::<T>() &*& type_interp::<F0>() &*& type_interp::<F1>() &*& type_interp::<A>() &*&
        ExtractIf_own::<'a0, T, F0, A>(?t, ?v) &*&
        lifetime_inclusion('a1, 'a0) == true &*&
        is_subtype_of::<F0, F1>() == true;
    ens type_interp::<T>() &*& type_interp::<F0>() &*& type_interp::<F1>() &*& type_interp::<A>() &*&
        ExtractIf_own::<'a1, T, F1, A>(t, ExtractIf::<'a1, T, F1, A> {
            vec: v.vec as *_,
            idx: upcast(v.idx),
            end: upcast(v.end),
            del: upcast(v.del),
            old_len: upcast(v.old_len),
            `pred`: upcast(v.`pred`)
        });
{
    open <ExtractIf<'a0, T, F0, A>>.own(t, v);
    assert [1/2]ghost_cell(?id, _);
    own_mono::<F0, F1>(t, v.`pred`);
    full_borrow_mono('a0, 'a1, ExtractIf_fbc::<T, A>(t, v.vec, id, v.end, v.old_len));
    // `upcast` on `usize` is identity (https://github.com/verifast/verifast/issues/610).
    assume(upcast(v.idx) == v.idx && upcast(v.end) == v.end && upcast(v.del) == v.del && upcast(v.old_len) == v.old_len);
    close <ExtractIf<'a1, T, F1, A>>.own(t, ExtractIf::<'a1, T, F1, A> {
        vec: v.vec as *_,
        idx: upcast(v.idx),
        end: upcast(v.end),
        del: upcast(v.del),
        old_len: upcast(v.old_len),
        `pred`: upcast(v.`pred`)
    });
}

lem ptr_align_step<T>(p: *T)
    req 0 <= p as usize &*& p as usize % std::mem::align_of::<T>() == 0;
    ens 0 <= (p + 1) as usize &*& (p + 1) as usize % std::mem::align_of::<T>() == 0;
{
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    size_align::<T>();
    let a = std::mem::align_of::<T>();
    let sz = std::mem::size_of::<T>();
    let p0 = p as usize;
    div_rem_nonneg(p0, a);
    div_rem_nonneg(sz, a);
    div_rem_nonneg_unique(p0 + sz, a, p0 / a + sz / a, 0);
}

fix u8s_for_elems<T>(vs: list<T>, bs: list<option<u8>>) -> bool {
    match vs {
        nil => bs == nil,
        cons(v, vs0) =>
            length(bs) >= std::mem::size_of::<T>() &&
            some(v) == of_u8s_(take(std::mem::size_of::<T>(), bs)) &&
            u8s_for_elems::<T>(vs0, drop(std::mem::size_of::<T>(), bs))
    }
}

lem take_drop_append_eq<t>(n: usize, xs: list<t>, ys: list<t>)
    req length(xs) == n;
    ens take(n, append(xs, ys)) == xs &*& drop(n, append(xs, ys)) == ys;
{
    match xs {
        nil => {}
        cons(x, xs0) => {
            take_drop_append_eq(n - 1, xs0, ys);
        }
    }
}

lem array_to_u8s_bytes<T>(p: *T)
    req p[..?n] |-> ?vs;
    ens (p as *u8)[..n * std::mem::size_of::<T>()] |-?-> ?bs &*&
        u8s_for_elems::<T>(vs, bs) == true &*&
        (n == 0 || p as usize % std::mem::align_of::<T>() == 0);
{
    open array::<T>(p, n, vs);
    match vs {
        nil => {
            close array_::<u8>(p as *u8, 0, nil);
        }
        cons(v, vs0) => {
            to_u8s_::<T>(p);
            assert (p as *u8)[..std::mem::size_of::<T>()] |-?-> ?b0;
            array_to_u8s_bytes::<T>(p + 1);
            assert ((p + 1) as *u8)[..(n - 1) * std::mem::size_of::<T>()] |-?-> ?bs0;
            array__join::<u8>(p as *u8);
            take_drop_append_eq(std::mem::size_of::<T>(), b0, bs0);
        }
    }
}

lem u8s_bytes_to_array<T>(p: *T, vs: list<T>)
    req (p as *u8)[..?m] |-?-> ?bs &*&
        0 <= p as usize &*& p as usize % std::mem::align_of::<T>() == 0 &*&
        u8s_for_elems::<T>(vs, bs) == true;
    ens p[..length(vs)] |-> vs &*&
        0 <= ((p as *u8) + m) as usize &*& ((p as *u8) + m) as usize % std::mem::align_of::<T>() == 0;
{
    match vs {
        nil => {
            open array_::<u8>(p as *u8, m, bs);
            close array::<T>(p, 0, nil);
        }
        cons(v, vs0) => {
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            let sz = std::mem::size_of::<T>();
            array__split::<u8>(p as *u8, sz);
            from_u8s_::<T>(p);
            ptr_align_step::<T>(p);
            assert ((p as *u8) + sz) == ((p + 1) as *u8);
            u8s_bytes_to_array::<T>(p + 1, vs0);
            close array::<T>(p, length(vs), vs);
        }
    }
}

lem array__map_some_to_array<T>(p: *T, vs: list<T>)
    req p[..length(vs)] |-?-> map(some, vs);
    ens p[..length(vs)] |-> vs;
{
    match vs {
        nil => {
            open array_::<T>(p, 0, nil);
            close array::<T>(p, 0, nil);
        }
        cons(v, vs0) => {
            open array_::<T>(p, length(vs), _);
            array__map_some_to_array::<T>(p + 1, vs0);
            close array::<T>(p, length(vs), vs);
        }
    }
}

// Connecting base lemma (called directly by `ExtractIf::new`): splits `buf[..old_len]`
// at `start` after `vec.set_len(0)` to establish `ExtractIf_fbc` in state
// `some(pair(start, 0))` for all `T` (including ZSTs with `cap == usize::MAX`).
lem ExtractIf_init_from_vec_buffer<T, A>(
    t: thread_id_t,
    vec: *Vec<T, A>,
    alloc_id: std::alloc::alloc_id_t,
    buf: *T,
    start: usize,
    end: usize,
    old_len: usize,
    cap: usize
) -> i32
    req type_interp::<T>() &*&
        type_interp::<A>() &*&
        type_interp::<Vec<T, A>>() &*&
        struct_Vec_padding::<T, A>(vec) &*&
        (*vec).buf |-> ?rv &*&
        (*vec).len |-> 0 &*&
        RawVec(t, rv, alloc_id, buf, cap) &*&
        0 <= start &*& start <= end &*& end <= old_len &*& old_len <= cap &*&
        cap * std::mem::size_of::<T>() <= isize::MAX &*&
        0 <= buf as usize &*& buf as usize % std::mem::align_of::<T>() == 0 &*&
        array_at_lft(alloc_id.lft, buf, old_len, ?elems) &*& foreach(elems, own::<T>(t)) &*&
        array_at_lft_(alloc_id.lft, buf + old_len, cap - old_len, _);
    ens [1/2]ghost_cell::<option<pair<usize, usize>>>(result, some(pair(start, 0))) &*&
        ExtractIf_fbc::<T, A>(t, vec, result, end, old_len)();
{
    array_at_lft_split::<T>(buf, start);
    foreach_split(elems, own::<T>(t), start);
    close array_at_lft_::<T>(alloc_id.lft, buf + start, 0, nil);
    let id = create_ghost_cell::<option<pair<usize, usize>>>(some(pair(start, 0)));
    close ExtractIf_fbc::<T, A>(t, vec, id, end, old_len)();
    return id;
}

// Connecting restoring lemma (called directly inside `ExtractIf::new`'s
// `full_borrow_convert_strong`): in BOTH `none` (after `ExtractIf::drop`) and
// `some(p)` (if `ExtractIf` is leaked via `mem::forget`, relying on `vec.set_len(0)`
// leak amplification), `ExtractIf_fbc` restores `<Vec<T, A>>.full_borrow_content(t, vec)()`.
lem ExtractIf_fbc_restore_vec<T, A>(
    t: thread_id_t,
    vec: *Vec<T, A>,
    ghost_cell_id: i32,
    end: usize,
    old_len: usize
)
    req ExtractIf_fbc::<T, A>(t, vec, ghost_cell_id, end, old_len)();
    ens type_interp::<T>() &*& type_interp::<A>() &*& type_interp::<Vec<T, A>>() &*&
        <Vec<T, A>>.full_borrow_content(t, vec)();
{
    open ExtractIf_fbc::<T, A>(t, vec, ghost_cell_id, end, old_len)();
    assert [1/2]ghost_cell(ghost_cell_id, ?state);
    leak [1/2]ghost_cell(ghost_cell_id, state);
    match state {
        none => {
            close_full_borrow_content::<Vec<T, A>>(t, vec);
        }
        some(p) => {
            assert (*vec).buf |-> ?rv &*& (*vec).len |-> 0 &*& RawVec(t, rv, ?alloc_id, ?buf, ?cap);
            assert array_at_lft(alloc_id.lft, buf, fst(p) - snd(p), ?retained);
            assert array_at_lft(alloc_id.lft, buf + fst(p), old_len - fst(p), ?tail);
            leak foreach(retained, own::<T>(t));
            leak foreach(tail, own::<T>(t));
            array_at_lft_to_array_at_lft_::<T>(buf);
            array_at_lft__join::<T>(buf);
            array_at_lft_to_array_at_lft_::<T>(buf + fst(p));
            array_at_lft__join::<T>(buf);
            array_at_lft__join::<T>(buf);
            close array_at_lft::<T>(alloc_id.lft, buf, 0, nil);
            close foreach(nil, own::<T>(t));
            open_points_to(&(*vec).buf);
            close_points_to(vec);
            assert *vec |-> ?v1;
            close <Vec<T, A>>.own(t, v1);
            close_full_borrow_content::<Vec<T, A>>(t, vec);
        }
    }
}

@*/

fn slice_range__VeriFast_wrapper<R: RangeBounds<usize>>(range: R, old_len: usize) -> Range<usize>
//@ req thread_token(?t) &*& <R>.own(t, range);
//@ ens thread_token(t) &*& <std::ops::Range<usize>>.own(t, result) &*& 0 <= result.start &*& result.start <= result.end &*& result.end <= old_len;
//@ on_unwind_ens thread_token(t);
//@ assume_correct
{
    slice::range(range, ..old_len)
}

impl<'a, T, F, A: Allocator> ExtractIf<'a, T, F, A> {
    pub(super) fn new<R: RangeBounds<usize>>(vec: &'a mut Vec<T, A>, pred: F, range: R) -> Self
    //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& full_borrow('a, <Vec<T, A>>.full_borrow_content(t, vec)) &*& <F>.own(t, `pred`) &*& <R>.own(t, range);
    //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <ExtractIf<'a, T, F, A>>.own(t, result);
    {
        //@ let klong = open_full_borrow_strong('a, <Vec<T, A>>.full_borrow_content(t, vec), q);
        //@ open_full_borrow_content::<Vec<T, A>>(t, vec);
        //@ assert *vec |-> ?v0;
        //@ open <Vec<T, A>>.own(t, v0);
        //@ assert RawVec(t, v0.buf, ?alloc_id, ?buf, ?cap);
        //@ let vref = precreate_ref(vec);
        //@ init_ref_readonly(vref, 1/2);
        //@ open_points_to(vref);
        let old_len = vec.len();
        //@ close_points_to(vref, 1/2);
        //@ end_ref_readonly(vref);
        //@ open_points_to(vec);
        //@ close_points_to(&(*vec).buf);
        let Range { start, end } = slice_range__VeriFast_wrapper(range, old_len);
        //@ leak <std::ops::Range<usize>>.own(t, _);

        // Guard against the vec getting leaked (leak amplification)
        // SAFETY: Setting length to 0 is always okay.
        unsafe {
            vec.set_len(0);
        }
        /*@ {
        produce_type_interp::<T>();
        produce_type_interp::<A>();
        produce_type_interp::<Vec<T, A>>();
        let ghost_cell_id = ExtractIf_init_from_vec_buffer::<T, A>(t, vec, alloc_id, buf, start, end, old_len, cap);
        {
            pred Ctx() = true;
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                ExtractIf_fbc::<T, A>(t, vec, ghost_cell_id, end, old_len),
                klong,
                <Vec<T, A>>.full_borrow_content(t, vec)
            )() {
                open Ctx();
                ExtractIf_fbc_restore_vec::<T, A>(t, vec, ghost_cell_id, end, old_len);
                leak type_interp::<T>() &*& type_interp::<A>() &*& type_interp::<Vec<T, A>>();
            } {
                close Ctx();
                close_full_borrow_strong(
                    klong,
                    <Vec<T, A>>.full_borrow_content(t, vec),
                    ExtractIf_fbc::<T, A>(t, vec, ghost_cell_id, end, old_len)
                );
                full_borrow_mono(klong, 'a, ExtractIf_fbc::<T, A>(t, vec, ghost_cell_id, end, old_len));
            }
        }
        } @*/
        let res = ExtractIf { vec, idx: start, del: 0, end, old_len, pred };
        //@ close <ExtractIf<'a, T, F, A>>.own(t, res);
        res
    }

    /// Returns a reference to the underlying allocator.
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn allocator(&self) -> &A {
        self.vec.allocator()
    }
}

fn call_pred__VeriFast_wrapper<T, F: FnMut(&mut T) -> bool>(f: &mut F, element: &mut T) -> bool
//@ req thread_token(?t) &*& *f |-> ?f0 &*& <F>.own(t, f0) &*& *element |-> ?element0 &*& <T>.own(t, element0);
//@ ens thread_token(t) &*& *f |-> ?f1 &*& <F>.own(t, f1) &*& *element |-> ?element1 &*& <T>.own(t, element1);
//@ on_unwind_ens thread_token(t) &*& *f |-> ?f1 &*& <F>.own(t, f1) &*& *element |-> ?element1 &*& <T>.own(t, element1);
//@ assume_correct
{
    f(element)
}

#[stable(feature = "extract_if", since = "1.87.0")]
impl<T, F, A: Allocator> Iterator for ExtractIf<'_, T, F, A>
where
    F: FnMut(&mut T) -> bool,
{
    type Item = T;

    fn next(&mut self) -> Option<T>
    //@ req thread_token(?t) &*& [?q]lifetime_token('_0) &*& *self |-> ?self0 &*& <ExtractIf<'_0, T, F, A>>.own(t, self0);
    //@ ens thread_token(t) &*& [q]lifetime_token('_0) &*& *self |-> ?self1 &*& <ExtractIf<'_0, T, F, A>>.own(t, self1) &*& <Option<T>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('_0) &*& *self |-> ?self1 &*& <ExtractIf<'_0, T, F, A>>.own(t, self1);
    {
        //@ assert lifetime_token(?flft);
        loop {
            //@ inv thread_token(t) &*& lifetime_token(flft) &*& [q]lifetime_token('_0) &*& *self |-> ?self_cur &*& <ExtractIf<'_0, T, F, A>>.own(t, self_cur);
            //@ open_points_to(self);
            if self.idx < self.end {
            let i = self.idx;
            //@ open <ExtractIf<'_0, T, F, A>>.own(t, self_cur);
            //@ assert [1/2]ghost_cell(?ghost_cell_id, some(pair(?idx0, ?del0)));
            //@ open_full_borrow(q, '_0, ExtractIf_fbc::<T, A>(t, self_cur.vec, ghost_cell_id, self_cur.end, self_cur.old_len));
            //@ open ExtractIf_fbc::<T, A>(t, self_cur.vec, ghost_cell_id, self_cur.end, self_cur.old_len)();
            //@ merge_fractions ghost_cell(ghost_cell_id, _);
            //@ assert (*self_cur.vec).buf |-> ?rv &*& RawVec(t, rv, ?alloc_id, ?buf, ?cap);
            //@ RawVec_inv::<T, A>();
            //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
            //@ assert array_at_lft(alloc_id.lft, buf, idx0 - del0, ?retained);
            //@ assert array_at_lft(alloc_id.lft, buf + idx0, self_cur.old_len - idx0, ?tail);
            //@ open array_at_lft::<T>(alloc_id.lft, buf + idx0, self_cur.old_len - idx0, tail);
            //@ open foreach(tail, own::<T>(t));
            //@ assert points_to_at_lft(alloc_id.lft, buf + idx0, ?cur_val0);
            //@ open_points_to_at_lft(buf + idx0, q_alloc/2);
            //@ open own::<T>(t)(cur_val0);
            //@ assert array_at_lft(alloc_id.lft, buf + idx0 + 1, self_cur.old_len - idx0 - 1, ?tail_rest);
            // SAFETY:
            //  We know that `i < self.end` from the if guard and that `self.end <= self.old_len` from
            //  the validity of `Self`. Therefore `i` points to an element within `vec`.
            //
            //  Additionally, the i-th element is valid because each element is visited at most once
            //  and it is the first time we access vec[i].
            //
            //  Note: we can't use `vec.get_unchecked_mut(i)` here since the precondition for that
            //  function is that i < vec.len(), but we've set vec's length to zero.
            //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            //@ mul_mono_l(i, cap, std::mem::size_of::<T>());
            let cur = unsafe { &mut *self.vec.as_mut_ptr().add(i) };
            let f = &mut self.pred;
            let c = &mut *cur;
            let drained = call_pred__VeriFast_wrapper(f, c);
            //@ assert *(buf + idx0) |-> ?cur_val1 &*& <T>.own(t, cur_val1);
            // Update the index *after* the predicate is called. If the index
            // is updated prior and the predicate panics, the element at this
            // index would be leaked.
            self.idx += 1;
            if drained {
                self.del += 1;
                // SAFETY: We never touch this element again after returning it.
                let r = Some(unsafe { ptr::read(cur) });
                /*@ {
                close_points_to_at_lft_(buf + idx0);
                lifetime_token_trade_back(q_alloc, alloc_id.lft);
                close array_at_lft_::<T>(alloc_id.lft, buf + idx0 + 1, 0, nil);
                close array_at_lft_::<T>(alloc_id.lft, buf + idx0, 1, _);
                array_at_lft__join::<T>(buf + (idx0 - del0));
                ghost_cell_mutate::<option<pair<usize, usize>>>(ghost_cell_id, some(pair(idx0 + 1, del0 + 1)));
                close ExtractIf_fbc::<T, A>(t, self_cur.vec, ghost_cell_id, self_cur.end, self_cur.old_len)();
                close_full_borrow(ExtractIf_fbc::<T, A>(t, self_cur.vec, ghost_cell_id, self_cur.end, self_cur.old_len));
                close_points_to(self);
                close <ExtractIf<'_0, T, F, A>>.own(t, *self);
                close <std::option::Option<T>>.own(t, r);
                } @*/
                return r;
            } else if self.del > 0 {
                // SAFETY: `self.del` > 0, so the hole slot must not overlap with current element.
                // We use copy for move, and never touch this element again.
                unsafe {
                    //@ mul_mono_l(idx0 - del0, cap, std::mem::size_of::<T>());
                    let hole_slot = self.vec.as_mut_ptr().add(i - self.del);
                    /*@ {
                    open array_at_lft_::<T>(alloc_id.lft, buf + (idx0 - del0), del0, _);
                    open_points_to_at_lft_(buf + (idx0 - del0), q_alloc/2);
                    close array_::<T>(buf + (idx0 - del0) + 1, 0, nil);
                    close array_::<T>(buf + (idx0 - del0), 1, _);
                    close array::<T>(buf + idx0 + 1, 0, nil);
                    close array::<T>(buf + idx0, 1, [cur_val1]);
                    } @*/
                    ptr::copy_nonoverlapping(cur, hole_slot, 1);
                    /*@ {
                    open array::<T>(buf + (idx0 - del0), 1, [cur_val1]);
                    open array::<T>(buf + (idx0 - del0) + 1, 0, nil);
                    open array::<T>(buf + idx0, 1, [cur_val1]);
                    open array::<T>(buf + idx0 + 1, 0, nil);
                    close_points_to_at_lft(buf + (idx0 - del0));
                    close_points_to_at_lft_(buf + idx0);
                    lifetime_token_trade_back(q_alloc, alloc_id.lft);
                    close array_at_lft::<T>(alloc_id.lft, buf + (idx0 - del0) + 1, 0, nil);
                    close array_at_lft::<T>(alloc_id.lft, buf + (idx0 - del0), 1, [cur_val1]);
                    array_at_lft_join::<T>(buf);
                    close array_at_lft_::<T>(alloc_id.lft, buf + idx0 + 1, 0, nil);
                    close array_at_lft_::<T>(alloc_id.lft, buf + idx0, 1, _);
                    array_at_lft__join::<T>(buf + (idx0 - del0 + 1));
                    close own::<T>(t)(cur_val1);
                    close foreach([], own::<T>(t));
                    close foreach([cur_val1], own::<T>(t));
                    foreach_append(retained, [cur_val1]);
                    } @*/
                }
                /*@ {
                ghost_cell_mutate::<option<pair<usize, usize>>>(ghost_cell_id, some(pair(idx0 + 1, del0)));
                close ExtractIf_fbc::<T, A>(t, self_cur.vec, ghost_cell_id, self_cur.end, self_cur.old_len)();
                close_full_borrow(ExtractIf_fbc::<T, A>(t, self_cur.vec, ghost_cell_id, self_cur.end, self_cur.old_len));
                close_points_to(self);
                close <ExtractIf<'_0, T, F, A>>.own(t, *self);
                } @*/
            }
            /*@ {
            if del0 == 0 {
                close_points_to_at_lft(buf + idx0);
                lifetime_token_trade_back(q_alloc, alloc_id.lft);
                close array_at_lft::<T>(alloc_id.lft, buf + idx0 + 1, 0, nil);
                close array_at_lft::<T>(alloc_id.lft, buf + idx0, 1, [cur_val1]);
                array_at_lft_join::<T>(buf);
                close own::<T>(t)(cur_val1);
                close foreach([], own::<T>(t));
                close foreach([cur_val1], own::<T>(t));
                foreach_append(retained, [cur_val1]);
                open array_at_lft_::<T>(alloc_id.lft, buf + idx0, 0, _);
                close array_at_lft_::<T>(alloc_id.lft, buf + idx0 + 1, 0, nil);
                ghost_cell_mutate::<option<pair<usize, usize>>>(ghost_cell_id, some(pair(idx0 + 1, 0)));
                close ExtractIf_fbc::<T, A>(t, self_cur.vec, ghost_cell_id, self_cur.end, self_cur.old_len)();
                close_full_borrow(ExtractIf_fbc::<T, A>(t, self_cur.vec, ghost_cell_id, self_cur.end, self_cur.old_len));
                close_points_to(self);
                close <ExtractIf<'_0, T, F, A>>.own(t, *self);
            }
            } @*/
            } else {
                //@ close_points_to(self);
                break;
            }
        }
        //@ close <std::option::Option<T>>.own(t, None);
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(self.end - self.idx))
    }
}

unsafe fn drop_body__VeriFast_wrapper<'a, T, F, A: Allocator>(this: &mut ExtractIf<'a, T, F, A>)
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& <ExtractIf<'a, T, F, A>>.full_borrow_content(t, this)();
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& (*this).vec |-> ?_vec &*& full_borrow('a, <Vec<T, A>>.full_borrow_content(t, _vec)) &*& (*this).idx |-> ?_idx &*& (*this).end |-> ?_end &*& (*this).del |-> ?_del &*& (*this).old_len |-> ?_old_len &*& (*this).`pred` |-> ?p &*& <F>.own(t, p) &*& struct_ExtractIf_padding(this);
{
    //@ assert lifetime_token(?flft);
    //@ open <ExtractIf<'a, T, F, A>>.full_borrow_content(t, this)();
    //@ open_points_to(this);
    //@ open <ExtractIf<'a, T, F, A>>.own(t, ?self0);
    //@ assert [1/2]ghost_cell(?ghost_cell_id, some(pair(?idx0, ?del0)));
    //@ let klong = open_full_borrow_strong('a, ExtractIf_fbc::<T, A>(t, self0.vec, ghost_cell_id, self0.end, self0.old_len), q);
    //@ open ExtractIf_fbc::<T, A>(t, self0.vec, ghost_cell_id, self0.end, self0.old_len)();
    //@ merge_fractions ghost_cell(ghost_cell_id, _);
    //@ assert (*self0.vec).buf |-> ?rv &*& RawVec(t, rv, ?alloc_id, ?buf, ?cap);
    //@ assert array_at_lft(alloc_id.lft, buf, idx0 - del0, ?retained);
    //@ assert array_at_lft(alloc_id.lft, buf + idx0, self0.old_len - idx0, ?tail);
    if this.del > 0 {
        // SAFETY: Trailing unchecked items must be valid since we never touch them.
        unsafe {
            //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            //@ mul_mono_l(idx0, cap, std::mem::size_of::<T>());
            //@ mul_mono_l(idx0 - del0, cap, std::mem::size_of::<T>());
            //@ let k_ptr = begin_lifetime();
            //@ points_to_limits(&(*self0.vec).buf);
            //@ share_RawVec(k_ptr, &(*self0.vec).buf);
            //@ let vref = precreate_ref(self0.vec);
            //@ open_ref_init_perm_Vec(vref);
            //@ init_ref_RawVec_(&(*vref).buf);
            //@ let klong_buf = open_frac_borrow_strong(k_ptr, ref_initialized_(&(*vref).buf), 1/2);
            //@ open [?f_buf]ref_initialized_::<RawVec<T, A>>(&(*vref).buf)();
            //@ init_ref_readonly(&(*vref).len, 1/2);
            //@ init_ref_padding_Vec(vref, 1/2);
            /*@ {
            pred P() = ref_padding_initialized(vref) &*& ref_initialized(&(*vref).len);
            close [1 - f_buf]P();
            close_ref_initialized_Vec(vref);
            open P();
            } @*/
            //@ assert pointer_within_limits(ref_origin(&(*self0.vec).buf)) == true;
            let src = this.vec.as_ptr().add(this.idx);
            /*@ {
            open_ref_initialized_Vec(vref);
            end_ref_readonly(&(*vref).len);
            assert (*self0.vec).len |-> 0;
            end_ref_padding_Vec(vref);
            assert struct_Vec_padding::<T, A>(self0.vec);
            close [f_buf]ref_initialized_::<RawVec<T, A>>(&(*vref).buf)();
            {
                pred CtxBuf() = true;
                produce_lem_ptr_chunk frac_borrow_convert_strong(
                    CtxBuf,
                    scaledp(f_buf, ref_initialized_(&(*vref).buf)),
                    klong_buf,
                    f_buf,
                    ref_initialized_(&(*vref).buf)
                )() {
                    open CtxBuf();
                    open scaledp(f_buf, ref_initialized_(&(*vref).buf))();
                } {
                    close CtxBuf();
                    close scaledp(f_buf, ref_initialized_(&(*vref).buf))();
                    close_frac_borrow_strong(
                        klong_buf,
                        ref_initialized_(&(*vref).buf),
                        scaledp(f_buf, ref_initialized_(&(*vref).buf))
                    );
                    leak full_borrow(klong_buf, scaledp(f_buf, ref_initialized_(&(*vref).buf)));
                }
            }
            } @*/
            //@ end_lifetime(k_ptr);
            //@ end_share_RawVec(&(*self0.vec).buf);
            let dst = this.vec.as_mut_ptr().add(this.idx - this.del);
            let count = this.old_len - this.idx;
            //@ RawVec_inv::<T, A>();
            //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q_alloc = lifetime_token_trade(flft, 1/2, alloc_id.lft);
            /*@ {
            assert array_at_lft_(alloc_id.lft, buf + (idx0 - del0), del0, ?hole_vs);
            array_at_lft_to_array_at_lft_::<T>(buf + idx0);
            array_at_lft__join::<T>(buf + (idx0 - del0));
            open_array_at_lft_::<T>(buf + (idx0 - del0), q_alloc);
            array__split::<T>(buf + (idx0 - del0), del0);
            take_drop_append_eq(del0, hole_vs, map(some, tail));
            array__map_some_to_array::<T>(buf + idx0, tail);
            let sz = std::mem::size_of::<T>();
            array_to_u8s_bytes::<T>(buf + idx0);
            assert ((buf + idx0) as *u8)[..count * sz] |-?-> ?bs;
            if del0 >= count {
                array__split::<T>(buf + (idx0 - del0), count);
                array__to_u8s_::<T>(buf + (idx0 - del0), count);
                close exists::<option<isize>>(none);
            } else {
                array__to_u8s_::<T>(buf + (idx0 - del0), del0);
                close exists::<option<isize>>(some(-del0));
            }
            } @*/
            ptr::copy(src, dst, count);
            /*@ {
            u8s_bytes_to_array::<T>(buf + (idx0 - del0), tail);
            if del0 >= count {
                if count == 0 {
                    open array_::<u8>((buf + idx0) as *u8, 0, _);
                    close array_::<T>(buf + idx0, 0, nil);
                } else {
                    u8s__to_array_::<T>(buf + idx0, count);
                }
                array__join::<T>(buf + (self0.old_len - del0));
            } else {
                u8s__to_array_::<T>(buf + (self0.old_len - del0), del0);
            }
            assert (buf + (self0.old_len - del0))[..del0] |-?-> ?new_hole;
            array_to_array_::<T>(buf + (idx0 - del0));
            array__join::<T>(buf + (idx0 - del0));
            close_array_at_lft_::<T>(buf + (idx0 - del0));
            lifetime_token_trade_back(q_alloc, alloc_id.lft);
            array_at_lft__split::<T>(buf + (idx0 - del0), count);
            take_drop_append_eq(count, map(some, tail), new_hole);
            if count == 0 {
                open array_at_lft_::<T>(alloc_id.lft, buf + (idx0 - del0), 0, _);
                match tail { nil => {} cons(x, xs) => {} }
                close array_at_lft::<T>(alloc_id.lft, buf + (idx0 - del0), 0, tail);
            } else {
                array_at_lft__to_array_at_lft::<T>(buf + (idx0 - del0), tail);
            }
            array_at_lft__join::<T>(buf + (self0.old_len - del0));
            } @*/
        }
    }
    /*@ {
    if del0 == 0 {
        open array_at_lft_::<T>(alloc_id.lft, buf + idx0, 0, _);
    }
    array_at_lft_join::<T>(buf);
    foreach_append(retained, tail);
    } @*/
    // SAFETY: After filling holes, all items are in contiguous memory.
    unsafe {
        this.vec.set_len(this.old_len - this.del);
    }
    /*@ {
    open_points_to(&(*self0.vec).buf);
    close_points_to(self0.vec);
    assert *self0.vec |-> ?v1;
    close <Vec<T, A>>.own(t, v1);
    close_full_borrow_content::<Vec<T, A>>(t, self0.vec);
    ghost_cell_mutate::<option<pair<usize, usize>>>(ghost_cell_id, none);
    {
        pred Ctx() =
            type_interp::<T>() &*&
            type_interp::<A>() &*&
            type_interp::<Vec<T, A>>() &*&
            [1/2]ghost_cell::<option<pair<usize, usize>>>(ghost_cell_id, none);
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            <Vec<T, A>>.full_borrow_content(t, self0.vec),
            klong,
            ExtractIf_fbc::<T, A>(t, self0.vec, ghost_cell_id, self0.end, self0.old_len)
        )() {
            open Ctx();
            open_full_borrow_content::<Vec<T, A>>(t, self0.vec);
            close ExtractIf_fbc::<T, A>(t, self0.vec, ghost_cell_id, self0.end, self0.old_len)();
        } {
            close Ctx();
            close_full_borrow_strong(
                klong,
                ExtractIf_fbc::<T, A>(t, self0.vec, ghost_cell_id, self0.end, self0.old_len),
                <Vec<T, A>>.full_borrow_content(t, self0.vec)
            );
            full_borrow_mono(klong, 'a, <Vec<T, A>>.full_borrow_content(t, self0.vec));
        }
    }
    leak [1/2]ghost_cell(_, _);
    } @*/
}

#[stable(feature = "extract_if", since = "1.87.0")]
impl<T, F, A: Allocator> Drop for ExtractIf<'_, T, F, A> {
    fn drop(&mut self) {
        unsafe { drop_body__VeriFast_wrapper(self) }
    }
}

#[stable(feature = "extract_if", since = "1.87.0")]
impl<T, F, A> fmt::Debug for ExtractIf<'_, T, F, A>
where
    T: fmt::Debug,
    A: Allocator,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // We have to use pointer arithmetics here,
        // because the length of `self.vec` is temporarily set to 0.
        let start = self.vec.as_ptr();

        // SAFETY: we always keep first `self.idx - self.del` elements valid.
        let retained = unsafe { slice::from_raw_parts(start, self.idx - self.del) };

        let valid_tail =
            // SAFETY: we have not yet touched elements starting at `self.idx`.
            unsafe { slice::from_raw_parts(start.add(self.idx), self.old_len - self.idx) };

        let (remainder, skipped_tail) =
            // SAFETY: `end - idx <= old_len - idx`, because `end <= old_len`.
            // Also `idx <= end` by invariant.
            unsafe { valid_tail.split_at_unchecked(self.end - self.idx) };

        f.debug_struct("ExtractIf")
            .field("retained", &retained)
            .field("remainder", &remainder)
            .field("skipped_tail", &skipped_tail)
            .finish_non_exhaustive()
    }
}

#[cfg(all(kani, not(no_global_oom_handling)))]
#[path = "verify_extract_if.rs"]
mod verify;

pub(super) unsafe fn client_extract_if_borrow__VeriFast_wrapper<
    'a,
    T,
    F: FnMut(&mut T) -> bool,
    A: Allocator,
    R: RangeBounds<usize>,
>(
    v: &'a mut Vec<T, A>,
    pred: F,
    range: R,
) -> Option<T>
//@ req thread_token(?t) &*& t == currentThread &*& [?q]lifetime_token('a) &*& full_borrow('a, <Vec<T, A>>.full_borrow_content(t, v)) &*& <F>.own(t, `pred`) &*& <R>.own(t, range);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <std::option::Option<T>>.own(t, result);
{
    let mut ei = core::mem::ManuallyDrop::new(ExtractIf::new/*@::<'a, T, F, A, R>@*/(v, pred, range));
    let ei_ref = <core::mem::ManuallyDrop<ExtractIf<'a, T, F, A>> as core::ops::DerefMut>::deref_mut(&mut ei);
    let opt = ei_ref.next/*@::<'a, T, F, A, 'a>@*/();
    /*@ {
    close_full_borrow_content::<ExtractIf<'a, T, F, A>>(t, ei_ref);
    } @*/
    unsafe {
        drop_body__VeriFast_wrapper/*@::<T, F, A, 'a, 'a>@*/(ei_ref);
    }
    let pred_out = unsafe { ptr::read(&raw const ei_ref.pred) };
    core::mem::drop(pred_out);
    //@ close_points_to(ei_ref);
    //@ leak full_borrow(_, _);
    opt
}
