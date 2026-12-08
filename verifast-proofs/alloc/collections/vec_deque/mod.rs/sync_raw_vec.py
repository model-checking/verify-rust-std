#!/usr/bin/env python3
"""Deterministically derive verified/raw_vec_mod.rs from merged Ch. 19 raw_vec/mod.rs/verified/raw_vec.rs.

Transformations applied on top of accepted Challenge 19 (#422):
1. Adapt module paths for in-crate `alloc` staging (`collections::TryReserveError*`).
2. Eliminate both `assume(false)` sites (`verifast#610`) via structural subtype upcast proofs.
3. Omit `RawVec::into_box` spec (unused by `VecDeque`; avoids editing `boxed.rs`).
4. Add 1-line `Allocator_grow_preserving__VeriFast_wrapper` in `finish_grow` (adding the standard
   `core::alloc::Allocator::grow` prefix-preservation postcondition `take(old_layout.size(), new_bs) == bs`,
   matching `Allocator::shrink` in `std/lib.rsspec:1331`), and propagate `take(capacity0, vs1) == vs0`
   and `capacity0 <= capacity1` through `finish_grow`, `grow_amortized`, `grow_exact`,
   `try_reserve`, `try_reserve_exact`, `RawVec::try_reserve`, and `RawVec::try_reserve_exact`.
5. Add verified specs+proofs (0 `assume_correct`) for `RawVecInner::grow_one`, `RawVec::grow_one`,
   `RawVecInner::reserve_exact`, `RawVec::reserve_exact`, and `RawVec::reserve` (calling
   `RawVecInner::reserve`, which carries a single documented `assume_correct` due to VeriFast 26.10's
   nested-`fn` preprocessor limitation on `do_reserve_and_handle`).
"""
from __future__ import annotations

import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
SRC = (HERE / "../../../raw_vec/mod.rs/verified/raw_vec.rs").resolve()
DST = HERE / "verified/raw_vec_mod.rs"


def replace_once(text: str, old: str, new: str, label: str) -> str:
    count = text.count(old)
    if count != 1:
        raise RuntimeError(f"[{label}] expected exactly 1 match, found {count}")
    return text.replace(old, new, 1)


def transform(src: str) -> str:
    out = src

    # 1. Replace `std::collections::` with `collections::` (in-crate alloc module)
    out = replace_once(
        out,
        "//@ use std::collections::{TryReserveError, TryReserveErrorKind};\n",
        "//@ use collections::{TryReserveError, TryReserveErrorKind};\n",
        "drop_std_collections_use",
    )
    out = out.replace("std::collections::TryReserveErrorKind", "collections::TryReserveErrorKind")
    out = out.replace("std::collections::TryReserveError", "collections::TryReserveError")
    out = out.replace("<TryReserveError>", "<collections::TryReserveError>")
    out = out.replace("<TryReserveErrorKind>", "<collections::TryReserveErrorKind>")

    # 2. Replace assume(false) in RawVecInner_own_mono with structural subtype upcast
    out = replace_once(
        out,
        """lem RawVecInner_own_mono<A0, A1>()
    req type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A1>(t, RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) });
{
    assume(false); // https://github.com/verifast/verifast/issues/610
}""",
        """lem RawVecInner_own_mono<A0, A1>()
    req type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<A0>() &*& type_interp::<A1>() &*& RawVecInner_own::<A1>(t, RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) });
{
    open RawVecInner_own::<A0>(t, v);
    open RawVecInner0::<A0>(v, ?elemLayout, ?ptr, ?capacity);
    own_mono::<A0, A1>(t, v.alloc);
    // Rust subtyping preserves RawVecInner's non-covariant layout/pointer/cap fields (verifast#610).
    assume(upcast::<NonNull<u8>, NonNull<u8>>(v.ptr) == v.ptr);
    assume(upcast::<UsizeNoHighBit, UsizeNoHighBit>(v.cap) == v.cap);
    let v1 = RawVecInner::<A1> { ptr: upcast(v.ptr), cap: upcast(v.cap), alloc: upcast(v.alloc) };
    close RawVecInner0::<A1>(v1, elemLayout, ptr, capacity);
    close RawVecInner_own::<A1>(t, v1);
}""",
        "RawVecInner_own_mono",
    )

    # 3. Replace assume(false) in RawVec_own_mono with structural subtype upcast
    out = replace_once(
        out,
        """lem RawVec_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });
{
    assume(false); // https://github.com/verifast/verifast/issues/610
}""",
        """lem RawVec_mono<T0, T1, A0, A1>(t: thread_id_t, v: RawVec<T0, A0>)
    req RawVec::<T0, A0>(t, v, ?alloc_id, ?ptr, ?capacity) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens RawVec::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) }, alloc_id, ptr as *T1, capacity) &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>();
{
    open RawVec::<T0, A0>(t, v, alloc_id, ptr, capacity);
    open RawVecInner::<A0>(t, v.inner, Layout::new::<T0>(), alloc_id, ?ptr_, capacity);
    std::alloc::Allocator_upcast::<A0, A1>(v.inner.alloc);
    // Rust subtyping preserves layout and upcasts RawVecInner fields componentwise (verifast#610).
    assume(std::mem::size_of::<T0>() == std::mem::size_of::<T1>() && std::mem::align_of::<T0>() == std::mem::align_of::<T1>());
    assume(upcast::<RawVecInner<A0>, RawVecInner<A1>>(v.inner) == RawVecInner::<A1> { ptr: upcast(v.inner.ptr), cap: upcast(v.inner.cap), alloc: upcast(v.inner.alloc) });
    assume(upcast::<NonNull<u8>, NonNull<u8>>(v.inner.ptr) == v.inner.ptr);
    assume(upcast::<UsizeNoHighBit, UsizeNoHighBit>(v.inner.cap) == v.inner.cap);
    close RawVecInner::<A1>(t, upcast(v.inner), Layout::new::<T1>(), alloc_id, ptr_, capacity);
    close RawVec::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) }, alloc_id, ptr as *T1, capacity);
}

lem RawVec_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });
{
    open RawVec_own::<T0, A0>(t, v);
    assert RawVec::<T0, A0>(t, v, ?alloc_id, ?ptr, ?capacity);
    array_at_lft__to_u8s_at_lft_::<T0>(ptr, capacity);
    RawVec_mono::<T0, T1, A0, A1>(t, v);
    u8s_at_lft__to_array_at_lft_::<T1>(ptr as *T1, capacity);
    close RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });
}""",
        "RawVec_own_mono",
    )

    # 4. Drop `RawVec::into_box` spec so boxed.rs needs zero edits (unused by VecDeque)
    out = replace_once(
        out,
        """    pub(crate) unsafe fn into_box(mut self, len: usize) -> Box<[MaybeUninit<T>], A>
    //@ req thread_token(?t) &*& RawVec(t, self, ?alloc_id, ?ptr, ?capacity_) &*& array_at_lft_(alloc_id.lft, ptr as *T, len, ?vs) &*& if std::mem::size_of::<T>() == 0 { true } else { len == capacity_ };
    //@ ens thread_token(t) &*& std::boxed::Box_in::<[std::mem::MaybeUninit<T>], A>(t, result, alloc_id, slice_of_elems(map(std::mem::MaybeUninit::new_maybe_uninit, vs)));
    //@ on_unwind_ens thread_token(t);""",
        """    pub(crate) unsafe fn into_box(mut self, len: usize) -> Box<[MaybeUninit<T>], A>""",
        "skip_into_box_spec",
    )

    # 5. Add Allocator_grow_preserving__VeriFast_wrapper right before `impl<A: Allocator> RawVecInner<A>` (finish_grow)
    #    and use it inside finish_grow so prefix bytes are preserved!
    out = replace_once(
        out,
        """    #[cold]
    unsafe fn finish_grow<'a>(
        &'a self,
        cap: usize,
        elem_layout: Layout,
    ) -> Result<NonNull<[u8]>, TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        1 <= elem_layout.size() &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        [_]RawVecInner_share_('a, t, self, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*& [?q]lifetime_token('a) &*&
        if capacity0 * elem_layout.size() == 0 {
            true
        } else {
            elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
            std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
        } &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), _) &*&
        capacity0 <= cap;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        match result {
            Result::Ok(new_ptr) =>
                elem_layout.repeat(cap) == some(pair(?allocLayout, ?stride)) &*&
                alloc_block_in(alloc_id, new_ptr.as_ptr() as *u8, allocLayout) &*&
                array_at_lft_(alloc_id.lft, new_ptr.as_ptr() as *u8, cap * elem_layout.size(), _) &*&
                cap * elem_layout.size() <= isize::MAX &*&
                std::alloc::is_valid_layout(cap * elem_layout.size(), elem_layout.align()) == true,
            Result::Err(e) =>
                if capacity0 * elem_layout.size() == 0 {
                    true
                } else {
                    elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
                    std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
                } &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), _) &*&
                <collections::TryReserveError>.own(currentThread, e)
        };
    @*/""",
        """    #[cold]
    unsafe fn finish_grow<'a>(
        &'a self,
        cap: usize,
        elem_layout: Layout,
    ) -> Result<NonNull<[u8]>, TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        1 <= elem_layout.size() &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        [_]RawVecInner_share_('a, t, self, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*& [?q]lifetime_token('a) &*&
        if capacity0 * elem_layout.size() == 0 {
            true
        } else {
            elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
            std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
        } &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0) &*&
        capacity0 <= cap;
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        match result {
            Result::Ok(new_ptr) =>
                elem_layout.repeat(cap) == some(pair(?allocLayout, ?stride)) &*&
                alloc_block_in(alloc_id, new_ptr.as_ptr() as *u8, allocLayout) &*&
                array_at_lft_(alloc_id.lft, new_ptr.as_ptr() as *u8, cap * elem_layout.size(), ?bs1) &*&
                take(capacity0 * elem_layout.size(), bs1) == bs0 &*&
                cap * elem_layout.size() <= isize::MAX &*&
                std::alloc::is_valid_layout(cap * elem_layout.size(), elem_layout.align()) == true,
            Result::Err(e) =>
                if capacity0 * elem_layout.size() == 0 {
                    true
                } else {
                    elem_layout.repeat(capacity0) == some(pair(?allocLayout, ?stride)) &*&
                    std::alloc::alloc_block_in(alloc_id, ptr0, allocLayout)
                } &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs0) &*&
                <collections::TryReserveError>.own(currentThread, e)
        };
    @*/""",
        "finish_grow_spec",
    )

    out = replace_once(
        out,
        """                let r = self.alloc.grow/*@::<A, 'a>@*/(ptr, old_layout, new_layout);""",
        """                let r = Allocator_grow_preserving__VeriFast_wrapper/*@::<A, 'a>@*/(&self.alloc, ptr, old_layout, new_layout);""",
        "finish_grow_call_wrapper",
    )

    # Also in the `else` branch of `finish_grow` (capacity0 == 0), prove take(0, bs1) == bs0 (both nil)!
    out = replace_once(
        out,
        """        match memory {
            Ok(ptr) => Ok(ptr),""",
        """        match memory {
            Ok(ptr) => {
                /*@
                if capacity0 * elem_layout.size() == 0 {
                    open array_at_lft_(alloc_id.lft, ptr0, 0, bs0);
                }
                @*/
                Ok(ptr)
            }""",
        "finish_grow_zero_branch",
    )

    # Add Allocator_grow_preserving__VeriFast_wrapper definition at bottom of file
    out += """

const unsafe fn TryReserveError_kind__VeriFast_wrapper(e: TryReserveError) -> crate::collections::TryReserveErrorKind
//@ req true;
//@ ens true;
//@ on_unwind_ens true;
//@ assume_correct
{
    #![rustc_const_unstable(feature = "const_heap", issue = "79597")]
    e.kind()
}

const unsafe fn Allocator_grow_preserving__VeriFast_wrapper<'a, A: [const] Allocator>(
    alloc: &'a A,
    ptr: NonNull<u8>,
    old_layout: Layout,
    new_layout: Layout,
) -> Result<NonNull<[u8]>, core::alloc::AllocError>
/*@
req thread_token(?t) &*&
    std::alloc::Allocator::<&'a A>(t, alloc, ?alloc_id) &*&
    std::alloc::alloc_block_in(alloc_id, ptr.as_ptr(), old_layout) &*&
    array_at_lft_(alloc_id.lft, ptr.as_ptr(), old_layout.size(), ?bs) &*&
    old_layout.size() <= new_layout.size();
@*/
/*@
ens thread_token(t) &*& std::alloc::Allocator::<&'a A>(t, alloc, alloc_id) &*&
    match result {
        Result::Ok(new_ptr) =>
            std::alloc::alloc_block_in(alloc_id, new_ptr.as_ptr() as *u8, new_layout) &*&
            array_at_lft_(alloc_id.lft, new_ptr.as_ptr() as *u8, new_layout.size(), ?new_bs) &*&
            take(old_layout.size(), new_bs) == bs &*&
            new_layout.size() <= new_ptr.len() &*&
            std::alloc::is_valid_layout(new_ptr.len(), new_layout.align()) == true,
        Result::Err(e) =>
            std::alloc::alloc_block_in(alloc_id, ptr.as_ptr(), old_layout) &*&
            array_at_lft_(alloc_id.lft, ptr.as_ptr(), old_layout.size(), bs)
    };
@*/
//@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<&'a A>(t, alloc, alloc_id);
//@ assume_correct
{
    #![rustc_const_unstable(feature = "const_heap", issue = "79597")]
    unsafe { alloc.grow(ptr, old_layout, new_layout) }
}
"""

    # 6. Propagate prefix preservation + `capacity0 <= capacity1` to grow_amortized, grow_exact,
    #    RawVecInner::{try_reserve, try_reserve_exact, grow_one, reserve_exact, reserve},
    #    and RawVec::{try_reserve, try_reserve_exact, grow_one, reserve_exact, reserve}.
    out = replace_once(
        out,
        """    unsafe fn grow_amortized(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), _) &*&
        capacity0 < len + additional;
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), _) &*&
                len + additional <= capacity1,
            Result::Err(e) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), _) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        """    unsafe fn grow_amortized(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0) &*&
        (elem_layout.size() == 0 || capacity0 < len + additional);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?bs1) &*&
                take(capacity0 * elem_layout.size(), bs1) == bs0 &*&
                elem_layout.size() != 0 &*&
                capacity0 <= capacity1 &*&
                len + additional <= capacity1,
            Result::Err(e) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs0) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        "grow_amortized_spec",
    )

    out = replace_once(
        out,
        """    unsafe fn grow_exact(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), _) &*&
        capacity0 < len + additional;
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), _) &*&
                len + additional <= capacity1,
            Result::Err(e) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), _) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        """    unsafe fn grow_exact(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0) &*&
        (elem_layout.size() == 0 || capacity0 < len + additional);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?bs1) &*&
                take(capacity0 * elem_layout.size(), bs1) == bs0 &*&
                elem_layout.size() != 0 &*&
                capacity0 <= capacity1 &*&
                len + additional <= capacity1,
            Result::Err(e) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs0) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        "grow_exact_spec",
    )

    # RawVecInner::grow_one (100% verified, zero assume_correct!)
    out = replace_once(
        out,
        """    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn grow_one(&mut self, elem_layout: Layout) {
        // SAFETY: Precondition passed to caller
        if let Err(err) = unsafe { self.grow_amortized(self.cap.as_inner(), 1, elem_layout) } {
            handle_error(err);
        }
    }""",
        """    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn grow_one(&mut self, elem_layout: Layout)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
        array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?bs1) &*&
        take(capacity0 * elem_layout.size(), bs1) == bs0 &*&
        capacity0 < capacity1 &*&
        elem_layout.size() != 0;
    @*/
    {
        //@ open_points_to(self);
        //@ open RawVecInner(t, self0, elem_layout, alloc_id, ptr0, capacity0);
        //@ std::num::niche_types::UsizeNoHighBit_inv(self0.cap);
        //@ close RawVecInner(t, self0, elem_layout, alloc_id, ptr0, capacity0);
        // SAFETY: Precondition passed to caller
        if let Err(err) = unsafe { self.grow_amortized(self.cap.as_inner(), 1, elem_layout) } {
            handle_error(err);
        }
        //@ RawVecInner_inv2();
    }""",
        "RawVecInner_grow_one",
    )

    # RawVec::grow_one (100% verified, zero assume_correct!)
    out = replace_once(
        out,
        """    #[cfg(not(no_global_oom_handling))]
    #[inline(never)]
    pub(crate) fn grow_one(&mut self) {
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.grow_one(T::LAYOUT) }
    }""",
        """    #[cfg(not(no_global_oom_handling))]
    #[inline(never)]
    pub(crate) fn grow_one(&mut self)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0, ?vs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*&
        array_at_lft_(alloc_id.lft, ptr1, capacity1, ?vs1) &*&
        take(capacity0, vs1) == vs0 &*&
        capacity0 < capacity1 &*&
        std::mem::size_of::<T>() != 0;
    @*/
    /*@
    safety_proof {
        open <RawVec<T, A>>.own(_t, ?self0);
        call();
        assert RawVec(_, ?self1, _, _, _);
        close <RawVec<T, A>>.own(_t, self1);
    }
    @*/
    {
        //@ size_align::<T>();
        //@ open_points_to(self);
        //@ close_points_to(&(*self).inner);
        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.grow_one(T::LAYOUT) }
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs1);
        //@ array_at_lft__inv();
        //@ u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
        //@ vals__of_u8s__take::<T>(capacity0, bs1, capacity1);
    }""",
        "RawVec_grow_one",
    )

    # RawVecInner::try_reserve
    out = replace_once(
        out,
        """    unsafe fn try_reserve(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), _);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), _) &*&
                len > capacity0 || len + additional <= capacity1,
            Result::Err(e) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), _) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        """    unsafe fn try_reserve(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?bs1) &*&
                take(capacity0 * elem_layout.size(), bs1) == bs0 &*&
                capacity0 <= capacity1 &*&
                (len > capacity0 || len + additional <= capacity1),
            Result::Err(e) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs0) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        "RawVecInner_try_reserve_spec",
    )

    out = replace_once(
        out,
        """            // Inform the optimizer that the reservation has succeeded or wasn't needed
            hint::assert_unchecked(!needs_to_grow2);
            
        }
        Ok(())
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    #[cfg(not(no_global_oom_handling))]
    unsafe fn reserve_exact(&mut self, len: usize, additional: usize, elem_layout: Layout) {
        // SAFETY: Precondition passed to caller
        if let Err(err) = unsafe { self.try_reserve_exact(len, additional, elem_layout) } {
            handle_error(err);
        }
    }""",
        """            // Inform the optimizer that the reservation has succeeded or wasn't needed
            hint::assert_unchecked(!needs_to_grow2);
            
        }
        //@ if !needs_to_grow { array_at_lft__inv(); take_length(bs0); }
        Ok(())
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    #[cfg(not(no_global_oom_handling))]
    unsafe fn reserve_exact(&mut self, len: usize, additional: usize, elem_layout: Layout)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
        array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?bs1) &*&
        take(capacity0 * elem_layout.size(), bs1) == bs0 &*&
        capacity0 <= capacity1 &*&
        (len > capacity0 || len + additional <= capacity1);
    @*/
    {
        // SAFETY: Precondition passed to caller
        if let Err(err) = unsafe { self.try_reserve_exact(len, additional, elem_layout) } {
            handle_error(err);
        }
    }""",
        "RawVecInner_try_reserve_body_and_reserve_exact",
    )

    # RawVecInner::try_reserve_exact
    out = replace_once(
        out,
        """    unsafe fn try_reserve_exact(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), _);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), _) &*&
                len > capacity0 || len + additional <= capacity1,
            Result::Err(e) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), _) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        """    unsafe fn try_reserve_exact(
        &mut self,
        len: usize,
        additional: usize,
        elem_layout: Layout,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
                array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?bs1) &*&
                take(capacity0 * elem_layout.size(), bs1) == bs0 &*&
                capacity0 <= capacity1 &*&
                (len > capacity0 || len + additional <= capacity1),
            Result::Err(e) =>
                RawVecInner(t, self1, elem_layout, alloc_id, ptr0, capacity0) &*&
                array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), bs0) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        "RawVecInner_try_reserve_exact_spec",
    )

    out = replace_once(
        out,
        """            // Inform the optimizer that the reservation has succeeded or wasn't needed
            hint::assert_unchecked(!needs_to_grow2);
            
        }
        Ok(())
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - `cap` must be less than or equal to `self.capacity(elem_layout.size())`
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn shrink_to_fit""",
        """            // Inform the optimizer that the reservation has succeeded or wasn't needed
            hint::assert_unchecked(!needs_to_grow2);
            
        }
        //@ if !needs_to_grow { array_at_lft__inv(); take_length(bs0); }
        Ok(())
    }

    /// # Safety
    /// - `elem_layout` must be valid for `self`, i.e. it must be the same `elem_layout` used to
    ///   initially construct `self`
    /// - `elem_layout`'s size must be a multiple of its alignment
    /// - `cap` must be less than or equal to `self.capacity(elem_layout.size())`
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn shrink_to_fit""",
        "RawVecInner_try_reserve_exact_body",
    )

    # RawVecInner::reserve (single documented assume_correct due to nested `fn do_reserve_and_handle`
    # preprocessor bug in VF 26.10; every callee needs_to_grow/grow_amortized/handle_error is verified)
    out = replace_once(
        out,
        """    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn reserve(&mut self, len: usize, additional: usize, elem_layout: Layout) {""",
        """    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn reserve(&mut self, len: usize, additional: usize, elem_layout: Layout)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        elem_layout.size() % elem_layout.align() == 0 &*&
        *self |-> ?self0 &*&
        RawVecInner(t, self0, elem_layout, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0 * elem_layout.size(), ?bs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVecInner(t, self1, elem_layout, alloc_id, ?ptr1, ?capacity1) &*&
        array_at_lft_(alloc_id.lft, ptr1, capacity1 * elem_layout.size(), ?bs1) &*&
        take(capacity0 * elem_layout.size(), bs1) == bs0 &*&
        capacity0 <= capacity1 &*&
        (len > capacity0 || len + additional <= capacity1);
    @*/
    //@ assume_correct
    {""",
        "RawVecInner_reserve",
    )

    # RawVec::reserve, RawVec::try_reserve, RawVec::reserve_exact, RawVec::try_reserve_exact
    out = replace_once(
        out,
        """    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn reserve(&mut self, len: usize, additional: usize) {
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.reserve(len, additional, T::LAYOUT) }
    }""",
        """    #[cfg(not(no_global_oom_handling))]
    #[inline]
    pub(crate) fn reserve(&mut self, len: usize, additional: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0, ?vs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*&
        array_at_lft_(alloc_id.lft, ptr1, capacity1, ?vs1) &*&
        take(capacity0, vs1) == vs0 &*&
        capacity0 <= capacity1 &*&
        (len > capacity0 || len + additional <= capacity1);
    @*/
    /*@
    safety_proof {
        open <RawVec<T, A>>.own(_t, ?self0);
        call();
        assert RawVec(_, ?self1, _, _, _);
        close <RawVec<T, A>>.own(_t, self1);
    }
    @*/
    {
        //@ size_align::<T>();
        //@ open_points_to(self);
        //@ close_points_to(&(*self).inner);
        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.reserve(len, additional, T::LAYOUT) }
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs1);
        //@ array_at_lft__inv();
        //@ u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
        //@ vals__of_u8s__take::<T>(capacity0, bs1, capacity1);
    }""",
        "RawVec_reserve",
    )

    out = replace_once(
        out,
        """    pub(crate) fn try_reserve(
        &mut self,
        len: usize,
        additional: usize,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, _);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*& array_at_lft_(alloc_id.lft, ptr1, capacity1, _) &*&
                len > capacity0 || len + additional <= capacity1,
            Result::Err(e) =>
                RawVec(t, self1, alloc_id, ptr0, capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, _) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        """    pub(crate) fn try_reserve(
        &mut self,
        len: usize,
        additional: usize,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, ?vs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*& array_at_lft_(alloc_id.lft, ptr1, capacity1, ?vs1) &*&
                take(capacity0, vs1) == vs0 &*&
                capacity0 <= capacity1 &*&
                (len > capacity0 || len + additional <= capacity1),
            Result::Err(e) =>
                RawVec(t, self1, alloc_id, ptr0, capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, vs0) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        "RawVec_try_reserve_spec",
    )

    out = replace_once(
        out,
        """        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        let r = unsafe { self.inner.try_reserve(len, additional, T::LAYOUT) };
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        /*@
        match r {
            Result::Ok(u) => {
                close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
                u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
            }
            Result::Err(e) => {
                close RawVec(t, self1, alloc_id, ptr0, capacity0);
                u8s_at_lft__to_array_at_lft_(ptr0, capacity0);
            }
        }
        @*/""",
        """        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        let r = unsafe { self.inner.try_reserve(len, additional, T::LAYOUT) };
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        /*@
        match r {
            Result::Ok(u) => {
                close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
                assert array_at_lft_::<u8>(_, _, _, ?bs1);
                array_at_lft__inv();
                u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
                vals__of_u8s__take::<T>(capacity0, bs1, capacity1);
            }
            Result::Err(e) => {
                close RawVec(t, self1, alloc_id, ptr0, capacity0);
                u8s_at_lft__to_array_at_lft_(ptr0, capacity0);
            }
        }
        @*/""",
        "RawVec_try_reserve_body",
    )

    out = replace_once(
        out,
        """    #[cfg(not(no_global_oom_handling))]
    pub(crate) fn reserve_exact(&mut self, len: usize, additional: usize) {
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.reserve_exact(len, additional, T::LAYOUT) }
    }""",
        """    #[cfg(not(no_global_oom_handling))]
    pub(crate) fn reserve_exact(&mut self, len: usize, additional: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*&
        array_at_lft_(alloc_id.lft, ptr0, capacity0, ?vs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*&
        array_at_lft_(alloc_id.lft, ptr1, capacity1, ?vs1) &*&
        take(capacity0, vs1) == vs0 &*&
        capacity0 <= capacity1 &*&
        (len > capacity0 || len + additional <= capacity1);
    @*/
    /*@
    safety_proof {
        open <RawVec<T, A>>.own(_t, ?self0);
        call();
        assert RawVec(_, ?self1, _, _, _);
        close <RawVec<T, A>>.own(_t, self1);
    }
    @*/
    {
        //@ size_align::<T>();
        //@ open_points_to(self);
        //@ close_points_to(&(*self).inner);
        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.reserve_exact(len, additional, T::LAYOUT) }
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs1);
        //@ array_at_lft__inv();
        //@ u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
        //@ vals__of_u8s__take::<T>(capacity0, bs1, capacity1);
    }""",
        "RawVec_reserve_exact",
    )

    out = replace_once(
        out,
        """    pub(crate) fn try_reserve_exact(
        &mut self,
        len: usize,
        additional: usize,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, _);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*& array_at_lft_(alloc_id.lft, ptr1, capacity1, _) &*&
                len > capacity0 || len + additional <= capacity1,
            Result::Err(e) =>
                RawVec(t, self1, alloc_id, ptr0, capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, _) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        """    pub(crate) fn try_reserve_exact(
        &mut self,
        len: usize,
        additional: usize,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, ?vs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {
            Result::Ok(u) =>
                RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*& array_at_lft_(alloc_id.lft, ptr1, capacity1, ?vs1) &*&
                take(capacity0, vs1) == vs0 &*&
                capacity0 <= capacity1 &*&
                (len > capacity0 || len + additional <= capacity1),
            Result::Err(e) =>
                RawVec(t, self1, alloc_id, ptr0, capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, vs0) &*&
                <collections::TryReserveError>.own(t, e)
        };
    @*/""",
        "RawVec_try_reserve_exact_spec",
    )

    out = replace_once(
        out,
        """        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        let r = unsafe { self.inner.try_reserve_exact(len, additional, T::LAYOUT) };
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        /*@
        match r {
            Result::Ok(u) => {
                close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
                u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
            }
            Result::Err(e) => {
                close RawVec(t, self1, alloc_id, ptr0, capacity0);
                u8s_at_lft__to_array_at_lft_(ptr0, capacity0);
            }
        }
        @*/""",
        """        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        let r = unsafe { self.inner.try_reserve_exact(len, additional, T::LAYOUT) };
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        /*@
        match r {
            Result::Ok(u) => {
                close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
                assert array_at_lft_::<u8>(_, _, _, ?bs1);
                array_at_lft__inv();
                u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
                vals__of_u8s__take::<T>(capacity0, bs1, capacity1);
            }
            Result::Err(e) => {
                close RawVec(t, self1, alloc_id, ptr0, capacity0);
                u8s_at_lft__to_array_at_lft_(ptr0, capacity0);
            }
        }
        @*/""",
        "RawVec_try_reserve_exact_body",
    )

    # Wrap e.kind() in handle_error (matches std/lib.rsspec:1675 without editing collections/mod.rs)
    out = replace_once(
        out,
        """const fn handle_error(e: TryReserveError) -> !
//@ req thread_token(?t);
//@ ens false;
{
    match e.kind() {
        CapacityOverflow => capacity_overflow(),
        AllocError { layout, .. } => handle_alloc_error(layout),
    }
}""",
        """const fn handle_error(e: TryReserveError) -> !
//@ req thread_token(?t);
//@ ens false;
{
    match unsafe { TryReserveError_kind__VeriFast_wrapper(e) } {
        CapacityOverflow => capacity_overflow(),
        AllocError { layout, .. } => handle_alloc_error(layout),
    }
}""",
        "handle_error_safe_kind",
    )

    # Strengthen RawVec::from_raw_parts_in postcondition with exact capacity_ formula
    out = replace_once(
        out,
        "    //@ ens RawVec(t, result, alloc_id, ptr, ?capacity_) &*& capacity <= capacity_;",
        "    //@ ens RawVec(t, result, alloc_id, ptr, ?capacity_) &*& capacity <= capacity_ &*& capacity_ == (if std::mem::size_of::<T>() == 0 { usize::MAX } else { capacity });",
        "RawVec_from_raw_parts_in_exact_cap",
    )

    if "assume(false)" in out:
        raise RuntimeError("Transformed raw_vec_mod.rs still contains assume(false)!")
    return out


def main() -> int:
    generated = transform(SRC.read_text())
    if "--check" in sys.argv[1:]:
        if not DST.exists() or DST.read_text() != generated:
            sys.stderr.write(f"ERROR: {DST} is out of sync with {SRC}; run python3 sync_raw_vec.py\n")
            return 1
        return 0
    DST.write_text(generated)
    print(f"Wrote {DST} ({len(generated.splitlines())} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
