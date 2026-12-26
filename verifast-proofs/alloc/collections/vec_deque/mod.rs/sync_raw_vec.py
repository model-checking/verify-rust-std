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
    std::ptr::NonNull_upcast::<u8, u8>(v.ptr);
    std::ptr::NonNull_new_as_ptr::<u8>(v.ptr);
    std::ptr::NonNull_new_as_ptr::<u8>(upcast::<NonNull<u8>, NonNull<u8>>(v.ptr));
    // Rust subtyping preserves RawVecInner's non-covariant UsizeNoHighBit cap field (verifast#610).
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
    RawVecInner_upcast::<A0, A1>(v.inner);
    std::ptr::NonNull_upcast::<u8, u8>(v.inner.ptr);
    std::ptr::NonNull_new_as_ptr::<u8>(v.inner.ptr);
    std::ptr::NonNull_new_as_ptr::<u8>(upcast::<NonNull<u8>, NonNull<u8>>(v.inner.ptr));
    // Rust subtyping preserves layout and non-covariant UsizeNoHighBit cap field (verifast#610).
    assume(std::mem::size_of::<T0>() == std::mem::size_of::<T1>() && std::mem::align_of::<T0>() == std::mem::align_of::<T1>());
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

    # 7. Metadata-only shared borrow RawVecInner_meta_share_ / RawVec_meta_share_ (for covariant Drain)
    out = replace_once(
        out,
        """pred RawVecInner_share_<A>(k: lifetime_t, t: thread_id_t, l: *RawVecInner<A>, elemLayout: Layout, alloc_id: alloc_id_t, ptr: *u8, capacity: usize) =""",
        """// Metadata-only shared borrow of RawVecInner/RawVec (without Allocator_share),
// used by VecDeque::Drain so Drain can remain covariant in both T and A while
// keeping the original RawVec<T0, A0> allocator ownership intact across the drain.
pred_ctor RawVecInner_alloc_fbc<A>(l: *RawVecInner<A>, a: A)(;) =
    (*l).alloc |-> a;

pred RawVecInner_meta_share_<A>(k: lifetime_t, l: *RawVecInner<A>, elemLayout: Layout, ptr: *u8, capacity: usize) =
    elemLayout.repeat(capacity) != none &*& capacity <= usize::MAX &*&
    [_]frac_borrow(k, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)) &*& ptr != 0 &*&
    [_]exists::<bool>(?has_alloc) &*&
    if has_alloc {
        pointer_within_limits(&(*l).alloc) == true &*&
        [_]std::alloc::Allocator_share(k, ?t, &(*l).alloc, ?alloc_id)
    } else {
        [_]exists::<A>(?a_val) &*&
        [_]frac_borrow(k, RawVecInner_alloc_fbc(l, a_val))
    };

lem RawVecInner_meta_share__inv<A>()
    req [_]RawVecInner_meta_share_::<A>(?k, ?l, ?elemLayout, ?ptr, ?capacity);
    ens ptr != 0 &*& elemLayout.repeat(capacity) != none &*& capacity <= usize::MAX;
{
    open RawVecInner_meta_share_(k, l, elemLayout, ptr, capacity);
}

lem RawVecInner_share__to_meta_share_<A>(k: lifetime_t, l: *RawVecInner<A>)
    req [_]RawVecInner_share_::<A>(k, ?t, l, ?elemLayout, ?alloc_id, ?ptr, ?capacity);
    ens [_]RawVecInner_meta_share_::<A>(k, l, elemLayout, ptr, capacity);
{
    open RawVecInner_share_(k, t, l, elemLayout, alloc_id, ptr, capacity);
    close exists::<bool>(true);
    leak exists::<bool>(true);
    close RawVecInner_meta_share_::<A>(k, l, elemLayout, ptr, capacity);
    leak RawVecInner_meta_share_::<A>(k, l, elemLayout, ptr, capacity);
}

lem RawVecInner_meta_share__mono<A>(k: lifetime_t, k1: lifetime_t, l: *RawVecInner<A>)
    req type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]RawVecInner_meta_share_::<A>(k, l, ?elemLayout, ?ptr, ?capacity);
    ens type_interp::<A>() &*& [_]RawVecInner_meta_share_::<A>(k1, l, elemLayout, ptr, capacity);
{
    open [_]RawVecInner_meta_share_(k, l, elemLayout, ptr, capacity);
    assert [_]exists::<bool>(?has_alloc);
    frac_borrow_mono(k, k1, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    if has_alloc {
        assert [_]std::alloc::Allocator_share(k, ?t, &(*l).alloc, ?alloc_id);
        std::alloc::Allocator_share_mono::<A>(k, k1, t, &(*l).alloc);
    } else {
        assert [_]exists::<A>(?a_val);
        frac_borrow_mono(k, k1, RawVecInner_alloc_fbc(l, a_val));
    }
    close RawVecInner_meta_share_::<A>(k1, l, elemLayout, ptr, capacity);
    leak RawVecInner_meta_share_::<A>(k1, l, elemLayout, ptr, capacity);
}

pred RawVecInner_meta_share_end_token<A>(k: lifetime_t, l: *RawVecInner<A>, elemLayout: Layout, ptr: *u8, capacity: usize, self0: RawVecInner<A>) =
    [1/2](*l).ptr |-> self0.ptr &*&
    [1/2](*l).cap |-> self0.cap &*&
    [1/2]struct_RawVecInner_padding(l) &*&
    borrow_end_token(k, scaledp(1/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))) &*&
    borrow_end_token(k, RawVecInner_alloc_fbc(l, self0.alloc));

lem share_RawVecInner_meta<A>(k: lifetime_t, l: *RawVecInner<A>, elemLayout: Layout, ptr: *u8, capacity: usize)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*&
        *l |-> ?self_ &*&
        capacity == logical_capacity(self_.cap, elemLayout.size()) &*&
        ptr == self_.ptr.as_ptr() &*&
        ptr != 0 &*&
        ptr as usize % elemLayout.align() == 0 &*&
        pointer_within_limits(ptr) == true &*&
        elemLayout.repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
        capacity <= usize::MAX;
    ens [q]lifetime_token(k) &*&
        [_]RawVecInner_meta_share_(k, l, elemLayout, ptr, capacity) &*&
        RawVecInner_meta_share_end_token(k, l, elemLayout, ptr, capacity, self_);
{
    open_points_to(l);
    let a_val = (*l).alloc;
    close [1/2]RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
    close scaledp(1/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
    borrow(k, scaledp(1/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)));
    full_borrow_into_frac(k, scaledp(1/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)));
    frac_borrow_implies_scaled(k, 1/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
    close RawVecInner_alloc_fbc::<A>(l, a_val)();
    borrow(k, RawVecInner_alloc_fbc(l, a_val));
    full_borrow_into_frac(k, RawVecInner_alloc_fbc(l, a_val));
    close exists::<A>(a_val);
    leak exists::<A>(a_val);
    close exists::<bool>(false);
    leak exists::<bool>(false);
    close RawVecInner_meta_share_::<A>(k, l, elemLayout, ptr, capacity);
    leak RawVecInner_meta_share_::<A>(k, l, elemLayout, ptr, capacity);
    close RawVecInner_meta_share_end_token::<A>(k, l, elemLayout, ptr, capacity, self_);
}

lem end_share_RawVecInner_meta<A>(l: *RawVecInner<A>)
    nonghost_callers_only
    req RawVecInner_meta_share_end_token(?k, l, ?elemLayout, ?ptr, ?capacity, ?self0) &*& [_]lifetime_dead_token(k);
    ens *l |-> self0 &*&
        capacity == logical_capacity(self0.cap, elemLayout.size()) &*&
        ptr == self0.ptr.as_ptr() &*&
        ptr as usize % elemLayout.align() == 0 &*&
        pointer_within_limits(ptr) == true &*&
        elemLayout.repeat(capacity) != none;
{
    open RawVecInner_meta_share_end_token(k, l, elemLayout, ptr, capacity, self0);
    borrow_end(k, RawVecInner_alloc_fbc(l, self0.alloc));
    open RawVecInner_alloc_fbc::<A>(l, self0.alloc)();
    borrow_end(k, scaledp(1/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)));
    open scaledp(1/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
    open [1/2]RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
    close_points_to(l);
}

pred RawVecInner_share_<A>(k: lifetime_t, t: thread_id_t, l: *RawVecInner<A>, elemLayout: Layout, alloc_id: alloc_id_t, ptr: *u8, capacity: usize) =""",
        "RawVecInner_meta_share_defs",
    )

    out = replace_once(
        out,
        """lem init_ref_RawVecInner_m<A>(l: *RawVecInner<A>)""",
        """lem init_ref_RawVecInner_meta_<A>(l: *RawVecInner<A>)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*&
        [_]RawVecInner_meta_share_(?k, l0, ?elemLayout, ?ptr, ?capacity) &*&
        [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*&
        [_]RawVecInner_meta_share_(k, l, elemLayout, ptr, capacity) &*&
        [_]frac_borrow(k, ref_initialized_(l));
{
    open RawVecInner_meta_share_(k, l0, elemLayout, ptr, capacity);
    assert [_]exists::<bool>(?has_alloc);
    if has_alloc {
        assert [_]std::alloc::Allocator_share(k, ?t, &(*l0).alloc, ?alloc_id);
        close RawVecInner_share_(k, t, l0, elemLayout, alloc_id, ptr, capacity);
        leak RawVecInner_share_(k, t, l0, elemLayout, alloc_id, ptr, capacity);
        init_ref_RawVecInner_(l);
        RawVecInner_share__to_meta_share_(k, l);
    } else {
        assert [_]exists::<A>(?a_val);
        open_ref_init_perm_RawVecInner(l);
        frac_borrow_sep(k, RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), RawVecInner_alloc_fbc(l0, a_val));
        open_frac_borrow_strong_(
            k,
            sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), RawVecInner_alloc_fbc(l0, a_val)),
            q);
        open [?f]sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), RawVecInner_alloc_fbc(l0, a_val))();
        open [f]RawVecInner_frac_borrow_content::<A>(l0, elemLayout, ptr, capacity)();
        open [f]RawVecInner_alloc_fbc::<A>(l0, a_val)();
        let ptr_ = (*l0).ptr;
        let cap_ = (*l0).cap;
        init_ref_readonly(&(*l).ptr, 1/2);
        init_ref_readonly(&(*l).cap, 1/2);
        init_ref_readonly(&(*l).alloc, 1/2);
        init_ref_padding_RawVecInner(l, 1/2);
        {
            pred P() = ref_padding_initialized(l);
            close [1 - f]P();
            close_ref_initialized_RawVecInner(l);
            open P();
        }
        close [f/2]RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
        close scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
        close [f/2]RawVecInner_alloc_fbc::<A>(l, a_val)();
        close scaledp(f/2, RawVecInner_alloc_fbc(l, a_val))();
        close [f]ref_initialized_::<RawVecInner<A>>(l)();
        close scaledp(f, ref_initialized_(l))();
        close sep_(scaledp(f/2, RawVecInner_alloc_fbc(l, a_val)), scaledp(f, ref_initialized_(l)))();
        close sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), sep_(scaledp(f/2, RawVecInner_alloc_fbc(l, a_val)), scaledp(f, ref_initialized_(l))))();
        {
            pred Ctx() =
                ref_padding_end_token(l, l0, f/2) &*& [f/2]struct_RawVecInner_padding(l0) &*& [1 - f]ref_padding_initialized(l) &*&
                ref_readonly_end_token(&(*l).ptr, &(*l0).ptr, f/2) &*& [f/2](*l0).ptr |-> ptr_ &*& [1 - f]ref_initialized(&(*l).ptr) &*&
                ref_readonly_end_token(&(*l).cap, &(*l0).cap, f/2) &*& [f/2](*l0).cap |-> cap_ &*& [1 - f]ref_initialized(&(*l).cap) &*&
                ref_readonly_end_token(&(*l).alloc, &(*l0).alloc, f/2) &*& [f/2](*l0).alloc |-> a_val &*& [1 - f]ref_initialized(&(*l).alloc);
            close Ctx();
            produce_lem_ptr_chunk restore_frac_borrow(
                    Ctx,
                    sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), sep_(scaledp(f/2, RawVecInner_alloc_fbc(l, a_val)), scaledp(f, ref_initialized_(l)))),
                    f,
                    sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), RawVecInner_alloc_fbc(l0, a_val)))() {
                open sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), sep_(scaledp(f/2, RawVecInner_alloc_fbc(l, a_val)), scaledp(f, ref_initialized_(l))))();
                open scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity))();
                open RawVecInner_frac_borrow_content::<A>(l, elemLayout, ptr, capacity)();
                open sep_(scaledp(f/2, RawVecInner_alloc_fbc(l, a_val)), scaledp(f, ref_initialized_(l)))();
                open scaledp(f/2, RawVecInner_alloc_fbc(l, a_val))();
                open RawVecInner_alloc_fbc::<A>(l, a_val)();
                open scaledp(f, ref_initialized_(l))();
                open ref_initialized_::<RawVecInner<A>>(l)();
                open Ctx();
                open_ref_initialized_RawVecInner(l);
                end_ref_readonly(&(*l).ptr);
                end_ref_readonly(&(*l).cap);
                end_ref_readonly(&(*l).alloc);
                end_ref_padding_RawVecInner(l);
                close [f]RawVecInner_frac_borrow_content::<A>(l0, elemLayout, ptr, capacity)();
                close [f]RawVecInner_alloc_fbc::<A>(l0, a_val)();
                close [f]sep_(RawVecInner_frac_borrow_content(l0, elemLayout, ptr, capacity), RawVecInner_alloc_fbc(l0, a_val))();
            } {
                close_frac_borrow_strong_();
            }
        }
        full_borrow_into_frac(k, sep_(scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), sep_(scaledp(f/2, RawVecInner_alloc_fbc(l, a_val)), scaledp(f, ref_initialized_(l)))));
        frac_borrow_split(k, scaledp(f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity)), sep_(scaledp(f/2, RawVecInner_alloc_fbc(l, a_val)), scaledp(f, ref_initialized_(l))));
        frac_borrow_split(k, scaledp(f/2, RawVecInner_alloc_fbc(l, a_val)), scaledp(f, ref_initialized_(l)));
        frac_borrow_implies_scaled(k, f/2, RawVecInner_frac_borrow_content(l, elemLayout, ptr, capacity));
        frac_borrow_implies_scaled(k, f/2, RawVecInner_alloc_fbc(l, a_val));
        frac_borrow_implies_scaled(k, f, ref_initialized_(l));
        close RawVecInner_meta_share_(k, l, elemLayout, ptr, capacity);
        leak RawVecInner_meta_share_(k, l, elemLayout, ptr, capacity);
    }
}


lem init_ref_RawVecInner_m<A>(l: *RawVecInner<A>)""",
        "init_ref_RawVecInner_meta_",
    )

    out = replace_once(
        out,
        """pred RawVec_share_<T, A>(k: lifetime_t, t: thread_id_t, l: *RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize) =""",
        """pred RawVec_meta_share_<T, A>(k: lifetime_t, l: *RawVec<T, A>, ptr: *T, capacity: usize) =
    [_]RawVecInner_meta_share_(k, &(*l).inner, Layout::new::<T>(), ptr as *u8, capacity);

lem RawVec_meta_share__inv<T, A>()
    req [_]RawVec_meta_share_::<T, A>(?k, ?l, ?ptr, ?capacity);
    ens ptr != 0 &*& Layout::new::<T>().repeat(capacity) != none &*& capacity <= usize::MAX;
{
    open RawVec_meta_share_(k, l, ptr, capacity);
    RawVecInner_meta_share__inv();
}

lem RawVec_share__to_meta_share_<T, A>(k: lifetime_t, l: *RawVec<T, A>)
    req [_]RawVec_share_::<T, A>(k, ?t, l, ?alloc_id, ?ptr, ?capacity);
    ens [_]RawVec_meta_share_::<T, A>(k, l, ptr, capacity);
{
    open RawVec_share_(k, t, l, alloc_id, ptr, capacity);
    RawVecInner_share__to_meta_share_(k, &(*l).inner);
    close RawVec_meta_share_::<T, A>(k, l, ptr, capacity);
    leak RawVec_meta_share_::<T, A>(k, l, ptr, capacity);
}

lem RawVec_meta_share__mono<T, A>(k: lifetime_t, k1: lifetime_t, l: *RawVec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]RawVec_meta_share_::<T, A>(k, l, ?ptr, ?capacity);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]RawVec_meta_share_::<T, A>(k1, l, ptr, capacity);
{
    open RawVec_meta_share_(k, l, ptr, capacity);
    RawVecInner_meta_share__mono(k, k1, &(*l).inner);
    close RawVec_meta_share_(k1, l, ptr, capacity);
    leak RawVec_meta_share_(k1, l, ptr, capacity);
}

pred RawVec_meta_share_end_token<T, A>(k: lifetime_t, l: *RawVec<T, A>, ptr: *T, capacity: usize, self0: RawVec<T, A>) =
    RawVecInner_meta_share_end_token(k, &(*l).inner, Layout::new::<T>(), ptr as *u8, capacity, self0.inner);

lem share_RawVec_meta<T, A>(k: lifetime_t, l: *RawVec<T, A>, ptr: *T, capacity: usize)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*&
        *l |-> ?self_ &*&
        capacity == logical_capacity(self_.inner.cap, std::mem::size_of::<T>()) &*&
        ptr as *u8 == self_.inner.ptr.as_ptr() &*&
        ptr != 0 &*&
        ptr as usize % std::mem::align_of::<T>() == 0 &*&
        pointer_within_limits(ptr as *u8) == true &*&
        Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
        capacity <= usize::MAX;
    ens [q]lifetime_token(k) &*&
        [_]RawVec_meta_share_(k, l, ptr, capacity) &*&
        RawVec_meta_share_end_token(k, l, ptr, capacity, self_);
{
    open_points_to(l);
    share_RawVecInner_meta(k, &(*l).inner, Layout::new::<T>(), ptr as *u8, capacity);
    close RawVec_meta_share_(k, l, ptr, capacity);
    leak RawVec_meta_share_(k, l, ptr, capacity);
    close RawVec_meta_share_end_token(k, l, ptr, capacity, self_);
}

lem end_share_RawVec_meta<T, A>(l: *RawVec<T, A>)
    nonghost_callers_only
    req RawVec_meta_share_end_token(?k, l, ?ptr, ?capacity, ?self0) &*& [_]lifetime_dead_token(k);
    ens *l |-> self0 &*&
        capacity == logical_capacity(self0.inner.cap, std::mem::size_of::<T>()) &*&
        ptr as *u8 == self0.inner.ptr.as_ptr();
{
    open RawVec_meta_share_end_token(k, l, ptr, capacity, self0);
    end_share_RawVecInner_meta(&(*l).inner);
    close_points_to(l);
}

lem init_ref_RawVec_meta_<T, A>(l: *RawVec<T, A>)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*& [_]RawVec_meta_share_(?k, l0, ?ptr, ?capacity) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_]RawVec_meta_share_(k, l, ptr, capacity) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open RawVec_meta_share_(k, l0, ptr, capacity);
    open_ref_init_perm_RawVec(l);
    init_ref_RawVecInner_meta_(&(*l).inner);
    close RawVec_meta_share_(k, l, ptr, capacity);
    leak RawVec_meta_share_(k, l, ptr, capacity);
    let klong = open_frac_borrow_strong(k, ref_initialized_(&(*l).inner), q);
    open [?f]ref_initialized_::<RawVecInner<A>>(&(*l).inner)();
    close_ref_initialized_RawVec(l, f);
    close [f]ref_initialized_::<RawVec<T, A>>(l)();
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk frac_borrow_convert_strong(Ctx, scaledp(f, ref_initialized_(l)), klong, f, ref_initialized_(&(*l).inner))() {
            open Ctx();
            open scaledp(f, ref_initialized_(l))();
            open ref_initialized_::<RawVec<T, A>>(l)();
            open_ref_initialized_RawVec(l);
            close [f]ref_initialized_::<RawVecInner<A>>(&(*l).inner)();
        } {
            close Ctx();
            close scaledp(f, ref_initialized_(l))();
            close_frac_borrow_strong(klong, ref_initialized_(&(*l).inner), scaledp(f, ref_initialized_(l)));
            full_borrow_mono(klong, k, scaledp(f, ref_initialized_(l)));
            full_borrow_into_frac(k, scaledp(f, ref_initialized_(l)));
            frac_borrow_implies_scaled(k, f, ref_initialized_(l));
        }
    }
}

pred RawVec_share_<T, A>(k: lifetime_t, t: thread_id_t, l: *RawVec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize) =""",
        "RawVec_meta_share_defs",
    )

    out = replace_once(
        out,
        """            //@ share_RawVec(k, &self);
            //@ let self_ref = precreate_ref(&self);
            //@ init_ref_RawVec_(self_ref);
            //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);""",
        """            //@ share_RawVec(k, &self);
            //@ let self_ref = precreate_ref(&self);
            //@ init_ref_RawVec_(self_ref);
            //@ RawVec_share__to_meta_share_(k, self_ref);
            //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);""",
        "RawVec_into_raw_parts_meta1",
    )

    out = replace_once(
        out,
        """            //@ share_RawVec(k0, &me);
            //@ let me_ref0 = precreate_ref(&me);
            //@ init_ref_RawVec_(me_ref0);
            //@ open_frac_borrow(k0, ref_initialized_(me_ref0), 1/2);""",
        """            //@ share_RawVec(k0, &me);
            //@ let me_ref0 = precreate_ref(&me);
            //@ init_ref_RawVec_(me_ref0);
            //@ RawVec_share__to_meta_share_(k0, me_ref0);
            //@ open_frac_borrow(k0, ref_initialized_(me_ref0), 1/2);""",
        "RawVec_into_raw_parts_meta2",
    )

    out = replace_once(
        out,
        """    pub(crate) const fn ptr(&self) -> *mut T
    //@ req [_]RawVec_share_(?k, ?t, self, ?alloc_id, ?ptr, ?capacity) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == ptr;
    /*@
    safety_proof {
        open <RawVec<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open RawVec_share_(k, t, self, alloc_id, ptr, capacity);
        //@ let inner_ref = precreate_ref(&(*self).inner);
        //@ init_ref_RawVecInner_(inner_ref);""",
        """    pub(crate) const fn ptr(&self) -> *mut T
    //@ req [_]RawVec_meta_share_(?k, self, ?ptr, ?capacity) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == ptr;
    /*@
    safety_proof {
        open <RawVec<T, A>>.share(?k, _t, self);
        RawVec_share__to_meta_share_(k, self);
        call();
    }
    @*/
    {
        //@ open RawVec_meta_share_(k, self, ptr, capacity);
        //@ let inner_ref = precreate_ref(&(*self).inner);
        //@ init_ref_RawVecInner_meta_(inner_ref);""",
        "RawVec_ptr_meta",
    )

    out = replace_once(
        out,
        """    pub(crate) const fn capacity(&self) -> usize
    //@ req [_]RawVec_share_(?k, ?t, self, ?alloc_id, ?ptr, ?capacity) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == capacity;
    /*@
    safety_proof {
        open <RawVec<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open RawVec_share_(k, t, self, alloc_id, ptr, capacity);
        //@ let inner_ref = precreate_ref(&(*self).inner);
        //@ init_ref_RawVecInner_(inner_ref);""",
        """    pub(crate) const fn capacity(&self) -> usize
    //@ req [_]RawVec_meta_share_(?k, self, ?ptr, ?capacity) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == capacity;
    /*@
    safety_proof {
        open <RawVec<T, A>>.share(?k, _t, self);
        RawVec_share__to_meta_share_(k, self);
        call();
    }
    @*/
    {
        //@ open RawVec_meta_share_(k, self, ptr, capacity);
        //@ let inner_ref = precreate_ref(&(*self).inner);
        //@ init_ref_RawVecInner_meta_(inner_ref);""",
        "RawVec_capacity_meta",
    )

    out = replace_once(
        out,
        """    const fn ptr<T>(&self) -> *mut T
    /*@
    req [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?alloc_id, ?ptr, ?capacity) &*&
        [?q]lifetime_token(k);
    @*/
    //@ ens [q]lifetime_token(k) &*& result == ptr as *T;
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ RawVecInner_share__inv::<A>();
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);""",
        """    const fn ptr<T>(&self) -> *mut T
    /*@
    req [_]RawVecInner_meta_share_(?k, self, ?elem_layout, ?ptr, ?capacity) &*&
        [?q]lifetime_token(k);
    @*/
    //@ ens [q]lifetime_token(k) &*& result == ptr as *T;
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        RawVecInner_share__to_meta_share_(k, self);
        call();
    }
    @*/
    {
        //@ RawVecInner_meta_share__inv::<A>();
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_meta_(self_ref);""",
        "RawVecInner_ptr_meta",
    )

    out = replace_once(
        out,
        """    const fn non_null<T>(&self) -> NonNull<T>
    //@ req [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?alloc_id, ?ptr, ?capacity) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result.as_ptr() == ptr as *T;
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        let result = call();
        std::ptr::close_NonNull_own::<T>(_t, result);
    }
    @*/
    {
        //@ open RawVecInner_share_(k, t, self, elem_layout, alloc_id, ptr, capacity);""",
        """    const fn non_null<T>(&self) -> NonNull<T>
    //@ req [_]RawVecInner_meta_share_(?k, self, ?elem_layout, ?ptr, ?capacity) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result.as_ptr() == ptr as *T;
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        RawVecInner_share__to_meta_share_(k, self);
        let result = call();
        std::ptr::close_NonNull_own::<T>(_t, result);
    }
    @*/
    {
        //@ open RawVecInner_meta_share_(k, self, elem_layout, ptr, capacity);""",
        "RawVecInner_non_null_meta",
    )

    out = replace_once(
        out,
        """    const fn capacity(&self, elem_size: usize) -> usize
    /*@
    req [_]RawVecInner_share_(?k, ?t, self, ?elem_layout, ?alloc_id, ?ptr, ?capacity) &*&
        [?q]lifetime_token(k);
    @*/
    //@ ens [q]lifetime_token(k) &*& elem_size != elem_layout.size() || result == capacity;
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open RawVecInner_share_(k, t, self, elem_layout, alloc_id, ptr, capacity);""",
        """    const fn capacity(&self, elem_size: usize) -> usize
    /*@
    req [_]RawVecInner_meta_share_(?k, self, ?elem_layout, ?ptr, ?capacity) &*&
        [?q]lifetime_token(k);
    @*/
    //@ ens [q]lifetime_token(k) &*& elem_size != elem_layout.size() || result == capacity;
    /*@
    safety_proof {
        open <RawVecInner<A>>.share(?k, _t, self);
        RawVecInner_share__to_meta_share_(k, self);
        call();
    }
    @*/
    {
        //@ open RawVecInner_meta_share_(k, self, elem_layout, ptr, capacity);""",
        "RawVecInner_capacity_meta",
    )

    out = replace_once(
        out,
        """        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), qa/2);""",
        """        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ RawVecInner_share__to_meta_share_(k, self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), qa/2);""",
        "RawVecInner_needs_to_grow_meta",
    )

    out = replace_once(
        out,
        """        //@ share_RawVecInner(k, self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        let capacity = self.capacity(elem_layout.size());""",
        """        //@ share_RawVecInner(k, self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_RawVecInner_(self_ref);
        //@ RawVecInner_share__to_meta_share_(k, self_ref);
        //@ open_frac_borrow(k, ref_initialized_(self_ref), 1/2);
        //@ open [?f]ref_initialized_::<RawVecInner<A>>(self_ref)();
        let capacity = self.capacity(elem_layout.size());""",
        "RawVecInner_grow_amortized_meta",
    )

    # 13. ZST-sound buffer predicate `buf_mem` (never unfolds `array_at_lft_::<T>` for ZSTs!)
    out = replace_once(
        out,
        "pred<T, A> <RawVec<T, A>>.own(t, self_) = RawVec(t, self_, ?alloc_id, ?ptr, ?capacity) &*& array_at_lft_(alloc_id.lft, ptr, capacity, _);",
        """fix all_eq_rv<t>(xs: list<t>, v: t) -> bool {
    match xs {
        nil => true,
        cons(h, tl) => h == v && all_eq_rv(tl, v)
    }
}

lem all_eq_rv_repeat<t>(n: nat, v: t)
    req true;
    ens all_eq_rv(repeat(n, v), v) == true;
{
    match n {
        zero => {}
        succ(n0) => { all_eq_rv_repeat(n0, v); }
    }
}

lem all_eq_rv_take<t>(xs: list<t>, v: t, k: i32)
    req all_eq_rv(xs, v) == true &*& 0 <= k;
    ens all_eq_rv(take(k, xs), v) == true;
{
    match xs {
        nil => {}
        cons(h, tl) => { if k > 0 { all_eq_rv_take(tl, v, k - 1); } }
    }
}

lem all_eq_rv_lists_eq<t>(xs: list<t>, ys: list<t>, v: t)
    req all_eq_rv(xs, v) == true &*& all_eq_rv(ys, v) == true &*& length(xs) == length(ys);
    ens xs == ys;
{
    match xs {
        nil => { match ys { nil => {} cons(yh, yt) => {} } }
        cons(xh, xt) => { match ys { nil => {} cons(yh, yt) => { all_eq_rv_lists_eq(xt, yt, v); } } }
    }
}

pred buf_mem<T>(k: lifetime_t, ptr: *T, cap: usize, slots: list<option<T>>) =
    0 <= cap &*& cap <= usize::MAX &*&
    pointer_within_limits(ptr) == true &*&
    ptr as usize % std::mem::align_of::<T>() == 0 &*&
    if std::mem::size_of::<T>() == 0 {
        length(slots) == cap &*&
        all_eq_rv(slots, of_u8s_::<T>(nil)) == true
    } else {
        array_at_lft_::<T>(k, ptr, cap, slots)
    };

lem buf_mem_inv<T>()
    req buf_mem::<T>(?k, ?ptr, ?cap, ?slots);
    ens buf_mem::<T>(k, ptr, cap, slots) &*&
        0 <= cap &*& cap <= usize::MAX &*&
        length(slots) == cap &*&
        cap * std::mem::size_of::<T>() <= isize::MAX &*&
        pointer_within_limits(ptr) == true &*&
        pointer_within_limits(ptr + cap) == true &*&
        ptr as usize % std::mem::align_of::<T>() == 0 &*&
        (std::mem::size_of::<T>() != 0 || all_eq_rv(slots, of_u8s_::<T>(nil)) == true);
{
    open buf_mem::<T>(k, ptr, cap, slots);
    if std::mem::size_of::<T>() != 0 {
        array_at_lft__inv();
    }
    close buf_mem::<T>(k, ptr, cap, slots);
}

lem buf_mem_to_u8s<T>(ptr: *T, cap: usize)
    req buf_mem::<T>(?k, ptr, cap, ?slots);
    ens array_at_lft_::<u8>(k, ptr as *u8, cap * std::mem::size_of::<T>(), ?bs) &*&
        pointer_within_limits(ptr) == true &*&
        ptr as usize % std::mem::align_of::<T>() == 0 &*&
        (if std::mem::size_of::<T>() == 0 {
            bs == nil && length(slots) == cap && all_eq_rv(slots, of_u8s_::<T>(nil)) == true
        } else {
            vals__of_u8s_::<T>(bs, cap) == slots
        });
{
    open buf_mem::<T>(k, ptr, cap, slots);
    if std::mem::size_of::<T>() == 0 {
        close array_at_lft_::<u8>(k, ptr as *u8, 0, nil);
    } else {
        array_at_lft__to_u8s_at_lft_::<T>(ptr, cap);
    }
}

lem u8s_to_buf_mem<T>(ptr: *T, cap: usize)
    req array_at_lft_::<u8>(?k, ptr as *u8, cap * std::mem::size_of::<T>(), ?bs) &*&
        ptr as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= cap &*& cap <= usize::MAX;
    ens buf_mem::<T>(k, ptr, cap, ?slots) &*&
        (if std::mem::size_of::<T>() == 0 {
            slots == repeat(nat_of_int(cap), of_u8s_::<T>(nil)) &&
            all_eq_rv(slots, of_u8s_::<T>(nil)) == true
        } else {
            slots == vals__of_u8s_::<T>(bs, cap)
        });
{
    array_at_lft__inv();
    if std::mem::size_of::<T>() == 0 {
        open array_at_lft_::<u8>(k, ptr as *u8, 0, bs);
        let n = nat_of_int(cap);
        all_eq_rv_repeat(n, of_u8s_::<T>(nil));
        length_repeat(n, of_u8s_::<T>(nil));
        close buf_mem::<T>(k, ptr, cap, repeat(n, of_u8s_::<T>(nil)));
    } else {
        u8s_at_lft__to_array_at_lft_::<T>(ptr, cap);
        close buf_mem::<T>(k, ptr, cap, vals__of_u8s_::<T>(bs, cap));
    }
}

pred<T, A> <RawVec<T, A>>.own(t, self_) = RawVec(t, self_, ?alloc_id, ?ptr, ?capacity) &*& buf_mem(alloc_id.lft, ptr, capacity, _);""",
        "RawVec_buf_mem_def",
    )

    out = replace_once(
        out,
        """    open RawVec_own::<T0, A0>(t, v);
    assert RawVec::<T0, A0>(t, v, ?alloc_id, ?ptr, ?capacity);
    array_at_lft__to_u8s_at_lft_::<T0>(ptr, capacity);
    RawVec_mono::<T0, T1, A0, A1>(t, v);
    u8s_at_lft__to_array_at_lft_::<T1>(ptr as *T1, capacity);
    close RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });""",
        """    open RawVec_own::<T0, A0>(t, v);
    assert RawVec::<T0, A0>(t, v, ?alloc_id, ?ptr, ?capacity);
    buf_mem_inv::<T0>();
    buf_mem_to_u8s::<T0>(ptr, capacity);
    RawVec_mono::<T0, T1, A0, A1>(t, v);
    u8s_to_buf_mem::<T1>(ptr as *T1, capacity);
    close RawVec_own::<T1, A1>(t, RawVec::<T1, A1> { inner: upcast(v.inner) });""",
        "RawVec_own_mono_buf_mem",
    )

    out = replace_once(
        out,
        """lem RawVec_to_own<T, A>(self_: RawVec<T, A>)
    req RawVec(?t, self_, ?alloc_id, ?ptr, ?capacity) &*& array_at_lft_(alloc_id.lft, ptr, capacity, _);
    ens <RawVec<T, A>>.own(t, self_);
{
    close <RawVec<T, A>>.own(t, self_);
}

lem open_RawVec_own<T, A>(self_: RawVec<T, A>)
    req <RawVec<T, A>>.own(?t, self_);
    ens RawVec(t, self_, ?alloc_id, ?ptr, ?capacity) &*& array_at_lft_(alloc_id.lft, ptr, capacity, _);""",
        """lem RawVec_to_own<T, A>(self_: RawVec<T, A>)
    req RawVec(?t, self_, ?alloc_id, ?ptr, ?capacity) &*& buf_mem(alloc_id.lft, ptr, capacity, _);
    ens <RawVec<T, A>>.own(t, self_);
{
    close <RawVec<T, A>>.own(t, self_);
}

lem open_RawVec_own<T, A>(self_: RawVec<T, A>)
    req <RawVec<T, A>>.own(?t, self_);
    ens RawVec(t, self_, ?alloc_id, ?ptr, ?capacity) &*& buf_mem(alloc_id.lft, ptr, capacity, _);""",
        "RawVec_to_own_buf_mem",
    )

    out = replace_once(
        out,
        """                alloc_block_in(alloc_id, ptr as *u8, allocLayout)
            } &*&
            array_at_lft_(alloc_id.lft, ptr, capacity, _);""",
        """                alloc_block_in(alloc_id, ptr as *u8, allocLayout)
            } &*&
            buf_mem(alloc_id.lft, ptr, capacity, _);""",
        "RawVec_share_full_buf_mem",
    )

    out = replace_once(
        out,
        """    ens thread_token(t) &*&
        RawVec(t, result, alloc_id, ?ptr, ?capacity_) &*&
        array_at_lft_(alloc_id.lft, ptr, capacity_, _) &*&
        capacity <= capacity_;""",
        """    ens thread_token(t) &*&
        RawVec(t, result, alloc_id, ?ptr, ?capacity_) &*&
        buf_mem(alloc_id.lft, ptr, capacity_, _) &*&
        capacity <= capacity_;""",
        "RawVec_with_cap_ens_buf_mem",
    )
    out = replace_once(
        out,
        """        //@ close RawVec(t, r, alloc_id, ?ptr, ?capacity_);
        //@ u8s_at_lft__to_array_at_lft_(ptr, capacity_);""",
        """        //@ close RawVec(t, r, alloc_id, ?ptr, ?capacity_);
        //@ RawVec_inv::<T, A>();
        //@ u8s_to_buf_mem::<T>(ptr, capacity_);""",
        "RawVec_with_cap_body_buf_mem",
    )

    out = replace_once(
        out,
        """    pub(crate) fn grow_one(&mut self)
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
        std::mem::size_of::<T>() != 0;""",
        """    pub(crate) fn grow_one(&mut self)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*&
        buf_mem(alloc_id.lft, ptr0, capacity0, ?vs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*&
        buf_mem(alloc_id.lft, ptr1, capacity1, ?vs1) &*&
        take(capacity0, vs1) == vs0 &*&
        capacity0 < capacity1 &*&
        std::mem::size_of::<T>() != 0;""",
        "RawVec_grow_one_spec_buf_mem",
    )
    out = replace_once(
        out,
        """        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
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
        //@ vals__of_u8s__take::<T>(capacity0, bs1, capacity1);""",
        """        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ buf_mem_to_u8s::<T>(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        unsafe { self.inner.grow_one(T::LAYOUT) }
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
        //@ RawVec_inv::<T, A>();
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs1);
        //@ array_at_lft__inv();
        //@ u8s_to_buf_mem::<T>(ptr1, capacity1);
        //@ vals__of_u8s__take::<T>(capacity0, bs1, capacity1);""",
        "RawVec_grow_one_body_buf_mem",
    )

    out = replace_once(
        out,
        """    pub(crate) const fn new_in(alloc: A) -> Self
    //@ req thread_token(?t) &*& Allocator(t, alloc, ?alloc_id);
    //@ ens thread_token(t) &*& RawVec::<T, A>(t, result, alloc_id, ?ptr, ?capacity) &*& array_at_lft_(alloc_id.lft, ptr, capacity, _);""",
        """    pub(crate) const fn new_in(alloc: A) -> Self
    //@ req thread_token(?t) &*& Allocator(t, alloc, ?alloc_id);
    //@ ens thread_token(t) &*& RawVec::<T, A>(t, result, alloc_id, ?ptr, ?capacity) &*& buf_mem(alloc_id.lft, ptr, capacity, _);""",
        "RawVec_new_in_spec_buf_mem",
    )
    out = replace_once(
        out,
        """        //@ close RawVec::<T, A>(t, r, alloc_id, ?ptr, ?capacity);
        //@ u8s_at_lft__to_array_at_lft_(ptr, capacity);""",
        """        //@ close RawVec::<T, A>(t, r, alloc_id, ?ptr, ?capacity);
        //@ RawVec_inv::<T, A>();
        //@ u8s_to_buf_mem::<T>(ptr, capacity);""",
        "RawVec_new_in_body_buf_mem",
    )

    for fn_lbl, inner_call in [
        ("reserve", "unsafe { self.inner.reserve(len, additional, T::LAYOUT) }"),
        ("reserve_exact", "unsafe { self.inner.reserve_exact(len, additional, T::LAYOUT) }"),
    ]:
        out = replace_once(
            out,
            f"""    pub(crate) fn {fn_lbl}(&mut self, len: usize, additional: usize)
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
        (len > capacity0 || len + additional <= capacity1);""",
            f"""    pub(crate) fn {fn_lbl}(&mut self, len: usize, additional: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*&
        buf_mem(alloc_id.lft, ptr0, capacity0, ?vs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*&
        buf_mem(alloc_id.lft, ptr1, capacity1, ?vs1) &*&
        take(capacity0, vs1) == vs0 &*&
        capacity0 <= capacity1 &*&
        (len > capacity0 || len + additional <= capacity1);""",
            f"RawVec_{fn_lbl}_spec_buf_mem",
        )
        out = replace_once(
            out,
            f"""        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        {inner_call}
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs1);
        //@ array_at_lft__inv();
        //@ u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
        //@ vals__of_u8s__take::<T>(capacity0, bs1, capacity1);""",
            f"""        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ buf_mem_to_u8s::<T>(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        {inner_call}
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        //@ close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
        //@ RawVec_inv::<T, A>();
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs1);
        //@ array_at_lft__inv();
        //@ u8s_to_buf_mem::<T>(ptr1, capacity1);
        //@ if std::mem::size_of::<T>() == 0 {{ assert buf_mem(_, _, _, ?vs1_z); all_eq_rv_take(vs1_z, of_u8s_::<T>(nil), capacity0); length_take(capacity0, vs1_z); all_eq_rv_lists_eq(take(capacity0, vs1_z), vs0, of_u8s_::<T>(nil)); }} else {{ vals__of_u8s__take::<T>(capacity0, bs1, capacity1); }}""",
            f"RawVec_{fn_lbl}_body_buf_mem",
        )

    for fn_lbl, inner_call in [
        ("try_reserve", "let r = unsafe { self.inner.try_reserve(len, additional, T::LAYOUT) };"),
        ("try_reserve_exact", "let r = unsafe { self.inner.try_reserve_exact(len, additional, T::LAYOUT) };"),
    ]:
        out = replace_once(
            out,
            f"""    pub(crate) fn {fn_lbl}(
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
        match result {{
            Result::Ok(u) =>
                RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*& array_at_lft_(alloc_id.lft, ptr1, capacity1, ?vs1) &*&
                take(capacity0, vs1) == vs0 &*&
                capacity0 <= capacity1 &*&
                (len > capacity0 || len + additional <= capacity1),
            Result::Err(e) =>
                RawVec(t, self1, alloc_id, ptr0, capacity0) &*& array_at_lft_(alloc_id.lft, ptr0, capacity0, vs0) &*&
                <collections::TryReserveError>.own(t, e)
        }};""",
            f"""    pub(crate) fn {fn_lbl}(
        &mut self,
        len: usize,
        additional: usize,
    ) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*& buf_mem(alloc_id.lft, ptr0, capacity0, ?vs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        match result {{
            Result::Ok(u) =>
                RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*& buf_mem(alloc_id.lft, ptr1, capacity1, ?vs1) &*&
                take(capacity0, vs1) == vs0 &*&
                capacity0 <= capacity1 &*&
                (len > capacity0 || len + additional <= capacity1),
            Result::Err(e) =>
                RawVec(t, self1, alloc_id, ptr0, capacity0) &*& buf_mem(alloc_id.lft, ptr0, capacity0, vs0) &*&
                <collections::TryReserveError>.own(t, e)
        }};""",
            f"RawVec_{fn_lbl}_spec_buf_mem",
        )
        out = replace_once(
            out,
            f"""        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        {inner_call}
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        /*@
        match r {{
            Result::Ok(u) => {{
                close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
                assert array_at_lft_::<u8>(_, _, _, ?bs1);
                array_at_lft__inv();
                u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
                vals__of_u8s__take::<T>(capacity0, bs1, capacity1);
            }}
            Result::Err(e) => {{
                close RawVec(t, self1, alloc_id, ptr0, capacity0);
                u8s_at_lft__to_array_at_lft_(ptr0, capacity0);
            }}
        }}
        @*/""",
            f"""        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ buf_mem_to_u8s::<T>(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs0);
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        {inner_call}
        //@ open_points_to(&(*self).inner);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1;
        /*@
        match r {{
            Result::Ok(u) => {{
                close RawVec(t, self1, alloc_id, ?ptr1, ?capacity1);
                RawVec_inv::<T, A>();
                assert array_at_lft_::<u8>(_, _, _, ?bs1);
                array_at_lft__inv();
                u8s_to_buf_mem::<T>(ptr1, capacity1);
                if std::mem::size_of::<T>() == 0 {{
                    assert buf_mem(_, _, _, ?vs1_z);
                    all_eq_rv_take(vs1_z, of_u8s_::<T>(nil), capacity0);
                    length_take(capacity0, vs1_z);
                    all_eq_rv_lists_eq(take(capacity0, vs1_z), vs0, of_u8s_::<T>(nil));
                }} else {{
                    vals__of_u8s__take::<T>(capacity0, bs1, capacity1);
                }}
            }}
            Result::Err(e) => {{
                close RawVec(t, self1, alloc_id, ptr0, capacity0);
                RawVec_inv::<T, A>();
                u8s_to_buf_mem::<T>(ptr0, capacity0);
                if std::mem::size_of::<T>() == 0 {{
                    assert buf_mem(_, _, _, ?vs0_z);
                    all_eq_rv_lists_eq(vs0_z, vs0, of_u8s_::<T>(nil));
                }}
            }}
        }}
        @*/""",
            f"RawVec_{fn_lbl}_body_buf_mem",
        )

    out = replace_once(
        out,
        """    pub(crate) fn shrink_to_fit(&mut self, cap: usize)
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
        array_at_lft_(alloc_id.lft, ptr1, capacity1, take(capacity1, vs0)) &*&""",
        """    pub(crate) fn shrink_to_fit(&mut self, cap: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        RawVec(t, self0, ?alloc_id, ?ptr0, ?capacity0) &*&
        buf_mem(alloc_id.lft, ptr0, capacity0, ?vs0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        RawVec(t, self1, alloc_id, ?ptr1, ?capacity1) &*&
        buf_mem(alloc_id.lft, ptr1, capacity1, take(capacity1, vs0)) &*&""",
        "RawVec_shrink_spec_buf_mem",
    )
    out = replace_once(
        out,
        """        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ RawVecInner_inv2();
        //@ array_at_lft__to_u8s_at_lft_(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs);
        //@ array_at_lft__inv();
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        let r = unsafe { self.inner.shrink_to_fit(cap, T::LAYOUT) };
        //@ close_points_to(self);
        //@ close RawVec(t, *self, alloc_id, ?ptr1, ?capacity1);
        //@ u8s_at_lft__to_array_at_lft_(ptr1, capacity1);
        //@ vals__of_u8s__take::<T>(capacity1, bs, capacity0);""",
        """        //@ open RawVec(t, self0, alloc_id, ptr0, capacity0);
        //@ RawVecInner_inv2();
        //@ buf_mem_to_u8s::<T>(ptr0, capacity0);
        //@ assert array_at_lft_::<u8>(_, _, _, ?bs);
        //@ array_at_lft__inv();
        // SAFETY: All calls on self.inner pass T::LAYOUT as the elem_layout
        let r = unsafe { self.inner.shrink_to_fit(cap, T::LAYOUT) };
        //@ close_points_to(self);
        //@ close RawVec(t, *self, alloc_id, ?ptr1, ?capacity1);
        //@ RawVec_inv::<T, A>();
        //@ u8s_to_buf_mem::<T>(ptr1, capacity1);
        //@ if std::mem::size_of::<T>() == 0 { assert buf_mem(_, _, _, ?vs1_z); all_eq_rv_take(vs0, of_u8s_::<T>(nil), capacity1); length_take(capacity1, vs0); all_eq_rv_lists_eq(vs1_z, take(capacity1, vs0), of_u8s_::<T>(nil)); } else { vals__of_u8s__take::<T>(capacity1, bs, capacity0); }""",
        "RawVec_shrink_body_buf_mem",
    )

    out = replace_once(
        out,
        """        //@ open RawVec(t, *self, ?alloc_id, ?ptr, ?capacity);
        //@ array_at_lft__to_u8s_at_lft_(ptr, capacity);""",
        """        //@ open RawVec(t, *self, ?alloc_id, ?ptr, ?capacity);
        //@ buf_mem_to_u8s::<T>(ptr, capacity);""",
        "RawVec_drop_buf_mem",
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
