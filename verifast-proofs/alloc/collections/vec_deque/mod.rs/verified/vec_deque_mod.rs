//! A double-ended queue (deque) implemented with a growable ring buffer.
//!
//! This queue has *O*(1) amortized inserts and removals from both ends of the
//! container. It also has *O*(1) indexing like a vector. The contained elements
//! are not required to be copyable, and the queue will be sendable if the
//! contained type is sendable.

#![stable(feature = "rust1", since = "1.0.0")]

#[cfg(not(no_global_oom_handling))]
use core::clone::TrivialClone;
use core::cmp::{self, Ordering};
use core::hash::{Hash, Hasher};
use core::iter::{ByRefSized, repeat_n, repeat_with};
// This is used in a bunch of intra-doc links.
// FIXME: For some reason, `#[cfg(doc)]` wasn't sufficient, resulting in
// failures in linkchecker even though rustdoc built the docs just fine.
#[allow(unused_imports)]
use core::mem;
use core::mem::{ManuallyDrop, SizedTypeProperties};
use core::ops::{Index, IndexMut, Range, RangeBounds};
use core::{fmt, ptr, slice};

use crate::alloc::{Allocator, AllocatorNightly, Global};
use crate::collections::{TryReserveError, TryReserveErrorKind};
use crate::raw_vec::RawVec;
use crate::vec::Vec;

//@ use std::alloc::{Layout, alloc_id_t, Allocator};
//@ use std::option::Option;
//@ use std::ops::Range;
//@ use collections::vec_deque::VecDeque;
//@ use collections::vec_deque::index::WrappedIndex;
//@ use collections::{TryReserveError, TryReserveErrorKind};

#[macro_use]
mod macros;

#[stable(feature = "drain", since = "1.6.0")]
pub use self::drain::Drain;

mod drain;

#[unstable(feature = "vec_deque_extract_if", issue = "147750")]
pub use self::extract_if::ExtractIf;

mod extract_if;

#[stable(feature = "rust1", since = "1.0.0")]
pub use self::iter_mut::IterMut;

mod iter_mut;

#[stable(feature = "rust1", since = "1.0.0")]
pub use self::into_iter::IntoIter;

mod into_iter;

#[stable(feature = "rust1", since = "1.0.0")]
pub use self::iter::Iter;

mod iter;

use self::spec_extend::{SpecExtend, SpecExtendFront};

mod spec_extend;

use self::spec_from_iter::SpecFromIter;

mod spec_from_iter;

#[cfg(not(no_global_oom_handling))]
#[unstable(feature = "deque_extend_front", issue = "146975")]
pub use self::splice::Splice;

#[cfg(not(no_global_oom_handling))]
mod splice;

#[cfg(test)]
mod tests;

#[cfg(kani)]
use core::kani;

/// A double-ended queue implemented with a growable ring buffer.
///
/// The "default" usage of this type as a queue is to use [`push_back`] to add to
/// the queue, and [`pop_front`] to remove from the queue. [`extend`] and [`append`]
/// push onto the back in this manner, and iterating over `VecDeque` goes front
/// to back.
///
/// A `VecDeque` with a known list of items can be initialized from an array:
///
/// ```
/// use std::collections::VecDeque;
///
/// let deq = VecDeque::from([-1, 0, 1]);
/// ```
///
/// Since `VecDeque` is a ring buffer, its elements are not necessarily contiguous
/// in memory. If you want to access the elements as a single slice, such as for
/// efficient sorting, you can use [`make_contiguous`]. It rotates the `VecDeque`
/// so that its elements do not wrap, and returns a mutable slice to the
/// now-contiguous element sequence.
///
/// [`push_back`]: VecDeque::push_back
/// [`pop_front`]: VecDeque::pop_front
/// [`extend`]: VecDeque::extend
/// [`append`]: VecDeque::append
/// [`make_contiguous`]: VecDeque::make_contiguous
#[cfg_attr(not(test), rustc_diagnostic_item = "VecDeque")]
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_insignificant_dtor]
pub struct VecDeque<
    T,
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")] A: Allocator = Global,
> {
    // `self[0]`, if it exists, is `buf[head]`.
    // `head < buf.capacity()`, unless `buf.capacity() == 0` when `head == 0`.
    head: WrappedIndex,
    // the number of initialized elements, starting from the one at `head` and potentially wrapping around.
    // if `len == 0`, the exact value of `head` is unimportant.
    // if `T` is zero-Sized, then `self.len <= usize::MAX`, otherwise `self.len <= isize::MAX as usize`.
    len: usize,
    buf: RawVec<T, A>,
}

/*@

// ---- Pure list & ring-buffer helper lemmas ----

lem take_drop_append<t>(xs: list<t>, ys: list<t>, a: i32, b: i32)
    req 0 <= a &*& a <= length(xs) &*& 0 <= b &*& a + b <= length(xs);
    ens take(b, drop(a, append(xs, ys))) == take(b, drop(a, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if a == 0 {
                if b > 0 {
                    take_drop_append(t, ys, 0, b - 1);
                }
            } else {
                take_drop_append(t, ys, a - 1, b);
            }
        }
    }
}

lem drop_append_ge<t>(xs: list<t>, ys: list<t>, n: i32)
    req length(xs) <= n;
    ens drop(n, append(xs, ys)) == drop(n - length(xs), ys);
{
    match xs {
        nil => {}
        cons(h, t) => {
            drop_append_ge(t, ys, n - 1);
        }
    }
}

lem drop_append_le<t>(xs: list<t>, ys: list<t>, n: i32)
    req 0 <= n &*& n <= length(xs);
    ens drop(n, append(xs, ys)) == append(drop(n, xs), ys);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if n > 0 {
                drop_append_le(t, ys, n - 1);
            }
        }
    }
}

lem take_append_le<t>(xs: list<t>, ys: list<t>, n: i32)
    req 0 <= n &*& n <= length(xs);
    ens take(n, append(xs, ys)) == take(n, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if n > 0 {
                take_append_le(t, ys, n - 1);
            }
        }
    }
}

lem take_take_min<t>(xs: list<t>, a: i32, b: i32)
    req 0 <= a &*& a <= b;
    ens take(a, take(b, xs)) == take(a, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if a > 0 {
                take_take_min(t, a - 1, b - 1);
            }
        }
    }
}

lem drop_drop_add<t>(xs: list<t>, a: i32, b: i32)
    req 0 <= a &*& 0 <= b;
    ens drop(b, drop(a, xs)) == drop(a + b, xs);
{
    match xs {
        nil => {}
        cons(h, t) => {
            if a > 0 {
                drop_drop_add(t, a - 1, b);
            }
        }
    }
}

lem take_drop_commute<t>(xs: list<t>, a: i32, b: i32)
    req 0 <= a &*& 0 <= b;
    ens take(b, drop(a, xs)) == drop(a, take(a + b, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if a > 0 {
                take_drop_commute(t, a - 1, b);
            }
        }
    }
}

lem take_append_split<t>(xs: list<t>, ys: list<t>, n: i32)
    req length(xs) <= n;
    ens take(n, append(xs, ys)) == append(xs, take(n - length(xs), ys));
{
    match xs {
        nil => {}
        cons(h, t) => {
            take_append_split(t, ys, n - 1);
        }
    }
}

lem map_take<a, b>(f: fix(a, b), n: i32, xs: list<a>)
    req 0 <= n;
    ens map(f, take(n, xs)) == take(n, map(f, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if n > 0 {
                map_take(f, n - 1, t);
            }
        }
    }
}

lem map_drop<a, b>(f: fix(a, b), n: i32, xs: list<a>)
    req 0 <= n;
    ens map(f, drop(n, xs)) == drop(n, map(f, xs));
{
    match xs {
        nil => {}
        cons(h, t) => {
            if n > 0 {
                map_drop(f, n - 1, t);
            }
        }
    }
}

lem map_append_eq<a, b>(f: fix(a, b), xs: list<a>, ys: list<a>)
    req true;
    ens map(f, append(xs, ys)) == append(map(f, xs), map(f, ys));
{
    match xs {
        nil => {}
        cons(h, t) => {
            map_append_eq(f, t, ys);
        }
    }
}

lem foreach_send<T>(t0: thread_id_t, t1: thread_id_t, elems: list<T>)
    req foreach(elems, own::<T>(t0)) &*& type_interp::<T>() &*& is_Send(typeid(T)) == true;
    ens foreach(elems, own::<T>(t1)) &*& type_interp::<T>();
{
    open foreach(elems, own::<T>(t0));
    match elems {
        nil => {}
        cons(h, tl) => {
            open own::<T>(t0)(h);
            Send::send::<T>(t0, t1, h);
            close own::<T>(t1)(h);
            foreach_send(t0, t1, tl);
        }
    }
    close foreach(elems, own::<T>(t1));
}

fix map_upcast<T0, T1>(xs: list<T0>) -> list<T1> {
    match xs {
        nil => nil,
        cons(h, tl) => cons(upcast::<T0, T1>(h), map_upcast::<T0, T1>(tl))
    }
}

lem foreach_own_mono<T0, T1>(t: thread_id_t, elems: list<T0>)
    req foreach(elems, own::<T0>(t)) &*& type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true;
    ens foreach(map_upcast::<T0, T1>(elems), own::<T1>(t)) &*& type_interp::<T0>() &*& type_interp::<T1>();
{
    open foreach(elems, own::<T0>(t));
    match elems {
        nil => {
            close foreach(nil, own::<T1>(t));
        }
        cons(h, tl) => {
            open own::<T0>(t)(h);
            own_mono::<T0, T1>(t, h);
            close own::<T1>(t)(upcast::<T0, T1>(h));
            foreach_own_mono::<T0, T1>(t, tl);
            close foreach(cons(upcast::<T0, T1>(h), map_upcast::<T0, T1>(tl)), own::<T1>(t));
        }
    }
}

// ---- Ring-buffer core predicates ----

pred VecDeque_<T, A>(t: thread_id_t, self: VecDeque<T, A>, alloc_id: alloc_id_t, ptr: *T, cap: usize, head: usize, len: usize) =
    raw_vec::RawVec(t, self.buf, alloc_id, ptr, cap) &*&
    head == self.head.0 &*&
    len == self.len &*&
    0 <= head &*& 0 <= len &*& len <= cap &*&
    if cap == 0 { head == 0 } else { head < cap };

lem VecDeque_inv2<T, A>()
    req VecDeque_::<T, A>(?t, ?self_, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    ens VecDeque_::<T, A>(t, self_, alloc_id, ptr, cap, head, len) &*&
        lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
        ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= std::mem::size_of::<T>() &*& 1 <= std::mem::align_of::<T>() &*&
        self_.head.0 == head &*& self_.len == len &*&
        0 <= head &*& 0 <= len &*& len <= cap &*& cap <= usize::MAX &*&
        (if cap == 0 { head == 0 } else { head < cap }) &*&
        len <= std::mem::MAX_SLICE_LEN::<T>() &*&
        if std::mem::size_of::<T>() == 0 {
            cap == usize::MAX
        } else {
            cap <= isize::MAX &*& cap * std::mem::size_of::<T>() <= isize::MAX &*&
            len <= isize::MAX / std::mem::size_of::<T>()
        };
{
    size_align::<T>();
    std::alloc::Layout_inv(Layout::new::<T>());
    open VecDeque_(t, self_, alloc_id, ptr, cap, head, len);
    raw_vec::RawVec_inv2();
    if std::mem::size_of::<T>() != 0 {
        assert Layout::new::<T>().repeat(cap) == some(pair(?allocLayout, ?stride));
        std::alloc::Layout_repeat_some(Layout::new::<T>(), cap);
        std::alloc::Layout_inv(Layout::new::<T>());
        std::alloc::Layout_inv(allocLayout);
        div_rem_nonneg(isize::MAX, std::mem::size_of::<T>());
        mul_mono_l(std::mem::size_of::<T>(), stride, cap);
        mul_mono_l(1, std::mem::size_of::<T>(), cap);
        div_rem_nonneg(isize::MAX, allocLayout.align());
        if len > isize::MAX / std::mem::size_of::<T>() {
            mul_mono_l(isize::MAX / std::mem::size_of::<T>() + 1, len, std::mem::size_of::<T>());
            mul_mono_l(len, cap, std::mem::size_of::<T>());
            assert false;
        }
    }
    close VecDeque_(t, self_, alloc_id, ptr, cap, head, len);
    std::mem::MAX_SLICE_LEN_def::<T>();
}

lem VecDeque_send_<T, A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Send(typeid(A)) == true &*& VecDeque_::<T, A>(?t0, ?v, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    ens type_interp::<A>() &*& VecDeque_::<T, A>(t1, v, alloc_id, ptr, cap, head, len);
{
    open VecDeque_(t0, v, alloc_id, ptr, cap, head, len);
    raw_vec::RawVec_send_(t1);
    close VecDeque_(t1, v, alloc_id, ptr, cap, head, len);
}

fix ring_slots_valid<T>(slots: list<option<T>>, cap: usize, head: usize, len: usize, elems: list<T>) -> bool {
    length(slots) == cap &&
    length(elems) == len &&
    if head <= cap - len {
        take(len, drop(head, slots)) == map(some, elems)
    } else {
        take(cap - head, drop(head, slots)) == map(some, take(cap - head, elems)) &&
        take(len - (cap - head), slots) == map(some, drop(cap - head, elems))
    }
}

pred ring_buf<T>(k: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize, elems: list<T>) =
    raw_vec::buf_mem(k, ptr, cap, ?slots) &*&
    foreach(elems, own::<T>(t)) &*&
    ring_slots_valid(slots, cap, head, len, elems) == true;

pred<T, A> <collections::vec_deque::VecDeque<T, A>>.own(t, v) =
    VecDeque_(t, v, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*&
    ring_buf(alloc_id.lft, t, ptr, cap, head, len, ?elems);

lem collections::vec_deque::VecDeque_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(VecDeque<T, A>)) == true &*& collections::vec_deque::VecDeque_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& collections::vec_deque::VecDeque_own::<T, A>(t1, v);
{
    open collections::vec_deque::VecDeque_own::<T, A>(t0, v);
    open ring_buf(?k, t0, ?ptr, ?cap, ?head, ?len, ?elems);
    VecDeque_send_::<T, A>(t1);
    foreach_send::<T>(t0, t1, elems);
    close ring_buf(k, t1, ptr, cap, head, len, elems);
    close collections::vec_deque::VecDeque_own::<T, A>(t1, v);
}

lem collections::vec_deque::VecDeque_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        collections::vec_deque::VecDeque_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        collections::vec_deque::VecDeque_own::<T1, A1>(t, collections::vec_deque::VecDeque::<T1, A1> { head: upcast(v.head), len: upcast(v.len), buf: upcast(v.buf) });
{
    open collections::vec_deque::VecDeque_own::<T0, A0>(t, v);
    open VecDeque_::<T0, A0>(t, v, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    open ring_buf::<T0>(alloc_id.lft, t, ptr, cap, head, len, ?elems);
    assert raw_vec::buf_mem::<T0>(alloc_id.lft, ptr, cap, ?slots0);
    raw_vec::buf_mem_inv::<T0>();
    raw_vec::buf_mem_to_u8s::<T0>(ptr, cap);
    assert array_at_lft_::<u8>(alloc_id.lft, ptr as *u8, cap * std::mem::size_of::<T0>(), ?bs);
    raw_vec::RawVec_mono::<T0, T1, A0, A1>(t, v.buf);
    raw_vec::u8s_to_buf_mem::<T1>(ptr as *T1, cap);
    assert raw_vec::buf_mem::<T1>(alloc_id.lft, ptr as *T1, cap, ?slots1);
    foreach_own_mono::<T0, T1>(t, elems);
    // Rust subtyping preserves WrappedIndex, usize, RawVec fieldwise upcast, and bitwise representation of initialized elements (verifast#610).
    assume(upcast::<WrappedIndex, WrappedIndex>(v.head) == v.head);
    assume(upcast::<usize, usize>(v.len) == v.len);
    assume(upcast::<raw_vec::RawVec<T0, A0>, raw_vec::RawVec<T1, A1>>(v.buf) == raw_vec::RawVec::<T1, A1> { inner: upcast(v.buf.inner) });
    assume(ring_slots_valid::<T1>(slots1, cap, head, len, map_upcast::<T0, T1>(elems)) == true);
    let v1 = collections::vec_deque::VecDeque::<T1, A1> { head: upcast(v.head), len: upcast(v.len), buf: upcast(v.buf) };
    close VecDeque_::<T1, A1>(t, v1, alloc_id, ptr as *T1, cap, head, len);
    close ring_buf::<T1>(alloc_id.lft, t, ptr as *T1, cap, head, len, map_upcast::<T0, T1>(elems));
    close collections::vec_deque::VecDeque_own::<T1, A1>(t, v1);
}

// ---- Ring-buffer split/join between unified slots and 1-or-2 contiguous initialized segments ----

lem zst_all_eq_rv_drop<t>(xs: list<t>, v: t, k: i32)
    req raw_vec::all_eq_rv(xs, v) == true &*& 0 <= k;
    ens raw_vec::all_eq_rv(drop(k, xs), v) == true;
{
    match xs {
        nil => {}
        cons(h, tl) => { if k > 0 { zst_all_eq_rv_drop(tl, v, k - 1); } }
    }
}

lem zst_all_eq_rv_append<t>(xs: list<t>, ys: list<t>, v: t)
    req raw_vec::all_eq_rv(xs, v) == true &*& raw_vec::all_eq_rv(ys, v) == true;
    ens raw_vec::all_eq_rv(append(xs, ys), v) == true;
{
    match xs {
        nil => {}
        cons(h, tl) => { zst_all_eq_rv_append(tl, ys, v); }
    }
}

lem zst_all_eq_rv_nth<t>(xs: list<t>, v: t, idx: i32)
    req raw_vec::all_eq_rv(xs, v) == true &*& 0 <= idx &*& idx < length(xs);
    ens nth(idx, xs) == v;
{
    match xs {
        nil => {}
        cons(h, tl) => { if idx > 0 { zst_all_eq_rv_nth(tl, v, idx - 1); } }
    }
}

lem zst_map_some_all_eq_to_array_at_lft<T>(k: lifetime_t, p: *T, elems: list<T>)
    req std::mem::size_of::<T>() == 0 &*& p as usize % std::mem::align_of::<T>() == 0 &*&
        pointer_within_limits(p) == true &*&
        raw_vec::all_eq_rv(map(some, elems), of_u8s_::<T>(nil)) == true;
    ens array_at_lft::<T>(k, p, length(elems), elems);
{
    match elems {
        nil => {
            close array_at_lft::<T>(k, p, 0, nil);
        }
        cons(h, tl) => {
            close array_at_lft_::<u8>(k, p as *u8, 0, nil);
            from_u8s__at_lft::<T>(p);
            close points_to_at_lft::<T>(k, p, h);
            zst_map_some_all_eq_to_array_at_lft::<T>(k, p + 1, tl);
            close array_at_lft::<T>(k, p, length(elems), elems);
        }
    }
}

lem zst_array_at_lft_to_all_eq_rv<T>(k: lifetime_t, p: *T, elems: list<T>)
    req std::mem::size_of::<T>() == 0 &*&
        array_at_lft::<T>(k, p, length(elems), elems);
    ens pointer_within_limits(p) == true &*&
        raw_vec::all_eq_rv(map(some, elems), of_u8s_::<T>(nil)) == true;
{
    match elems {
        nil => {
            open array_at_lft::<T>(k, p, 0, nil);
        }
        cons(h, tl) => {
            open array_at_lft::<T>(k, p, length(elems), elems);
            open points_to_at_lft::<T>(k, p, h);
            to_u8s__at_lft::<T>(p);
            assert array_at_lft_::<u8>(k, p as *u8, 0, ?bs);
            open array_at_lft_::<u8>(k, p as *u8, 0, bs);
            zst_array_at_lft_to_all_eq_rv::<T>(k, p + 1, tl);
        }
    }
}

lem zst_array_at_lft__consume<T>(k: lifetime_t, p: *T, n: usize)
    req std::mem::size_of::<T>() == 0 &*& array_at_lft_::<T>(k, p, n, _);
    ens pointer_within_limits(p) == true;
{
    array_at_lft__inv();
    array_at_lft__to_u8s_at_lft_::<T>(p, n);
    open array_at_lft_::<u8>(k, p as *u8, 0, _);
}

lem zst_map_some_append<T>(xs: list<T>, ys: list<T>)
    req true;
    ens map(some, append(xs, ys)) == append(map(some, xs), map(some, ys));
{
    match xs {
        nil => {}
        cons(h, tl) => { zst_map_some_append::<T>(tl, ys); }
    }
}

lem zst_length_map<a, b>(f: fix(a, b), xs: list<a>)
    req true;
    ens length(map(f, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(h, tl) => { zst_length_map(f, tl); }
    }
}

lem zst_ring_slots_valid_from_rv<T>(slots: list<option<T>>, cap: usize, head: usize, len: usize, elems: list<T>, z: option<T>)
    req raw_vec::all_eq_rv(slots, z) == true &*& raw_vec::all_eq_rv(map(some, elems), z) == true &*&
        length(slots) == cap &*& length(elems) == len &*&
        0 <= head &*& 0 <= len &*& len <= cap &*& (if cap == 0 { head == 0 } else { head < cap });
    ens ring_slots_valid(slots, cap, head, len, elems) == true;
{
    if head <= cap - len {
        zst_all_eq_rv_drop(slots, z, head);
        raw_vec::all_eq_rv_take(drop(head, slots), z, len);
        length_drop(head, slots);
        length_take(len, drop(head, slots));
        zst_length_map(some, elems);
        raw_vec::all_eq_rv_lists_eq(take(len, drop(head, slots)), map(some, elems), z);
    } else {
        let head_len = cap - head;
        let tail_len = len - head_len;
        zst_all_eq_rv_drop(slots, z, head);
        raw_vec::all_eq_rv_take(drop(head, slots), z, head_len);
        raw_vec::all_eq_rv_take(slots, z, tail_len);
        raw_vec::all_eq_rv_take(map(some, elems), z, head_len);
        zst_all_eq_rv_drop(map(some, elems), z, head_len);
        map_take(some, head_len, elems);
        map_drop(some, head_len, elems);
        length_drop(head, slots);
        length_take(head_len, drop(head, slots));
        length_take(tail_len, slots);
        length_take(head_len, elems);
        length_drop(head_len, elems);
        zst_length_map(some, take(head_len, elems));
        zst_length_map(some, drop(head_len, elems));
        raw_vec::all_eq_rv_lists_eq(take(head_len, drop(head, slots)), map(some, take(head_len, elems)), z);
        raw_vec::all_eq_rv_lists_eq(take(tail_len, slots), map(some, drop(head_len, elems)), z);
    }
}

pred ring_slices<T>(k: lifetime_t, ptr: *T, cap: usize, head: usize, len: usize, front: list<T>, back: list<T>) =
    0 <= cap &*& cap <= usize::MAX &*&
    ptr as usize % std::mem::align_of::<T>() == 0 &*&
    if std::mem::size_of::<T>() == 0 {
        pointer_within_limits(ptr) == true &*&
        if head <= cap - len {
            array_at_lft(k, ptr + head, len, front) &*&
            back == nil
        } else {
            array_at_lft(k, ptr, len - (cap - head), back) &*&
            array_at_lft(k, ptr + head, cap - head, front)
        }
    } else {
        if head <= cap - len {
            array_at_lft_(k, ptr, head, _) &*&
            array_at_lft(k, ptr + head, len, front) &*&
            array_at_lft_(k, ptr + head + len, cap - head - len, _) &*&
            back == nil
        } else {
            array_at_lft(k, ptr, len - (cap - head), back) &*&
            array_at_lft_(k, ptr + (len - (cap - head)), head - (len - (cap - head)), _) &*&
            array_at_lft(k, ptr + head, cap - head, front)
        }
    };

lem ring_buf_to_slices<T>(k: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize)
    req ring_buf::<T>(k, t, ptr, cap, head, len, ?elems) &*&
        0 <= head &*& 0 <= len &*& len <= cap &*& (if cap == 0 { head == 0 } else { head < cap });
    ens ring_slices::<T>(k, ptr, cap, head, len, ?front, ?back) &*&
        elems == append(front, back) &*&
        foreach(front, own::<T>(t)) &*&
        foreach(back, own::<T>(t)) &*&
        (if head <= cap - len { length(front) == len && length(back) == 0 } else { length(front) == cap - head && length(back) == len - (cap - head) });
{
    open ring_buf(k, t, ptr, cap, head, len, elems);
    open raw_vec::buf_mem(k, ptr, cap, ?slots);
    if std::mem::size_of::<T>() == 0 {
        let z = of_u8s_::<T>(nil);
        if head <= cap - len {
            zst_all_eq_rv_drop(slots, z, head);
            raw_vec::all_eq_rv_take(drop(head, slots), z, len);
            zst_map_some_all_eq_to_array_at_lft::<T>(k, ptr + head, elems);
            append_nil(elems);
            close foreach(nil, own::<T>(t));
            close ring_slices(k, ptr, cap, head, len, elems, nil);
        } else {
            let head_len = cap - head;
            let tail_len = len - head_len;
            zst_all_eq_rv_drop(slots, z, head);
            raw_vec::all_eq_rv_take(drop(head, slots), z, head_len);
            raw_vec::all_eq_rv_take(slots, z, tail_len);
            zst_map_some_all_eq_to_array_at_lft::<T>(k, ptr + head, take(head_len, elems));
            zst_map_some_all_eq_to_array_at_lft::<T>(k, ptr, drop(head_len, elems));
            foreach_split(elems, own::<T>(t), head_len);
            close ring_slices(k, ptr, cap, head, len, take(head_len, elems), drop(head_len, elems));
        }
    } else {
        if head <= cap - len {
            array_at_lft__split(ptr, head);
            array_at_lft__split(ptr + head, len);
            array_at_lft__to_array_at_lft(ptr + head, elems);
            append_nil(elems);
            close foreach(nil, own::<T>(t));
            close ring_slices(k, ptr, cap, head, len, elems, nil);
        } else {
            let head_len = cap - head;
            let tail_len = len - head_len;
            array_at_lft__split(ptr, tail_len);
            array_at_lft__split(ptr + tail_len, head - tail_len);
            drop_drop_add(slots, tail_len, head - tail_len);
            assert array_at_lft_(k, ptr + head, head_len, drop(head, slots));
            take_length(drop(head, slots));
            array_at_lft__to_array_at_lft(ptr + head, take(head_len, elems));
            array_at_lft__to_array_at_lft(ptr, drop(head_len, elems));
            foreach_split(elems, own::<T>(t), head_len);
            close ring_slices(k, ptr, cap, head, len, take(head_len, elems), drop(head_len, elems));
        }
    }
}

lem ring_slices_to_buf<T>(k: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize)
    req ring_slices::<T>(k, ptr, cap, head, len, ?front, ?back) &*&
        foreach(front, own::<T>(t)) &*& foreach(back, own::<T>(t)) &*&
        0 <= head &*& 0 <= len &*& len <= cap &*& (if cap == 0 { head == 0 } else { head < cap });
    ens ring_buf::<T>(k, t, ptr, cap, head, len, append(front, back));
{
    open ring_slices(k, ptr, cap, head, len, front, back);
    foreach_append(front, back);
    if std::mem::size_of::<T>() == 0 {
        let z = of_u8s_::<T>(nil);
        if head <= cap - len {
            zst_array_at_lft_to_all_eq_rv::<T>(k, ptr + head, front);
            append_nil(front);
            let n = nat_of_int(cap);
            raw_vec::all_eq_rv_repeat(n, z);
            length_repeat(n, z);
            zst_ring_slots_valid_from_rv::<T>(repeat(n, z), cap, head, len, front, z);
            close raw_vec::buf_mem::<T>(k, ptr, cap, repeat(n, z));
            close ring_buf(k, t, ptr, cap, head, len, append(front, back));
        } else {
            zst_array_at_lft_to_all_eq_rv::<T>(k, ptr + head, front);
            zst_array_at_lft_to_all_eq_rv::<T>(k, ptr, back);
            zst_map_some_append::<T>(front, back);
            zst_all_eq_rv_append(map(some, front), map(some, back), z);
            let n = nat_of_int(cap);
            raw_vec::all_eq_rv_repeat(n, z);
            length_repeat(n, z);
            zst_ring_slots_valid_from_rv::<T>(repeat(n, z), cap, head, len, append(front, back), z);
            close raw_vec::buf_mem::<T>(k, ptr, cap, repeat(n, z));
            close ring_buf(k, t, ptr, cap, head, len, append(front, back));
        }
    } else {
        if head <= cap - len {
            array_at_lft_to_array_at_lft_(ptr + head);
            append_nil(front);
            if head == 0 && len == 0 {
                open array_at_lft_::<T>(k, ptr, 0, _);
                open array_at_lft_::<T>(k, ptr, 0, _);
                assert array_at_lft_(k, ptr, cap, ?slots);
                array_at_lft__inv();
                close raw_vec::buf_mem::<T>(k, ptr, cap, slots);
                close ring_buf(k, t, ptr, cap, head, len, append(front, back));
            } else if head == 0 {
                open array_at_lft_::<T>(k, ptr, 0, _);
                assert array_at_lft_(k, ptr, len, ?s1);
                assert array_at_lft_(k, ptr + len, cap - len, ?s2);
                array_at_lft__join(ptr);
                let slots = append(s1, s2);
                take_append_le(s1, s2, len);
                take_length(s1);
                array_at_lft__inv();
                close raw_vec::buf_mem::<T>(k, ptr, cap, slots);
                close ring_buf(k, t, ptr, cap, head, len, append(front, back));
            } else if len == 0 {
                open array_at_lft_::<T>(k, ptr + head, 0, _);
                array_at_lft__join(ptr);
                assert array_at_lft_(k, ptr, cap, ?slots);
                array_at_lft__inv();
                close raw_vec::buf_mem::<T>(k, ptr, cap, slots);
                close ring_buf(k, t, ptr, cap, head, len, append(front, back));
            } else {
                assert array_at_lft_(k, ptr, head, ?s0);
                assert array_at_lft_(k, ptr + head, len, ?s1);
                assert array_at_lft_(k, ptr + head + len, cap - head - len, ?s2);
                array_at_lft__join(ptr + head);
                array_at_lft__join(ptr);
                let slots = append(s0, append(s1, s2));
                drop_append_ge(s0, append(s1, s2), head);
                take_append_le(s1, s2, len);
                take_length(s1);
                array_at_lft__inv();
                close raw_vec::buf_mem::<T>(k, ptr, cap, slots);
                close ring_buf(k, t, ptr, cap, head, len, append(front, back));
            }
        } else {
            let head_len = cap - head;
            let tail_len = len - head_len;
            array_at_lft_to_array_at_lft_(ptr);
            array_at_lft_to_array_at_lft_(ptr + head);
            assert array_at_lft_(k, ptr, tail_len, ?s0);
            assert array_at_lft_(k, ptr + tail_len, head - tail_len, ?s1);
            assert array_at_lft_(k, ptr + head, head_len, ?s2);
            array_at_lft__join(ptr + tail_len);
            array_at_lft__join(ptr);
            let slots = append(s0, append(s1, s2));
            take_append_le(s0, append(s1, s2), tail_len);
            take_length(s0);
            drop_append_ge(s0, append(s1, s2), head);
            drop_append_ge(s1, s2, head - tail_len);
            take_length(s2);
            take_append_le(front, back, head_len);
            take_length(front);
            drop_append_ge(front, back, head_len);
            array_at_lft__inv();
            close raw_vec::buf_mem::<T>(k, ptr, cap, slots);
            close ring_buf(k, t, ptr, cap, head, len, append(front, back));
        }
    }
}

// ---- Shared-borrow predicates for VecDeque (`&self`) ----

pred_ctor VecDeque_frac_borrow_content<T, A>(l: *VecDeque<T, A>, head: usize, len: usize)(;) =
    (*l).head |-> ?head_w &*& head_w.0 == head &*& (*l).len |-> len &*& collections::vec_deque::struct_VecDeque_padding(l);

pred VecDeque_share_<T, A>(k: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>, alloc_id: alloc_id_t, ptr: *T, cap: usize, head: usize, len: usize) =
    pointer_within_limits(&(*l).buf) == true &*&
    [_]raw_vec::RawVec_meta_share_(k, &(*l).buf, ptr, cap) &*&
    ptr as usize % std::mem::align_of::<T>() == 0 &*&
    (if std::mem::size_of::<T>() == 0 { cap == usize::MAX } else { true }) &*&
    0 <= head &*& 0 <= len &*& len <= cap &*& (if cap == 0 { head == 0 } else { head < cap }) &*&
    [_]frac_borrow(k, VecDeque_frac_borrow_content(l, head, len));

pred VecDeque_meta_share_end_token<T, A>(k: lifetime_t, l: *VecDeque<T, A>, ptr: *T, cap: usize, self0: VecDeque<T, A>) =
    raw_vec::RawVec_meta_share_end_token(k, &(*l).buf, ptr, cap, self0.buf) &*&
    [1/2](*l).head |-> self0.head &*&
    [1/2](*l).len |-> self0.len &*&
    [1/2]collections::vec_deque::struct_VecDeque_padding(l) &*&
    0 <= self0.head.0 &*& 0 <= self0.len &*& self0.len <= cap &*& (if cap == 0 { self0.head.0 == 0 } else { self0.head.0 < cap }) &*&
    borrow_end_token(k, scaledp(1/2, VecDeque_frac_borrow_content(l, self0.head.0, self0.len)));

pred VecDeque_share_end_token<T, A>(k: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>, alloc_id: alloc_id_t, ptr: *T, cap: usize, head: usize, len: usize) =
    raw_vec::RawVec_share_end_token(k, t, &(*l).buf, alloc_id, ptr, cap) &*&
    0 <= head &*& 0 <= len &*& len <= cap &*& (if cap == 0 { head == 0 } else { head < cap }) &*&
    borrow_end_token(k, VecDeque_frac_borrow_content(l, head, len));

lem VecDeque_share__inv<T, A>()
    req [_]VecDeque_share_::<T, A>(?k, ?t, ?l, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    ens ptr != 0 &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= std::mem::size_of::<T>() &*& 1 <= std::mem::align_of::<T>() &*&
        0 <= head &*& 0 <= len &*& len <= cap &*& cap <= usize::MAX &*&
        (if cap == 0 { head == 0 } else { head < cap }) &*&
        len <= std::mem::MAX_SLICE_LEN::<T>() &*&
        if std::mem::size_of::<T>() == 0 {
            cap == usize::MAX
        } else {
            cap <= isize::MAX &*& cap * std::mem::size_of::<T>() <= isize::MAX &*&
            len <= isize::MAX / std::mem::size_of::<T>()
        };
{
    size_align::<T>();
    std::alloc::Layout_inv(Layout::new::<T>());
    open VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    raw_vec::RawVec_meta_share__inv();
    if std::mem::size_of::<T>() != 0 {
        assert Layout::new::<T>().repeat(cap) == some(pair(?allocLayout, ?stride));
        std::alloc::Layout_repeat_some(Layout::new::<T>(), cap);
        std::alloc::Layout_inv(Layout::new::<T>());
        std::alloc::Layout_inv(allocLayout);
        div_rem_nonneg(isize::MAX, std::mem::size_of::<T>());
        mul_mono_l(std::mem::size_of::<T>(), stride, cap);
        mul_mono_l(1, std::mem::size_of::<T>(), cap);
        div_rem_nonneg(isize::MAX, allocLayout.align());
        if len > isize::MAX / std::mem::size_of::<T>() {
            mul_mono_l(isize::MAX / std::mem::size_of::<T>() + 1, len, std::mem::size_of::<T>());
            mul_mono_l(len, cap, std::mem::size_of::<T>());
            assert false;
        }
    }
    std::mem::MAX_SLICE_LEN_def::<T>();
}

lem VecDeque_share__mono<T, A>(k: lifetime_t, k1: lifetime_t, l: *VecDeque<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& [_]VecDeque_share_::<T, A>(k, ?t, l, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]VecDeque_share_::<T, A>(k1, t, l, alloc_id, ptr, cap, head, len);
{
    open VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    raw_vec::RawVec_meta_share__mono(k, k1, &(*l).buf);
    frac_borrow_mono(k, k1, VecDeque_frac_borrow_content(l, head, len));
    close VecDeque_share_(k1, t, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k1, t, l, alloc_id, ptr, cap, head, len);
}

lem VecDeque_sync_<T, A>(t1: thread_id_t)
    req type_interp::<A>() &*& [_]VecDeque_share_::<T, A>(?k, ?t, ?l, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& is_Sync(typeid(VecDeque<T, A>)) == true;
    ens type_interp::<A>() &*& [_]VecDeque_share_(k, t1, l, alloc_id, ptr, cap, head, len);
{
    open VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    close VecDeque_share_(k, t1, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k, t1, l, alloc_id, ptr, cap, head, len);
}

lem share_VecDeque<T, A>(k: lifetime_t, l: *VecDeque<T, A>)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& *l |-> ?self_ &*& VecDeque_(?t, self_, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    ens [q]lifetime_token(k) &*& [_]VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len) &*& [_]raw_vec::RawVec_share_(k, t, &(*l).buf, alloc_id, ptr, cap) &*& VecDeque_share_end_token(k, t, l, alloc_id, ptr, cap, head, len);
{
    VecDeque_inv2();
    open VecDeque_(t, self_, alloc_id, ptr, cap, head, len);
    open_points_to(l);
    close_points_to(&(*l).buf);
    points_to_limits(&(*l).buf);
    raw_vec::share_RawVec(k, &(*l).buf);
    raw_vec::RawVec_share__to_meta_share_(k, &(*l).buf);
    close VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    borrow(k, VecDeque_frac_borrow_content(l, head, len));
    full_borrow_into_frac(k, VecDeque_frac_borrow_content(l, head, len));
    close VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    close VecDeque_share_end_token(k, t, l, alloc_id, ptr, cap, head, len);
}

lem share_VecDeque_meta<T, A>(k: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>, alloc_id: alloc_id_t, ptr: *T, cap: usize)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& *l |-> ?self_ &*&
        cap == raw_vec::logical_capacity(self_.buf.inner.cap, std::mem::size_of::<T>()) &*&
        ptr as *u8 == self_.buf.inner.ptr.as_ptr() &*&
        ptr != 0 &*&
        ptr as usize % std::mem::align_of::<T>() == 0 &*&
        pointer_within_limits(ptr as *u8) == true &*&
        Layout::new::<T>().repeat(cap) == some(pair(?allocLayout, ?stride)) &*&
        cap <= usize::MAX &*&
        (if std::mem::size_of::<T>() == 0 { cap == usize::MAX } else { true }) &*&
        0 <= self_.head.0 &*& 0 <= self_.len &*& self_.len <= cap &*&
        (if cap == 0 { self_.head.0 == 0 } else { self_.head.0 < cap });
    ens [q]lifetime_token(k) &*&
        [_]VecDeque_share_(k, t, l, alloc_id, ptr, cap, self_.head.0, self_.len) &*&
        VecDeque_meta_share_end_token(k, l, ptr, cap, self_);
{
    let head = self_.head.0;
    let len = self_.len;
    open_points_to(l);
    close_points_to(&(*l).buf);
    points_to_limits(&(*l).buf);
    raw_vec::share_RawVec_meta(k, &(*l).buf, ptr, cap);
    close [1/2]VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    close scaledp(1/2, VecDeque_frac_borrow_content(l, head, len))();
    borrow(k, scaledp(1/2, VecDeque_frac_borrow_content(l, head, len)));
    full_borrow_into_frac(k, scaledp(1/2, VecDeque_frac_borrow_content(l, head, len)));
    frac_borrow_implies_scaled(k, 1/2, VecDeque_frac_borrow_content(l, head, len));
    close VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    close VecDeque_meta_share_end_token(k, l, ptr, cap, self_);
}

lem end_share_VecDeque_meta<T, A>(l: *VecDeque<T, A>)
    nonghost_callers_only
    req VecDeque_meta_share_end_token(?k, l, ?ptr, ?cap, ?self0) &*& [_]lifetime_dead_token(k);
    ens *l |-> self0 &*&
        cap == raw_vec::logical_capacity(self0.buf.inner.cap, std::mem::size_of::<T>()) &*&
        ptr as *u8 == self0.buf.inner.ptr.as_ptr();
{
    open VecDeque_meta_share_end_token(k, l, ptr, cap, self0);
    raw_vec::end_share_RawVec_meta(&(*l).buf);
    borrow_end(k, scaledp(1/2, VecDeque_frac_borrow_content(l, self0.head.0, self0.len)));
    open scaledp(1/2, VecDeque_frac_borrow_content(l, self0.head.0, self0.len))();
    open [1/2]VecDeque_frac_borrow_content::<T, A>(l, self0.head.0, self0.len)();
    assert *l |-> self0;
}

lem end_share_VecDeque<T, A>(l: *VecDeque<T, A>)
    nonghost_callers_only
    req VecDeque_share_end_token(?k, ?t, l, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [_]lifetime_dead_token(k);
    ens *l |-> ?self_ &*& VecDeque_(t, self_, alloc_id, ptr, cap, head, len) &*& self_.head.0 == head &*& self_.len == len;
{
    open VecDeque_share_end_token(k, t, l, alloc_id, ptr, cap, head, len);
    raw_vec::end_share_RawVec(&(*l).buf);
    borrow_end(k, VecDeque_frac_borrow_content(l, head, len));
    open VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    assert *l |-> ?self_;
    close VecDeque_(t, self_, alloc_id, ptr, cap, head, len);
}

lem init_ref_VecDeque_<T, A>(k: lifetime_t, l: *VecDeque<T, A>)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*& [_]VecDeque_share_(k, ?t, l0, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_]VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open VecDeque_share_::<T, A>(k, t, l0, alloc_id, ptr, cap, head, len);
    collections::vec_deque::open_ref_init_perm_VecDeque(l);
    raw_vec::init_ref_RawVec_meta_(&(*l).buf);
    frac_borrow_sep(k, ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len));
    open_frac_borrow_strong_(k, sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len)), q);
    open [?f]sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))();
    open [f]ref_initialized_::<raw_vec::RawVec<T, A>>(&(*l).buf)();
    open [f]VecDeque_frac_borrow_content::<T, A>(l0, head, len)();
    assert [f](*l0).head |-> ?head_w;
    init_ref_readonly(&(*l).head, 1/2);
    init_ref_readonly(&(*l).len, 1/2);
    collections::vec_deque::init_ref_padding_VecDeque(l, 1/2);
    {
        pred P() = ref_padding_initialized(l);
        close [1 - f]P();
        collections::vec_deque::close_ref_initialized_VecDeque(l);
        open [1 - f]P();
    }
    close [f]ref_initialized_::<VecDeque<T, A>>(l)();
    close scaledp(f, ref_initialized_(l))();
    close [f/2]VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    close scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))();
    close sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)))();
    {
        pred Ctx() =
            [f/2](*l0).head |-> head_w &*& ref_readonly_end_token(&(*l).head, &(*l0).head, f/2) &*& [1 - f]ref_initialized(&(*l).head) &*&
            [f/2](*l0).len |-> len &*& ref_readonly_end_token(&(*l).len, &(*l0).len, f/2) &*& [1 - f]ref_initialized(&(*l).len) &*&
            [f/2]collections::vec_deque::struct_VecDeque_padding(l0) &*& ref_padding_end_token(l, l0, f/2) &*& [1 - f]ref_padding_initialized(l);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(
            Ctx,
            sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))),
            f,
            sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))
        )() {
            open Ctx();
            open sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)))();
            open scaledp(f, ref_initialized_(l))();
            open [f]ref_initialized_::<VecDeque<T, A>>(l)();
            open scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))();
            open [f/2]VecDeque_frac_borrow_content::<T, A>(l, head, len)();
            collections::vec_deque::open_ref_initialized_VecDeque(l);
            end_ref_readonly(&(*l).head);
            end_ref_readonly(&(*l).len);
            collections::vec_deque::end_ref_padding_VecDeque(l);
            close [f]ref_initialized_::<raw_vec::RawVec<T, A>>(&(*l).buf)();
            close [f]VecDeque_frac_borrow_content::<T, A>(l0, head, len)();
            close [f]sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))();
        } {
            close_frac_borrow_strong_();
        }
    }
    full_borrow_into_frac(k, sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))));
    frac_borrow_split(k, scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)));
    frac_borrow_implies_scaled(k, f, ref_initialized_(l));
    frac_borrow_implies_scaled(k, f/2, VecDeque_frac_borrow_content(l, head, len));
    ref_origin_min_addr((l as pointer).provenance);
    ref_origin_max_addr((l as pointer).provenance);
    close VecDeque_share_::<T, A>(k, t, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
}

lem init_ref_VecDeque_m<T, A>(l: *VecDeque<T, A>)
    req type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(l, ?l0) &*& [_]VecDeque_share_(?k, ?t, l0, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [_]raw_vec::RawVec_share_(k, t, &(*l0).buf, alloc_id, ptr, cap) &*& [?q]lifetime_token(k);
    ens type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len) &*& [_]raw_vec::RawVec_share_(k, t, &(*l).buf, alloc_id, ptr, cap) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open VecDeque_share_::<T, A>(k, t, l0, alloc_id, ptr, cap, head, len);
    collections::vec_deque::open_ref_init_perm_VecDeque(l);
    raw_vec::init_ref_RawVec_m(&(*l).buf);
    raw_vec::RawVec_share__to_meta_share_(k, &(*l).buf);
    frac_borrow_sep(k, ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len));
    open_frac_borrow_strong__m(k, sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len)), q);
    open [?f]sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))();
    open [f]ref_initialized_::<raw_vec::RawVec<T, A>>(&(*l).buf)();
    open [f]VecDeque_frac_borrow_content::<T, A>(l0, head, len)();
    assert [f](*l0).head |-> ?head_w;
    init_ref_readonly(&(*l).head, 1/2);
    init_ref_readonly(&(*l).len, 1/2);
    collections::vec_deque::init_ref_padding_VecDeque(l, 1/2);
    {
        pred P() = ref_padding_initialized(l);
        close [1 - f]P();
        collections::vec_deque::close_ref_initialized_VecDeque(l);
        open [1 - f]P();
    }
    close [f]ref_initialized_::<VecDeque<T, A>>(l)();
    close scaledp(f, ref_initialized_(l))();
    close [f/2]VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    close scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))();
    close sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)))();
    {
        pred Ctx() =
            [f/2](*l0).head |-> head_w &*& ref_readonly_end_token(&(*l).head, &(*l0).head, f/2) &*& [1 - f]ref_initialized(&(*l).head) &*&
            [f/2](*l0).len |-> len &*& ref_readonly_end_token(&(*l).len, &(*l0).len, f/2) &*& [1 - f]ref_initialized(&(*l).len) &*&
            [f/2]collections::vec_deque::struct_VecDeque_padding(l0) &*& ref_padding_end_token(l, l0, f/2) &*& [1 - f]ref_padding_initialized(l);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(
            Ctx,
            sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))),
            f,
            sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))
        )() {
            open Ctx();
            open sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)))();
            open scaledp(f, ref_initialized_(l))();
            open [f]ref_initialized_::<VecDeque<T, A>>(l)();
            open scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))();
            open [f/2]VecDeque_frac_borrow_content::<T, A>(l, head, len)();
            collections::vec_deque::open_ref_initialized_VecDeque(l);
            end_ref_readonly(&(*l).head);
            end_ref_readonly(&(*l).len);
            collections::vec_deque::end_ref_padding_VecDeque(l);
            close [f]ref_initialized_::<raw_vec::RawVec<T, A>>(&(*l).buf)();
            close [f]VecDeque_frac_borrow_content::<T, A>(l0, head, len)();
            close [f]sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))();
        } {
            close_frac_borrow_strong__m();
        }
    }
    full_borrow_into_frac_m(k, sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len))));
    frac_borrow_split(k, scaledp(f, ref_initialized_(l)), scaledp(f/2, VecDeque_frac_borrow_content(l, head, len)));
    frac_borrow_implies_scaled(k, f, ref_initialized_(l));
    frac_borrow_implies_scaled(k, f/2, VecDeque_frac_borrow_content(l, head, len));
    ref_origin_min_addr((l as pointer).provenance);
    ref_origin_max_addr((l as pointer).provenance);
    close VecDeque_share_::<T, A>(k, t, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
}

lem array_share_mono<T>(k: lifetime_t, k1: lifetime_t, l: *T)
    req [_]array_share(k, ?t, l, ?length) &*& type_interp::<T>() &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& [_]array_share(k1, t, l, length);
{
    open array_share(k, t, l, length);
    if length != 0 {
        share_mono(k, k1, t, l);
        array_share_mono(k, k1, l + 1);
    }
    close array_share(k1, t, l, length);
    leak array_share(k1, t, l, length);
}

lem array_sync<T>(t1: thread_id_t, l: *T)
    req [_]array_share::<T>(?k, ?t, l, ?length) &*& type_interp::<T>() &*& is_Sync(typeid(T)) == true;
    ens type_interp::<T>() &*& [_]array_share(k, t1, l, length);
{
    open array_share(k, t, l, length);
    if length != 0 {
        Sync::sync::<T>(k, t, t1, l);
        array_sync(t1, l + 1);
    }
    close array_share(k, t1, l, length);
    leak array_share(k, t1, l, length);
}

lem array_share_get<T>(l: *T, idx: usize)
    req [_]array_share::<T>(?k, ?t, l, ?n) &*& 0 <= idx &*& idx < n;
    ens [_](<T>.share)(k, t, l + idx);
{
    open array_share(k, t, l, n);
    if idx != 0 {
        array_share_get(l + 1, idx - 1);
    }
}

pred_ctor array_at_lft_fbc<T>(k: lifetime_t, t: thread_id_t, p: *T, length: usize)() =
    array_at_lft(k, p, length, ?elems) &*& foreach(elems, own::<T>(t));

lem array_at_lft_share_full<T>(k: lifetime_t, k0: lifetime_t, t: thread_id_t, p: *T, length: usize)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, array_at_lft_fbc(k0, t, p, length)) &*& lifetime_inclusion(k, k0) == true;
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share(k, t, p, length);
{
    let n = length;
    let p1 = p;
    while true
        req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& full_borrow(k, array_at_lft_fbc(k0, t, p1, n));
        ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_]array_share(k, t, old_p1, old_n);
        decreases n;
    {
        if n == 0 {
            leak full_borrow(_, _);
            close array_share(k, t, p1, n);
            leak array_share(k, t, p1, n);
            break;
        }
        let klong = open_full_borrow_strong_m(k, array_at_lft_fbc(k0, t, p1, n), q);
        open array_at_lft_fbc::<T>(k0, t, p1, n)();
        open array_at_lft(k0, p1, n, cons(?v, _));
        open foreach(_, _);
        open own::<T>(t)(v);
        close full_borrow_content_at_lft::<T>(k0, t, p1)();
        close array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)();
        close sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1))();
        produce_lem_ptr_chunk full_borrow_convert_strong(True, sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)), klong, array_at_lft_fbc(k0, t, p1, n))() {
            open sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1))();
            open full_borrow_content_at_lft::<T>(k0, t, p1)();
            open array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)();
            assert points_to_at_lft(k0, p1, ?elem);
            assert foreach(?elems0, own(t));
            close own::<T>(t)(elem);
            close foreach(cons(elem, elems0), own(t));
            close array_at_lft_fbc::<T>(k0, t, p1, n)();
        } {
            close_full_borrow_strong_m(klong, array_at_lft_fbc(k0, t, p1, n), sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)));
            full_borrow_mono(klong, k, sep(full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1)));
        }
        full_borrow_split_m(k, full_borrow_content_at_lft::<T>(k0, t, p1), array_at_lft_fbc::<T>(k0, t, p1 + 1, n - 1));
        p1 = p1 + 1;
        n = n - 1;
        recursive_call();
        full_borrow_at_lft_to_full_borrow(k, k0, t, old_p1);
        share_full_borrow_m(k, t, old_p1);
        close array_share(k, t, old_p1, old_n);
        leak array_share(k, t, old_p1, old_n);
    }
}

pred<T, A> <collections::vec_deque::VecDeque<T, A>>.share(k, t, l) =
    [_]VecDeque_share_(k, t, l, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*&
    [_]raw_vec::RawVec_share_(k, t, &(*l).buf, alloc_id, ptr, cap) &*&
    pointer_within_limits(ptr) == true &*& pointer_within_limits(ptr + cap) == true &*&
    if head <= cap - len {
        [_]array_share::<T>(k, t, ptr + head, len)
    } else {
        [_]array_share::<T>(k, t, ptr + head, cap - head) &*&
        [_]array_share::<T>(k, t, ptr, len - (cap - head))
    };

lem collections::vec_deque::VecDeque_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k) &*&
        ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [_]collections::vec_deque::VecDeque_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    // Rust's borrow checker ensures 'a: T and 'a: A when &'a VecDeque<T, A> is well-formed (same as Vec in VF 26.10).
    assume(lifetime_inclusion(k, lft_of_type::<T>()) && lifetime_inclusion(k, lft_of_type::<A>()));
    let klong = open_full_borrow_strong_m(k, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l), q);
    open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l)();
    assert *l |-> ?self_;
    open collections::vec_deque::VecDeque_own::<T, A>(t, self_);
    VecDeque_inv2();
    open VecDeque_(t, self_, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    open ring_buf(alloc_id.lft, t, ptr, cap, head, len, ?elems_sh);
    raw_vec::buf_mem_inv();
    close ring_buf(alloc_id.lft, t, ptr, cap, head, len, elems_sh);
    ring_buf_to_slices(alloc_id.lft, t, ptr, cap, head, len);
    open ring_slices(alloc_id.lft, ptr, cap, head, len, ?front, ?back);
    open_points_to(l);
    close_points_to(&(*l).buf);
    points_to_limits(&(*l).buf);
    raw_vec::close_RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap);
    close VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    if head <= cap - len {
        close array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len)();
        close sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len))();
        close sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len)))();
        {
            pred Ctx() =
                (if std::mem::size_of::<T>() == 0 {
                    pointer_within_limits(ptr) == true &*& ptr as usize % std::mem::align_of::<T>() == 0
                } else {
                    array_at_lft_(alloc_id.lft, ptr, head, _) &*& array_at_lft_(alloc_id.lft, ptr + head + len, cap - head - len, _)
                }) &*& foreach(nil, own::<T>(t));
            close Ctx();
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len))),
                klong,
                collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l)
            )() {
                open Ctx();
                open sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len)))();
                raw_vec::open_RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap);
                open sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len))();
                open VecDeque_frac_borrow_content::<T, A>(l, head, len)();
                open array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len)();
                assert array_at_lft(alloc_id.lft, ptr + head, len, ?f1);
                close ring_slices(alloc_id.lft, ptr, cap, head, len, f1, nil);
                ring_slices_to_buf(alloc_id.lft, t, ptr, cap, head, len);
                assert *l |-> ?self1;
                close VecDeque_(t, self1, alloc_id, ptr, cap, head, len);
                close collections::vec_deque::VecDeque_own::<T, A>(t, self1);
                close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l)();
            } {
                close_full_borrow_strong_m(klong, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l), sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len))));
                full_borrow_mono(klong, k, sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len))));
            }
        }
        full_borrow_split_m(k, raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len)));
        full_borrow_split_m(k, VecDeque_frac_borrow_content(l, head, len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, len));
        raw_vec::close_RawVec_full_borrow(k, t, &(*l).buf, alloc_id, ptr, cap);
        raw_vec::RawVec_share_full_(k, &(*l).buf);
        raw_vec::RawVec_share__to_meta_share_(k, &(*l).buf);
        full_borrow_into_frac_m(k, VecDeque_frac_borrow_content(l, head, len));
        close VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
        leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
        lifetime_inclusion_trans(k, lft_of_type::<A>(), alloc_id.lft);
        array_at_lft_share_full(k, alloc_id.lft, t, ptr + head, len);
    } else {
        let head_len = cap - head;
        let tail_len = len - head_len;
        close array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len)();
        close array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len)();
        close sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len))();
        close sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len)))();
        close sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len))))();
        {
            pred Ctx() =
                if std::mem::size_of::<T>() == 0 {
                    pointer_within_limits(ptr) == true &*& ptr as usize % std::mem::align_of::<T>() == 0
                } else {
                    array_at_lft_(alloc_id.lft, ptr + tail_len, head - tail_len, _)
                };
            close Ctx();
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len)))),
                klong,
                collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l)
            )() {
                open Ctx();
                open sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len))))();
                raw_vec::open_RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap);
                open sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len)))();
                open VecDeque_frac_borrow_content::<T, A>(l, head, len)();
                open sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len))();
                open array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len)();
                open array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len)();
                assert array_at_lft(alloc_id.lft, ptr + head, head_len, ?f1);
                assert array_at_lft(alloc_id.lft, ptr, tail_len, ?b1);
                close ring_slices(alloc_id.lft, ptr, cap, head, len, f1, b1);
                ring_slices_to_buf(alloc_id.lft, t, ptr, cap, head, len);
                assert *l |-> ?self1;
                close VecDeque_(t, self1, alloc_id, ptr, cap, head, len);
                close collections::vec_deque::VecDeque_own::<T, A>(t, self1);
                close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l)();
            } {
                close_full_borrow_strong_m(klong, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l), sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len)))));
                full_borrow_mono(klong, k, sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len)))));
            }
        }
        full_borrow_split_m(k, raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, cap), sep(VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len))));
        full_borrow_split_m(k, VecDeque_frac_borrow_content(l, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len)));
        full_borrow_split_m(k, array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + head, head_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, tail_len));
        raw_vec::close_RawVec_full_borrow(k, t, &(*l).buf, alloc_id, ptr, cap);
        raw_vec::RawVec_share_full_(k, &(*l).buf);
        raw_vec::RawVec_share__to_meta_share_(k, &(*l).buf);
        full_borrow_into_frac_m(k, VecDeque_frac_borrow_content(l, head, len));
        close VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
        leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
        lifetime_inclusion_trans(k, lft_of_type::<A>(), alloc_id.lft);
        array_at_lft_share_full(k, alloc_id.lft, t, ptr + head, head_len);
        array_at_lft_share_full(k, alloc_id.lft, t, ptr, tail_len);
    }
    close collections::vec_deque::VecDeque_share::<T, A>(k, t, l);
    leak collections::vec_deque::VecDeque_share::<T, A>(k, t, l);
}

lem collections::vec_deque::VecDeque_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *_)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]collections::vec_deque::VecDeque_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]collections::vec_deque::VecDeque_share::<T, A>(k1, t, l);
{
    open collections::vec_deque::VecDeque_share::<T, A>(k, t, l);
    assert [_]VecDeque_share_(k, t, l, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    VecDeque_share__mono::<T, A>(k, k1, l);
    raw_vec::RawVec_share__mono::<T, A>(k, k1, t, &(*(l as *VecDeque<T, A>)).buf);
    if head <= cap - len {
        array_share_mono(k, k1, ptr + head);
    } else {
        array_share_mono(k, k1, ptr + head);
        array_share_mono(k, k1, ptr);
    }
    close collections::vec_deque::VecDeque_share::<T, A>(k1, t, l);
    leak collections::vec_deque::VecDeque_share::<T, A>(k1, t, l);
}

lem collections::vec_deque::init_ref_VecDeque<T, A>(p: *VecDeque<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]collections::vec_deque::VecDeque_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]collections::vec_deque::VecDeque_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open collections::vec_deque::VecDeque_share::<T, A>(k, t, x);
    init_ref_VecDeque_m(p);
    close collections::vec_deque::VecDeque_share::<T, A>(k, t, p);
    leak collections::vec_deque::VecDeque_share::<T, A>(k, t, p);
}

lem collections::vec_deque::VecDeque_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Sync(typeid(VecDeque<T, A>)) == true &*& [_]collections::vec_deque::VecDeque_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]collections::vec_deque::VecDeque_share::<T, A>(k, t1, l);
{
    open collections::vec_deque::VecDeque_share::<T, A>(k, t0, l);
    assert [_]VecDeque_share_(k, t0, l, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    VecDeque_sync_(t1);
    raw_vec::RawVec_sync_::<T, A>(t1);
    if head <= cap - len {
        array_sync(t1, ptr + head);
    } else {
        array_sync(t1, ptr + head);
        array_sync(t1, ptr);
    }
    close collections::vec_deque::VecDeque_share::<T, A>(k, t1, l);
    leak collections::vec_deque::VecDeque_share::<T, A>(k, t1, l);
}

// ---- Non-vacuous type interpretation for WrappedIndex (transparent usize wrapper) ----

pred <collections::vec_deque::index::WrappedIndex>.own(t, v) = true;

pred_ctor WrappedIndex_frac_borrow_content(l: *WrappedIndex)(;) =
    *l |-> ?v;

pred <collections::vec_deque::index::WrappedIndex>.share(k, t, l) =
    [_]frac_borrow(k, WrappedIndex_frac_borrow_content(l));

lem collections::vec_deque::index::WrappedIndex_send(t1: thread_id_t)
    req collections::vec_deque::index::WrappedIndex_own(?t0, ?v);
    ens collections::vec_deque::index::WrappedIndex_own(t1, v);
{
    open collections::vec_deque::index::WrappedIndex_own(t0, v);
    close collections::vec_deque::index::WrappedIndex_own(t1, v);
}

lem collections::vec_deque::index::WrappedIndex_share_full(k: lifetime_t, t: thread_id_t, l: *WrappedIndex)
    req atomic_mask(MaskTop) &*& full_borrow(k, collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens atomic_mask(MaskTop) &*& [_]collections::vec_deque::index::WrappedIndex_share(k, t, l) &*& [q]lifetime_token(k);
{
    let klong = open_full_borrow_strong_m(k, collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l), q);
    open collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l)();
    assert *l |-> ?v;
    open collections::vec_deque::index::WrappedIndex_own(t, v);
    close WrappedIndex_frac_borrow_content(l)();
    produce_lem_ptr_chunk full_borrow_convert_strong(
        True,
        WrappedIndex_frac_borrow_content(l),
        klong,
        collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l)
    )() {
        open WrappedIndex_frac_borrow_content(l)();
        assert *l |-> ?v1;
        close collections::vec_deque::index::WrappedIndex_own(t, v1);
        close collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l)();
    } {
        close_full_borrow_strong_m(klong, collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l), WrappedIndex_frac_borrow_content(l));
        full_borrow_mono(klong, k, WrappedIndex_frac_borrow_content(l));
    }
    full_borrow_into_frac_m(k, WrappedIndex_frac_borrow_content(l));
    close collections::vec_deque::index::WrappedIndex_share(k, t, l);
    leak collections::vec_deque::index::WrappedIndex_share(k, t, l);
}

lem collections::vec_deque::index::WrappedIndex_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *WrappedIndex)
    req lifetime_inclusion(k1, k) == true &*& [_]collections::vec_deque::index::WrappedIndex_share(k, t, l);
    ens [_]collections::vec_deque::index::WrappedIndex_share(k1, t, l);
{
    open collections::vec_deque::index::WrappedIndex_share(k, t, l);
    frac_borrow_mono(k, k1, WrappedIndex_frac_borrow_content(l));
    close collections::vec_deque::index::WrappedIndex_share(k1, t, l);
    leak collections::vec_deque::index::WrappedIndex_share(k1, t, l);
}

lem collections::vec_deque::index::WrappedIndex_sync(t1: thread_id_t)
    req [_]collections::vec_deque::index::WrappedIndex_share(?k, ?t0, ?l);
    ens [_]collections::vec_deque::index::WrappedIndex_share(k, t1, l);
{
    open collections::vec_deque::index::WrappedIndex_share(k, t0, l);
    close collections::vec_deque::index::WrappedIndex_share(k, t1, l);
    leak collections::vec_deque::index::WrappedIndex_share(k, t1, l);
}

lem collections::vec_deque::index::init_ref_WrappedIndex(p: *WrappedIndex)
    req atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]collections::vec_deque::index::WrappedIndex_share(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]collections::vec_deque::index::WrappedIndex_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open collections::vec_deque::index::WrappedIndex_share(k, t, x);
    open_frac_borrow_strong__m(k, WrappedIndex_frac_borrow_content(x), q);
    open [?f]WrappedIndex_frac_borrow_content(x)();
    assert [f](*x |-> ?v);
    init_ref_readonly(p, 1/2);
    close ref_initialized_::<collections::vec_deque::index::WrappedIndex>(p)();
    close [f/2]WrappedIndex_frac_borrow_content(p)();
    close scaledp(f/2, WrappedIndex_frac_borrow_content(p))();
    close sep_(ref_initialized_(p), scaledp(f/2, WrappedIndex_frac_borrow_content(p)))();
    {
        pred Ctx() = ref_readonly_end_token(p, x, f/2) &*& [f/2](*x |-> v);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(
            Ctx,
            sep_(ref_initialized_(p), scaledp(f/2, WrappedIndex_frac_borrow_content(p))),
            f,
            WrappedIndex_frac_borrow_content(x)
        )() {
            open Ctx();
            open sep_(ref_initialized_(p), scaledp(f/2, WrappedIndex_frac_borrow_content(p)))();
            open ref_initialized_::<collections::vec_deque::index::WrappedIndex>(p)();
            open scaledp(f/2, WrappedIndex_frac_borrow_content(p))();
            open [f/2]WrappedIndex_frac_borrow_content(p)();
            end_ref_readonly(p);
            close [f]WrappedIndex_frac_borrow_content(x)();
        } {
            close_frac_borrow_strong__m();
        }
    }
    full_borrow_into_frac_m(k, sep_(ref_initialized_(p), scaledp(f/2, WrappedIndex_frac_borrow_content(p))));
    frac_borrow_split(k, ref_initialized_(p), scaledp(f/2, WrappedIndex_frac_borrow_content(p)));
    frac_borrow_implies_scaled(k, f/2, WrappedIndex_frac_borrow_content(p));
    close collections::vec_deque::index::WrappedIndex_share(k, t, p);
    leak collections::vec_deque::index::WrappedIndex_share(k, t, p);
}

// ---- Helpers for initialized subranges (`all_some` / `unwrap_somes`) ----

fix is_some_opt<T>(o: option<T>) -> bool {
    match o {
        none => false,
        some(v) => true
    }
}

fix all_some<T>(xs: list<option<T>>) -> bool {
    match xs {
        nil => true,
        cons(h, tl) => is_some_opt(h) && all_some(tl)
    }
}

fix unwrap_cons<T>(o: option<T>, rest: list<T>) -> list<T> {
    match o {
        none => rest,
        some(v) => cons(v, rest)
    }
}

fix unwrap_somes<T>(xs: list<option<T>>) -> list<T> {
    match xs {
        nil => nil,
        cons(h, tl) => unwrap_cons(h, unwrap_somes(tl))
    }
}

lem all_some_map_some<T>(xs: list<option<T>>)
    req all_some(xs) == true;
    ens xs == map(some, unwrap_somes(xs));
{
    match xs {
        nil => {}
        cons(h, tl) => {
            match h {
                none => {}
                some(v) => {
                    all_some_map_some(tl);
                }
            }
        }
    }
}

lem map_some_all_some<T>(vs: list<T>)
    req true;
    ens all_some(map(some, vs)) == true;
{
    match vs {
        nil => {}
        cons(h, tl) => {
            map_some_all_some(tl);
        }
    }
}

lem all_some_append_inv<T>(xs: list<option<T>>, ys: list<option<T>>)
    req all_some(append(xs, ys)) == true;
    ens all_some(xs) == true &*& all_some(ys) == true;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            match h {
                none => {}
                some(v) => {
                    all_some_append_inv(tl, ys);
                }
            }
        }
    }
}

// ---- Exact modular wrap_add / wrap_sub models (valid for both non-ZST and ZST cap == usize::MAX) ----

fix wrapping_add_val(a: usize, b: usize) -> usize {
    if a + b <= usize::MAX { a + b } else { a + b - usize::MAX - 1 }
}

fix wrapping_sub_val(a: usize, b: usize) -> usize {
    if a >= b { a - b } else { a - b + usize::MAX + 1 }
}

fix wrap_idx_val(x: usize, cap: usize) -> usize {
    if x >= cap { x - cap } else { x }
}

fix wrap_add_val(idx: usize, addend: usize, cap: usize) -> usize {
    if cap == 0 { 0 } else { wrap_idx_val(wrapping_add_val(idx, addend), cap) }
}

fix wrap_sub_val(idx: usize, sub: usize, cap: usize) -> usize {
    if cap == 0 { 0 } else { wrap_idx_val(wrapping_add_val(wrapping_sub_val(idx, sub), cap), cap) }
}

// ---- Reference-preparation helpers for `&self` calls inside `&mut self` methods ----

pred ref_VecDeque_token<T, A>(k: lifetime_t, l: *VecDeque<T, A>, f: real, q: real) =
    close_frac_borrow_token(f, ref_initialized_(l), q, k);

lem open_ref_VecDeque<T, A>(l: *VecDeque<T, A>, q: real)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*& [_]VecDeque_share_(?k, ?t, l0, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [q]lifetime_token(k);
    ens [_]VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len) &*& [_]frac_borrow(k, ref_initialized_(l)) &*& [?f]ref_initialized(l) &*& ref_VecDeque_token(k, l, f, q);
{
    init_ref_VecDeque_(k, l);
    open_frac_borrow(k, ref_initialized_(l), q);
    open [?f]ref_initialized_::<VecDeque<T, A>>(l)();
    close ref_VecDeque_token(k, l, f, q);
}

lem open_ref_VecDeque_at<T, A>(k: lifetime_t, l: *VecDeque<T, A>, q: real)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*& [_]VecDeque_share_(k, ?t, l0, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [q]lifetime_token(k);
    ens [_]VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len) &*& [_]frac_borrow(k, ref_initialized_(l)) &*& [?f]ref_initialized(l) &*& ref_VecDeque_token(k, l, f, q);
{
    init_ref_VecDeque_(k, l);
    open_frac_borrow(k, ref_initialized_(l), q);
    open [?f]ref_initialized_::<VecDeque<T, A>>(l)();
    close ref_VecDeque_token(k, l, f, q);
}

lem open_ref_VecDeque_with_alloc_at<T, A>(k: lifetime_t, l: *VecDeque<T, A>, q: real)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*& [_]VecDeque_share_(k, ?t, l0, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [_]raw_vec::RawVec_share_(k, t, &(*l0).buf, alloc_id, ptr, cap) &*& [q]lifetime_token(k);
    ens [_]VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len) &*& [_]raw_vec::RawVec_share_(k, t, &(*l).buf, alloc_id, ptr, cap) &*& [_]frac_borrow(k, ref_initialized_(l)) &*& [?f]ref_initialized(l) &*& ref_VecDeque_token(k, l, f, q);
{
    open VecDeque_share_::<T, A>(k, t, l0, alloc_id, ptr, cap, head, len);
    collections::vec_deque::open_ref_init_perm_VecDeque(l);
    raw_vec::init_ref_RawVec_(&(*l).buf);
    raw_vec::RawVec_share__to_meta_share_(k, &(*l).buf);
    frac_borrow_sep(k, ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len));
    open_frac_borrow_strong_(k, sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len)), q);
    open [?f0]sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))();
    open [f0]ref_initialized_::<raw_vec::RawVec<T, A>>(&(*l).buf)();
    open [f0]VecDeque_frac_borrow_content::<T, A>(l0, head, len)();
    assert [f0](*l0).head |-> ?head_w;
    init_ref_readonly(&(*l).head, 1/2);
    init_ref_readonly(&(*l).len, 1/2);
    collections::vec_deque::init_ref_padding_VecDeque(l, 1/2);
    {
        pred P() = ref_padding_initialized(l);
        close [1 - f0]P();
        collections::vec_deque::close_ref_initialized_VecDeque(l);
        open [1 - f0]P();
    }
    close [f0]ref_initialized_::<VecDeque<T, A>>(l)();
    close scaledp(f0, ref_initialized_(l))();
    close [f0/2]VecDeque_frac_borrow_content::<T, A>(l, head, len)();
    close scaledp(f0/2, VecDeque_frac_borrow_content(l, head, len))();
    close sep_(scaledp(f0, ref_initialized_(l)), scaledp(f0/2, VecDeque_frac_borrow_content(l, head, len)))();
    {
        pred Ctx() =
            [f0/2](*l0).head |-> head_w &*& ref_readonly_end_token(&(*l).head, &(*l0).head, f0/2) &*& [1 - f0]ref_initialized(&(*l).head) &*&
            [f0/2](*l0).len |-> len &*& ref_readonly_end_token(&(*l).len, &(*l0).len, f0/2) &*& [1 - f0]ref_initialized(&(*l).len) &*&
            [f0/2]collections::vec_deque::struct_VecDeque_padding(l0) &*& ref_padding_end_token(l, l0, f0/2) &*& [1 - f0]ref_padding_initialized(l);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(
            Ctx,
            sep_(scaledp(f0, ref_initialized_(l)), scaledp(f0/2, VecDeque_frac_borrow_content(l, head, len))),
            f0,
            sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))
        )() {
            open Ctx();
            open sep_(scaledp(f0, ref_initialized_(l)), scaledp(f0/2, VecDeque_frac_borrow_content(l, head, len)))();
            open scaledp(f0, ref_initialized_(l))();
            open [f0]ref_initialized_::<VecDeque<T, A>>(l)();
            open scaledp(f0/2, VecDeque_frac_borrow_content(l, head, len))();
            open [f0/2]VecDeque_frac_borrow_content::<T, A>(l, head, len)();
            collections::vec_deque::open_ref_initialized_VecDeque(l);
            end_ref_readonly(&(*l).head);
            end_ref_readonly(&(*l).len);
            collections::vec_deque::end_ref_padding_VecDeque(l);
            close [f0]ref_initialized_::<raw_vec::RawVec<T, A>>(&(*l).buf)();
            close [f0]VecDeque_frac_borrow_content::<T, A>(l0, head, len)();
            close [f0]sep_(ref_initialized_(&(*l).buf), VecDeque_frac_borrow_content(l0, head, len))();
        } {
            close_frac_borrow_strong_();
        }
    }
    full_borrow_into_frac(k, sep_(scaledp(f0, ref_initialized_(l)), scaledp(f0/2, VecDeque_frac_borrow_content(l, head, len))));
    frac_borrow_split(k, scaledp(f0, ref_initialized_(l)), scaledp(f0/2, VecDeque_frac_borrow_content(l, head, len)));
    frac_borrow_implies_scaled(k, f0, ref_initialized_(l));
    frac_borrow_implies_scaled(k, f0/2, VecDeque_frac_borrow_content(l, head, len));
    ref_origin_min_addr((l as pointer).provenance);
    ref_origin_max_addr((l as pointer).provenance);
    close VecDeque_share_::<T, A>(k, t, l, alloc_id, ptr, cap, head, len);
    leak VecDeque_share_(k, t, l, alloc_id, ptr, cap, head, len);
    open_frac_borrow(k, ref_initialized_(l), q);
    open [?f]ref_initialized_::<VecDeque<T, A>>(l)();
    close ref_VecDeque_token(k, l, f, q);
}

lem close_ref_VecDeque<T, A>(l: *VecDeque<T, A>)
    nonghost_callers_only
    req ref_VecDeque_token::<T, A>(?k, l, ?f, ?q) &*& [f]ref_initialized(l);
    ens [q]lifetime_token(k);
{
    open ref_VecDeque_token(k, l, f, q);
    close [f]ref_initialized_::<VecDeque<T, A>>(l)();
    close_frac_borrow(f, ref_initialized_(l));
}

// ---- Ring-slice & copy_result pure specifications and lemmas ----

fix ring_slice<T>(slots: list<option<T>>, cap: usize, start: usize, len: usize) -> list<option<T>> {
    if start <= cap - len {
        take(len, drop(start, slots))
    } else {
        append(take(cap - start, drop(start, slots)), take(len - (cap - start), slots))
    }
}

fix copy_result<T>(slots0: list<option<T>>, src: usize, dst: usize, len: usize, slots1: list<option<T>>) -> bool {
    length(slots1) == length(slots0) &&
    take(dst, slots1) == take(dst, slots0) &&
    take(len, drop(dst, slots1)) == take(len, drop(src, slots0)) &&
    (if dst < src && src < dst + len {
        drop(src + len, slots1) == drop(src + len, slots0)
    } else {
        drop(dst + len, slots1) == drop(dst + len, slots0)
    })
}

pred copy_result_p<T>(slots0: list<option<T>>, src: usize, dst: usize, len: usize, slots1: list<option<T>>) =
    copy_result(slots0, src, dst, len, slots1) == true;

lem copy_result_preserve_before<T>(slots0: list<option<T>>, src: usize, dst: usize, len: usize, slots1: list<option<T>>, a: usize, b: usize)
    req copy_result(slots0, src, dst, len, slots1) == true &*& 0 <= a &*& 0 <= b &*& a + b <= dst &*& dst <= length(slots0);
    ens take(b, drop(a, slots1)) == take(b, drop(a, slots0));
{
    take_drop_commute(slots1, a, b);
    take_drop_commute(slots0, a, b);
    take_take_min(slots1, a + b, dst);
    take_take_min(slots0, a + b, dst);
}

lem copy_result_preserve_after<T>(slots0: list<option<T>>, src: usize, dst: usize, len: usize, slots1: list<option<T>>, a: usize, b: usize)
    req copy_result(slots0, src, dst, len, slots1) == true &*&
        0 <= src &*& 0 <= dst &*& 0 <= len &*& 0 <= a &*& 0 <= b &*&
        (if dst < src && src < dst + len { src + len <= a } else { dst + len <= a });
    ens take(b, drop(a, slots1)) == take(b, drop(a, slots0));
{
    if dst < src && src < dst + len {
        drop_drop_add(slots1, src + len, a - (src + len));
        drop_drop_add(slots0, src + len, a - (src + len));
    } else {
        drop_drop_add(slots1, dst + len, a - (dst + len));
        drop_drop_add(slots0, dst + len, a - (dst + len));
    }
}

lem copy_result_copied<T>(slots0: list<option<T>>, src: usize, dst: usize, len: usize, slots1: list<option<T>>, a: usize, b: usize)
    req copy_result(slots0, src, dst, len, slots1) == true &*&
        0 <= src &*& 0 <= dst &*& 0 <= len &*&
        dst <= a &*& 0 <= b &*& a + b <= dst + len;
    ens take(b, drop(a, slots1)) == take(b, drop(src + (a - dst), slots0));
{
    let off = a - dst;
    drop_drop_add(slots1, dst, off);
    take_drop_commute(drop(dst, slots1), off, b);
    take_take_min(drop(dst, slots1), off + b, len);
    drop_drop_add(slots0, src, off);
    take_drop_commute(drop(src, slots0), off, b);
    take_take_min(drop(src, slots0), off + b, len);
}

lem take_drop_append_split<t>(xs: list<t>, a: i32, b1: i32, b2: i32)
    req 0 <= a &*& 0 <= b1 &*& 0 <= b2 &*& a + b1 + b2 <= length(xs);
    ens take(b1 + b2, drop(a, xs)) == append(take(b1, drop(a, xs)), take(b2, drop(a + b1, xs)));
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if a > 0 {
                take_drop_append_split(tl, a - 1, b1, b2);
            } else if b1 > 0 {
                take_drop_append_split(tl, 0, b1 - 1, b2);
            }
        }
    }
}

lem append_take_drop_eq<t>(xs: list<t>, n: i32)
    req 0 <= n &*& n <= length(xs);
    ens append(take(n, xs), drop(n, xs)) == xs;
{
    append_take_drop_n(xs, n);
}

fix all_eq<t>(xs: list<t>, v: t) -> bool {
    match xs {
        nil => true,
        cons(h, tl) => h == v && all_eq(tl, v)
    }
}

lem all_eq_take<t>(xs: list<t>, v: t, k: i32)
    req all_eq(xs, v) == true &*& 0 <= k;
    ens all_eq(take(k, xs), v) == true;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if k > 0 {
                all_eq_take(tl, v, k - 1);
            }
        }
    }
}

lem all_eq_drop<t>(xs: list<t>, v: t, k: i32)
    req all_eq(xs, v) == true &*& 0 <= k;
    ens all_eq(drop(k, xs), v) == true;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if k > 0 {
                all_eq_drop(tl, v, k - 1);
            }
        }
    }
}

lem all_eq_append<t>(xs: list<t>, ys: list<t>, v: t)
    req all_eq(xs, v) == true &*& all_eq(ys, v) == true;
    ens all_eq(append(xs, ys), v) == true;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            all_eq_append(tl, ys, v);
        }
    }
}

lem all_eq_same<t>(xs: list<t>, ys: list<t>, v: t)
    req all_eq(xs, v) == true &*& all_eq(ys, v) == true &*& length(xs) == length(ys);
    ens xs == ys;
{
    match xs {
        nil => {
            match ys { nil => {} cons(yh, yt) => {} }
        }
        cons(xh, xt) => {
            match ys {
                nil => {}
                cons(yh, yt) => {
                    all_eq_same(xt, yt, v);
                }
            }
        }
    }
}

lem all_eq_ring_slice<T>(slots: list<option<T>>, cap: usize, start: usize, len: usize, z: option<T>)
    req all_eq(slots, z) == true &*& length(slots) == cap &*&
        0 <= start &*& 0 <= len &*& len <= cap &*& (if cap == 0 { start == 0 } else { start < cap });
    ens all_eq(ring_slice(slots, cap, start, len), z) == true &*& length(ring_slice(slots, cap, start, len)) == len;
{
    if start <= cap - len {
        all_eq_drop(slots, z, start);
        all_eq_take(drop(start, slots), z, len);
        length_drop(start, slots);
        length_take(len, drop(start, slots));
    } else {
        all_eq_drop(slots, z, start);
        all_eq_take(drop(start, slots), z, cap - start);
        all_eq_take(slots, z, len - (cap - start));
        length_drop(start, slots);
        length_take(cap - start, drop(start, slots));
        length_take(len - (cap - start), slots);
        all_eq_append(take(cap - start, drop(start, slots)), take(len - (cap - start), slots), z);
    }
}

lem zst_array_at_lft__all_eq<T>(k: lifetime_t, ptr: *T, n: usize)
    req array_at_lft_::<T>(k, ptr, n, ?vs) &*& std::mem::size_of::<T>() == 0;
    ens array_at_lft_::<T>(k, ptr, n, vs) &*& all_eq(vs, of_u8s_::<T>(nil)) == true;
{
    open array_at_lft_(k, ptr, n, vs);
    if n > 0 {
        assert points_to_at_lft_(k, ptr, ?v);
        to_u8s__at_lft(ptr);
        assert array_at_lft_(k, ptr as *u8, 0, ?bs);
        match bs { nil => {} cons(bh, bt) => {} }
        from_u8s__at_lft(ptr);
        zst_array_at_lft__all_eq(k, ptr + 1, n - 1);
    }
    close array_at_lft_(k, ptr, n, vs);
}

lem length_map_eq<a, b>(f: fix(a, b), xs: list<a>)
    req true;
    ens length(map(f, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(h, tl) => {
            length_map_eq(f, tl);
        }
    }
}

lem zst_ring_valid_from_all_eq<T>(slots: list<option<T>>, cap: usize, head: usize, len: usize, elems: list<T>, z: option<T>)
    req all_eq(slots, z) == true &*& all_eq(map(some, elems), z) == true &*&
        length(slots) == cap &*& length(elems) == len &*&
        0 <= head &*& 0 <= len &*& len <= cap &*& (if cap == 0 { head == 0 } else { head < cap });
    ens ring_slots_valid(slots, cap, head, len, elems) == true;
{
    length_map_eq(some, elems);
    if head <= cap - len {
        all_eq_drop(slots, z, head);
        all_eq_take(drop(head, slots), z, len);
        length_drop(head, slots);
        length_take(len, drop(head, slots));
        all_eq_same(take(len, drop(head, slots)), map(some, elems), z);
    } else {
        let hl = cap - head;
        let tl = len - hl;
        all_eq_drop(slots, z, head);
        all_eq_take(drop(head, slots), z, hl);
        all_eq_take(slots, z, tl);
        length_drop(head, slots);
        length_take(hl, drop(head, slots));
        length_take(tl, slots);
        map_take(some, hl, elems);
        map_drop(some, hl, elems);
        all_eq_take(map(some, elems), z, hl);
        all_eq_drop(map(some, elems), z, hl);
        length_take(hl, map(some, elems));
        length_drop(hl, map(some, elems));
        all_eq_same(take(hl, drop(head, slots)), take(hl, map(some, elems)), z);
        all_eq_same(take(tl, slots), drop(hl, map(some, elems)), z);
    }
}

lem take_append_exact<t>(xs: list<t>, ys: list<t>)
    req true;
    ens take(length(xs), append(xs, ys)) == xs;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            take_append_exact(tl, ys);
        }
    }
}

lem drop_append_exact<t>(xs: list<t>, ys: list<t>)
    req true;
    ens drop(length(xs), append(xs, ys)) == ys;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            drop_append_exact(tl, ys);
        }
    }
}

lem length_drop_exact<t>(n: i32, xs: list<t>)
    req 0 <= n &*& n <= length(xs);
    ens length(drop(n, xs)) == length(xs) - n;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if n > 0 {
                length_drop_exact(n - 1, tl);
            }
        }
    }
}

lem length_take_exact<t>(n: i32, xs: list<t>)
    req 0 <= n &*& n <= length(xs);
    ens length(take(n, xs)) == n;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if n > 0 {
                length_take_exact(n - 1, tl);
            }
        }
    }
}

lem shrink_to_arm2_ring_valid<T>(slots0: list<option<T>>, slots1: list<option<T>>, cap0: usize, target_cap: usize, head0: usize, dlen: usize, elems: list<T>)
    req ring_slots_valid(slots0, cap0, head0, dlen, elems) == true &*&
        copy_result_p(slots0, head0, 0, dlen, slots1) &*&
        0 <= head0 &*& head0 >= target_cap &*& 0 <= dlen &*& dlen <= target_cap &*&
        target_cap < cap0 &*& head0 + dlen <= cap0;
    ens ring_slots_valid(take(target_cap, slots1), target_cap, 0, dlen, elems) == true;
{
    open copy_result_p(slots0, head0, 0, dlen, slots1);
    take_take_min(slots1, dlen, target_cap);
}

lem shrink_to_arm3_ring_valid<T>(slots0: list<option<T>>, slots1: list<option<T>>, cap0: usize, target_cap: usize, head0: usize, dlen: usize, elems: list<T>)
    req ring_slots_valid(slots0, cap0, head0, dlen, elems) == true &*&
        copy_result_p(slots0, target_cap, 0, head0 + dlen - target_cap, slots1) &*&
        0 <= head0 &*& head0 < target_cap &*& 0 <= dlen &*& dlen <= target_cap &*&
        target_cap < cap0 &*& target_cap < head0 + dlen &*& head0 + dlen <= cap0;
    ens ring_slots_valid(take(target_cap, slots1), target_cap, head0, dlen, elems) == true;
{
    let hlen = target_cap - head0;
    let len = dlen - hlen;
    open copy_result_p(slots0, target_cap, 0, len, slots1);
    copy_result_preserve_after(slots0, target_cap, 0, len, slots1, head0, hlen);
    take_drop_commute(slots1, head0, hlen);
    take_take_min(drop(head0, slots1), hlen, hlen);
    take_take_min(drop(head0, slots0), hlen, dlen);
    map_take(some, hlen, elems);
    take_drop_append_split(slots0, head0, hlen, len);
    length_drop_exact(head0, slots0);
    length_take_exact(hlen, drop(head0, slots0));
    drop_append_exact(take(hlen, drop(head0, slots0)), take(len, drop(target_cap, slots0)));
    map_drop(some, hlen, elems);
    take_take_min(slots1, len, target_cap);
}

lem shrink_to_arm4_ring_valid<T>(slots0: list<option<T>>, slots1: list<option<T>>, cap0: usize, target_cap: usize, head0: usize, dlen: usize, elems: list<T>)
    req ring_slots_valid(slots0, cap0, head0, dlen, elems) == true &*&
        copy_result_p(slots0, head0, target_cap - (cap0 - head0), cap0 - head0, slots1) &*&
        0 <= head0 &*& head0 < cap0 &*& 0 <= dlen &*& dlen <= target_cap &*&
        target_cap < cap0 &*& cap0 < head0 + dlen;
    ens ring_slots_valid(take(target_cap, slots1), target_cap, target_cap - (cap0 - head0), dlen, elems) == true;
{
    let head_len = cap0 - head0;
    let new_head = target_cap - head_len;
    let tlen = dlen - head_len;
    open copy_result_p(slots0, head0, new_head, head_len, slots1);
    copy_result_preserve_before(slots0, head0, new_head, head_len, slots1, 0, tlen);
    take_drop_commute(slots1, new_head, head_len);
    take_take_min(drop(new_head, slots1), head_len, head_len);
    take_take_min(slots1, tlen, target_cap);
}

lem shrink_to_arm5_ring_valid<T>(slots0: list<option<T>>, cap0: usize, target_cap: usize, head0: usize, dlen: usize, elems: list<T>)
    req ring_slots_valid(slots0, cap0, head0, dlen, elems) == true &*&
        0 <= head0 &*& 0 < dlen &*& target_cap < cap0 &*& head0 + dlen <= target_cap;
    ens ring_slots_valid(take(target_cap, slots0), target_cap, head0, dlen, elems) == true;
{
    take_drop_commute(slots0, head0, target_cap - head0);
    take_take_min(drop(head0, slots0), dlen, target_cap - head0);
}

lem array_at_lft__join_exact<T>(k: lifetime_t, p: *T, n1: usize, n2: usize)
    req array_at_lft_::<T>(k, p, n1, ?vs1) &*& array_at_lft_::<T>(k, p + n1, n2, ?vs2) &*& 0 <= n1 &*& 0 <= n2;
    ens array_at_lft_::<T>(k, p, n1 + n2, append(vs1, vs2)) &*&
        length(vs1) == n1 &*& length(vs2) == n2 &*& length(append(vs1, vs2)) == n1 + n2;
{
    open array_at_lft_(k, p, n1, vs1);
    if n1 == 0 {
        array_at_lft__inv();
    } else {
        array_at_lft__join_exact(k, p + 1, n1 - 1, n2);
        close array_at_lft_(k, p, n1 + n2, append(vs1, vs2));
    }
}

lem array_at_lft__split_exact<T>(k: lifetime_t, p: *T, n1: usize, n2: usize)
    req array_at_lft_::<T>(k, p, n1 + n2, ?vs) &*& 0 <= n1 &*& 0 <= n2;
    ens array_at_lft_::<T>(k, p, n1, take(n1, vs)) &*& array_at_lft_::<T>(k, p + n1, n2, drop(n1, vs));
{
    if n1 == 0 {
        close array_at_lft_(k, p, 0, nil);
    } else {
        open array_at_lft_(k, p, n1 + n2, vs);
        array_at_lft__split_exact(k, p + 1, n1 - 1, n2);
        close array_at_lft_(k, p, n1, take(n1, vs));
    }
}

lem array_join_exact<T>(p: *T, n1: usize, n2: usize)
    req [?f]p[..n1] |-> ?vs1 &*& [f](p + n1)[..n2] |-> ?vs2 &*& 0 <= n1 &*& 0 <= n2;
    ens [f]p[..n1 + n2] |-> append(vs1, vs2);
{
    open [f]array(p, n1, vs1);
    if n1 > 0 {
        array_join_exact(p + 1, n1 - 1, n2);
        close [f]array(p, n1 + n2, append(vs1, vs2));
    }
}

lem ptr_add_aligned_list<T>(p: *T, xs: list<i32>)
    req 0 <= p as usize &*& p as usize % std::mem::align_of::<T>() == 0;
    ens (p + length(xs)) as usize % std::mem::align_of::<T>() == 0;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            size_align::<T>();
            std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            let a = std::mem::align_of::<T>();
            let s = std::mem::size_of::<T>();
            ptr_add_aligned_list(p, tl);
            mul_mono_l(0, length(tl), s);
            div_rem_nonneg((p + length(tl)) as usize, a);
            div_rem_nonneg(s, a);
            div_rem_nonneg_unique((p + length(xs)) as usize, a, (p + length(tl)) as usize / a + s / a, 0);
        }
    }
}

lem ptr_add_aligned<T>(p: *T, n: usize)
    req 0 <= p as usize &*& p as usize % std::mem::align_of::<T>() == 0 &*& 0 <= n;
    ens (p + n) as usize % std::mem::align_of::<T>() == 0;
{
    let xs = repeat(nat_of_int(n), 0);
    length_repeat(nat_of_int(n), 0);
    ptr_add_aligned_list(p, xs);
}

pred hide_array_at_lft_<T>(k: lifetime_t, p: *T, n: usize, vs: list<option<T>>) =
    array_at_lft_::<T>(k, p, n, vs);
pred hide_array_at_lft<T>(k: lifetime_t, p: *T, n: usize, vs: list<T>) =
    array_at_lft::<T>(k, p, n, vs);

lem ring_valid_to_all_eq_elems<T>(slots: list<option<T>>, cap: usize, head: usize, len: usize, elems: list<T>, z: option<T>)
    req ring_slots_valid(slots, cap, head, len, elems) == true &*& all_eq(slots, z) == true &*&
        0 <= head &*& 0 <= len &*& len <= cap &*& (if cap == 0 { head == 0 } else { head < cap });
    ens all_eq(map(some, elems), z) == true;
{
    if head <= cap - len {
        all_eq_drop(slots, z, head);
        all_eq_take(drop(head, slots), z, len);
    } else {
        let hl = cap - head;
        let tl = len - hl;
        all_eq_drop(slots, z, head);
        all_eq_take(drop(head, slots), z, hl);
        all_eq_take(slots, z, tl);
        all_eq_append(map(some, take(hl, elems)), map(some, drop(hl, elems)), z);
        map_append_eq(some, take(hl, elems), drop(hl, elems));
        append_take_drop_eq(elems, hl);
    }
}

lem ring_slots_valid_to_slice<T>(slots: list<option<T>>, cap: usize, head: usize, len: usize, elems: list<T>)
    req ring_slots_valid(slots, cap, head, len, elems) == true &*&
        0 <= head &*& 0 <= len &*& len <= cap &*& (if cap == 0 { head == 0 } else { head < cap });
    ens ring_slice(slots, cap, head, len) == map(some, elems);
{
    if head <= cap - len {
    } else {
        let hl = cap - head;
        map_append_eq(some, take(hl, elems), drop(hl, elems));
        append_take_drop_eq(elems, hl);
    }
}

lem ring_slice_to_slots_valid<T>(slots: list<option<T>>, cap: usize, head: usize, len: usize, elems: list<T>)
    req length(slots) == cap &*& length(elems) == len &*&
        0 <= head &*& 0 <= len &*& len <= cap &*& (if cap == 0 { head == 0 } else { head < cap }) &*&
        ring_slice(slots, cap, head, len) == map(some, elems);
    ens ring_slots_valid(slots, cap, head, len, elems) == true;
{
    if head <= cap - len {
    } else {
        let hl = cap - head;
        let tl = len - hl;
        let s1 = take(hl, drop(head, slots));
        let s2 = take(tl, slots);
        length_drop(head, slots);
        length_take(hl, drop(head, slots));
        length_take(tl, slots);
        take_append_exact(s1, s2);
        drop_append_exact(s1, s2);
        map_take(some, hl, elems);
        map_drop(some, hl, elems);
    }
}

lem ring_slice_length<T>(slots: list<option<T>>, cap: usize, start: usize, len: usize)
    req length(slots) == cap &*& 0 <= start &*& 0 <= len &*& len <= cap &*&
        (if cap == 0 { start == 0 } else { start < cap });
    ens length(ring_slice(slots, cap, start, len)) == len;
{
    if start <= cap - len {
        length_drop(start, slots);
        length_take(len, drop(start, slots));
    } else {
        let hl = cap - start;
        let tl = len - hl;
        length_drop(start, slots);
        length_take(hl, drop(start, slots));
        length_take(tl, slots);
        length_append(take(hl, drop(start, slots)), take(tl, slots));
    }
}

lem ring_slice_split<T>(slots: list<option<T>>, cap: usize, start: usize, n1: usize, n2: usize)
    req length(slots) == cap &*& 0 <= start &*& 0 <= n1 &*& 0 <= n2 &*& n1 + n2 <= cap &*&
        (if cap == 0 { start == 0 } else { start < cap });
    ens ring_slice(slots, cap, start, n1 + n2) ==
        append(ring_slice(slots, cap, start, n1), ring_slice(slots, cap, wrap_idx_val(start + n1, cap), n2));
{
    let mid = wrap_idx_val(start + n1, cap);
    if start + n1 + n2 <= cap {
        if n2 == 0 {
            append_nil(ring_slice(slots, cap, start, n1));
        } else {
            take_drop_append_split(slots, start, n1, n2);
        }
    } else if start + n1 <= cap {
        if start + n1 == cap {
            // mid == 0, n1 == cap - start
        } else {
            let r = cap - (start + n1);
            take_drop_append_split(slots, start, n1, r);
            append_assoc(take(n1, drop(start, slots)), take(r, drop(start + n1, slots)), take(n2 - r, slots));
        }
    } else {
        let hl = cap - start;
        let t1 = n1 - hl;
        take_drop_append_split(slots, 0, t1, n2);
        append_assoc(take(hl, drop(start, slots)), take(t1, slots), take(n2, drop(t1, slots)));
    }
}

fix ring_dist(a: usize, b: usize, cap: usize) -> usize {
    if a >= b {
        if a - b <= cap - (a - b) { a - b } else { cap - (a - b) }
    } else {
        if b - a <= cap - (b - a) { b - a } else { cap - (b - a) }
    }
}

fix ranges_disjoint(a: usize, la: usize, b: usize, lb: usize) -> bool {
    la == 0 || lb == 0 || a + la <= b || b + lb <= a
}

fix in_arc_disjoint(cap: usize, a: usize, la: usize, arc_start: usize, arc_len: usize) -> bool {
    if arc_start + arc_len <= cap {
        ranges_disjoint(a, la, arc_start, arc_len)
    } else {
        ranges_disjoint(a, la, arc_start, cap - arc_start) &&
        ranges_disjoint(a, la, 0, arc_len - (cap - arc_start))
    }
}

fix ring_arcs_disjoint(cap: usize, s1: usize, l1: usize, s2: usize, l2: usize) -> bool {
    if s1 + l1 <= cap {
        in_arc_disjoint(cap, s1, l1, s2, l2)
    } else {
        in_arc_disjoint(cap, s1, cap - s1, s2, l2) &&
        in_arc_disjoint(cap, 0, l1 - (cap - s1), s2, l2)
    }
}

pred ring_disjoint_pred(cap: usize, ks: usize, kl: usize, arc_s: usize, arc_l: usize) =
    ring_arcs_disjoint(cap, ks, kl, arc_s, arc_l) == true;
pred wrap_copy_keep(k: lifetime_t, ks: usize, kl: usize) = true;

lem copy_preserves_range<T>(slots0: list<option<T>>, cap: usize, s: usize, d: usize, n: usize, slots1: list<option<T>>, a: usize, la: usize)
    req copy_result(slots0, s, d, n, slots1) == true &*& length(slots0) == cap &*&
        0 <= s &*& 0 <= d &*& 0 <= n &*& s + n <= cap &*& d + n <= cap &*&
        0 <= a &*& 0 <= la &*& a + la <= cap &*&
        ranges_disjoint(a, la, s, n) == true &*&
        ranges_disjoint(a, la, d, n) == true;
    ens take(la, drop(a, slots1)) == take(la, drop(a, slots0));
{
    if la == 0 || n == 0 {
        if la == 0 {
        } else {
            copy_result_preserve_before(slots0, s, d, 0, slots1, 0, 0);
            if a + la <= d {
                copy_result_preserve_before(slots0, s, d, n, slots1, a, la);
            } else if d <= a {
                copy_result_preserve_after(slots0, s, d, n, slots1, a, la);
            } else {
                // a < d < a + la, n == 0: split at d
                copy_result_preserve_before(slots0, s, d, 0, slots1, a, d - a);
                copy_result_preserve_after(slots0, s, d, 0, slots1, d, a + la - d);
                take_drop_append_split(slots0, a, d - a, a + la - d);
                take_drop_append_split(slots1, a, d - a, a + la - d);
            }
        }
    } else if a + la <= d {
        copy_result_preserve_before(slots0, s, d, n, slots1, a, la);
    } else {
        // d + n <= a, and if d < s < d + n then also s + n <= a (since a + la <= s impossible because a >= d + n > s)
        copy_result_preserve_after(slots0, s, d, n, slots1, a, la);
    }
}

lem copy_preserves_ring_slice<T>(slots0: list<option<T>>, cap: usize, s: usize, d: usize, n: usize, slots1: list<option<T>>, ks: usize, kl: usize)
    req copy_result(slots0, s, d, n, slots1) == true &*& length(slots0) == cap &*&
        0 <= s &*& 0 <= d &*& 0 <= n &*& s + n <= cap &*& d + n <= cap &*&
        0 <= ks &*& 0 <= kl &*& kl <= cap &*& (if cap == 0 { ks == 0 } else { ks < cap }) &*&
        ring_arcs_disjoint(cap, ks, kl, s, n) == true &*&
        ring_arcs_disjoint(cap, ks, kl, d, n) == true;
    ens ring_slice(slots1, cap, ks, kl) == ring_slice(slots0, cap, ks, kl);
{
    if ks + kl <= cap {
        copy_preserves_range(slots0, cap, s, d, n, slots1, ks, kl);
    } else {
        let hl = cap - ks;
        let tl = kl - hl;
        copy_preserves_range(slots0, cap, s, d, n, slots1, ks, hl);
        copy_preserves_range(slots0, cap, s, d, n, slots1, 0, tl);
    }
}

lem wrap_sub_non_zst(a: usize, b: usize, cap: usize)
    req 0 <= a &*& a < cap &*& 0 <= b &*& b <= cap &*& cap <= isize::MAX;
    ens wrap_sub_val(a, b, cap) == (if a >= b { a - b } else { a + cap - b });
{
}

lem ring_arcs_disjoint_sub_lin(cap: usize, ks: usize, kl: usize, arc_s: usize, arc_l: usize, s: usize, n: usize)
    req 0 <= ks &*& 0 <= kl &*& kl <= cap &*& (if cap == 0 { ks == 0 } else { ks < cap }) &*&
        0 <= arc_s &*& 0 <= arc_l &*& arc_l <= cap &*& (if cap == 0 { arc_s == 0 } else { arc_s < cap }) &*&
        0 <= s &*& 0 <= n &*& s + n <= cap &*&
        ring_arcs_disjoint(cap, ks, kl, arc_s, arc_l) == true &*&
        (if arc_s + arc_l <= cap {
            arc_s <= s && s + n <= arc_s + arc_l
        } else {
            (arc_s <= s && s + n <= cap) || (0 <= s && s + n <= arc_l - (cap - arc_s))
        });
    ens ring_arcs_disjoint(cap, ks, kl, s, n) == true;
{
}

lem wrap_copy_arm_fft<T>(slots0: list<option<T>>, slots_m: list<option<T>>, slots1: list<option<T>>, cap: usize, src: usize, dst: usize, len: usize, ks: usize, kl: usize)
    req length(slots0) == cap &*& 0 < len &*& len <= cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src + len <= cap &*& cap - dst < len &*&
        (if dst >= src { dst - src } else { dst + cap - src }) >= len &*&
        ring_dist(src, dst, cap) + len <= cap &*&
        0 <= ks &*& 0 <= kl &*& kl <= cap &*& ks < cap &*&
        ring_disjoint_pred(cap, ks, kl, src, len) &*&
        ring_disjoint_pred(cap, ks, kl, dst, len) &*&
        copy_result_p(slots0, src, dst, cap - dst, slots_m) &*&
        copy_result_p(slots_m, src + (cap - dst), 0, len - (cap - dst), slots1);
    ens ring_slice(slots1, cap, dst, len) == ring_slice(slots0, cap, src, len) &*&
        ring_slice(slots1, cap, ks, kl) == ring_slice(slots0, cap, ks, kl);
{
    open ring_disjoint_pred(cap, ks, kl, src, len);
    open ring_disjoint_pred(cap, ks, kl, dst, len);
    let dp = cap - dst;
    open copy_result_p(slots0, src, dst, dp, slots_m);
    open copy_result_p(slots_m, src + dp, 0, len - dp, slots1);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, src, dp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, dst, dp);
    copy_preserves_ring_slice(slots0, cap, src, dst, dp, slots_m, ks, kl);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, src + dp, len - dp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, 0, len - dp);
    copy_preserves_ring_slice(slots_m, cap, src + dp, 0, len - dp, slots1, ks, kl);
    copy_result_preserve_before(slots0, src, dst, dp, slots_m, src + dp, len - dp);
    copy_result_preserve_after(slots_m, src + dp, 0, len - dp, slots1, dst, dp);
    take_drop_append_split(slots0, src, dp, len - dp);
}

lem wrap_copy_arm_tft<T>(slots0: list<option<T>>, slots_m: list<option<T>>, slots1: list<option<T>>, cap: usize, src: usize, dst: usize, len: usize, ks: usize, kl: usize)
    req length(slots0) == cap &*& 0 < len &*& len <= cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        src + len <= cap &*& cap - dst < len &*&
        (if dst >= src { dst - src } else { dst + cap - src }) < len &*&
        ring_dist(src, dst, cap) + len <= cap &*&
        0 <= ks &*& 0 <= kl &*& kl <= cap &*& ks < cap &*&
        ring_disjoint_pred(cap, ks, kl, src, len) &*&
        ring_disjoint_pred(cap, ks, kl, dst, len) &*&
        copy_result_p(slots0, src + (cap - dst), 0, len - (cap - dst), slots_m) &*&
        copy_result_p(slots_m, src, dst, cap - dst, slots1);
    ens ring_slice(slots1, cap, dst, len) == ring_slice(slots0, cap, src, len) &*&
        ring_slice(slots1, cap, ks, kl) == ring_slice(slots0, cap, ks, kl);
{
    open ring_disjoint_pred(cap, ks, kl, src, len);
    open ring_disjoint_pred(cap, ks, kl, dst, len);
    let dp = cap - dst;
    open copy_result_p(slots0, src + dp, 0, len - dp, slots_m);
    open copy_result_p(slots_m, src, dst, dp, slots1);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, src + dp, len - dp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, 0, len - dp);
    copy_preserves_ring_slice(slots0, cap, src + dp, 0, len - dp, slots_m, ks, kl);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, src, dp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, dst, dp);
    copy_preserves_ring_slice(slots_m, cap, src, dst, dp, slots1, ks, kl);
    copy_result_preserve_after(slots0, src + dp, 0, len - dp, slots_m, src, dp);
    copy_result_preserve_before(slots_m, src, dst, dp, slots1, 0, len - dp);
    take_drop_append_split(slots0, src, dp, len - dp);
}

lem wrap_copy_arm_ftf<T>(slots0: list<option<T>>, slots_m: list<option<T>>, slots1: list<option<T>>, cap: usize, src: usize, dst: usize, len: usize, ks: usize, kl: usize)
    req length(slots0) == cap &*& 0 < len &*& len <= cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        cap - src < len &*& dst + len <= cap &*&
        (if dst >= src { dst - src } else { dst + cap - src }) >= len &*&
        ring_dist(src, dst, cap) + len <= cap &*&
        0 <= ks &*& 0 <= kl &*& kl <= cap &*& ks < cap &*&
        ring_disjoint_pred(cap, ks, kl, src, len) &*&
        ring_disjoint_pred(cap, ks, kl, dst, len) &*&
        copy_result_p(slots0, src, dst, cap - src, slots_m) &*&
        copy_result_p(slots_m, 0, dst + (cap - src), len - (cap - src), slots1);
    ens ring_slice(slots1, cap, dst, len) == ring_slice(slots0, cap, src, len) &*&
        ring_slice(slots1, cap, ks, kl) == ring_slice(slots0, cap, ks, kl);
{
    open ring_disjoint_pred(cap, ks, kl, src, len);
    open ring_disjoint_pred(cap, ks, kl, dst, len);
    let sp = cap - src;
    open copy_result_p(slots0, src, dst, sp, slots_m);
    open copy_result_p(slots_m, 0, dst + sp, len - sp, slots1);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, src, sp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, dst, sp);
    copy_preserves_ring_slice(slots0, cap, src, dst, sp, slots_m, ks, kl);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, 0, len - sp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, dst + sp, len - sp);
    copy_preserves_ring_slice(slots_m, cap, 0, dst + sp, len - sp, slots1, ks, kl);
    copy_result_preserve_before(slots0, src, dst, sp, slots_m, 0, len - sp);
    copy_result_preserve_before(slots_m, 0, dst + sp, len - sp, slots1, dst, sp);
    take_drop_append_split(slots1, dst, sp, len - sp);
}

lem wrap_copy_arm_ttf<T>(slots0: list<option<T>>, slots_m: list<option<T>>, slots1: list<option<T>>, cap: usize, src: usize, dst: usize, len: usize, ks: usize, kl: usize)
    req length(slots0) == cap &*& 0 < len &*& len <= cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        cap - src < len &*& dst + len <= cap &*&
        (if dst >= src { dst - src } else { dst + cap - src }) < len &*&
        ring_dist(src, dst, cap) + len <= cap &*&
        0 <= ks &*& 0 <= kl &*& kl <= cap &*& ks < cap &*&
        ring_disjoint_pred(cap, ks, kl, src, len) &*&
        ring_disjoint_pred(cap, ks, kl, dst, len) &*&
        copy_result_p(slots0, 0, dst + (cap - src), len - (cap - src), slots_m) &*&
        copy_result_p(slots_m, src, dst, cap - src, slots1);
    ens ring_slice(slots1, cap, dst, len) == ring_slice(slots0, cap, src, len) &*&
        ring_slice(slots1, cap, ks, kl) == ring_slice(slots0, cap, ks, kl);
{
    open ring_disjoint_pred(cap, ks, kl, src, len);
    open ring_disjoint_pred(cap, ks, kl, dst, len);
    let sp = cap - src;
    open copy_result_p(slots0, 0, dst + sp, len - sp, slots_m);
    open copy_result_p(slots_m, src, dst, sp, slots1);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, 0, len - sp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, dst + sp, len - sp);
    copy_preserves_ring_slice(slots0, cap, 0, dst + sp, len - sp, slots_m, ks, kl);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, src, sp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, dst, sp);
    copy_preserves_ring_slice(slots_m, cap, src, dst, sp, slots1, ks, kl);
    copy_result_preserve_after(slots0, 0, dst + sp, len - sp, slots_m, src, sp);
    copy_result_preserve_after(slots_m, src, dst, sp, slots1, dst + sp, len - sp);
    take_drop_append_split(slots1, dst, sp, len - sp);
}

lem wrap_copy_arm_ftt<T>(slots0: list<option<T>>, slots_m1: list<option<T>>, slots_m2: list<option<T>>, slots1: list<option<T>>, cap: usize, src: usize, dst: usize, len: usize, ks: usize, kl: usize)
    req length(slots0) == cap &*& 0 < len &*& len <= cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        cap - src < len &*& cap - dst < len &*& cap - dst > cap - src &*&
        (if dst >= src { dst - src } else { dst + cap - src }) >= len &*&
        ring_dist(src, dst, cap) + len <= cap &*&
        0 <= ks &*& 0 <= kl &*& kl <= cap &*& ks < cap &*&
        ring_disjoint_pred(cap, ks, kl, src, len) &*&
        ring_disjoint_pred(cap, ks, kl, dst, len) &*&
        copy_result_p(slots0, src, dst, cap - src, slots_m1) &*&
        copy_result_p(slots_m1, 0, dst + (cap - src), (cap - dst) - (cap - src), slots_m2) &*&
        copy_result_p(slots_m2, (cap - dst) - (cap - src), 0, len - (cap - dst), slots1);
    ens ring_slice(slots1, cap, dst, len) == ring_slice(slots0, cap, src, len) &*&
        ring_slice(slots1, cap, ks, kl) == ring_slice(slots0, cap, ks, kl);
{
    open ring_disjoint_pred(cap, ks, kl, src, len);
    open ring_disjoint_pred(cap, ks, kl, dst, len);
    let sp = cap - src;
    let dp = cap - dst;
    let delta = dp - sp;
    open copy_result_p(slots0, src, dst, sp, slots_m1);
    open copy_result_p(slots_m1, 0, dst + sp, delta, slots_m2);
    open copy_result_p(slots_m2, delta, 0, len - dp, slots1);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, src, sp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, dst, sp);
    copy_preserves_ring_slice(slots0, cap, src, dst, sp, slots_m1, ks, kl);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, 0, delta);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, dst + sp, delta);
    copy_preserves_ring_slice(slots_m1, cap, 0, dst + sp, delta, slots_m2, ks, kl);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, delta, len - dp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, 0, len - dp);
    copy_preserves_ring_slice(slots_m2, cap, delta, 0, len - dp, slots1, ks, kl);
    copy_result_preserve_before(slots0, src, dst, sp, slots_m1, 0, delta);
    copy_result_preserve_before(slots0, src, dst, sp, slots_m1, delta, len - dp);
    copy_result_preserve_before(slots_m1, 0, dst + sp, delta, slots_m2, dst, sp);
    copy_result_preserve_before(slots_m1, 0, dst + sp, delta, slots_m2, delta, len - dp);
    copy_result_preserve_after(slots_m2, delta, 0, len - dp, slots1, dst, sp);
    copy_result_preserve_after(slots_m2, delta, 0, len - dp, slots1, dst + sp, delta);
    take_drop_append_split(slots1, dst, sp, delta);
    take_drop_append_split(slots0, 0, delta, len - dp);
    append_assoc(take(sp, drop(src, slots0)), take(delta, slots0), take(len - dp, drop(delta, slots0)));
}

lem wrap_copy_arm_ttt<T>(slots0: list<option<T>>, slots_m1: list<option<T>>, slots_m2: list<option<T>>, slots1: list<option<T>>, cap: usize, src: usize, dst: usize, len: usize, ks: usize, kl: usize)
    req length(slots0) == cap &*& 0 < len &*& len <= cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        cap - src < len &*& cap - dst < len &*& cap - src > cap - dst &*&
        (if dst >= src { dst - src } else { dst + cap - src }) < len &*&
        ring_dist(src, dst, cap) + len <= cap &*&
        0 <= ks &*& 0 <= kl &*& kl <= cap &*& ks < cap &*&
        ring_disjoint_pred(cap, ks, kl, src, len) &*&
        ring_disjoint_pred(cap, ks, kl, dst, len) &*&
        copy_result_p(slots0, 0, (cap - src) - (cap - dst), len - (cap - src), slots_m1) &*&
        copy_result_p(slots_m1, cap - ((cap - src) - (cap - dst)), 0, (cap - src) - (cap - dst), slots_m2) &*&
        copy_result_p(slots_m2, src, dst, cap - dst, slots1);
    ens ring_slice(slots1, cap, dst, len) == ring_slice(slots0, cap, src, len) &*&
        ring_slice(slots1, cap, ks, kl) == ring_slice(slots0, cap, ks, kl);
{
    open ring_disjoint_pred(cap, ks, kl, src, len);
    open ring_disjoint_pred(cap, ks, kl, dst, len);
    let sp = cap - src;
    let dp = cap - dst;
    let delta = sp - dp;
    open copy_result_p(slots0, 0, delta, len - sp, slots_m1);
    open copy_result_p(slots_m1, cap - delta, 0, delta, slots_m2);
    open copy_result_p(slots_m2, src, dst, dp, slots1);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, 0, len - sp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, delta, len - sp);
    copy_preserves_ring_slice(slots0, cap, 0, delta, len - sp, slots_m1, ks, kl);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, cap - delta, delta);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, 0, delta);
    copy_preserves_ring_slice(slots_m1, cap, cap - delta, 0, delta, slots_m2, ks, kl);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, src, len, src, dp);
    ring_arcs_disjoint_sub_lin(cap, ks, kl, dst, len, dst, dp);
    copy_preserves_ring_slice(slots_m2, cap, src, dst, dp, slots1, ks, kl);
    copy_result_preserve_after(slots0, 0, delta, len - sp, slots_m1, cap - delta, delta);
    copy_result_preserve_after(slots0, 0, delta, len - sp, slots_m1, src, dp);
    copy_result_preserve_after(slots_m1, cap - delta, 0, delta, slots_m2, delta, len - sp);
    copy_result_preserve_after(slots_m1, cap - delta, 0, delta, slots_m2, src, dp);
    copy_result_preserve_before(slots_m2, src, dst, dp, slots1, 0, delta);
    copy_result_preserve_before(slots_m2, src, dst, dp, slots1, delta, len - sp);
    take_drop_append_split(slots1, 0, delta, len - sp);
    take_drop_append_split(slots0, src, dp, delta);
    append_assoc(take(dp, drop(src, slots0)), take(delta, drop(cap - delta, slots0)), take(len - sp, slots0));
}

lem drop_cons_nth<t>(idx: i32, xs: list<t>)
    req 0 <= idx &*& idx < length(xs);
    ens drop(idx, xs) == cons(nth(idx, xs), drop(idx + 1, xs));
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if idx > 0 {
                drop_cons_nth(idx - 1, tl);
            }
        }
    }
}

lem array_at_lft__ptr_within_limits<T>(k: lifetime_t, p: *T, cap: usize, idx: usize)
    req array_at_lft_::<T>(k, p, cap, ?slots) &*& 0 <= idx &*& idx <= cap;
    ens array_at_lft_::<T>(k, p, cap, slots) &*& pointer_within_limits(p + idx) == true;
{
    array_at_lft__split_exact(k, p, idx, cap - idx);
    array_at_lft__inv();
    array_at_lft__join_exact(k, p, idx, cap - idx);
    append_take_drop_eq(slots, idx);
}

lem array_at_lft__extract_slot<T>(k: lifetime_t, p: *T, cap: usize, idx: usize)
    req array_at_lft_::<T>(k, p, cap, ?slots) &*& 0 <= idx &*& idx < cap;
    ens array_at_lft_::<T>(k, p, idx, take(idx, slots)) &*&
        points_to_at_lft_(k, p + idx, nth(idx, slots)) &*&
        array_at_lft_::<T>(k, p + idx + 1, cap - idx - 1, drop(idx + 1, slots)) &*&
        length(slots) == cap &*&
        length(take(idx, slots)) == idx &*&
        length(drop(idx + 1, slots)) == cap - idx - 1 &*&
        append(take(idx, slots), cons(nth(idx, slots), drop(idx + 1, slots))) == slots;
{
    array_at_lft__inv();
    array_at_lft__split_exact(k, p, idx, cap - idx);
    drop_cons_nth(idx, slots);
    append_take_drop_eq(slots, idx);
    length_take_exact(idx, slots);
    length_drop_exact(idx + 1, slots);
    open array_at_lft_(k, p + idx, cap - idx, drop(idx, slots));
}

lem array_at_lft__replace_slot<T>(k: lifetime_t, p: *T, cap: usize, idx: usize)
    req array_at_lft_::<T>(k, p, idx, ?s_left) &*&
        points_to_at_lft_(k, p + idx, ?v1) &*&
        array_at_lft_::<T>(k, p + idx + 1, cap - idx - 1, ?s_right) &*&
        0 <= idx &*& idx < cap;
    ens array_at_lft_::<T>(k, p, cap, append(s_left, cons(v1, s_right))) &*&
        length(s_left) == idx &*&
        length(s_right) == cap - idx - 1 &*&
        length(append(s_left, cons(v1, s_right))) == cap;
{
    array_at_lft__inv();
    close array_at_lft_(k, p + idx, cap - idx, cons(v1, s_right));
    array_at_lft__join_exact(k, p, idx, cap - idx);
}

lem all_eq_rv_to_all_eq<t>(xs: list<t>, v: t)
    req raw_vec::all_eq_rv(xs, v) == true;
    ens all_eq(xs, v) == true;
{
    match xs {
        nil => {}
        cons(h, tl) => { all_eq_rv_to_all_eq(tl, v); }
    }
}

lem all_eq_to_all_eq_rv<t>(xs: list<t>, v: t)
    req all_eq(xs, v) == true;
    ens raw_vec::all_eq_rv(xs, v) == true;
{
    match xs {
        nil => {}
        cons(h, tl) => { all_eq_to_all_eq_rv(tl, v); }
    }
}

pred hide_buf_mem<T>(k: lifetime_t, p: *T, cap: usize, slots: list<option<T>>) =
    raw_vec::buf_mem::<T>(k, p, cap, slots);

pred buf_mem_hole<T>(k: lifetime_t, p: *T, cap: usize, idx: usize, s_left: list<option<T>>, s_right: list<option<T>>) =
    0 <= cap &*& cap <= usize::MAX &*&
    pointer_within_limits(p) == true &*&
    p as usize % std::mem::align_of::<T>() == 0 &*&
    0 <= idx &*& idx < cap &*&
    length(s_left) == idx &*&
    length(s_right) == cap - idx - 1 &*&
    if std::mem::size_of::<T>() == 0 {
        raw_vec::all_eq_rv(s_left, of_u8s_::<T>(nil)) == true &*&
        raw_vec::all_eq_rv(s_right, of_u8s_::<T>(nil)) == true
    } else {
        array_at_lft_::<T>(k, p, idx, s_left) &*&
        array_at_lft_::<T>(k, p + idx + 1, cap - idx - 1, s_right)
    };

lem buf_mem_ptr_within_limits<T>(k: lifetime_t, p: *T, cap: usize, idx: usize)
    req raw_vec::buf_mem::<T>(k, p, cap, ?slots) &*& 0 <= idx &*& idx <= cap;
    ens raw_vec::buf_mem::<T>(k, p, cap, slots) &*& pointer_within_limits(p + idx) == true;
{
    open raw_vec::buf_mem::<T>(k, p, cap, slots);
    if std::mem::size_of::<T>() != 0 {
        array_at_lft__ptr_within_limits(k, p, cap, idx);
    }
    close raw_vec::buf_mem::<T>(k, p, cap, slots);
}

lem buf_mem_extract_slot<T>(k: lifetime_t, p: *T, cap: usize, idx: usize)
    req raw_vec::buf_mem::<T>(k, p, cap, ?slots) &*& 0 <= idx &*& idx < cap;
    ens buf_mem_hole::<T>(k, p, cap, idx, take(idx, slots), drop(idx + 1, slots)) &*&
        points_to_at_lft_(k, p + idx, nth(idx, slots)) &*&
        length(slots) == cap &*&
        length(take(idx, slots)) == idx &*&
        length(drop(idx + 1, slots)) == cap - idx - 1 &*&
        append(take(idx, slots), cons(nth(idx, slots), drop(idx + 1, slots))) == slots;
{
    open raw_vec::buf_mem::<T>(k, p, cap, slots);
    if std::mem::size_of::<T>() == 0 {
        let z = of_u8s_::<T>(nil);
        drop_cons_nth(idx, slots);
        append_take_drop_eq(slots, idx);
        length_take_exact(idx, slots);
        length_drop_exact(idx + 1, slots);
        raw_vec::all_eq_rv_take(slots, z, idx);
        zst_all_eq_rv_drop(slots, z, idx + 1);
        zst_all_eq_rv_nth(slots, z, idx);
        close array_at_lft_::<u8>(k, (p + idx) as *u8, 0, nil);
        from_u8s__at_lft::<T>(p + idx);
        close buf_mem_hole::<T>(k, p, cap, idx, take(idx, slots), drop(idx + 1, slots));
    } else {
        array_at_lft__extract_slot(k, p, cap, idx);
        close buf_mem_hole::<T>(k, p, cap, idx, take(idx, slots), drop(idx + 1, slots));
    }
}

lem buf_mem_replace_slot<T>(k: lifetime_t, p: *T, cap: usize, idx: usize)
    req buf_mem_hole::<T>(k, p, cap, idx, ?s_left, ?s_right) &*&
        points_to_at_lft_(k, p + idx, ?v1);
    ens raw_vec::buf_mem::<T>(k, p, cap, append(s_left, cons(v1, s_right))) &*&
        length(s_left) == idx &*&
        length(s_right) == cap - idx - 1 &*&
        length(append(s_left, cons(v1, s_right))) == cap;
{
    open buf_mem_hole::<T>(k, p, cap, idx, s_left, s_right);
    if std::mem::size_of::<T>() == 0 {
        to_u8s__at_lft::<T>(p + idx);
        assert array_at_lft_::<u8>(k, (p + idx) as *u8, 0, ?bs);
        open array_at_lft_::<u8>(k, (p + idx) as *u8, 0, bs);
        let z = of_u8s_::<T>(nil);
        zst_all_eq_rv_append(s_left, cons(v1, s_right), z);
        length_append(s_left, cons(v1, s_right));
        close raw_vec::buf_mem::<T>(k, p, cap, append(s_left, cons(v1, s_right)));
    } else {
        array_at_lft__replace_slot(k, p, cap, idx);
        close raw_vec::buf_mem::<T>(k, p, cap, append(s_left, cons(v1, s_right)));
    }
}

lem linear_slice_replace_disjoint<t>(s_left: list<t>, v0: t, v1: t, s_right: list<t>, idx: usize, a: usize, la: usize)
    req length(s_left) == idx &*& 0 <= idx &*& 0 <= a &*& 0 <= la &*&
        a + la <= idx + 1 + length(s_right) &*&
        ranges_disjoint(a, la, idx, 1) == true;
    ens take(la, drop(a, append(s_left, cons(v1, s_right)))) == take(la, drop(a, append(s_left, cons(v0, s_right))));
{
    if la == 0 {
    } else if a + la <= idx {
        take_drop_commute(append(s_left, cons(v1, s_right)), a, la);
        take_drop_commute(append(s_left, cons(v0, s_right)), a, la);
        take_append_le(s_left, cons(v1, s_right), a + la);
        take_append_le(s_left, cons(v0, s_right), a + la);
    } else {
        drop_append_ge(s_left, cons(v1, s_right), a);
        drop_append_ge(s_left, cons(v0, s_right), a);
    }
}

lem ring_slice_replace_disjoint<T>(s_left: list<option<T>>, v0: option<T>, v1: option<T>, s_right: list<option<T>>, cap: usize, idx: usize, start: usize, len: usize)
    req length(s_left) == idx &*& length(s_right) == cap - idx - 1 &*&
        0 <= idx &*& idx < cap &*& 0 <= start &*& start < cap &*& 0 <= len &*& len <= cap &*&
        ring_arcs_disjoint(cap, start, len, idx, 1) == true;
    ens ring_slice(append(s_left, cons(v1, s_right)), cap, start, len) ==
        ring_slice(append(s_left, cons(v0, s_right)), cap, start, len);
{
    if start <= cap - len {
        linear_slice_replace_disjoint(s_left, v0, v1, s_right, idx, start, len);
    } else {
        let hl = cap - start;
        let tl = len - hl;
        linear_slice_replace_disjoint(s_left, v0, v1, s_right, idx, start, hl);
        linear_slice_replace_disjoint(s_left, v0, v1, s_right, idx, 0, tl);
    }
}

lem ring_slice_replace_at<T>(s_left: list<option<T>>, v0: option<T>, v1: option<T>, s_right: list<option<T>>, cap: usize, head: usize, len: usize, pos: usize)
    req length(s_left) == wrap_idx_val(head + pos, cap) &*&
        length(s_right) == cap - wrap_idx_val(head + pos, cap) - 1 &*&
        0 <= head &*& head < cap &*& 0 <= pos &*& pos < len &*& len <= cap;
    ens ring_slice(append(s_left, cons(v1, s_right)), cap, head, len) ==
            append(ring_slice(append(s_left, cons(v0, s_right)), cap, head, pos),
                cons(v1, ring_slice(append(s_left, cons(v0, s_right)), cap, wrap_idx_val(head + pos + 1, cap), len - pos - 1))) &*&
        ring_slice(append(s_left, cons(v0, s_right)), cap, head, len) ==
            append(ring_slice(append(s_left, cons(v0, s_right)), cap, head, pos),
                cons(v0, ring_slice(append(s_left, cons(v0, s_right)), cap, wrap_idx_val(head + pos + 1, cap), len - pos - 1)));
{
    let idx = wrap_idx_val(head + pos, cap);
    let mid2 = wrap_idx_val(head + pos + 1, cap);
    let slots0 = append(s_left, cons(v0, s_right));
    let slots1 = append(s_left, cons(v1, s_right));
    length_append(s_left, cons(v0, s_right));
    length_append(s_left, cons(v1, s_right));
    ring_slice_split(slots0, cap, head, pos, len - pos);
    ring_slice_split(slots0, cap, idx, 1, len - pos - 1);
    ring_slice_split(slots1, cap, head, pos, len - pos);
    ring_slice_split(slots1, cap, idx, 1, len - pos - 1);
    ring_slice_replace_disjoint(s_left, v0, v1, s_right, cap, idx, head, pos);
    ring_slice_replace_disjoint(s_left, v0, v1, s_right, cap, idx, mid2, len - pos - 1);
    drop_append_exact(s_left, cons(v0, s_right));
    drop_append_exact(s_left, cons(v1, s_right));
}

lem ring_slots_extract_elem<T>(slots: list<option<T>>, cap: usize, head: usize, len: usize, elems: list<T>, pos: usize)
    req ring_slots_valid(slots, cap, head, len, elems) == true &*&
        0 <= head &*& head < cap &*& 0 <= pos &*& pos < len &*& len <= cap;
    ens nth(wrap_idx_val(head + pos, cap), slots) == some(nth(pos, elems)) &*&
        ring_slice(slots, cap, head, pos) == map(some, take(pos, elems)) &*&
        ring_slice(slots, cap, wrap_idx_val(head + pos + 1, cap), len - pos - 1) == map(some, drop(pos + 1, elems));
{
    let idx = wrap_idx_val(head + pos, cap);
    let s_left = take(idx, slots);
    let s_right = drop(idx + 1, slots);
    let v0 = nth(idx, slots);
    length_take_exact(idx, slots);
    length_drop_exact(idx + 1, slots);
    drop_cons_nth(idx, slots);
    append_take_drop_eq(slots, idx);
    ring_slots_valid_to_slice(slots, cap, head, len, elems);
    ring_slice_replace_at(s_left, v0, v0, s_right, cap, head, len, pos);
    let pfx = ring_slice(slots, cap, head, pos);
    let sfx = ring_slice(slots, cap, wrap_idx_val(head + pos + 1, cap), len - pos - 1);
    ring_slice_length(slots, cap, head, pos);
    take_append_exact(pfx, cons(v0, sfx));
    drop_append_exact(pfx, cons(v0, sfx));
    map_take(some, pos, elems);
    map_drop(some, pos, elems);
    drop_cons_nth(pos, elems);
}

lem ring_slots_put_elem<T>(s_left: list<option<T>>, v0: option<T>, v1: T, s_right: list<option<T>>, cap: usize, head: usize, len: usize, pos: usize, elems_before: list<T>, elems_after: list<T>)
    req length(s_left) == wrap_idx_val(head + pos, cap) &*&
        length(s_right) == cap - wrap_idx_val(head + pos, cap) - 1 &*&
        0 <= head &*& head < cap &*& 0 <= pos &*& pos < len &*& len <= cap &*&
        length(elems_before) == pos &*& length(elems_after) == len - pos - 1 &*&
        ring_slice(append(s_left, cons(v0, s_right)), cap, head, pos) == map(some, elems_before) &*&
        ring_slice(append(s_left, cons(v0, s_right)), cap, wrap_idx_val(head + pos + 1, cap), len - pos - 1) == map(some, elems_after);
    ens ring_slots_valid(append(s_left, cons(some(v1), s_right)), cap, head, len, append(elems_before, cons(v1, elems_after))) == true;
{
    let slots1 = append(s_left, cons(some(v1), s_right));
    let elems1 = append(elems_before, cons(v1, elems_after));
    length_append(s_left, cons(some(v1), s_right));
    length_append(elems_before, cons(v1, elems_after));
    ring_slice_replace_at(s_left, v0, some(v1), s_right, cap, head, len, pos);
    map_append_eq(some, elems_before, cons(v1, elems_after));
    ring_slice_to_slots_valid(slots1, cap, head, len, elems1);
}

lem foreach_split_at<T>(p: pred(T), xs: list<T>, idx: i32)
    req foreach(xs, p) &*& 0 <= idx &*& idx < length(xs);
    ens foreach(take(idx, xs), p) &*& p(nth(idx, xs)) &*& foreach(drop(idx + 1, xs), p);
{
    open foreach(xs, p);
    match xs {
        nil => {}
        cons(h, tl) => {
            if idx == 0 {
                close foreach(nil, p);
            } else {
                foreach_split_at(p, tl, idx - 1);
                close foreach(cons(h, take(idx - 1, tl)), p);
            }
        }
    }
}

lem foreach_join_at<T>(p: pred(T), xs: list<T>, v: T, ys: list<T>)
    req foreach(xs, p) &*& p(v) &*& foreach(ys, p);
    ens foreach(append(xs, cons(v, ys)), p);
{
    open foreach(xs, p);
    match xs {
        nil => {
            close foreach(cons(v, ys), p);
        }
        cons(h, tl) => {
            foreach_join_at(p, tl, v, ys);
            close foreach(cons(h, append(tl, cons(v, ys))), p);
        }
    }
}

lem foreach_swap_distinct<T>(p: pred(T), xs: list<T>, i: usize, j: usize)
    req foreach(xs, p) &*& 0 <= i &*& i < j &*& j < length(xs);
    ens foreach(append(take(i, xs), cons(nth(j, xs), append(take(j - i - 1, drop(i + 1, xs)), cons(nth(i, xs), drop(j + 1, xs))))), p) &*&
        length(append(take(i, xs), cons(nth(j, xs), append(take(j - i - 1, drop(i + 1, xs)), cons(nth(i, xs), drop(j + 1, xs)))))) == length(xs);
{
    foreach_split_at(p, xs, i);
    length_drop_exact(i + 1, xs);
    foreach_split_at(p, drop(i + 1, xs), j - i - 1);
    drop_drop_add(xs, i + 1, j - i);
    nth_drop(j - i - 1, i + 1, xs);
    foreach_join_at(p, take(j - i - 1, drop(i + 1, xs)), nth(i, xs), drop(j + 1, xs));
    foreach_join_at(p, take(i, xs), nth(j, xs), append(take(j - i - 1, drop(i + 1, xs)), cons(nth(i, xs), drop(j + 1, xs))));
    length_take_exact(i, xs);
    length_take_exact(j - i - 1, drop(i + 1, xs));
    length_drop_exact(j + 1, xs);
    length_append(take(j - i - 1, drop(i + 1, xs)), cons(nth(i, xs), drop(j + 1, xs)));
    length_append(take(i, xs), cons(nth(j, xs), append(take(j - i - 1, drop(i + 1, xs)), cons(nth(i, xs), drop(j + 1, xs)))));
}

lem foreach_split_prefix<T>(p: pred(T), xs: list<T>, n: i32)
    req foreach(xs, p) &*& 0 <= n &*& n <= length(xs);
    ens foreach(take(n, xs), p) &*& foreach(drop(n, xs), p) &*&
        length(take(n, xs)) == n &*& length(drop(n, xs)) == length(xs) - n;
{
    if n == 0 {
        close foreach(nil, p);
    } else {
        open foreach(xs, p);
        match xs {
            nil => {}
            cons(h, tl) => {
                foreach_split_prefix(p, tl, n - 1);
                close foreach(cons(h, take(n - 1, tl)), p);
            }
        }
    }
}

lem foreach_append_all<T>(p: pred(T), xs: list<T>, ys: list<T>)
    req foreach(xs, p) &*& foreach(ys, p);
    ens foreach(append(xs, ys), p);
{
    open foreach(xs, p);
    match xs {
        nil => {}
        cons(h, tl) => {
            foreach_append_all(p, tl, ys);
            close foreach(cons(h, append(tl, ys)), p);
        }
    }
}

lem array_at_lft__extract_two_slots<T>(k: lifetime_t, p: *T, cap: usize, a: usize, b: usize)
    req array_at_lft_::<T>(k, p, cap, ?slots) &*& 0 <= a &*& a < b &*& b < cap;
    ens array_at_lft_::<T>(k, p, a, take(a, slots)) &*&
        points_to_at_lft_(k, p + a, nth(a, slots)) &*&
        array_at_lft_::<T>(k, p + a + 1, b - a - 1, take(b - a - 1, drop(a + 1, slots))) &*&
        points_to_at_lft_(k, p + b, nth(b, slots)) &*&
        array_at_lft_::<T>(k, p + b + 1, cap - b - 1, drop(b + 1, slots)) &*&
        length(slots) == cap;
{
    array_at_lft__extract_slot(k, p, cap, a);
    array_at_lft__extract_slot(k, p + a + 1, cap - a - 1, b - a - 1);
    drop_drop_add(slots, a + 1, b - a);
    nth_drop(b - a - 1, a + 1, slots);
}

lem array_at_lft__replace_two_slots<T>(k: lifetime_t, p: *T, cap: usize, a: usize, b: usize, va: option<T>, vb: option<T>)
    req array_at_lft_::<T>(k, p, a, ?s1) &*&
        points_to_at_lft_(k, p + a, va) &*&
        array_at_lft_::<T>(k, p + a + 1, b - a - 1, ?s2) &*&
        points_to_at_lft_(k, p + b, vb) &*&
        array_at_lft_::<T>(k, p + b + 1, cap - b - 1, ?s3) &*&
        0 <= a &*& a < b &*& b < cap;
    ens array_at_lft_::<T>(k, p, cap, append(s1, cons(va, append(s2, cons(vb, s3))))) &*&
        length(s1) == a &*& length(s2) == b - a - 1 &*& length(s3) == cap - b - 1;
{
    array_at_lft__replace_slot(k, p + a + 1, cap - a - 1, b - a - 1);
    array_at_lft__replace_slot(k, p, cap, a);
}

lem ring_slots_swap_two<T>(slots0: list<option<T>>, cap: usize, head: usize, len: usize, elems: list<T>, i: usize, j: usize)
    req ring_slots_valid(slots0, cap, head, len, elems) == true &*&
        0 <= head &*& head < cap &*& 0 <= i &*& i < j &*& j < len &*& len <= cap;
    ens nth(wrap_idx_val(head + i, cap), slots0) == some(nth(i, elems)) &*&
        nth(wrap_idx_val(head + j, cap), slots0) == some(nth(j, elems)) &*&
        (if wrap_idx_val(head + i, cap) < wrap_idx_val(head + j, cap) {
            ring_slots_valid(
                append(take(wrap_idx_val(head + i, cap), slots0),
                    cons(some(nth(j, elems)),
                        append(take(wrap_idx_val(head + j, cap) - wrap_idx_val(head + i, cap) - 1, drop(wrap_idx_val(head + i, cap) + 1, slots0)),
                            cons(some(nth(i, elems)), drop(wrap_idx_val(head + j, cap) + 1, slots0))))),
                cap, head, len,
                append(take(i, elems), cons(nth(j, elems), append(take(j - i - 1, drop(i + 1, elems)), cons(nth(i, elems), drop(j + 1, elems)))))) == true
        } else {
            ring_slots_valid(
                append(take(wrap_idx_val(head + j, cap), slots0),
                    cons(some(nth(i, elems)),
                        append(take(wrap_idx_val(head + i, cap) - wrap_idx_val(head + j, cap) - 1, drop(wrap_idx_val(head + j, cap) + 1, slots0)),
                            cons(some(nth(j, elems)), drop(wrap_idx_val(head + i, cap) + 1, slots0))))),
                cap, head, len,
                append(take(i, elems), cons(nth(j, elems), append(take(j - i - 1, drop(i + 1, elems)), cons(nth(i, elems), drop(j + 1, elems)))))) == true
        });
{
    let pi = wrap_idx_val(head + i, cap);
    let pj = wrap_idx_val(head + j, cap);
    let vi = nth(i, elems);
    let vj = nth(j, elems);
    ring_slots_extract_elem(slots0, cap, head, len, elems, i);
    ring_slots_extract_elem(slots0, cap, head, len, elems, j);
    length_take_exact(pi, slots0);
    length_drop_exact(pi + 1, slots0);
    drop_cons_nth(pi, slots0);
    append_take_drop_eq(slots0, pi);
    length_take_exact(i, elems);
    length_drop_exact(i + 1, elems);
    let slots_m = append(take(pi, slots0), cons(some(vj), drop(pi + 1, slots0)));
    let elems_m = append(take(i, elems), cons(vj, drop(i + 1, elems)));
    ring_slots_put_elem(take(pi, slots0), some(vi), vj, drop(pi + 1, slots0), cap, head, len, i, take(i, elems), drop(i + 1, elems));
    ring_slots_extract_elem(slots_m, cap, head, len, elems_m, j);
    length_take_exact(j, elems_m);
    length_drop_exact(j + 1, elems_m);
    // Show take(j, elems_m) == append(take(i, elems), cons(vj, take(j - i - 1, drop(i + 1, elems))))
    // and drop(j + 1, elems_m) == drop(j + 1, elems)
    take_append_split(take(i, elems), cons(vj, drop(i + 1, elems)), j);
    drop_append_ge(take(i, elems), cons(vj, drop(i + 1, elems)), j + 1);
    drop_drop_add(elems, i + 1, j - i);
    append_assoc(take(i, elems), cons(vj, take(j - i - 1, drop(i + 1, elems))), cons(vi, drop(j + 1, elems)));
    length_take_exact(pj, slots_m);
    length_drop_exact(pj + 1, slots_m);
    drop_cons_nth(pj, slots_m);
    append_take_drop_eq(slots_m, pj);
    let slots1 = append(take(pj, slots_m), cons(some(vi), drop(pj + 1, slots_m)));
    ring_slots_put_elem(take(pj, slots_m), nth(pj, slots_m), vi, drop(pj + 1, slots_m), cap, head, len, j, take(j, elems_m), drop(j + 1, elems_m));
    if pi < pj {
        take_append_split(take(pi, slots0), cons(some(vj), drop(pi + 1, slots0)), pj);
        drop_append_ge(take(pi, slots0), cons(some(vj), drop(pi + 1, slots0)), pj + 1);
        drop_drop_add(slots0, pi + 1, pj - pi);
        append_assoc(take(pi, slots0), cons(some(vj), take(pj - pi - 1, drop(pi + 1, slots0))), cons(some(vi), drop(pj + 1, slots0)));
    } else {
        take_append_le(take(pi, slots0), cons(some(vj), drop(pi + 1, slots0)), pj);
        take_take_min(slots0, pj, pi);
        drop_append_le(take(pi, slots0), cons(some(vj), drop(pi + 1, slots0)), pj + 1);
        take_drop_commute(slots0, pj + 1, pi - pj - 1);
    }
}

lem nth_map_eq<a, b>(idx: i32, f: fix(a, b), xs: list<a>)
    req 0 <= idx &*& idx < length(xs);
    ens nth(idx, map(f, xs)) == f(nth(idx, xs));
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if idx > 0 {
                nth_map_eq(idx - 1, f, tl);
            }
        }
    }
}

lem all_eq_nth<t>(xs: list<t>, z: t, idx: i32)
    req all_eq(xs, z) == true &*& 0 <= idx &*& idx < length(xs);
    ens nth(idx, xs) == z;
{
    match xs {
        nil => {}
        cons(h, tl) => {
            if idx > 0 {
                all_eq_nth(tl, z, idx - 1);
            }
        }
    }
}

lem zst_points_to_val<T>(k: lifetime_t, p: *T, v: T)
    req points_to_at_lft(k, p, v) &*& std::mem::size_of::<T>() == 0;
    ens points_to_at_lft(k, p, v) &*& some(v) == of_u8s_::<T>(nil);
{
    open points_to_at_lft(k, p, v);
    to_u8s__at_lft(p);
    assert array_at_lft_(k, p as *u8, 0, ?bs);
    match bs { nil => {} cons(bh, bt) => {} }
    from_u8s__at_lft(p);
    close points_to_at_lft(k, p, v);
}

lem remove_replace_slot_and_hide<T>(k: lifetime_t, ptr: *T, cap: usize, wi: usize, head: usize, index: usize, dlen: usize, slots0: list<option<T>>, elems: list<T>)
    req buf_mem_hole::<T>(k, ptr, cap, wi, take(wi, slots0), drop(wi + 1, slots0)) &*&
        points_to_at_lft_(k, ptr + wi, ?v_uninit) &*&
        0 <= head &*& head < cap &*& 0 <= index &*& index < dlen &*& dlen <= cap &*&
        0 <= wi &*& wi < cap &*& length(slots0) == cap &*& length(elems) == dlen &*&
        (if std::mem::size_of::<T>() == 0 {
            true
        } else {
            wi == wrap_idx_val(head + index, cap) &&
            nth(wi, slots0) == some(nth(index, elems)) &&
            append(take(wi, slots0), cons(nth(wi, slots0), drop(wi + 1, slots0))) == slots0 &&
            ring_slice(slots0, cap, head, index) == map(some, take(index, elems)) &&
            ring_slice(slots0, cap, wrap_idx_val(head + index + 1, cap), dlen - index - 1) == map(some, drop(index + 1, elems))
        });
    ens raw_vec::buf_mem::<T>(k, ptr, cap, ?slots_r) &*&
        length(slots_r) == cap &*&
        (if std::mem::size_of::<T>() == 0 {
            true
        } else {
            ring_slice(slots_r, cap, head, index) == map(some, take(index, elems)) &&
            ring_slice(slots_r, cap, wrap_idx_val(head + index + 1, cap), dlen - index - 1) == map(some, drop(index + 1, elems))
        });
{
    buf_mem_replace_slot(k, ptr, cap, wi);
    if std::mem::size_of::<T>() != 0 {
        ring_slice_replace_disjoint(take(wi, slots0), some(nth(index, elems)), v_uninit, drop(wi + 1, slots0), cap, wi, head, index);
        ring_slice_replace_disjoint(take(wi, slots0), some(nth(index, elems)), v_uninit, drop(wi + 1, slots0), cap, wi, wrap_idx_val(head + index + 1, cap), dlen - index - 1);
    }
}

lem remove_disjoint_branch1(cap: usize, head: usize, index: usize, dlen: usize)
    req 0 <= head &*& head < cap &*& 0 <= index &*& index < dlen &*& dlen <= cap &*& dlen - index - 1 < index;
    ens ring_disjoint_pred(cap, head, index, wrap_idx_val(head + index + 1, cap), dlen - index - 1) &*&
        ring_disjoint_pred(cap, head, index, wrap_idx_val(head + index, cap), dlen - index - 1) &*&
        wrap_idx_val(wrap_idx_val(head + index, cap) + 1, cap) == wrap_idx_val(head + index + 1, cap);
{
    let k = dlen - index - 1;
    let wi = wrap_idx_val(head + index, cap);
    let src = wrap_idx_val(head + index + 1, cap);
    close ring_disjoint_pred(cap, head, index, src, k);
    close ring_disjoint_pred(cap, head, index, wi, k);
}

lem remove_disjoint_branch2(cap: usize, head: usize, index: usize, dlen: usize)
    req 0 <= head &*& head < cap &*& 0 <= index &*& index < dlen &*& dlen <= cap &*& dlen - index - 1 >= index;
    ens ring_disjoint_pred(cap, wrap_idx_val(head + index + 1, cap), dlen - index - 1, head, index) &*&
        ring_disjoint_pred(cap, wrap_idx_val(head + index + 1, cap), dlen - index - 1, wrap_idx_val(head + 1, cap), index) &*&
        wrap_idx_val(wrap_idx_val(head + 1, cap) + index, cap) == wrap_idx_val(head + index + 1, cap);
{
    let k = dlen - index - 1;
    let ks = wrap_idx_val(head + index + 1, cap);
    let nh = wrap_idx_val(head + 1, cap);
    close ring_disjoint_pred(cap, ks, k, head, index);
    close ring_disjoint_pred(cap, ks, k, nh, index);
}

lem remove_post_ring_valid<T>(slots1: list<option<T>>, cap: usize, new_head: usize, index: usize, dlen: usize, elems: list<T>)
    req length(slots1) == cap &*& length(elems) == dlen &*&
        0 <= new_head &*& new_head < cap &*& 0 <= index &*& index < dlen &*& dlen <= cap &*&
        ring_slice(slots1, cap, new_head, index) == map(some, take(index, elems)) &*&
        ring_slice(slots1, cap, wrap_idx_val(new_head + index, cap), dlen - index - 1) == map(some, drop(index + 1, elems));
    ens ring_slots_valid(slots1, cap, new_head, dlen - 1, append(take(index, elems), drop(index + 1, elems))) == true;
{
    let k = dlen - index - 1;
    map_append_eq(some, take(index, elems), drop(index + 1, elems));
    length_take_exact(index, elems);
    length_drop_exact(index + 1, elems);
    length_append(take(index, elems), drop(index + 1, elems));
    ring_slice_split(slots1, cap, new_head, index, k);
    ring_slice_to_slots_valid(slots1, cap, new_head, dlen - 1, append(take(index, elems), drop(index + 1, elems)));
}

lem remove_post_ring_valid_zst<T>(slots1: list<option<T>>, cap: usize, new_head: usize, index: usize, dlen: usize, elems: list<T>, z: option<T>)
    req all_eq(slots1, z) == true &*& all_eq(map(some, elems), z) == true &*&
        length(slots1) == cap &*& length(elems) == dlen &*&
        0 <= new_head &*& new_head < cap &*& 0 <= index &*& index < dlen &*& dlen <= cap;
    ens ring_slots_valid(slots1, cap, new_head, dlen - 1, append(take(index, elems), drop(index + 1, elems))) == true;
{
    map_append_eq(some, take(index, elems), drop(index + 1, elems));
    length_take_exact(index, elems);
    length_drop_exact(index + 1, elems);
    length_append(take(index, elems), drop(index + 1, elems));
    map_take(some, index, elems);
    map_drop(some, index + 1, elems);
    all_eq_take(map(some, elems), z, index);
    all_eq_drop(map(some, elems), z, index + 1);
    all_eq_append(map(some, take(index, elems)), map(some, drop(index + 1, elems)), z);
    zst_ring_valid_from_all_eq(slots1, cap, new_head, dlen - 1, append(take(index, elems), drop(index + 1, elems)), z);
}

lem finish_elem_full_borrow<T, A>(k: lifetime_t, klong: lifetime_t, t: thread_id_t, self_: *VecDeque<T, A>, res: *T, phys: usize, pos: usize, v0: option<T>, elems_before: list<T>, elems_after: list<T>)
    nonghost_callers_only
    req lifetime_inclusion(k, klong) == true &*&
        lifetime_inclusion(k, lft_of_type::<A>()) == true &*&
        close_full_borrow_token_strong(klong, <VecDeque<T, A>>.full_borrow_content(t, self_), ?q, k) &*&
        *self_ |-> ?self1 &*&
        VecDeque_(t, self1, ?alloc_id, ?ptr1, ?cap1, ?head1, ?len1) &*&
        0 <= pos &*& pos < len1 &*&
        0 <= phys &*& phys < cap1 &*&
        res == ptr1 + phys &*&
        buf_mem_hole::<T>(alloc_id.lft, ptr1, cap1, phys, ?s_left, ?s_right) &*&
        points_to_at_lft(alloc_id.lft, res, ?val) &*&
        <T>.own(t, val) &*&
        foreach(elems_before, own::<T>(t)) &*&
        foreach(elems_after, own::<T>(t)) &*&
        length(elems_before) == pos &*&
        length(elems_after) == len1 - pos - 1 &*&
        (if std::mem::size_of::<T>() == 0 {
            all_eq(map(some, elems_before), of_u8s_::<T>(nil)) == true &&
            all_eq(map(some, elems_after), of_u8s_::<T>(nil)) == true
        } else {
            phys == wrap_idx_val(head1 + pos, cap1) &&
            ring_slice(append(s_left, cons(v0, s_right)), cap1, head1, pos) == map(some, elems_before) &&
            ring_slice(append(s_left, cons(v0, s_right)), cap1, wrap_idx_val(head1 + pos + 1, cap1), len1 - pos - 1) == map(some, elems_after)
        });
    ens [q]lifetime_token(k) &*& full_borrow(k, <T>.full_borrow_content(t, res));
{
    VecDeque_inv2();
    close full_borrow_content_at_lft::<T>(alloc_id.lft, t, res)();
    {
        pred Ctx() =
            *self_ |-> self1 &*&
            VecDeque_(t, self1, alloc_id, ptr1, cap1, head1, len1) &*&
            buf_mem_hole::<T>(alloc_id.lft, ptr1, cap1, phys, s_left, s_right) &*&
            foreach(elems_before, own::<T>(t)) &*&
            foreach(elems_after, own::<T>(t));
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, full_borrow_content_at_lft::<T>(alloc_id.lft, t, res), klong, <VecDeque<T, A>>.full_borrow_content(t, self_))() {
            open Ctx();
            open full_borrow_content_at_lft::<T>(alloc_id.lft, t, res)();
            assert points_to_at_lft(alloc_id.lft, res, ?v1);
            if std::mem::size_of::<T>() == 0 {
                zst_points_to_val(alloc_id.lft, res, v1);
            }
            open points_to_at_lft(alloc_id.lft, res, v1);
            buf_mem_replace_slot(alloc_id.lft, ptr1, cap1, phys);
            close own::<T>(t)(v1);
            foreach_join_at(own::<T>(t), elems_before, v1, elems_after);
            if std::mem::size_of::<T>() == 0 {
                let z = of_u8s_::<T>(nil);
                raw_vec::buf_mem_inv();
                all_eq_rv_to_all_eq(append(s_left, cons(some(v1), s_right)), z);
                map_append_eq(some, elems_before, cons(v1, elems_after));
                all_eq_append(map(some, elems_before), cons(some(v1), map(some, elems_after)), z);
                length_append(elems_before, cons(v1, elems_after));
                zst_ring_valid_from_all_eq(append(s_left, cons(some(v1), s_right)), cap1, head1, len1, append(elems_before, cons(v1, elems_after)), z);
            } else {
                ring_slots_put_elem(s_left, v0, v1, s_right, cap1, head1, len1, pos, elems_before, elems_after);
            }
            close ring_buf(alloc_id.lft, t, ptr1, cap1, head1, len1, append(elems_before, cons(v1, elems_after)));
            close collections::vec_deque::VecDeque_own::<T, A>(t, self1);
            open_points_to(self_);
            close_points_to(&(*self_).buf);
            close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self_)();
        } {
            close Ctx();
            close_full_borrow_strong(klong, <VecDeque<T, A>>.full_borrow_content(t, self_), full_borrow_content_at_lft::<T>(alloc_id.lft, t, res));
            full_borrow_mono(klong, k, full_borrow_content_at_lft::<T>(alloc_id.lft, t, res));
            lifetime_inclusion_trans(k, lft_of_type::<A>(), alloc_id.lft);
            full_borrow_at_lft_to_full_borrow(k, alloc_id.lft, t, res);
        }
    }
}

pred ptr_swap_pre<T>(k: lifetime_t, x: *T, y: *T, same: bool, vx: T, vy: T) =
    if std::mem::size_of::<T>() == 0 {
        x != 0 &*& y != 0 &*&
        x as usize % std::mem::align_of::<T>() == 0 &*&
        y as usize % std::mem::align_of::<T>() == 0
    } else if same {
        x == y &*& points_to_at_lft(k, x, vx) &*& vy == vx
    } else {
        points_to_at_lft(k, x, vx) &*& points_to_at_lft(k, y, vy)
    };

pred ptr_swap_post<T>(k: lifetime_t, x: *T, y: *T, same: bool, vx: T, vy: T) =
    if std::mem::size_of::<T>() == 0 {
        true
    } else if same {
        points_to_at_lft(k, x, vx)
    } else {
        points_to_at_lft(k, x, vy) &*& points_to_at_lft(k, y, vx)
    };

// ---- M4a lemmas and predicates (accessors, slices, range iterators) ----

lem ptr_within_limits_range<T>(ptr: *T, cap: usize, idx: usize)
    req pointer_within_limits(ptr) == true &*& pointer_within_limits(ptr + cap) == true &*&
        0 <= idx &*& idx <= cap &*& 0 <= std::mem::size_of::<T>();
    ens pointer_within_limits(ptr + idx) == true;
{
    if std::mem::size_of::<T>() != 0 {
        mul_mono_l(0, idx, std::mem::size_of::<T>());
        mul_mono_l(idx, cap, std::mem::size_of::<T>());
    }
}

lem ptr_add_nonnull<T>(ptr: *T, off: usize)
    req ptr != 0 &*& pointer_within_limits(ptr) == true &*& 0 <= off &*& 0 <= std::mem::size_of::<T>();
    ens ptr + off != 0;
{
    if std::mem::size_of::<T>() != 0 {
        mul_mono_l(0, off, std::mem::size_of::<T>());
    }
}

lem ptr_add_assoc_nat<T>(ptr: *T, a: usize, n: nat)
    req true;
    ens (ptr + a) + int_of_nat(n) == ptr + (a + int_of_nat(n));
{
    match n {
        zero => {
            length_repeat(zero, 0);
        }
        succ(n0) => {
            length_repeat(n, 0);
            length_repeat(n0, 0);
            ptr_add_assoc_nat::<T>(ptr, a, n0);
        }
    }
}

lem ptr_add_assoc<T>(ptr: *T, a: usize, b: usize)
    req 0 <= b;
    ens (ptr + a) + b == ptr + (a + b);
{
    ptr_add_assoc_nat::<T>(ptr, a, nat_of_int(b));
}

lem array_share_elem<T>(k: lifetime_t, t: thread_id_t, l: *T, length: usize, i: usize)
    req [_]array_share::<T>(k, t, l, length) &*& 0 <= i &*& i < length;
    ens [_](<T>.share)(k, t, l + i);
{
    open array_share::<T>(k, t, l, length);
    if i > 0 {
        array_share_elem::<T>(k, t, l + 1, length - 1, i - 1);
    }
}

lem array_share_subslice_nat<T>(k: lifetime_t, t: thread_id_t, l: *T, len: usize, off: usize, n: nat)
    req [_]array_share::<T>(k, t, l, len) &*& 0 <= off &*& off + int_of_nat(n) <= len;
    ens [_]array_share::<T>(k, t, l + off, int_of_nat(n));
{
    match n {
        zero => {
            length_repeat(zero, 0);
            close array_share::<T>(k, t, l + off, 0);
            leak array_share::<T>(k, t, l + off, 0);
        }
        succ(n0) => {
            length_repeat(n, 0);
            length_repeat(n0, 0);
            array_share_elem::<T>(k, t, l, len, off);
            array_share_subslice_nat::<T>(k, t, l, len, off + 1, n0);
            close array_share::<T>(k, t, l + off, int_of_nat(n));
            leak array_share::<T>(k, t, l + off, int_of_nat(n));
        }
    }
}

lem array_share_subslice<T>(k: lifetime_t, t: thread_id_t, l: *T, length: usize, off: usize, sub_len: usize)
    req [_]array_share::<T>(k, t, l, length) &*& 0 <= off &*& 0 <= sub_len &*& off + sub_len <= length;
    ens [_]array_share::<T>(k, t, l + off, sub_len);
{
    array_share_subslice_nat::<T>(k, t, l, length, off, nat_of_int(sub_len));
}

lem array_share_zst_replicate_nat<T>(k: lifetime_t, t: thread_id_t, l: *T, n: nat)
    req std::mem::size_of::<T>() == 0 &*& [_](<T>.share)(k, t, l);
    ens [_]array_share::<T>(k, t, l, int_of_nat(n));
{
    match n {
        zero => {
            length_repeat(zero, 0);
            close array_share::<T>(k, t, l, 0);
            leak array_share::<T>(k, t, l, 0);
        }
        succ(n0) => {
            length_repeat(n, 0);
            length_repeat(n0, 0);
            array_share_zst_replicate_nat::<T>(k, t, l + 1, n0);
            close array_share::<T>(k, t, l, int_of_nat(n));
            leak array_share::<T>(k, t, l, int_of_nat(n));
        }
    }
}

lem array_share_zst_replicate<T>(k: lifetime_t, t: thread_id_t, l: *T, n: usize)
    req std::mem::size_of::<T>() == 0 &*& [_](<T>.share)(k, t, l) &*& 0 <= n;
    ens [_]array_share::<T>(k, t, l, n);
{
    array_share_zst_replicate_nat::<T>(k, t, l, nat_of_int(n));
}

lem close_identity_full_borrow<T, A>(k: lifetime_t, klong: lifetime_t, t: thread_id_t, self_: *VecDeque<T, A>)
    nonghost_callers_only
    req close_full_borrow_token_strong(klong, <VecDeque<T, A>>.full_borrow_content(t, self_), ?q, k) &*&
        *self_ |-> ?self1 &*&
        VecDeque_(t, self1, ?alloc_id, ?ptr1, ?cap1, ?head1, ?len1) &*&
        ring_buf(alloc_id.lft, t, ptr1, cap1, head1, len1, ?elems1);
    ens [q]lifetime_token(k);
{
    close collections::vec_deque::VecDeque_own::<T, A>(t, self1);
    open_points_to(self_);
    close_points_to(&(*self_).buf);
    close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self_)();
    {
        pred Ctx() = true;
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            <VecDeque<T, A>>.full_borrow_content(t, self_),
            klong,
            <VecDeque<T, A>>.full_borrow_content(t, self_)
        )() {
            open Ctx();
        } {
            close Ctx();
            close_full_borrow_strong(klong, <VecDeque<T, A>>.full_borrow_content(t, self_), <VecDeque<T, A>>.full_borrow_content(t, self_));
            leak full_borrow(klong, <VecDeque<T, A>>.full_borrow_content(t, self_));
        }
    }
}

lem all_eq_lists_eq<t>(xs: list<t>, ys: list<t>, z: t)
    req all_eq(xs, z) == true &*& all_eq(ys, z) == true &*& length(xs) == length(ys);
    ens xs == ys;
{
    match xs {
        nil => {
            match ys { nil => {} cons(hy, ty) => {} }
        }
        cons(hx, tx) => {
            match ys {
                nil => {}
                cons(hy, ty) => {
                    all_eq_lists_eq(tx, ty, z);
                }
            }
        }
    }
}

lem zst_array_at_lft_to_all_eq<T>(k: lifetime_t, p: *T, n: usize, elems: list<T>)
    req array_at_lft::<T>(k, p, n, elems) &*& std::mem::size_of::<T>() == 0;
    ens array_at_lft::<T>(k, p, n, elems) &*& all_eq(map(some, elems), of_u8s_::<T>(nil)) == true;
{
    open array_at_lft::<T>(k, p, n, elems);
    if n > 0 {
        match elems {
            nil => {}
            cons(h, tl) => {
                zst_points_to_val(k, p, h);
                zst_array_at_lft_to_all_eq(k, p + 1, n - 1, tl);
            }
        }
    }
    close array_at_lft::<T>(k, p, n, elems);
}

lem replace_linear_preserves_range<t>(s0: list<t>, s1: list<t>, s1p: list<t>, s2: list<t>, a: usize, la: usize)
    req length(s1) == length(s1p) &*& 0 <= a &*& 0 <= la &*& a + la <= length(s0) + length(s1) + length(s2) &*&
        (la == 0 || a + la <= length(s0) || length(s0) + length(s1) <= a);
    ens take(la, drop(a, append(s0, append(s1p, s2)))) == take(la, drop(a, append(s0, append(s1, s2))));
{
    if la == 0 {
    } else if a + la <= length(s0) {
        drop_append_le(s0, append(s1, s2), a);
        drop_append_le(s0, append(s1p, s2), a);
        length_drop(a, s0);
        take_append_le(drop(a, s0), append(s1, s2), la);
        take_append_le(drop(a, s0), append(s1p, s2), la);
    } else {
        drop_append_ge(s0, append(s1, s2), a);
        drop_append_ge(s0, append(s1p, s2), a);
        drop_append_ge(s1, s2, a - length(s0));
        drop_append_ge(s1p, s2, a - length(s0));
    }
}

lem replace_linear_preserves_ring_slice<T>(s0: list<option<T>>, s1: list<option<T>>, s1p: list<option<T>>, s2: list<option<T>>, cap: usize, ks: usize, kl: usize)
    req length(s1) == length(s1p) &*& length(s0) + length(s1) + length(s2) == cap &*&
        0 <= ks &*& 0 <= kl &*& kl <= cap &*& (if cap == 0 { ks == 0 } else { ks < cap }) &*&
        ring_arcs_disjoint(cap, ks, kl, length(s0), length(s1)) == true;
    ens ring_slice(append(s0, append(s1p, s2)), cap, ks, kl) == ring_slice(append(s0, append(s1, s2)), cap, ks, kl);
{
    if length(s1) == 0 {
        match s1 { nil => {} cons(h_, t_) => {} }
        match s1p { nil => {} cons(h_, t_) => {} }
    } else if ks + kl <= cap {
        replace_linear_preserves_range(s0, s1, s1p, s2, ks, kl);
    } else {
        let hl = cap - ks;
        let tl = kl - hl;
        replace_linear_preserves_range(s0, s1, s1p, s2, ks, hl);
        replace_linear_preserves_range(s0, s1, s1p, s2, 0, tl);
    }
}

fix slice_ranges_geom(cap: usize, head: usize, len: usize, start: usize, end: usize, a_start: usize, a_len: usize, b_start: usize, b_len: usize) -> bool {
    0 <= start && start <= end && end <= len &&
    if start == end {
        a_start == 0 && a_len == 0 && b_start == 0 && b_len == 0
    } else {
        a_start == wrap_add_val(head, start, cap) &&
        0 <= a_start && a_start < cap &&
        b_start == 0 &&
        if cap - a_start >= end - start {
            a_len == end - start && b_len == 0
        } else {
            a_len == cap - a_start && b_len == (end - start) - (cap - a_start)
        }
    }
}

pred ring_pre_elems<T>(t: thread_id_t, elems: list<T>) = foreach(elems, own::<T>(t));
pred ring_post_elems<T>(t: thread_id_t, elems: list<T>) = foreach(elems, own::<T>(t));

pred ring_buf_two_ranges_rest<T>(k: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize, start: usize, end: usize, a_start: usize, a_len: usize, b_start: usize, b_len: usize) =
    0 <= cap &*& cap <= usize::MAX &*&
    ptr as usize % std::mem::align_of::<T>() == 0 &*&
    0 <= head &*& 0 <= len &*& len <= cap &*& (if cap == 0 { head == 0 } else { head < cap }) &*&
    slice_ranges_geom(cap, head, len, start, end, a_start, a_len, b_start, b_len) == true &*&
    if a_len == 0 {
        ring_buf::<T>(k, t, ptr, cap, head, len, ?elems)
    } else if b_len == 0 {
        ring_pre_elems::<T>(t, ?elems_pre) &*&
        ring_post_elems::<T>(t, ?elems_post) &*&
        length(elems_pre) == start &*& length(elems_post) == len - end &*&
        if std::mem::size_of::<T>() == 0 {
            pointer_within_limits(ptr) == true &*&
            ptr as usize % std::mem::align_of::<T>() == 0 &*&
            all_eq(map(some, elems_pre), of_u8s_::<T>(nil)) == true &*&
            all_eq(map(some, elems_post), of_u8s_::<T>(nil)) == true
        } else {
            array_at_lft_::<T>(k, ptr, a_start, ?s0) &*&
            array_at_lft_::<T>(k, ptr + a_start + a_len, cap - a_start - a_len, ?s2) &*&
            a_start == wrap_idx_val(head + start, cap) &*&
            exists::<list<option<T>>>(?s1_dummy) &*&
            length(s1_dummy) == a_len &*&
            ring_slice(append(s0, append(s1_dummy, s2)), cap, head, start) == map(some, elems_pre) &*&
            ring_slice(append(s0, append(s1_dummy, s2)), cap, wrap_idx_val(head + end, cap), len - end) == map(some, elems_post)
        }
    } else {
        ring_pre_elems::<T>(t, ?elems_pre) &*&
        ring_post_elems::<T>(t, ?elems_post) &*&
        length(elems_pre) == start &*& length(elems_post) == len - end &*&
        if std::mem::size_of::<T>() == 0 {
            pointer_within_limits(ptr) == true &*&
            ptr as usize % std::mem::align_of::<T>() == 0 &*&
            all_eq(map(some, elems_pre), of_u8s_::<T>(nil)) == true &*&
            all_eq(map(some, elems_post), of_u8s_::<T>(nil)) == true
        } else {
            array_at_lft_::<T>(k, ptr + b_len, a_start - b_len, ?s1) &*&
            a_start == wrap_idx_val(head + start, cap) &*&
            head + start == a_start &*&
            take(start, drop(head - b_len, s1)) == map(some, elems_pre) &*&
            take(len - end, s1) == map(some, elems_post)
        }
    };

lem ring_buf_split_two_ranges<T>(k: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize, start: usize, end: usize, a_start: usize, a_len: usize, b_start: usize, b_len: usize)
    req ring_buf::<T>(k, t, ptr, cap, head, len, ?elems) &*&
        0 <= head &*& 0 <= len &*& len <= cap &*& (if cap == 0 { head == 0 } else { head < cap }) &*&
        (std::mem::size_of::<T>() == 0 || cap <= isize::MAX) &*&
        slice_ranges_geom(cap, head, len, start, end, a_start, a_len, b_start, b_len) == true;
    ens ring_buf_two_ranges_rest::<T>(k, t, ptr, cap, head, len, start, end, a_start, a_len, b_start, b_len) &*&
        array_at_lft::<T>(k, ptr + a_start, a_len, ?ea) &*& foreach(ea, own::<T>(t)) &*&
        array_at_lft::<T>(k, ptr + b_start, b_len, ?eb) &*& foreach(eb, own::<T>(t)) &*&
        ea == take(a_len, drop(start, elems)) &*&
        eb == take(b_len, drop(start + a_len, elems));
{
    if a_len == 0 {
        open ring_buf(k, t, ptr, cap, head, len, elems);
        raw_vec::buf_mem_inv();
        close ring_buf(k, t, ptr, cap, head, len, elems);
        close ring_buf_two_ranges_rest(k, t, ptr, cap, head, len, start, end, a_start, a_len, b_start, b_len);
        close array_at_lft::<T>(k, ptr + a_start, 0, nil);
        close array_at_lft::<T>(k, ptr + b_start, 0, nil);
        close foreach(nil, own::<T>(t));
        close foreach(nil, own::<T>(t));
    } else if b_len == 0 {
        open ring_buf(k, t, ptr, cap, head, len, elems);
        open raw_vec::buf_mem(k, ptr, cap, ?slots);
        let elems_pre = take(start, elems);
        let elems_rem = drop(start, elems);
        let elems_a = take(a_len, elems_rem);
        let elems_post = drop(a_len, elems_rem);
        drop_drop_add(elems, start, a_len);
        foreach_split(elems, own::<T>(t), start);
        foreach_split(elems_rem, own::<T>(t), a_len);
        close ring_pre_elems::<T>(t, elems_pre);
        close ring_post_elems::<T>(t, elems_post);
        length_take(start, elems);
        length_drop(start, elems);
        length_take(a_len, elems_rem);
        length_drop(a_len, elems_rem);
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            all_eq_rv_to_all_eq(slots, z);
            ring_valid_to_all_eq_elems(slots, cap, head, len, elems, z);
            map_take(some, start, elems);
            map_drop(some, start, elems);
            map_take(some, a_len, elems_rem);
            map_drop(some, a_len, elems_rem);
            all_eq_take(map(some, elems), z, start);
            all_eq_drop(map(some, elems), z, start);
            all_eq_take(map(some, elems_rem), z, a_len);
            all_eq_drop(map(some, elems_rem), z, a_len);
            all_eq_to_all_eq_rv(map(some, elems_a), z);
            zst_map_some_all_eq_to_array_at_lft::<T>(k, ptr + a_start, elems_a);
        } else {
            array_at_lft__inv();
            array_at_lft__split_exact(k, ptr, a_start, cap - a_start);
            array_at_lft__split_exact(k, ptr + a_start, a_len, cap - a_start - a_len);
            let s0 = take(a_start, slots);
            let s1 = take(a_len, drop(a_start, slots));
            let s2 = drop(a_len, drop(a_start, slots));
            drop_drop_add(slots, a_start, a_len);
            append_take_drop_eq(drop(a_start, slots), a_len);
            append_take_drop_eq(slots, a_start);
            ring_slots_valid_to_slice(slots, cap, head, len, elems);
            ring_slice_split(slots, cap, head, start, len - start);
            ring_slice_split(slots, cap, a_start, a_len, len - end);
            ring_slice_length(slots, cap, head, start);
            ring_slice_length(slots, cap, a_start, a_len);
            map_take(some, start, elems);
            map_drop(some, start, elems);
            map_take(some, a_len, elems_rem);
            map_drop(some, a_len, elems_rem);
            length_map_eq(some, elems_pre);
            length_map_eq(some, elems_a);
            take_append_exact(ring_slice(slots, cap, head, start), ring_slice(slots, cap, a_start, len - start));
            drop_append_exact(ring_slice(slots, cap, head, start), ring_slice(slots, cap, a_start, len - start));
            take_append_exact(ring_slice(slots, cap, a_start, a_len), ring_slice(slots, cap, wrap_idx_val(head + end, cap), len - end));
            drop_append_exact(ring_slice(slots, cap, a_start, a_len), ring_slice(slots, cap, wrap_idx_val(head + end, cap), len - end));
            array_at_lft__to_array_at_lft(ptr + a_start, elems_a);
            close exists::<list<option<T>>>(s1);
        }
        close ring_buf_two_ranges_rest(k, t, ptr, cap, head, len, start, end, a_start, a_len, b_start, b_len);
        close array_at_lft::<T>(k, ptr + b_start, 0, nil);
        close foreach(nil, own::<T>(t));
    } else {
        open ring_buf(k, t, ptr, cap, head, len, elems);
        open raw_vec::buf_mem(k, ptr, cap, ?slots);
        let elems_pre = take(start, elems);
        let elems_rem1 = drop(start, elems);
        let elems_a = take(a_len, elems_rem1);
        let elems_rem2 = drop(a_len, elems_rem1);
        let elems_b = take(b_len, elems_rem2);
        let elems_post = drop(b_len, elems_rem2);
        drop_drop_add(elems, start, a_len);
        drop_drop_add(elems, start + a_len, b_len);
        length_take(start, elems);
        length_drop(start, elems);
        length_take(a_len, elems_rem1);
        length_drop(a_len, elems_rem1);
        length_take(b_len, elems_rem2);
        length_drop(b_len, elems_rem2);
        foreach_split(elems, own::<T>(t), start);
        foreach_split(elems_rem1, own::<T>(t), a_len);
        foreach_split(elems_rem2, own::<T>(t), b_len);
        close ring_pre_elems::<T>(t, elems_pre);
        close ring_post_elems::<T>(t, elems_post);
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            all_eq_rv_to_all_eq(slots, z);
            ring_valid_to_all_eq_elems(slots, cap, head, len, elems, z);
            map_take(some, start, elems);
            map_drop(some, start, elems);
            map_take(some, a_len, elems_rem1);
            map_drop(some, a_len, elems_rem1);
            map_take(some, b_len, elems_rem2);
            map_drop(some, b_len, elems_rem2);
            all_eq_take(map(some, elems), z, start);
            all_eq_drop(map(some, elems), z, start);
            all_eq_take(map(some, elems_rem1), z, a_len);
            all_eq_drop(map(some, elems_rem1), z, a_len);
            all_eq_take(map(some, elems_rem2), z, b_len);
            all_eq_drop(map(some, elems_rem2), z, b_len);
            all_eq_to_all_eq_rv(map(some, elems_a), z);
            all_eq_to_all_eq_rv(map(some, elems_b), z);
            zst_map_some_all_eq_to_array_at_lft::<T>(k, ptr + a_start, elems_a);
            zst_map_some_all_eq_to_array_at_lft::<T>(k, ptr, elems_b);
        } else {
            array_at_lft__inv();
            array_at_lft__split_exact(k, ptr, b_len, cap - b_len);
            array_at_lft__split_exact(k, ptr + b_len, a_start - b_len, a_len);
            let s1 = take(a_start - b_len, drop(b_len, slots));
            let s2 = drop(a_start - b_len, drop(b_len, slots));
            drop_drop_add(slots, b_len, a_start - b_len);
            // Non-ZST with b_len > 0: since b_len = (end - start) - (cap - a_start) > 0,
            // a_start + (end - start) > cap, so a_start == head + start < cap and head > cap - len.
            ring_slots_valid_to_slice(slots, cap, head, len, elems);
            ring_slice_split(slots, cap, head, start, len - start);
            ring_slice_split(slots, cap, a_start, a_len, len - start - a_len);
            ring_slice_split(slots, cap, 0, b_len, len - end);
            ring_slice_length(slots, cap, head, start);
            ring_slice_length(slots, cap, a_start, a_len);
            ring_slice_length(slots, cap, 0, b_len);
            map_take(some, start, elems);
            map_drop(some, start, elems);
            map_take(some, a_len, elems_rem1);
            map_drop(some, a_len, elems_rem1);
            map_take(some, b_len, elems_rem2);
            map_drop(some, b_len, elems_rem2);
            length_map_eq(some, elems_pre);
            length_map_eq(some, elems_a);
            length_map_eq(some, elems_b);
            take_append_exact(ring_slice(slots, cap, head, start), ring_slice(slots, cap, a_start, len - start));
            drop_append_exact(ring_slice(slots, cap, head, start), ring_slice(slots, cap, a_start, len - start));
            take_append_exact(ring_slice(slots, cap, a_start, a_len), ring_slice(slots, cap, 0, len - start - a_len));
            drop_append_exact(ring_slice(slots, cap, a_start, a_len), ring_slice(slots, cap, 0, len - start - a_len));
            take_append_exact(ring_slice(slots, cap, 0, b_len), ring_slice(slots, cap, b_len, len - end));
            drop_append_exact(ring_slice(slots, cap, 0, b_len), ring_slice(slots, cap, b_len, len - end));
            take_length(drop(a_start, slots));
            array_at_lft__to_array_at_lft(ptr + a_start, elems_a);
            array_at_lft__to_array_at_lft(ptr, elems_b);
            // Express take(start, drop(head, slots)) and take(len - end, drop(b_len, slots)) in terms of s1
            take_drop_commute(drop(b_len, slots), head - b_len, start);
            drop_drop_add(slots, b_len, head - b_len);
            take_take_min(drop(b_len, slots), len - end, a_start - b_len);
        }
        close ring_buf_two_ranges_rest(k, t, ptr, cap, head, len, start, end, a_start, a_len, b_start, b_len);
    }
}

lem ring_buf_join_two_ranges<T>(k: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize, start: usize, end: usize, a_start: usize, a_len: usize, b_start: usize, b_len: usize)
    req ring_buf_two_ranges_rest::<T>(k, t, ptr, cap, head, len, start, end, a_start, a_len, b_start, b_len) &*&
        array_at_lft::<T>(k, ptr + a_start, a_len, ?ea) &*& foreach(ea, own::<T>(t)) &*&
        array_at_lft::<T>(k, ptr + b_start, b_len, ?eb) &*& foreach(eb, own::<T>(t));
    ens ring_buf::<T>(k, t, ptr, cap, head, len, ?elems_new);
{
    open ring_buf_two_ranges_rest(k, t, ptr, cap, head, len, start, end, a_start, a_len, b_start, b_len);
    if a_len == 0 {
        open array_at_lft(k, ptr + a_start, 0, ea);
        open array_at_lft(k, ptr + b_start, 0, eb);
        open foreach(nil, own::<T>(t));
        open foreach(nil, own::<T>(t));
    } else if b_len == 0 {
        open array_at_lft(k, ptr + b_start, 0, eb);
        open foreach(nil, own::<T>(t));
        open ring_pre_elems::<T>(t, ?elems_pre);
        open ring_post_elems::<T>(t, ?elems_post);
        let elems_new = append(elems_pre, append(ea, elems_post));
        foreach_append(ea, elems_post);
        foreach_append(elems_pre, append(ea, elems_post));
        length_append(ea, elems_post);
        length_append(elems_pre, append(ea, elems_post));
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            zst_array_at_lft_to_all_eq_rv::<T>(k, ptr + a_start, ea);
            all_eq_rv_to_all_eq(map(some, ea), z);
            map_append_eq(some, ea, elems_post);
            map_append_eq(some, elems_pre, append(ea, elems_post));
            all_eq_append(map(some, ea), map(some, elems_post), z);
            all_eq_append(map(some, elems_pre), map(some, append(ea, elems_post)), z);
            let n = nat_of_int(cap);
            raw_vec::all_eq_rv_repeat(n, z);
            length_repeat(n, z);
            all_eq_rv_to_all_eq(repeat(n, z), z);
            zst_ring_valid_from_all_eq(repeat(n, z), cap, head, len, elems_new, z);
            close raw_vec::buf_mem::<T>(k, ptr, cap, repeat(n, z));
        } else {
            assert array_at_lft_(k, ptr, a_start, ?s0);
            assert array_at_lft_(k, ptr + a_start + a_len, cap - a_start - a_len, ?s2);
            array_at_lft_to_array_at_lft_(ptr + a_start);
            array_at_lft__join_exact(k, ptr + a_start, a_len, cap - a_start - a_len);
            array_at_lft__join_exact(k, ptr, a_start, cap - a_start);
            let slots_new = append(s0, append(map(some, ea), s2));
            length_map_eq(some, ea);
            length_append(map(some, ea), s2);
            length_append(s0, append(map(some, ea), s2));
            open exists::<list<option<T>>>(?s1_dummy);
            replace_linear_preserves_ring_slice(s0, s1_dummy, map(some, ea), s2, cap, head, start);
            replace_linear_preserves_ring_slice(s0, s1_dummy, map(some, ea), s2, cap, wrap_idx_val(head + end, cap), len - end);
            drop_append_ge(s0, append(map(some, ea), s2), a_start);
            take_append_exact(map(some, ea), s2);
            ring_slice_split(slots_new, cap, head, start, len - start);
            ring_slice_split(slots_new, cap, a_start, a_len, len - end);
            map_append_eq(some, ea, elems_post);
            map_append_eq(some, elems_pre, append(ea, elems_post));
            ring_slice_to_slots_valid(slots_new, cap, head, len, elems_new);
            array_at_lft__to_u8s_at_lft_::<T>(ptr, cap);
            u8s_at_lft__to_array_at_lft_::<T>(ptr, cap);
            close raw_vec::buf_mem::<T>(k, ptr, cap, slots_new);
        }
        close ring_buf(k, t, ptr, cap, head, len, elems_new);
    } else {
        open ring_pre_elems::<T>(t, ?elems_pre);
        open ring_post_elems::<T>(t, ?elems_post);
        let elems_new = append(elems_pre, append(ea, append(eb, elems_post)));
        foreach_append(eb, elems_post);
        foreach_append(ea, append(eb, elems_post));
        foreach_append(elems_pre, append(ea, append(eb, elems_post)));
        length_append(eb, elems_post);
        length_append(ea, append(eb, elems_post));
        length_append(elems_pre, append(ea, append(eb, elems_post)));
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            zst_array_at_lft_to_all_eq_rv::<T>(k, ptr + a_start, ea);
            zst_array_at_lft_to_all_eq_rv::<T>(k, ptr, eb);
            all_eq_rv_to_all_eq(map(some, ea), z);
            all_eq_rv_to_all_eq(map(some, eb), z);
            map_append_eq(some, eb, elems_post);
            map_append_eq(some, ea, append(eb, elems_post));
            map_append_eq(some, elems_pre, append(ea, append(eb, elems_post)));
            all_eq_append(map(some, eb), map(some, elems_post), z);
            all_eq_append(map(some, ea), map(some, append(eb, elems_post)), z);
            all_eq_append(map(some, elems_pre), map(some, append(ea, append(eb, elems_post))), z);
            let n = nat_of_int(cap);
            raw_vec::all_eq_rv_repeat(n, z);
            length_repeat(n, z);
            all_eq_rv_to_all_eq(repeat(n, z), z);
            zst_ring_valid_from_all_eq(repeat(n, z), cap, head, len, elems_new, z);
            close raw_vec::buf_mem::<T>(k, ptr, cap, repeat(n, z));
        } else {
            assert array_at_lft_(k, ptr + b_len, a_start - b_len, ?s1);
            array_at_lft_to_array_at_lft_(ptr);
            array_at_lft_to_array_at_lft_(ptr + a_start);
            array_at_lft__join_exact(k, ptr + b_len, a_start - b_len, a_len);
            array_at_lft__join_exact(k, ptr, b_len, cap - b_len);
            let s0 = map(some, eb);
            let s2 = map(some, ea);
            let slots_new = append(s0, append(s1, s2));
            length_map_eq(some, ea);
            length_map_eq(some, eb);
            length_append(s1, s2);
            length_append(s0, append(s1, s2));
            drop_append_ge(s0, append(s1, s2), head);
            drop_append_le(s1, s2, head - b_len);
            length_drop(head - b_len, s1);
            take_append_split(drop(head - b_len, s1), s2, cap - head);
            take_length(s2);
            take_append_split(s0, append(s1, s2), len - (cap - head));
            take_append_le(s1, s2, len - end);
            take_drop_commute(s1, head - b_len, start);
            take_length(drop(head - b_len, s1));
            map_append_eq(some, eb, elems_post);
            map_append_eq(some, ea, append(eb, elems_post));
            map_append_eq(some, elems_pre, append(ea, append(eb, elems_post)));
            append_assoc(elems_pre, ea, append(eb, elems_post));
            take_append_exact(append(elems_pre, ea), append(eb, elems_post));
            drop_append_exact(append(elems_pre, ea), append(eb, elems_post));
            map_append_eq(some, elems_pre, ea);
            array_at_lft__to_u8s_at_lft_::<T>(ptr, cap);
            u8s_at_lft__to_array_at_lft_::<T>(ptr, cap);
            close raw_vec::buf_mem::<T>(k, ptr, cap, slots_new);
        }
        close ring_buf(k, t, ptr, cap, head, len, elems_new);
    }
}

pred_ctor VecDeque_header_fbc<T, A>(t: thread_id_t, self_: *VecDeque<T, A>, alloc_id: alloc_id_t, ptr: *T, cap: usize, head: usize, len: usize)() =
    *self_ |-> ?self0 &*& VecDeque_(t, self0, alloc_id, ptr, cap, head, len);

lem split_vec_deque_two_ranges<T, A>(
    k: lifetime_t, klong: lifetime_t, t: thread_id_t, self_: *VecDeque<T, A>,
    alloc_id: alloc_id_t, ptr: *T, cap: usize, head: usize, len: usize,
    start: usize, end: usize, a_start: usize, a_len: usize, b_start: usize, b_len: usize
)
    nonghost_callers_only
    req close_full_borrow_token_strong(klong, <VecDeque<T, A>>.full_borrow_content(t, self_), ?q, k) &*&
        lifetime_inclusion(k, klong) == true &*&
        *self_ |-> ?self0 &*&
        VecDeque_(t, self0, alloc_id, ptr, cap, head, len) &*&
        ring_buf::<T>(alloc_id.lft, t, ptr, cap, head, len, ?elems) &*&
        slice_ranges_geom(cap, head, len, start, end, a_start, a_len, b_start, b_len) == true;
    ens [q]lifetime_token(k) &*&
        full_borrow(k, VecDeque_header_fbc::<T, A>(t, self_, alloc_id, ptr, cap, head, len)) &*&
        full_borrow(k, array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len)) &*&
        full_borrow(k, array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len));
{
    VecDeque_inv2();
    ring_buf_split_two_ranges::<T>(alloc_id.lft, t, ptr, cap, head, len, start, end, a_start, a_len, b_start, b_len);
    close VecDeque_header_fbc::<T, A>(t, self_, alloc_id, ptr, cap, head, len)();
    close array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len)();
    close array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len)();
    close sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len))();
    close sep(VecDeque_header_fbc::<T, A>(t, self_, alloc_id, ptr, cap, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len)))();
    {
        pred Ctx() = ring_buf_two_ranges_rest::<T>(alloc_id.lft, t, ptr, cap, head, len, start, end, a_start, a_len, b_start, b_len);
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            sep(VecDeque_header_fbc::<T, A>(t, self_, alloc_id, ptr, cap, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len))),
            klong,
            <VecDeque<T, A>>.full_borrow_content(t, self_)
        )() {
            open Ctx();
            open sep(VecDeque_header_fbc::<T, A>(t, self_, alloc_id, ptr, cap, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len)))();
            open VecDeque_header_fbc::<T, A>(t, self_, alloc_id, ptr, cap, head, len)();
            open sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len))();
            open array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len)();
            open array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len)();
            ring_buf_join_two_ranges::<T>(alloc_id.lft, t, ptr, cap, head, len, start, end, a_start, a_len, b_start, b_len);
            assert *self_ |-> ?self1;
            close collections::vec_deque::VecDeque_own::<T, A>(t, self1);
            open_points_to(self_);
            close_points_to(&(*self_).buf);
            close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self_)();
        } {
            close Ctx();
            close_full_borrow_strong(
                klong,
                <VecDeque<T, A>>.full_borrow_content(t, self_),
                sep(VecDeque_header_fbc::<T, A>(t, self_, alloc_id, ptr, cap, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len)))
            );
            full_borrow_mono(
                klong, k,
                sep(VecDeque_header_fbc::<T, A>(t, self_, alloc_id, ptr, cap, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len)))
            );
        }
    }
    full_borrow_split(k, VecDeque_header_fbc::<T, A>(t, self_, alloc_id, ptr, cap, head, len), sep(array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len)));
    full_borrow_split(k, array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + a_start, a_len), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr + b_start, b_len));
}

pred make_mut_slice_pair_pre<T>(raw: bool, close_own: bool, k: lifetime_t, k0: lifetime_t, t: thread_id_t, a: *mut [T], b: *mut [T], va: list<T>, vb: list<T>) =
    if raw {
        array_at_lft::<T>(k0, strip_pointer_metadata(a as pointer) as *T, a.len(), va) &*&
        (strip_pointer_metadata(a as pointer) as *T) != 0 &*&
        ((strip_pointer_metadata(a as pointer) as *T) as usize) % std::mem::align_of::<T>() == 0 &*&
        array_at_lft::<T>(k0, strip_pointer_metadata(b as pointer) as *T, b.len(), vb) &*&
        (strip_pointer_metadata(b as pointer) as *T) != 0 &*&
        ((strip_pointer_metadata(b as pointer) as *T) as usize) % std::mem::align_of::<T>() == 0
    } else {
        full_borrow(k, array_at_lft_fbc::<T>(k0, t, strip_pointer_metadata(a as pointer) as *T, a.len())) &*&
        full_borrow(k, array_at_lft_fbc::<T>(k0, t, strip_pointer_metadata(b as pointer) as *T, b.len())) &*&
        lifetime_inclusion(k, k0) == true
    };

pred make_mut_slice_pair_post<T>(raw: bool, close_own: bool, k: lifetime_t, k0: lifetime_t, t: thread_id_t, a: *mut [T], b: *mut [T], va: list<T>, vb: list<T>) =
    if raw {
        array_at_lft::<T>(k0, strip_pointer_metadata(a as pointer) as *T, a.len(), va) &*&
        array_at_lft::<T>(k0, strip_pointer_metadata(b as pointer) as *T, b.len(), vb)
    } else if close_own {
        true
    } else {
        full_borrow(k, <[T]>.full_borrow_content(t, a)) &*&
        full_borrow(k, <[T]>.full_borrow_content(t, b))
    };

pred slice_ranges_post(cap: usize, head: usize, len: usize, is_full: bool, a_start: usize, a_end: usize, b_start: usize, b_end: usize, start: usize, end: usize) =
    0 <= start &*& start <= end &*& end <= len &*&
    (!is_full || (start == 0 && end == len)) &*&
    0 <= a_start &*& a_start <= a_end &*& a_end <= cap &*&
    0 <= b_start &*& b_start <= b_end &*& b_end <= cap &*&
    slice_ranges_geom(cap, head, len, start, end, a_start, a_end - a_start, b_start, b_end - b_start) == true;

pred as_slices_pre<T, A>(raw: bool, tuple_own: bool, k: lifetime_t, t: thread_id_t, self_: *VecDeque<T, A>, alloc_id: alloc_id_t, ptr: *T, cap: usize, head: usize, len: usize) =
    [_]VecDeque_share_(k, t, self_, alloc_id, ptr, cap, head, len) &*&
    pointer_within_limits(ptr) == true &*& pointer_within_limits(ptr + cap) == true &*&
    if raw { true } else {
        if head <= cap - len {
            [_]array_share::<T>(k, t, ptr + head, len)
        } else {
            [_]array_share::<T>(k, t, ptr + head, cap - head) &*&
            [_]array_share::<T>(k, t, ptr, len - (cap - head))
        }
    };

pred as_slices_post<T>(raw: bool, tuple_own: bool, k: lifetime_t, t: thread_id_t, ptr: *T, cap: usize, head: usize, len: usize, res0: *[T], res1: *[T]) =
    (if len == 0 {
        strip_pointer_metadata(res0 as pointer) as *T == ptr &*& res0.len() == 0 &*&
        strip_pointer_metadata(res1 as pointer) as *T == ptr &*& res1.len() == 0
    } else if head <= cap - len {
        strip_pointer_metadata(res0 as pointer) as *T == ptr + head &*& res0.len() == len &*&
        strip_pointer_metadata(res1 as pointer) as *T == ptr &*& res1.len() == 0
    } else {
        strip_pointer_metadata(res0 as pointer) as *T == ptr + head &*& res0.len() == cap - head &*&
        strip_pointer_metadata(res1 as pointer) as *T == ptr &*& res1.len() == len - (cap - head)
    }) &*&
    if raw || tuple_own { true } else {
        [_](<[T]>.share(k, t, res0)) &*& [_](<[T]>.share(k, t, res1))
    };

pred as_mut_slices_pre<T, A>(raw: bool, tuple_own: bool, k: lifetime_t, t: thread_id_t, self_: *VecDeque<T, A>, alloc_id: alloc_id_t, ptr: *T, cap: usize, head: usize, len: usize) =
    if raw {
        *self_ |-> ?self0 &*&
        VecDeque_(t, self0, alloc_id, ptr, cap, head, len) &*&
        ring_buf::<T>(alloc_id.lft, t, ptr, cap, head, len, ?elems)
    } else {
        full_borrow(k, <VecDeque<T, A>>.full_borrow_content(t, self_))
    };

pred as_mut_slices_post<T, A>(raw: bool, tuple_own: bool, k: lifetime_t, t: thread_id_t, self_: *VecDeque<T, A>, alloc_id: alloc_id_t, ptr: *T, cap: usize, head: usize, len: usize, res0: *mut [T], res1: *mut [T]) =
    if raw {
        *self_ |-> ?self0 &*&
        VecDeque_(t, self0, alloc_id, ptr, cap, head, len) &*&
        ring_slices::<T>(alloc_id.lft, ptr, cap, head, len, ?front, ?back) &*&
        foreach(front, own::<T>(t)) &*& foreach(back, own::<T>(t)) &*&
        (if len == 0 {
            strip_pointer_metadata(res0 as pointer) as *T == ptr &*& res0.len() == 0 &*&
            strip_pointer_metadata(res1 as pointer) as *T == ptr &*& res1.len() == 0 &*&
            front == nil &*& back == nil
        } else if head <= cap - len {
            strip_pointer_metadata(res0 as pointer) as *T == ptr + head &*& res0.len() == len &*&
            strip_pointer_metadata(res1 as pointer) as *T == ptr &*& res1.len() == 0 &*&
            length(front) == len &*& back == nil
        } else {
            strip_pointer_metadata(res0 as pointer) as *T == ptr + head &*& res0.len() == cap - head &*&
            strip_pointer_metadata(res1 as pointer) as *T == ptr &*& res1.len() == len - (cap - head) &*&
            length(front) == cap - head &*& length(back) == len - (cap - head)
        })
    } else if tuple_own {
        true
    } else {
        full_borrow(k, <[T]>.full_borrow_content(t, res0)) &*&
        full_borrow(k, <[T]>.full_borrow_content(t, res1))
    };

pred pair_mode(close_own: bool) = true;
pred stash_array<T>(k: lifetime_t, p: *T, n: usize, vs: list<T>) = array_at_lft::<T>(k, p, n, vs);
pred stash_array_<T>(k: lifetime_t, p: *T, n: usize) = array_at_lft_::<T>(k, p, n, _);
pred stash_ring_uninit<T>(k: lifetime_t, ptr: *T, cap: usize, head: usize, dlen: usize) =
    if std::mem::size_of::<T>() == 0 {
        pointer_within_limits(ptr) == true &*& ptr as usize % std::mem::align_of::<T>() == 0
    } else if head <= cap - dlen {
        array_at_lft_::<T>(k, ptr, head, _) &*&
        array_at_lft_::<T>(k, ptr + head + dlen, cap - head - dlen, _)
    } else {
        array_at_lft_::<T>(k, ptr + (dlen - (cap - head)), head - (dlen - (cap - head)), _)
    };

pred slice_iter_mut_pre<T>(k: lifetime_t, k0: lifetime_t, t: thread_id_t, s: *mut [T]) =
    full_borrow(k, array_at_lft_fbc::<T>(k0, t, strip_pointer_metadata(s as pointer) as *T, s.len())) &*&
    lifetime_inclusion(k, k0) == true;

lem subrange_eq_from_outer<t>(xs: list<t>, ys: list<t>, s: i32, l: i32, a: i32, la: i32)
    req 0 <= s &*& s <= a &*& 0 <= la &*& a + la <= s + l &*& s + l <= length(xs) &*& length(xs) == length(ys) &*&
        take(l, drop(s, xs)) == take(l, drop(s, ys));
    ens take(la, drop(a, xs)) == take(la, drop(a, ys));
{
    let off = a - s;
    take_drop_commute(drop(s, xs), off, l - off);
    take_drop_commute(drop(s, ys), off, l - off);
    drop_drop_add(xs, s, off);
    drop_drop_add(ys, s, off);
    assert take(l - off, drop(a, xs)) == take(l - off, drop(a, ys));
    take_take_min(drop(a, xs), la, l - off);
    take_take_min(drop(a, ys), la, l - off);
}

lem ring_slice_preserve_disjoint_seg<T>(slots0: list<option<T>>, seg: list<option<T>>, cap: usize, d: usize, n: usize, ks: usize, kl: usize)
    req length(slots0) == cap &*& length(seg) == n &*&
        0 <= d &*& 0 <= n &*& d + n <= cap &*&
        0 <= ks &*& 0 <= kl &*& kl <= cap &*& (if cap == 0 { ks == 0 } else { ks < cap }) &*&
        in_arc_disjoint(cap, d, n, ks, kl) == true;
    ens ring_slice(append(take(d, slots0), append(seg, drop(d + n, slots0))), cap, ks, kl) == ring_slice(slots0, cap, ks, kl);
{
    let slots1 = append(take(d, slots0), append(seg, drop(d + n, slots0)));
    length_take_exact(d, slots0);
    length_drop_exact(d + n, slots0);
    length_append(seg, drop(d + n, slots0));
    length_append(take(d, slots0), append(seg, drop(d + n, slots0)));
    take_append_le(take(d, slots0), append(seg, drop(d + n, slots0)), d);
    take_length(take(d, slots0));
    drop_append_ge(take(d, slots0), append(seg, drop(d + n, slots0)), d + n);
    drop_append_ge(seg, drop(d + n, slots0), n);
    if ks + kl <= cap {
        if kl == 0 || n == 0 {
            if kl != 0 {
                if ks + kl <= d {
                    subrange_eq_from_outer(slots1, slots0, 0, d, ks, kl);
                } else if d <= ks {
                    subrange_eq_from_outer(slots1, slots0, d + n, cap - d - n, ks, kl);
                } else {
                    subrange_eq_from_outer(slots1, slots0, 0, d, ks, d - ks);
                    subrange_eq_from_outer(slots1, slots0, d, cap - d, d, ks + kl - d);
                    take_drop_append_split(slots0, ks, d - ks, ks + kl - d);
                    take_drop_append_split(slots1, ks, d - ks, ks + kl - d);
                }
            }
        } else if ks + kl <= d {
            subrange_eq_from_outer(slots1, slots0, 0, d, ks, kl);
        } else {
            subrange_eq_from_outer(slots1, slots0, d + n, cap - d - n, ks, kl);
        }
    } else {
        let hl = cap - ks;
        let tl = kl - hl;
        if n == 0 {
            if ks + hl <= d {
                subrange_eq_from_outer(slots1, slots0, 0, d, ks, hl);
            } else if d <= ks {
                subrange_eq_from_outer(slots1, slots0, d, cap - d, ks, hl);
            } else {
                subrange_eq_from_outer(slots1, slots0, 0, d, ks, d - ks);
                subrange_eq_from_outer(slots1, slots0, d, cap - d, d, ks + hl - d);
                take_drop_append_split(slots0, ks, d - ks, ks + hl - d);
                take_drop_append_split(slots1, ks, d - ks, ks + hl - d);
            }
            if tl <= d {
                subrange_eq_from_outer(slots1, slots0, 0, d, 0, tl);
            } else {
                subrange_eq_from_outer(slots1, slots0, 0, d, 0, d);
                subrange_eq_from_outer(slots1, slots0, d, cap - d, d, tl - d);
                take_drop_append_split(slots0, 0, d, tl - d);
                take_drop_append_split(slots1, 0, d, tl - d);
            }
        } else {
            subrange_eq_from_outer(slots1, slots0, d + n, cap - d - n, ks, hl);
            subrange_eq_from_outer(slots1, slots0, 0, d, 0, tl);
        }
    }
}


lem copy_slice_extends_ring_valid<T>(slots0: list<option<T>>, slots1: list<option<T>>, cap: usize, head: usize, cur_len: usize, elems: list<T>, src_vs: list<T>)
    req length(slots0) == cap &*& length(slots1) == cap &*&
        0 <= head &*& 0 <= cur_len &*& cur_len + length(src_vs) <= cap &*& cap <= isize::MAX &*&
        (if cap == 0 { head == 0 } else { head < cap }) &*&
        std::mem::size_of::<T>() > 0 &*&
        ring_slots_valid::<T>(slots0, cap, head, cur_len, elems) == true &*&
        (if length(src_vs) <= cap - wrap_add_val(head, cur_len, cap) {
            take(wrap_add_val(head, cur_len, cap), slots1) == take(wrap_add_val(head, cur_len, cap), slots0) &&
            take(length(src_vs), drop(wrap_add_val(head, cur_len, cap), slots1)) == map(some, src_vs) &&
            drop(wrap_add_val(head, cur_len, cap) + length(src_vs), slots1) == drop(wrap_add_val(head, cur_len, cap) + length(src_vs), slots0)
        } else {
            take(length(src_vs) - (cap - wrap_add_val(head, cur_len, cap)), slots1) == map(some, drop(cap - wrap_add_val(head, cur_len, cap), src_vs)) &&
            take(wrap_add_val(head, cur_len, cap) - (length(src_vs) - (cap - wrap_add_val(head, cur_len, cap))), drop(length(src_vs) - (cap - wrap_add_val(head, cur_len, cap)), slots1)) ==
                take(wrap_add_val(head, cur_len, cap) - (length(src_vs) - (cap - wrap_add_val(head, cur_len, cap))), drop(length(src_vs) - (cap - wrap_add_val(head, cur_len, cap)), slots0)) &&
            drop(wrap_add_val(head, cur_len, cap), slots1) == map(some, take(cap - wrap_add_val(head, cur_len, cap), src_vs))
        });
    ens ring_slots_valid::<T>(slots1, cap, head, cur_len + length(src_vs), append(elems, src_vs)) == true;
{
    let slen = length(src_vs);
    if slen == 0 {
        match src_vs { nil => {} cons(h_, t_) => {} }
        append_nil(elems);
        let dst = wrap_add_val(head, cur_len, cap);
        append_take_drop_eq(slots0, dst);
        append_take_drop_eq(slots1, dst);
    } else {
        let dst = wrap_add_val(head, cur_len, cap);
        ring_slots_valid_to_slice(slots0, cap, head, cur_len, elems);
        ring_slice_split(slots1, cap, head, cur_len, slen);
        if slen <= cap - dst {
            // Prove ring_slice(slots1, cap, head, cur_len) == ring_slice(slots0, cap, head, cur_len)
            if cur_len > 0 {
                if head + cur_len <= cap {
                    if head + cur_len <= dst {
                        subrange_eq_from_outer(slots0, slots1, 0, dst, head, cur_len);
                    } else {
                        // dst == 0 when head + cur_len == cap; then head >= dst + slen since cur_len + slen <= cap
                        length_drop(dst + slen, slots0);
                        take_length(drop(dst + slen, slots0));
                        take_length(drop(dst + slen, slots1));
                        subrange_eq_from_outer(slots0, slots1, dst + slen, cap - (dst + slen), head, cur_len);
                    }
                } else {
                    // head + cur_len > cap => dst == head + cur_len - cap, and dst + slen <= head
                    let hl = cap - head;
                    let tl = cur_len - hl;
                    subrange_eq_from_outer(slots0, slots1, 0, dst, 0, tl);
                    length_drop(dst + slen, slots0);
                    take_length(drop(dst + slen, slots0));
                    take_length(drop(dst + slen, slots1));
                    subrange_eq_from_outer(slots0, slots1, dst + slen, cap - (dst + slen), head, hl);
                }
            }
            // ring_slice(slots1, cap, dst, slen) == map(some, src_vs) is immediate
        } else {
            // slen > cap - dst => head + cur_len == dst (cannot be wrapped since cur_len + slen <= cap)
            let wlen = slen - (cap - dst);
            if cur_len > 0 {
                subrange_eq_from_outer(slots0, slots1, wlen, dst - wlen, head, cur_len);
            }
            length_drop(dst, slots1);
            take_length(drop(dst, slots1));
            length_map_eq(some, src_vs);
            map_take(some, cap - dst, src_vs);
            map_drop(some, cap - dst, src_vs);
            append_take_drop_eq(map(some, src_vs), cap - dst);
        }
        map_append_eq(some, elems, src_vs);
        length_append(elems, src_vs);
        ring_slice_to_slots_valid(slots1, cap, head, cur_len + slen, append(elems, src_vs));
    }
}

lem finish_contiguous_slice_borrow<T, A>(k: lifetime_t, klong: lifetime_t, t: thread_id_t, self_: *VecDeque<T, A>)
    nonghost_callers_only
    req lifetime_inclusion(k, klong) == true &*&
        lifetime_inclusion(k, lft_of_type::<A>()) == true &*&
        close_full_borrow_token_strong(klong, <VecDeque<T, A>>.full_borrow_content(t, self_), ?q, k) &*&
        *self_ |-> ?self1 &*&
        VecDeque_(t, self1, ?aid, ?ptr, ?cap, ?head, ?len) &*&
        ring_buf::<T>(aid.lft, t, ptr, cap, head, len, ?elems) &*&
        head <= cap - len;
    ens [q]lifetime_token(k) &*&
        full_borrow(k, array_at_lft_fbc::<T>(aid.lft, t, ptr + head, len)) &*&
        lifetime_inclusion(k, aid.lft) == true &*&
        ptr + head != 0 &*&
        pointer_within_limits(ptr + head) == true &*&
        ((ptr + head) as usize) % std::mem::align_of::<T>() == 0 &*&
        len * std::mem::size_of::<T>() <= isize::MAX;
{
    VecDeque_inv2();
    open ring_buf::<T>(aid.lft, t, ptr, cap, head, len, elems);
    raw_vec::buf_mem_inv();
    close ring_buf::<T>(aid.lft, t, ptr, cap, head, len, elems);
    ptr_within_limits_range(ptr, cap, head);
    ptr_add_nonnull(ptr, head);
    ptr_add_aligned(ptr, head);
    if std::mem::size_of::<T>() != 0 {
        mul_mono_l(len, cap, std::mem::size_of::<T>());
    }
    ring_buf_to_slices::<T>(aid.lft, t, ptr, cap, head, len);
    open ring_slices::<T>(aid.lft, ptr, cap, head, len, ?vf, ?vb);
    open foreach(vb, own::<T>(t));
    close array_at_lft_fbc::<T>(aid.lft, t, ptr + head, len)();
    {
        pred Ctx() =
            *self_ |-> self1 &*&
            VecDeque_(t, self1, aid, ptr, cap, head, len) &*&
            if std::mem::size_of::<T>() == 0 {
                pointer_within_limits(ptr) == true &*& ptr as usize % std::mem::align_of::<T>() == 0
            } else {
                array_at_lft_::<T>(aid.lft, ptr, head, _) &*&
                array_at_lft_::<T>(aid.lft, ptr + head + len, cap - head - len, _)
            };
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, array_at_lft_fbc::<T>(aid.lft, t, ptr + head, len), klong, <VecDeque<T, A>>.full_borrow_content(t, self_))() {
            open Ctx();
            open array_at_lft_fbc::<T>(aid.lft, t, ptr + head, len)();
            assert array_at_lft::<T>(aid.lft, ptr + head, len, ?vf1);
            close foreach(nil, own::<T>(t));
            close ring_slices::<T>(aid.lft, ptr, cap, head, len, vf1, nil);
            ring_slices_to_buf::<T>(aid.lft, t, ptr, cap, head, len);
            close collections::vec_deque::VecDeque_own::<T, A>(t, self1);
            open_points_to(self_);
            close_points_to(&(*self_).buf);
            close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self_)();
        } {
            close Ctx();
            close_full_borrow_strong(klong, <VecDeque<T, A>>.full_borrow_content(t, self_), array_at_lft_fbc::<T>(aid.lft, t, ptr + head, len));
            full_borrow_mono(klong, k, array_at_lft_fbc::<T>(aid.lft, t, ptr + head, len));
            lifetime_inclusion_trans(k, lft_of_type::<A>(), aid.lft);
        }
    }
}

@*/

fn usize_wrapping_add__VeriFast_wrapper(a: usize, b: usize) -> usize
//@ req true;
//@ ens result == (if a + b <= usize::MAX { a + b } else { a + b - usize::MAX - 1 });
//@ assume_correct
{
    a.wrapping_add(b)
}

fn usize_abs_diff__VeriFast_wrapper(a: usize, b: usize) -> usize
//@ req true;
//@ ens result == (if a >= b { a - b } else { b - a });
//@ assume_correct
{
    a.abs_diff(b)
}

unsafe fn usize_unchecked_sub__VeriFast_wrapper(a: usize, b: usize) -> usize
//@ req b <= a;
//@ ens result == a - b;
//@ assume_correct
{
    unsafe { a.unchecked_sub(b) }
}

fn cmp_min_usize__VeriFast_wrapper(a: usize, b: usize) -> usize
//@ req true;
//@ ens result == (if a <= b { a } else { b });
//@ assume_correct
{
    cmp::min(a, b)
}

unsafe fn slice_split_at__VeriFast_wrapper<'a, T>(s: &'a [T], mid: usize) -> (&'a [T], &'a [T])
//@ req mid <= s.len();
//@ ens result.0 as *T == s as *T &*& result.0.len() == mid &*& result.1 as *T == (s as *T) + mid &*& result.1.len() == s.len() - mid;
//@ assume_correct
{
    s.split_at(mid)
}

unsafe fn WrappedIndex_eq__VeriFast_wrapper<'a, 'b>(a: &'a WrappedIndex, b: &'b WrappedIndex) -> bool
//@ req [?fa](*a |-> ?av) &*& [?fb](*b |-> ?bv);
//@ ens [fa](*a |-> av) &*& [fb](*b |-> bv) &*& result == (av.0 == bv.0);
//@ assume_correct
{
    PartialEq::eq(a, b)
}

unsafe fn WrappedIndex_lt_usize__VeriFast_wrapper<'a, 'b>(a: &'a WrappedIndex, b: &'b usize) -> bool
//@ req [?fa](*a |-> ?av) &*& [?fb](*b |-> ?bv);
//@ ens [fa](*a |-> av) &*& [fb](*b |-> bv) &*& result == (av.0 < bv);
//@ assume_correct
{
    PartialOrd::lt(a, b)
}

unsafe fn WrappedIndex_le_usize__VeriFast_wrapper<'a, 'b>(a: &'a WrappedIndex, b: &'b usize) -> bool
//@ req [?fa](*a |-> ?av) &*& [?fb](*b |-> ?bv);
//@ ens [fa](*a |-> av) &*& [fb](*b |-> bv) &*& result == (av.0 <= bv);
//@ assume_correct
{
    PartialOrd::le(a, b)
}

unsafe fn WrappedIndex_add_usize__VeriFast_wrapper(a: WrappedIndex, b: usize) -> usize
//@ req true;
//@ ens result == (if a.0 + b <= usize::MAX { a.0 + b } else { a.0 + b - usize::MAX - 1 });
//@ assume_correct
{
    a + b
}

unsafe fn usize_sub_maybe_wrap__VeriFast_wrapper(a: usize, b: usize) -> usize
//@ req true;
//@ ens result == (if a >= b { a - b } else { a + usize::MAX + 1 - b });
//@ assume_correct
{
    a - b
}

unsafe fn Option_expect_usize__VeriFast_wrapper(opt: Option<usize>, msg: &str) -> usize
//@ req [?f](msg as *u8)[..msg.len()] |-> ?cs;
//@ ens [f](msg as *u8)[..msg.len()] |-> cs &*& opt == std::option::Option::Some(result);
//@ assume_correct
{
    opt.expect(msg)
}

unsafe fn shrink_tail_outside__VeriFast_wrapper<T, A: Allocator>(
    start: usize,
    end: usize,
    deque: &VecDeque<T, A>,
) -> bool
//@ req [_]VecDeque_share_(?k, ?t, deque, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k) &*& head + len <= usize::MAX;
//@ ens [q]lifetime_token(k) &*& result == (start <= head + len && head + len <= end);
//@ assume_correct
{
    (start..=end).contains(&(deque.head + deque.len))
}

unsafe fn mem_forget__VeriFast_wrapper<X>(x: X)
//@ req true;
//@ ens true;
//@ assume_correct
{
    mem::forget(x);
}

unsafe fn ptr_swap__VeriFast_wrapper<T>(x: *mut T, y: *mut T)
//@ req ptr_swap_pre(?k, x, y, ?same, ?vx, ?vy) &*& [?qa]lifetime_token(k);
//@ ens ptr_swap_post(k, x, y, same, vx, vy) &*& [qa]lifetime_token(k);
//@ assume_correct
{
    unsafe { ptr::swap(x, y) }
}

// Narrow 1-line wrapper for `core::ptr::copy_nonoverlapping` on maybe-uninit bytes (`|-?->`),
// matching Rust's documented semantics and VeriFast 26.10's `ptr::copy` spec (`std/lib.rsspec:551`),
// since `std/lib.rsspec:577` overly restricts `copy_nonoverlapping` to initialized `|->` values.
unsafe fn ptr_copy_nonoverlapping_bytes__VeriFast_wrapper<T>(src: *const T, dst: *mut T, count: usize)
/*@
req [?f](src as *u8)[..count * std::mem::size_of::<T>()] |-?-> ?bs &*&
    (dst as *u8)[..count * std::mem::size_of::<T>()] |-?-> _ &*&
    src != 0 &*& dst != 0 &*&
    src as usize % std::mem::align_of::<T>() == 0 &*&
    dst as usize % std::mem::align_of::<T>() == 0 &*&
    count * std::mem::size_of::<T>() <= isize::MAX;
@*/
/*@
ens [f](src as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs &*&
    (dst as *u8)[..count * std::mem::size_of::<T>()] |-?-> bs;
@*/
//@ assume_correct
{
    unsafe { ptr::copy_nonoverlapping(src, dst, count) }
}

unsafe fn slice_range__VeriFast_wrapper<R: RangeBounds<usize>>(range: R, len: usize) -> Range<usize>
/*@
req thread_token(?t) &*& <R>.own(t, range);
@*/
/*@
ens thread_token(t) &*&
    0 <= result.start &*& result.start <= result.end &*& result.end <= len &*&
    (if typeid(R) == typeid(std::ops::Range<usize>) {
        std::str::str_slice_index_range::<R>(range) == pair(result.start, result.end)
    } else { true });
@*/
//@ assume_correct
{
    slice::range(range, ..len)
}

unsafe fn slice_ranges_full__VeriFast_wrapper<T, A: Allocator>(
    deque: &VecDeque<T, A>,
    len: usize,
) -> (Range<usize>, Range<usize>)
/*@
req thread_token(?t) &*&
    [_]VecDeque_share_(?k, t, deque, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*& [?q]lifetime_token(k) &*&
    0 <= len &*& len <= cap;
@*/
/*@
ens thread_token(t) &*& [q]lifetime_token(k) &*&
    slice_ranges_post(cap, head, len, true, result.0.start, result.0.end, result.1.start, result.1.end, 0, len);
@*/
//@ assume_correct
{
    deque.slice_ranges(.., len)
}

unsafe fn make_slice_pair__VeriFast_wrapper<'a, T>(a: &'a [T], b: &'a [T]) -> (&'a [T], &'a [T])
/*@
req thread_token(?t) &*& pair_mode(?close_own) &*&
    if close_own { [_](<[T]>.share('a, t, a)) &*& [_](<[T]>.share('a, t, b)) } else { true };
@*/
/*@
ens thread_token(t) &*& result.0 == a &*& result.1 == b &*&
    (if close_own { <(&'a [T], &'a [T])>.own(t, result) } else { true });
@*/
//@ assume_correct
{
    (a, b)
}

unsafe fn make_mut_slice_pair__VeriFast_wrapper<'a, T>(a: &'a mut [T], b: &'a mut [T]) -> (&'a mut [T], &'a mut [T])
/*@
req thread_token(?t) &*& make_mut_slice_pair_pre::<T>(?raw, ?close_own, 'a, ?k0, t, a, b, ?va, ?vb);
@*/
/*@
ens thread_token(t) &*& result.0 == a &*& result.1 == b &*&
    make_mut_slice_pair_post::<T>(raw, close_own, 'a, k0, t, result.0, result.1, va, vb) &*&
    (if !raw && close_own { <(&'a mut [T], &'a mut [T])>.own(t, result) } else { true });
@*/
//@ assume_correct
{
    (a, b)
}

unsafe fn make_range_pair__VeriFast_wrapper<X>(a: Range<usize>, b: Range<usize>) -> (Range<usize>, Range<usize>)
/*@
req thread_token(?t) &*& pair_mode(?close_own);
@*/
/*@
ens thread_token(t) &*& result.0 == a &*& result.1 == b &*&
    (if close_own { <(std::ops::Range<usize>, std::ops::Range<usize>)>.own(t, result) } else { true });
@*/
//@ assume_correct
{
    (a, b)
}

unsafe fn slice_iter__VeriFast_wrapper<'a, T>(s: &'a [T]) -> slice::Iter<'a, T>
/*@
req thread_token(?t) &*& [_](<[T]>.share('a, t, s)) &*& [?q]lifetime_token('a);
@*/
/*@
ens thread_token(t) &*& <std::slice::Iter<'a, T>>.own(t, result) &*& [q]lifetime_token('a);
@*/
//@ assume_correct
{
    s.iter()
}

unsafe fn slice_iter_mut__VeriFast_wrapper<'a, T>(s: &'a mut [T]) -> slice::IterMut<'a, T>
/*@
req thread_token(?t) &*& slice_iter_mut_pre::<T>('a, ?k0, t, s) &*& [?q]lifetime_token('a);
@*/
/*@
ens thread_token(t) &*& <std::slice::IterMut<'a, T>>.own(t, result) &*& [q]lifetime_token('a);
@*/
//@ assume_correct
{
    s.iter_mut()
}

unsafe fn slice_get_unchecked_mut_from__VeriFast_wrapper<'a, T>(s: &'a mut [T], begin: usize) -> &'a mut [T]
//@ req 0 <= begin &*& begin <= s.len();
//@ ens strip_pointer_metadata(result as pointer) as *T == (strip_pointer_metadata(s as pointer) as *T) + begin &*& result.len() == s.len() - begin;
//@ assume_correct
{
    unsafe { s.get_unchecked_mut(begin..) }
}

unsafe fn Allocator_clone__VeriFast_wrapper<'a, A: Allocator + Clone>(alloc: &'a A) -> A
//@ req thread_token(?t) &*& [_]std::alloc::Allocator_share('a, t, alloc, ?alloc_id) &*& [?q]lifetime_token('a);
//@ ens thread_token(t) &*& [q]lifetime_token('a) &*& std::alloc::Allocator::<A>(t, result, alloc_id);
//@ assume_correct
{
    alloc.clone()
}

unsafe fn Option_expect_ref_mut__VeriFast_wrapper<'a, 'm, T>(opt: Option<&'a mut T>, msg: &'m str) -> &'a mut T
//@ req thread_token(?t) &*& <std::option::Option<&'a mut T>>.own(t, opt) &*& [?f](msg as *u8)[..msg.len()] |-> ?cs;
//@ ens thread_token(t) &*& full_borrow('a, <T>.full_borrow_content(t, result)) &*& [f](msg as *u8)[..msg.len()] |-> cs;
//@ assume_correct
{
    opt.expect(msg)
}

unsafe fn call_pred__VeriFast_wrapper<T, F: FnMut(&mut T) -> bool>(f: *mut F, element: &mut T) -> bool
//@ req thread_token(?t) &*& *f |-> ?f0 &*& <F>.own(t, f0) &*& full_borrow(?k, <T>.full_borrow_content(t, element));
//@ ens thread_token(t) &*& *f |-> ?f1 &*& <F>.own(t, f1);
//@ assume_correct
{
    unsafe { (*f)(element) }
}

unsafe fn append_copy_one__VeriFast_wrapper<T, A: Allocator>(
    dq: &mut VecDeque<T, A>,
    dst: WrappedIndex,
    src: &[T],
)
/*@
req [_]VecDeque_share_(?k_s, ?t, dq, ?aid, ?ptr, ?cap, ?head, ?dlen) &*& [?q_s]lifetime_token(k_s) &*&
    [?qa]lifetime_token(aid.lft) &*&
    exists::<pair<usize, list<T>>>(pair(?offset, ?elems)) &*&
    std::mem::size_of::<T>() > 0 &*&
    0 <= offset &*& offset + src.len() <= cap &*&
    dlen <= offset &*& offset == length(elems) &*&
    dst.0 == (if head + offset >= cap { head + offset - cap } else { head + offset }) &*&
    (if cap == 0 { dst.0 == 0 } else { dst.0 < cap }) &*&
    [?fs](src as *T)[..src.len()] |-> ?vs &*&
    raw_vec::buf_mem(aid.lft, ptr, cap, ?slots0) &*&
    ring_slots_valid::<T>(slots0, cap, head, offset, elems) == true;
@*/
/*@
ens [q_s]lifetime_token(k_s) &*& [qa]lifetime_token(aid.lft) &*&
    [fs](src as *T)[..src.len()] |-> vs &*&
    raw_vec::buf_mem(aid.lft, ptr, cap, ?slots1) &*&
    length(slots1) == cap &*&
    ring_slots_valid::<T>(slots1, cap, head, offset + src.len(), append(elems, vs)) == true;
@*/
{
    //@ VecDeque_share__inv();
    unsafe {
        dq.copy_slice(dst, src);
    }
    //@ assert raw_vec::buf_mem(aid.lft, ptr, cap, ?slots1);
    //@ copy_slice_extends_ring_valid(slots0, slots1, cap, head, offset, elems, vs);
}

unsafe fn slice_rotate_left__VeriFast_wrapper<'a, T>(s: &'a mut [T], mid: usize)
//@ req (strip_pointer_metadata(s as pointer) as *T)[..s.len()] |-> ?vs &*& 0 <= mid &*& mid <= s.len();
//@ ens (strip_pointer_metadata(s as pointer) as *T)[..s.len()] |-> append(drop(mid, vs), take(mid, vs));
//@ assume_correct
{
    s.rotate_left(mid)
}

unsafe fn slice_rotate_right__VeriFast_wrapper<'a, T>(s: &'a mut [T], k: usize)
//@ req (strip_pointer_metadata(s as pointer) as *T)[..s.len()] |-> ?vs &*& 0 <= k &*& k <= s.len();
//@ ens (strip_pointer_metadata(s as pointer) as *T)[..s.len()] |-> append(drop(s.len() - k, vs), take(s.len() - k, vs));
//@ assume_correct
{
    s.rotate_right(k)
}

unsafe fn slice_from_raw_parts_mut_at_lft__VeriFast_wrapper<'a, T>(data: *mut T, len: usize) -> &'a mut [T]
/*@
req data != 0 &*& data as usize % std::mem::align_of::<T>() == 0 &*& len * std::mem::size_of::<T>() <= isize::MAX &*&
    exists::<lifetime_t>(?k0) &*& exists::<thread_id_t>(?t) &*&
    full_borrow('a, array_at_lft_fbc::<T>(k0, t, data, len)) &*& lifetime_inclusion('a, k0) == true;
@*/
/*@
ens strip_pointer_metadata(result as pointer) as *T == data &*& result.len() == len &*&
    full_borrow('a, <[T]>.full_borrow_content(t, result));
@*/
//@ assume_correct
{
    unsafe { slice::from_raw_parts_mut(data, len) }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Clone, A: Allocator + Clone> Clone for VecDeque<T, A> {
    fn clone(&self) -> Self {
        let mut deq = Self::with_capacity_in(self.len(), self.allocator().clone());
        deq.extend(self.iter().cloned());
        deq
    }

    /// Overwrites the contents of `self` with a clone of the contents of `source`.
    ///
    /// This method is preferred over simply assigning `source.clone()` to `self`,
    /// as it avoids reallocation if possible.
    fn clone_from(&mut self, source: &Self) {
        self.clear();
        self.extend(source.iter().cloned());
    }
}

/// Runs the destructor for all items in the slice when it gets dropped (normally or
/// during unwinding).
struct Dropper<'a, T>(&'a mut [T]);

/*@
pred_ctor Dropper_slot<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, q: real, cid: usize)() =
    [1/2]ghost_cell::<bool>(cid, ?done) &*&
    [q]lifetime_token(k) &*&
    if done {
        array_at_lft_::<T>(k, p, n, _)
    } else {
        array_at_lft::<T>(k, p, n, ?vs) &*& foreach(vs, own::<T>(t))
    };

lem Dropper_slot_finish<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, q: real, cid: usize)
    req Dropper_slot::<T>(k, t, p, n, q, cid)();
    ens array_at_lft_::<T>(k, p, n, _) &*& [q]lifetime_token(k);
{
    open Dropper_slot::<T>(k, t, p, n, q, cid)();
    assert [1/2]ghost_cell::<bool>(cid, ?done_d);
    leak [1/2]ghost_cell::<bool>(cid, done_d);
    if !done_d {
        array_at_lft_to_array_at_lft_(p);
        leak foreach(_, _);
    }
}

pred<'a, T> <collections::vec_deque::Dropper<'a, T>>.own(t, d) =
    exists::<lifetime_t>(?k) &*&
    exists::<real>(?q) &*&
    exists::<usize>(?cid) &*&
    exists::<usize>(?n) &*&
    ((d.0 as pointer).metadata == pointer_metadata_none || d.0.len() == n) &*&
    [1/2]ghost_cell::<bool>(cid, false) &*&
    full_borrow('a, Dropper_slot::<T>(k, t, strip_pointer_metadata(d.0 as pointer) as *T, n, q, cid));

lem collections::vec_deque::Dropper_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& <collections::vec_deque::Dropper<'a0, T>>.own(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& <collections::vec_deque::Dropper<'a1, T>>.own(t, collections::vec_deque::Dropper::<'a1, T> { 0: v.0 as *_ });
{
    open <collections::vec_deque::Dropper<'a0, T>>.own(t, v);
    assert exists::<lifetime_t>(?k) &*& exists::<real>(?q) &*& exists::<usize>(?cid) &*& exists::<usize>(?n);
    full_borrow_mono('a0, 'a1, Dropper_slot::<T>(k, t, strip_pointer_metadata(v.0 as pointer) as *T, n, q, cid));
    close exists::<lifetime_t>(k);
    close exists::<real>(q);
    close exists::<usize>(cid);
    close exists::<usize>(n);
    close <collections::vec_deque::Dropper<'a1, T>>.own(t, collections::vec_deque::Dropper::<'a1, T> { 0: v.0 as *_ });
}

lem collections::vec_deque::Dropper_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(collections::vec_deque::Dropper<'a, T>)) == true &*& <collections::vec_deque::Dropper<'a, T>>.own(?t0, ?v);
    ens type_interp::<T>() &*& <collections::vec_deque::Dropper<'a, T>>.own(t1, v);
{
    open <collections::vec_deque::Dropper<'a, T>>.own(t0, v);
    assert exists::<lifetime_t>(?k) &*& exists::<real>(?q) &*& exists::<usize>(?cid) &*& exists::<usize>(?n);
    let p = strip_pointer_metadata(v.0 as pointer) as *T;
    assume(is_Send(typeid(T)) == true);
    produce_lem_ptr_chunk implies(Dropper_slot::<T>(k, t0, p, n, q, cid), Dropper_slot::<T>(k, t1, p, n, q, cid))() {
        open Dropper_slot::<T>(k, t0, p, n, q, cid)();
        assert [1/2]ghost_cell::<bool>(cid, ?done);
        if !done {
            assert array_at_lft::<T>(k, p, n, ?vs);
            ghost_rec_perm_top_weaken(type_depth(typeid(T)));
            {
                pred pre() = foreach(vs, own::<T>(t0));
                pred post() = foreach(vs, own::<T>(t1));
                produce_lem_ptr_chunk with_type_interp_body<T>(pre, post)() {
                    open pre();
                    foreach_send::<T>(t0, t1, vs);
                    close post();
                } {
                    close pre();
                    with_type_interp::<T>();
                    open post();
                }
            }
            ghost_rec_perm_top_unweaken();
        }
        close Dropper_slot::<T>(k, t1, p, n, q, cid)();
    } {
        produce_lem_ptr_chunk implies(Dropper_slot::<T>(k, t1, p, n, q, cid), Dropper_slot::<T>(k, t0, p, n, q, cid))() {
            open Dropper_slot::<T>(k, t1, p, n, q, cid)();
            assert [1/2]ghost_cell::<bool>(cid, ?done);
            if !done {
                assert array_at_lft::<T>(k, p, n, ?vs);
                ghost_rec_perm_top_weaken(type_depth(typeid(T)));
                {
                    pred pre() = foreach(vs, own::<T>(t1));
                    pred post() = foreach(vs, own::<T>(t0));
                    produce_lem_ptr_chunk with_type_interp_body<T>(pre, post)() {
                        open pre();
                        foreach_send::<T>(t1, t0, vs);
                        close post();
                    } {
                        close pre();
                        with_type_interp::<T>();
                        open post();
                    }
                }
                ghost_rec_perm_top_unweaken();
            }
            close Dropper_slot::<T>(k, t0, p, n, q, cid)();
        } {
            full_borrow_implies('a, Dropper_slot::<T>(k, t0, p, n, q, cid), Dropper_slot::<T>(k, t1, p, n, q, cid));
        }
    }
    close exists::<lifetime_t>(k);
    close exists::<real>(q);
    close exists::<usize>(cid);
    close exists::<usize>(n);
    close <collections::vec_deque::Dropper<'a, T>>.own(t1, v);
}
@*/

unsafe fn drop_with_dropper__VeriFast_wrapper<'a, T>(front: *mut [T], back: &'a mut [T])
/*@
req thread_token(?t) &*& t == currentThread &*&
    exists::<lifetime_t>(?k) &*& exists::<real>(?q) &*&
    [q]lifetime_token(k) &*& [?qa]lifetime_token('a) &*&
    array_at_lft::<T>(k, strip_pointer_metadata(front as pointer) as *T, front.len(), ?vf) &*&
    foreach(vf, own::<T>(t)) &*&
    [1/2]ghost_cell::<bool>(?cid, false) &*&
    full_borrow('a, Dropper_slot::<T>(k, t, strip_pointer_metadata(back as pointer) as *T, back.len(), q, cid));
@*/
/*@
ens thread_token(t) &*& [q]lifetime_token(k) &*& [qa]lifetime_token('a) &*&
    array_at_lft_::<T>(k, strip_pointer_metadata(front as pointer) as *T, front.len(), _);
@*/
{
    let _back_dropper = Dropper(back);
    //@ close exists::<lifetime_t>(k);
    //@ close exists::<real>(q);
    //@ close exists::<usize>(cid);
    //@ close exists::<usize>(back.len());
    //@ close <collections::vec_deque::Dropper<'a, T>>.own(t, _back_dropper);
    //@ close_points_to_slice_at_lft(front);
    //@ open_points_to_at_lft(front, q);
    //@ close <[T]>.own(t, slice_of_elems(vf));
    unsafe {
        ptr::drop_in_place(front);
    }
    //@ close_points_to_at_lft_(front);
    //@ open_points_to_slice_at_lft_(front);
}

unsafe fn dropper_drop_body__VeriFast_wrapper<'a, T>(s: &'a mut [T])
/*@
req thread_token(?t) &*& t == currentThread &*&
    exists::<lifetime_t>(?k) &*& exists::<real>(?q) &*& exists::<usize>(?cid) &*&
    [?q_a]lifetime_token('a) &*&
    [1/2]ghost_cell::<bool>(cid, false) &*&
    full_borrow('a, Dropper_slot::<T>(k, t, strip_pointer_metadata(s as pointer) as *T, s.len(), q, cid));
@*/
/*@
ens thread_token(t) &*& [q_a]lifetime_token('a);
@*/
{
    //@ open_full_borrow(q_a, 'a, Dropper_slot::<T>(k, t, strip_pointer_metadata(s as pointer) as *T, s.len(), q, cid));
    //@ open Dropper_slot::<T>(k, t, strip_pointer_metadata(s as pointer) as *T, s.len(), q, cid)();
    //@ assert array_at_lft::<T>(k, strip_pointer_metadata(s as pointer) as *T, s.len(), ?vs);
    unsafe {
        //@ close_points_to_slice_at_lft(s);
        //@ open_points_to_at_lft(s, q);
        //@ close <[T]>.own(t, slice_of_elems(vs));
        ptr::drop_in_place(s);
        //@ close_points_to_at_lft_(s);
        //@ open_points_to_slice_at_lft_(s);
    }
    //@ ghost_cell_mutate(cid, true);
    //@ leak [1/2]ghost_cell::<bool>(cid, true);
    //@ close Dropper_slot::<T>(k, t, strip_pointer_metadata(s as pointer) as *T, s.len(), q, cid)();
    //@ close_full_borrow(Dropper_slot::<T>(k, t, strip_pointer_metadata(s as pointer) as *T, s.len(), q, cid));
    //@ leak full_borrow('a, Dropper_slot::<T>(k, t, strip_pointer_metadata(s as pointer) as *T, s.len(), q, cid));
}

unsafe fn write_iter_step__VeriFast_wrapper<T, A: Allocator>(
    d: &mut VecDeque<T, A>,
    dst: WrappedIndex,
    i: usize,
    element: T,
    written: &mut usize,
)
/*@
req *d |-> ?d0 &*&
    VecDeque_(?t, d0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
    [?qa]lifetime_token(alloc_id.lft) &*&
    0 <= dst.0 &*& 0 <= i &*& dst.0 + i < cap &*&
    raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots0) &*&
    *written |-> ?w0 &*& 0 <= w0 &*& w0 < usize::MAX;
@*/
/*@
ens *d |-> ?d1 &*&
    VecDeque_(t, d1, alloc_id, ptr, cap, head, dlen) &*&
    [qa]lifetime_token(alloc_id.lft) &*&
    raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots1) &*&
    length(slots1) == cap &*&
    (if std::mem::size_of::<T>() == 0 {
        raw_vec::all_eq_rv(slots1, of_u8s_::<T>(nil)) == true
    } else {
        slots1 == append(take(dst.0 + i, slots0), cons(some(element), drop(dst.0 + i + 1, slots0)))
    }) &*&
    *written |-> w0 + 1;
@*/
{
    //@ VecDeque_inv2();
    //@ raw_vec::buf_mem_inv();
    //@ let wi = dst.0 + i;
    //@ buf_mem_extract_slot::<T>(alloc_id.lft, ptr, cap, wi);
    //@ let k1 = begin_lifetime();
    //@ share_VecDeque(k1, d);
    // ignore-tidy-undocumented-unsafe
    unsafe {
        d.buffer_write(dst.add(i), element);
    }
    //@ end_lifetime(k1);
    //@ end_share_VecDeque(d);
    //@ open points_to_at_lft(alloc_id.lft, ptr + wi, element);
    //@ buf_mem_replace_slot::<T>(alloc_id.lft, ptr, cap, wi);
    //@ raw_vec::buf_mem_inv();
    *written += 1;
}

unsafe fn write_iter_guard_drop__VeriFast_wrapper<T, A: Allocator>(
    written: usize,
    deque: &mut VecDeque<T, A>,
)
/*@
req *deque |-> ?d0 &*&
    VecDeque_(?t, d0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
    0 <= written &*& dlen + written <= cap &*&
    raw_vec::buf_mem::<T>(alloc_id.lft, ptr, cap, ?slots) &*&
    exists::<list<T>>(?old_elems) &*& exists::<list<T>>(?new_elems) &*&
    length(old_elems) == dlen &*& length(new_elems) == written &*&
    ring_slots_valid::<T>(slots, cap, head, dlen, old_elems) == true &*&
    ring_slots_valid::<T>(slots, cap, wrap_add_val(head, dlen, cap), written, new_elems) == true &*&
    foreach(old_elems, own::<T>(t)) &*&
    foreach(new_elems, own::<T>(t));
@*/
/*@
ens *deque |-> ?d1 &*&
    d1.head == d0.head &*& d1.buf == d0.buf &*& d1.len == dlen + written &*&
    collections::vec_deque::VecDeque_own::<T, A>(t, d1);
@*/
{
    //@ VecDeque_inv2();
    //@ raw_vec::buf_mem_inv();
    //@ open VecDeque_(t, d0, alloc_id, ptr, cap, head, dlen);
    //@ open_points_to(deque);
    deque.len += written;
    //@ close_points_to(deque);
    /*@ {
    let all_elems = append(old_elems, new_elems);
    length_append(old_elems, new_elems);
    foreach_append(old_elems, new_elems);
    if cap == 0 {
        match old_elems { nil => {} cons(oh, ot) => {} }
        match new_elems { nil => {} cons(nh, nt) => {} }
    } else if std::mem::size_of::<T>() == 0 {
        let z = of_u8s_::<T>(nil);
        all_eq_rv_to_all_eq(slots, z);
        ring_valid_to_all_eq_elems(slots, cap, head, dlen, old_elems, z);
        ring_valid_to_all_eq_elems(slots, cap, wrap_add_val(head, dlen, cap), written, new_elems, z);
        map_append_eq(some, old_elems, new_elems);
        all_eq_append(map(some, old_elems), map(some, new_elems), z);
        zst_ring_valid_from_all_eq(slots, cap, head, dlen + written, all_elems, z);
    } else {
        ring_slots_valid_to_slice(slots, cap, head, dlen, old_elems);
        ring_slots_valid_to_slice(slots, cap, wrap_idx_val(head + dlen, cap), written, new_elems);
        map_append_eq(some, old_elems, new_elems);
        ring_slice_split(slots, cap, head, dlen, written);
        ring_slice_to_slots_valid(slots, cap, head, dlen + written, all_elems);
    }
    assert *deque |-> ?d1;
    close VecDeque_(t, d1, alloc_id, ptr, cap, head, dlen + written);
    close ring_buf(alloc_id.lft, t, ptr, cap, head, dlen + written, all_elems);
    close collections::vec_deque::VecDeque_own::<T, A>(t, d1);
    } @*/
}

impl<T> Drop for Dropper<'_, T> {
    fn drop(&mut self) {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            dropper_drop_body__VeriFast_wrapper(self.0);
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<#[may_dangle] T, A: Allocator> Drop for VecDeque<T, A> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& t == currentThread &*& <VecDeque<T, A>>.full_borrow_content(t, self)();
    //@ ens thread_token(t) &*& (*self).head |-> ?h &*& (*self).len |-> ?l &*& (*self).buf |-> ?b &*& struct_VecDeque_padding(self) &*& <collections::vec_deque::index::WrappedIndex>.own(t, h) &*& <raw_vec::RawVec<T, A>>.own(t, b);
    {
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, *self);
        //@ VecDeque_inv2();
        //@ assert VecDeque_(t, _, ?aid, ?ptr, ?cap, ?head, ?dlen);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), aid.lft);
        //@ let q_all = lifetime_token_trade(func_lft, 1/2, aid.lft);
        //@ let cid = create_ghost_cell::<bool>(false);
        //@ let b_len0 = if dlen == 0 || head <= cap - dlen { 0 } else { dlen - (cap - head) };
        //@ let k_s = begin_lifetime();
        {
            //@ let_lft 's = k_s;
            //@ close as_mut_slices_pre::<T, A>(true, false, 's, t, self, aid, ptr, cap, head, dlen);
            let (front, back) = self.as_mut_slices/*@::<T, A, 's>@*/();
            //@ open as_mut_slices_post::<T, A>(true, false, 's, t, self, aid, ptr, cap, head, dlen, front, back);
            //@ open ring_slices::<T>(aid.lft, ptr, cap, head, dlen, ?vf, ?vb);
            /*@ {
            if dlen == 0 {
                open array_at_lft::<T>(aid.lft, ptr + head, 0, vf);
                close array_at_lft_::<T>(aid.lft, ptr + head, 0, nil);
                close array_at_lft::<T>(aid.lft, ptr, 0, nil);
                close array_at_lft::<T>(aid.lft, ptr, 0, nil);
            } else if head <= cap - dlen {
                close array_at_lft::<T>(aid.lft, ptr, 0, nil);
            }
            } @*/
            //@ close Dropper_slot::<T>(aid.lft, t, ptr, b_len0, q_all/2, cid)();
            //@ borrow('s, Dropper_slot::<T>(aid.lft, t, ptr, b_len0, q_all/2, cid));
            // ignore-tidy-undocumented-unsafe
            unsafe {
                //@ close exists::<lifetime_t>(aid.lft);
                //@ close exists::<real>(q_all/2);
                drop_with_dropper__VeriFast_wrapper/*@::<T, 's>@*/(front, back);
            }
        }
        //@ end_lifetime(k_s);
        //@ borrow_end(k_s, Dropper_slot::<T>(aid.lft, t, ptr, b_len0, q_all/2, cid));
        //@ open Dropper_slot::<T>(aid.lft, t, ptr, b_len0, q_all/2, cid)();
        //@ assert [1/2]ghost_cell::<bool>(cid, ?done_d);
        //@ leak [1/2]ghost_cell::<bool>(cid, done_d);
        /*@ if !done_d {
            array_at_lft_to_array_at_lft_(ptr);
            leak foreach(_, _);
        } @*/
        //@ lifetime_token_trade_back(q_all, aid.lft);
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            if dlen == 0 {
                open array_at_lft_::<T>(aid.lft, ptr, 0, _);
                open array_at_lft_::<T>(aid.lft, ptr, 0, _);
                open array_at_lft_::<T>(aid.lft, ptr + head, 0, _);
            } else if head <= cap - dlen {
                open array_at_lft_::<T>(aid.lft, ptr, 0, _);
                zst_array_at_lft__consume::<T>(aid.lft, ptr + head, dlen);
            } else {
                zst_array_at_lft__consume::<T>(aid.lft, ptr, dlen - (cap - head));
                zst_array_at_lft__consume::<T>(aid.lft, ptr + head, cap - head);
            }
            let n_z = nat_of_int(cap);
            raw_vec::all_eq_rv_repeat(n_z, of_u8s_::<T>(nil));
            length_repeat(n_z, of_u8s_::<T>(nil));
            close raw_vec::buf_mem::<T>(aid.lft, ptr, cap, repeat(n_z, of_u8s_::<T>(nil)));
        } else {
            if dlen == 0 {
                open array_at_lft_::<T>(aid.lft, ptr, 0, _);
                open array_at_lft_::<T>(aid.lft, ptr, 0, _);
                open array_at_lft_::<T>(aid.lft, ptr + head, 0, _);
                array_at_lft__join(ptr);
            } else if head <= cap - dlen {
                open array_at_lft_::<T>(aid.lft, ptr, 0, _);
                ptr_add_assoc(ptr, head, dlen);
                array_at_lft__join(ptr + head);
                array_at_lft__join(ptr);
            } else {
                let tail_len = dlen - (cap - head);
                ptr_add_assoc(ptr, tail_len, head - tail_len);
                array_at_lft__join(ptr + tail_len);
                array_at_lft__join(ptr);
            }
            close raw_vec::buf_mem::<T>(aid.lft, ptr, cap, _);
        }
        open VecDeque_(t, *self, aid, ptr, cap, head, dlen);
        open_points_to(self);
        close_points_to(&(*self).buf);
        close collections::vec_deque::index::WrappedIndex_own(t, (*self).head);
        close <raw_vec::RawVec<T, A>>.own(t, (*self).buf);
        } @*/
        // RawVec handles deallocation
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> Default for VecDeque<T> {
    /// Creates an empty deque.
    #[inline]
    fn default() -> VecDeque<T> {
        VecDeque::new()
    }
}

impl<T, A: Allocator> VecDeque<T, A> {
    /// Marginally more convenient
    #[inline]
    fn ptr(&self) -> *mut T
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == ptr;
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ let buf_ref = precreate_ref(&(*self).buf);
        //@ raw_vec::init_ref_RawVec_meta_(buf_ref);
        //@ open_frac_borrow(k, ref_initialized_(buf_ref), q/2);
        //@ open [?f]ref_initialized_::<raw_vec::RawVec<T, A>>(buf_ref)();
        let r = self.buf.ptr();
        //@ close [f]ref_initialized_::<raw_vec::RawVec<T, A>>(buf_ref)();
        //@ close_frac_borrow(f, ref_initialized_(buf_ref));
        r
    }

    /// Appends an element to the buffer.
    ///
    /// # Safety
    ///
    /// May only be called if `deque.len() < deque.capacity()`
    #[inline]
    unsafe fn push_unchecked(&mut self, element: T)
    /*@
    req *self |-> ?self_ &*& VecDeque_(?t, self_, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, len, ?elems) &*&
        <T>.own(t, element) &*& len < cap &*&
        [?qa]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens *self |-> ?self1 &*& VecDeque_(t, self1, alloc_id, ptr, cap, head, len + 1) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, len + 1, append(elems, cons(element, nil))) &*&
        [qa]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ VecDeque_inv2();
        //@ open ring_buf(alloc_id.lft, t, ptr, cap, head, len, elems);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
        //@ raw_vec::buf_mem_inv();
        //@ let off = wrap_add_val(head, len, cap);
        //@ if std::mem::size_of::<T>() == 0 { all_eq_rv_to_all_eq(slots0, of_u8s_::<T>(nil)); }
        //@ buf_mem_extract_slot(alloc_id.lft, ptr, cap, off);
        //@ let k = begin_lifetime();
        //@ share_VecDeque(k, self);
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), 1/4);
        //@ open [?fh]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ let r = precreate_ref(self);
        //@ open_ref_VecDeque(r, 1/4);
        // SAFETY: Because of the precondition, it's guaranteed that there is space
        // in the logical array after the last element.
        unsafe { self.buffer_write(self.to_wrapped_index(self.len), element) };
        //@ close_ref_VecDeque(r);
        //@ close [fh]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ close_frac_borrow(fh, VecDeque_frac_borrow_content(self, head, len));
        //@ end_lifetime(k);
        //@ end_share_VecDeque(self);
        //@ open VecDeque_(t, ?self_mid, alloc_id, ptr, cap, head, len);
        // This can't overflow because `deque.len() < deque.capacity() <= usize::MAX`.
        self.len += 1;
        /*@ {
        assert *self |-> ?self1;
        close VecDeque_(t, self1, alloc_id, ptr, cap, head, len + 1);
        open points_to_at_lft(alloc_id.lft, ptr + off, element);
        if std::mem::size_of::<T>() == 0 {
            to_u8s__at_lft(ptr + off);
            assert array_at_lft_(alloc_id.lft, (ptr + off) as *u8, 0, ?bs_z);
            match bs_z { nil => {} cons(bh, bt) => {} }
            from_u8s__at_lft(ptr + off);
            buf_mem_replace_slot(alloc_id.lft, ptr, cap, off);
            assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
            let z = of_u8s_::<T>(nil);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(slots1, z);
            ring_valid_to_all_eq_elems(slots0, cap, head, len, elems, z);
            map_append_eq(some, elems, cons(element, nil));
            all_eq_append(map(some, elems), cons(some(element), nil), z);
            zst_ring_valid_from_all_eq(slots1, cap, head, len + 1, append(elems, cons(element, nil)), z);
        } else {
            buf_mem_replace_slot(alloc_id.lft, ptr, cap, off);
            assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
            let s_pre = take(off, slots0);
            let s_post = drop(off + 1, slots0);
            map_append_eq(some, elems, cons(element, nil));
            if head <= cap - (len + 1) {
                // Contiguous before and after: off == head + len
                take_drop_append(s_pre, cons(some(element), s_post), head, len);
                take_drop_commute(s_pre, head, len);
                take_drop_commute(slots0, head, len);
                take_take_min(slots0, head + len, off);
                drop_drop_add(slots1, head, len);
                drop_append_ge(s_pre, cons(some(element), s_post), off);
                take_drop_append_split(slots1, head, len, 1);
            } else if head <= cap - len {
                // Exactly filled to cap: head + len == cap, off == 0
                let head_len = cap - head;
                drop_append_ge(s_pre, cons(some(element), s_post), head);
                take_append_le(cons(some(element), nil), s_post, 1);
                drop_drop_add(slots0, 1, head - 1);
                take_append_le(elems, cons(element, nil), head_len);
                drop_append_ge(elems, cons(element, nil), head_len);
            } else {
                // Wrapped before and after: off == len - (cap - head) < head
                let head_len = cap - head;
                let tail_len = len - head_len;
                drop_append_ge(s_pre, cons(some(element), s_post), head);
                drop_drop_add(slots0, off + 1, head - off - 1);
                take_append_split(s_pre, cons(some(element), s_post), tail_len + 1);
                take_append_le(elems, cons(element, nil), head_len);
                drop_append_le(elems, cons(element, nil), head_len);
                map_append_eq(some, drop(head_len, elems), cons(element, nil));
            }
        }
        close own::<T>(t)(element);
        close foreach(nil, own::<T>(t));
        close foreach(cons(element, nil), own::<T>(t));
        foreach_append(elems, cons(element, nil));
        close ring_buf(alloc_id.lft, t, ptr, cap, head, len + 1, append(elems, cons(element, nil)));
        } @*/
    }

    /// Prepends an element to the buffer.
    ///
    /// # Safety
    ///
    /// May only be called if `deque.len() < deque.capacity()`
    #[inline]
    unsafe fn push_front_unchecked(&mut self, element: T)
    /*@
    req *self |-> ?self_ &*& VecDeque_(?t, self_, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, len, ?elems) &*&
        <T>.own(t, element) &*& len < cap &*&
        [?qa]lifetime_token(alloc_id.lft);
    @*/
    /*@
    ens *self |-> ?self1 &*& VecDeque_(t, self1, alloc_id, ptr, cap, wrap_sub_val(head, 1, cap), len + 1) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, wrap_sub_val(head, 1, cap), len + 1, cons(element, elems)) &*&
        [qa]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ VecDeque_inv2();
        //@ open ring_buf(alloc_id.lft, t, ptr, cap, head, len, elems);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
        //@ raw_vec::buf_mem_inv();
        //@ let new_head = wrap_sub_val(head, 1, cap);
        //@ if std::mem::size_of::<T>() == 0 { all_eq_rv_to_all_eq(slots0, of_u8s_::<T>(nil)); }
        //@ let k0 = begin_lifetime();
        //@ share_VecDeque(k0, self);
        //@ open VecDeque_share_(k0, t, self, alloc_id, ptr, cap, head, len);
        //@ open_frac_borrow(k0, VecDeque_frac_borrow_content(self, head, len), 1/4);
        //@ open [?fh0]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ let r0 = precreate_ref(self);
        //@ open_ref_VecDeque(r0, 1/4);
        let new_h = self.wrap_sub(self.head, 1);
        //@ close_ref_VecDeque(r0);
        //@ close [fh0]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ close_frac_borrow(fh0, VecDeque_frac_borrow_content(self, head, len));
        //@ end_lifetime(k0);
        //@ end_share_VecDeque(self);
        //@ open VecDeque_(t, ?self_m0, alloc_id, ptr, cap, head, len);
        //@ open_points_to(self);
        self.head = new_h;
        //@ close_points_to(self);
        //@ assert *self |-> ?self_m1;
        //@ close VecDeque_(t, self_m1, alloc_id, ptr, cap, new_head, len);
        //@ buf_mem_extract_slot(alloc_id.lft, ptr, cap, new_head);
        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        //@ open VecDeque_share_(k1, t, self, alloc_id, ptr, cap, new_head, len);
        //@ open_frac_borrow(k1, VecDeque_frac_borrow_content(self, new_head, len), 1/4);
        //@ open [?fh1]VecDeque_frac_borrow_content::<T, A>(self, new_head, len)();
        // SAFETY: Because of the precondition, it's guaranteed that there is space
        // in the logical array before the first element (where self.head is now).
        unsafe { self.buffer_write(self.head, element) };
        //@ close [fh1]VecDeque_frac_borrow_content::<T, A>(self, new_head, len)();
        //@ close_frac_borrow(fh1, VecDeque_frac_borrow_content(self, new_head, len));
        //@ end_lifetime(k1);
        //@ end_share_VecDeque(self);
        //@ open VecDeque_(t, ?self_m2, alloc_id, ptr, cap, new_head, len);
        // This can't overflow because `deque.len() < deque.capacity() <= usize::MAX`.
        self.len += 1;
        /*@ {
        assert *self |-> ?self1;
        close VecDeque_(t, self1, alloc_id, ptr, cap, new_head, len + 1);
        open points_to_at_lft(alloc_id.lft, ptr + new_head, element);
        if std::mem::size_of::<T>() == 0 {
            to_u8s__at_lft(ptr + new_head);
            assert array_at_lft_(alloc_id.lft, (ptr + new_head) as *u8, 0, ?bs_z);
            match bs_z { nil => {} cons(bh, bt) => {} }
            from_u8s__at_lft(ptr + new_head);
            buf_mem_replace_slot(alloc_id.lft, ptr, cap, new_head);
            assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
            let z = of_u8s_::<T>(nil);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(slots1, z);
            ring_valid_to_all_eq_elems(slots0, cap, head, len, elems, z);
            zst_ring_valid_from_all_eq(slots1, cap, new_head, len + 1, cons(element, elems), z);
        } else {
            buf_mem_replace_slot(alloc_id.lft, ptr, cap, new_head);
            assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
            let s_pre = take(new_head, slots0);
            let s_post = drop(new_head + 1, slots0);
            if head == 0 {
                // new_head == cap - 1; previously contiguous at 0..len
                drop_append_ge(s_pre, cons(some(element), s_post), new_head);
                if len == 0 {
                    // new_head == cap - 1 <= cap - 1
                } else {
                    // wrapped: head_len = 1, tail_len = len
                    take_append_le(s_pre, cons(some(element), s_post), len);
                    take_take_min(slots0, len, new_head);
                }
            } else {
                // new_head == head - 1
                drop_append_ge(s_pre, cons(some(element), s_post), new_head);
                if head <= cap - len {
                    // contiguous before and after
                } else {
                    // wrapped before and after
                    let old_hl = cap - head;
                    let tail_len = len - old_hl;
                    take_append_le(s_pre, cons(some(element), s_post), tail_len);
                    take_take_min(slots0, tail_len, new_head);
                }
            }
        }
        close own::<T>(t)(element);
        close foreach(cons(element, elems), own::<T>(t));
        close ring_buf(alloc_id.lft, t, ptr, cap, new_head, len + 1, cons(element, elems));
        } @*/
    }

    /// Moves an element out of the buffer
    #[inline]
    unsafe fn buffer_read(&mut self, off: WrappedIndex) -> T
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k) &*&
        [?qa]lifetime_token(alloc_id.lft) &*& 0 <= off.0 &*& off.0 < cap &*&
        points_to_at_lft(alloc_id.lft, ptr + off.0, ?v);
    @*/
    /*@
    ens [q]lifetime_token(k) &*& [qa]lifetime_token(alloc_id.lft) &*&
        result == v &*& points_to_at_lft_(alloc_id.lft, ptr + off.0, _);
    @*/
    {
        //@ VecDeque_share__inv();
        //@ open_points_to_at_lft(ptr + off.0, qa);
        //@ points_to_limits(ptr + off.0);
        //@ let r = precreate_ref(self);
        //@ open_ref_VecDeque_at(k, r, q/2);
        // SAFETY: Upheld by caller.
        let val = unsafe { ptr::read(self.ptr().add(off.as_index())) };
        //@ close_ref_VecDeque(r);
        //@ close_points_to_at_lft_(ptr + off.0);
        val
    }

    /// Writes an element into the buffer, moving it and returning a pointer to it.
    /// # Safety
    ///
    /// May only be called if `off < self.capacity()`.
    #[inline]
    unsafe fn buffer_write(&mut self, off: WrappedIndex, value: T) -> &mut T
    /*@
    req VecDeque_share_end_token(?k, ?t, self, ?alloc_id, ?buf_ptr, ?cap, ?head, ?len) &*&
        [_]VecDeque_share_(k, t, self, alloc_id, buf_ptr, cap, head, len) &*& [?q]lifetime_token(k) &*&
        [?qa]lifetime_token(alloc_id.lft) &*& 0 <= off.0 &*& off.0 < cap &*&
        points_to_at_lft_(alloc_id.lft, buf_ptr + off.0, _);
    @*/
    /*@
    ens VecDeque_share_end_token(k, t, self, alloc_id, buf_ptr, cap, head, len) &*&
        [q]lifetime_token(k) &*& [qa]lifetime_token(alloc_id.lft) &*&
        result == buf_ptr + off.0 &*& points_to_at_lft(alloc_id.lft, buf_ptr + off.0, value);
    @*/
    {
        //@ VecDeque_share__inv();
        //@ open_points_to_at_lft_(buf_ptr + off.0, qa);
        //@ points_to__limits(buf_ptr + off.0);
        //@ let r = precreate_ref(self);
        //@ open_ref_VecDeque_at(k, r, q/2);
        // SAFETY: Upheld by caller.
        let res = unsafe {
            let ptr = self.ptr().add(off.as_index());
            ptr::write(ptr, value);
            &mut *ptr
        };
        //@ close_ref_VecDeque(r);
        //@ close_points_to_at_lft(buf_ptr + off.0);
        res
    }

    /// Returns a slice pointer into the buffer.
    /// `range` must lie inside `0..self.capacity()`.
    #[inline]
    unsafe fn buffer_range(&self, range: Range<usize>) -> *mut [T]
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k) &*&
        0 <= range.start &*& range.start <= range.end &*& range.end <= cap &*&
        pointer_within_limits(ptr) == true &*& pointer_within_limits(ptr + range.start) == true;
    @*/
    /*@
    ens [q]lifetime_token(k) &*&
        result as *T == ptr + range.start &*&
        strip_pointer_metadata(result as pointer) as *T == ptr + range.start &*&
        result.len() == range.end - range.start;
    @*/
    {
        //@ VecDeque_share__inv();
        //@ if std::mem::size_of::<T>() != 0 { mul_mono_l(range.start, cap, std::mem::size_of::<T>()); }
        //@ let r = precreate_ref(self);
        //@ open_ref_VecDeque(r, q/2);
        // SAFETY: Upheld by caller.
        let res = unsafe { (&*(self as *const Self)).ptr().add(range.start).cast_slice(range.end - range.start) };
        //@ close_ref_VecDeque(r);
        res
    }

    /// Returns `true` if the buffer is at full capacity.
    #[inline]
    fn is_full(&self) -> bool
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == (len == cap);
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), q/2);
        //@ open [?fh]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ let r = precreate_ref(self);
        //@ open_ref_VecDeque(r, q/4);
        let res = self.len == unsafe { &*(self as *const Self) }.capacity();
        //@ close_ref_VecDeque(r);
        //@ close [fh]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ close_frac_borrow(fh, VecDeque_frac_borrow_content(self, head, len));
        res
    }

    /// Returns the index in the underlying buffer for a given logical element
    /// index + addend.
    #[inline]
    fn wrap_add(&self, idx: WrappedIndex, addend: usize) -> WrappedIndex
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    @*/
    /*@
    ens [q]lifetime_token(k) &*&
        result.0 == wrap_idx_val(wrapping_add_val(idx.0, addend), cap);
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        open collections::vec_deque::index::WrappedIndex_own(_t, idx);
        let r = call();
        close collections::vec_deque::index::WrappedIndex_own(_t, r);
    }
    @*/
    {
        //@ VecDeque_share__inv();
        //@ let r = precreate_ref(self);
        //@ open_ref_VecDeque(r, q/2);
        let res = wrap_index(usize_wrapping_add__VeriFast_wrapper(idx.as_index(), addend), unsafe { &*(self as *const Self) }.capacity());
        //@ close_ref_VecDeque(r);
        res
    }

    #[inline]
    fn to_wrapped_index(&self, idx: usize) -> WrappedIndex
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    @*/
    /*@
    ens [q]lifetime_token(k) &*&
        result.0 == wrap_idx_val(wrapping_add_val(head, idx), cap);
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        let r = call();
        close collections::vec_deque::index::WrappedIndex_own(_t, r);
    }
    @*/
    {
        //@ VecDeque_share__inv();
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), q/2);
        //@ open [?fh]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ let r = precreate_ref(self);
        //@ open_ref_VecDeque(r, q/4);
        let res = unsafe { &*(self as *const Self) }.wrap_add(self.head, idx);
        //@ close_ref_VecDeque(r);
        //@ close [fh]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ close_frac_borrow(fh, VecDeque_frac_borrow_content(self, head, len));
        res
    }

    /// Returns the index in the underlying buffer for a given logical element
    /// index - subtrahend.
    #[inline]
    fn wrap_sub(&self, idx: WrappedIndex, subtrahend: usize) -> WrappedIndex
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    @*/
    /*@
    ens [q]lifetime_token(k) &*&
        result.0 == wrap_idx_val(wrapping_add_val(wrapping_sub_val(idx.0, subtrahend), cap), cap);
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        open collections::vec_deque::index::WrappedIndex_own(_t, idx);
        let r = call();
        close collections::vec_deque::index::WrappedIndex_own(_t, r);
    }
    @*/
    {
        //@ VecDeque_share__inv();
        //@ let r1 = precreate_ref(self);
        //@ open_ref_VecDeque(r1, q/2);
        //@ let r2 = precreate_ref(self);
        //@ open_ref_VecDeque(r2, q/4);
        let res = wrap_index(
            usize_wrapping_add__VeriFast_wrapper(idx.as_index().wrapping_sub(subtrahend), unsafe { &*(self as *const Self) }.capacity()),
            unsafe { &*(self as *const Self) }.capacity(),
        );
        //@ close_ref_VecDeque(r2);
        //@ close_ref_VecDeque(r1);
        res
    }

    /// Get source, destination and count (like the arguments to [`ptr::copy_nonoverlapping`])
    /// for copying `count` values from index `src` to index `dst`.
    /// One of the ranges can wrap around the physical buffer, for this reason 2 triples are returned.
    ///
    /// Use of the word "ranges" specifically refers to `src..src + count` and `dst..dst + count`.
    ///
    /// # Safety
    ///
    /// - Ranges must not overlap: `src.abs_diff(dst) >= count`.
    /// - Ranges must be in bounds of the logical buffer: `src + count <= self.capacity()` and `dst + count <= self.capacity()`.
    /// - `head` must be in bounds: `head < self.capacity()`, unless `self.capacity() == 0`, in which case `head == 0`.
    #[cfg(not(no_global_oom_handling))]
    unsafe fn nonoverlapping_ranges(
        &mut self,
        src: usize,
        dst: usize,
        count: usize,
        head: WrappedIndex,
    ) -> [(*const T, *mut T, usize); 2] {
        // "`src` and `dst` must be at least as far apart as `count`"
        debug_assert!(
            src.abs_diff(dst) >= count,
            "`src` and `dst` must not overlap. src={src} dst={dst} count={count}",
        );
        debug_assert!(
            src.max(dst) + count <= self.capacity(),
            "ranges must be in bounds. src={src} dst={dst} count={count} cap={}",
            self.capacity(),
        );

        let wrapped_src = self.wrap_add(head, src);
        let wrapped_dst = self.wrap_add(head, dst);

        let room_after_src = self.capacity() - wrapped_src.as_index();
        let room_after_dst = self.capacity() - wrapped_dst.as_index();

        let src_wraps = room_after_src < count;
        let dst_wraps = room_after_dst < count;

        // Wrapping occurs if `capacity` is contained within `wrapped_src..wrapped_src + count` or `wrapped_dst..wrapped_dst + count`.
        // Since these two ranges must not overlap as per the safety invariants of this function, only one range can wrap.
        debug_assert!(
            !(src_wraps && dst_wraps),
            "BUG: at most one of src and dst can wrap. src={src} dst={dst} count={count} cap={}",
            self.capacity(),
        );

        // ignore-tidy-undocumented-unsafe
        unsafe {
            let ptr = self.ptr();
            let src_ptr = ptr.add(wrapped_src.as_index());
            let dst_ptr = ptr.add(wrapped_dst.as_index());

            if src_wraps {
                [
                    (src_ptr, dst_ptr, room_after_src),
                    (ptr, dst_ptr.add(room_after_src), count - room_after_src),
                ]
            } else if dst_wraps {
                [
                    (src_ptr, dst_ptr, room_after_dst),
                    (src_ptr.add(room_after_dst), ptr, count - room_after_dst),
                ]
            } else {
                [
                    (src_ptr, dst_ptr, count),
                    // null pointers are fine as long as the count is 0
                    (ptr::null(), ptr::null_mut(), 0),
                ]
            }
        }
    }

    /// Copies a contiguous block of memory len long from src to dst
    #[inline]
    unsafe fn copy(&mut self, src: WrappedIndex, dst: WrappedIndex, len: usize)
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*& [?q]lifetime_token(k) &*&
        [?qa]lifetime_token(alloc_id.lft) &*&
        0 <= src.0 &*& 0 <= dst.0 &*& 0 <= len &*& src.0 + len <= cap &*& dst.0 + len <= cap &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
    @*/
    /*@
    ens [q]lifetime_token(k) &*& [qa]lifetime_token(alloc_id.lft) &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1) &*&
        copy_result_p(slots0, src.0, dst.0, len, slots1);
    @*/
    {
        //@ VecDeque_share__inv();
        if cfg!(debug_assertions) { //~allow_dead_code
            let dst_end = unsafe { WrappedIndex_add_usize__VeriFast_wrapper(dst, len) };
            //@ let rc1 = precreate_ref(self);
            //@ open_ref_VecDeque(rc1, q/2);
            let cap_check = self.capacity();
            //@ close_ref_VecDeque(rc1);
            if !(dst_end <= cap_check) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            let src_end = unsafe { WrappedIndex_add_usize__VeriFast_wrapper(src, len) };
            //@ let rc2 = precreate_ref(self);
            //@ open_ref_VecDeque(rc2, q/2);
            let cap_check = self.capacity();
            //@ close_ref_VecDeque(rc2);
            if !(src_end <= cap_check) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        //@ let sz = std::mem::size_of::<T>();
        /*@ {
        open raw_vec::buf_mem(alloc_id.lft, ptr, cap, slots0);
        if sz == 0 {
            close array_at_lft_(alloc_id.lft, (ptr + src.0) as *u8, 0, nil);
            close array_at_lft_(alloc_id.lft, (ptr + dst.0) as *u8, 0, nil);
            open_array_at_lft_((ptr + src.0) as *u8, qa/2);
            open_array_at_lft_((ptr + dst.0) as *u8, qa/4);
            close exists::<option<isize>>(none);
        } else {
        mul_mono_l(src.0 + len, cap, sz);
        mul_mono_l(dst.0 + len, cap, sz);
        let s_src = take(len, drop(src.0, slots0));
        if src.0 == dst.0 {
            array_at_lft__split(ptr, src.0);
            array_at_lft__split(ptr + src.0, len);
            array_at_lft__to_u8s_at_lft_(ptr + src.0, len);
            open_array_at_lft_((ptr + src.0) as *u8, qa/2);
            close exists::<option<isize>>(some(0));
        } else if src.0 + len <= dst.0 {
            array_at_lft__split(ptr, src.0);
            array_at_lft__split(ptr + src.0, len);
            array_at_lft__split(ptr + src.0 + len, dst.0 - (src.0 + len));
            array_at_lft__split(ptr + dst.0, len);
            array_at_lft__to_u8s_at_lft_(ptr + src.0, len);
            array_at_lft__to_u8s_at_lft_(ptr + dst.0, len);
            open_array_at_lft_((ptr + src.0) as *u8, qa/2);
            open_array_at_lft_((ptr + dst.0) as *u8, qa/4);
            close exists::<option<isize>>(none);
        } else if dst.0 + len <= src.0 {
            array_at_lft__split(ptr, dst.0);
            array_at_lft__split(ptr + dst.0, len);
            array_at_lft__split(ptr + dst.0 + len, src.0 - (dst.0 + len));
            array_at_lft__split(ptr + src.0, len);
            array_at_lft__to_u8s_at_lft_(ptr + dst.0, len);
            array_at_lft__to_u8s_at_lft_(ptr + src.0, len);
            open_array_at_lft_((ptr + dst.0) as *u8, qa/2);
            open_array_at_lft_((ptr + src.0) as *u8, qa/4);
            close exists::<option<isize>>(none);
        } else if src.0 < dst.0 {
            let off = dst.0 - src.0;
            array_at_lft__split(ptr, src.0);
            array_at_lft__split(ptr + src.0, len);
            array_at_lft__split(ptr + src.0 + len, off);
            array_at_lft__to_u8s_at_lft_(ptr + src.0, len);
            array_at_lft__to_u8s_at_lft_(ptr + src.0 + len, off);
            assert array_at_lft_(alloc_id.lft, (ptr + src.0) as *u8, len * sz, ?bs_a);
            assert array_at_lft_(alloc_id.lft, (ptr + src.0 + len) as *u8, off * sz, ?bs_b);
            array_at_lft__join_exact(alloc_id.lft, (ptr + src.0) as *u8, len * sz, off * sz);
            open_array_at_lft_((ptr + src.0) as *u8, qa/2);
            array__split((ptr + src.0) as *u8, len * sz);
            take_append_exact(bs_a, bs_b);
            drop_append_exact(bs_a, bs_b);
            close exists::<option<isize>>(some(off as isize));
        } else {
            let d = src.0 - dst.0;
            array_at_lft__split(ptr, dst.0);
            array_at_lft__split(ptr + dst.0, d);
            array_at_lft__split(ptr + src.0, len);
            array_at_lft__to_u8s_at_lft_(ptr + dst.0, d);
            array_at_lft__to_u8s_at_lft_(ptr + src.0, len);
            assert array_at_lft_(alloc_id.lft, (ptr + dst.0) as *u8, d * sz, ?bs_a);
            assert array_at_lft_(alloc_id.lft, (ptr + src.0) as *u8, len * sz, ?bs_b);
            array_at_lft__join_exact(alloc_id.lft, (ptr + dst.0) as *u8, d * sz, len * sz);
            open_array_at_lft_((ptr + dst.0) as *u8, qa/2);
            array__split((ptr + dst.0) as *u8, d * sz);
            take_append_exact(bs_a, bs_b);
            drop_append_exact(bs_a, bs_b);
            close exists::<option<isize>>(some(-(d as isize)));
        }
        }
        } @*/
        //@ let rp1 = precreate_ref(self);
        //@ open_ref_VecDeque(rp1, q/2);
        //@ let rp2 = precreate_ref(self);
        //@ open_ref_VecDeque(rp2, q/4);
        // SAFETY: Upheld by caller.
        unsafe {
            ptr::copy(self.ptr().add(src.as_index()), self.ptr().add(dst.as_index()), len);
        }
        /*@ {
        close_ref_VecDeque(rp2);
        close_ref_VecDeque(rp1);
        if sz == 0 {
            close_array_at_lft_((ptr + src.0) as *u8);
            close_array_at_lft_((ptr + dst.0) as *u8);
            open array_at_lft_(alloc_id.lft, (ptr + src.0) as *u8, 0, _);
            open array_at_lft_(alloc_id.lft, (ptr + dst.0) as *u8, 0, _);
            let z = of_u8s_::<T>(nil);
            all_eq_rv_to_all_eq(slots0, z);
            all_eq_drop(slots0, z, dst.0);
            all_eq_take(drop(dst.0, slots0), z, len);
            all_eq_drop(slots0, z, src.0);
            all_eq_take(drop(src.0, slots0), z, len);
            length_drop(dst.0, slots0);
            length_take(len, drop(dst.0, slots0));
            length_drop(src.0, slots0);
            length_take(len, drop(src.0, slots0));
            all_eq_same(take(len, drop(dst.0, slots0)), take(len, drop(src.0, slots0)), z);
            close raw_vec::buf_mem(alloc_id.lft, ptr, cap, slots0);
        } else if src.0 == dst.0 {
            close_array_at_lft_((ptr + src.0) as *u8);
            u8s_at_lft__to_array_at_lft_(ptr + src.0, len);
            array_at_lft__join_exact(alloc_id.lft, ptr + src.0, len, cap - src.0 - len);
            array_at_lft__join_exact(alloc_id.lft, ptr, src.0, cap - src.0);
            assert array_at_lft_(alloc_id.lft, ptr, cap, ?slots1);
            drop_drop_add(slots0, src.0, len);
            append_take_drop_eq(drop(src.0, slots0), len);
            append_take_drop_eq(slots0, src.0);
        } else if src.0 + len <= dst.0 {
            close_array_at_lft_((ptr + src.0) as *u8);
            close_array_at_lft_((ptr + dst.0) as *u8);
            u8s_at_lft__to_array_at_lft_(ptr + src.0, len);
            u8s_at_lft__to_array_at_lft_(ptr + dst.0, len);
            assert array_at_lft_(alloc_id.lft, ptr, src.0, ?p0);
            assert array_at_lft_(alloc_id.lft, ptr + src.0, len, ?p1);
            assert array_at_lft_(alloc_id.lft, ptr + src.0 + len, dst.0 - (src.0 + len), ?p2);
            assert array_at_lft_(alloc_id.lft, ptr + dst.0, len, ?p3);
            assert array_at_lft_(alloc_id.lft, ptr + dst.0 + len, cap - (dst.0 + len), ?p4);
            array_at_lft__join_exact(alloc_id.lft, ptr + dst.0, len, cap - (dst.0 + len));
            array_at_lft__join_exact(alloc_id.lft, ptr + src.0 + len, dst.0 - (src.0 + len), cap - dst.0);
            array_at_lft__join_exact(alloc_id.lft, ptr + src.0, len, cap - (src.0 + len));
            array_at_lft__join_exact(alloc_id.lft, ptr, src.0, cap - src.0);
            assert array_at_lft_(alloc_id.lft, ptr, cap, ?slots1);
            drop_drop_add(slots0, src.0, len);
            drop_drop_add(slots0, src.0 + len, dst.0 - (src.0 + len));
            drop_drop_add(slots0, dst.0, len);
            take_drop_commute(slots0, src.0, len);
            take_drop_commute(slots0, src.0 + len, dst.0 - (src.0 + len));
            append_take_drop_eq(take(dst.0, slots0), src.0 + len);
            append_take_drop_eq(take(src.0 + len, slots0), src.0);
            take_take_min(slots0, src.0, src.0 + len);
            take_take_min(slots0, src.0 + len, dst.0);
            length_append(p1, p2);
            length_append(p0, append(p1, p2));
            take_append_exact(append(p0, append(p1, p2)), append(p3, p4));
            drop_append_exact(append(p0, append(p1, p2)), append(p3, p4));
            take_append_exact(p3, p4);
            drop_append_exact(p3, p4);
            drop_drop_add(slots1, dst.0, len);
            append_assoc(p0, p1, p2);
            append_assoc(p0, append(p1, p2), append(p3, p4));
            append_assoc(p1, p2, append(p3, p4));
        } else if dst.0 + len <= src.0 {
            close_array_at_lft_((ptr + dst.0) as *u8);
            close_array_at_lft_((ptr + src.0) as *u8);
            u8s_at_lft__to_array_at_lft_(ptr + dst.0, len);
            u8s_at_lft__to_array_at_lft_(ptr + src.0, len);
            assert array_at_lft_(alloc_id.lft, ptr, dst.0, ?p0);
            assert array_at_lft_(alloc_id.lft, ptr + dst.0, len, ?p1);
            assert array_at_lft_(alloc_id.lft, ptr + dst.0 + len, src.0 - (dst.0 + len), ?p2);
            assert array_at_lft_(alloc_id.lft, ptr + src.0, len, ?p3);
            assert array_at_lft_(alloc_id.lft, ptr + src.0 + len, cap - (src.0 + len), ?p4);
            array_at_lft__join_exact(alloc_id.lft, ptr + src.0, len, cap - (src.0 + len));
            array_at_lft__join_exact(alloc_id.lft, ptr + dst.0 + len, src.0 - (dst.0 + len), cap - src.0);
            array_at_lft__join_exact(alloc_id.lft, ptr + dst.0, len, cap - (dst.0 + len));
            array_at_lft__join_exact(alloc_id.lft, ptr, dst.0, cap - dst.0);
            assert array_at_lft_(alloc_id.lft, ptr, cap, ?slots1);
            drop_drop_add(slots0, dst.0, len);
            drop_drop_add(slots0, dst.0 + len, src.0 - (dst.0 + len));
            drop_drop_add(slots0, src.0, len);
            append_take_drop_eq(drop(src.0, slots0), len);
            append_take_drop_eq(drop(dst.0 + len, slots0), src.0 - (dst.0 + len));
            take_append_exact(p0, append(p1, append(p2, append(p3, p4))));
            drop_append_exact(p0, append(p1, append(p2, append(p3, p4))));
            take_append_exact(p1, append(p2, append(p3, p4)));
            drop_append_exact(p1, append(p2, append(p3, p4)));
            drop_drop_add(slots1, dst.0, len);
        } else if src.0 < dst.0 {
            let off = dst.0 - src.0;
            mul_mono_l(off, len, sz);
            assert ((ptr + dst.0) as *u8)[..len * sz] |-?-> ?bs_src;
            length_take(off * sz, bs_src);
            array__join((ptr + src.0) as *u8);
            close_array_at_lft_((ptr + src.0) as *u8);
            array_at_lft__split((ptr + src.0) as *u8, off * sz);
            take_append_exact(take(off * sz, bs_src), bs_src);
            drop_append_exact(take(off * sz, bs_src), bs_src);
            vals__of_u8s__take::<T>(off, bs_src, len);
            u8s_at_lft__to_array_at_lft_(ptr + src.0, off);
            ptr_add_aligned(ptr, dst.0);
            u8s_at_lft__to_array_at_lft_(ptr + dst.0, len);
            assert array_at_lft_(alloc_id.lft, ptr, src.0, ?p0);
            assert array_at_lft_(alloc_id.lft, ptr + src.0, off, ?p1);
            assert array_at_lft_(alloc_id.lft, ptr + dst.0, len, ?p2);
            assert array_at_lft_(alloc_id.lft, ptr + dst.0 + len, cap - (dst.0 + len), ?p3);
            array_at_lft__join_exact(alloc_id.lft, ptr + dst.0, len, cap - (dst.0 + len));
            array_at_lft__join_exact(alloc_id.lft, ptr + src.0, off, cap - dst.0);
            array_at_lft__join_exact(alloc_id.lft, ptr, src.0, cap - src.0);
            assert array_at_lft_(alloc_id.lft, ptr, cap, ?slots1);
            drop_drop_add(slots0, src.0, len);
            drop_drop_add(slots0, src.0 + len, off);
            take_take_min(drop(src.0, slots0), off, len);
            take_drop_commute(slots0, src.0, off);
            append_take_drop_eq(take(dst.0, slots0), src.0);
            take_take_min(slots0, src.0, dst.0);
            length_append(p0, p1);
            append_assoc(p0, p1, append(p2, p3));
            take_append_exact(append(p0, p1), append(p2, p3));
            drop_append_exact(append(p0, p1), append(p2, p3));
            take_append_exact(p2, p3);
            drop_append_exact(p2, p3);
            drop_drop_add(slots1, dst.0, len);
        } else {
            let d = src.0 - dst.0;
            assert ((ptr + dst.0) as *u8)[..len * sz] |-?-> ?bs_src;
            array__join((ptr + dst.0) as *u8);
            close_array_at_lft_((ptr + dst.0) as *u8);
            array_at_lft__split((ptr + dst.0) as *u8, len * sz);
            take_append_exact(bs_src, drop((len - d) * sz, bs_src));
            drop_append_exact(bs_src, drop((len - d) * sz, bs_src));
            u8s_at_lft__to_array_at_lft_(ptr + dst.0, len);
            ptr_add_aligned(ptr, dst.0 + len);
            u8s_at_lft__to_array_at_lft_(ptr + dst.0 + len, d);
            assert array_at_lft_(alloc_id.lft, ptr, dst.0, ?p0);
            assert array_at_lft_(alloc_id.lft, ptr + dst.0, len, ?p1);
            assert array_at_lft_(alloc_id.lft, ptr + dst.0 + len, d, ?p2);
            assert array_at_lft_(alloc_id.lft, ptr + src.0 + len, cap - (src.0 + len), ?p3);
            array_at_lft__join_exact(alloc_id.lft, ptr + dst.0 + len, d, cap - (src.0 + len));
            array_at_lft__join_exact(alloc_id.lft, ptr + dst.0, len, cap - (dst.0 + len));
            array_at_lft__join_exact(alloc_id.lft, ptr, dst.0, cap - dst.0);
            assert array_at_lft_(alloc_id.lft, ptr, cap, ?slots1);
            drop_drop_add(slots0, dst.0, d);
            drop_drop_add(slots0, src.0, len);
            take_append_exact(p0, append(p1, append(p2, p3)));
            drop_append_exact(p0, append(p1, append(p2, p3)));
            take_append_exact(p1, append(p2, p3));
            drop_append_exact(p1, append(p2, p3));
            drop_append_exact(p2, p3);
            drop_drop_add(slots1, dst.0, len + d);
            drop_drop_add(drop(dst.0, slots1), len, d);
        }
        if sz != 0 {
            close raw_vec::buf_mem(alloc_id.lft, ptr, cap, _);
        }
        assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots_fin);
        close copy_result_p(slots0, src.0, dst.0, len, slots_fin);
        } @*/
    }

    /// Copies a contiguous block of memory len long from src to dst
    #[inline]
    unsafe fn copy_nonoverlapping(&mut self, src: WrappedIndex, dst: WrappedIndex, len: usize)
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*& [?q]lifetime_token(k) &*&
        [?qa]lifetime_token(alloc_id.lft) &*&
        0 <= src.0 &*& 0 <= dst.0 &*& 0 <= len &*& src.0 + len <= cap &*& dst.0 + len <= cap &*&
        (len == 0 || std::mem::size_of::<T>() == 0 || src.0 + len <= dst.0 || dst.0 + len <= src.0) &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
    @*/
    /*@
    ens [q]lifetime_token(k) &*& [qa]lifetime_token(alloc_id.lft) &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1) &*&
        copy_result_p(slots0, src.0, dst.0, len, slots1);
    @*/
    {
        //@ VecDeque_share__inv();
        if cfg!(debug_assertions) { //~allow_dead_code
            let dst_end = unsafe { WrappedIndex_add_usize__VeriFast_wrapper(dst, len) };
            //@ let rc1 = precreate_ref(self);
            //@ open_ref_VecDeque(rc1, q/2);
            let cap_check = self.capacity();
            //@ close_ref_VecDeque(rc1);
            if !(dst_end <= cap_check) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            let src_end = unsafe { WrappedIndex_add_usize__VeriFast_wrapper(src, len) };
            //@ let rc2 = precreate_ref(self);
            //@ open_ref_VecDeque(rc2, q/2);
            let cap_check = self.capacity();
            //@ close_ref_VecDeque(rc2);
            if !(src_end <= cap_check) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        //@ let sz = std::mem::size_of::<T>();
        /*@ {
        open raw_vec::buf_mem(alloc_id.lft, ptr, cap, slots0);
        ptr_add_aligned(ptr, src.0);
        ptr_add_aligned(ptr, dst.0);
        if sz == 0 || len == 0 {
            if sz != 0 {
                array_at_lft__inv();
                mul_mono_l(0, src.0, sz);
                mul_mono_l(0, dst.0, sz);
                mul_mono_l(src.0 + len, cap, sz);
                mul_mono_l(dst.0 + len, cap, sz);
                ptr_within_limits_range(ptr, cap, src.0);
                ptr_within_limits_range(ptr, cap, dst.0);
                ptr_add_nonnull(ptr, src.0);
                ptr_add_nonnull(ptr, dst.0);
                close hide_array_at_lft_(alloc_id.lft, ptr, cap, slots0);
            }
            close array_at_lft_(alloc_id.lft, (ptr + src.0) as *u8, 0, nil);
            open_array_at_lft_((ptr + src.0) as *u8, qa/2);
            close array_at_lft_(alloc_id.lft, (ptr + dst.0) as *u8, 0, nil);
            open_array_at_lft_((ptr + dst.0) as *u8, qa/4);
        } else if src.0 + len <= dst.0 {
            array_at_lft__inv();
            mul_mono_l(0, src.0, sz);
            mul_mono_l(0, dst.0, sz);
            mul_mono_l(src.0 + len, cap, sz);
            mul_mono_l(dst.0 + len, cap, sz);
            ptr_add_nonnull(ptr, src.0);
            ptr_add_nonnull(ptr, dst.0);
            array_at_lft__split_exact(alloc_id.lft, ptr, src.0, cap - src.0);
            close hide_array_at_lft_(alloc_id.lft, ptr, src.0, take(src.0, slots0));
            array_at_lft__split_exact(alloc_id.lft, ptr + src.0, len, cap - src.0 - len);
            close hide_array_at_lft_(alloc_id.lft, ptr + src.0 + len, cap - src.0 - len, drop(len, drop(src.0, slots0)));
            array_at_lft__to_u8s_at_lft_(ptr + src.0, len);
            open_array_at_lft_((ptr + src.0) as *u8, qa/2);
            open hide_array_at_lft_(alloc_id.lft, ptr + src.0 + len, cap - src.0 - len, _);
            array_at_lft__split_exact(alloc_id.lft, ptr + src.0 + len, dst.0 - (src.0 + len), cap - dst.0);
            close hide_array_at_lft_(alloc_id.lft, ptr + src.0 + len, dst.0 - (src.0 + len), _);
            array_at_lft__split_exact(alloc_id.lft, ptr + dst.0, len, cap - (dst.0 + len));
            close hide_array_at_lft_(alloc_id.lft, ptr + dst.0 + len, cap - (dst.0 + len), _);
            array_at_lft__to_u8s_at_lft_(ptr + dst.0, len);
            open_array_at_lft_((ptr + dst.0) as *u8, qa/4);
        } else {
            array_at_lft__inv();
            mul_mono_l(0, src.0, sz);
            mul_mono_l(0, dst.0, sz);
            mul_mono_l(src.0 + len, cap, sz);
            mul_mono_l(dst.0 + len, cap, sz);
            ptr_add_nonnull(ptr, src.0);
            ptr_add_nonnull(ptr, dst.0);
            array_at_lft__split_exact(alloc_id.lft, ptr, dst.0, cap - dst.0);
            close hide_array_at_lft_(alloc_id.lft, ptr, dst.0, take(dst.0, slots0));
            array_at_lft__split_exact(alloc_id.lft, ptr + dst.0, len, cap - dst.0 - len);
            close hide_array_at_lft_(alloc_id.lft, ptr + dst.0, len, take(len, drop(dst.0, slots0)));
            array_at_lft__split_exact(alloc_id.lft, ptr + dst.0 + len, src.0 - (dst.0 + len), cap - src.0);
            close hide_array_at_lft_(alloc_id.lft, ptr + dst.0 + len, src.0 - (dst.0 + len), _);
            array_at_lft__split_exact(alloc_id.lft, ptr + src.0, len, cap - (src.0 + len));
            close hide_array_at_lft_(alloc_id.lft, ptr + src.0 + len, cap - (src.0 + len), _);
            drop_drop_add(slots0, dst.0, len);
            drop_drop_add(slots0, dst.0 + len, src.0 - (dst.0 + len));
            array_at_lft__to_u8s_at_lft_(ptr + src.0, len);
            open_array_at_lft_((ptr + src.0) as *u8, qa/2);
            open hide_array_at_lft_(alloc_id.lft, ptr + dst.0, len, take(len, drop(dst.0, slots0)));
            array_at_lft__to_u8s_at_lft_(ptr + dst.0, len);
            open_array_at_lft_((ptr + dst.0) as *u8, qa/4);
        }
        } @*/
        //@ let rp1 = precreate_ref(self);
        //@ open_ref_VecDeque(rp1, q/2);
        //@ let rp2 = precreate_ref(self);
        //@ open_ref_VecDeque(rp2, q/4);
        // SAFETY: Upheld by caller.
        unsafe {
            ptr_copy_nonoverlapping_bytes__VeriFast_wrapper(
                self.ptr().add(src.as_index()),
                self.ptr().add(dst.as_index()),
                len,
            );
        }
        /*@ {
        close_ref_VecDeque(rp2);
        close_ref_VecDeque(rp1);
        if sz == 0 || len == 0 {
            close_array_at_lft_((ptr + src.0) as *u8);
            open array_at_lft_(alloc_id.lft, (ptr + src.0) as *u8, 0, _);
            close_array_at_lft_((ptr + dst.0) as *u8);
            open array_at_lft_(alloc_id.lft, (ptr + dst.0) as *u8, 0, _);
            if sz == 0 {
                let z = of_u8s_::<T>(nil);
                all_eq_rv_to_all_eq(slots0, z);
                all_eq_drop(slots0, z, src.0);
                all_eq_take(drop(src.0, slots0), z, len);
                all_eq_drop(slots0, z, dst.0);
                all_eq_take(drop(dst.0, slots0), z, len);
                length_drop(src.0, slots0);
                length_take(len, drop(src.0, slots0));
                length_drop(dst.0, slots0);
                length_take(len, drop(dst.0, slots0));
                all_eq_same(take(len, drop(dst.0, slots0)), take(len, drop(src.0, slots0)), z);
            } else {
                open hide_array_at_lft_(alloc_id.lft, ptr, cap, slots0);
            }
            close raw_vec::buf_mem(alloc_id.lft, ptr, cap, slots0);
        } else if src.0 + len <= dst.0 {
            close_array_at_lft_((ptr + src.0) as *u8);
            close_array_at_lft_((ptr + dst.0) as *u8);
            u8s_at_lft__to_array_at_lft_(ptr + src.0, len);
            u8s_at_lft__to_array_at_lft_(ptr + dst.0, len);
            open hide_array_at_lft_(alloc_id.lft, ptr, src.0, ?p0);
            open hide_array_at_lft_(alloc_id.lft, ptr + src.0 + len, dst.0 - (src.0 + len), ?p2);
            open hide_array_at_lft_(alloc_id.lft, ptr + dst.0 + len, cap - (dst.0 + len), ?p4);
            assert array_at_lft_(alloc_id.lft, ptr + src.0, len, ?p1);
            assert array_at_lft_(alloc_id.lft, ptr + dst.0, len, ?p3);
            array_at_lft__join_exact(alloc_id.lft, ptr + dst.0, len, cap - (dst.0 + len));
            array_at_lft__join_exact(alloc_id.lft, ptr + src.0 + len, dst.0 - (src.0 + len), cap - dst.0);
            array_at_lft__join_exact(alloc_id.lft, ptr + src.0, len, cap - (src.0 + len));
            array_at_lft__join_exact(alloc_id.lft, ptr, src.0, cap - src.0);
            assert array_at_lft_(alloc_id.lft, ptr, cap, ?slots1);
            drop_drop_add(slots0, src.0, len);
            drop_drop_add(slots0, src.0 + len, dst.0 - (src.0 + len));
            drop_drop_add(slots0, dst.0, len);
            take_drop_commute(slots0, src.0, len);
            take_drop_commute(slots0, src.0 + len, dst.0 - (src.0 + len));
            append_take_drop_eq(take(dst.0, slots0), src.0 + len);
            append_take_drop_eq(take(src.0 + len, slots0), src.0);
            take_take_min(slots0, src.0, src.0 + len);
            take_take_min(slots0, src.0 + len, dst.0);
            length_append(p1, p2);
            length_append(p0, append(p1, p2));
            take_append_exact(append(p0, append(p1, p2)), append(p3, p4));
            drop_append_exact(append(p0, append(p1, p2)), append(p3, p4));
            take_append_exact(p3, p4);
            drop_append_exact(p3, p4);
            drop_drop_add(slots1, dst.0, len);
            append_assoc(p0, p1, p2);
            append_assoc(p0, append(p1, p2), append(p3, p4));
            append_assoc(p1, p2, append(p3, p4));
            close raw_vec::buf_mem(alloc_id.lft, ptr, cap, slots1);
        } else {
            close_array_at_lft_((ptr + src.0) as *u8);
            close_array_at_lft_((ptr + dst.0) as *u8);
            u8s_at_lft__to_array_at_lft_(ptr + src.0, len);
            u8s_at_lft__to_array_at_lft_(ptr + dst.0, len);
            open hide_array_at_lft_(alloc_id.lft, ptr, dst.0, ?p0);
            open hide_array_at_lft_(alloc_id.lft, ptr + dst.0 + len, src.0 - (dst.0 + len), ?p2);
            open hide_array_at_lft_(alloc_id.lft, ptr + src.0 + len, cap - (src.0 + len), ?p4);
            assert array_at_lft_(alloc_id.lft, ptr + dst.0, len, ?p1);
            assert array_at_lft_(alloc_id.lft, ptr + src.0, len, ?p3);
            array_at_lft__join_exact(alloc_id.lft, ptr + src.0, len, cap - (src.0 + len));
            array_at_lft__join_exact(alloc_id.lft, ptr + dst.0 + len, src.0 - (dst.0 + len), cap - src.0);
            array_at_lft__join_exact(alloc_id.lft, ptr + dst.0, len, cap - (dst.0 + len));
            array_at_lft__join_exact(alloc_id.lft, ptr, dst.0, cap - dst.0);
            assert array_at_lft_(alloc_id.lft, ptr, cap, ?slots1);
            drop_drop_add(slots0, dst.0, len);
            drop_drop_add(slots0, dst.0 + len, src.0 - (dst.0 + len));
            drop_drop_add(slots0, src.0, len);
            append_take_drop_eq(drop(src.0, slots0), len);
            append_take_drop_eq(drop(dst.0 + len, slots0), src.0 - (dst.0 + len));
            take_append_exact(p0, append(p1, append(p2, append(p3, p4))));
            drop_append_exact(p0, append(p1, append(p2, append(p3, p4))));
            take_append_exact(p1, append(p2, append(p3, p4)));
            drop_append_exact(p1, append(p2, append(p3, p4)));
            drop_drop_add(slots1, dst.0, len);
            close raw_vec::buf_mem(alloc_id.lft, ptr, cap, slots1);
        }
        assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots_fin);
        close copy_result_p(slots0, src.0, dst.0, len, slots_fin);
        } @*/
    }

    /// Copies a potentially wrapping block of memory len long from src to dest.
    /// (abs(dst - src) + len) must be no larger than capacity() (There must be at
    /// most one continuous overlapping region between src and dest).
    unsafe fn wrap_copy(&mut self, src: WrappedIndex, dst: WrappedIndex, len: usize)
    /*@
    req wrap_copy_keep(?k, ?ks, ?kl) &*&
        [_]VecDeque_share_(k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*& [?q]lifetime_token(k) &*&
        [?qa]lifetime_token(alloc_id.lft) &*&
        0 <= src.0 &*& 0 <= dst.0 &*& 0 <= len &*& len <= cap &*&
        (if cap == 0 { src.0 == 0 && dst.0 == 0 } else { src.0 < cap && dst.0 < cap }) &*&
        ring_dist(src.0, dst.0, cap) + len <= cap &*&
        0 <= ks &*& 0 <= kl &*& kl <= cap &*& (if cap == 0 { ks == 0 } else { ks < cap }) &*&
        (if std::mem::size_of::<T>() == 0 { true } else { ring_disjoint_pred(cap, ks, kl, src.0, len) &*& ring_disjoint_pred(cap, ks, kl, dst.0, len) }) &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
    @*/
    /*@
    ens [q]lifetime_token(k) &*& [qa]lifetime_token(alloc_id.lft) &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1) &*&
        length(slots1) == cap &*&
        ring_slice(slots1, cap, dst.0, len) == ring_slice(slots0, cap, src.0, len) &*&
        ring_slice(slots1, cap, ks, kl) == ring_slice(slots0, cap, ks, kl);
    @*/
    {
        //@ let src0 = src;
        //@ let dst0 = dst;
        //@ let len0 = len;
        //@ VecDeque_share__inv();
        //@ raw_vec::buf_mem_inv();
        //@ open wrap_copy_keep(k, ks, kl);
        if cfg!(debug_assertions) { //~allow_dead_code
            let d_abs1 = src.abs_diff(dst);
            //@ let rc0 = precreate_ref(self);
            //@ open_ref_VecDeque(rc0, q/2);
            let cap_c1 = self.capacity();
            //@ close_ref_VecDeque(rc0);
            let d_abs2 = src.abs_diff(dst);
            let m = cmp_min_usize__VeriFast_wrapper(d_abs1, cap_c1 - d_abs2);
            let m_plus_len = m + len;
            //@ let rc1 = precreate_ref(self);
            //@ open_ref_VecDeque(rc1, q/2);
            let cap_c2 = self.capacity();
            //@ close_ref_VecDeque(rc1);
            if !(m_plus_len <= cap_c2) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }

        // If T is a ZST, don't do any copying.
        if T::IS_ZST || {
            //@ let r_src = precreate_ref(&src);
            //@ init_ref_readonly(r_src, 1/2);
            //@ let r_dst = precreate_ref(&dst);
            //@ init_ref_readonly(r_dst, 1/2);
            let eq_sd = unsafe {
                WrappedIndex_eq__VeriFast_wrapper(
                    &*(&src as *const WrappedIndex),
                    &*(&dst as *const WrappedIndex),
                )
            };
            //@ end_ref_readonly(r_dst);
            //@ end_ref_readonly(r_src);
            eq_sd
        } || len == 0 {
            /*@ {
            if std::mem::size_of::<T>() == 0 {
                let z = of_u8s_::<T>(nil);
                all_eq_rv_to_all_eq(slots0, z);
                all_eq_ring_slice(slots0, cap, src0.0, len0, z);
                all_eq_ring_slice(slots0, cap, dst0.0, len0, z);
                all_eq_same(ring_slice(slots0, cap, dst0.0, len0), ring_slice(slots0, cap, src0.0, len0), z);
            } else {
                open ring_disjoint_pred(cap, ks, kl, src0.0, len0);
                open ring_disjoint_pred(cap, ks, kl, dst0.0, len0);
            }
            } @*/
            return;
        }

        let dst_after_src = {
            //@ let r1 = precreate_ref(self);
            //@ open_ref_VecDeque(r1, q/2);
            //@ wrap_sub_non_zst(dst0.0, src0.0, cap);
            let tmp_sub = self.wrap_sub(dst, src.as_index());
            //@ close_ref_VecDeque(r1);
            //@ let r_tmp = precreate_ref(&tmp_sub);
            //@ init_ref_readonly(r_tmp, 1/2);
            //@ let r_len = precreate_ref(&len);
            //@ init_ref_readonly(r_len, 1/2);
            let cmp_res = unsafe {
                WrappedIndex_lt_usize__VeriFast_wrapper(
                    &*(&tmp_sub as *const WrappedIndex),
                    &*(&len as *const usize),
                )
            };
            //@ end_ref_readonly(r_len);
            //@ end_ref_readonly(r_tmp);
            cmp_res
        };

        //@ let r2 = precreate_ref(self);
        //@ open_ref_VecDeque(r2, q/2);
        let src_pre_wrap_len = self.capacity() - src.as_index();
        //@ close_ref_VecDeque(r2);
        //@ let r3 = precreate_ref(self);
        //@ open_ref_VecDeque(r3, q/2);
        let dst_pre_wrap_len = self.capacity() - dst.as_index();
        //@ close_ref_VecDeque(r3);
        let src_wraps = src_pre_wrap_len < len;
        let dst_wraps = dst_pre_wrap_len < len;

        match (dst_after_src, src_wraps, dst_wraps) {
            (_, false, false) => {
                // src doesn't wrap, dst doesn't wrap
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, len);
                }
                /*@ {
                open ring_disjoint_pred(cap, ks, kl, src0.0, len0);
                open ring_disjoint_pred(cap, ks, kl, dst0.0, len0);
                assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
                open copy_result_p(slots0, src0.0, dst0.0, len0, slots1);
                copy_preserves_ring_slice(slots0, cap, src0.0, dst0.0, len0, slots1, ks, kl);
                } @*/
            }
            (false, false, true) => {
                // dst before src, src doesn't wrap, dst wraps
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, dst_pre_wrap_len);
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots_m);
                    self.copy(
                        src.add(dst_pre_wrap_len),
                        WrappedIndex::zero(),
                        len - dst_pre_wrap_len,
                    );
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
                    //@ wrap_copy_arm_fft(slots0, slots_m, slots1, cap, src0.0, dst0.0, len0, ks, kl);
                }
            }
            (true, false, true) => {
                // src before dst, src doesn't wrap, dst wraps
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(
                        src.add(dst_pre_wrap_len),
                        WrappedIndex::zero(),
                        len - dst_pre_wrap_len,
                    );
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots_m);
                    self.copy(src, dst, dst_pre_wrap_len);
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
                    //@ wrap_copy_arm_tft(slots0, slots_m, slots1, cap, src0.0, dst0.0, len0, ks, kl);
                }
            }
            (false, true, false) => {
                // dst before src, src wraps, dst doesn't wrap
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, src_pre_wrap_len);
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots_m);
                    self.copy(
                        WrappedIndex::zero(),
                        dst.add(src_pre_wrap_len),
                        len - src_pre_wrap_len,
                    );
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
                    //@ wrap_copy_arm_ftf(slots0, slots_m, slots1, cap, src0.0, dst0.0, len0, ks, kl);
                }
            }
            (true, true, false) => {
                // src before dst, src wraps, dst doesn't wrap
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(
                        WrappedIndex::zero(),
                        dst.add(src_pre_wrap_len),
                        len - src_pre_wrap_len,
                    );
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots_m);
                    self.copy(src, dst, src_pre_wrap_len);
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
                    //@ wrap_copy_arm_ttf(slots0, slots_m, slots1, cap, src0.0, dst0.0, len0, ks, kl);
                }
            }
            (false, true, true) => {
                // dst before src, src wraps, dst wraps
                if cfg!(debug_assertions) { //~allow_dead_code
                    if !(dst_pre_wrap_len > src_pre_wrap_len) {
                        unsafe { core::hint::unreachable_unchecked(); }
                    }
                }
                let delta = dst_pre_wrap_len - src_pre_wrap_len;
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, src_pre_wrap_len);
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots_m1);
                    self.copy(WrappedIndex::zero(), dst.add(src_pre_wrap_len), delta);
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots_m2);
                    self.copy(
                        WrappedIndex::from_arbitrary_number(delta),
                        WrappedIndex::zero(),
                        len - dst_pre_wrap_len,
                    );
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
                    //@ wrap_copy_arm_ftt(slots0, slots_m1, slots_m2, slots1, cap, src0.0, dst0.0, len0, ks, kl);
                }
            }
            (true, true, true) => {
                // src before dst, src wraps, dst wraps
                if cfg!(debug_assertions) { //~allow_dead_code
                    if !(src_pre_wrap_len > dst_pre_wrap_len) {
                        unsafe { core::hint::unreachable_unchecked(); }
                    }
                }
                let delta = src_pre_wrap_len - dst_pre_wrap_len;
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(
                        WrappedIndex::zero(),
                        WrappedIndex::from_arbitrary_number(delta),
                        len - src_pre_wrap_len,
                    );
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots_m1);
                    //@ let r4 = precreate_ref(self);
                    //@ open_ref_VecDeque(r4, q/2);
                    self.copy(
                        WrappedIndex::from_arbitrary_number(self.capacity() - delta),
                        WrappedIndex::zero(),
                        delta,
                    );
                    //@ close_ref_VecDeque(r4);
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots_m2);
                    self.copy(src, dst, dst_pre_wrap_len);
                    //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
                    //@ wrap_copy_arm_ttt(slots0, slots_m1, slots_m2, slots1, cap, src0.0, dst0.0, len0, ks, kl);
                }
            }
        }
        //@ raw_vec::buf_mem_inv();
    }

    /// Copies all values from `src` to `dst`, wrapping around if needed.
    /// Assumes capacity is sufficient.
    #[inline]
    unsafe fn copy_slice(&mut self, dst: WrappedIndex, src: &[T])
    /*@
    req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*& [?q]lifetime_token(k) &*&
        [?qa]lifetime_token(alloc_id.lft) &*&
        0 <= dst.0 &*& (if cap == 0 { dst.0 == 0 } else { dst.0 < cap }) &*&
        src.len() <= cap &*&
        [?fs](src as *T)[..src.len()] |-> ?src_vs &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
    @*/
    /*@
    ens [q]lifetime_token(k) &*& [qa]lifetime_token(alloc_id.lft) &*&
        [fs](src as *T)[..src.len()] |-> src_vs &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1) &*&
        length(slots1) == cap &*&
        if src.len() <= cap - dst.0 {
            take(dst.0, slots1) == take(dst.0, slots0) &&
            take(src.len(), drop(dst.0, slots1)) == map(some, src_vs) &&
            drop(dst.0 + src.len(), slots1) == drop(dst.0 + src.len(), slots0)
        } else {
            take(src.len() - (cap - dst.0), slots1) == map(some, drop(cap - dst.0, src_vs)) &&
            take(dst.0 - (src.len() - (cap - dst.0)), drop(src.len() - (cap - dst.0), slots1)) == take(dst.0 - (src.len() - (cap - dst.0)), drop(src.len() - (cap - dst.0), slots0)) &&
            drop(dst.0, slots1) == map(some, take(cap - dst.0, src_vs))
        };
    @*/
    {
        //@ VecDeque_share__inv();
        if cfg!(debug_assertions) { //~allow_dead_code
            let slen = src.len();
            //@ let rc1 = precreate_ref(self);
            //@ open_ref_VecDeque(rc1, q/2);
            let cap_check = self.capacity();
            //@ close_ref_VecDeque(rc1);
            if !(slen <= cap_check) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        //@ let rc2 = precreate_ref(self);
        //@ open_ref_VecDeque(rc2, q/2);
        let head_room = self.capacity() - dst.as_index();
        //@ close_ref_VecDeque(rc2);
        //@ open raw_vec::buf_mem(alloc_id.lft, ptr, cap, slots0);
        if src.len() <= head_room {
            /*@ {
            if std::mem::size_of::<T>() == 0 {
                close array_at_lft_::<u8>(alloc_id.lft, (ptr + dst.0) as *u8, 0, nil);
                u8s_at_lft__to_array_at_lft_::<T>(ptr + dst.0, src.len());
                open_array_at_lft_(ptr + dst.0, qa/2);
            } else {
                mul_mono_l(dst.0, cap, std::mem::size_of::<T>());
                array_at_lft__split_exact(alloc_id.lft, ptr, dst.0, cap - dst.0);
                close hide_array_at_lft_(alloc_id.lft, ptr, dst.0, take(dst.0, slots0));
                array_at_lft__split_exact(alloc_id.lft, ptr + dst.0, src.len(), cap - dst.0 - src.len());
                close hide_array_at_lft_(alloc_id.lft, ptr + dst.0 + src.len(), cap - dst.0 - src.len(), _);
                open_array_at_lft_(ptr + dst.0, qa/2);
            }
            } @*/
            //@ let rp = precreate_ref(self);
            //@ open_ref_VecDeque(rp, q/2);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                ptr::copy_nonoverlapping(src.as_ptr(), self.ptr().add(dst.as_index()), src.len());
            }
            /*@ {
            close_ref_VecDeque(rp);
            if std::mem::size_of::<T>() == 0 {
                let z = of_u8s_::<T>(nil);
                close_array_at_lft(ptr + dst.0);
                zst_array_at_lft_to_all_eq_rv::<T>(alloc_id.lft, ptr + dst.0, src_vs);
                zst_all_eq_rv_drop(slots0, z, dst.0);
                raw_vec::all_eq_rv_take(drop(dst.0, slots0), z, src.len());
                length_drop(dst.0, slots0);
                length_take(src.len(), drop(dst.0, slots0));
                length_map_eq(some, src_vs);
                raw_vec::all_eq_rv_lists_eq(take(src.len(), drop(dst.0, slots0)), map(some, src_vs), z);
                close raw_vec::buf_mem(alloc_id.lft, ptr, cap, slots0);
            } else {
                close_array_at_lft(ptr + dst.0);
                array_at_lft_to_array_at_lft_(ptr + dst.0);
                open hide_array_at_lft_(alloc_id.lft, ptr, dst.0, ?p0);
                open hide_array_at_lft_(alloc_id.lft, ptr + dst.0 + src.len(), cap - dst.0 - src.len(), ?p2);
                assert array_at_lft_(alloc_id.lft, ptr + dst.0, src.len(), ?p1);
                array_at_lft__join_exact(alloc_id.lft, ptr + dst.0, src.len(), cap - dst.0 - src.len());
                array_at_lft__join_exact(alloc_id.lft, ptr, dst.0, cap - dst.0);
                assert array_at_lft_(alloc_id.lft, ptr, cap, ?slots1);
                drop_drop_add(slots0, dst.0, src.len());
                drop_drop_add(slots1, dst.0, src.len());
                take_append_exact(p0, append(p1, p2));
                drop_append_exact(p0, append(p1, p2));
                take_append_exact(p1, p2);
                drop_append_exact(p1, p2);
                close raw_vec::buf_mem(alloc_id.lft, ptr, cap, slots1);
            }
            } @*/
        } else {
            let (left, right) = unsafe { slice_split_at__VeriFast_wrapper(src, head_room) };
            //@ let rem = src.len() - head_room;
            /*@ {
            if std::mem::size_of::<T>() == 0 {
                array_split(src as *T, head_room);
                close array_at_lft_::<u8>(alloc_id.lft, (ptr + dst.0) as *u8, 0, nil);
                u8s_at_lft__to_array_at_lft_::<T>(ptr + dst.0, head_room);
                open_array_at_lft_(ptr + dst.0, qa/2);
            } else {
                mul_mono_l(dst.0, cap, std::mem::size_of::<T>());
                array_split(src as *T, head_room);
                array_at_lft__split_exact(alloc_id.lft, ptr, rem, cap - rem);
                close hide_array_at_lft_(alloc_id.lft, ptr, rem, take(rem, slots0));
                array_at_lft__split_exact(alloc_id.lft, ptr + rem, dst.0 - rem, head_room);
                close hide_array_at_lft_(alloc_id.lft, ptr + rem, dst.0 - rem, _);
                open_array_at_lft_(ptr + dst.0, qa/2);
            }
            } @*/
            //@ let rp1 = precreate_ref(self);
            //@ open_ref_VecDeque(rp1, q/2);
            //@ let rp2 = precreate_ref(self);
            //@ open_ref_VecDeque(rp2, q/4);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                ptr::copy_nonoverlapping(left.as_ptr(), self.ptr().add(dst.as_index()), left.len());
                /*@ {
                if std::mem::size_of::<T>() == 0 {
                    close_array_at_lft(ptr + dst.0);
                    zst_array_at_lft_to_all_eq_rv::<T>(alloc_id.lft, ptr + dst.0, take(head_room, src_vs));
                    close array_at_lft_::<u8>(alloc_id.lft, ptr as *u8, 0, nil);
                    u8s_at_lft__to_array_at_lft_::<T>(ptr, rem);
                    open_array_at_lft_(ptr, qa/2);
                } else {
                    close_array_at_lft(ptr + dst.0);
                    array_at_lft_to_array_at_lft_(ptr + dst.0);
                    close hide_array_at_lft_(alloc_id.lft, ptr + dst.0, head_room, _);
                    open hide_array_at_lft_(alloc_id.lft, ptr, rem, _);
                    open_array_at_lft_(ptr, qa/2);
                }
                } @*/
                ptr::copy_nonoverlapping(right.as_ptr(), self.ptr(), right.len());
            }
            /*@ {
            close_ref_VecDeque(rp2);
            close_ref_VecDeque(rp1);
            if std::mem::size_of::<T>() == 0 {
                let z = of_u8s_::<T>(nil);
                array_join_exact(src as *T, head_room, rem);
                append_take_drop_eq(src_vs, head_room);
                close_array_at_lft(ptr);
                zst_array_at_lft_to_all_eq_rv::<T>(alloc_id.lft, ptr, drop(head_room, src_vs));
                raw_vec::all_eq_rv_take(slots0, z, rem);
                zst_all_eq_rv_drop(slots0, z, dst.0);
                length_take(rem, slots0);
                length_drop(dst.0, slots0);
                length_take(head_room, src_vs);
                length_drop(head_room, src_vs);
                length_map_eq(some, take(head_room, src_vs));
                length_map_eq(some, drop(head_room, src_vs));
                raw_vec::all_eq_rv_lists_eq(take(rem, slots0), map(some, drop(head_room, src_vs)), z);
                raw_vec::all_eq_rv_lists_eq(drop(dst.0, slots0), map(some, take(head_room, src_vs)), z);
                close raw_vec::buf_mem(alloc_id.lft, ptr, cap, slots0);
            } else {
                array_join_exact(src as *T, head_room, rem);
                append_take_drop_eq(src_vs, head_room);
                close_array_at_lft(ptr);
                array_at_lft_to_array_at_lft_(ptr);
                open hide_array_at_lft_(alloc_id.lft, ptr + rem, dst.0 - rem, ?p1);
                open hide_array_at_lft_(alloc_id.lft, ptr + dst.0, head_room, ?p2);
                assert array_at_lft_(alloc_id.lft, ptr, rem, ?p0);
                array_at_lft__join_exact(alloc_id.lft, ptr + rem, dst.0 - rem, head_room);
                array_at_lft__join_exact(alloc_id.lft, ptr, rem, cap - rem);
                take_append_exact(p0, append(p1, p2));
                drop_append_exact(p0, append(p1, p2));
                take_append_exact(p1, p2);
                drop_append_ge(p0, append(p1, p2), dst.0);
                drop_append_exact(p1, p2);
                close raw_vec::buf_mem(alloc_id.lft, ptr, cap, _);
            }
            } @*/
        }
    }

    /// Copies all values from `src` to `dst` in reversed order, wrapping around if needed.
    /// Assumes capacity is sufficient.
    /// Equivalent to calling [`VecDeque::copy_slice`] with a [reversed](https://doc.rust-lang.org/std/primitive.slice.html#method.reverse) slice.
    #[inline]
    unsafe fn copy_slice_reversed(&mut self, dst: WrappedIndex, src: &[T]) {
        /// # Safety
        ///
        /// See [`ptr::copy_nonoverlapping`].
        unsafe fn copy_nonoverlapping_reversed<T>(src: *const T, dst: *mut T, count: usize) {
            for i in 0..count {
                // SAFETY: Upheld by caller.
                unsafe { ptr::copy_nonoverlapping(src.add(count - 1 - i), dst.add(i), 1) };
            }
        }

        debug_assert!(src.len() <= self.capacity());
        let head_room = self.capacity() - dst.as_index();
        if src.len() <= head_room {
            // ignore-tidy-undocumented-unsafe
            unsafe {
                copy_nonoverlapping_reversed(
                    src.as_ptr(),
                    self.ptr().add(dst.as_index()),
                    src.len(),
                );
            }
        } else {
            let (left, right) = src.split_at(src.len() - head_room);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                copy_nonoverlapping_reversed(
                    right.as_ptr(),
                    self.ptr().add(dst.as_index()),
                    right.len(),
                );
                copy_nonoverlapping_reversed(left.as_ptr(), self.ptr(), left.len());
            }
        }
    }

    /// Writes all values from `iter` to `dst`.
    ///
    /// # Safety
    ///
    /// Assumes no wrapping around happens.
    /// Assumes capacity is sufficient.
    #[inline]
    unsafe fn write_iter(
        &mut self,
        dst: WrappedIndex,
        iter: impl Iterator<Item = T>,
        written: &mut usize,
    ) {
        // ignore-tidy-undocumented-unsafe
        iter.enumerate().for_each(|(i, element)| unsafe {
            self.buffer_write(dst.add(i), element);
            *written += 1;
        });
    }

    /// Writes all values from `iter` to `dst`, wrapping
    /// at the end of the buffer and returns the number
    /// of written values.
    ///
    /// # Safety
    ///
    /// Assumes that `iter` yields at most `len` items.
    /// Assumes capacity is sufficient.
    unsafe fn write_iter_wrapping(
        &mut self,
        dst: WrappedIndex,
        mut iter: impl Iterator<Item = T>,
        len: usize,
    ) -> usize {
        struct Guard<'a, T, A: Allocator> {
            deque: &'a mut VecDeque<T, A>,
            written: usize,
        }

        impl<'a, T, A: Allocator> Drop for Guard<'a, T, A> {
            fn drop(&mut self) {
                self.deque.len += self.written;
            }
        }

        let head_room = self.capacity() - dst.as_index();

        let mut guard = Guard { deque: self, written: 0 };

        if head_room >= len {
            // ignore-tidy-undocumented-unsafe
            unsafe { guard.deque.write_iter(dst, iter, &mut guard.written) };
        } else {
            // ignore-tidy-undocumented-unsafe
            unsafe {
                guard.deque.write_iter(
                    dst,
                    ByRefSized(&mut iter).take(head_room),
                    &mut guard.written,
                );
                guard.deque.write_iter(WrappedIndex::zero(), iter, &mut guard.written)
            };
        }

        guard.written
    }

    /// Frobs the head and tail sections around to handle the fact that we
    /// just reallocated. Unsafe because it trusts old_capacity.
    #[inline]
    unsafe fn handle_capacity_increase(&mut self, old_capacity: usize)
    /*@
    req *self |-> ?self0 &*&
        VecDeque_(?t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
        [?qa]lifetime_token(alloc_id.lft) &*&
        0 <= old_capacity &*& old_capacity <= cap &*& dlen <= old_capacity &*&
        (if old_capacity == 0 { head == 0 } else { head < old_capacity }) &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0) &*&
        exists(?elems) &*&
        ring_slots_valid(take(old_capacity, slots0), old_capacity, head, dlen, elems) == true;
    @*/
    /*@
    ens *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ptr, cap, ?new_head, dlen) &*&
        [qa]lifetime_token(alloc_id.lft) &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1) &*&
        ring_slots_valid(slots1, cap, new_head, dlen, elems) == true;
    @*/
    {
        //@ VecDeque_inv2();
        //@ raw_vec::buf_mem_inv();
        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        //@ let r1 = precreate_ref(self);
        //@ open_ref_VecDeque(r1, 1/2);
        let new_capacity = self.capacity();
        //@ close_ref_VecDeque(r1);
        //@ end_lifetime(k1);
        //@ end_share_VecDeque(self);
        if cfg!(debug_assertions) { //~allow_dead_code
            if !(new_capacity >= old_capacity) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }

        // can't use is_contiguous() because the capacity is already updated.
        //@ open_points_to(self);
        let cond_a = {
            //@ let r_head_a = precreate_ref(&(*self).head);
            //@ init_ref_readonly(r_head_a, 1/2);
            let head_ref_a = &self.head;
            //@ let kh_a = begin_lifetime();
            //@ close ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head_a)();
            //@ borrow(kh_a, ref_initialized_(r_head_a));
            //@ full_borrow_into_frac(kh_a, ref_initialized_(r_head_a));
            let rhs_a = old_capacity - self.len;
            //@ let r_rhs_a = precreate_ref(&rhs_a);
            //@ init_ref_readonly(r_rhs_a, 1/2);
            let cmp_res = unsafe { WrappedIndex_le_usize__VeriFast_wrapper(head_ref_a, &*(&rhs_a as *const usize)) };
            //@ end_ref_readonly(r_rhs_a);
            //@ end_lifetime(kh_a);
            //@ borrow_end(kh_a, ref_initialized_(r_head_a));
            //@ open ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head_a)();
            //@ end_ref_readonly(r_head_a);
            cmp_res
        };
        //@ close_points_to(self);
        if cond_a {
            // A
            // Nop
            /*@ {
            take_drop_commute(slots0, head, dlen);
            take_take_min(slots0, head + dlen, old_capacity);
            take_drop_commute(take(old_capacity, slots0), head, dlen);
            } @*/
        } else {
            //@ open_points_to(self);
            let head_len = old_capacity - self.head.as_index();
            let tail_len = self.len - head_len;
            //@ close_points_to(self);
            if head_len > tail_len && new_capacity - old_capacity >= tail_len {
                // B
                /*@ {
                take_take_min(slots0, tail_len, old_capacity);
                map_some_all_some(drop(head_len, elems));
                } @*/
                //@ let k2 = begin_lifetime();
                //@ share_VecDeque(k2, self);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy_nonoverlapping(
                        WrappedIndex::zero(),
                        WrappedIndex::from_arbitrary_number(old_capacity),
                        tail_len,
                    );
                }
                /*@ {
                end_lifetime(k2);
                end_share_VecDeque(self);
                assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
                open copy_result_p(slots0, 0, old_capacity, tail_len, slots1);
                copy_result_preserve_before(slots0, 0, old_capacity, tail_len, slots1, head, head_len);
                take_drop_commute(slots0, head, head_len);
                take_take_min(slots0, head + head_len, old_capacity);
                take_drop_commute(take(old_capacity, slots0), head, head_len);
                take_drop_append_split(slots1, head, head_len, tail_len);
                map_append_eq(some, take(head_len, elems), drop(head_len, elems));
                append_take_drop_eq(elems, head_len);
                } @*/
            } else {
                // C
                let new_head = WrappedIndex::from_arbitrary_number(new_capacity - head_len);
                //@ let k3 = begin_lifetime();
                //@ share_VecDeque(k3, self);
                //@ open VecDeque_share_(k3, t, self, alloc_id, ptr, cap, head, dlen);
                //@ open_frac_borrow(k3, VecDeque_frac_borrow_content(self, head, dlen), 1/2);
                //@ open [?fh]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    // can't use copy_nonoverlapping here, because if e.g. head_len = 2
                    // and new_capacity = old_capacity + 1, then the heads overlap.
                    self.copy(self.head, new_head, head_len);
                }
                //@ close [fh]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
                //@ close_frac_borrow(fh, VecDeque_frac_borrow_content(self, head, dlen));
                //@ end_lifetime(k3);
                //@ end_share_VecDeque(self);
                //@ open_points_to(self);
                self.head = new_head;
                //@ let self1 = *self;
                //@ close_points_to(self);
                /*@ {
                open VecDeque_(t, ?self_m, alloc_id, ptr, cap, head, dlen);
                close VecDeque_(t, self1, alloc_id, ptr, cap, new_head.0, dlen);
                assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
                open copy_result_p(slots0, head, new_head.0, head_len, slots1);
                copy_result_preserve_before(slots0, head, new_head.0, head_len, slots1, 0, tail_len);
                take_take_min(slots0, tail_len, old_capacity);
                take_drop_commute(slots0, head, head_len);
                take_take_min(slots0, head + head_len, old_capacity);
                take_drop_commute(take(old_capacity, slots0), head, head_len);
                } @*/
            }
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            //@ let k4 = begin_lifetime();
            //@ share_VecDeque(k4, self);
            //@ open VecDeque_share_(k4, t, self, alloc_id, ptr, cap, ?hf, dlen);
            //@ open_frac_borrow(k4, VecDeque_frac_borrow_content(self, hf, dlen), 1/2);
            //@ open [?fh4]VecDeque_frac_borrow_content::<T, A>(self, hf, dlen)();
            let lt_ok = {
                //@ let r_head_c = precreate_ref(&(*self).head);
                //@ init_ref_readonly(r_head_c, 1/2);
                let head_ref_c = &self.head;
                //@ let kh_c = begin_lifetime();
                //@ close ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head_c)();
                //@ borrow(kh_c, ref_initialized_(r_head_c));
                //@ full_borrow_into_frac(kh_c, ref_initialized_(r_head_c));
                //@ let r4 = precreate_ref(self);
                //@ open_ref_VecDeque_at(k4, r4, 1/4);
                let cap_val_c = self.capacity();
                //@ close_ref_VecDeque(r4);
                //@ let r_cap_c = precreate_ref(&cap_val_c);
                //@ init_ref_readonly(r_cap_c, 1/2);
                let cmp_res = unsafe { WrappedIndex_lt_usize__VeriFast_wrapper(head_ref_c, &*(&cap_val_c as *const usize)) };
                //@ end_ref_readonly(r_cap_c);
                //@ end_lifetime(kh_c);
                //@ borrow_end(kh_c, ref_initialized_(r_head_c));
                //@ open ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head_c)();
                //@ end_ref_readonly(r_head_c);
                cmp_res
            };
            //@ close [fh4]VecDeque_frac_borrow_content::<T, A>(self, hf, dlen)();
            //@ close_frac_borrow(fh4, VecDeque_frac_borrow_content(self, hf, dlen));
            if !lt_ok {
                //@ let r5 = precreate_ref(self);
                //@ open_ref_VecDeque_at(k4, r5, 1/2);
                let cap_c2 = self.capacity();
                //@ close_ref_VecDeque(r5);
                if !(cap_c2 == 0) {
                    unsafe { core::hint::unreachable_unchecked(); }
                }
            }
            //@ end_lifetime(k4);
            //@ end_share_VecDeque(self);
        }
    }

    /// Creates an iterator which uses a closure to determine if an element in the range should be removed.
    ///
    /// If the closure returns `true`, the element is removed from the deque and yielded. If the closure
    /// returns `false`, or panics, the element remains in the deque and will not be yielded.
    ///
    /// Only elements that fall in the provided range are considered for extraction, but any elements
    /// after the range will still have to be moved if any element has been extracted.
    ///
    /// If the returned `ExtractIf` is not exhausted, e.g. because it is dropped without iterating
    /// or the iteration short-circuits, then the remaining elements will be retained.
    /// Use `extract_if().for_each(drop)` if you do not need the returned iterator,
    /// or [`retain_mut`] with a negated predicate if you also do not need to restrict the range.
    ///
    /// [`retain_mut`]: VecDeque::retain_mut
    ///
    /// Using this method is equivalent to the following code:
    ///
    /// ```
    /// #![feature(vec_deque_extract_if)]
    /// # use std::collections::VecDeque;
    /// # let some_predicate = |x: &mut i32| { *x % 2 == 1 };
    /// # let mut deq: VecDeque<_> = (0..10).collect();
    /// # let mut deq2 = deq.clone();
    /// # let range = 1..5;
    /// let mut i = range.start;
    /// let end_items = deq.len() - range.end;
    /// # let mut extracted = vec![];
    ///
    /// while i < deq.len() - end_items {
    ///     if some_predicate(&mut deq[i]) {
    ///         let val = deq.remove(i).unwrap();
    ///         // your code here
    /// #         extracted.push(val);
    ///     } else {
    ///         i += 1;
    ///     }
    /// }
    ///
    /// # let extracted2: Vec<_> = deq2.extract_if(range, some_predicate).collect();
    /// # assert_eq!(deq, deq2);
    /// # assert_eq!(extracted, extracted2);
    /// ```
    ///
    /// But `extract_if` is easier to use. `extract_if` is also more efficient,
    /// because it can backshift the elements of the array in bulk.
    ///
    /// The iterator also lets you mutate the value of each element in the
    /// closure, regardless of whether you choose to keep or remove it.
    ///
    /// # Panics
    ///
    /// If `range` is out of bounds.
    ///
    /// # Examples
    ///
    /// Splitting a deque into even and odd values, reusing the original deque:
    ///
    /// ```
    /// #![feature(vec_deque_extract_if)]
    /// use std::collections::VecDeque;
    ///
    /// let mut numbers = VecDeque::from([1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15]);
    ///
    /// let evens = numbers.extract_if(.., |x| *x % 2 == 0).collect::<VecDeque<_>>();
    /// let odds = numbers;
    ///
    /// assert_eq!(evens, VecDeque::from([2, 4, 6, 8, 14]));
    /// assert_eq!(odds, VecDeque::from([1, 3, 5, 9, 11, 13, 15]));
    /// ```
    ///
    /// Using the range argument to only process a part of the deque:
    ///
    /// ```
    /// #![feature(vec_deque_extract_if)]
    /// use std::collections::VecDeque;
    ///
    /// let mut items = VecDeque::from([0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 2]);
    /// let ones = items.extract_if(7.., |x| *x == 1).collect::<VecDeque<_>>();
    /// assert_eq!(items, VecDeque::from([0, 0, 0, 0, 0, 0, 0, 2, 2, 2]));
    /// assert_eq!(ones.len(), 3);
    /// ```
    #[unstable(feature = "vec_deque_extract_if", issue = "147750")]
    pub fn extract_if<F, R>(&mut self, range: R, filter: F) -> ExtractIf<'_, T, F, A>
    where
        F: FnMut(&mut T) -> bool,
        R: RangeBounds<usize>,
    {
        ExtractIf::new(self, filter, range)
    }
}

impl<T> VecDeque<T> {
    /// Creates an empty deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<u32> = VecDeque::new();
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_deque_new", since = "1.68.0")]
    #[must_use]
    pub const fn new() -> VecDeque<T> {
        // FIXME(const-hack): This should just be `VecDeque::new_in(Global)` once that hits stable.
        VecDeque { head: WrappedIndex::zero(), len: 0, buf: RawVec::new() }
    }

    /// Creates an empty deque with space for at least `capacity` elements.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<i32> = VecDeque::with_capacity(10);
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[must_use]
    pub fn with_capacity(capacity: usize) -> VecDeque<T> {
        Self::with_capacity_in(capacity, Global)
    }

    /// Creates an empty deque with space for at least `capacity` elements.
    ///
    /// # Errors
    ///
    /// Returns an error if the capacity exceeds `isize::MAX` _bytes_,
    /// or if the allocator reports allocation failure.
    ///
    /// # Examples
    ///
    /// ```
    /// # #![feature(try_with_capacity)]
    /// # #[allow(unused)]
    /// # fn example() -> Result<(), std::collections::TryReserveError> {
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<u32> = VecDeque::try_with_capacity(10)?;
    /// # Ok(()) }
    /// ```
    #[inline]
    #[unstable(feature = "try_with_capacity", issue = "91913")]
    pub fn try_with_capacity(capacity: usize) -> Result<VecDeque<T>, TryReserveError> {
        Ok(VecDeque {
            head: WrappedIndex::zero(),
            len: 0,
            buf: RawVec::try_with_capacity_in(capacity, Global)?,
        })
    }
}

impl<T, A: Allocator> VecDeque<T, A> {
    /// Creates an empty deque.
    ///
    /// # Examples
    ///
    /// ```
    /// # #![feature(allocator_ext)]
    ///
    /// use std::collections::VecDeque;
    /// use std::alloc::Global;
    ///
    /// let deque: VecDeque<i32> = VecDeque::new_in(Global);
    /// ```
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub const fn new_in(alloc: A) -> VecDeque<T, A>
    //@ req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id);
    //@ ens thread_token(t) &*& VecDeque_(t, result, alloc_id, ?ptr, ?cap, 0, 0) &*& ring_buf(alloc_id.lft, t, ptr, cap, 0, 0, nil);
    /*@
    safety_proof {
        std::alloc::open_Allocator_own(alloc);
        let result = call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, result);
    }
    @*/
    {
        let r = VecDeque { head: WrappedIndex::zero(), len: 0, buf: RawVec::new_in(alloc) };
        /*@ {
        raw_vec::RawVec_inv2();
        raw_vec::buf_mem_inv();
        close VecDeque_(t, r, alloc_id, ?ptr, ?cap, 0, 0);
        close foreach(nil, own::<T>(t));
        close ring_buf(alloc_id.lft, t, ptr, cap, 0, 0, nil);
        } @*/
        r
    }

    /// Creates an empty deque with space for at least `capacity` elements.
    ///
    /// # Examples
    ///
    /// ```
    /// # #![feature(allocator_ext)]
    ///
    /// use std::collections::VecDeque;
    /// use std::alloc::Global;
    ///
    /// let deque: VecDeque<i32> = VecDeque::with_capacity_in(10, Global);
    /// ```
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn with_capacity_in(capacity: usize, alloc: A) -> VecDeque<T, A>
    //@ req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*& t == currentThread;
    //@ ens thread_token(t) &*& VecDeque_(t, result, alloc_id, ?ptr, ?cap, 0, 0) &*& ring_buf(alloc_id.lft, t, ptr, cap, 0, 0, nil) &*& capacity <= cap;
    /*@
    safety_proof {
        std::alloc::open_Allocator_own(alloc);
        let result = call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, result);
    }
    @*/
    {
        let r = VecDeque {
            head: WrappedIndex::zero(),
            len: 0,
            buf: RawVec::with_capacity_in(capacity, alloc),
        };
        /*@ {
        raw_vec::RawVec_inv2();
        raw_vec::buf_mem_inv();
        close VecDeque_(t, r, alloc_id, ?ptr, ?cap, 0, 0);
        close foreach(nil, own::<T>(t));
        close ring_buf(alloc_id.lft, t, ptr, cap, 0, 0, nil);
        } @*/
        r
    }

    /// Creates a `VecDeque` from a raw allocation, when the initialized
    /// part of that allocation forms a *contiguous* subslice thereof.
    ///
    /// For use by `vec::IntoIter::into_vecdeque`
    ///
    /// # Safety
    ///
    /// All the usual requirements on the allocated memory like in
    /// `Vec::from_raw_parts_in`, but takes a *range* of elements that are
    /// initialized rather than only supporting `0..len`.  Requires that
    /// `initialized.start` ≤ `initialized.end` ≤ `capacity`.
    /// Also, `initialized.start` < `capacity`, unless both are 0.
    #[inline]
    #[cfg(not(test))]
    pub(crate) unsafe fn from_contiguous_raw_parts_in(
        ptr: *mut T,
        initialized: Range<usize>,
        capacity: usize,
        alloc: A,
    ) -> Self
    /*@
    req std::alloc::Allocator(?t, alloc, ?alloc_id) &*&
        ptr as usize != 0 &*&
        ptr as usize % std::mem::align_of::<T>() == 0 &*&
        0 <= initialized.start &*& initialized.start <= initialized.end &*& initialized.end <= capacity &*&
        (initialized.start == 0 && capacity == 0 || initialized.start < capacity) &*&
        (if capacity * std::mem::size_of::<T>() == 0 {
            true
        } else {
            std::alloc::Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride)) &*&
            std::alloc::alloc_block_in(alloc_id, ptr as *u8, allocLayout)
        }) &*&
        array_at_lft(alloc_id.lft, ptr + initialized.start, initialized.end - initialized.start, ?elems) &*&
        (if std::mem::size_of::<T>() == 0 {
            pointer_within_limits(ptr) == true
        } else {
            array_at_lft_(alloc_id.lft, ptr, initialized.start, _) &*&
            array_at_lft_(alloc_id.lft, ptr + initialized.end, capacity - initialized.end, _)
        }) &*&
        foreach(elems, own::<T>(t));
    @*/
    /*@
    ens VecDeque_(t, result, alloc_id, ptr, ?cap, initialized.start, initialized.end - initialized.start) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, initialized.start, initialized.end - initialized.start, elems) &*&
        cap == (if std::mem::size_of::<T>() == 0 { usize::MAX } else { capacity });
    @*/
    {
        if cfg!(debug_assertions) { //~allow_dead_code
            if !(initialized.start <= initialized.end) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            if !(initialized.end <= capacity) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            if !(initialized.start == 0 && capacity == 0 || initialized.start < capacity) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }

        // SAFETY: Our safety precondition guarantees the range length won't wrap,
        // that the allocation is valid for use in `RawVec` with `alloc`,
        // and that the range contains valid elements.
        // We have `head`, `len` ≤ `cap`, since `start`, `end` ≤ `cap`.
        // Also, `head` < `cap` unless `head` = `cap` = `0`.
        let r = unsafe {
            VecDeque {
                head: WrappedIndex::from_arbitrary_number(initialized.start),
                len: usize_unchecked_sub__VeriFast_wrapper(initialized.end, initialized.start),
                buf: RawVec::from_raw_parts_in(ptr, capacity, alloc),
            }
        };
        /*@ {
        let cap = if std::mem::size_of::<T>() == 0 { usize::MAX } else { capacity };
        let len = initialized.end - initialized.start;
        close VecDeque_(t, r, alloc_id, ptr, cap, initialized.start, len);
        close ring_slices(alloc_id.lft, ptr, cap, initialized.start, len, elems, nil);
        close foreach(nil, own::<T>(t));
        ring_slices_to_buf(alloc_id.lft, t, ptr, cap, initialized.start, len);
        append_nil(elems);
        } @*/
        r
    }

    /// Provides a reference to the element at the given index.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(3);
    /// buf.push_back(4);
    /// buf.push_back(5);
    /// buf.push_back(6);
    /// assert_eq!(buf.get(1), Some(&4));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn get<'a>(&'a self, index: usize) -> Option<&'a T>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('a) &*&
        [_](<collections::vec_deque::VecDeque<T, A>>.share('a, t, self));
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        <std::option::Option<&'a T>>.own(t, result);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ open collections::vec_deque::VecDeque_share::<T, A>('a, t, self);
        //@ assert [_]VecDeque_share_('a, t, self, ?alloc_id, ?ptr, ?cap, ?head, ?dlen);
        //@ VecDeque_share__inv();
        //@ open VecDeque_share_('a, t, self, alloc_id, ptr, cap, head, dlen);
        //@ open_frac_borrow('a, VecDeque_frac_borrow_content(self, head, dlen), qa/2);
        //@ open [?fl]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
        let cond = index < self.len;
        //@ close [fl]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
        //@ close_frac_borrow(fl, VecDeque_frac_borrow_content(self, head, dlen));
        if cond {
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque_at('a, r0, qa/2);
            let idx = unsafe { &*(self as *const Self) }.to_wrapped_index(index);
            //@ close_ref_VecDeque(r0);
            //@ let wi = idx.0;
            //@ ptr_within_limits_range(ptr, cap, wi);
            //@ if std::mem::size_of::<T>() != 0 { mul_mono_l(wi, cap, std::mem::size_of::<T>()); }
            // ignore-tidy-undocumented-unsafe
            unsafe {
                //@ let r1 = precreate_ref(self);
                //@ open_ref_VecDeque_at('a, r1, qa/2);
                let elem_ptr = (&*(self as *const Self)).ptr().add(idx.as_index());
                //@ close_ref_VecDeque(r1);
                /*@ {
                if std::mem::size_of::<T>() == 0 {
                    if head <= cap - dlen {
                        array_share_elem::<T>('a, t, ptr + head, dlen, 0);
                    } else {
                        array_share_elem::<T>('a, t, ptr + head, cap - head, 0);
                    }
                    assert ptr + head == ptr + wi;
                } else {
                    if head <= cap - dlen {
                        assert wi == head + index;
                        array_share_elem::<T>('a, t, ptr + head, dlen, index);
                        ptr_add_assoc::<T>(ptr, head, index);
                    } else if index < cap - head {
                        assert wi == head + index;
                        array_share_elem::<T>('a, t, ptr + head, cap - head, index);
                        ptr_add_assoc::<T>(ptr, head, index);
                    } else {
                        assert wi == index - (cap - head);
                        array_share_elem::<T>('a, t, ptr, dlen - (cap - head), index - (cap - head));
                        assert ptr + (index - (cap - head)) == ptr + wi;
                    }
                }
                } @*/
                //@ let p_ref = precreate_ref(elem_ptr);
                //@ produce_type_interp::<T>();
                //@ init_ref_share::<T>('a, t, p_ref);
                //@ leak type_interp::<T>();
                //@ close_ref_own::<'a, T>(p_ref);
                //@ close <std::option::Option<&'a T>>.own(t, std::option::Option::Some(p_ref));
                //@ open_frac_borrow('a, ref_initialized_(p_ref), qa/2);
                //@ open [?fr]ref_initialized_::<T>(p_ref)();
                let r = &*elem_ptr;
                //@ close [fr]ref_initialized_::<T>(p_ref)();
                //@ close_frac_borrow(fr, ref_initialized_(p_ref));
                Some(r)
            }
        } else {
            //@ close <std::option::Option<&'a T>>.own(t, std::option::Option::None);
            None
        }
    }

    /// Provides a mutable reference to the element at the given index.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(3);
    /// buf.push_back(4);
    /// buf.push_back(5);
    /// buf.push_back(6);
    /// assert_eq!(buf[1], 4);
    /// if let Some(elem) = buf.get_mut(1) {
    ///     *elem = 7;
    /// }
    /// assert_eq!(buf[1], 7);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn get_mut<'a>(&'a mut self, index: usize) -> Option<&'a mut T>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(t, self));
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        <std::option::Option<&'a mut T>>.own(t, result);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ assume(lifetime_inclusion('a, lft_of_type::<A>()) == true); // Rust WF implied bound from &'a mut VecDeque<T, A> (cf. upstream VeriFast 26.10 vec/mod.rs:855)
        //@ let klong = open_full_borrow_strong('a, <VecDeque<T, A>>.full_borrow_content(t, self), qa/2);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, *self);
        //@ VecDeque_inv2();
        //@ assert VecDeque_(t, _, ?alloc_id, ?ptr0, ?cap0, ?head0, ?dlen) &*& ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, ?elems);
        //@ open_points_to(self);
        let cond = index < self.len;
        //@ close_points_to(self);
        if cond {
            //@ let k0 = begin_lifetime();
            //@ share_VecDeque(k0, self);
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r0, 1/4);
            let idx = self.to_wrapped_index(index);
            //@ close_ref_VecDeque(r0);
            //@ let wi = idx.0;
            //@ open ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, elems);
            //@ assert raw_vec::buf_mem(alloc_id.lft, ptr0, cap0, ?slots0);
            //@ buf_mem_ptr_within_limits(alloc_id.lft, ptr0, cap0, wi);
            //@ if std::mem::size_of::<T>() != 0 { mul_mono_l(wi, cap0, std::mem::size_of::<T>()); }
            // ignore-tidy-undocumented-unsafe
            unsafe {
                //@ let r1 = precreate_ref(self);
                //@ open_ref_VecDeque_at(k0, r1, 1/4);
                let elem_ptr = self.ptr().add(idx.as_index());
                //@ close_ref_VecDeque(r1);
                //@ end_lifetime(k0);
                //@ end_share_VecDeque(self);
                /*@ {
                if std::mem::size_of::<T>() == 0 {
                    raw_vec::buf_mem_inv();
                    all_eq_rv_to_all_eq(slots0, of_u8s_::<T>(nil));
                }
                buf_mem_extract_slot(alloc_id.lft, ptr0, cap0, wi);
                if std::mem::size_of::<T>() == 0 {
                    let z = of_u8s_::<T>(nil);
                    all_eq_nth(slots0, z, wi);
                    ring_valid_to_all_eq_elems(slots0, cap0, head0, dlen, elems, z);
                    length_map_eq(some, elems);
                    all_eq_nth(map(some, elems), z, index);
                    nth_map_eq(index, some, elems);
                    map_take(some, index, elems);
                    map_drop(some, index + 1, elems);
                    all_eq_take(map(some, elems), z, index);
                    all_eq_drop(map(some, elems), z, index + 1);
                } else {
                    ring_slots_extract_elem(slots0, cap0, head0, dlen, elems, index);
                }
                let v0 = nth(index, elems);
                close points_to_at_lft(alloc_id.lft, elem_ptr, v0);
                foreach_split_at(own::<T>(t), elems, index);
                open own::<T>(t)(v0);
                finish_elem_full_borrow('a, klong, t, self, elem_ptr, wi, index, some(v0), take(index, elems), drop(index + 1, elems));
                close_ref_mut_own::<'a, T>(t, elem_ptr);
                close <std::option::Option<&'a mut T>>.own(t, std::option::Option::Some(elem_ptr));
                } @*/
                Some(&mut *elem_ptr)
            }
        } else {
            //@ close_identity_full_borrow('a, klong, t, self);
            //@ close <std::option::Option<&'a mut T>>.own(t, std::option::Option::None);
            None
        }
    }

    /// Swaps elements at indices `i` and `j`.
    ///
    /// `i` and `j` may be equal.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Panics
    ///
    /// Panics if either index is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(3);
    /// buf.push_back(4);
    /// buf.push_back(5);
    /// assert_eq!(buf, [3, 4, 5]);
    /// buf.swap(0, 2);
    /// assert_eq!(buf, [5, 4, 3]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn swap(&mut self, i: usize, j: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ptr, cap, head, dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, ?elems1) &*&
        i < dlen &*& j < dlen;
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ let k0 = begin_lifetime();
        //@ share_VecDeque(k0, self);
        let len_i = {
            //@ let r_i = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r_i, 1/4);
            let li = self.len();
            //@ close_ref_VecDeque(r_i);
            li
        };
        if !(i < len_i) {
            core::panicking::panic("assertion failed: i < self.len()");
        }
        let len_j = {
            //@ let r_j = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r_j, 1/4);
            let lj = self.len();
            //@ close_ref_VecDeque(r_j);
            lj
        };
        if !(j < len_j) {
            core::panicking::panic("assertion failed: j < self.len()");
        }
        let ri = {
            //@ let r_ri = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r_ri, 1/4);
            let w = self.to_wrapped_index(i);
            //@ close_ref_VecDeque(r_ri);
            w
        };
        let rj = {
            //@ let r_rj = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r_rj, 1/4);
            let w = self.to_wrapped_index(j);
            //@ close_ref_VecDeque(r_rj);
            w
        };
        //@ open ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, elems);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
        //@ raw_vec::buf_mem_inv();
        //@ buf_mem_ptr_within_limits(alloc_id.lft, ptr, cap, ri.0);
        //@ buf_mem_ptr_within_limits(alloc_id.lft, ptr, cap, rj.0);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let qa = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let pi = {
                //@ let r_pi = precreate_ref(self);
                //@ open_ref_VecDeque_at(k0, r_pi, 1/4);
                let base = self.ptr();
                //@ close_ref_VecDeque(r_pi);
                base.add(ri.as_index())
            };
            let pj = {
                //@ let r_pj = precreate_ref(self);
                //@ open_ref_VecDeque_at(k0, r_pj, 1/4);
                let base = self.ptr();
                //@ close_ref_VecDeque(r_pj);
                base.add(rj.as_index())
            };
            /*@ {
            if std::mem::size_of::<T>() == 0 {
                close ptr_swap_pre(alloc_id.lft, pi, pj, true, nth(i, elems), nth(i, elems));
            } else {
                open raw_vec::buf_mem(alloc_id.lft, ptr, cap, slots0);
                if i == j {
                    ring_slots_extract_elem(slots0, cap, head, dlen, elems, i);
                    array_at_lft__extract_slot(alloc_id.lft, ptr, cap, ri.0);
                    close points_to_at_lft(alloc_id.lft, ptr + ri.0, nth(i, elems));
                    close ptr_swap_pre(alloc_id.lft, pi, pj, true, nth(i, elems), nth(i, elems));
                } else if i < j {
                    ring_slots_swap_two(slots0, cap, head, dlen, elems, i, j);
                    if ri.0 < rj.0 {
                        array_at_lft__extract_two_slots(alloc_id.lft, ptr, cap, ri.0, rj.0);
                        close points_to_at_lft(alloc_id.lft, ptr + ri.0, nth(i, elems));
                        close points_to_at_lft(alloc_id.lft, ptr + rj.0, nth(j, elems));
                        close ptr_swap_pre(alloc_id.lft, pi, pj, false, nth(i, elems), nth(j, elems));
                    } else {
                        array_at_lft__extract_two_slots(alloc_id.lft, ptr, cap, rj.0, ri.0);
                        close points_to_at_lft(alloc_id.lft, ptr + ri.0, nth(i, elems));
                        close points_to_at_lft(alloc_id.lft, ptr + rj.0, nth(j, elems));
                        close ptr_swap_pre(alloc_id.lft, pi, pj, false, nth(i, elems), nth(j, elems));
                    }
                } else {
                    ring_slots_swap_two(slots0, cap, head, dlen, elems, j, i);
                    if ri.0 < rj.0 {
                        array_at_lft__extract_two_slots(alloc_id.lft, ptr, cap, ri.0, rj.0);
                        close points_to_at_lft(alloc_id.lft, ptr + ri.0, nth(i, elems));
                        close points_to_at_lft(alloc_id.lft, ptr + rj.0, nth(j, elems));
                        close ptr_swap_pre(alloc_id.lft, pi, pj, false, nth(i, elems), nth(j, elems));
                    } else {
                        array_at_lft__extract_two_slots(alloc_id.lft, ptr, cap, rj.0, ri.0);
                        close points_to_at_lft(alloc_id.lft, ptr + ri.0, nth(i, elems));
                        close points_to_at_lft(alloc_id.lft, ptr + rj.0, nth(j, elems));
                        close ptr_swap_pre(alloc_id.lft, pi, pj, false, nth(i, elems), nth(j, elems));
                    }
                }
            }
            } @*/
            let swap_res = ptr_swap__VeriFast_wrapper(pi, pj);
            /*@ {
            if std::mem::size_of::<T>() == 0 {
                open ptr_swap_post(alloc_id.lft, pi, pj, true, nth(i, elems), nth(i, elems));
                close ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, elems);
            } else if i == j {
                open ptr_swap_post(alloc_id.lft, pi, pj, true, nth(i, elems), nth(i, elems));
                open points_to_at_lft(alloc_id.lft, ptr + ri.0, nth(i, elems));
                array_at_lft__replace_slot(alloc_id.lft, ptr, cap, ri.0);
                close raw_vec::buf_mem(alloc_id.lft, ptr, cap, _);
                close ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, elems);
            } else if i < j {
                open ptr_swap_post(alloc_id.lft, pi, pj, false, nth(i, elems), nth(j, elems));
                open points_to_at_lft(alloc_id.lft, ptr + ri.0, nth(j, elems));
                open points_to_at_lft(alloc_id.lft, ptr + rj.0, nth(i, elems));
                if ri.0 < rj.0 {
                    array_at_lft__replace_two_slots(alloc_id.lft, ptr, cap, ri.0, rj.0, some(nth(j, elems)), some(nth(i, elems)));
                } else {
                    array_at_lft__replace_two_slots(alloc_id.lft, ptr, cap, rj.0, ri.0, some(nth(i, elems)), some(nth(j, elems)));
                }
                close raw_vec::buf_mem(alloc_id.lft, ptr, cap, _);
                foreach_swap_distinct(own::<T>(t), elems, i, j);
                close ring_buf(alloc_id.lft, t, ptr, cap, head, dlen,
                    append(take(i, elems), cons(nth(j, elems), append(take(j - i - 1, drop(i + 1, elems)), cons(nth(i, elems), drop(j + 1, elems))))));
            } else {
                open ptr_swap_post(alloc_id.lft, pi, pj, false, nth(i, elems), nth(j, elems));
                open points_to_at_lft(alloc_id.lft, ptr + ri.0, nth(j, elems));
                open points_to_at_lft(alloc_id.lft, ptr + rj.0, nth(i, elems));
                if ri.0 < rj.0 {
                    array_at_lft__replace_two_slots(alloc_id.lft, ptr, cap, ri.0, rj.0, some(nth(j, elems)), some(nth(i, elems)));
                } else {
                    array_at_lft__replace_two_slots(alloc_id.lft, ptr, cap, rj.0, ri.0, some(nth(i, elems)), some(nth(j, elems)));
                }
                close raw_vec::buf_mem(alloc_id.lft, ptr, cap, _);
                foreach_swap_distinct(own::<T>(t), elems, j, i);
                close ring_buf(alloc_id.lft, t, ptr, cap, head, dlen,
                    append(take(j, elems), cons(nth(i, elems), append(take(i - j - 1, drop(j + 1, elems)), cons(nth(j, elems), drop(i + 1, elems))))));
            }
            } @*/
            //@ lifetime_token_trade_back(qa, alloc_id.lft);
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            swap_res
        }
    }

    /// Returns the number of elements the deque can hold without
    /// reallocating.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let buf: VecDeque<i32> = VecDeque::with_capacity(10);
    /// assert!(buf.capacity() >= 10);
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn capacity(&self) -> usize
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == cap;
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        call();
    }
    @*/
    {
        //@ VecDeque_share__inv();
        if T::IS_ZST {
            usize::MAX
        } else {
            //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
            //@ let buf_ref = precreate_ref(&(*self).buf);
            //@ raw_vec::init_ref_RawVec_meta_(buf_ref);
            //@ open_frac_borrow(k, ref_initialized_(buf_ref), q/2);
            //@ open [?f]ref_initialized_::<raw_vec::RawVec<T, A>>(buf_ref)();
            let r = self.buf.capacity();
            //@ close [f]ref_initialized_::<raw_vec::RawVec<T, A>>(buf_ref)();
            //@ close_frac_borrow(f, ref_initialized_(buf_ref));
            r
        }
    }

    /// Reserves the minimum capacity for at least `additional` more elements to be inserted in the
    /// given deque. Does nothing if the capacity is already sufficient.
    ///
    /// Note that the allocator may give the collection more space than it requests. Therefore
    /// capacity can not be relied upon to be precisely minimal. Prefer [`reserve`] if future
    /// insertions are expected.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity overflows `usize`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<i32> = [1].into();
    /// buf.reserve_exact(10);
    /// assert!(buf.capacity() >= 11);
    /// ```
    ///
    /// [`reserve`]: VecDeque::reserve
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn reserve_exact(&mut self, additional: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr0, ?cap0, ?head0, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ?ptr1, ?cap1, ?head1, dlen) &*&
        ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems) &*&
        dlen + additional <= usize::MAX &*&
        dlen + additional <= cap1;
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ open_points_to(self);
        let opt_cap = self.len.checked_add(additional);
        //@ close_points_to(self);
        let new_cap = unsafe { Option_expect_usize__VeriFast_wrapper(opt_cap, "capacity overflow") };
        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        //@ let r1 = precreate_ref(self);
        //@ open_ref_VecDeque(r1, 1/2);
        let old_cap = self.capacity();
        //@ close_ref_VecDeque(r1);
        //@ end_lifetime(k1);
        //@ end_share_VecDeque(self);

        if new_cap > old_cap {
            //@ open ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, elems);
            //@ assert raw_vec::buf_mem(alloc_id.lft, ptr0, cap0, ?slots0);
            //@ open VecDeque_(t, ?self_m, alloc_id, ptr0, cap0, head0, dlen);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            self.buf.reserve_exact(self.len, additional);
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            //@ assert *self |-> ?self_r;
            //@ raw_vec::RawVec_inv2();
            //@ assert raw_vec::RawVec(t, self_r.buf, alloc_id, ?ptr1, ?cap1);
            //@ close VecDeque_(t, self_r, alloc_id, ptr1, cap1, head0, dlen);
            //@ VecDeque_inv2();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
            //@ let qa = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
            //@ close exists(elems);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
            //@ lifetime_token_trade_back(qa, alloc_id.lft);
            //@ assert VecDeque_(t, _, alloc_id, ptr1, cap1, ?head1, dlen);
            //@ close ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
        }
    }

    /// Reserves capacity for at least `additional` more elements to be inserted in the given
    /// deque. The collection may reserve more space to speculatively avoid frequent reallocations.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity overflows `usize`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<i32> = [1].into();
    /// buf.reserve(10);
    /// assert!(buf.capacity() >= 11);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[cfg_attr(not(test), rustc_diagnostic_item = "vecdeque_reserve")]
    pub fn reserve(&mut self, additional: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr0, ?cap0, ?head0, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ?ptr1, ?cap1, ?head1, dlen) &*&
        ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems) &*&
        dlen + additional <= usize::MAX &*&
        dlen + additional <= cap1;
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ open_points_to(self);
        let opt_cap = self.len.checked_add(additional);
        //@ close_points_to(self);
        let new_cap = unsafe { Option_expect_usize__VeriFast_wrapper(opt_cap, "capacity overflow") };
        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        //@ let r1 = precreate_ref(self);
        //@ open_ref_VecDeque(r1, 1/2);
        let old_cap = self.capacity();
        //@ close_ref_VecDeque(r1);
        //@ end_lifetime(k1);
        //@ end_share_VecDeque(self);

        if new_cap > old_cap {
            //@ open ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, elems);
            //@ assert raw_vec::buf_mem(alloc_id.lft, ptr0, cap0, ?slots0);
            //@ open VecDeque_(t, ?self_m, alloc_id, ptr0, cap0, head0, dlen);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            // we don't need to reserve_exact(), as the size doesn't have
            // to be a power of 2.
            self.buf.reserve(self.len, additional);
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            //@ assert *self |-> ?self_r;
            //@ raw_vec::RawVec_inv2();
            //@ assert raw_vec::RawVec(t, self_r.buf, alloc_id, ?ptr1, ?cap1);
            //@ close VecDeque_(t, self_r, alloc_id, ptr1, cap1, head0, dlen);
            //@ VecDeque_inv2();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
            //@ let qa = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
            //@ close exists(elems);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
            //@ lifetime_token_trade_back(qa, alloc_id.lft);
            //@ assert VecDeque_(t, _, alloc_id, ptr1, cap1, ?head1, dlen);
            //@ close ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
        }
    }

    /// Tries to reserve the minimum capacity for at least `additional` more elements to
    /// be inserted in the given deque. After calling `try_reserve_exact`,
    /// capacity will be greater than or equal to `self.len() + additional` if
    /// it returns `Ok(())`. Does nothing if the capacity is already sufficient.
    ///
    /// Note that the allocator may give the collection more space than it
    /// requests. Therefore, capacity can not be relied upon to be precisely
    /// minimal. Prefer [`try_reserve`] if future insertions are expected.
    ///
    /// [`try_reserve`]: VecDeque::try_reserve
    ///
    /// # Errors
    ///
    /// If the capacity overflows `usize`, or the allocator reports a failure, then an error
    /// is returned.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::TryReserveError;
    /// use std::collections::VecDeque;
    ///
    /// fn process_data(data: &[u32]) -> Result<VecDeque<u32>, TryReserveError> {
    ///     let mut output = VecDeque::new();
    ///
    ///     // Pre-reserve the memory, exiting if we can't
    ///     output.try_reserve_exact(data.len())?;
    ///
    ///     // Now we know this can't OOM(Out-Of-Memory) in the middle of our complex work
    ///     output.extend(data.iter().map(|&val| {
    ///         val * 2 + 5 // very complicated
    ///     }));
    ///
    ///     Ok(output)
    /// }
    /// # process_data(&[1, 2, 3]).expect("reserving capacity for 12 bytes should never fail");
    /// ```
    #[stable(feature = "try_reserve", since = "1.57.0")]
    pub fn try_reserve_exact(&mut self, additional: usize) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr0, ?cap0, ?head0, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ?ptr1, ?cap1, ?head1, dlen) &*&
        ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems) &*&
        match result {
            Result::Ok(u) => dlen + additional <= usize::MAX && dlen + additional <= cap1,
            Result::Err(e) => <collections::TryReserveError>.own(t, e)
        };
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        let result = call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        match result {
            Result::Ok(u) => {
                tuple_0_eq(u);
                close_tuple_0_own(_t);
            }
            Result::Err(e) => {
            }
        }
        close <std::result::Result<(), collections::TryReserveError>>.own(_t, result);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ open_points_to(self);
        let checked_res = self.len.checked_add(additional).ok_or(TryReserveErrorKind::CapacityOverflow);
        //@ close_points_to(self);
        /*@
        match checked_res {
            Result::Ok(v) => {}
            Result::Err(ek) => {
                close <collections::TryReserveErrorKind>.own(t, ek);
            }
        }
        @*/
        let new_cap = checked_res?;
        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        //@ let r1 = precreate_ref(self);
        //@ open_ref_VecDeque(r1, 1/2);
        let old_cap = self.capacity();
        //@ close_ref_VecDeque(r1);
        //@ end_lifetime(k1);
        //@ end_share_VecDeque(self);

        if new_cap > old_cap {
            //@ open ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, elems);
            //@ assert raw_vec::buf_mem(alloc_id.lft, ptr0, cap0, ?slots0);
            //@ open VecDeque_(t, ?self_m, alloc_id, ptr0, cap0, head0, dlen);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            let tr = self.buf.try_reserve_exact(self.len, additional);
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            //@ assert *self |-> ?self_r;
            /*@
            match tr {
                Result::Ok(u) => {
                    raw_vec::RawVec_inv2();
                    assert raw_vec::RawVec(t, self_r.buf, alloc_id, ?ptr1, ?cap1);
                    close VecDeque_(t, self_r, alloc_id, ptr1, cap1, head0, dlen);
                }
                Result::Err(e) => {
                    close VecDeque_(t, self_r, alloc_id, ptr0, cap0, head0, dlen);
                    close ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, elems);
                }
            }
            @*/
            tr?;
            //@ VecDeque_inv2();
            //@ assert VecDeque_(t, self_r, alloc_id, ?ptr1, ?cap1, head0, dlen);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
            //@ let qa = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
            //@ close exists(elems);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
            //@ lifetime_token_trade_back(qa, alloc_id.lft);
            //@ assert VecDeque_(t, _, alloc_id, ptr1, cap1, ?head1, dlen);
            //@ close ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
        }
        Ok(())
    }

    /// Tries to reserve capacity for at least `additional` more elements to be inserted
    /// in the given deque. The collection may reserve more space to speculatively avoid
    /// frequent reallocations. After calling `try_reserve`, capacity will be
    /// greater than or equal to `self.len() + additional` if it returns
    /// `Ok(())`. Does nothing if capacity is already sufficient. This method
    /// preserves the contents even if an error occurs.
    ///
    /// # Errors
    ///
    /// If the capacity overflows `usize`, or the allocator reports a failure, then an error
    /// is returned.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::TryReserveError;
    /// use std::collections::VecDeque;
    ///
    /// fn process_data(data: &[u32]) -> Result<VecDeque<u32>, TryReserveError> {
    ///     let mut output = VecDeque::new();
    ///
    ///     // Pre-reserve the memory, exiting if we can't
    ///     output.try_reserve(data.len())?;
    ///
    ///     // Now we know this can't OOM in the middle of our complex work
    ///     output.extend(data.iter().map(|&val| {
    ///         val * 2 + 5 // very complicated
    ///     }));
    ///
    ///     Ok(output)
    /// }
    /// # process_data(&[1, 2, 3]).expect("reserving capacity for 12 bytes should never fail");
    /// ```
    #[stable(feature = "try_reserve", since = "1.57.0")]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), TryReserveError>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr0, ?cap0, ?head0, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ?ptr1, ?cap1, ?head1, dlen) &*&
        ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems) &*&
        match result {
            Result::Ok(u) => dlen + additional <= usize::MAX && dlen + additional <= cap1,
            Result::Err(e) => <collections::TryReserveError>.own(t, e)
        };
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        let result = call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        match result {
            Result::Ok(u) => {
                tuple_0_eq(u);
                close_tuple_0_own(_t);
            }
            Result::Err(e) => {
            }
        }
        close <std::result::Result<(), collections::TryReserveError>>.own(_t, result);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ open_points_to(self);
        let checked_res = self.len.checked_add(additional).ok_or(TryReserveErrorKind::CapacityOverflow);
        //@ close_points_to(self);
        /*@
        match checked_res {
            Result::Ok(v) => {}
            Result::Err(ek) => {
                close <collections::TryReserveErrorKind>.own(t, ek);
            }
        }
        @*/
        let new_cap = checked_res?;
        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        //@ let r1 = precreate_ref(self);
        //@ open_ref_VecDeque(r1, 1/2);
        let old_cap = self.capacity();
        //@ close_ref_VecDeque(r1);
        //@ end_lifetime(k1);
        //@ end_share_VecDeque(self);

        if new_cap > old_cap {
            //@ open ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, elems);
            //@ assert raw_vec::buf_mem(alloc_id.lft, ptr0, cap0, ?slots0);
            //@ open VecDeque_(t, ?self_m, alloc_id, ptr0, cap0, head0, dlen);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            let tr = self.buf.try_reserve(self.len, additional);
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            //@ assert *self |-> ?self_r;
            /*@
            match tr {
                Result::Ok(u) => {
                    raw_vec::RawVec_inv2();
                    assert raw_vec::RawVec(t, self_r.buf, alloc_id, ?ptr1, ?cap1);
                    close VecDeque_(t, self_r, alloc_id, ptr1, cap1, head0, dlen);
                }
                Result::Err(e) => {
                    close VecDeque_(t, self_r, alloc_id, ptr0, cap0, head0, dlen);
                    close ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, elems);
                }
            }
            @*/
            tr?;
            //@ VecDeque_inv2();
            //@ assert VecDeque_(t, self_r, alloc_id, ?ptr1, ?cap1, head0, dlen);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
            //@ let qa = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
            //@ close exists(elems);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
            //@ lifetime_token_trade_back(qa, alloc_id.lft);
            //@ assert VecDeque_(t, _, alloc_id, ptr1, cap1, ?head1, dlen);
            //@ close ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
        }
        Ok(())
    }

    /// Shrinks the capacity of the deque as much as possible.
    ///
    /// It will drop down as close as possible to the length but the allocator may still inform the
    /// deque that there is space for a few more elements.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::with_capacity(15);
    /// buf.extend(0..4);
    /// assert_eq!(buf.capacity(), 15);
    /// buf.shrink_to_fit();
    /// assert!(buf.capacity() >= 4);
    /// ```
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn shrink_to_fit(&mut self) {
        self.shrink_to(0);
    }

    /// Shrinks the capacity of the deque with a lower bound.
    ///
    /// The capacity will remain at least as large as both the length
    /// and the supplied value.
    ///
    /// If the current capacity is less than the lower limit, this is a no-op.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::with_capacity(15);
    /// buf.extend(0..4);
    /// assert_eq!(buf.capacity(), 15);
    /// buf.shrink_to(6);
    /// assert!(buf.capacity() >= 6);
    /// buf.shrink_to(0);
    /// assert!(buf.capacity() >= 4);
    /// ```
    #[stable(feature = "shrink_to", since = "1.56.0")]
    pub fn shrink_to(&mut self, min_capacity: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr0, ?cap0, ?head0, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ?ptr1, ?cap1, ?head1, dlen) &*&
        ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ open_points_to(self);
        let target_cap = min_capacity.max(self.len);
        //@ close_points_to(self);

        //@ let k0 = begin_lifetime();
        //@ share_VecDeque(k0, self);
        //@ open VecDeque_share_(k0, t, self, alloc_id, ptr0, cap0, head0, dlen);
        //@ open_frac_borrow(k0, VecDeque_frac_borrow_content(self, head0, dlen), 1/2);
        //@ open [?fh0]VecDeque_frac_borrow_content::<T, A>(self, head0, dlen)();

        // never shrink ZSTs
        if T::IS_ZST || {
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r0, 1/4);
            let cur_cap = self.capacity();
            //@ close_ref_VecDeque(r0);
            cur_cap <= target_cap
        } {
            //@ close [fh0]VecDeque_frac_borrow_content::<T, A>(self, head0, dlen)();
            //@ close_frac_borrow(fh0, VecDeque_frac_borrow_content(self, head0, dlen));
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            return;
        }

        // There are three cases of interest:
        //   All elements are out of desired bounds
        //   Elements are contiguous, and tail is out of desired bounds
        //   Elements are discontiguous
        //
        // At all other times, element positions are unaffected.

        // `head` and `len` are at most `isize::MAX` and `target_cap < self.capacity()`, so nothing can
        // overflow.
        let tail_outside = {
            let start_tc = target_cap + 1;
            //@ let r1 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r1, 1/4);
            let end_cap = self.capacity();
            //@ close_ref_VecDeque(r1);
            //@ let r1b = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r1b, 1/4);
            let res_to = unsafe { shrink_tail_outside__VeriFast_wrapper(start_tc, end_cap, self) };
            //@ close_ref_VecDeque(r1b);
            res_to
        };
        // Used in the drop guard below.
        let old_head = self.head;

        //@ open ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, elems);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr0, cap0, ?slots0);
        //@ raw_vec::buf_mem_inv();
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let qa = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        if self.len == 0 {
            //@ close [fh0]VecDeque_frac_borrow_content::<T, A>(self, head0, dlen)();
            //@ close_frac_borrow(fh0, VecDeque_frac_borrow_content(self, head0, dlen));
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            //@ open_points_to(self);
            self.head = WrappedIndex::zero();
            //@ let self_z = *self;
            //@ close_points_to(self);
            //@ open VecDeque_(t, ?self_mz, alloc_id, ptr0, cap0, head0, dlen);
            //@ close VecDeque_(t, self_z, alloc_id, ptr0, cap0, 0, dlen);
            /*@ {
            match elems {
                nil => {}
                cons(e0, es0) => {
                    assert false;
                }
            }
            assert ring_slots_valid(take(target_cap, slots0), target_cap, 0, dlen, elems) == true;
            } @*/
        } else if self.head.as_index() >= target_cap && tail_outside {
            // Head and tail are both out of bounds, so copy all of them to the front.
            //
            //  H := head
            //  L := last element
            //                    H           L
            //   [. . . . . . . . o o o o o o o . ]
            //    H           L
            //   [o o o o o o o . ]
            //
            // SAFETY: `self.head >= target_cap >= self.len`, therefore these accesses
            // do not overlap.
            //@ map_some_all_some(elems);
            unsafe {
                self.copy_nonoverlapping(self.head, WrappedIndex::zero(), self.len);
            }
            //@ close [fh0]VecDeque_frac_borrow_content::<T, A>(self, head0, dlen)();
            //@ close_frac_borrow(fh0, VecDeque_frac_borrow_content(self, head0, dlen));
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            //@ open_points_to(self);
            self.head = WrappedIndex::zero();
            //@ let self_2 = *self;
            //@ close_points_to(self);
            /*@ {
            open VecDeque_(t, ?self_m2, alloc_id, ptr0, cap0, head0, dlen);
            close VecDeque_(t, self_2, alloc_id, ptr0, cap0, 0, dlen);
            assert raw_vec::buf_mem(alloc_id.lft, ptr0, cap0, ?slots1);
            shrink_to_arm2_ring_valid(slots0, slots1, cap0, target_cap, head0, dlen, elems);
            } @*/
        } else if {
            //@ let r_head_3 = precreate_ref(&(*self).head);
            //@ init_ref_readonly(r_head_3, 1/2);
            let head_ref_3 = &self.head;
            //@ let kh_3 = begin_lifetime();
            //@ close ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head_3)();
            //@ borrow(kh_3, ref_initialized_(r_head_3));
            //@ full_borrow_into_frac(kh_3, ref_initialized_(r_head_3));
            //@ let r_tc_3 = precreate_ref(&target_cap);
            //@ init_ref_readonly(r_tc_3, 1/2);
            let cmp_res = unsafe {
                WrappedIndex_lt_usize__VeriFast_wrapper(
                    head_ref_3,
                    &*(&target_cap as *const usize),
                )
            };
            //@ end_ref_readonly(r_tc_3);
            //@ end_lifetime(kh_3);
            //@ borrow_end(kh_3, ref_initialized_(r_head_3));
            //@ open ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head_3)();
            //@ end_ref_readonly(r_head_3);
            cmp_res
        } && tail_outside {
            // Head is in bounds, tail is out of bounds.
            // Copy the overflowing part to the beginning of the
            // buffer. This won't overlap because `target_cap >= self.len`.
            //
            //  H := head
            //  L := last element
            //          H           L
            //   [. . . o o o o o o o . . . . . . ]
            //      L   H
            //   [o o . o o o o o ]
            let len = unsafe { WrappedIndex_add_usize__VeriFast_wrapper(self.head, self.len) } - target_cap;
            //@ take_drop_append_split(slots0, head0, target_cap - head0, len);
            //@ map_some_all_some(elems);
            //@ all_some_append_inv(take(target_cap - head0, drop(head0, slots0)), take(len, drop(target_cap, slots0)));
            // SAFETY: head is < target_cap, so the index is wrapped
            unsafe {
                self.copy_nonoverlapping(
                    WrappedIndex::from_arbitrary_number(target_cap),
                    WrappedIndex::zero(),
                    len,
                );
            }
            //@ close [fh0]VecDeque_frac_borrow_content::<T, A>(self, head0, dlen)();
            //@ close_frac_borrow(fh0, VecDeque_frac_borrow_content(self, head0, dlen));
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            /*@ {
            assert raw_vec::buf_mem(alloc_id.lft, ptr0, cap0, ?slots1);
            shrink_to_arm3_ring_valid(slots0, slots1, cap0, target_cap, head0, dlen, elems);
            } @*/
        } else if !{
            //@ let r4 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r4, 1/4);
            let is_c = self.is_contiguous();
            //@ close_ref_VecDeque(r4);
            is_c
        } {
            // The head slice is at least partially out of bounds, tail is in bounds.
            // Copy the head backwards so it lines up with the target capacity.
            // This won't overlap because `target_cap >= self.len`.
            //
            //  H := head
            //  L := last element
            //            L                   H
            //   [o o o o o . . . . . . . . . o o ]
            //            L   H
            //   [o o o o o . o o ]
            let head_len = {
                //@ let r5 = precreate_ref(self);
                //@ open_ref_VecDeque_at(k0, r5, 1/4);
                let c5 = self.capacity();
                //@ close_ref_VecDeque(r5);
                c5
            } - self.head.as_index();

            // head_len is at least one, so new_head will be < target_cap
            let new_head = WrappedIndex::from_arbitrary_number(target_cap - head_len);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                // can't use `copy_nonoverlapping()` here because the new and old
                // regions for the head might overlap.
                self.copy(self.head, new_head, head_len);
            }
            //@ close [fh0]VecDeque_frac_borrow_content::<T, A>(self, head0, dlen)();
            //@ close_frac_borrow(fh0, VecDeque_frac_borrow_content(self, head0, dlen));
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            //@ open_points_to(self);
            self.head = new_head;
            //@ let self_5 = *self;
            //@ close_points_to(self);
            /*@ {
            open VecDeque_(t, ?self_m5, alloc_id, ptr0, cap0, head0, dlen);
            close VecDeque_(t, self_5, alloc_id, ptr0, cap0, new_head.0, dlen);
            assert raw_vec::buf_mem(alloc_id.lft, ptr0, cap0, ?slots1);
            shrink_to_arm4_ring_valid(slots0, slots1, cap0, target_cap, head0, dlen, elems);
            } @*/
        } else {
            //@ close [fh0]VecDeque_frac_borrow_content::<T, A>(self, head0, dlen)();
            //@ close_frac_borrow(fh0, VecDeque_frac_borrow_content(self, head0, dlen));
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            /*@ {
            shrink_to_arm5_ring_valid(slots0, cap0, target_cap, head0, dlen, elems);
            } @*/
        }
        //@ lifetime_token_trade_back(qa, alloc_id.lft);
        //@ assert VecDeque_(t, ?self_pre, alloc_id, ptr0, cap0, ?head1, dlen);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr0, cap0, ?slots_pre);

        struct Guard<'a, T, A: Allocator> {
            deque: &'a mut VecDeque<T, A>,
            old_head: WrappedIndex,
            target_cap: usize,
        }

        impl<T, A: Allocator> Drop for Guard<'_, T, A> {
            #[cold]
            fn drop(&mut self) {
                // SAFETY: This is only called if `buf.shrink_to_fit` unwinds,
                // which is the only time it's safe to call `abort_shrink`.
                unsafe { self.deque.abort_shrink(self.old_head, self.target_cap) }
            }
        }

        //@ open VecDeque_(t, self_pre, alloc_id, ptr0, cap0, head1, dlen);
        let guard = Guard { deque: self, old_head, target_cap };

        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf);
        guard.deque.buf.shrink_to_fit(target_cap);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ assert *self |-> ?self_post;
        //@ raw_vec::RawVec_inv2();
        //@ assert raw_vec::RawVec(t, self_post.buf, alloc_id, ?ptr1, ?cap1);
        //@ close VecDeque_(t, self_post, alloc_id, ptr1, cap1, head1, dlen);
        //@ close ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);

        // Don't drop the guard if we didn't unwind.
        unsafe { mem_forget__VeriFast_wrapper(guard); }

        if cfg!(debug_assertions) { //~allow_dead_code
            //@ let k6 = begin_lifetime();
            //@ share_VecDeque(k6, self);
            //@ open VecDeque_share_(k6, t, self, alloc_id, ptr1, cap1, head1, dlen);
            //@ open_frac_borrow(k6, VecDeque_frac_borrow_content(self, head1, dlen), 1/2);
            //@ open [?fh6]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen)();
            let lt_ok = {
                //@ let r_head_6 = precreate_ref(&(*self).head);
                //@ init_ref_readonly(r_head_6, 1/2);
                let head_ref_6 = &self.head;
                //@ let kh_6 = begin_lifetime();
                //@ close ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head_6)();
                //@ borrow(kh_6, ref_initialized_(r_head_6));
                //@ full_borrow_into_frac(kh_6, ref_initialized_(r_head_6));
                //@ let r6a = precreate_ref(self);
                //@ open_ref_VecDeque_at(k6, r6a, 1/4);
                let cap_val_6 = self.capacity();
                //@ close_ref_VecDeque(r6a);
                //@ let r_cap_6 = precreate_ref(&cap_val_6);
                //@ init_ref_readonly(r_cap_6, 1/2);
                let cmp_res = unsafe {
                    WrappedIndex_lt_usize__VeriFast_wrapper(
                        head_ref_6,
                        &*(&cap_val_6 as *const usize),
                    )
                };
                //@ end_ref_readonly(r_cap_6);
                //@ end_lifetime(kh_6);
                //@ borrow_end(kh_6, ref_initialized_(r_head_6));
                //@ open ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head_6)();
                //@ end_ref_readonly(r_head_6);
                cmp_res
            };
            //@ close [fh6]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen)();
            //@ close_frac_borrow(fh6, VecDeque_frac_borrow_content(self, head1, dlen));
            if !lt_ok {
                //@ let r6b = precreate_ref(self);
                //@ open_ref_VecDeque_at(k6, r6b, 1/2);
                let cap_c6 = self.capacity();
                //@ close_ref_VecDeque(r6b);
                if !(cap_c6 == 0) {
                    core::panicking::panic("assertion failed: self.head < self.capacity() || self.capacity() == 0"); //~allow_dead_code
                }
            }
            //@ end_lifetime(k6);
            //@ end_share_VecDeque(self);
        }
        if cfg!(debug_assertions) { //~allow_dead_code
            //@ let k7 = begin_lifetime();
            //@ share_VecDeque(k7, self);
            //@ open VecDeque_share_(k7, t, self, alloc_id, ptr1, cap1, head1, dlen);
            //@ open_frac_borrow(k7, VecDeque_frac_borrow_content(self, head1, dlen), 1/2);
            //@ open [?fh7]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen)();
            let len_c7 = self.len;
            //@ let r7 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k7, r7, 1/4);
            let cap_c7 = self.capacity();
            //@ close_ref_VecDeque(r7);
            //@ close [fh7]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen)();
            //@ close_frac_borrow(fh7, VecDeque_frac_borrow_content(self, head1, dlen));
            //@ end_lifetime(k7);
            //@ end_share_VecDeque(self);
            if !(len_c7 <= cap_c7) {
                core::panicking::panic("assertion failed: self.len <= self.capacity()"); //~allow_dead_code
            }
        }
    }

    /// Reverts the deque back into a consistent state in case `shrink_to` failed.
    /// This is necessary to prevent UB if the backing allocator returns an error
    /// from `shrink` and `handle_alloc_error` subsequently unwinds (see #123369).
    ///
    /// `old_head` refers to the head index before `shrink_to` was called. `target_cap`
    /// is the capacity that it was trying to shrink to.
    unsafe fn abort_shrink(&mut self, old_head: WrappedIndex, target_cap: usize)
    /*@
    req *self |-> ?self0 &*&
        VecDeque_(?t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
        [?qa]lifetime_token(alloc_id.lft) &*&
        0 <= target_cap &*& target_cap <= cap &*& dlen <= target_cap &*&
        (if target_cap == 0 { head == 0 } else { head < target_cap }) &*&
        0 <= old_head.0 &*& (if cap == 0 { old_head.0 == 0 } else { old_head.0 < cap }) &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0) &*&
        exists(?elems) &*&
        ring_slots_valid(take(target_cap, slots0), target_cap, head, dlen, elems) == true &*&
        (head <= target_cap - dlen ||
         old_head.0 + (target_cap - head) == cap ||
         (old_head.0 == head && head + dlen <= cap &&
          take(dlen - (target_cap - head), drop(target_cap, slots0)) == map(some, drop(target_cap - head, elems))));
    @*/
    /*@
    ens *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ptr, cap, ?new_head, dlen) &*&
        [qa]lifetime_token(alloc_id.lft) &*&
        raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1) &*&
        ring_slots_valid(slots1, cap, new_head, dlen, elems) == true;
    @*/
    {
        //@ VecDeque_inv2();
        //@ raw_vec::buf_mem_inv();
        // Moral equivalent of self.head + self.len <= target_cap. Won't overflow
        // because `self.len <= target_cap`.
        //@ open_points_to(self);
        let cond_c = {
            //@ let r_head_c = precreate_ref(&(*self).head);
            //@ init_ref_readonly(r_head_c, 1/2);
            let head_ref_c = &self.head;
            //@ let kh_c = begin_lifetime();
            //@ close ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head_c)();
            //@ borrow(kh_c, ref_initialized_(r_head_c));
            //@ full_borrow_into_frac(kh_c, ref_initialized_(r_head_c));
            let rhs_c = target_cap - self.len;
            //@ let r_rhs_c = precreate_ref(&rhs_c);
            //@ init_ref_readonly(r_rhs_c, 1/2);
            let cmp_res = unsafe { WrappedIndex_le_usize__VeriFast_wrapper(head_ref_c, &*(&rhs_c as *const usize)) };
            //@ end_ref_readonly(r_rhs_c);
            //@ end_lifetime(kh_c);
            //@ borrow_end(kh_c, ref_initialized_(r_head_c));
            //@ open ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head_c)();
            //@ end_ref_readonly(r_head_c);
            cmp_res
        };
        //@ close_points_to(self);
        if cond_c {
            // The deque's buffer is contiguous, so no need to copy anything around.
            /*@ {
            take_drop_commute(slots0, head, dlen);
            take_take_min(slots0, head + dlen, target_cap);
            take_drop_commute(take(target_cap, slots0), head, dlen);
            } @*/
            return;
        }

        // `shrink_to` already copied the head to fit into the new capacity, so this won't overflow.
        //@ open_points_to(self);
        let head_len = target_cap - self.head.as_index();
        // `self.head > target_cap - self.len` => `self.len > target_cap - self.head =: head_len` so this must be positive.
        let tail_len = self.len - head_len;
        //@ close_points_to(self);

        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        //@ let r1 = precreate_ref(self);
        //@ open_ref_VecDeque(r1, 1/2);
        let cap_now = self.capacity();
        //@ close_ref_VecDeque(r1);
        if tail_len <= cmp_min_usize__VeriFast_wrapper(head_len, cap_now - target_cap) {
            // There's enough spare capacity to copy the tail to the back (because `tail_len < self.capacity() - target_cap`),
            // and copying the tail should be cheaper than copying the head (because `tail_len <= head_len`).
            /*@ {
            take_take_min(slots0, tail_len, target_cap);
            map_some_all_some(drop(head_len, elems));
            } @*/
            // SAFETY: The old tail and the new tail can't overlap because the head slice lies
            // between them. The head slice ends at `target_cap`, so that's where we copy to.
            unsafe {
                self.copy_nonoverlapping(
                    WrappedIndex::zero(),
                    WrappedIndex::from_arbitrary_number(target_cap),
                    tail_len,
                );
            }
            /*@ {
            end_lifetime(k1);
            end_share_VecDeque(self);
            assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
            open copy_result_p(slots0, 0, target_cap, tail_len, slots1);
            copy_result_preserve_before(slots0, 0, target_cap, tail_len, slots1, head, head_len);
            take_drop_commute(slots0, head, head_len);
            take_take_min(slots0, head + head_len, target_cap);
            take_drop_commute(take(target_cap, slots0), head, head_len);
            take_drop_append_split(slots1, head, head_len, tail_len);
            map_append_eq(some, take(head_len, elems), drop(head_len, elems));
            append_take_drop_eq(elems, head_len);
            } @*/
        } else {
            // Either there's not enough spare capacity to make the deque contiguous, or the head is shorter than the tail
            // (and therefore hopefully cheaper to copy).
            //@ open VecDeque_share_(k1, t, self, alloc_id, ptr, cap, head, dlen);
            //@ open_frac_borrow(k1, VecDeque_frac_borrow_content(self, head, dlen), 1/2);
            //@ open [?fh]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
            // ignore-tidy-undocumented-unsafe
            unsafe {
                // The old and the new head slice can overlap, so we can't use `copy_nonoverlapping` here.
                self.copy(self.head, old_head, head_len);
            }
            //@ close [fh]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
            //@ close_frac_borrow(fh, VecDeque_frac_borrow_content(self, head, dlen));
            //@ end_lifetime(k1);
            //@ end_share_VecDeque(self);
            //@ open_points_to(self);
            self.head = old_head;
            //@ let self1 = *self;
            //@ close_points_to(self);
            /*@ {
            open VecDeque_(t, ?self_m, alloc_id, ptr, cap, head, dlen);
            close VecDeque_(t, self1, alloc_id, ptr, cap, old_head.0, dlen);
            assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
            open copy_result_p(slots0, head, old_head.0, head_len, slots1);
            take_drop_commute(slots0, head, head_len);
            take_take_min(slots0, head + head_len, target_cap);
            take_drop_commute(take(target_cap, slots0), head, head_len);
            if old_head.0 + head_len == cap {
                copy_result_preserve_before(slots0, head, old_head.0, head_len, slots1, 0, tail_len);
                take_take_min(slots0, tail_len, target_cap);
            } else {
                copy_result_preserve_after(slots0, head, old_head.0, head_len, slots1, target_cap, tail_len);
                take_drop_append_split(slots1, head, head_len, tail_len);
                map_append_eq(some, take(head_len, elems), drop(head_len, elems));
                append_take_drop_eq(elems, head_len);
            }
            } @*/
        }
    }

    /// Shortens the deque, keeping the first `len` elements and dropping
    /// the rest.
    ///
    /// If `len` is greater or equal to the deque's current length, this has
    /// no effect.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(5);
    /// buf.push_back(10);
    /// buf.push_back(15);
    /// assert_eq!(buf, [5, 10, 15]);
    /// buf.truncate(1);
    /// assert_eq!(buf, [5]);
    /// ```
    #[doc(alias = "retain_front")]
    #[stable(feature = "deque_extras", since = "1.16.0")]
    pub fn truncate(&mut self, len: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self1);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, self0);
        //@ VecDeque_inv2();
        //@ assert VecDeque_(t, self0, ?aid, ?ptr, ?cap, ?head, ?dlen) &*& ring_buf(aid.lft, t, ptr, cap, head, dlen, ?elems);
        //@ open_points_to(self);
        let cur_len = self.len;
        //@ close_points_to(self);
        if len >= cur_len {
            //@ close collections::vec_deque::VecDeque_own::<T, A>(t, self0);
            return;
        }

        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), aid.lft);
        //@ let q_all = lifetime_token_trade(func_lft, 1/2, aid.lft);
        //@ let cid = create_ghost_cell::<bool>(false);
        //@ let b_len0 = if head <= cap - dlen { 0 } else { dlen - (cap - head) };
        //@ let k_s = begin_lifetime();
        {
            //@ let_lft 's = k_s;
            //@ close as_mut_slices_pre::<T, A>(true, false, 's, t, self, aid, ptr, cap, head, dlen);
            let (front, back) = self.as_mut_slices/*@::<T, A, 's>@*/();
            //@ open as_mut_slices_post::<T, A>(true, false, 's, t, self, aid, ptr, cap, head, dlen, front, back);
            //@ open ring_slices::<T>(aid.lft, ptr, cap, head, dlen, ?vf, ?vb);

            // SAFETY:
            // * Any slice passed to `drop_in_place` is valid; the second case has
            //   `len <= front.len()` and returning on `len >= self.len()` ensures
            //   `begin < back.len()` in the first case
            // * The head of the VecDeque is moved before calling `drop_in_place`,
            //   so no value is dropped twice if `drop_in_place` panics
            unsafe {
                if len > front.len() {
                    //@ leak ghost_cell::<bool>(cid, false);
                    let begin = len - front.len();
                    let drop_back = slice_get_unchecked_mut_from__VeriFast_wrapper(back, begin) as *mut _;
                    //@ open_points_to(self);
                    self.len = len;
                    //@ let self1 = *self;
                    //@ close_points_to(self);
                    //@ array_at_lft_split(ptr, begin);
                    //@ foreach_split(vb, own::<T>(t), begin);
                    //@ close_points_to_slice_at_lft(drop_back);
                    //@ open_points_to_at_lft(drop_back, q_all);
                    //@ close <[T]>.own(t, slice_of_elems(drop(begin, vb)));
                    ptr::drop_in_place(drop_back);
                    //@ close_points_to_at_lft_(drop_back);
                    //@ open_points_to_slice_at_lft_(drop_back);
                    //@ lifetime_token_trade_back(q_all, aid.lft);
                    /*@ {
                    if std::mem::size_of::<T>() == 0 {
                        zst_array_at_lft__consume::<T>(aid.lft, ptr + begin, b_len0 - begin);
                    } else {
                        array_at_lft__join(ptr + begin);
                    }
                    close ring_slices::<T>(aid.lft, ptr, cap, head, len, vf, take(begin, vb));
                    ring_slices_to_buf::<T>(aid.lft, t, ptr, cap, head, len);
                    open VecDeque_(t, _, aid, ptr, cap, head, dlen);
                    close VecDeque_(t, self1, aid, ptr, cap, head, len);
                    close collections::vec_deque::VecDeque_own::<T, A>(t, self1);
                    } @*/
                } else {
                    let drop_back = back as *mut _;
                    let drop_front = slice_get_unchecked_mut_from__VeriFast_wrapper(front, len) as *mut _;
                    //@ open_points_to(self);
                    self.len = len;
                    //@ let self1 = *self;
                    //@ close_points_to(self);

                    //@ if head <= cap - dlen { close array_at_lft::<T>(aid.lft, ptr, 0, nil); }
                    //@ close Dropper_slot::<T>(aid.lft, t, ptr, b_len0, q_all/2, cid)();
                    //@ borrow('s, Dropper_slot::<T>(aid.lft, t, ptr, b_len0, q_all/2, cid));
                    //@ array_at_lft_split(ptr + head, len);
                    //@ foreach_split(vf, own::<T>(t), len);
                    //@ ptr_add_assoc(ptr, head, len);
                    // Make sure the second half is dropped even when a destructor
                    // in the first one panics.
                    {
                        //@ close exists::<lifetime_t>(aid.lft);
                        //@ close exists::<real>(q_all/2);
                        drop_with_dropper__VeriFast_wrapper/*@::<T, 's>@*/(drop_front, &mut *drop_back);
                    }
                }
            }
        }
        //@ end_lifetime(k_s);
        /*@ {
        let flen = if head <= cap - dlen { dlen } else { cap - head };
        if !(len > flen) {
            borrow_end(k_s, Dropper_slot::<T>(aid.lft, t, ptr, b_len0, q_all/2, cid));
            Dropper_slot_finish::<T>(aid.lft, t, ptr, b_len0, q_all/2, cid);
            lifetime_token_trade_back(q_all, aid.lft);
            if std::mem::size_of::<T>() == 0 {
                zst_array_at_lft__consume::<T>(aid.lft, ptr, b_len0);
                zst_array_at_lft__consume::<T>(aid.lft, ptr + head + len, flen - len);
            } else if head <= cap - dlen {
                open array_at_lft_::<T>(aid.lft, ptr, 0, _);
                ptr_add_assoc(ptr, head + len, dlen - len);
                array_at_lft__join(ptr + head + len);
            } else {
                array_at_lft__join(ptr);
            }
            assert array_at_lft::<T>(aid.lft, ptr + head, len, ?vf_kept);
            close foreach(nil, own::<T>(t));
            close ring_slices::<T>(aid.lft, ptr, cap, head, len, vf_kept, nil);
            ring_slices_to_buf::<T>(aid.lft, t, ptr, cap, head, len);
            open VecDeque_(t, _, aid, ptr, cap, head, dlen);
            close VecDeque_(t, *self, aid, ptr, cap, head, len);
            close collections::vec_deque::VecDeque_own::<T, A>(t, *self);
        }
        } @*/
    }

    /// Shortens the deque, keeping the last `len` elements and dropping
    /// the rest.
    ///
    /// If `len` is greater or equal to the deque's current length, this has
    /// no effect.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_front(5);
    /// buf.push_front(10);
    /// buf.push_front(15);
    /// assert_eq!(buf, [15, 10, 5]);
    /// assert_eq!(buf.as_slices(), (&[15, 10, 5][..], &[][..]));
    /// buf.retain_back(1);
    /// assert_eq!(buf.as_slices(), (&[5][..], &[][..]));
    /// ```
    #[doc(alias = "truncate_front")]
    #[stable(feature = "vec_deque_truncate_front", since = "1.99.0")]
    pub fn retain_back(&mut self, len: usize) {
        if len >= self.len {
            // No action is taken
            return;
        }

        let (front, back) = self.as_mut_slices();

        // ignore-tidy-undocumented-unsafe
        unsafe {
            if len > back.len() {
                // The 'back' slice remains unchanged.
                // front.len() + back.len() == self.len, so 'end' is non-negative
                // and end < front.len()
                let end = front.len() - (len - back.len());
                let drop_front = front.get_unchecked_mut(..end) as *mut _;
                self.head = self.head.add(end);
                self.len = len;
                ptr::drop_in_place(drop_front);
            } else {
                let drop_front = front as *mut _;
                // 'end' is non-negative by the condition above
                let end = back.len() - len;
                let drop_back = back.get_unchecked_mut(..end) as *mut _;
                self.head = self.to_wrapped_index(self.len - len);
                self.len = len;

                // Make sure the second half is dropped even when a destructor
                // in the first one panics.
                let _back_dropper = Dropper(&mut *drop_back);
                ptr::drop_in_place(drop_front);
            }
        }
    }

    /// Shortens the deque to the elements within `range`, dropping the rest.
    ///
    /// # Panics
    ///
    /// Panics if the starting point is greater than the end point or if
    /// the end point is greater than the length of the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// # #![feature(vec_deque_retain_range)]
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<_> = (0..6).collect();
    /// buf.truncate_to_range(2..5);
    /// assert_eq!(buf, [2, 3, 4]);
    /// ```
    #[unstable(feature = "vec_deque_retain_range", issue = "156215")]
    pub fn truncate_to_range<R>(&mut self, range: R)
    where
        R: RangeBounds<usize>,
    {
        let Range { start, end } = slice::range(range, ..self.len);

        if start == 0 && end == self.len {
            return;
        } else if start == end {
            self.clear();
            return;
        } else if start == 0 {
            self.truncate(end);
            return;
        } else if end == self.len {
            self.retain_back(self.len - start);
            return;
        }

        // Both the dropped prefix [0..start) and the dropped suffix [end..self.len) are
        // non-empty.  Plan up to three physical slices to drop, then update head/len, then
        // drop.  Only one of the dropped prefix or dropped suffix can cross between slices.
        let (front, back) = self.as_mut_slices();
        let flen = front.len();
        let blen = back.len();
        let fptr = front.as_mut_ptr();
        let bptr = back.as_mut_ptr();

        // ignore-tidy-undocumented-unsafe
        unsafe {
            let (drop_a, drop_b, drop_c) = if end <= flen {
                // Kept range lies in `front`.  The dropped suffix is the rest of `front`
                // plus all of `back`.
                let pre = ptr::slice_from_raw_parts_mut(fptr, start);
                let mid = ptr::slice_from_raw_parts_mut(fptr.add(end), flen - end);
                (pre, mid, Some(back as *mut [T]))
            } else if start >= flen {
                // Kept range lies in `back`.  The dropped prefix is all of `front` plus the
                // start of `back`.
                let mid = ptr::slice_from_raw_parts_mut(bptr, start - flen);
                let suf = ptr::slice_from_raw_parts_mut(bptr.add(end - flen), blen - (end - flen));
                (front as *mut [T], mid, Some(suf))
            } else {
                // Kept range straddles the boundary.  The dropped prefix is in `front`, the
                // dropped suffix is in `back`.  Only two regions to drop.
                let pre = ptr::slice_from_raw_parts_mut(fptr, start);
                let suf = ptr::slice_from_raw_parts_mut(bptr.add(end - flen), blen - (end - flen));
                (pre, suf, None)
            };

            // Set these once only, then drop.  If we called truncate + retain_back, a panic in
            // a destructor could leave this truncation in a half completed state.
            self.head = self.to_wrapped_index(start);
            self.len = end - start;

            match drop_c {
                Some(c) => {
                    let _g_a = Dropper(&mut *drop_a);
                    let _g_b = Dropper(&mut *drop_b);
                    ptr::drop_in_place(c);
                }
                None => {
                    let _g_a = Dropper(&mut *drop_a);
                    ptr::drop_in_place(drop_b);
                }
            }
        }
    }

    /// Returns a reference to the underlying allocator.
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn allocator(&self) -> &A
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [_]raw_vec::RawVec_share_(k, t, &(*self).buf, alloc_id, ptr, cap) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& [_]std::alloc::Allocator_share(k, t, result, alloc_id) &*& [_]frac_borrow(k, ref_initialized_(result));
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        let result = call();
        std::alloc::close_Allocator_share(k, _t, result);
    }
    @*/
    {
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ let buf_ref = precreate_ref(&(*self).buf);
        //@ raw_vec::init_ref_RawVec_(buf_ref);
        //@ open_frac_borrow(k, ref_initialized_(buf_ref), q/2);
        //@ open [?f]ref_initialized_::<raw_vec::RawVec<T, A>>(buf_ref)();
        //@ close exists(false);
        let r = self.buf.allocator();
        //@ close [f]ref_initialized_::<raw_vec::RawVec<T, A>>(buf_ref)();
        //@ close_frac_borrow(f, ref_initialized_(buf_ref));
        r
    }

    /// Returns a front-to-back iterator.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(5);
    /// buf.push_back(3);
    /// buf.push_back(4);
    /// let b: &[_] = &[&5, &3, &4];
    /// let c: Vec<&i32> = buf.iter().collect();
    /// assert_eq!(&c[..], b);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[cfg_attr(not(test), rustc_diagnostic_item = "vecdeque_iter")]
    pub fn iter(&self) -> Iter<'_, T> {
        let (a, b) = self.as_slices();
        Iter::new(a.iter(), b.iter())
    }

    /// Returns a front-to-back iterator that returns mutable references.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(5);
    /// buf.push_back(3);
    /// buf.push_back(4);
    /// for num in buf.iter_mut() {
    ///     *num = *num - 2;
    /// }
    /// let b: &[_] = &[&mut 3, &mut 1, &mut 2];
    /// assert_eq!(&buf.iter_mut().collect::<Vec<&mut i32>>()[..], b);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn iter_mut(&mut self) -> IterMut<'_, T> {
        let (a, b) = self.as_mut_slices();
        IterMut::new(a.iter_mut(), b.iter_mut())
    }

    /// Returns a pair of slices which contain, in order, the contents of the
    /// deque.
    ///
    /// If [`make_contiguous`] was previously called, all elements of the
    /// deque will be in the first slice and the second slice will be empty.
    /// Otherwise, the exact split point depends on implementation details
    /// and is not guaranteed.
    ///
    /// [`make_contiguous`]: VecDeque::make_contiguous
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::new();
    ///
    /// deque.push_back(0);
    /// deque.push_back(1);
    /// deque.push_back(2);
    ///
    /// let expected = [0, 1, 2];
    /// let (front, back) = deque.as_slices();
    /// assert_eq!(&expected[..front.len()], front);
    /// assert_eq!(&expected[front.len()..], back);
    ///
    /// deque.push_front(10);
    /// deque.push_front(9);
    ///
    /// let expected = [9, 10, 0, 1, 2];
    /// let (front, back) = deque.as_slices();
    /// assert_eq!(&expected[..front.len()], front);
    /// assert_eq!(&expected[front.len()..], back);
    /// ```
    #[inline]
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn as_slices<'a>(&'a self) -> (&'a [T], &'a [T])
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('a) &*&
        as_slices_pre::<T, A>(?raw, ?tuple_own, 'a, t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        as_slices_post::<T>(raw, tuple_own, 'a, t, ptr, cap, head, len, result.0, result.1) &*&
        (if !raw && tuple_own { <(&'a [T], &'a [T])>.own(t, result) } else { true });
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>('a, _t, self);
        assert [_]VecDeque_share_('a, _t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len);
        close as_slices_pre::<T, A>(false, true, 'a, _t, self, alloc_id, ptr, cap, head, len);
        let r = call();
        open as_slices_post::<T>(false, true, 'a, _t, ptr, cap, head, len, r.0, r.1);
    }
    @*/
    {
        //@ open as_slices_pre::<T, A>(raw, tuple_own, 'a, t, self, alloc_id, ptr, cap, head, len);
        //@ VecDeque_share__inv();
        //@ open VecDeque_share_('a, t, self, alloc_id, ptr, cap, head, len);
        //@ open_frac_borrow('a, VecDeque_frac_borrow_content(self, head, len), qa/2);
        //@ open [?fl]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ let qh = qa/2;
        //@ let r0 = precreate_ref(self);
        //@ open_ref_VecDeque_at('a, r0, qh/2);
        let (a_range, b_range) = unsafe { slice_ranges_full__VeriFast_wrapper(&*(self as *const Self), self.len) };
        //@ close_ref_VecDeque(r0);
        //@ close [fl]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ close_frac_borrow(fl, VecDeque_frac_borrow_content(self, head, len));
        //@ open slice_ranges_post(cap, head, len, true, a_range.start, a_range.end, b_range.start, b_range.end, ?st, ?en);
        //@ assert len == 0 || wrap_add_val(head, 0, cap) == head;
        //@ ptr_within_limits_range(ptr, cap, a_range.start);
        //@ ptr_within_limits_range(ptr, cap, b_range.start);
        // SAFETY: `slice_ranges` always returns valid ranges into
        // the physical buffer.
        let res = unsafe {
            //@ close pair_mode(!raw && tuple_own);
            make_slice_pair__VeriFast_wrapper/*@::<T, 'a>@*/(
                {
                    //@ let r1 = precreate_ref(self);
                    //@ open_ref_VecDeque_at('a, r1, qa/2);
                    let a_ptr = (&*(self as *const Self)).buffer_range(a_range);
                    //@ close_ref_VecDeque(r1);
                    let a_s = &*a_ptr;
                    /*@ {
                    if !raw {
                        if len == 0 {
                            close array_share::<T>('a, t, ptr + 0, 0);
                            leak array_share::<T>('a, t, ptr + 0, 0);
                        }
                        assert [?df0]array_share::<T>('a, t, strip_pointer_metadata(a_s as pointer) as *T, a_s.len());
                        close [df0]slice_share::<T>()('a, t, a_s);
                    }
                    } @*/
                    a_s
                },
                {
                    //@ let r2 = precreate_ref(self);
                    //@ open_ref_VecDeque_at('a, r2, qa/2);
                    let b_ptr = (&*(self as *const Self)).buffer_range(b_range);
                    //@ close_ref_VecDeque(r2);
                    let b_s = &*b_ptr;
                    /*@ {
                    if !raw {
                        if len == 0 || head <= cap - len {
                            close array_share::<T>('a, t, ptr + 0, 0);
                            leak array_share::<T>('a, t, ptr + 0, 0);
                        }
                        assert [?df1]array_share::<T>('a, t, strip_pointer_metadata(b_s as pointer) as *T, b_s.len());
                        close [df1]slice_share::<T>()('a, t, b_s);
                    }
                    } @*/
                    b_s
                },
            )
        };
        //@ close as_slices_post::<T>(raw, tuple_own, 'a, t, ptr, cap, head, len, res.0, res.1);
        res
    }

    /// Returns a pair of slices which contain, in order, the contents of the
    /// deque.
    ///
    /// If [`make_contiguous`] was previously called, all elements of the
    /// deque will be in the first slice and the second slice will be empty.
    /// Otherwise, the exact split point depends on implementation details
    /// and is not guaranteed.
    ///
    /// [`make_contiguous`]: VecDeque::make_contiguous
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::new();
    ///
    /// deque.push_back(0);
    /// deque.push_back(1);
    ///
    /// deque.push_front(10);
    /// deque.push_front(9);
    ///
    /// // Since the split point is not guaranteed, we may need to update
    /// // either slice.
    /// let mut update_nth = |index: usize, val: u32| {
    ///     let (front, back) = deque.as_mut_slices();
    ///     if index > front.len() - 1 {
    ///         back[index - front.len()] = val;
    ///     } else {
    ///         front[index] = val;
    ///     }
    /// };
    ///
    /// update_nth(0, 42);
    /// update_nth(2, 24);
    ///
    /// let v: Vec<_> = deque.into();
    /// assert_eq!(v, [42, 10, 24, 1]);
    /// ```
    #[inline]
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn as_mut_slices<'a>(&'a mut self) -> (&'a mut [T], &'a mut [T])
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('a) &*&
        as_mut_slices_pre::<T, A>(?raw, ?tuple_own, 'a, t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len);
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        as_mut_slices_post::<T, A>(raw, tuple_own, 'a, t, self, alloc_id, ptr, cap, head, len, result.0, result.1) &*&
        (if !raw && tuple_own { <(&'a mut [T], &'a mut [T])>.own(t, result) } else { true });
    @*/
    /*@
    safety_proof {
        close as_mut_slices_pre::<T, A>(false, true, 'a, _t, self, default_value, default_value, 0, 0, 0);
        let r = call();
        open as_mut_slices_post::<T, A>(false, true, 'a, _t, self, _, _, _, _, _, r.0, r.1);
    }
    @*/
    {
        //@ open as_mut_slices_pre::<T, A>(raw, tuple_own, 'a, t, self, alloc_id, ptr, cap, head, len);
        //@ let klong = 'a;
        /*@ {
        if !raw {
            assume(lifetime_inclusion('a, lft_of_type::<A>()) == true); // Rust WF implied bound from &'a mut VecDeque<T, A> (cf. upstream VeriFast 26.10 vec/mod.rs:855)
            klong = open_full_borrow_strong('a, <VecDeque<T, A>>.full_borrow_content(t, self), qa/2);
            open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
            open_points_to(&(*self).buf);
            close_points_to(self);
            open collections::vec_deque::VecDeque_own::<T, A>(t, *self);
        }
        } @*/
        //@ VecDeque_inv2();
        //@ assert VecDeque_(t, _, ?aid, ?p0, ?c0, ?h0, ?dlen) &*& ring_buf(aid.lft, t, p0, c0, h0, dlen, ?elems0);
        //@ open ring_buf(aid.lft, t, p0, c0, h0, dlen, elems0);
        //@ raw_vec::buf_mem_inv();
        //@ close ring_buf(aid.lft, t, p0, c0, h0, dlen, elems0);
        //@ let k0 = begin_lifetime();
        //@ share_VecDeque(k0, self);
        //@ open VecDeque_share_(k0, t, self, aid, p0, c0, h0, dlen);
        //@ open_frac_borrow(k0, VecDeque_frac_borrow_content(self, h0, dlen), 1/4);
        //@ open [?fl]VecDeque_frac_borrow_content::<T, A>(self, h0, dlen)();
        //@ let r0 = precreate_ref(self);
        //@ open_ref_VecDeque_at(k0, r0, 1/4);
        let (a_range, b_range) = unsafe { slice_ranges_full__VeriFast_wrapper(self, self.len) };
        //@ close_ref_VecDeque(r0);
        //@ close [fl]VecDeque_frac_borrow_content::<T, A>(self, h0, dlen)();
        //@ close_frac_borrow(fl, VecDeque_frac_borrow_content(self, h0, dlen));
        //@ end_lifetime(k0);
        //@ end_share_VecDeque(self);
        //@ open slice_ranges_post(c0, h0, dlen, true, a_range.start, a_range.end, b_range.start, b_range.end, ?st, ?en);
        //@ assert dlen == 0 || wrap_add_val(h0, 0, c0) == h0;
        //@ ptr_within_limits_range(p0, c0, a_range.start);
        //@ ptr_within_limits_range(p0, c0, b_range.start);
        //@ let qa_open = qa/2;
        /*@ {
        if !raw {
            split_vec_deque_two_ranges('a, klong, t, self, aid, p0, c0, h0, dlen, st, en, a_range.start, a_range.end - a_range.start, b_range.start, b_range.end - b_range.start);
            lifetime_inclusion_trans('a, lft_of_type::<A>(), aid.lft);
            open_full_borrow(qa_open, 'a, VecDeque_header_fbc::<T, A>(t, self, aid, p0, c0, h0, dlen));
            open VecDeque_header_fbc::<T, A>(t, self, aid, p0, c0, h0, dlen)();
        } else {
            ring_buf_to_slices(aid.lft, t, p0, c0, h0, dlen);
            open ring_slices(aid.lft, p0, c0, h0, dlen, ?fr_s, ?bk_s);
            if dlen == 0 {
                match fr_s { nil => {} cons(h_, t_) => {} }
                match bk_s { nil => {} cons(h_, t_) => {} }
            }
        }
        } @*/
        //@ let k2 = begin_lifetime();
        //@ share_VecDeque(k2, self);
        // SAFETY: `slice_ranges` always returns valid ranges into
        // the physical buffer.
        let res = unsafe {
            make_mut_slice_pair__VeriFast_wrapper/*@::<T, 'a>@*/(
                &mut *{
                    //@ let r1 = precreate_ref(self);
                    //@ open_ref_VecDeque_at(k2, r1, 1/4);
                    let a_ptr = self.buffer_range(a_range);
                    //@ close_ref_VecDeque(r1);
                    //@ close exists::<*mut [T]>(a_ptr);
                    a_ptr
                },
                &mut *{
                    //@ let r2 = precreate_ref(self);
                    //@ open_ref_VecDeque_at(k2, r2, 1/4);
                    let b_ptr = self.buffer_range(b_range);
                    //@ close_ref_VecDeque(r2);
                    /*@ {
                    open exists::<*mut [T]>(?a_g);
                    if !raw {
                        close make_mut_slice_pair_pre::<T>(false, tuple_own, 'a, aid.lft, t, a_g, b_ptr, nil, nil);
                    } else {
                        ptr_add_nonnull(p0, a_range.start);
                        ptr_add_aligned(p0, a_range.start);
                        ptr_add_nonnull(p0, b_range.start);
                        ptr_add_aligned(p0, b_range.start);
                        if dlen == 0 {
                            close array_at_lft::<T>(aid.lft, p0, 0, nil);
                            close array_at_lft::<T>(aid.lft, p0, 0, nil);
                            close make_mut_slice_pair_pre::<T>(true, tuple_own, 'a, aid.lft, t, a_g, b_ptr, nil, nil);
                        } else if h0 <= c0 - dlen {
                            assert array_at_lft::<T>(aid.lft, p0 + h0, dlen, ?fr_v);
                            if std::mem::size_of::<T>() != 0 { mul_mono_l(h0, c0, std::mem::size_of::<T>()); }
                            close array_at_lft::<T>(aid.lft, p0, 0, nil);
                            close make_mut_slice_pair_pre::<T>(true, tuple_own, 'a, aid.lft, t, a_g, b_ptr, fr_v, nil);
                        } else {
                            assert array_at_lft::<T>(aid.lft, p0 + h0, c0 - h0, ?fr_v);
                            assert array_at_lft::<T>(aid.lft, p0, dlen - (c0 - h0), ?bk_v);
                            if std::mem::size_of::<T>() != 0 { mul_mono_l(h0, c0, std::mem::size_of::<T>()); }
                            close make_mut_slice_pair_pre::<T>(true, tuple_own, 'a, aid.lft, t, a_g, b_ptr, fr_v, bk_v);
                        }
                    }
                    } @*/
                    b_ptr
                },
            )
        };
        //@ open make_mut_slice_pair_post::<T>(raw, tuple_own, 'a, aid.lft, t, res.0, res.1, _, _);
        //@ end_lifetime(k2);
        //@ end_share_VecDeque(self);
        /*@ {
        if !raw {
            close VecDeque_header_fbc::<T, A>(t, self, aid, p0, c0, h0, dlen)();
            close_full_borrow(VecDeque_header_fbc::<T, A>(t, self, aid, p0, c0, h0, dlen));
            leak full_borrow('a, VecDeque_header_fbc::<T, A>(t, self, aid, p0, c0, h0, dlen));
            close as_mut_slices_post::<T, A>(false, tuple_own, 'a, t, self, alloc_id, ptr, cap, head, len, res.0, res.1);
        } else {
            if dlen == 0 {
                open array_at_lft::<T>(aid.lft, p0, 0, _);
                open array_at_lft::<T>(aid.lft, p0, 0, _);
                close ring_slices(aid.lft, p0, c0, h0, dlen, nil, nil);
            } else if h0 <= c0 - dlen {
                open array_at_lft::<T>(aid.lft, p0, 0, _);
                assert array_at_lft::<T>(aid.lft, p0 + h0, dlen, ?fr_v2);
                close ring_slices(aid.lft, p0, c0, h0, dlen, fr_v2, nil);
            } else {
                assert array_at_lft::<T>(aid.lft, p0 + h0, c0 - h0, ?fr_v2);
                assert array_at_lft::<T>(aid.lft, p0, dlen - (c0 - h0), ?bk_v2);
                close ring_slices(aid.lft, p0, c0, h0, dlen, fr_v2, bk_v2);
            }
            close as_mut_slices_post::<T, A>(true, tuple_own, 'a, t, self, aid, p0, c0, h0, dlen, res.0, res.1);
        }
        } @*/
        res
    }

    /// Returns the number of elements in the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::new();
    /// assert_eq!(deque.len(), 0);
    /// deque.push_back(1);
    /// assert_eq!(deque.len(), 1);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_deque_len", since = "1.101.0")]
    #[rustc_confusables("length", "size")]
    pub const fn len(&self) -> usize
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == len;
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), q/2);
        //@ open [?f]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        let r = self.len;
        //@ close [f]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ close_frac_borrow(f, VecDeque_frac_borrow_content(self, head, len));
        r
    }

    /// Returns `true` if the deque is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::new();
    /// assert!(deque.is_empty());
    /// deque.push_front(1);
    /// assert!(!deque.is_empty());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_deque_len", since = "1.101.0")]
    pub const fn is_empty(&self) -> bool
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == (len == 0);
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), q/2);
        //@ open [?f]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        let r = self.len == 0;
        //@ close [f]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ close_frac_borrow(f, VecDeque_frac_borrow_content(self, head, len));
        r
    }

    /// Given a range into the logical buffer of the deque, this function
    /// return two ranges into the physical buffer that correspond to
    /// the given range. The `len` parameter should usually just be `self.len`;
    /// the reason it's passed explicitly is that if the deque is wrapped in
    /// a `Drain`, then `self.len` is not actually the length of the deque.
    ///
    /// # Safety
    ///
    /// This function is always safe to call. For the resulting ranges to be valid
    /// ranges into the physical buffer, the caller must ensure that the result of
    /// calling `slice::range(range, ..len)` represents a valid range into the
    /// logical buffer, and that all elements in that range are initialized.
    fn slice_ranges<R>(&self, range: R, len: usize) -> (Range<usize>, Range<usize>)
    where
        R: RangeBounds<usize>,
    /*@
    req thread_token(?t) &*&
        [_]VecDeque_share_(?k, t, self, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*& [?q]lifetime_token(k) &*&
        <R>.own(t, range) &*& 0 <= len &*& pair_mode(?close_own);
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token(k) &*&
        (if len <= cap {
            slice_ranges_post(cap, head, len, false, result.0.start, result.0.end, result.1.start, result.1.end, ?st, ?en) &*&
            (if typeid(R) == typeid(std::ops::Range<usize>) {
                std::str::str_slice_index_range::<R>(range) == pair(st, en)
            } else { true })
        } else { true }) &*&
        (if close_own { <(std::ops::Range<usize>, std::ops::Range<usize>)>.own(t, result) } else { true });
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        assert [_]VecDeque_share_(k, _t, self, _, _, ?cap, _, _);
        close pair_mode(true);
        call();
        if len <= cap {
            open slice_ranges_post(_, _, _, _, _, _, _, _, _, _);
        }
    }
    @*/
    {
        //@ VecDeque_share__inv();
        let Range { start, end } = unsafe { slice_range__VeriFast_wrapper(range, len) };
        let rlen = end - start;

        if rlen == 0 {
            //@ if len <= cap { close slice_ranges_post(cap, head, len, false, 0, 0, 0, 0, start, end); }
            unsafe { make_range_pair__VeriFast_wrapper::<()>(0..0, 0..0) }
        } else {
            // `slice::range` guarantees that `start <= end <= len`.
            // because `len != 0`, we know that `start < end`, so `start < len`
            // and the indexing is valid.
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k, r0, q/2);
            let wrapped_start = unsafe { &*(self as *const Self) }.to_wrapped_index(start);
            //@ close_ref_VecDeque(r0);

            // this subtraction can never overflow because `wrapped_start` is
            // at most `self.capacity()` (and if `self.capacity != 0`, then `wrapped_start` is strictly less
            // than `self.capacity`).
            //@ let r1 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k, r1, q/2);
            let cap_val = unsafe { &*(self as *const Self) }.capacity();
            //@ close_ref_VecDeque(r1);
            let head_len = unsafe { usize_sub_maybe_wrap__VeriFast_wrapper(cap_val, wrapped_start.as_index()) };

            if head_len >= rlen {
                // we know that `len + wrapped_start <= self.capacity <= usize::MAX`, so this addition can't overflow
                let ws_idx = wrapped_start.as_index();
                let a_end = unsafe { WrappedIndex_add_usize__VeriFast_wrapper(wrapped_start, rlen) };
                //@ if len <= cap { close slice_ranges_post(cap, head, len, false, wrapped_start.0, a_end, 0, 0, start, end); }
                unsafe { make_range_pair__VeriFast_wrapper::<()>(ws_idx..a_end, 0..0) }
            } else {
                // can't overflow because of the if condition
                let tail_len = rlen - head_len;
                let ws_idx = wrapped_start.as_index();
                //@ let r2 = precreate_ref(self);
                //@ open_ref_VecDeque_at(k, r2, q/2);
                let cap_val2 = unsafe { &*(self as *const Self) }.capacity();
                //@ close_ref_VecDeque(r2);
                //@ if len <= cap { close slice_ranges_post(cap, head, len, false, wrapped_start.0, cap_val2, 0, tail_len, start, end); }
                unsafe { make_range_pair__VeriFast_wrapper::<()>(ws_idx..cap_val2, 0..tail_len) }
            }
        }
    }

    /// Creates an iterator that covers the specified range in the deque.
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and past the length of the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<_> = [1, 2, 3].into();
    /// let range = deque.range(2..).copied().collect::<VecDeque<_>>();
    /// assert_eq!(range, [3]);
    ///
    /// // A full range covers all contents
    /// let all = deque.range(..);
    /// assert_eq!(all.len(), 3);
    /// ```
    #[inline]
    #[stable(feature = "deque_range", since = "1.51.0")]
    pub fn range<'a, R>(&'a self, range: R) -> Iter<'a, T>
    where
        R: RangeBounds<usize>,
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('a) &*&
        [_](<collections::vec_deque::VecDeque<T, A>>.share('a, t, self)) &*&
        <R>.own(t, range);
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        <collections::vec_deque::iter::Iter<'a, T>>.own(t, result);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ open collections::vec_deque::VecDeque_share::<T, A>('a, t, self);
        //@ assert [_]VecDeque_share_('a, t, self, ?alloc_id, ?ptr, ?cap, ?head, ?dlen);
        //@ VecDeque_share__inv();
        //@ open VecDeque_share_('a, t, self, alloc_id, ptr, cap, head, dlen);
        //@ open_frac_borrow('a, VecDeque_frac_borrow_content(self, head, dlen), qa/2);
        //@ open [?fl]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
        //@ let qh = qa/2;
        //@ let r0 = precreate_ref(self);
        //@ open_ref_VecDeque_at('a, r0, qh/2);
        //@ close pair_mode(false);
        let (a_range, b_range) = unsafe { &*(self as *const Self) }.slice_ranges(range, self.len);
        //@ close_ref_VecDeque(r0);
        //@ close [fl]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
        //@ close_frac_borrow(fl, VecDeque_frac_borrow_content(self, head, dlen));
        //@ open slice_ranges_post(cap, head, dlen, _, a_range.start, a_range.end, b_range.start, b_range.end, ?st, ?en);
        //@ ptr_within_limits_range(ptr, cap, a_range.start);
        //@ ptr_within_limits_range(ptr, cap, b_range.start);
        // SAFETY: The ranges returned by `slice_ranges`
        // are valid ranges into the physical buffer, so
        // it's ok to pass them to `buffer_range` and
        // dereference the result.
        let (a, b) = unsafe {
            (
                {
                    //@ let r1 = precreate_ref(self);
                    //@ open_ref_VecDeque_at('a, r1, qa/2);
                    let a_ptr = (&*(self as *const Self)).buffer_range(a_range);
                    //@ close_ref_VecDeque(r1);
                    &*a_ptr
                },
                {
                    //@ let r2 = precreate_ref(self);
                    //@ open_ref_VecDeque_at('a, r2, qa/2);
                    let b_ptr = (&*(self as *const Self)).buffer_range(b_range);
                    //@ close_ref_VecDeque(r2);
                    &*b_ptr
                },
            )
        };
        /*@ {
        if st == en {
            close array_share::<T>('a, t, ptr + 0, 0);
            leak array_share::<T>('a, t, ptr + 0, 0);
            close array_share::<T>('a, t, ptr + 0, 0);
            leak array_share::<T>('a, t, ptr + 0, 0);
        } else if std::mem::size_of::<T>() == 0 {
            if head <= cap - dlen {
                array_share_elem::<T>('a, t, ptr + head, dlen, 0);
            } else {
                array_share_elem::<T>('a, t, ptr + head, cap - head, 0);
            }
            array_share_zst_replicate::<T>('a, t, ptr + a_range.start, a_range.end - a_range.start);
            array_share_zst_replicate::<T>('a, t, ptr + b_range.start, b_range.end - b_range.start);
        } else {
            let a_len = a_range.end - a_range.start;
            let b_len = b_range.end - b_range.start;
            if head <= cap - dlen {
                assert wrap_add_val(head, st, cap) == head + st;
                array_share_subslice::<T>('a, t, ptr + head, dlen, st, a_len);
                ptr_add_assoc::<T>(ptr, head, st);
                close array_share::<T>('a, t, ptr + 0, 0);
                leak array_share::<T>('a, t, ptr + 0, 0);
            } else if st < cap - head {
                assert wrap_add_val(head, st, cap) == head + st;
                array_share_subslice::<T>('a, t, ptr + head, cap - head, st, a_len);
                ptr_add_assoc::<T>(ptr, head, st);
                array_share_subslice::<T>('a, t, ptr, dlen - (cap - head), 0, b_len);
            } else {
                assert wrap_add_val(head, st, cap) == st - (cap - head);
                array_share_subslice::<T>('a, t, ptr, dlen - (cap - head), st - (cap - head), a_len);
                assert ptr + (st - (cap - head)) == ptr + a_range.start;
                close array_share::<T>('a, t, ptr + 0, 0);
                leak array_share::<T>('a, t, ptr + 0, 0);
            }
        }
        assert [?df0]array_share::<T>('a, t, strip_pointer_metadata(a as pointer) as *T, a.len());
        close [df0]slice_share::<T>()('a, t, a);
        assert [?df1]array_share::<T>('a, t, strip_pointer_metadata(b as pointer) as *T, b.len());
        close [df1]slice_share::<T>()('a, t, b);
        } @*/

        let ia = unsafe { slice_iter__VeriFast_wrapper/*@::<T, 'a>@*/(a) };
        let ib = unsafe { slice_iter__VeriFast_wrapper/*@::<T, 'a>@*/(b) };
        Iter::new/*@::<'a, T>@*/(ia, ib)
    }

    /// Creates an iterator that covers the specified mutable range in the deque.
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and past the length of the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<_> = [1, 2, 3].into();
    /// for v in deque.range_mut(2..) {
    ///   *v *= 2;
    /// }
    /// assert_eq!(deque, [1, 2, 6]);
    ///
    /// // A full range covers all contents
    /// for v in deque.range_mut(..) {
    ///   *v *= 2;
    /// }
    /// assert_eq!(deque, [2, 4, 12]);
    /// ```
    #[inline]
    #[stable(feature = "deque_range", since = "1.51.0")]
    pub fn range_mut<'a, R>(&'a mut self, range: R) -> IterMut<'a, T>
    where
        R: RangeBounds<usize>,
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(t, self)) &*&
        <R>.own(t, range);
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        <collections::vec_deque::iter_mut::IterMut<'a, T>>.own(t, result);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ assume(lifetime_inclusion('a, lft_of_type::<A>()) == true); // Rust WF implied bound from &'a mut VecDeque<T, A> (cf. upstream VeriFast 26.10 vec/mod.rs:855)
        //@ let klong = open_full_borrow_strong('a, <VecDeque<T, A>>.full_borrow_content(t, self), qa/2);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, *self);
        //@ VecDeque_inv2();
        //@ assert VecDeque_(t, _, ?aid, ?p0, ?c0, ?h0, ?dlen) &*& ring_buf(aid.lft, t, p0, c0, h0, dlen, ?elems0);
        //@ open ring_buf(aid.lft, t, p0, c0, h0, dlen, elems0);
        //@ raw_vec::buf_mem_inv();
        //@ close ring_buf(aid.lft, t, p0, c0, h0, dlen, elems0);
        //@ let k0 = begin_lifetime();
        //@ share_VecDeque(k0, self);
        //@ open VecDeque_share_(k0, t, self, aid, p0, c0, h0, dlen);
        //@ open_frac_borrow(k0, VecDeque_frac_borrow_content(self, h0, dlen), 1/4);
        //@ open [?fl]VecDeque_frac_borrow_content::<T, A>(self, h0, dlen)();
        //@ let r0 = precreate_ref(self);
        //@ open_ref_VecDeque_at(k0, r0, 1/4);
        //@ close pair_mode(false);
        let (a_range, b_range) = self.slice_ranges(range, self.len);
        //@ close_ref_VecDeque(r0);
        //@ close [fl]VecDeque_frac_borrow_content::<T, A>(self, h0, dlen)();
        //@ close_frac_borrow(fl, VecDeque_frac_borrow_content(self, h0, dlen));
        //@ end_lifetime(k0);
        //@ end_share_VecDeque(self);
        //@ open slice_ranges_post(c0, h0, dlen, _, a_range.start, a_range.end, b_range.start, b_range.end, ?st, ?en);
        //@ ptr_within_limits_range(p0, c0, a_range.start);
        //@ ptr_within_limits_range(p0, c0, b_range.start);
        //@ split_vec_deque_two_ranges('a, klong, t, self, aid, p0, c0, h0, dlen, st, en, a_range.start, a_range.end - a_range.start, b_range.start, b_range.end - b_range.start);
        //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), aid.lft);
        //@ open_full_borrow(qa/2, 'a, VecDeque_header_fbc::<T, A>(t, self, aid, p0, c0, h0, dlen));
        //@ open VecDeque_header_fbc::<T, A>(t, self, aid, p0, c0, h0, dlen)();
        //@ let k2 = begin_lifetime();
        //@ share_VecDeque(k2, self);
        let (a, b) =
            // SAFETY: The ranges returned by `slice_ranges`
            // are valid ranges into the physical buffer, so
            // it's ok to pass them to `buffer_range` and
            // dereference the result.
            unsafe {
                (
                    &mut *{
                        //@ let r1 = precreate_ref(self);
                        //@ open_ref_VecDeque_at(k2, r1, 1/4);
                        let a_ptr = self.buffer_range(a_range);
                        //@ close_ref_VecDeque(r1);
                        a_ptr
                    },
                    &mut *{
                        //@ let r2 = precreate_ref(self);
                        //@ open_ref_VecDeque_at(k2, r2, 1/4);
                        let b_ptr = self.buffer_range(b_range);
                        //@ close_ref_VecDeque(r2);
                        b_ptr
                    },
                )
            };
        //@ end_lifetime(k2);
        //@ end_share_VecDeque(self);
        //@ close VecDeque_header_fbc::<T, A>(t, self, aid, p0, c0, h0, dlen)();
        //@ close_full_borrow(VecDeque_header_fbc::<T, A>(t, self, aid, p0, c0, h0, dlen));
        //@ leak full_borrow('a, VecDeque_header_fbc::<T, A>(t, self, aid, p0, c0, h0, dlen));

        //@ close slice_iter_mut_pre::<T>('a, aid.lft, t, a);
        let ia = unsafe { slice_iter_mut__VeriFast_wrapper/*@::<T, 'a>@*/(a) };
        //@ close slice_iter_mut_pre::<T>('a, aid.lft, t, b);
        let ib = unsafe { slice_iter_mut__VeriFast_wrapper/*@::<T, 'a>@*/(b) };
        IterMut::new/*@::<'a, T>@*/(ia, ib)
    }

    /// Removes the specified range from the deque in bulk, returning all
    /// removed elements as an iterator. If the iterator is dropped before
    /// being fully consumed, it drops the remaining removed elements.
    ///
    /// The returned iterator keeps a mutable borrow on the queue to optimize
    /// its implementation.
    ///
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and past the length of the deque.
    ///
    /// # Leaking
    ///
    /// If the returned iterator goes out of scope without being dropped (due to
    /// [`mem::forget`], for example), the deque may have lost and leaked
    /// elements arbitrarily, including elements outside the range.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<_> = [1, 2, 3].into();
    /// let drained = deque.drain(2..).collect::<VecDeque<_>>();
    /// assert_eq!(drained, [3]);
    /// assert_eq!(deque, [1, 2]);
    ///
    /// // A full range clears all contents, like `clear()` does
    /// deque.drain(..);
    /// assert!(deque.is_empty());
    /// ```
    #[inline]
    #[stable(feature = "drain", since = "1.6.0")]
    pub fn drain<'a, R>(&'a mut self, range: R) -> Drain<'a, T, A>
    where
        R: RangeBounds<usize>,
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('a) &*&
        full_borrow('a, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)) &*&
        <R>.own(t, range);
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        <collections::vec_deque::drain::Drain<'a, T, A>>.own(t, result);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ let klong = open_full_borrow_strong('a, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self), qa);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ assert *self |-> ?vd0;
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, vd0);
        //@ VecDeque_inv2();
        //@ open VecDeque_(t, vd0, ?alloc_id, ?ptr, ?cap, ?head0, ?orig_len);
        //@ open ring_buf(alloc_id.lft, t, ptr, cap, head0, orig_len, ?elems);
        //@ raw_vec::buf_mem_inv();
        //@ open_points_to(self);
        let Range { start, end } = unsafe { slice_range__VeriFast_wrapper(range, self.len) };
        //@ close_points_to(self);
        let drain_start = start;
        let drain_len = end - start;
        //@ close VecDeque_(t, vd0, alloc_id, ptr, cap, head0, orig_len);
        //@ close ring_buf(alloc_id.lft, t, ptr, cap, head0, orig_len, elems);
        // ignore-tidy-undocumented-unsafe
        unsafe { Drain::new/*@::<'a, T, A>@*/(self, drain_start, drain_len) }
    }

    /// Creates a splicing iterator that replaces the specified range in the deque with the given
    /// `replace_with` iterator and yields the removed items. `replace_with` does not need to be the
    /// same length as `range`.
    ///
    /// `range` is removed even if the `Splice` iterator is not consumed before it is dropped.
    ///
    /// It is unspecified how many elements are removed from the deque if the `Splice` value is
    /// leaked.
    ///
    /// The input iterator `replace_with` is only consumed when the `Splice` value is dropped.
    ///
    /// This is optimal if:
    ///
    /// * The tail (elements in the deque after `range`) is empty,
    /// * or `replace_with` yields fewer or equal elements than `range`'s length
    /// * or the lower bound of its `size_hint()` is exact.
    ///
    /// Otherwise, a temporary vector is allocated and the tail is moved twice.
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and past the length of the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// # #![feature(deque_extend_front)]
    /// # use std::collections::VecDeque;
    ///
    /// let mut v = VecDeque::from(vec![1, 2, 3, 4]);
    /// let new = [7, 8, 9];
    /// let u: Vec<_> = v.splice(1..3, new).collect();
    /// assert_eq!(v, [1, 7, 8, 9, 4]);
    /// assert_eq!(u, [2, 3]);
    /// ```
    ///
    /// Using `splice` to insert new items into a vector efficiently at a specific position
    /// indicated by an empty range:
    ///
    /// ```
    /// # #![feature(deque_extend_front)]
    /// # use std::collections::VecDeque;
    ///
    /// let mut v = VecDeque::from(vec![1, 5]);
    /// let new = [2, 3, 4];
    /// v.splice(1..1, new);
    /// assert_eq!(v, [1, 2, 3, 4, 5]);
    /// ```
    #[unstable(feature = "deque_extend_front", issue = "146975")]
    pub fn splice<R, I>(&mut self, range: R, replace_with: I) -> Splice<'_, I::IntoIter, A>
    where
        R: RangeBounds<usize>,
        I: IntoIterator<Item = T>,
    {
        Splice { drain: self.drain(range), replace_with: replace_with.into_iter() }
    }

    /// Clears the deque, removing all values.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::new();
    /// deque.push_back(1);
    /// deque.clear();
    /// assert!(deque.is_empty());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[expect(clippy::manual_clear, reason = "implements clear")]
    #[inline]
    pub fn clear(&mut self) {
        self.truncate(0);
        // Not strictly necessary, but leaves things in a more consistent/predictable state.
        self.head = WrappedIndex::zero();
    }

    /// Returns `true` if the deque contains an element equal to the
    /// given value.
    ///
    /// This operation is *O*(*n*).
    ///
    /// Note that if you have a sorted `VecDeque`, [`binary_search`] may be faster.
    ///
    /// [`binary_search`]: VecDeque::binary_search
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<u32> = VecDeque::new();
    ///
    /// deque.push_back(0);
    /// deque.push_back(1);
    ///
    /// assert_eq!(deque.contains(&1), true);
    /// assert_eq!(deque.contains(&10), false);
    /// ```
    #[stable(feature = "vec_deque_contains", since = "1.12.0")]
    pub fn contains(&self, x: &T) -> bool
    where
        T: PartialEq<T>,
    {
        let (a, b) = self.as_slices();
        a.contains(x) || b.contains(x)
    }

    /// Provides a reference to the front element, or `None` if the deque is
    /// empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// assert_eq!(d.front(), None);
    ///
    /// d.push_back(1);
    /// d.push_back(2);
    /// assert_eq!(d.front(), Some(&1));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_confusables("first")]
    pub fn front(&self) -> Option<&T> {
        self.get(0)
    }

    /// Provides a mutable reference to the front element, or `None` if the
    /// deque is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// assert_eq!(d.front_mut(), None);
    ///
    /// d.push_back(1);
    /// d.push_back(2);
    /// match d.front_mut() {
    ///     Some(x) => *x = 9,
    ///     None => (),
    /// }
    /// assert_eq!(d.front(), Some(&9));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn front_mut(&mut self) -> Option<&mut T> {
        self.get_mut(0)
    }

    /// Provides a reference to the back element, or `None` if the deque is
    /// empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// assert_eq!(d.back(), None);
    ///
    /// d.push_back(1);
    /// d.push_back(2);
    /// assert_eq!(d.back(), Some(&2));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_confusables("last")]
    pub fn back(&self) -> Option<&T> {
        self.get(self.len.wrapping_sub(1))
    }

    /// Provides a mutable reference to the back element, or `None` if the
    /// deque is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// assert_eq!(d.back(), None);
    ///
    /// d.push_back(1);
    /// d.push_back(2);
    /// match d.back_mut() {
    ///     Some(x) => *x = 9,
    ///     None => (),
    /// }
    /// assert_eq!(d.back(), Some(&9));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn back_mut(&mut self) -> Option<&mut T> {
        self.get_mut(self.len.wrapping_sub(1))
    }

    /// Removes the first element and returns it, or `None` if the deque is
    /// empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// d.push_back(1);
    /// d.push_back(2);
    ///
    /// assert_eq!(d.pop_front(), Some(1));
    /// assert_eq!(d.pop_front(), Some(2));
    /// assert_eq!(d.pop_front(), None);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn pop_front(&mut self) -> Option<T>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ptr, cap, ?head1, if dlen == 0 { 0 } else { dlen - 1 }) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head1, if dlen == 0 { 0 } else { dlen - 1 }, if dlen == 0 { nil } else { tail(elems) }) &*&
        <std::option::Option<T>>.own(t, result);
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ let k0 = begin_lifetime();
        //@ share_VecDeque(k0, self);
        let empty = {
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r0, 1/4);
            let e = self.is_empty();
            //@ close_ref_VecDeque(r0);
            e
        };
        if empty {
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            /*@ {
            open ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, elems);
            match elems { nil => {} cons(e0, es0) => { assert false; } }
            close ring_buf(alloc_id.lft, t, ptr, cap, head, 0, nil);
            } @*/
            let res = None;
            //@ close <std::option::Option<T>>.own(t, res);
            res
        } else {
            //@ open VecDeque_share_(k0, t, self, alloc_id, ptr, cap, head, dlen);
            //@ open_frac_borrow(k0, VecDeque_frac_borrow_content(self, head, dlen), 1/2);
            //@ open [?fh0]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
            let old_head = self.head;
            //@ close [fh0]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
            //@ close_frac_borrow(fh0, VecDeque_frac_borrow_content(self, head, dlen));
            let new_head = {
                //@ let r1 = precreate_ref(self);
                //@ open_ref_VecDeque_at(k0, r1, 1/4);
                let nh = self.to_wrapped_index(1);
                //@ close_ref_VecDeque(r1);
                nh
            };
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            //@ open_points_to(self);
            self.head = new_head;
            self.len -= 1;
            //@ let self1 = *self;
            //@ close_points_to(self);
            //@ open VecDeque_(t, ?self_m, alloc_id, ptr, cap, head, dlen);
            //@ close VecDeque_(t, self1, alloc_id, ptr, cap, new_head.0, dlen - 1);
            //@ open ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, elems);
            //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
            //@ raw_vec::buf_mem_inv();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
            //@ let qa = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
            //@ let k1 = begin_lifetime();
            //@ share_VecDeque(k1, self);
            //@ open VecDeque_share_(k1, t, self, alloc_id, ptr, cap, new_head.0, dlen - 1);
            //@ open_frac_borrow(k1, VecDeque_frac_borrow_content(self, new_head.0, dlen - 1), 1/4);
            //@ open [?fh1]VecDeque_frac_borrow_content::<T, A>(self, new_head.0, dlen - 1)();
            // ignore-tidy-undocumented-unsafe
            let res = unsafe {
                let len_c = self.len;
                let cap_c = {
                    //@ let r2 = precreate_ref(self);
                    //@ open_ref_VecDeque_at(k1, r2, 1/4);
                    let c = self.capacity();
                    //@ close_ref_VecDeque(r2);
                    c
                };
                core::hint::assert_unchecked(len_c < cap_c);
                /*@ {
                if std::mem::size_of::<T>() == 0 {
                    let z = of_u8s_::<T>(nil);
                    all_eq_rv_to_all_eq(slots0, z);
                    ring_valid_to_all_eq_elems(slots0, cap, head, dlen, elems, z);
                    all_eq_nth(slots0, z, old_head.0);
                    length_map_eq(some, elems);
                    all_eq_nth(map(some, elems), z, 0);
                    nth_map_eq(0, some, elems);
                } else {
                    ring_slots_extract_elem(slots0, cap, head, dlen, elems, 0);
                }
                } @*/
                //@ let oh = old_head.0;
                //@ buf_mem_extract_slot(alloc_id.lft, ptr, cap, oh);
                //@ close points_to_at_lft(alloc_id.lft, ptr + oh, nth(0, elems));
                let v = self.buffer_read(old_head);
                //@ assert points_to_at_lft_(alloc_id.lft, ptr + oh, ?v_uninit);
                //@ buf_mem_replace_slot(alloc_id.lft, ptr, cap, oh);
                /*@ {
                match elems { nil => {} cons(eh, et) => {} }
                if std::mem::size_of::<T>() == 0 {
                    let z = of_u8s_::<T>(nil);
                    assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
                    raw_vec::buf_mem_inv();
                    all_eq_rv_to_all_eq(slots1, z);
                    zst_ring_valid_from_all_eq(slots1, cap, new_head.0, dlen - 1, tail(elems), z);
                } else {
                    ring_slice_replace_disjoint(take(oh, slots0), some(nth(0, elems)), v_uninit, drop(oh + 1, slots0), cap, oh, new_head.0, dlen - 1);
                    ring_slice_to_slots_valid(append(take(oh, slots0), cons(v_uninit, drop(oh + 1, slots0))), cap, new_head.0, dlen - 1, tail(elems));
                }
                foreach_split_at(own::<T>(t), elems, 0);
                open foreach(take(0, elems), own::<T>(t));
                open own::<T>(t)(nth(0, elems));
                } @*/
                //@ close <std::option::Option<T>>.own(t, std::option::Option::Some(v));
                Some(v)
            };
            //@ close [fh1]VecDeque_frac_borrow_content::<T, A>(self, new_head.0, dlen - 1)();
            //@ close_frac_borrow(fh1, VecDeque_frac_borrow_content(self, new_head.0, dlen - 1));
            //@ end_lifetime(k1);
            //@ end_share_VecDeque(self);
            //@ lifetime_token_trade_back(qa, alloc_id.lft);
            //@ close ring_buf(alloc_id.lft, t, ptr, cap, new_head.0, dlen - 1, tail(elems));
            res
        }
    }

    /// Removes the last element from the deque and returns it, or `None` if
    /// it is empty.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// assert_eq!(buf.pop_back(), None);
    /// buf.push_back(1);
    /// buf.push_back(3);
    /// assert_eq!(buf.pop_back(), Some(3));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn pop_back(&mut self) -> Option<T>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ptr, cap, head, if dlen == 0 { 0 } else { dlen - 1 }) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, if dlen == 0 { 0 } else { dlen - 1 }, if dlen == 0 { nil } else { take(dlen - 1, elems) }) &*&
        <std::option::Option<T>>.own(t, result);
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ let k0 = begin_lifetime();
        //@ share_VecDeque(k0, self);
        let empty = {
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r0, 1/4);
            let e = self.is_empty();
            //@ close_ref_VecDeque(r0);
            e
        };
        //@ end_lifetime(k0);
        //@ end_share_VecDeque(self);
        if empty {
            /*@ {
            open ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, elems);
            match elems { nil => {} cons(e0, es0) => { assert false; } }
            close ring_buf(alloc_id.lft, t, ptr, cap, head, 0, nil);
            } @*/
            let res = None;
            //@ close <std::option::Option<T>>.own(t, res);
            res
        } else {
            //@ open_points_to(self);
            self.len -= 1;
            //@ let self1 = *self;
            //@ close_points_to(self);
            //@ open VecDeque_(t, ?self_m, alloc_id, ptr, cap, head, dlen);
            //@ close VecDeque_(t, self1, alloc_id, ptr, cap, head, dlen - 1);
            //@ open ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, elems);
            //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
            //@ raw_vec::buf_mem_inv();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
            //@ let qa = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
            //@ let k1 = begin_lifetime();
            //@ share_VecDeque(k1, self);
            //@ open VecDeque_share_(k1, t, self, alloc_id, ptr, cap, head, dlen - 1);
            //@ open_frac_borrow(k1, VecDeque_frac_borrow_content(self, head, dlen - 1), 1/4);
            //@ open [?fh1]VecDeque_frac_borrow_content::<T, A>(self, head, dlen - 1)();
            // ignore-tidy-undocumented-unsafe
            let res = unsafe {
                let len_c = self.len;
                let cap_c = {
                    //@ let r2 = precreate_ref(self);
                    //@ open_ref_VecDeque_at(k1, r2, 1/4);
                    let c = self.capacity();
                    //@ close_ref_VecDeque(r2);
                    c
                };
                core::hint::assert_unchecked(len_c < cap_c);
                /*@ {
                let back_idx_v = wrap_add_val(head, dlen - 1, cap);
                if std::mem::size_of::<T>() == 0 {
                    let z = of_u8s_::<T>(nil);
                    all_eq_rv_to_all_eq(slots0, z);
                    ring_valid_to_all_eq_elems(slots0, cap, head, dlen, elems, z);
                    all_eq_nth(slots0, z, back_idx_v);
                    length_map_eq(some, elems);
                    all_eq_nth(map(some, elems), z, dlen - 1);
                    nth_map_eq(dlen - 1, some, elems);
                } else {
                    ring_slots_extract_elem(slots0, cap, head, dlen, elems, dlen - 1);
                }
                buf_mem_extract_slot(alloc_id.lft, ptr, cap, back_idx_v);
                close points_to_at_lft(alloc_id.lft, ptr + back_idx_v, nth(dlen - 1, elems));
                } @*/
                //@ let r3 = precreate_ref(self);
                //@ open_ref_VecDeque_at(k1, r3, 1/4);
                let v = self.buffer_read(self.to_wrapped_index(self.len));
                //@ close_ref_VecDeque(r3);
                //@ let back_idx_v = wrap_add_val(head, dlen - 1, cap);
                //@ assert points_to_at_lft_(alloc_id.lft, ptr + back_idx_v, ?v_uninit);
                //@ buf_mem_replace_slot(alloc_id.lft, ptr, cap, back_idx_v);
                /*@ {
                length_take_exact(dlen - 1, elems);
                if std::mem::size_of::<T>() == 0 {
                    let z = of_u8s_::<T>(nil);
                    assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
                    raw_vec::buf_mem_inv();
                    all_eq_rv_to_all_eq(slots1, z);
                    map_take(some, dlen - 1, elems);
                    all_eq_take(map(some, elems), z, dlen - 1);
                    zst_ring_valid_from_all_eq(slots1, cap, head, dlen - 1, take(dlen - 1, elems), z);
                } else {
                    ring_slice_replace_disjoint(take(back_idx_v, slots0), some(nth(dlen - 1, elems)), v_uninit, drop(back_idx_v + 1, slots0), cap, back_idx_v, head, dlen - 1);
                    ring_slice_to_slots_valid(append(take(back_idx_v, slots0), cons(v_uninit, drop(back_idx_v + 1, slots0))), cap, head, dlen - 1, take(dlen - 1, elems));
                }
                foreach_split_at(own::<T>(t), elems, dlen - 1);
                open own::<T>(t)(nth(dlen - 1, elems));
                length_drop_exact(dlen, elems);
                match drop(dlen, elems) { nil => {} cons(ex, exs) => { assert false; } }
                open foreach(nil, own::<T>(t));
                } @*/
                //@ close <std::option::Option<T>>.own(t, std::option::Option::Some(v));
                Some(v)
            };
            //@ close [fh1]VecDeque_frac_borrow_content::<T, A>(self, head, dlen - 1)();
            //@ close_frac_borrow(fh1, VecDeque_frac_borrow_content(self, head, dlen - 1));
            //@ end_lifetime(k1);
            //@ end_share_VecDeque(self);
            //@ lifetime_token_trade_back(qa, alloc_id.lft);
            //@ close ring_buf(alloc_id.lft, t, ptr, cap, head, dlen - 1, take(dlen - 1, elems));
            res
        }
    }

    /// Removes and returns the first element from the deque if the predicate
    /// returns `true`, or [`None`] if the predicate returns false or the deque
    /// is empty (the predicate will not be called in that case).
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<i32> = vec![0, 1, 2, 3, 4].into();
    /// let pred = |x: &mut i32| *x % 2 == 0;
    ///
    /// assert_eq!(deque.pop_front_if(pred), Some(0));
    /// assert_eq!(deque, [1, 2, 3, 4]);
    /// assert_eq!(deque.pop_front_if(pred), None);
    /// ```
    #[stable(feature = "vec_deque_pop_if", since = "1.93.0")]
    pub fn pop_front_if(&mut self, predicate: impl FnOnce(&mut T) -> bool) -> Option<T> {
        let first = self.front_mut()?;
        if predicate(first) { self.pop_front() } else { None }
    }

    /// Removes and returns the last element from the deque if the predicate
    /// returns `true`, or [`None`] if the predicate returns false or the deque
    /// is empty (the predicate will not be called in that case).
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<i32> = vec![0, 1, 2, 3, 4].into();
    /// let pred = |x: &mut i32| *x % 2 == 0;
    ///
    /// assert_eq!(deque.pop_back_if(pred), Some(4));
    /// assert_eq!(deque, [0, 1, 2, 3]);
    /// assert_eq!(deque.pop_back_if(pred), None);
    /// ```
    #[stable(feature = "vec_deque_pop_if", since = "1.93.0")]
    pub fn pop_back_if(&mut self, predicate: impl FnOnce(&mut T) -> bool) -> Option<T> {
        let last = self.back_mut()?;
        if predicate(last) { self.pop_back() } else { None }
    }

    /// Prepends an element to the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::new();
    /// d.push_front(1);
    /// d.push_front(2);
    /// assert_eq!(d.front(), Some(&2));
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn push_front(&mut self, value: T)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self0) &*&
        <T>.own(t, value);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self1);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ let k0 = begin_lifetime();
        {
            //@ let_lft 'a = k0;
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
            //@ borrow('a, <VecDeque<T, A>>.full_borrow_content(t, self));
            let _ = self.push_front_mut/*@::<T, A, 'a>@*/(value);
            //@ assert full_borrow('a, ?p_pf);
            //@ leak full_borrow('a, p_pf);
        }
        //@ end_lifetime(k0);
        //@ borrow_end(k0, <VecDeque<T, A>>.full_borrow_content(t, self));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
    }

    /// Prepends an element to the deque, returning a reference to it.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::from([1, 2, 3]);
    /// let x = d.push_front_mut(8);
    /// *x -= 1;
    /// assert_eq!(d.front(), Some(&7));
    /// ```
    #[stable(feature = "push_mut", since = "1.95.0")]
    #[must_use = "if you don't need a reference to the value, use `VecDeque::push_front` instead"]
    pub fn push_front_mut<'a>(&'a mut self, value: T) -> &'a mut T
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(t, self)) &*&
        <T>.own(t, value);
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        full_borrow('a, <T>.full_borrow_content(t, result));
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ assume(lifetime_inclusion('a, lft_of_type::<A>()) == true); // Rust WF implied bound from &'a mut VecDeque<T, A> (cf. upstream VeriFast 26.10 vec/mod.rs:855)
        //@ let klong = open_full_borrow_strong('a, <VecDeque<T, A>>.full_borrow_content(t, self), qa/2);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, *self);
        //@ VecDeque_inv2();
        //@ assert VecDeque_(t, _, ?alloc_id, ?ptr0, ?cap0, ?head0, ?dlen) &*& ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, ?elems);
        let full = {
            //@ let k0 = begin_lifetime();
            //@ share_VecDeque(k0, self);
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r0, 1/2);
            let f = self.is_full();
            //@ close_ref_VecDeque(r0);
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            f
        };
        if full {
            self.grow();
        }
        //@ assert *self |-> ?self_g &*& VecDeque_(t, self_g, alloc_id, ?ptr1, ?cap1, ?head1, dlen) &*& ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
        //@ VecDeque_inv2();
        let new_head = {
            //@ let k1 = begin_lifetime();
            //@ share_VecDeque(k1, self);
            //@ open VecDeque_share_(k1, t, self, alloc_id, ptr1, cap1, head1, dlen);
            //@ open_frac_borrow(k1, VecDeque_frac_borrow_content(self, head1, dlen), 1/4);
            //@ open [?fh1]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen)();
            //@ let r1 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k1, r1, 1/4);
            let nh = self.wrap_sub(self.head, 1);
            //@ close_ref_VecDeque(r1);
            //@ close [fh1]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen)();
            //@ close_frac_borrow(fh1, VecDeque_frac_borrow_content(self, head1, dlen));
            //@ end_lifetime(k1);
            //@ end_share_VecDeque(self);
            nh
        };
        //@ open_points_to(self);
        self.head = new_head;
        self.len += 1;
        //@ let self1 = *self;
        //@ close_points_to(self);
        //@ open VecDeque_(t, ?self_m, alloc_id, ptr1, cap1, head1, dlen);
        //@ close VecDeque_(t, self1, alloc_id, ptr1, cap1, new_head.0, dlen + 1);
        //@ open ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr1, cap1, ?slots0);
        //@ raw_vec::buf_mem_inv();
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            all_eq_rv_to_all_eq(slots0, z);
            ring_valid_to_all_eq_elems(slots0, cap1, head1, dlen, elems, z);
        } else {
            ring_slots_valid_to_slice(slots0, cap1, head1, dlen, elems);
        }
        } @*/
        //@ buf_mem_extract_slot(alloc_id.lft, ptr1, cap1, new_head.0);
        //@ let v0 = nth(new_head.0, slots0);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_alloc = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        //@ let k2 = begin_lifetime();
        //@ share_VecDeque(k2, self);
        //@ open VecDeque_share_(k2, t, self, alloc_id, ptr1, cap1, new_head.0, dlen + 1);
        //@ open_frac_borrow(k2, VecDeque_frac_borrow_content(self, new_head.0, dlen + 1), 1/4);
        //@ open [?fh2]VecDeque_frac_borrow_content::<T, A>(self, new_head.0, dlen + 1)();
        // SAFETY: We know that self.head is within range of the deque.
        let res = unsafe { self.buffer_write(self.head, value) };
        //@ close [fh2]VecDeque_frac_borrow_content::<T, A>(self, new_head.0, dlen + 1)();
        //@ close_frac_borrow(fh2, VecDeque_frac_borrow_content(self, new_head.0, dlen + 1));
        //@ end_lifetime(k2);
        //@ end_share_VecDeque(self);
        //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
        //@ close foreach(nil, own::<T>(t));
        //@ finish_elem_full_borrow('a, klong, t, self, res, new_head.0, 0, v0, nil, elems);
        res
    }

    /// Appends an element to the back of the deque.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(1);
    /// buf.push_back(3);
    /// assert_eq!(3, *buf.back().unwrap());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_confusables("push", "put", "append")]
    pub fn push_back(&mut self, value: T)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self0) &*&
        <T>.own(t, value);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self1);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ let k0 = begin_lifetime();
        {
            //@ let_lft 'a = k0;
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
            //@ borrow('a, <VecDeque<T, A>>.full_borrow_content(t, self));
            let _ = self.push_back_mut/*@::<T, A, 'a>@*/(value);
            //@ assert full_borrow('a, ?p_pb);
            //@ leak full_borrow('a, p_pb);
        }
        //@ end_lifetime(k0);
        //@ borrow_end(k0, <VecDeque<T, A>>.full_borrow_content(t, self));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
    }

    /// Appends an element to the back of the deque, returning a reference to it.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut d = VecDeque::from([1, 2, 3]);
    /// let x = d.push_back_mut(9);
    /// *x += 1;
    /// assert_eq!(d.back(), Some(&10));
    /// ```
    #[stable(feature = "push_mut", since = "1.95.0")]
    #[must_use = "if you don't need a reference to the value, use `VecDeque::push_back` instead"]
    pub fn push_back_mut<'a>(&'a mut self, value: T) -> &'a mut T
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(t, self)) &*&
        <T>.own(t, value);
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        full_borrow('a, <T>.full_borrow_content(t, result));
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ assume(lifetime_inclusion('a, lft_of_type::<A>()) == true); // Rust WF implied bound from &'a mut VecDeque<T, A> (cf. upstream VeriFast 26.10 vec/mod.rs:855)
        //@ let klong = open_full_borrow_strong('a, <VecDeque<T, A>>.full_borrow_content(t, self), qa/2);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, *self);
        //@ VecDeque_inv2();
        //@ assert VecDeque_(t, _, ?alloc_id, ?ptr0, ?cap0, ?head0, ?dlen) &*& ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, ?elems);
        let full = {
            //@ let k0 = begin_lifetime();
            //@ share_VecDeque(k0, self);
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r0, 1/2);
            let f = self.is_full();
            //@ close_ref_VecDeque(r0);
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            f
        };
        if full {
            self.grow();
        }
        //@ assert *self |-> ?self_g &*& VecDeque_(t, self_g, alloc_id, ?ptr1, ?cap1, ?head1, dlen) &*& ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
        //@ VecDeque_inv2();
        //@ open_points_to(self);
        let len = self.len;
        self.len += 1;
        //@ let self1 = *self;
        //@ close_points_to(self);
        //@ open VecDeque_(t, ?self_m, alloc_id, ptr1, cap1, head1, dlen);
        //@ close VecDeque_(t, self1, alloc_id, ptr1, cap1, head1, dlen + 1);
        //@ open ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr1, cap1, ?slots0);
        //@ raw_vec::buf_mem_inv();
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            all_eq_rv_to_all_eq(slots0, z);
            ring_valid_to_all_eq_elems(slots0, cap1, head1, dlen, elems, z);
        } else {
            ring_slots_valid_to_slice(slots0, cap1, head1, dlen, elems);
        }
        } @*/
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_alloc = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        //@ let off_v = wrap_add_val(head1, dlen, cap1);
        //@ buf_mem_extract_slot(alloc_id.lft, ptr1, cap1, off_v);
        //@ let v0 = nth(off_v, slots0);
        //@ let k2 = begin_lifetime();
        //@ share_VecDeque(k2, self);
        //@ let r2 = precreate_ref(self);
        //@ open_ref_VecDeque_at(k2, r2, 1/4);
        // ignore-tidy-undocumented-unsafe
        let res = unsafe { self.buffer_write(self.to_wrapped_index(len), value) };
        //@ close_ref_VecDeque(r2);
        //@ end_lifetime(k2);
        //@ end_share_VecDeque(self);
        //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
        //@ close foreach(nil, own::<T>(t));
        //@ finish_elem_full_borrow('a, klong, t, self, res, off_v, dlen, v0, elems, nil);
        res
    }

    /// Prepends all contents of the iterator to the front of the deque.
    /// The order of the contents is preserved.
    ///
    /// To get behavior like [`append`][VecDeque::append] where elements are moved
    /// from the other collection to this one, use `self.prepend(other.drain(..))`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(deque_extend_front)]
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::from([4, 5, 6]);
    /// deque.prepend([1, 2, 3]);
    /// assert_eq!(deque, [1, 2, 3, 4, 5, 6]);
    /// ```
    ///
    /// Move values between collections like [`append`][VecDeque::append] does but prepend to the front:
    ///
    /// ```
    /// #![feature(deque_extend_front)]
    /// use std::collections::VecDeque;
    ///
    /// let mut deque1 = VecDeque::from([4, 5, 6]);
    /// let mut deque2 = VecDeque::from([1, 2, 3]);
    /// deque1.prepend(deque2.drain(..));
    /// assert_eq!(deque1, [1, 2, 3, 4, 5, 6]);
    /// assert!(deque2.is_empty());
    /// ```
    #[unstable(feature = "deque_extend_front", issue = "146975")]
    #[track_caller]
    pub fn prepend<I: IntoIterator<Item = T, IntoIter: DoubleEndedIterator>>(&mut self, other: I) {
        self.extend_front(other.into_iter().rev())
    }

    /// Prepends all contents of the iterator to the front of the deque,
    /// as if [`push_front`][VecDeque::push_front] was called repeatedly with
    /// the values yielded by the iterator.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(deque_extend_front)]
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::from([4, 5, 6]);
    /// deque.extend_front([3, 2, 1]);
    /// assert_eq!(deque, [1, 2, 3, 4, 5, 6]);
    /// ```
    ///
    /// This behaves like [`push_front`][VecDeque::push_front] was called repeatedly:
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque = VecDeque::from([4, 5, 6]);
    /// for v in [3, 2, 1] {
    ///     deque.push_front(v);
    /// }
    /// assert_eq!(deque, [1, 2, 3, 4, 5, 6]);
    /// ```
    #[unstable(feature = "deque_extend_front", issue = "146975")]
    #[track_caller]
    pub fn extend_front<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        <Self as SpecExtendFront<T, I::IntoIter>>::spec_extend_front(self, iter.into_iter());
    }

    #[inline]
    fn is_contiguous(&self) -> bool
    //@ req [_]VecDeque_share_(?k, ?t, self, ?alloc_id, ?ptr, ?cap, ?head, ?len) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == (head <= cap - len);
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open VecDeque_share_(k, t, self, alloc_id, ptr, cap, head, len);
        //@ open_frac_borrow(k, VecDeque_frac_borrow_content(self, head, len), q/2);
        //@ open [?f]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ points_to_limits(&(*self).head);
        let res = {
            //@ let r_head = precreate_ref(&(*self).head);
            //@ init_ref_readonly(r_head, 1/2);
            let head_ref = &self.head;
            //@ let kh = begin_lifetime();
            //@ close ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head)();
            //@ borrow(kh, ref_initialized_(r_head));
            //@ full_borrow_into_frac(kh, ref_initialized_(r_head));
            //@ let r = precreate_ref(self);
            //@ open_ref_VecDeque(r, q/4);
            // Do the calculation like this to avoid overflowing if len + head > usize::MAX
            let rhs_cap = unsafe { &*(self as *const Self) }.capacity() - self.len;
            //@ close_ref_VecDeque(r);
            //@ let r_rhs = precreate_ref(&rhs_cap);
            //@ init_ref_readonly(r_rhs, 1/2);
            let cmp_res = unsafe { WrappedIndex_le_usize__VeriFast_wrapper(head_ref, &*(&rhs_cap as *const usize)) };
            //@ end_ref_readonly(r_rhs);
            //@ end_lifetime(kh);
            //@ borrow_end(kh, ref_initialized_(r_head));
            //@ open ref_initialized_::<collections::vec_deque::index::WrappedIndex>(r_head)();
            //@ end_ref_readonly(r_head);
            cmp_res
        };
        //@ close [f]VecDeque_frac_borrow_content::<T, A>(self, head, len)();
        //@ close_frac_borrow(f, VecDeque_frac_borrow_content(self, head, len));
        res
    }

    /// Removes an element from anywhere in the deque and returns it,
    /// replacing it with the first element.
    ///
    /// This does not preserve ordering, but is *O*(1).
    ///
    /// Returns `None` if `index` is out of bounds.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// assert_eq!(buf.swap_remove_front(0), None);
    /// buf.push_back(1);
    /// buf.push_back(2);
    /// buf.push_back(3);
    /// assert_eq!(buf, [1, 2, 3]);
    ///
    /// assert_eq!(buf.swap_remove_front(2), Some(3));
    /// assert_eq!(buf, [2, 1]);
    /// ```
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn swap_remove_front(&mut self, index: usize) -> Option<T> {
        let length = self.len;
        if index < length && index != 0 {
            self.swap(index, 0);
        } else if index >= length {
            return None;
        }
        self.pop_front()
    }

    /// Removes an element from anywhere in the deque and returns it,
    /// replacing it with the last element.
    ///
    /// This does not preserve ordering, but is *O*(1).
    ///
    /// Returns `None` if `index` is out of bounds.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// assert_eq!(buf.swap_remove_back(0), None);
    /// buf.push_back(1);
    /// buf.push_back(2);
    /// buf.push_back(3);
    /// assert_eq!(buf, [1, 2, 3]);
    ///
    /// assert_eq!(buf.swap_remove_back(0), Some(1));
    /// assert_eq!(buf, [3, 2]);
    /// ```
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn swap_remove_back(&mut self, index: usize) -> Option<T> {
        let length = self.len;
        if length > 0 && index < length - 1 {
            self.swap(index, length - 1);
        } else if index >= length {
            return None;
        }
        self.pop_back()
    }

    /// Inserts an element at `index` within the deque, shifting all elements
    /// with indices greater than or equal to `index` towards the back.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Panics
    ///
    /// Panics if `index` is strictly greater than the deque's length.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut vec_deque = VecDeque::new();
    /// vec_deque.push_back('a');
    /// vec_deque.push_back('b');
    /// vec_deque.push_back('c');
    /// assert_eq!(vec_deque, &['a', 'b', 'c']);
    ///
    /// vec_deque.insert(1, 'd');
    /// assert_eq!(vec_deque, &['a', 'd', 'b', 'c']);
    ///
    /// vec_deque.insert(4, 'e');
    /// assert_eq!(vec_deque, &['a', 'd', 'b', 'c', 'e']);
    /// ```
    #[stable(feature = "deque_extras_15", since = "1.5.0")]
    pub fn insert(&mut self, index: usize, value: T)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self0) &*&
        <T>.own(t, value);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self1);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ let k0 = begin_lifetime();
        {
            //@ let_lft 'a = k0;
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
            //@ borrow('a, <VecDeque<T, A>>.full_borrow_content(t, self));
            let _ = self.insert_mut/*@::<T, A, 'a>@*/(index, value);
            //@ assert full_borrow('a, ?p_ins);
            //@ leak full_borrow('a, p_ins);
        }
        //@ end_lifetime(k0);
        //@ borrow_end(k0, <VecDeque<T, A>>.full_borrow_content(t, self));
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
    }

    /// Inserts an element at `index` within the deque, shifting all elements
    /// with indices greater than or equal to `index` towards the back, and
    /// returning a reference to it.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Panics
    ///
    /// Panics if `index` is strictly greater than the deque's length.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut vec_deque = VecDeque::from([1, 2, 3]);
    ///
    /// let x = vec_deque.insert_mut(1, 5);
    /// *x += 7;
    /// assert_eq!(vec_deque, &[1, 12, 2, 3]);
    /// ```
    #[stable(feature = "push_mut", since = "1.95.0")]
    #[must_use = "if you don't need a reference to the value, use `VecDeque::insert` instead"]
    pub fn insert_mut<'a>(&'a mut self, index: usize, value: T) -> &'a mut T
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(t, self)) &*&
        <T>.own(t, value);
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        full_borrow('a, <T>.full_borrow_content(t, result));
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ assume(lifetime_inclusion('a, lft_of_type::<A>()) == true); // Rust WF implied bound from &'a mut VecDeque<T, A> (cf. upstream VeriFast 26.10 vec/mod.rs:855)
        //@ let klong = open_full_borrow_strong('a, <VecDeque<T, A>>.full_borrow_content(t, self), qa/2);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, *self);
        //@ VecDeque_inv2();
        //@ assert VecDeque_(t, _, ?alloc_id, ?ptr0, ?cap0, ?head0, ?dlen) &*& ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, ?elems);
        let len_c = {
            //@ let k0 = begin_lifetime();
            //@ share_VecDeque(k0, self);
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r0, 1/2);
            let l = self.len();
            //@ close_ref_VecDeque(r0);
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            l
        };
        assert!(index <= len_c, "index out of bounds");

        let full = {
            //@ let k1 = begin_lifetime();
            //@ share_VecDeque(k1, self);
            //@ let r1 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k1, r1, 1/2);
            let f = self.is_full();
            //@ close_ref_VecDeque(r1);
            //@ end_lifetime(k1);
            //@ end_share_VecDeque(self);
            f
        };
        if full {
            self.grow();
        }
        //@ assert *self |-> ?self_g &*& VecDeque_(t, self_g, alloc_id, ?ptr1, ?cap1, ?head1, dlen) &*& ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
        //@ VecDeque_inv2();

        //@ open_points_to(self);
        let k = self.len - index;
        //@ close_points_to(self);
        //@ open ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr1, cap1, ?slots0);
        //@ raw_vec::buf_mem_inv();
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            all_eq_rv_to_all_eq(slots0, z);
            ring_valid_to_all_eq_elems(slots0, cap1, head1, dlen, elems, z);
            map_take(some, index, elems);
            map_drop(some, index, elems);
            all_eq_take(map(some, elems), z, index);
            all_eq_drop(map(some, elems), z, index);
        } else {
            ring_slots_valid_to_slice(slots0, cap1, head1, dlen, elems);
            ring_slice_split(slots0, cap1, head1, index, k);
            ring_slice_length(slots0, cap1, head1, index);
            take_append_exact(ring_slice(slots0, cap1, head1, index), ring_slice(slots0, cap1, wrap_idx_val(head1 + index, cap1), k));
            drop_append_exact(ring_slice(slots0, cap1, head1, index), ring_slice(slots0, cap1, wrap_idx_val(head1 + index, cap1), k));
            map_take(some, index, elems);
            map_drop(some, index, elems);
        }
        } @*/
        //@ foreach_split_prefix(own::<T>(t), elems, index);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_alloc = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        if k < index {
            // `index + 1` can't overflow, because if index was usize::MAX, then either the
            // assert would've failed, or the deque would've tried to grow past usize::MAX
            // and panicked.
            //@ let k2 = begin_lifetime();
            //@ share_VecDeque(k2, self);
            //@ let w_v = wrap_add_val(head1, index, cap1);
            // ignore-tidy-undocumented-unsafe
            let res = unsafe {
                //@ close wrap_copy_keep(k2, head1, index);
                /*@ if std::mem::size_of::<T>() != 0 {
                    close ring_disjoint_pred(cap1, head1, index, wrap_idx_val(head1 + index, cap1), k);
                    close ring_disjoint_pred(cap1, head1, index, wrap_idx_val(head1 + index + 1, cap1), k);
                } @*/
                //@ let r2a = precreate_ref(self);
                //@ open_ref_VecDeque_at(k2, r2a, 1/8);
                //@ let r2b = precreate_ref(self);
                //@ open_ref_VecDeque_at(k2, r2b, 1/8);
                // see `remove()` for explanation why this wrap_copy() call is safe.
                self.wrap_copy(self.to_wrapped_index(index), self.to_wrapped_index(index + 1), k);
                //@ close_ref_VecDeque(r2b);
                //@ close_ref_VecDeque(r2a);
                //@ assert raw_vec::buf_mem(alloc_id.lft, ptr1, cap1, ?slots1);
                //@ end_lifetime(k2);
                //@ end_share_VecDeque(self);
                //@ open_points_to(self);
                self.len += 1;
                //@ let self1 = *self;
                //@ close_points_to(self);
                //@ open VecDeque_(t, ?self_m, alloc_id, ptr1, cap1, head1, dlen);
                //@ close VecDeque_(t, self1, alloc_id, ptr1, cap1, head1, dlen + 1);
                //@ buf_mem_extract_slot(alloc_id.lft, ptr1, cap1, w_v);
                //@ let k3 = begin_lifetime();
                //@ share_VecDeque(k3, self);
                //@ let r3 = precreate_ref(self);
                //@ open_ref_VecDeque_at(k3, r3, 1/4);
                self.buffer_write(self.to_wrapped_index(index), value)
            };
            //@ close_ref_VecDeque(r3);
            //@ end_lifetime(k3);
            //@ end_share_VecDeque(self);
            //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
            //@ finish_elem_full_borrow('a, klong, t, self, ptr1 + w_v, w_v, index, nth(w_v, slots1), take(index, elems), drop(index, elems));
            res
        } else {
            //@ let k2 = begin_lifetime();
            //@ share_VecDeque(k2, self);
            //@ open VecDeque_share_(k2, t, self, alloc_id, ptr1, cap1, head1, dlen);
            //@ open_frac_borrow(k2, VecDeque_frac_borrow_content(self, head1, dlen), 1/4);
            //@ open [?fh2]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen)();
            let old_head = self.head;
            let new_head = {
                //@ let r2a = precreate_ref(self);
                //@ open_ref_VecDeque_at(k2, r2a, 1/4);
                let nh = self.wrap_sub(self.head, 1);
                //@ close_ref_VecDeque(r2a);
                nh
            };
            //@ close [fh2]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen)();
            //@ close_frac_borrow(fh2, VecDeque_frac_borrow_content(self, head1, dlen));
            //@ end_lifetime(k2);
            //@ end_share_VecDeque(self);
            //@ open_points_to(self);
            self.head = new_head;
            //@ let self_h = *self;
            //@ close_points_to(self);
            //@ open VecDeque_(t, ?self_m1, alloc_id, ptr1, cap1, head1, dlen);
            //@ close VecDeque_(t, self_h, alloc_id, ptr1, cap1, new_head.0, dlen);
            //@ let k3 = begin_lifetime();
            //@ share_VecDeque(k3, self);
            //@ open VecDeque_share_(k3, t, self, alloc_id, ptr1, cap1, new_head.0, dlen);
            //@ open_frac_borrow(k3, VecDeque_frac_borrow_content(self, new_head.0, dlen), 1/4);
            //@ open [?fh3]VecDeque_frac_borrow_content::<T, A>(self, new_head.0, dlen)();
            //@ let w_v = wrap_add_val(new_head.0, index, cap1);
            // ignore-tidy-undocumented-unsafe
            let res = unsafe {
                //@ let keep_s = wrap_idx_val(head1 + index, cap1);
                //@ close wrap_copy_keep(k3, keep_s, k);
                /*@ if std::mem::size_of::<T>() != 0 {
                    close ring_disjoint_pred(cap1, keep_s, k, old_head.0, index);
                    close ring_disjoint_pred(cap1, keep_s, k, new_head.0, index);
                } @*/
                self.wrap_copy(old_head, self.head, index);
                //@ assert raw_vec::buf_mem(alloc_id.lft, ptr1, cap1, ?slots1);
                //@ close [fh3]VecDeque_frac_borrow_content::<T, A>(self, new_head.0, dlen)();
                //@ close_frac_borrow(fh3, VecDeque_frac_borrow_content(self, new_head.0, dlen));
                //@ end_lifetime(k3);
                //@ end_share_VecDeque(self);
                //@ open_points_to(self);
                self.len += 1;
                //@ let self1 = *self;
                //@ close_points_to(self);
                //@ open VecDeque_(t, ?self_m2, alloc_id, ptr1, cap1, new_head.0, dlen);
                //@ close VecDeque_(t, self1, alloc_id, ptr1, cap1, new_head.0, dlen + 1);
                //@ buf_mem_extract_slot(alloc_id.lft, ptr1, cap1, w_v);
                //@ let k4 = begin_lifetime();
                //@ share_VecDeque(k4, self);
                //@ let r4 = precreate_ref(self);
                //@ open_ref_VecDeque_at(k4, r4, 1/4);
                self.buffer_write(self.to_wrapped_index(index), value)
            };
            //@ close_ref_VecDeque(r4);
            //@ end_lifetime(k4);
            //@ end_share_VecDeque(self);
            //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);
            //@ finish_elem_full_borrow('a, klong, t, self, ptr1 + w_v, w_v, index, nth(w_v, slots1), take(index, elems), drop(index, elems));
            res
        }
    }

    /// Removes and returns the element at `index` from the deque.
    /// Whichever end is closer to the removal point will be moved to make
    /// room, and all the affected elements will be moved to new positions.
    /// Returns `None` if `index` is out of bounds.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back('a');
    /// buf.push_back('b');
    /// buf.push_back('c');
    /// assert_eq!(buf, ['a', 'b', 'c']);
    ///
    /// assert_eq!(buf.remove(1), Some('b'));
    /// assert_eq!(buf, ['a', 'c']);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_confusables("delete", "take")]
    pub fn remove(&mut self, index: usize) -> Option<T>
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ptr, cap, ?head1, if dlen <= index { dlen } else { dlen - 1 }) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head1, if dlen <= index { dlen } else { dlen - 1 },
            if dlen <= index { elems } else { append(take(index, elems), drop(index + 1, elems)) }) &*&
        <std::option::Option<T>>.own(t, result);
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ open_points_to(self);
        let oob = self.len <= index;
        //@ close_points_to(self);
        if oob {
            let res = None;
            //@ close <std::option::Option<T>>.own(t, res);
            return res;
        }

        //@ let k0 = begin_lifetime();
        //@ share_VecDeque(k0, self);
        let wrapped_idx = {
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k0, r0, 1/4);
            let w = self.to_wrapped_index(index);
            //@ close_ref_VecDeque(r0);
            w
        };

        //@ open ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, elems);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
        //@ raw_vec::buf_mem_inv();
        /*@ {
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            all_eq_rv_to_all_eq(slots0, z);
            ring_valid_to_all_eq_elems(slots0, cap, head, dlen, elems, z);
            all_eq_nth(slots0, z, wrapped_idx.0);
            length_map_eq(some, elems);
            all_eq_nth(map(some, elems), z, index);
            nth_map_eq(index, some, elems);
        } else {
            ring_slots_extract_elem(slots0, cap, head, dlen, elems, index);
        }
        } @*/
        //@ let wi = wrapped_idx.0;
        //@ buf_mem_extract_slot(alloc_id.lft, ptr, cap, wi);
        //@ close points_to_at_lft(alloc_id.lft, ptr + wi, nth(index, elems));
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_alloc = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        // ignore-tidy-undocumented-unsafe
        let elem = unsafe {
            let v = self.buffer_read(wrapped_idx);
            //@ foreach_split_at(own::<T>(t), elems, index);
            //@ open own::<T>(t)(nth(index, elems));
            //@ close <std::option::Option<T>>.own(t, std::option::Option::Some(v));
            Some(v)
        };
        //@ remove_replace_slot_and_hide(alloc_id.lft, ptr, cap, wi, head, index, dlen, slots0, elems);

        //@ open VecDeque_share_(k0, t, self, alloc_id, ptr, cap, head, dlen);
        //@ open_frac_borrow(k0, VecDeque_frac_borrow_content(self, head, dlen), 1/4);
        //@ open [?fh0]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
        let k = self.len - index - 1;
        if k < index {
            // SAFETY: due to the nature of the if-condition, whichever wrap_copy gets called,
            // its length argument will be at most `self.len / 2`, so there can't be more than
            // one overlapping area.
            unsafe {
                //@ close wrap_copy_keep(k0, head, index);
                //@ if std::mem::size_of::<T>() != 0 { remove_disjoint_branch1(cap, head, index, dlen); }
                //@ let r1 = precreate_ref(self);
                //@ open_ref_VecDeque_at(k0, r1, 1/4);
                self.wrap_copy(self.wrap_add(wrapped_idx, 1), wrapped_idx, k);
                //@ close_ref_VecDeque(r1);
            };
            //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
            //@ close [fh0]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
            //@ close_frac_borrow(fh0, VecDeque_frac_borrow_content(self, head, dlen));
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            //@ open_points_to(self);
            self.len -= 1;
            //@ let self1 = *self;
            //@ close_points_to(self);
            //@ open VecDeque_(t, ?self_m, alloc_id, ptr, cap, head, dlen);
            //@ close VecDeque_(t, self1, alloc_id, ptr, cap, head, dlen - 1);
            /*@ {
            if std::mem::size_of::<T>() == 0 {
                raw_vec::buf_mem_inv();
                all_eq_rv_to_all_eq(slots1, of_u8s_::<T>(nil));
                remove_post_ring_valid_zst(slots1, cap, head, index, dlen, elems, of_u8s_::<T>(nil));
            } else {
                remove_post_ring_valid(slots1, cap, head, index, dlen, elems);
            }
            foreach_append_all(own::<T>(t), take(index, elems), drop(index + 1, elems));
            close ring_buf(alloc_id.lft, t, ptr, cap, head, dlen - 1, append(take(index, elems), drop(index + 1, elems)));
            } @*/
        } else {
            let old_head = self.head;
            let new_head = {
                //@ let r1 = precreate_ref(self);
                //@ open_ref_VecDeque_at(k0, r1, 1/4);
                let nh = self.to_wrapped_index(1);
                //@ close_ref_VecDeque(r1);
                nh
            };
            //@ close [fh0]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
            //@ close_frac_borrow(fh0, VecDeque_frac_borrow_content(self, head, dlen));
            //@ end_lifetime(k0);
            //@ end_share_VecDeque(self);
            //@ open_points_to(self);
            self.head = new_head;
            //@ let self_h = *self;
            //@ close_points_to(self);
            //@ open VecDeque_(t, ?self_m1, alloc_id, ptr, cap, head, dlen);
            //@ close VecDeque_(t, self_h, alloc_id, ptr, cap, new_head.0, dlen);
            //@ let k1 = begin_lifetime();
            //@ share_VecDeque(k1, self);
            //@ open VecDeque_share_(k1, t, self, alloc_id, ptr, cap, new_head.0, dlen);
            //@ open_frac_borrow(k1, VecDeque_frac_borrow_content(self, new_head.0, dlen), 1/4);
            //@ open [?fh1]VecDeque_frac_borrow_content::<T, A>(self, new_head.0, dlen)();
            // ignore-tidy-undocumented-unsafe
            unsafe {
                //@ let keep_s = wrap_idx_val(head + index + 1, cap);
                //@ close wrap_copy_keep(k1, keep_s, k);
                //@ if std::mem::size_of::<T>() != 0 { remove_disjoint_branch2(cap, head, index, dlen); }
                self.wrap_copy(old_head, self.head, index);
            };
            //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
            //@ close [fh1]VecDeque_frac_borrow_content::<T, A>(self, new_head.0, dlen)();
            //@ close_frac_borrow(fh1, VecDeque_frac_borrow_content(self, new_head.0, dlen));
            //@ end_lifetime(k1);
            //@ end_share_VecDeque(self);
            //@ open_points_to(self);
            self.len -= 1;
            //@ let self1 = *self;
            //@ close_points_to(self);
            //@ open VecDeque_(t, ?self_m2, alloc_id, ptr, cap, new_head.0, dlen);
            //@ close VecDeque_(t, self1, alloc_id, ptr, cap, new_head.0, dlen - 1);
            /*@ {
            if std::mem::size_of::<T>() == 0 {
                raw_vec::buf_mem_inv();
                all_eq_rv_to_all_eq(slots1, of_u8s_::<T>(nil));
                remove_post_ring_valid_zst(slots1, cap, new_head.0, index, dlen, elems, of_u8s_::<T>(nil));
            } else {
                remove_post_ring_valid(slots1, cap, new_head.0, index, dlen, elems);
            }
            foreach_append_all(own::<T>(t), take(index, elems), drop(index + 1, elems));
            close ring_buf(alloc_id.lft, t, ptr, cap, new_head.0, dlen - 1, append(take(index, elems), drop(index + 1, elems)));
            } @*/
        }
        //@ lifetime_token_trade_back(q_alloc, alloc_id.lft);

        elem
    }

    /// Splits the deque into two at the given index.
    ///
    /// Returns a newly allocated `VecDeque`. `self` contains elements `[0, at)`,
    /// and the returned deque contains elements `[at, len)`.
    ///
    /// Note that the capacity of `self` does not change.
    ///
    /// Element at index 0 is the front of the queue.
    ///
    /// # Panics
    ///
    /// Panics if `at > len`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<_> = ['a', 'b', 'c'].into();
    /// let buf2 = buf.split_off(1);
    /// assert_eq!(buf, ['a']);
    /// assert_eq!(buf2, ['b', 'c']);
    /// ```
    #[inline]
    #[must_use = "use `.truncate()` if you don't need the other half"]
    #[stable(feature = "split_off", since = "1.4.0")]
    pub fn split_off(&mut self, at: usize) -> Self
    where
        A: Clone,
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self1) &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, result);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, self0);
        //@ VecDeque_inv2();
        //@ assert VecDeque_(t, self0, ?aid, ?ptr, ?cap, ?head, ?dlen) &*& ring_buf(aid.lft, t, ptr, cap, head, dlen, ?elems);
        //@ open_points_to(self);
        let len = self.len;
        //@ produce_limits(len);
        //@ close_points_to(self);
        assert!(at <= len, "`at` out of bounds");

        let other_len = len - at;
        //@ let k_a = begin_lifetime();
        //@ share_VecDeque(k_a, self);
        let alloc_clone;
        {
            //@ let_lft 'a = k_a;
            //@ let ra = precreate_ref(self);
            //@ open_ref_VecDeque_with_alloc_at(k_a, ra, 1/4);
            let a_ref = self.allocator();
            //@ close_ref_VecDeque(ra);
            alloc_clone = unsafe { Allocator_clone__VeriFast_wrapper/*@::<A, 'a>@*/(a_ref) };
        }
        //@ end_lifetime(k_a);
        //@ end_share_VecDeque(self);
        let mut other = VecDeque::with_capacity_in(other_len, alloc_clone);
        //@ open VecDeque_(t, ?self_m, aid, ptr, cap, head, dlen);
        //@ open ring_buf::<T>(aid.lft, t, ptr, cap, head, dlen, elems);
        //@ raw_vec::buf_mem_inv();
        //@ assert VecDeque_(t, ?other0, ?o_aid, ?o_ptr, ?o_cap, 0, 0) &*& ring_buf(o_aid.lft, t, o_ptr, o_cap, 0, 0, nil);
        //@ VecDeque_inv2();
        //@ close ring_buf::<T>(aid.lft, t, ptr, cap, head, dlen, elems);
        //@ close VecDeque_(t, self_m, aid, ptr, cap, head, dlen);

        //@ let k_s = begin_lifetime();
        //@ share_VecDeque(k_s, self);
        let (first_half, second_half);
        {
            //@ let_lft 's = k_s;
            //@ let rs = precreate_ref(self);
            //@ open_ref_VecDeque_at(k_s, rs, 1/4);
            //@ close as_slices_pre::<T, A>(true, false, 's, t, rs, aid, ptr, cap, head, dlen);
            (first_half, second_half) = self.as_slices/*@::<T, A, 's>@*/();
            //@ close_ref_VecDeque(rs);
        }
        //@ end_lifetime(k_s);
        //@ end_share_VecDeque(self);
        //@ open as_slices_post::<T>(true, false, k_s, t, ptr, cap, head, dlen, first_half, second_half);
        let first_len = first_half.len();
        let second_len = second_half.len();

        //@ ring_buf_to_slices::<T>(aid.lft, t, ptr, cap, head, dlen);
        //@ open ring_slices::<T>(aid.lft, ptr, cap, head, dlen, ?vf, ?vb);
        //@ close stash_ring_uninit::<T>(aid.lft, ptr, cap, head, dlen);
        //@ open ring_buf::<T>(o_aid.lft, t, o_ptr, o_cap, 0, 0, nil);
        //@ open foreach(nil, own::<T>(t));
        /*@ {
        open raw_vec::buf_mem::<T>(o_aid.lft, o_ptr, o_cap, _);
        if std::mem::size_of::<T>() == 0 {
            close array_at_lft_::<u8>(o_aid.lft, o_ptr as *u8, 0, nil);
            u8s_at_lft__to_array_at_lft_::<T>(o_ptr, other_len);
        } else {
            array_at_lft__split(o_ptr, other_len);
            close stash_array_::<T>(o_aid.lft, o_ptr + other_len, o_cap - other_len);
        }
        } @*/
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), aid.lft);
        //@ let q_all = lifetime_token_trade(func_lft, 1/2, aid.lft);
        //@ let k_o = begin_lifetime();
        //@ close_points_to(&other.head);
        //@ close_points_to(&other);
        //@ share_VecDeque(k_o, &other);

        // ignore-tidy-undocumented-unsafe
        unsafe {
            if at < first_len {
                // `at` lies in the first half.
                let amount_in_first = first_len - at;

                //@ if !(head <= cap - dlen) { close stash_array::<T>(aid.lft, ptr, second_len, vb); }
                //@ array_at_lft_split(ptr + head, at);
                //@ foreach_split(vf, own::<T>(t), at);
                //@ ptr_add_assoc(ptr, head, at);
                //@ array_at_lft__split(o_ptr, amount_in_first);
                //@ close stash_array_::<T>(o_aid.lft, o_ptr + amount_in_first, second_len);
                //@ open_array_at_lft(ptr + head + at, q_all/2);
                //@ open_array_at_lft_(o_ptr, q_all/2);
                ptr::copy_nonoverlapping(
                    first_half.as_ptr().add(at),
                    {
                        //@ let ro1 = precreate_ref(&other);
                        //@ open_ref_VecDeque_at(k_o, ro1, 1/4);
                        let o_p1 = other.ptr();
                        //@ close_ref_VecDeque(ro1);
                        o_p1
                    },
                    amount_in_first,
                );
                //@ array_to_array_(ptr + head + at);
                //@ close_array_at_lft_(ptr + head + at);
                //@ close stash_array_::<T>(aid.lft, ptr + head + at, amount_in_first);
                //@ close_array_at_lft(o_ptr);
                //@ close stash_array::<T>(o_aid.lft, o_ptr, amount_in_first, drop(at, vf));

                //@ if head <= cap - dlen { close array_at_lft::<T>(aid.lft, ptr, 0, nil); } else { open stash_array::<T>(aid.lft, ptr, second_len, vb); }
                //@ close stash_array::<T>(aid.lft, ptr + head, at, take(at, vf));
                //@ open stash_array_::<T>(o_aid.lft, o_ptr + amount_in_first, second_len);
                //@ open_array_at_lft(ptr, q_all/2);
                //@ open_array_at_lft_(o_ptr + amount_in_first, q_all/2);
                // just take all of the second half.
                ptr::copy_nonoverlapping(
                    second_half.as_ptr(),
                    {
                        //@ let ro2 = precreate_ref(&other);
                        //@ open_ref_VecDeque_at(k_o, ro2, 1/4);
                        let o_p2 = other.ptr();
                        //@ close_ref_VecDeque(ro2);
                        o_p2
                    }.add(amount_in_first),
                    second_len,
                );
                //@ array_to_array_(ptr);
                //@ close_array_at_lft_(ptr);
                //@ close_array_at_lft(o_ptr + amount_in_first);
                //@ open stash_array_::<T>(aid.lft, ptr + head + at, amount_in_first);
                //@ open stash_array::<T>(o_aid.lft, o_ptr, amount_in_first, drop(at, vf));
                //@ array_at_lft_join(o_ptr);
                //@ open stash_array::<T>(aid.lft, ptr + head, at, take(at, vf));
                //@ foreach_append(drop(at, vf), vb);
            } else {
                // `at` lies in the second half, need to factor in the elements we skipped
                // in the first half.
                let offset = at - first_len;
                let amount_in_second = second_len - offset;
                //@ close stash_array::<T>(aid.lft, ptr + head, first_len, vf);
                //@ if head <= cap - dlen { close array_at_lft::<T>(aid.lft, ptr, 0, nil); }
                //@ array_at_lft_split(ptr, offset);
                //@ close stash_array::<T>(aid.lft, ptr, offset, take(offset, vb));
                //@ foreach_split(vb, own::<T>(t), offset);
                //@ open_array_at_lft(ptr + offset, q_all/2);
                //@ open_array_at_lft_(o_ptr, q_all/2);
                ptr::copy_nonoverlapping(
                    second_half.as_ptr().add(offset),
                    {
                        //@ let ro3 = precreate_ref(&other);
                        //@ open_ref_VecDeque_at(k_o, ro3, 1/4);
                        let o_p3 = other.ptr();
                        //@ close_ref_VecDeque(ro3);
                        o_p3
                    },
                    amount_in_second,
                );
                //@ array_to_array_(ptr + offset);
                //@ close_array_at_lft_(ptr + offset);
                //@ close_array_at_lft(o_ptr);
                //@ open stash_array::<T>(aid.lft, ptr, offset, take(offset, vb));
                //@ if head <= cap - dlen { open array_at_lft::<T>(aid.lft, ptr, 0, _); open array_at_lft_::<T>(aid.lft, ptr, 0, _); }
                //@ open stash_array::<T>(aid.lft, ptr + head, first_len, vf);
            }
        }
        //@ end_lifetime(k_o);
        //@ end_share_VecDeque(&other);
        //@ lifetime_token_trade_back(q_all, aid.lft);

        // Cleanup where the ends of the buffers are
        //@ open_points_to(self);
        self.len = at;
        //@ let self1 = *self;
        //@ close_points_to(self);
        //@ open_points_to(&other);
        other.len = other_len;
        //@ close_points_to(&other.buf);
        //@ assert (*(&other)).head |-> ?oh1 &*& (*(&other)).len |-> ?ol1 &*& (*(&other)).buf |-> ?ob1;
        //@ let other1 = collections::vec_deque::VecDeque::<T, A> { head: oh1, len: ol1, buf: ob1 };
        //@ open_points_to(&other.buf);
        //@ open_points_to(&other.head);
        /*@ {
        open stash_ring_uninit::<T>(aid.lft, ptr, cap, head, dlen);
        // Reassemble self
        if at < first_len {
            if std::mem::size_of::<T>() == 0 {
                zst_array_at_lft__consume::<T>(aid.lft, ptr + head + at, first_len - at);
                zst_array_at_lft__consume::<T>(aid.lft, ptr, second_len);
            } else if head <= cap - dlen {
                open array_at_lft_::<T>(aid.lft, ptr, 0, _);
                ptr_add_assoc(ptr, head + at, dlen - at);
                array_at_lft__join(ptr + head + at);
            } else {
                array_at_lft__join(ptr);
            }
            close foreach(nil, own::<T>(t));
            close ring_slices::<T>(aid.lft, ptr, cap, head, at, take(at, vf), nil);
            ring_slices_to_buf::<T>(aid.lft, t, ptr, cap, head, at);
        } else {
            if head <= cap - dlen {
                close ring_slices::<T>(aid.lft, ptr, cap, head, at, vf, nil);
                ring_slices_to_buf::<T>(aid.lft, t, ptr, cap, head, at);
            } else {
                let off2 = at - first_len;
                if std::mem::size_of::<T>() == 0 {
                    zst_array_at_lft__consume::<T>(aid.lft, ptr + off2, second_len - off2);
                } else if off2 == second_len {
                    open array_at_lft_::<T>(aid.lft, ptr + off2, 0, _);
                } else {
                    ptr_add_assoc(ptr, off2, second_len - off2);
                    array_at_lft__join(ptr + off2);
                }
                if off2 == 0 {
                    open array_at_lft::<T>(aid.lft, ptr, 0, _);
                    open foreach(nil, own::<T>(t));
                    if std::mem::size_of::<T>() != 0 {
                        close array_at_lft_::<T>(aid.lft, ptr + head + first_len, 0, nil);
                    }
                    close foreach(nil, own::<T>(t));
                    close ring_slices::<T>(aid.lft, ptr, cap, head, at, vf, nil);
                    ring_slices_to_buf::<T>(aid.lft, t, ptr, cap, head, at);
                } else {
                    close ring_slices::<T>(aid.lft, ptr, cap, head, at, vf, take(off2, vb));
                    ring_slices_to_buf::<T>(aid.lft, t, ptr, cap, head, at);
                }
            }
        }
        open VecDeque_(t, _, aid, ptr, cap, head, dlen);
        close VecDeque_(t, self1, aid, ptr, cap, head, at);
        close collections::vec_deque::VecDeque_own::<T, A>(t, self1);

        // Reassemble other
        assert array_at_lft::<T>(o_aid.lft, o_ptr, other_len, ?o_elems);
        if std::mem::size_of::<T>() != 0 {
            open stash_array_::<T>(o_aid.lft, o_ptr + other_len, o_cap - other_len);
            close array_at_lft_::<T>(o_aid.lft, o_ptr, 0, nil);
        }
        close foreach(nil, own::<T>(t));
        close ring_slices::<T>(o_aid.lft, o_ptr, o_cap, 0, other_len, o_elems, nil);
        ring_slices_to_buf::<T>(o_aid.lft, t, o_ptr, o_cap, 0, other_len);
        open VecDeque_(t, _, o_aid, o_ptr, o_cap, 0, 0);
        close VecDeque_(t, other1, o_aid, o_ptr, o_cap, 0, other_len);
        close collections::vec_deque::VecDeque_own::<T, A>(t, other1);
        } @*/

        other
    }

    /// Moves all the elements of `other` into `self`, leaving `other` empty.
    ///
    /// # Panics
    ///
    /// Panics if the new number of elements in self overflows a `usize`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<_> = [1, 2].into();
    /// let mut buf2: VecDeque<_> = [3, 4].into();
    /// buf.append(&mut buf2);
    /// assert_eq!(buf, [1, 2, 3, 4]);
    /// assert_eq!(buf2, []);
    /// ```
    #[inline]
    #[stable(feature = "append", since = "1.4.0")]
    pub fn append(&mut self, other: &mut Self)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self0) &*&
        *other |-> ?other0 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, other0);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self1) &*&
        *other |-> ?other1 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, other1);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, self0);
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, other0);
        //@ assert VecDeque_(t, self0, ?aid, ?ptr, ?cap, ?head, ?dlen) &*& ring_buf(aid.lft, t, ptr, cap, head, dlen, ?elems0);
        //@ assert VecDeque_(t, other0, ?o_aid, ?o_ptr, ?o_cap, ?o_head, ?o_len) &*& ring_buf(o_aid.lft, t, o_ptr, o_cap, o_head, o_len, ?o_elems0);
        if T::IS_ZST {
            //@ open VecDeque_(t, other0, o_aid, o_ptr, o_cap, o_head, o_len);
            //@ VecDeque_inv2();
            //@ close VecDeque_(t, other0, o_aid, o_ptr, o_cap, o_head, o_len);
            //@ open VecDeque_(t, self0, aid, ptr, cap, head, dlen);
            //@ VecDeque_inv2();
            //@ close VecDeque_(t, self0, aid, ptr, cap, head, dlen);
            //@ open_points_to(self);
            //@ open_points_to(other);
            let new_len = unsafe { Option_expect_usize__VeriFast_wrapper(self.len.checked_add(other.len), "capacity overflow") };
            //@ produce_limits(new_len);
            self.len = new_len;
            other.len = 0;
            other.head = WrappedIndex::zero();
            //@ let self1 = *self;
            //@ let other1 = *other;
            //@ close_points_to(self);
            //@ close_points_to(other);
            /*@ {
            open ring_buf(aid.lft, t, ptr, cap, head, dlen, elems0);
            open ring_buf(o_aid.lft, t, o_ptr, o_cap, o_head, o_len, o_elems0);
            assert raw_vec::buf_mem(aid.lft, ptr, cap, ?s_slots);
            assert raw_vec::buf_mem(o_aid.lft, o_ptr, o_cap, ?o_slots);
            let z = of_u8s_::<T>(nil);
            open raw_vec::buf_mem(aid.lft, ptr, cap, s_slots);
            all_eq_rv_to_all_eq(s_slots, z);
            close raw_vec::buf_mem(aid.lft, ptr, cap, s_slots);
            open raw_vec::buf_mem(o_aid.lft, o_ptr, o_cap, o_slots);
            all_eq_rv_to_all_eq(o_slots, z);
            close raw_vec::buf_mem(o_aid.lft, o_ptr, o_cap, o_slots);
            ring_valid_to_all_eq_elems(s_slots, cap, head, dlen, elems0, z);
            ring_valid_to_all_eq_elems(o_slots, o_cap, o_head, o_len, o_elems0, z);
            all_eq_append(map(some, elems0), map(some, o_elems0), z);
            map_append_eq(some, elems0, o_elems0);
            length_append(elems0, o_elems0);
            foreach_append(elems0, o_elems0);
            zst_ring_valid_from_all_eq(s_slots, cap, head, new_len, append(elems0, o_elems0), z);
            close ring_buf(aid.lft, t, ptr, cap, head, new_len, append(elems0, o_elems0));
            open VecDeque_(t, self0, aid, ptr, cap, head, dlen);
            close VecDeque_(t, self1, aid, ptr, cap, head, new_len);
            close collections::vec_deque::VecDeque_own::<T, A>(t, self1);

            close foreach(nil, own::<T>(t));
            close ring_buf(o_aid.lft, t, o_ptr, o_cap, 0, 0, nil);
            open VecDeque_(t, other0, o_aid, o_ptr, o_cap, o_head, o_len);
            close VecDeque_(t, other1, o_aid, o_ptr, o_cap, 0, 0);
            close collections::vec_deque::VecDeque_own::<T, A>(t, other1);
            } @*/
            return;
        }

        self.reserve({
            //@ open_points_to(other);
            let add_len = other.len;
            //@ close_points_to(other);
            add_len
        });
        //@ open VecDeque_(t, other0, o_aid, o_ptr, o_cap, o_head, o_len);
        //@ VecDeque_inv2();
        //@ close VecDeque_(t, other0, o_aid, o_ptr, o_cap, o_head, o_len);
        //@ assert *self |-> ?self_r &*& VecDeque_(t, self_r, ?aid1, ?ptr1, ?cap1, ?head1, ?dlen1) &*& ring_buf(aid1.lft, t, ptr1, cap1, head1, dlen1, ?elems1);
        //@ open VecDeque_(t, self_r, aid1, ptr1, cap1, head1, dlen1);
        //@ VecDeque_inv2();
        //@ close VecDeque_(t, self_r, aid1, ptr1, cap1, head1, dlen1);
        //@ open ring_buf::<T>(o_aid.lft, t, o_ptr, o_cap, o_head, o_len, o_elems0);
        //@ raw_vec::buf_mem_inv();
        //@ close ring_buf::<T>(o_aid.lft, t, o_ptr, o_cap, o_head, o_len, o_elems0);
        //@ let k_o = begin_lifetime();
        //@ share_VecDeque(k_o, other);
        let (left, right);
        {
            //@ let_lft 'o = k_o;
            //@ let ro = precreate_ref(other);
            //@ open_ref_VecDeque_at(k_o, ro, 1/4);
            //@ close as_slices_pre::<T, A>(true, false, 'o, t, ro, o_aid, o_ptr, o_cap, o_head, o_len);
            (left, right) = other.as_slices/*@::<T, A, 'o>@*/();
            //@ close_ref_VecDeque(ro);
        }
        //@ end_lifetime(k_o);
        //@ end_share_VecDeque(other);
        //@ open as_slices_post::<T>(true, false, k_o, t, o_ptr, o_cap, o_head, o_len, left, right);
        //@ VecDeque_inv2();
        //@ ring_buf_to_slices::<T>(o_aid.lft, t, o_ptr, o_cap, o_head, o_len);
        //@ open ring_slices::<T>(o_aid.lft, o_ptr, o_cap, o_head, o_len, ?vf, ?vb);
        //@ open ring_buf::<T>(aid1.lft, t, ptr1, cap1, head1, dlen1, elems1);
        //@ assert raw_vec::buf_mem(aid1.lft, ptr1, cap1, ?s_slots0);
        //@ raw_vec::buf_mem_inv();
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), aid1.lft);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), o_aid.lft);
        //@ let q1 = lifetime_token_trade(func_lft, 1/4, aid1.lft);
        //@ let q2 = lifetime_token_trade(func_lft, 1/4, o_aid.lft);
        /*@ {
        if o_len == 0 {
            open array_at_lft::<T>(o_aid.lft, o_ptr + o_head, 0, vf);
            close array_at_lft_::<T>(o_aid.lft, o_ptr + o_head, 0, nil);
            close array_at_lft::<T>(o_aid.lft, o_ptr, 0, nil);
            close array_at_lft::<T>(o_aid.lft, o_ptr, 0, nil);
        } else if o_head <= o_cap - o_len {
            close array_at_lft::<T>(o_aid.lft, o_ptr, 0, nil);
        }
        } @*/
        //@ open_array_at_lft(strip_pointer_metadata(left as pointer) as *T, q2/2);
        //@ open_array_at_lft(strip_pointer_metadata(right as pointer) as *T, q2/2);
        //@ let k_s = begin_lifetime();
        //@ share_VecDeque(k_s, self);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ open VecDeque_share_(k_s, t, self, aid1, ptr1, cap1, head1, dlen1);
            //@ open_frac_borrow(k_s, VecDeque_frac_borrow_content(self, head1, dlen1), 1/4);
            //@ open [?fs1]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen1)();
            //@ let rs1 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k_s, rs1, 1/4);
            //@ close exists::<pair<usize, list<T>>>(pair(dlen1, elems1));
            append_copy_one__VeriFast_wrapper(self, self.to_wrapped_index(self.len), left);
            //@ close_ref_VecDeque(rs1);
            //@ close [fs1]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen1)();
            //@ close_frac_borrow(fs1, VecDeque_frac_borrow_content(self, head1, dlen1));
            //@ length_append(elems1, vf);
            //@ open_frac_borrow(k_s, VecDeque_frac_borrow_content(self, head1, dlen1), 1/4);
            //@ open [?fs2]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen1)();
            //@ let rs2 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k_s, rs2, 1/4);
            //@ close exists::<pair<usize, list<T>>>(pair(dlen1 + left.len(), append(elems1, vf)));
            // no overflow, because self.capacity() >= old_cap + left.len() >= self.len + left.len()
            append_copy_one__VeriFast_wrapper(self, self.to_wrapped_index(self.len + left.len()), right);
            //@ close_ref_VecDeque(rs2);
            //@ close [fs2]VecDeque_frac_borrow_content::<T, A>(self, head1, dlen1)();
            //@ close_frac_borrow(fs2, VecDeque_frac_borrow_content(self, head1, dlen1));
        }
        //@ assert raw_vec::buf_mem(aid1.lft, ptr1, cap1, ?s_slots2);
        //@ end_lifetime(k_s);
        //@ end_share_VecDeque(self);
        //@ array_to_array_(strip_pointer_metadata(left as pointer) as *T);
        //@ close_array_at_lft_(strip_pointer_metadata(left as pointer) as *T);
        //@ array_to_array_(strip_pointer_metadata(right as pointer) as *T);
        //@ close_array_at_lft_(strip_pointer_metadata(right as pointer) as *T);
        //@ lifetime_token_trade_back(q2, o_aid.lft);
        //@ lifetime_token_trade_back(q1, aid1.lft);
        // SAFETY: Update pointers after copying to avoid leaving doppelganger
        // in case of panics.
        //@ open_points_to(self);
        //@ open_points_to(other);
        self.len += other.len;
        // Now that we own its values, forget everything in `other`.
        other.len = 0;
        other.head = WrappedIndex::zero();
        //@ let self1 = *self;
        //@ let other1 = *other;
        //@ close_points_to(self);
        //@ close_points_to(other);
        /*@ {
        foreach_append(elems1, vf);
        foreach_append(append(elems1, vf), vb);
        close ring_buf(aid1.lft, t, ptr1, cap1, head1, dlen1 + o_len, append(append(elems1, vf), vb));
        open VecDeque_(t, _, aid1, ptr1, cap1, head1, dlen1);
        close VecDeque_(t, self1, aid1, ptr1, cap1, head1, dlen1 + o_len);
        close collections::vec_deque::VecDeque_own::<T, A>(t, self1);

        if o_len == 0 {
            open array_at_lft_::<T>(o_aid.lft, o_ptr, 0, _);
            open array_at_lft_::<T>(o_aid.lft, o_ptr, 0, _);
            open array_at_lft_::<T>(o_aid.lft, o_ptr + o_head, 0, _);
            array_at_lft__join(o_ptr);
        } else if o_head <= o_cap - o_len {
            open array_at_lft_::<T>(o_aid.lft, o_ptr, 0, _);
            ptr_add_assoc(o_ptr, o_head, o_len);
            array_at_lft__join(o_ptr + o_head);
            array_at_lft__join(o_ptr);
        } else {
            let otl = o_len - (o_cap - o_head);
            ptr_add_assoc(o_ptr, otl, o_head - otl);
            array_at_lft__join(o_ptr + otl);
            array_at_lft__join(o_ptr);
        }
        array_at_lft__inv();
        close raw_vec::buf_mem(o_aid.lft, o_ptr, o_cap, _);
        close foreach(nil, own::<T>(t));
        close ring_buf(o_aid.lft, t, o_ptr, o_cap, 0, 0, nil);
        open VecDeque_(t, _, o_aid, o_ptr, o_cap, o_head, o_len);
        close VecDeque_(t, other1, o_aid, o_ptr, o_cap, 0, 0);
        close collections::vec_deque::VecDeque_own::<T, A>(t, other1);
        } @*/
    }

    /// Retains only the elements specified by the predicate.
    ///
    /// In other words, remove all elements `e` for which `f(&e)` returns false.
    /// This method operates in place, visiting each element exactly once in the
    /// original order, and preserves the order of the retained elements.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.extend(1..5);
    /// buf.retain(|&x| x % 2 == 0);
    /// assert_eq!(buf, [2, 4]);
    /// ```
    ///
    /// Because the elements are visited exactly once in the original order,
    /// external state may be used to decide which elements to keep.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.extend(1..6);
    ///
    /// let keep = [false, true, true, false, true];
    /// let mut iter = keep.iter();
    /// buf.retain(|_| *iter.next().unwrap());
    /// assert_eq!(buf, [2, 3, 5]);
    /// ```
    #[stable(feature = "vec_deque_retain", since = "1.4.0")]
    pub fn retain<F>(&mut self, mut f: F)
    where
        F: FnMut(&T) -> bool,
    {
        self.retain_mut(|elem| f(elem));
    }

    /// Retains only the elements specified by the predicate.
    ///
    /// In other words, remove all elements `e` for which `f(&mut e)` returns false.
    /// This method operates in place, visiting each element exactly once in the
    /// original order, and preserves the order of the retained elements.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.extend(1..5);
    /// buf.retain_mut(|x| if *x % 2 == 0 {
    ///     *x += 1;
    ///     true
    /// } else {
    ///     false
    /// });
    /// assert_eq!(buf, [3, 5]);
    /// ```
    #[stable(feature = "vec_retain_mut", since = "1.61.0")]
    pub fn retain_mut<F>(&mut self, mut f: F)
    where
        F: FnMut(&mut T) -> bool,
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self0) &*&
        <F>.own(t, f);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        collections::vec_deque::VecDeque_own::<T, A>(t, self1);
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, self0);
        //@ VecDeque_inv2();
        //@ close collections::vec_deque::VecDeque_own::<T, A>(t, self0);
        //@ open_points_to(self);
        let len = self.len;
        //@ produce_limits(len);
        //@ close_points_to(self);
        let mut idx = 0;
        let mut cur = 0;

        // Stage 1: All values are retained.
        while cur < len {
            /*@
            inv thread_token(t) &*& t == currentThread &*&
                *self |-> ?s_cur &*&
                collections::vec_deque::VecDeque_own::<T, A>(t, s_cur) &*&
                *(&f) |-> ?f_cur &*& <F>.own(t, f_cur) &*&
                [1]lifetime_token(func_lft) &*&
                0 <= idx &*& idx <= cur &*& cur < len &*& len <= usize::MAX;
            @*/
            //@ let k_b2 = begin_lifetime();
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
            //@ borrow(k_b2, <VecDeque<T, A>>.full_borrow_content(t, self));
            let f_ptr: *mut F = &mut f;
            if !unsafe { call_pred__VeriFast_wrapper(f_ptr, &mut self[cur]) } {
                //@ end_lifetime(k_b2);
                //@ borrow_end(k_b2, <VecDeque<T, A>>.full_borrow_content(t, self));
                //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
                //@ open_points_to(&(*self).buf);
                //@ close_points_to(self);
                cur += 1;
                break;
            }
            //@ end_lifetime(k_b2);
            //@ borrow_end(k_b2, <VecDeque<T, A>>.full_borrow_content(t, self));
            //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            cur += 1;
            idx += 1;
        }
        // Stage 2: Swap retained value into current idx.
        while cur < len {
            /*@
            inv thread_token(t) &*& t == currentThread &*&
                *self |-> ?s_cur2 &*&
                collections::vec_deque::VecDeque_own::<T, A>(t, s_cur2) &*&
                *(&f) |-> ?f_cur2 &*& <F>.own(t, f_cur2) &*&
                [1]lifetime_token(func_lft) &*&
                0 <= idx &*& idx <= cur &*& cur < len &*& len <= usize::MAX;
            @*/
            //@ let k_b3 = begin_lifetime();
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
            //@ borrow(k_b3, <VecDeque<T, A>>.full_borrow_content(t, self));
            let f_ptr2: *mut F = &mut f;
            if !unsafe { call_pred__VeriFast_wrapper(f_ptr2, &mut self[cur]) } {
                //@ end_lifetime(k_b3);
                //@ borrow_end(k_b3, <VecDeque<T, A>>.full_borrow_content(t, self));
                //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
                //@ open_points_to(&(*self).buf);
                //@ close_points_to(self);
                cur += 1;
                continue;
            }
            //@ end_lifetime(k_b3);
            //@ borrow_end(k_b3, <VecDeque<T, A>>.full_borrow_content(t, self));
            //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);

            //@ open collections::vec_deque::VecDeque_own::<T, A>(t, *self);
            self.swap(idx, cur);
            //@ close collections::vec_deque::VecDeque_own::<T, A>(t, *self);
            cur += 1;
            idx += 1;
        }
        // Stage 3: Truncate all values after idx.
        if cur != idx {
            self.truncate(idx);
        }
    }

    // Double the buffer size. This method is inline(never), so we expect it to only
    // be called in cold paths.
    // This may panic or abort
    #[inline(never)]
    fn grow(&mut self)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr0, ?cap0, ?head0, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ?ptr1, ?cap1, ?head1, dlen) &*&
        ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems) &*&
        cap0 < cap1 &*& dlen < cap1;
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        if cfg!(debug_assertions) { //~allow_dead_code
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque(r0, 1/2);
            let full0 = self.is_full();
            //@ close_ref_VecDeque(r0);
            if !full0 {
                core::panicking::panic("assertion failed: self.is_full()");
            }
        }
        //@ let r1 = precreate_ref(self);
        //@ open_ref_VecDeque(r1, 1/2);
        let old_cap = self.capacity();
        //@ close_ref_VecDeque(r1);
        //@ end_lifetime(k1);
        //@ end_share_VecDeque(self);
        //@ open ring_buf(alloc_id.lft, t, ptr0, cap0, head0, dlen, elems);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr0, cap0, ?slots0);
        //@ open VecDeque_(t, ?self_m, alloc_id, ptr0, cap0, head0, dlen);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf);
        self.buf.grow_one();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ assert *self |-> ?self_g;
        //@ raw_vec::RawVec_inv2();
        //@ assert raw_vec::RawVec(t, self_g.buf, alloc_id, ?ptr1, ?cap1);
        //@ close VecDeque_(t, self_g, alloc_id, ptr1, cap1, head0, dlen);
        //@ VecDeque_inv2();
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let qa = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        //@ close exists(elems);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.handle_capacity_increase(old_cap);
        }
        //@ lifetime_token_trade_back(qa, alloc_id.lft);
        //@ assert VecDeque_(t, _, alloc_id, ptr1, cap1, ?head1, dlen);
        //@ close ring_buf(alloc_id.lft, t, ptr1, cap1, head1, dlen, elems);
        if cfg!(debug_assertions) { //~allow_dead_code
            //@ let k2 = begin_lifetime();
            //@ share_VecDeque(k2, self);
            //@ let r2 = precreate_ref(self);
            //@ open_ref_VecDeque_at(k2, r2, 1/2);
            let full1 = self.is_full();
            //@ close_ref_VecDeque(r2);
            //@ end_lifetime(k2);
            //@ end_share_VecDeque(self);
            if full1 {
                core::panicking::panic("assertion failed: !self.is_full()"); //~allow_dead_code
            }
        }
    }

    /// Modifies the deque in-place so that `len()` is equal to `new_len`,
    /// either by removing excess elements from the back or by appending
    /// elements generated by calling `generator` to the back.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(5);
    /// buf.push_back(10);
    /// buf.push_back(15);
    /// assert_eq!(buf, [5, 10, 15]);
    ///
    /// buf.resize_with(5, Default::default);
    /// assert_eq!(buf, [5, 10, 15, 0, 0]);
    ///
    /// buf.resize_with(2, || unreachable!());
    /// assert_eq!(buf, [5, 10]);
    ///
    /// let mut state = 100;
    /// buf.resize_with(5, || { state += 1; state });
    /// assert_eq!(buf, [5, 10, 101, 102, 103]);
    /// ```
    #[stable(feature = "vec_resize_with", since = "1.33.0")]
    pub fn resize_with(&mut self, new_len: usize, generator: impl FnMut() -> T) {
        let len = self.len;

        if new_len > len {
            self.extend(repeat_with(generator).take(new_len - len))
        } else {
            self.truncate(new_len);
        }
    }

    /// Rearranges the internal storage of this deque so it is one contiguous
    /// slice, which is then returned.
    ///
    /// This method does not allocate and does not change the order of the
    /// inserted elements. As it returns a mutable slice, this can be used to
    /// sort a deque.
    ///
    /// Once the internal storage is contiguous, the [`as_slices`] and
    /// [`as_mut_slices`] methods will return the entire contents of the
    /// deque in a single slice.
    ///
    /// [`as_slices`]: VecDeque::as_slices
    /// [`as_mut_slices`]: VecDeque::as_mut_slices
    ///
    /// # Examples
    ///
    /// Sorting the content of a deque.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::with_capacity(15);
    ///
    /// buf.push_back(2);
    /// buf.push_back(1);
    /// buf.push_front(3);
    ///
    /// // sorting the deque
    /// buf.make_contiguous().sort();
    /// assert_eq!(buf.as_slices(), (&[1, 2, 3] as &[_], &[] as &[_]));
    ///
    /// // sorting it in reverse order
    /// buf.make_contiguous().sort_by(|a, b| b.cmp(a));
    /// assert_eq!(buf.as_slices(), (&[3, 2, 1] as &[_], &[] as &[_]));
    /// ```
    ///
    /// Getting immutable access to the contiguous slice.
    ///
    /// ```rust
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    ///
    /// buf.push_back(2);
    /// buf.push_back(1);
    /// buf.push_front(3);
    ///
    /// buf.make_contiguous();
    /// if let (slice, &[]) = buf.as_slices() {
    ///     // we can now be sure that `slice` contains all elements of the deque,
    ///     // while still having immutable access to `buf`.
    ///     assert_eq!(buf.len(), slice.len());
    ///     assert_eq!(slice, &[3, 2, 1] as &[_]);
    /// }
    /// ```
    #[stable(feature = "deque_make_contiguous", since = "1.48.0")]
    pub fn make_contiguous<'a>(&'a mut self) -> &'a mut [T]
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        [?qa]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(t, self));
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token('a) &*&
        full_borrow('a, <[T]>.full_borrow_content(t, result));
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        //@ assume(lifetime_inclusion('a, lft_of_type::<A>()) == true); // Rust WF implied bound from &'a mut VecDeque<T, A> (cf. upstream VeriFast 26.10 vec/mod.rs:855)
        //@ let klong = open_full_borrow_strong('a, <VecDeque<T, A>>.full_borrow_content(t, self), qa/2);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ open collections::vec_deque::VecDeque_own::<T, A>(t, *self);
        //@ VecDeque_inv2();
        //@ assert *self |-> ?self0 &*& VecDeque_(t, self0, ?aid, ?ptr0, ?cap0, ?head0, ?dlen) &*& ring_buf(aid.lft, t, ptr0, cap0, head0, dlen, ?elems0);
        if T::IS_ZST {
            //@ open_points_to(self);
            self.head = WrappedIndex::zero();
            //@ let self_z = *self;
            //@ close_points_to(self);
            /*@ {
            open ring_buf(aid.lft, t, ptr0, cap0, head0, dlen, elems0);
            assert raw_vec::buf_mem(aid.lft, ptr0, cap0, ?z_slots);
            let z = of_u8s_::<T>(nil);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(z_slots, z);
            ring_valid_to_all_eq_elems(z_slots, cap0, head0, dlen, elems0, z);
            zst_ring_valid_from_all_eq(z_slots, cap0, 0, dlen, elems0, z);
            close ring_buf(aid.lft, t, ptr0, cap0, 0, dlen, elems0);
            open VecDeque_(t, self0, aid, ptr0, cap0, head0, dlen);
            close VecDeque_(t, self_z, aid, ptr0, cap0, 0, dlen);
            } @*/
        }
        //@ assert *self |-> ?self_c &*& VecDeque_(t, self_c, aid, ptr0, cap0, ?head_c, dlen);
        //@ let k_c = begin_lifetime();
        //@ share_VecDeque(k_c, self);
        //@ let rc = precreate_ref(self);
        //@ open_ref_VecDeque_at(k_c, rc, 1/4);
        let is_cont = self.is_contiguous();
        //@ close_ref_VecDeque(rc);

        if is_cont {
            //@ open VecDeque_share_(k_c, t, self, aid, ptr0, cap0, head_c, dlen);
            //@ open_frac_borrow(k_c, VecDeque_frac_borrow_content(self, head_c, dlen), 1/4);
            //@ open [?fc]VecDeque_frac_borrow_content::<T, A>(self, head_c, dlen)();
            //@ let rp = precreate_ref(self);
            //@ open_ref_VecDeque_at(k_c, rp, 1/8);
            let p_c = self.ptr();
            //@ close_ref_VecDeque(rp);
            let h_c = self.head.as_index();
            //@ open ring_buf::<T>(aid.lft, t, ptr0, cap0, head_c, dlen, elems0);
            //@ raw_vec::buf_mem_inv();
            //@ VecDeque_share__inv();
            //@ ptr_within_limits_range(ptr0, cap0, head_c);
            //@ close ring_buf::<T>(aid.lft, t, ptr0, cap0, head_c, dlen, elems0);
            let p_c_add = unsafe { p_c.add(h_c) };
            let l_c = self.len;
            //@ close [fc]VecDeque_frac_borrow_content::<T, A>(self, head_c, dlen)();
            //@ close_frac_borrow(fc, VecDeque_frac_borrow_content(self, head_c, dlen));
            //@ end_lifetime(k_c);
            //@ end_share_VecDeque(self);
            //@ finish_contiguous_slice_borrow('a, klong, t, self);
            //@ close exists::<lifetime_t>(aid.lft);
            //@ close exists::<thread_id_t>(t);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                return slice_from_raw_parts_mut_at_lft__VeriFast_wrapper/*@::<'a, T>@*/(p_c_add, l_c);
            }
        }

        // Now guaranteed non-ZST and wrapped: 0 < head_c < cap0, head_c + dlen > cap0
        //@ open VecDeque_share_(k_c, t, self, aid, ptr0, cap0, head_c, dlen);
        //@ open_frac_borrow(k_c, VecDeque_frac_borrow_content(self, head_c, dlen), 1/4);
        //@ open [?fw]VecDeque_frac_borrow_content::<T, A>(self, head_c, dlen)();
        let &mut Self { head, len, .. } = self;
        //@ close [fw]VecDeque_frac_borrow_content::<T, A>(self, head_c, dlen)();
        //@ close_frac_borrow(fw, VecDeque_frac_borrow_content(self, head_c, dlen));
        //@ let rw1 = precreate_ref(self);
        //@ open_ref_VecDeque_at(k_c, rw1, 1/4);
        let ptr = self.ptr();
        //@ close_ref_VecDeque(rw1);
        //@ let rw2 = precreate_ref(self);
        //@ open_ref_VecDeque_at(k_c, rw2, 1/4);
        let cap = self.capacity();
        //@ close_ref_VecDeque(rw2);

        let free = cap - len;
        let head_len = cap - head.as_index();

        // tail <= head < capacity
        // head cannot be <= capacity, because we know that VecDeque is non-empty, since it is not
        // contiguous at this point
        let tail = WrappedIndex::from_arbitrary_number(len - head_len);
        let tail_len = tail.as_index();

        //@ open ring_buf(aid.lft, t, ptr0, cap0, head_c, dlen, elems0);
        //@ assert raw_vec::buf_mem(aid.lft, ptr0, cap0, ?slots0);
        //@ raw_vec::buf_mem_inv();
        //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), aid.lft);
        //@ let q_m = lifetime_token_trade('a, qa/2, aid.lft);
        //@ let front_e = take(head_len, elems0);
        //@ let back_e = drop(head_len, elems0);
        //@ append_take_drop_eq(elems0, head_len);
        //@ map_take(some, head_len, elems0);
        //@ map_drop(some, head_len, elems0);
        //@ take_length(drop(head_c, slots0));

        if free >= head_len {
            // there is enough free space to copy the head in one go,
            // this means that we first shift the tail backwards, and then
            // copy the head to the correct position.
            //
            // from: DEFGH....ABC
            // to:   ABCDEFGH....
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.copy(
                    WrappedIndex::zero(),
                    WrappedIndex::from_arbitrary_number(head_len),
                    tail_len,
                );
                //@ assert raw_vec::buf_mem(aid.lft, ptr0, cap0, ?slots1);
                //@ open copy_result_p(slots0, 0, head_len, tail_len, slots1);
                //@ copy_result_preserve_after(slots0, 0, head_len, tail_len, slots1, head_c, head_len);
                //@ map_some_all_some(front_e);
                // ...DEFGH.ABC
                self.copy_nonoverlapping(head, WrappedIndex::zero(), head_len);
                //@ assert raw_vec::buf_mem(aid.lft, ptr0, cap0, ?slots2);
                //@ open copy_result_p(slots1, head_c, 0, head_len, slots2);
                //@ copy_result_preserve_after(slots1, head_c, 0, head_len, slots2, head_len, tail_len);
                //@ take_drop_append_split(slots2, 0, head_len, tail_len);
                //@ map_append_eq(some, front_e, back_e);
                //@ assert take(dlen, drop(0, slots2)) == map(some, elems0);
                // ABCDEFGH....
            }
            //@ end_lifetime(k_c);
            //@ end_share_VecDeque(self);
            //@ lifetime_token_trade_back(q_m, aid.lft);
            //@ open_points_to(self);
            self.head = WrappedIndex::zero();
            //@ let self_b1 = *self;
            //@ close_points_to(self);
            //@ open VecDeque_(t, _, aid, ptr0, cap0, head_c, dlen);
            //@ close VecDeque_(t, self_b1, aid, ptr0, cap0, 0, dlen);
            //@ close ring_buf(aid.lft, t, ptr0, cap0, 0, dlen, elems0);
        } else if free >= tail_len {
            // there is enough free space to copy the tail in one go,
            // this means that we first shift the head forwards, and then
            // copy the tail to the correct position.
            //
            // from: FGH....ABCDE
            // to:   ...ABCDEFGH.
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.copy(head, tail, head_len);
                //@ assert raw_vec::buf_mem(aid.lft, ptr0, cap0, ?slots1);
                //@ open copy_result_p(slots0, head_c, tail_len, head_len, slots1);
                //@ copy_result_preserve_before(slots0, head_c, tail_len, head_len, slots1, 0, tail_len);
                //@ map_some_all_some(back_e);
                // FGHABCDE....
                self.copy_nonoverlapping(WrappedIndex::zero(), tail.add(head_len), tail_len);
                //@ assert raw_vec::buf_mem(aid.lft, ptr0, cap0, ?slots2);
                //@ open copy_result_p(slots1, 0, tail_len + head_len, tail_len, slots2);
                //@ copy_result_preserve_before(slots1, 0, tail_len + head_len, tail_len, slots2, tail_len, head_len);
                //@ take_drop_append_split(slots2, tail_len, head_len, tail_len);
                //@ map_append_eq(some, front_e, back_e);
                //@ assert take(dlen, drop(tail_len, slots2)) == map(some, elems0);
                // ...ABCDEFGH.
            }
            //@ end_lifetime(k_c);
            //@ end_share_VecDeque(self);
            //@ lifetime_token_trade_back(q_m, aid.lft);
            //@ open_points_to(self);
            self.head = tail;
            //@ let self_b2 = *self;
            //@ close_points_to(self);
            //@ open VecDeque_(t, _, aid, ptr0, cap0, head_c, dlen);
            //@ close VecDeque_(t, self_b2, aid, ptr0, cap0, tail_len, dlen);
            //@ close ring_buf(aid.lft, t, ptr0, cap0, tail_len, dlen, elems0);
        } else {
            // `free` is smaller than both `head_len` and `tail_len`.
            // the general algorithm for this first moves the slices
            // right next to each other and then uses `slice::rotate`
            // to rotate them into place:
            //
            // initially:   HIJK..ABCDEFG
            // step 1:      ..HIJKABCDEFG
            // step 2:      ..ABCDEFGHIJK
            //
            // or:
            //
            // initially:   FGHIJK..ABCDE
            // step 1:      FGHIJKABCDE..
            // step 2:      ABCDEFGHIJK..

            // pick the shorter of the 2 slices to reduce the amount
            // of memory that needs to be moved around.
            if head_len > tail_len {
                // tail is shorter, so:
                //  1. copy tail forwards
                //  2. rotate used part of the buffer
                //  3. update head to point to the new beginning (which is just `free`)

                // ignore-tidy-undocumented-unsafe
                unsafe {
                    // if there is no free space in the buffer, then the slices are already
                    // right next to each other and we don't need to move any memory.
                    if free != 0 {
                        // because we only move the tail forward as much as there's free space
                        // behind it, we don't overwrite any elements of the head slice, and
                        // the slices end up right next to each other.
                        self.copy(
                            WrappedIndex::zero(),
                            WrappedIndex::from_arbitrary_number(free),
                            tail_len,
                        );
                        //@ assert raw_vec::buf_mem(aid.lft, ptr0, cap0, ?slots1);
                        //@ open copy_result_p(slots0, 0, free, tail_len, slots1);
                        //@ copy_result_preserve_after(slots0, 0, free, tail_len, slots1, head_c, head_len);
                        //@ take_drop_append_split(slots1, free, tail_len, head_len);
                        //@ map_append_eq(some, back_e, front_e);
                    } else {
                        //@ take_drop_append_split(slots0, free, tail_len, head_len);
                        //@ map_append_eq(some, back_e, front_e);
                    }
                    //@ assert raw_vec::buf_mem(aid.lft, ptr0, cap0, ?slots_r1);
                    //@ open raw_vec::buf_mem(aid.lft, ptr0, cap0, slots_r1);
                    //@ array_at_lft__split(ptr0, free);
                    //@ take_length(drop(free, slots_r1));
                    //@ array_at_lft__to_array_at_lft(ptr0 + free, append(back_e, front_e));
                    //@ open_array_at_lft(ptr0 + free, q_m);

                    // We just copied the tail right next to the head slice,
                    // so all of the elements in the range are initialized
                    let slice = &mut *{
                        //@ let rb2 = precreate_ref(self);
                        //@ open_ref_VecDeque_at(k_c, rb2, 1/4);
                        let br1 = self.buffer_range(free..{
                            //@ let rb1 = precreate_ref(self);
                            //@ open_ref_VecDeque_at(k_c, rb1, 1/4);
                            let cap_b1 = self.capacity();
                            //@ close_ref_VecDeque(rb1);
                            cap_b1
                        });
                        //@ close_ref_VecDeque(rb2);
                        br1
                    };

                    // because the deque wasn't contiguous, we know that `tail_len < self.len == slice.len()`,
                    // so this will never panic.
                    slice_rotate_left__VeriFast_wrapper(slice, tail_len);
                    //@ drop_append_exact(back_e, front_e);
                    //@ take_append_exact(back_e, front_e);
                    //@ close_array_at_lft(ptr0 + free);
                    //@ array_at_lft_to_array_at_lft_(ptr0 + free);
                    //@ if free == 0 { open array_at_lft_::<T>(aid.lft, ptr0, 0, _); } else { array_at_lft__join(ptr0); }
                    //@ assert array_at_lft_(aid.lft, ptr0, cap0, ?slots_end1);
                    //@ close raw_vec::buf_mem(aid.lft, ptr0, cap0, slots_end1);
                    //@ if free != 0 { drop_append_ge(take(free, slots_r1), map(some, elems0), free); }
                    //@ take_length(map(some, elems0));
                    //@ length_map_eq(some, elems0);
                    //@ end_lifetime(k_c);
                    //@ end_share_VecDeque(self);
                    //@ lifetime_token_trade_back(q_m, aid.lft);

                    // the used part of the buffer now is `free..self.capacity()`, so set
                    // `head` to the beginning of that range.
                    //@ open_points_to(self);
                    self.head = WrappedIndex::from_arbitrary_number(free);
                    //@ let self_b3 = *self;
                    //@ close_points_to(self);
                    //@ open VecDeque_(t, _, aid, ptr0, cap0, head_c, dlen);
                    //@ close VecDeque_(t, self_b3, aid, ptr0, cap0, free, dlen);
                    //@ close ring_buf(aid.lft, t, ptr0, cap0, free, dlen, elems0);
                }
            } else {
                // head is shorter so:
                //  1. copy head backwards
                //  2. rotate used part of the buffer
                //  3. update head to point to the new beginning (which is the beginning of the buffer)

                // ignore-tidy-undocumented-unsafe
                unsafe {
                    // if there is no free space in the buffer, then the slices are already
                    // right next to each other and we don't need to move any memory.
                    if free != 0 {
                        // copy the head slice to lie right behind the tail slice.
                        self.copy(
                            {
                                //@ open VecDeque_share_(k_c, t, self, aid, ptr0, cap0, head_c, dlen);
                                //@ open_frac_borrow(k_c, VecDeque_frac_borrow_content(self, head_c, dlen), 1/4);
                                //@ open [?fh_b4]VecDeque_frac_borrow_content::<T, A>(self, head_c, dlen)();
                                let h_b4 = self.head;
                                //@ close [fh_b4]VecDeque_frac_borrow_content::<T, A>(self, head_c, dlen)();
                                //@ close_frac_borrow(fh_b4, VecDeque_frac_borrow_content(self, head_c, dlen));
                                h_b4
                            },
                            WrappedIndex::from_arbitrary_number(tail_len),
                            head_len,
                        );
                        //@ assert raw_vec::buf_mem(aid.lft, ptr0, cap0, ?slots1);
                        //@ open copy_result_p(slots0, head_c, tail_len, head_len, slots1);
                        //@ copy_result_preserve_before(slots0, head_c, tail_len, head_len, slots1, 0, tail_len);
                        //@ take_drop_append_split(slots1, 0, tail_len, head_len);
                        //@ map_append_eq(some, back_e, front_e);
                    } else {
                        //@ take_drop_append_split(slots0, 0, tail_len, head_len);
                        //@ map_append_eq(some, back_e, front_e);
                    }
                    //@ assert raw_vec::buf_mem(aid.lft, ptr0, cap0, ?slots_r2);
                    //@ open raw_vec::buf_mem(aid.lft, ptr0, cap0, slots_r2);
                    //@ array_at_lft__split(ptr0, dlen);
                    //@ array_at_lft__to_array_at_lft(ptr0, append(back_e, front_e));
                    //@ open_array_at_lft(ptr0, q_m);

                    // because we copied the head slice so that both slices lie right
                    // next to each other, all the elements in the range are initialized.
                    let slice = &mut *{
                        //@ let rb3 = precreate_ref(self);
                        //@ open_ref_VecDeque_at(k_c, rb3, 1/4);
                        let br2 = self.buffer_range(0..{
                            //@ open VecDeque_share_(k_c, t, self, aid, ptr0, cap0, head_c, dlen);
                            //@ open_frac_borrow(k_c, VecDeque_frac_borrow_content(self, head_c, dlen), 1/4);
                            //@ open [?fl_b4]VecDeque_frac_borrow_content::<T, A>(self, head_c, dlen)();
                            let len_b4 = self.len;
                            //@ close [fl_b4]VecDeque_frac_borrow_content::<T, A>(self, head_c, dlen)();
                            //@ close_frac_borrow(fl_b4, VecDeque_frac_borrow_content(self, head_c, dlen));
                            len_b4
                        });
                        //@ close_ref_VecDeque(rb3);
                        br2
                    };

                    // because the deque wasn't contiguous, we know that `head_len < self.len == slice.len()`
                    // so this will never panic.
                    slice_rotate_right__VeriFast_wrapper(slice, head_len);
                    //@ drop_append_exact(back_e, front_e);
                    //@ take_append_exact(back_e, front_e);
                    //@ close_array_at_lft(ptr0);
                    //@ array_at_lft_to_array_at_lft_(ptr0);
                    //@ array_at_lft__join(ptr0);
                    //@ close raw_vec::buf_mem(aid.lft, ptr0, cap0, _);
                    //@ take_append_le(map(some, elems0), drop(dlen, slots_r2), dlen);
                    //@ length_map_eq(some, elems0);
                    //@ end_lifetime(k_c);
                    //@ end_share_VecDeque(self);
                    //@ lifetime_token_trade_back(q_m, aid.lft);

                    // the used part of the buffer now is `0..self.len`, so set
                    // `head` to the beginning of that range.
                    //@ open_points_to(self);
                    self.head = WrappedIndex::zero();
                    //@ let self_b4 = *self;
                    //@ close_points_to(self);
                    //@ open VecDeque_(t, _, aid, ptr0, cap0, head_c, dlen);
                    //@ close VecDeque_(t, self_b4, aid, ptr0, cap0, 0, dlen);
                    //@ close ring_buf(aid.lft, t, ptr0, cap0, 0, dlen, elems0);
                }
            }
        }

        //@ assert *self |-> ?self_fin &*& VecDeque_(t, self_fin, aid, ptr0, cap0, ?head_fin, dlen);
        //@ VecDeque_inv2();
        //@ open ring_buf::<T>(aid.lft, t, ptr0, cap0, head_fin, dlen, elems0);
        //@ raw_vec::buf_mem_inv();
        //@ ptr_within_limits_range(ptr0, cap0, head_fin);
        //@ close ring_buf::<T>(aid.lft, t, ptr0, cap0, head_fin, dlen, elems0);
        //@ open_points_to(self);
        let p_fin = unsafe { ptr.add(self.head.as_index()) };
        let l_fin = self.len;
        //@ close_points_to(self);
        //@ finish_contiguous_slice_borrow('a, klong, t, self);
        //@ close exists::<lifetime_t>(aid.lft);
        //@ close exists::<thread_id_t>(t);
        // ignore-tidy-undocumented-unsafe
        unsafe { slice_from_raw_parts_mut_at_lft__VeriFast_wrapper/*@::<'a, T>@*/(p_fin, l_fin) }
    }

    /// Rotates the double-ended queue `n` places to the left.
    ///
    /// Equivalently,
    /// - Rotates item `n` into the first position.
    /// - Pops the first `n` items and pushes them to the end.
    /// - Rotates `len() - n` places to the right.
    ///
    /// # Panics
    ///
    /// If `n` is greater than `len()`. Note that `n == len()`
    /// does _not_ panic and is a no-op rotation.
    ///
    /// # Complexity
    ///
    /// Takes `*O*(min(n, len() - n))` time and no extra space.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<_> = (0..10).collect();
    ///
    /// buf.rotate_left(3);
    /// assert_eq!(buf, [3, 4, 5, 6, 7, 8, 9, 0, 1, 2]);
    ///
    /// for i in 1..10 {
    ///     assert_eq!(i * 3 % 10, buf[0]);
    ///     buf.rotate_left(3);
    /// }
    /// assert_eq!(buf, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
    /// ```
    #[stable(feature = "vecdeque_rotate", since = "1.36.0")]
    pub fn rotate_left(&mut self, n: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ptr, cap, ?head1, dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head1, dlen, append(drop(n, elems), take(n, elems))) &*&
        n <= dlen;
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        //@ let r0 = precreate_ref(self);
        //@ open_ref_VecDeque(r0, 1/2);
        let len_c = self.len();
        //@ close_ref_VecDeque(r0);
        //@ end_lifetime(k1);
        //@ end_share_VecDeque(self);
        if !(n <= len_c) {
            core::panicking::panic("assertion failed: n <= self.len()");
        }
        //@ open_points_to(self);
        let k = self.len - n;
        //@ close_points_to(self);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let qa = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        if n <= k {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_left_inner(n) }
        } else {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_right_inner(k) }
        }
        //@ lifetime_token_trade_back(qa, alloc_id.lft);
    }

    /// Rotates the double-ended queue `n` places to the right.
    ///
    /// Equivalently,
    /// - Rotates the first item into position `n`.
    /// - Pops the last `n` items and pushes them to the front.
    /// - Rotates `len() - n` places to the left.
    ///
    /// # Panics
    ///
    /// If `n` is greater than `len()`. Note that `n == len()`
    /// does _not_ panic and is a no-op rotation.
    ///
    /// # Complexity
    ///
    /// Takes `*O*(min(n, len() - n))` time and no extra space.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf: VecDeque<_> = (0..10).collect();
    ///
    /// buf.rotate_right(3);
    /// assert_eq!(buf, [7, 8, 9, 0, 1, 2, 3, 4, 5, 6]);
    ///
    /// for i in 1..10 {
    ///     assert_eq!(0, buf[i * 3 % 10]);
    ///     buf.rotate_right(3);
    /// }
    /// assert_eq!(buf, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
    /// ```
    #[stable(feature = "vecdeque_rotate", since = "1.36.0")]
    pub fn rotate_right(&mut self, n: usize)
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*&
        VecDeque_(t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, ?elems);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ptr, cap, ?head1, dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head1, dlen, append(drop(dlen - n, elems), take(dlen - n, elems))) &*&
        n <= dlen;
    @*/
    /*@
    safety_proof {
        open collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
        call();
        close collections::vec_deque::VecDeque_own::<T, A>(_t, *self);
    }
    @*/
    {
        //@ VecDeque_inv2();
        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        //@ let r0 = precreate_ref(self);
        //@ open_ref_VecDeque(r0, 1/2);
        let len_c = self.len();
        //@ close_ref_VecDeque(r0);
        //@ end_lifetime(k1);
        //@ end_share_VecDeque(self);
        if !(n <= len_c) {
            core::panicking::panic("assertion failed: n <= self.len()");
        }
        //@ open_points_to(self);
        let k = self.len - n;
        //@ close_points_to(self);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let qa = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        if n <= k {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_right_inner(n) }
        } else {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_left_inner(k) }
        }
        //@ lifetime_token_trade_back(qa, alloc_id.lft);
    }

    // SAFETY: the following two methods require that the rotation amount
    // be less than half the length of the deque.
    //
    // `wrap_copy` requires that `min(x, capacity() - x) + copy_len <= capacity()`,
    // but then `min` is never more than half the capacity, regardless of x,
    // so it's sound to call here because we're calling with something
    // less than half the length, which is never above half the capacity.

    unsafe fn rotate_left_inner(&mut self, mid: usize)
    /*@
    req *self |-> ?self0 &*&
        VecDeque_(?t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, ?elems) &*&
        [?qa]lifetime_token(alloc_id.lft) &*&
        0 <= mid &*& mid * 2 <= dlen;
    @*/
    /*@
    ens *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ptr, cap, wrap_add_val(head, mid, cap), dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, wrap_add_val(head, mid, cap), dlen, append(drop(mid, elems), take(mid, elems))) &*&
        [qa]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ VecDeque_inv2();
        //@ open ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, elems);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
        //@ raw_vec::buf_mem_inv();
        //@ if std::mem::size_of::<T>() == 0 { all_eq_rv_to_all_eq(slots0, of_u8s_::<T>(nil)); }
        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        if cfg!(debug_assertions) { //~allow_dead_code
            let mid2 = mid * 2;
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque(r0, 1/2);
            let len_c = self.len();
            //@ close_ref_VecDeque(r0);
            if !(mid2 <= len_c) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        //@ let ks = wrap_add_val(head, mid, cap);
        //@ let kl = dlen - mid;
        //@ let dst_idx_v = wrap_add_val(head, dlen, cap);
        //@ close wrap_copy_keep(k1, ks, kl);
        //@ if std::mem::size_of::<T>() != 0 { close ring_disjoint_pred(cap, ks, kl, head, mid); close ring_disjoint_pred(cap, ks, kl, dst_idx_v, mid); }
        //@ open VecDeque_share_(k1, t, self, alloc_id, ptr, cap, head, dlen);
        //@ open_frac_borrow(k1, VecDeque_frac_borrow_content(self, head, dlen), 1/2);
        //@ open [?fh]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
        //@ let r1 = precreate_ref(self);
        //@ open_ref_VecDeque(r1, 1/4);
        // SAFETY: Upheld by caller.
        unsafe {
            self.wrap_copy(self.head, self.to_wrapped_index(self.len), mid);
        }
        //@ close_ref_VecDeque(r1);
        //@ close [fh]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
        //@ close_frac_borrow(fh, VecDeque_frac_borrow_content(self, head, dlen));
        //@ let r2 = precreate_ref(self);
        //@ open_ref_VecDeque(r2, 1/2);
        let new_head = self.to_wrapped_index(mid);
        //@ close_ref_VecDeque(r2);
        //@ end_lifetime(k1);
        //@ end_share_VecDeque(self);
        //@ open_points_to(self);
        self.head = new_head;
        //@ let self1 = *self;
        //@ close_points_to(self);
        /*@ {
        open VecDeque_(t, ?self_m, alloc_id, ptr, cap, head, dlen);
        close VecDeque_(t, self1, alloc_id, ptr, cap, new_head.0, dlen);
        assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
        let rot = append(drop(mid, elems), take(mid, elems));
        append_take_drop_eq(elems, mid);
        foreach_split(elems, own::<T>(t), mid);
        foreach_append(drop(mid, elems), take(mid, elems));
        length_take(mid, elems);
        length_drop(mid, elems);
        length_append(drop(mid, elems), take(mid, elems));
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(slots1, z);
            ring_valid_to_all_eq_elems(slots0, cap, head, dlen, elems, z);
            map_take(some, mid, elems);
            map_drop(some, mid, elems);
            all_eq_take(map(some, elems), z, mid);
            all_eq_drop(map(some, elems), z, mid);
            all_eq_append(map(some, drop(mid, elems)), map(some, take(mid, elems)), z);
            map_append_eq(some, drop(mid, elems), take(mid, elems));
            zst_ring_valid_from_all_eq(slots1, cap, new_head.0, dlen, rot, z);
        } else {
            ring_slots_valid_to_slice(slots0, cap, head, dlen, elems);
            ring_slice_split(slots0, cap, head, mid, kl);
            ring_slice_length(slots0, cap, head, mid);
            take_append_exact(ring_slice(slots0, cap, head, mid), ring_slice(slots0, cap, ks, kl));
            drop_append_exact(ring_slice(slots0, cap, head, mid), ring_slice(slots0, cap, ks, kl));
            map_take(some, mid, elems);
            map_drop(some, mid, elems);
            ring_slice_split(slots1, cap, ks, kl, mid);
            map_append_eq(some, drop(mid, elems), take(mid, elems));
            ring_slice_to_slots_valid(slots1, cap, ks, dlen, rot);
        }
        close ring_buf(alloc_id.lft, t, ptr, cap, new_head.0, dlen, rot);
        } @*/
    }

    unsafe fn rotate_right_inner(&mut self, k: usize)
    /*@
    req *self |-> ?self0 &*&
        VecDeque_(?t, self0, ?alloc_id, ?ptr, ?cap, ?head, ?dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, ?elems) &*&
        [?qa]lifetime_token(alloc_id.lft) &*&
        0 <= k &*& k * 2 <= dlen;
    @*/
    /*@
    ens *self |-> ?self1 &*&
        VecDeque_(t, self1, alloc_id, ptr, cap, wrap_sub_val(head, k, cap), dlen) &*&
        ring_buf(alloc_id.lft, t, ptr, cap, wrap_sub_val(head, k, cap), dlen, append(drop(dlen - k, elems), take(dlen - k, elems))) &*&
        [qa]lifetime_token(alloc_id.lft);
    @*/
    {
        //@ VecDeque_inv2();
        //@ open ring_buf(alloc_id.lft, t, ptr, cap, head, dlen, elems);
        //@ assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots0);
        //@ raw_vec::buf_mem_inv();
        //@ if std::mem::size_of::<T>() == 0 { all_eq_rv_to_all_eq(slots0, of_u8s_::<T>(nil)); }
        //@ let k1 = begin_lifetime();
        //@ share_VecDeque(k1, self);
        if cfg!(debug_assertions) { //~allow_dead_code
            let k_times2 = k * 2;
            //@ let r0 = precreate_ref(self);
            //@ open_ref_VecDeque(r0, 1/2);
            let len_c = self.len();
            //@ close_ref_VecDeque(r0);
            if !(k_times2 <= len_c) {
                unsafe { core::hint::unreachable_unchecked(); }
            }
        }
        //@ open VecDeque_share_(k1, t, self, alloc_id, ptr, cap, head, dlen);
        //@ open_frac_borrow(k1, VecDeque_frac_borrow_content(self, head, dlen), 1/2);
        //@ open [?fh1]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
        //@ let r1 = precreate_ref(self);
        //@ open_ref_VecDeque(r1, 1/4);
        let new_head = self.wrap_sub(self.head, k);
        //@ close_ref_VecDeque(r1);
        //@ close [fh1]VecDeque_frac_borrow_content::<T, A>(self, head, dlen)();
        //@ close_frac_borrow(fh1, VecDeque_frac_borrow_content(self, head, dlen));
        //@ end_lifetime(k1);
        //@ end_share_VecDeque(self);
        //@ open_points_to(self);
        self.head = new_head;
        //@ let self1 = *self;
        //@ close_points_to(self);
        /*@ {
        open VecDeque_(t, ?self_m, alloc_id, ptr, cap, head, dlen);
        close VecDeque_(t, self1, alloc_id, ptr, cap, new_head.0, dlen);
        } @*/
        //@ let k2 = begin_lifetime();
        //@ share_VecDeque(k2, self);
        //@ let src_idx_v = wrap_add_val(new_head.0, dlen, cap);
        //@ let kl = dlen - k;
        //@ close wrap_copy_keep(k2, head, kl);
        //@ if std::mem::size_of::<T>() != 0 { close ring_disjoint_pred(cap, head, kl, src_idx_v, k); close ring_disjoint_pred(cap, head, kl, new_head.0, k); }
        //@ open VecDeque_share_(k2, t, self, alloc_id, ptr, cap, new_head.0, dlen);
        //@ open_frac_borrow(k2, VecDeque_frac_borrow_content(self, new_head.0, dlen), 1/2);
        //@ open [?fh2]VecDeque_frac_borrow_content::<T, A>(self, new_head.0, dlen)();
        //@ let r2 = precreate_ref(self);
        //@ open_ref_VecDeque(r2, 1/4);
        // SAFETY: Upheld by caller.
        unsafe {
            self.wrap_copy(self.to_wrapped_index(self.len), self.head, k);
        }
        //@ close_ref_VecDeque(r2);
        //@ close [fh2]VecDeque_frac_borrow_content::<T, A>(self, new_head.0, dlen)();
        //@ close_frac_borrow(fh2, VecDeque_frac_borrow_content(self, new_head.0, dlen));
        //@ end_lifetime(k2);
        //@ end_share_VecDeque(self);
        /*@ {
        assert raw_vec::buf_mem(alloc_id.lft, ptr, cap, ?slots1);
        let rot = append(drop(kl, elems), take(kl, elems));
        append_take_drop_eq(elems, kl);
        foreach_split(elems, own::<T>(t), kl);
        foreach_append(drop(kl, elems), take(kl, elems));
        length_take(kl, elems);
        length_drop(kl, elems);
        length_append(drop(kl, elems), take(kl, elems));
        if std::mem::size_of::<T>() == 0 {
            let z = of_u8s_::<T>(nil);
            raw_vec::buf_mem_inv();
            all_eq_rv_to_all_eq(slots1, z);
            ring_valid_to_all_eq_elems(slots0, cap, head, dlen, elems, z);
            map_take(some, kl, elems);
            map_drop(some, kl, elems);
            all_eq_take(map(some, elems), z, kl);
            all_eq_drop(map(some, elems), z, kl);
            all_eq_append(map(some, drop(kl, elems)), map(some, take(kl, elems)), z);
            map_append_eq(some, drop(kl, elems), take(kl, elems));
            zst_ring_valid_from_all_eq(slots1, cap, new_head.0, dlen, rot, z);
        } else {
            ring_slots_valid_to_slice(slots0, cap, head, dlen, elems);
            ring_slice_split(slots0, cap, head, kl, k);
            ring_slice_length(slots0, cap, head, kl);
            take_append_exact(ring_slice(slots0, cap, head, kl), ring_slice(slots0, cap, src_idx_v, k));
            drop_append_exact(ring_slice(slots0, cap, head, kl), ring_slice(slots0, cap, src_idx_v, k));
            map_take(some, kl, elems);
            map_drop(some, kl, elems);
            ring_slice_split(slots1, cap, new_head.0, k, kl);
            map_append_eq(some, drop(kl, elems), take(kl, elems));
            ring_slice_to_slots_valid(slots1, cap, new_head.0, dlen, rot);
        }
        close ring_buf(alloc_id.lft, t, ptr, cap, new_head.0, dlen, rot);
        } @*/
    }

    /// Binary searches this `VecDeque` for a given element.
    /// If the `VecDeque` is not sorted, the returned result is unspecified and
    /// meaningless.
    ///
    /// If the value is found then [`Result::Ok`] is returned, containing the
    /// index of the matching element. If there are multiple matches, then any
    /// one of the matches could be returned. If the value is not found then
    /// [`Result::Err`] is returned, containing the index where a matching
    /// element could be inserted while maintaining sorted order.
    ///
    /// See also [`binary_search_by`], [`binary_search_by_key`], and [`partition_point`].
    ///
    /// [`binary_search_by`]: VecDeque::binary_search_by
    /// [`binary_search_by_key`]: VecDeque::binary_search_by_key
    /// [`partition_point`]: VecDeque::partition_point
    ///
    /// # Examples
    ///
    /// Looks up a series of four elements. The first is found, with a
    /// uniquely determined position; the second and third are not
    /// found; the fourth could match any position in `[1, 4]`.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<_> = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55].into();
    ///
    /// assert_eq!(deque.binary_search(&13),  Ok(9));
    /// assert_eq!(deque.binary_search(&4),   Err(7));
    /// assert_eq!(deque.binary_search(&100), Err(13));
    /// let r = deque.binary_search(&1);
    /// assert!(matches!(r, Ok(1..=4)));
    /// ```
    ///
    /// If you want to insert an item to a sorted deque, while maintaining
    /// sort order, consider using [`partition_point`]:
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<_> = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55].into();
    /// let num = 42;
    /// let idx = deque.partition_point(|&x| x <= num);
    /// // If `num` is unique, `s.partition_point(|&x| x < num)` (with `<`) is equivalent to
    /// // `s.binary_search(&num).unwrap_or_else(|x| x)`, but using `<=` may allow `insert`
    /// // to shift less elements.
    /// deque.insert(idx, num);
    /// assert_eq!(deque, &[0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 42, 55]);
    /// ```
    #[stable(feature = "vecdeque_binary_search", since = "1.54.0")]
    #[inline]
    pub fn binary_search(&self, x: &T) -> Result<usize, usize>
    where
        T: Ord,
    {
        self.binary_search_by(|e| e.cmp(x))
    }

    /// Binary searches this `VecDeque` with a comparator function.
    ///
    /// The comparator function should return an order code that indicates
    /// whether its argument is `Less`, `Equal` or `Greater` the desired
    /// target.
    /// If the `VecDeque` is not sorted or if the comparator function does not
    /// implement an order consistent with the sort order of the underlying
    /// `VecDeque`, the returned result is unspecified and meaningless.
    ///
    /// If the value is found then [`Result::Ok`] is returned, containing the
    /// index of the matching element. If there are multiple matches, then any
    /// one of the matches could be returned. If the value is not found then
    /// [`Result::Err`] is returned, containing the index where a matching
    /// element could be inserted while maintaining sorted order.
    ///
    /// See also [`binary_search`], [`binary_search_by_key`], and [`partition_point`].
    ///
    /// [`binary_search`]: VecDeque::binary_search
    /// [`binary_search_by_key`]: VecDeque::binary_search_by_key
    /// [`partition_point`]: VecDeque::partition_point
    ///
    /// # Examples
    ///
    /// Looks up a series of four elements. The first is found, with a
    /// uniquely determined position; the second and third are not
    /// found; the fourth could match any position in `[1, 4]`.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<_> = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55].into();
    ///
    /// assert_eq!(deque.binary_search_by(|x| x.cmp(&13)),  Ok(9));
    /// assert_eq!(deque.binary_search_by(|x| x.cmp(&4)),   Err(7));
    /// assert_eq!(deque.binary_search_by(|x| x.cmp(&100)), Err(13));
    /// let r = deque.binary_search_by(|x| x.cmp(&1));
    /// assert!(matches!(r, Ok(1..=4)));
    /// ```
    #[stable(feature = "vecdeque_binary_search", since = "1.54.0")]
    pub fn binary_search_by<'a, F>(&'a self, mut f: F) -> Result<usize, usize>
    where
        F: FnMut(&'a T) -> Ordering,
    {
        let (front, back) = self.as_slices();
        let cmp_back = back.first().map(&mut f);

        if let Some(Ordering::Equal) = cmp_back {
            Ok(front.len())
        } else if let Some(Ordering::Less) = cmp_back {
            back.binary_search_by(f).map(|idx| idx + front.len()).map_err(|idx| idx + front.len())
        } else {
            front.binary_search_by(f)
        }
    }

    /// Binary searches this `VecDeque` with a key extraction function.
    ///
    /// Assumes that the deque is sorted by the key, for instance with
    /// [`make_contiguous().sort_by_key()`] using the same key extraction function.
    /// If the deque is not sorted by the key, the returned result is
    /// unspecified and meaningless.
    ///
    /// If the value is found then [`Result::Ok`] is returned, containing the
    /// index of the matching element. If there are multiple matches, then any
    /// one of the matches could be returned. If the value is not found then
    /// [`Result::Err`] is returned, containing the index where a matching
    /// element could be inserted while maintaining sorted order.
    ///
    /// See also [`binary_search`], [`binary_search_by`], and [`partition_point`].
    ///
    /// [`make_contiguous().sort_by_key()`]: VecDeque::make_contiguous
    /// [`binary_search`]: VecDeque::binary_search
    /// [`binary_search_by`]: VecDeque::binary_search_by
    /// [`partition_point`]: VecDeque::partition_point
    ///
    /// # Examples
    ///
    /// Looks up a series of four elements in a slice of pairs sorted by
    /// their second elements. The first is found, with a uniquely
    /// determined position; the second and third are not found; the
    /// fourth could match any position in `[1, 4]`.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<_> = [(0, 0), (2, 1), (4, 1), (5, 1),
    ///          (3, 1), (1, 2), (2, 3), (4, 5), (5, 8), (3, 13),
    ///          (1, 21), (2, 34), (4, 55)].into();
    ///
    /// assert_eq!(deque.binary_search_by_key(&13, |&(a, b)| b),  Ok(9));
    /// assert_eq!(deque.binary_search_by_key(&4, |&(a, b)| b),   Err(7));
    /// assert_eq!(deque.binary_search_by_key(&100, |&(a, b)| b), Err(13));
    /// let r = deque.binary_search_by_key(&1, |&(a, b)| b);
    /// assert!(matches!(r, Ok(1..=4)));
    /// ```
    #[stable(feature = "vecdeque_binary_search", since = "1.54.0")]
    #[inline]
    pub fn binary_search_by_key<'a, B, F>(&'a self, b: &B, mut f: F) -> Result<usize, usize>
    where
        F: FnMut(&'a T) -> B,
        B: Ord,
    {
        self.binary_search_by(|k| f(k).cmp(b))
    }

    /// Returns the index of the partition point according to the given predicate
    /// (the index of the first element of the second partition).
    ///
    /// The deque is assumed to be partitioned according to the given predicate.
    /// This means that all elements for which the predicate returns true are at the start of the deque
    /// and all elements for which the predicate returns false are at the end.
    /// For example, `[7, 15, 3, 5, 4, 12, 6]` is partitioned under the predicate `x % 2 != 0`
    /// (all odd numbers are at the start, all even at the end).
    ///
    /// If the deque is not partitioned, the returned result is unspecified and meaningless,
    /// as this method performs a kind of binary search.
    ///
    /// See also [`binary_search`], [`binary_search_by`], and [`binary_search_by_key`].
    ///
    /// [`binary_search`]: VecDeque::binary_search
    /// [`binary_search_by`]: VecDeque::binary_search_by
    /// [`binary_search_by_key`]: VecDeque::binary_search_by_key
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deque: VecDeque<_> = [1, 2, 3, 3, 5, 6, 7].into();
    /// let i = deque.partition_point(|&x| x < 5);
    ///
    /// assert_eq!(i, 4);
    /// assert!(deque.iter().take(i).all(|&x| x < 5));
    /// assert!(deque.iter().skip(i).all(|&x| !(x < 5)));
    /// ```
    ///
    /// If you want to insert an item to a sorted deque, while maintaining
    /// sort order:
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut deque: VecDeque<_> = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55].into();
    /// let num = 42;
    /// let idx = deque.partition_point(|&x| x < num);
    /// deque.insert(idx, num);
    /// assert_eq!(deque, &[0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 42, 55]);
    /// ```
    #[stable(feature = "vecdeque_binary_search", since = "1.54.0")]
    pub fn partition_point<P>(&self, mut pred: P) -> usize
    where
        P: FnMut(&T) -> bool,
    {
        let (front, back) = self.as_slices();

        if let Some(true) = back.first().map(&mut pred) {
            back.partition_point(pred) + front.len()
        } else {
            front.partition_point(pred)
        }
    }
}

impl<T: Clone, A: Allocator> VecDeque<T, A> {
    /// Modifies the deque in-place so that `len()` is equal to new_len,
    /// either by removing excess elements from the back or by appending clones of `value`
    /// to the back.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let mut buf = VecDeque::new();
    /// buf.push_back(5);
    /// buf.push_back(10);
    /// buf.push_back(15);
    /// assert_eq!(buf, [5, 10, 15]);
    ///
    /// buf.resize(2, 0);
    /// assert_eq!(buf, [5, 10]);
    ///
    /// buf.resize(5, 20);
    /// assert_eq!(buf, [5, 10, 20, 20, 20]);
    /// ```
    #[stable(feature = "deque_extras", since = "1.16.0")]
    pub fn resize(&mut self, new_len: usize, value: T) {
        if new_len > self.len() {
            let extra = new_len - self.len();
            self.extend(repeat_n(value, extra))
        } else {
            self.truncate(new_len);
        }
    }

    /// Clones the elements at the range `src` and appends them to the end.
    ///
    /// # Panics
    ///
    /// Panics if the starting index is greater than the end index
    /// or if either index is greater than the length of the vector.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(deque_extend_front)]
    /// use std::collections::VecDeque;
    ///
    /// let mut characters = VecDeque::from(['a', 'b', 'c', 'd', 'e']);
    /// characters.extend_from_within(2..);
    /// assert_eq!(characters, ['a', 'b', 'c', 'd', 'e', 'c', 'd', 'e']);
    ///
    /// let mut numbers = VecDeque::from([0, 1, 2, 3, 4]);
    /// numbers.extend_from_within(..2);
    /// assert_eq!(numbers, [0, 1, 2, 3, 4, 0, 1]);
    ///
    /// let mut strings = VecDeque::from([String::from("hello"), String::from("world"), String::from("!")]);
    /// strings.extend_from_within(1..=2);
    /// assert_eq!(strings, ["hello", "world", "!", "world", "!"]);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "deque_extend_front", issue = "146975")]
    pub fn extend_from_within<R>(&mut self, src: R)
    where
        R: RangeBounds<usize>,
    {
        let range = slice::range(src, ..self.len());
        self.reserve(range.len());

        // SAFETY:
        // - `slice::range` guarantees that the given range is valid for indexing self
        // - at least `range.len()` additional space is available
        unsafe {
            self.spec_extend_from_within(range);
        }
    }

    /// Clones the elements at the range `src` and prepends them to the front.
    ///
    /// # Panics
    ///
    /// Panics if the starting index is greater than the end index
    /// or if either index is greater than the length of the vector.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(deque_extend_front)]
    /// use std::collections::VecDeque;
    ///
    /// let mut characters = VecDeque::from(['a', 'b', 'c', 'd', 'e']);
    /// characters.prepend_from_within(2..);
    /// assert_eq!(characters, ['c', 'd', 'e', 'a', 'b', 'c', 'd', 'e']);
    ///
    /// let mut numbers = VecDeque::from([0, 1, 2, 3, 4]);
    /// numbers.prepend_from_within(..2);
    /// assert_eq!(numbers, [0, 1, 0, 1, 2, 3, 4]);
    ///
    /// let mut strings = VecDeque::from([String::from("hello"), String::from("world"), String::from("!")]);
    /// strings.prepend_from_within(1..=2);
    /// assert_eq!(strings, ["world", "!", "hello", "world", "!"]);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "deque_extend_front", issue = "146975")]
    pub fn prepend_from_within<R>(&mut self, src: R)
    where
        R: RangeBounds<usize>,
    {
        let range = slice::range(src, ..self.len());
        self.reserve(range.len());

        // SAFETY:
        // - `slice::range` guarantees that the given range is valid for indexing self
        // - at least `range.len()` additional space is available
        unsafe {
            self.spec_prepend_from_within(range);
        }
    }
}

/// Associated functions have the following preconditions:
///
/// - `src` needs to be a valid range: `src.start <= src.end <= self.len()`.
/// - The buffer must have enough spare capacity: `self.capacity() - self.len() >= src.len()`.
#[cfg(not(no_global_oom_handling))]
trait SpecExtendFromWithin {
    unsafe fn spec_extend_from_within(&mut self, src: Range<usize>);

    unsafe fn spec_prepend_from_within(&mut self, src: Range<usize>);
}

#[cfg(not(no_global_oom_handling))]
impl<T: Clone, A: Allocator> SpecExtendFromWithin for VecDeque<T, A> {
    default unsafe fn spec_extend_from_within(&mut self, src: Range<usize>) {
        let dst = self.len();
        let count = src.end - src.start;
        let src = src.start;

        // SAFETY:
        // - Ranges do not overlap: src entirely spans initialized values, dst entirely spans uninitialized values.
        // - Ranges are in bounds: guaranteed by the caller.
        let ranges = unsafe { self.nonoverlapping_ranges(src, dst, count, self.head) };

        // `len` is updated after every clone to prevent leaking and
        // leave the deque in the right state when a clone implementation panics

        for (src, dst, count) in ranges {
            for offset in 0..count {
                // SAFETY: The allocations of `dst` and `src` go up to `count` elems,
                // and `nonoverlapping_ranges` ensures `dst` and `src` are valid
                // for writes and reads respectively.
                unsafe { dst.add(offset).write((*src.add(offset)).clone()) };
                self.len += 1;
            }
        }
    }

    default unsafe fn spec_prepend_from_within(&mut self, src: Range<usize>) {
        let dst = 0;
        let count = src.end - src.start;
        let src = src.start + count;

        let new_head = self.wrap_sub(self.head, count);
        let cap = self.capacity();

        // SAFETY:
        // - Ranges do not overlap: src entirely spans initialized values, dst entirely spans uninitialized values.
        // - Ranges are in bounds: guaranteed by the caller.
        let ranges = unsafe { self.nonoverlapping_ranges(src, dst, count, new_head) };

        // Cloning is done in reverse because we prepend to the front of the deque,
        // we can't get holes in the *logical* buffer.
        // `head` and `len` are updated after every clone to prevent leaking and
        // leave the deque in the right state when a clone implementation panics

        // Clone the first range
        let (src, dst, count) = ranges[1];
        for offset in (0..count).rev() {
            // ignore-tidy-undocumented-unsafe
            unsafe { dst.add(offset).write((*src.add(offset)).clone()) };
            // ignore-tidy-undocumented-unsafe
            self.head = unsafe { self.head.sub(1) };
            self.len += 1;
        }

        // Clone the second range
        let (src, dst, count) = ranges[0];
        let mut iter = (0..count).rev();
        if let Some(offset) = iter.next() {
            // ignore-tidy-undocumented-unsafe
            unsafe { dst.add(offset).write((*src.add(offset)).clone()) };
            // After the first clone of the second range, wrap `head` around
            if self.head.is_zero() {
                // SAFETY: the wrapped index may be temporarily equal to the capacity even if it
                // is not zero, because we subtract it one line below.
                // FIXME: should `from_arbitrary_number` be unsafe? its docs imply so...
                self.head = WrappedIndex::from_arbitrary_number(cap);
            }
            // ignore-tidy-undocumented-unsafe
            self.head = unsafe { self.head.sub(1) };
            self.len += 1;

            // Continue like normal
            for offset in iter {
                // ignore-tidy-undocumented-unsafe
                unsafe { dst.add(offset).write((*src.add(offset)).clone()) };
                // ignore-tidy-undocumented-unsafe
                self.head = unsafe { self.head.sub(1) };
                self.len += 1;
            }
        }
    }
}

#[cfg(not(no_global_oom_handling))]
impl<T: TrivialClone, A: Allocator> SpecExtendFromWithin for VecDeque<T, A> {
    unsafe fn spec_extend_from_within(&mut self, src: Range<usize>) {
        let dst = self.len();
        let count = src.end - src.start;
        let src = src.start;

        // SAFETY:
        // - Ranges do not overlap: src entirely spans initialized values, dst entirely spans uninitialized values.
        // - Ranges are in bounds: guaranteed by the caller.
        let ranges = unsafe { self.nonoverlapping_ranges(src, dst, count, self.head) };
        for (src, dst, count) in ranges {
            // SAFETY: Ditto.
            unsafe { ptr::copy_nonoverlapping(src, dst, count) };
        }

        // SAFETY:
        // - The elements were just initialized by `copy_nonoverlapping`
        self.len += count;
    }

    unsafe fn spec_prepend_from_within(&mut self, src: Range<usize>) {
        let dst = 0;
        let count = src.end - src.start;
        let src = src.start + count;

        let new_head = self.wrap_sub(self.head, count);

        // SAFETY:
        // - Ranges do not overlap: src entirely spans initialized values, dst entirely spans uninitialized values.
        // - Ranges are in bounds: guaranteed by the caller.
        let ranges = unsafe { self.nonoverlapping_ranges(src, dst, count, new_head) };
        for (src, dst, count) in ranges {
            // SAFETY: Ditto.
            unsafe { ptr::copy_nonoverlapping(src, dst, count) };
        }

        // SAFETY:
        // - The elements were just initialized by `copy_nonoverlapping`
        self.head = new_head;
        self.len += count;
    }
}

use index::{WrappedIndex, wrap_index};

// The code is separated into a module to make it harder to construct a BufferIndex without
// going through wrapping.
mod index {
    use core::cmp::Ordering;

    /// Returns the index in the underlying buffer for a given logical element index.
    #[inline]
    pub(super) fn wrap_index(logical_index: usize, capacity: usize) -> WrappedIndex
    //@ req true;
    //@ ens result.0 == (if logical_index >= capacity { logical_index - capacity } else { logical_index });
    /*@
    safety_proof {
        let r = call();
        close collections::vec_deque::index::WrappedIndex_own(_t, r);
    }
    @*/
    {
        if cfg!(debug_assertions) { //~allow_dead_code
            if !((logical_index == 0 && capacity == 0)
                || logical_index < capacity
                || (logical_index - capacity) < capacity)
            {
                core::panicking::panic("assertion failed: (logical_index == 0 && capacity == 0) || logical_index < capacity ||\n    (logical_index - capacity) < capacity");
            }
        }
        if logical_index >= capacity {
            WrappedIndex(logical_index - capacity)
        } else {
            WrappedIndex(logical_index)
        }
    }

    /// Represents an index that can be safely used to index the VecDeque buffer.
    /// It exists as a separate type to avoid passing logical (unwrapped) indices to various
    /// VecDeque functions by accident.
    ///
    /// The invariant of this index is that it is always < VecDeque capacity, unless the VecDeque
    /// is empty (in that case the index can be 0 when the capacity is 0).
    #[derive(Copy, Clone, Debug, PartialOrd, Ord, PartialEq, Eq)]
    #[repr(transparent)]
    pub(super) struct WrappedIndex(usize);

    impl WrappedIndex {
        /// The newly constructed index has to be in-bounds for the VecDeque
        /// that uses the index.
        #[inline(always)]
        pub(super) fn from_arbitrary_number(index: usize) -> Self
        //@ req true;
        //@ ens result.0 == index;
        /*@
        safety_proof {
            let r = call();
            close collections::vec_deque::index::WrappedIndex_own(_t, r);
        }
        @*/
        {
            Self(index)
        }

        /// Safety invariant: the newly constructed index must still be in-bounds for the VecDeque
        #[inline(always)]
        pub(super) unsafe fn add(self, offset: usize) -> Self
        //@ req 0 <= self.0 &*& self.0 + offset <= usize::MAX;
        //@ ens result.0 == self.0 + offset;
        {
            Self(self.0 + offset)
        }

        /// Safety invariant: the newly constructed index must still be in-bounds for the VecDeque
        #[inline(always)]
        pub(super) unsafe fn sub(self, offset: usize) -> Self
        //@ req 0 <= self.0 &*& self.0 <= usize::MAX &*& offset <= self.0;
        //@ ens result.0 == self.0 - offset;
        {
            if cfg!(debug_assertions) { //~allow_dead_code
                if !(self.0 >= offset) {
                    unsafe { core::hint::unreachable_unchecked(); }
                }
            }
            Self(self.0 - offset)
        }

        #[inline(always)]
        pub(super) const fn zero() -> Self
        //@ req true;
        //@ ens result.0 == 0;
        /*@
        safety_proof {
            let r = call();
            close collections::vec_deque::index::WrappedIndex_own(_t, r);
        }
        @*/
        {
            Self(0)
        }

        #[inline(always)]
        pub(super) fn abs_diff(self, other: Self) -> usize
        //@ req true;
        //@ ens result == (if self.0 >= other.0 { self.0 - other.0 } else { other.0 - self.0 });
        /*@
        safety_proof {
            open collections::vec_deque::index::WrappedIndex_own(_t, self);
            open collections::vec_deque::index::WrappedIndex_own(_t, other);
            call();
        }
        @*/
        {
            super::usize_abs_diff__VeriFast_wrapper(self.0, other.0)
        }

        #[inline(always)]
        pub(super) fn as_index(self) -> usize
        //@ req true;
        //@ ens result == self.0;
        /*@
        safety_proof {
            open collections::vec_deque::index::WrappedIndex_own(_t, self);
            call();
        }
        @*/
        {
            self.0
        }

        #[inline(always)]
        pub(super) fn is_zero(self) -> bool
        //@ req true;
        //@ ens result == (self.0 == 0);
        /*@
        safety_proof {
            open collections::vec_deque::index::WrappedIndex_own(_t, self);
            call();
        }
        @*/
        {
            self.0 == 0
        }
    }

    impl core::ops::Add<usize> for WrappedIndex {
        // The output might not be wrapped anymore
        type Output = usize;

        #[inline(always)]
        fn add(self, rhs: usize) -> Self::Output {
            self.0 + rhs
        }
    }

    impl core::fmt::Display for WrappedIndex {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            self.0.fmt(f)
        }
    }

    impl core::cmp::PartialEq<usize> for WrappedIndex {
        #[inline(always)]
        fn eq(&self, other: &usize) -> bool {
            self.0.eq(other)
        }
    }

    impl core::cmp::PartialOrd<usize> for WrappedIndex {
        #[inline(always)]
        fn partial_cmp(&self, other: &usize) -> Option<Ordering> {
            self.0.partial_cmp(other)
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: PartialEq, A: Allocator> PartialEq for VecDeque<T, A> {
    fn eq(&self, other: &Self) -> bool {
        if self.len != other.len() {
            return false;
        }
        let (sa, sb) = self.as_slices();
        let (oa, ob) = other.as_slices();
        if sa.len() == oa.len() {
            sa == oa && sb == ob
        } else if sa.len() < oa.len() {
            // Always divisible in three sections, for example:
            // self:  [a b c|d e f]
            // other: [0 1 2 3|4 5]
            // front = 3, mid = 1,
            // [a b c] == [0 1 2] && [d] == [3] && [e f] == [4 5]
            let front = sa.len();
            let mid = oa.len() - front;

            let (oa_front, oa_mid) = oa.split_at(front);
            let (sb_mid, sb_back) = sb.split_at(mid);
            debug_assert_eq!(sa.len(), oa_front.len());
            debug_assert_eq!(sb_mid.len(), oa_mid.len());
            debug_assert_eq!(sb_back.len(), ob.len());
            sa == oa_front && sb_mid == oa_mid && sb_back == ob
        } else {
            let front = oa.len();
            let mid = sa.len() - front;

            let (sa_front, sa_mid) = sa.split_at(front);
            let (ob_mid, ob_back) = ob.split_at(mid);
            debug_assert_eq!(sa_front.len(), oa.len());
            debug_assert_eq!(sa_mid.len(), ob_mid.len());
            debug_assert_eq!(sb.len(), ob_back.len());
            sa_front == oa && sa_mid == ob_mid && sb == ob_back
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Eq, A: Allocator> Eq for VecDeque<T, A> {}

__impl_slice_eq1! { [] VecDeque<T, A>, Vec<U, A>, }
__impl_slice_eq1! { [] VecDeque<T, A>, &[U], }
__impl_slice_eq1! { [] VecDeque<T, A>, &mut [U], }
__impl_slice_eq1! { [const N: usize] VecDeque<T, A>, [U; N], }
__impl_slice_eq1! { [const N: usize] VecDeque<T, A>, &[U; N], }
__impl_slice_eq1! { [const N: usize] VecDeque<T, A>, &mut [U; N], }

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: PartialOrd, A: Allocator> PartialOrd for VecDeque<T, A> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        self.iter().partial_cmp(other.iter())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Ord, A: Allocator> Ord for VecDeque<T, A> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.iter().cmp(other.iter())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Hash, A: Allocator> Hash for VecDeque<T, A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_length_prefix(self.len);
        // It's not possible to use Hash::hash_slice on slices
        // returned by as_slices method as their length can vary
        // in otherwise identical deques.
        //
        // Hasher only guarantees equivalence for the exact same
        // set of calls to its methods.
        self.iter().for_each(|elem| elem.hash(state));
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> Index<usize> for VecDeque<T, A> {
    type Output = T;

    #[inline]
    fn index(&self, index: usize) -> &T {
        self.get(index).expect("out of bounds access")
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> IndexMut<usize> for VecDeque<T, A> {
    #[inline]
    fn index_mut<'a>(&'a mut self, index: usize) -> &'a mut T
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        full_borrow(?k, <VecDeque<T, A>>.full_borrow_content(t, self)) &*&
        [?qa]lifetime_token(k);
    @*/
    /*@
    ens thread_token(t) &*&
        [qa]lifetime_token(k) &*&
        full_borrow(k, <T>.full_borrow_content(t, result));
    @*/
    /*@
    safety_proof {
        call();
    }
    @*/
    {
        let r;
        {
            //@ let_lft 'b = k;
            let opt = self.get_mut/*@::<T, A, 'b>@*/(index);
            r = unsafe { Option_expect_ref_mut__VeriFast_wrapper/*@::<T, 'b, 'static>@*/(opt, "out of bounds access") };
        }
        r
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T> FromIterator<T> for VecDeque<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> VecDeque<T> {
        SpecFromIter::spec_from_iter(iter.into_iter())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> IntoIterator for VecDeque<T, A> {
    type Item = T;
    type IntoIter = IntoIter<T, A>;

    /// Consumes the deque into a front-to-back iterator yielding elements by
    /// value.
    fn into_iter(self) -> IntoIter<T, A> {
        IntoIter::new(self)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, A: Allocator> IntoIterator for &'a VecDeque<T, A> {
    type Item = &'a T;
    type IntoIter = Iter<'a, T>;

    fn into_iter(self) -> Iter<'a, T> {
        self.iter()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, A: Allocator> IntoIterator for &'a mut VecDeque<T, A> {
    type Item = &'a mut T;
    type IntoIter = IterMut<'a, T>;

    fn into_iter(self) -> IterMut<'a, T> {
        self.iter_mut()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> Extend<T> for VecDeque<T, A> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        <Self as SpecExtend<T, I::IntoIter>>::spec_extend(self, iter.into_iter());
    }

    #[inline]
    fn extend_one(&mut self, elem: T) {
        self.push_back(elem);
    }

    #[inline]
    fn extend_reserve(&mut self, additional: usize) {
        self.reserve(additional);
    }

    #[inline]
    unsafe fn extend_one_unchecked(&mut self, item: T) {
        // SAFETY: Our preconditions ensure the space has been reserved, and `extend_reserve` is implemented correctly.
        unsafe {
            self.push_unchecked(item);
        }
    }
}

#[stable(feature = "extend_ref", since = "1.2.0")]
impl<'a, T: 'a + Copy, A: Allocator> Extend<&'a T> for VecDeque<T, A> {
    fn extend<I: IntoIterator<Item = &'a T>>(&mut self, iter: I) {
        self.spec_extend(iter.into_iter());
    }

    #[inline]
    fn extend_one(&mut self, &elem: &'a T) {
        self.push_back(elem);
    }

    #[inline]
    fn extend_reserve(&mut self, additional: usize) {
        self.reserve(additional);
    }

    #[inline]
    unsafe fn extend_one_unchecked(&mut self, &item: &'a T) {
        // SAFETY: Our preconditions ensure the space has been reserved, and `extend_reserve` is implemented correctly.
        unsafe {
            self.push_unchecked(item);
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: fmt::Debug, A: Allocator> fmt::Debug for VecDeque<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

#[stable(feature = "vecdeque_vec_conversions", since = "1.10.0")]
impl<T, A: AllocatorNightly> From<Vec<T, A>> for VecDeque<T, A> {
    /// Turn a [`Vec<T>`] into a [`VecDeque<T>`].
    ///
    /// [`Vec<T>`]: crate::vec::Vec
    /// [`VecDeque<T>`]: crate::collections::VecDeque
    ///
    /// This conversion is guaranteed to run in *O*(1) time
    /// and to not re-allocate the `Vec`'s buffer or allocate
    /// any additional memory.
    #[inline]
    fn from(other: Vec<T, A>) -> Self {
        let (ptr, len, cap, alloc) = other.into_raw_parts_with_allocator();
        Self {
            head: WrappedIndex::zero(),
            len,
            // ignore-tidy-undocumented-unsafe
            buf: unsafe { RawVec::from_raw_parts_in(ptr, cap, alloc) },
        }
    }
}

#[stable(feature = "vecdeque_vec_conversions", since = "1.10.0")]
impl<T, A: Allocator> From<VecDeque<T, A>> for Vec<T, A> {
    /// Turn a [`VecDeque<T>`] into a [`Vec<T>`].
    ///
    /// [`Vec<T>`]: crate::vec::Vec
    /// [`VecDeque<T>`]: crate::collections::VecDeque
    ///
    /// This never needs to re-allocate, but does need to do *O*(*n*) data movement if
    /// the circular buffer doesn't happen to be at the beginning of the allocation.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// // This one is *O*(1).
    /// let deque: VecDeque<_> = (1..5).collect();
    /// let ptr = deque.as_slices().0.as_ptr();
    /// let vec = Vec::from(deque);
    /// assert_eq!(vec, [1, 2, 3, 4]);
    /// assert_eq!(vec.as_ptr(), ptr);
    ///
    /// // This one needs data rearranging.
    /// let mut deque: VecDeque<_> = (1..5).collect();
    /// deque.push_front(9);
    /// deque.push_front(8);
    /// let ptr = deque.as_slices().1.as_ptr();
    /// let vec = Vec::from(deque);
    /// assert_eq!(vec, [8, 9, 1, 2, 3, 4]);
    /// assert_eq!(vec.as_ptr(), ptr);
    /// ```
    fn from(mut other: VecDeque<T, A>) -> Self {
        other.make_contiguous();

        // ignore-tidy-undocumented-unsafe
        unsafe {
            let other = ManuallyDrop::new(other);
            let buf = other.buf.ptr();
            let len = other.len();
            let cap = other.capacity();
            let alloc = ptr::read(other.allocator());

            if !other.head.is_zero() {
                ptr::copy(buf.add(other.head.as_index()), buf, len);
            }
            Vec::from_raw_parts_in(buf, len, cap, alloc)
        }
    }
}

#[stable(feature = "std_collections_from_array", since = "1.56.0")]
impl<T, const N: usize> From<[T; N]> for VecDeque<T> {
    /// Converts a `[T; N]` into a `VecDeque<T>`.
    ///
    /// ```
    /// use std::collections::VecDeque;
    ///
    /// let deq1 = VecDeque::from([1, 2, 3, 4]);
    /// let deq2: VecDeque<_> = [1, 2, 3, 4].into();
    /// assert_eq!(deq1, deq2);
    /// ```
    fn from(arr: [T; N]) -> Self {
        let mut deq = VecDeque::with_capacity(N);
        let arr = ManuallyDrop::new(arr);
        if !<T>::IS_ZST {
            // SAFETY: VecDeque::with_capacity ensures that there is enough capacity.
            unsafe {
                ptr::copy_nonoverlapping(arr.as_ptr(), deq.ptr(), N);
            }
        }
        deq.head = WrappedIndex::zero();
        deq.len = N;
        deq
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use core::kani;

    use crate::collections::VecDeque;

    #[kani::proof]
    fn check_vecdeque_swap() {
        // The array's length is set to an arbitrary value, which defines its size.
        // In this case, implementing a dynamic array is not possible using any_array
        // The more elements in the array the longer the veification time.
        const ARRAY_LEN: usize = 40;
        let mut arr: [u32; ARRAY_LEN] = kani::Arbitrary::any_array();
        let mut deque: VecDeque<u32> = VecDeque::from(arr);
        let len = deque.len();

        // Generate valid indices within bounds
        let i = kani::any_where(|&x: &usize| x < len);
        let j = kani::any_where(|&x: &usize| x < len);

        // Capture the elements at i and j before the swap
        let elem_i_before = deque[i];
        let elem_j_before = deque[j];

        // Perform the swap
        deque.swap(i, j);

        // Postcondition: Verify elements have swapped places
        assert_eq!(deque[i], elem_j_before);
        assert_eq!(deque[j], elem_i_before);

        // Ensure other elements remain unchanged
        let k = kani::any_where(|&x: &usize| x < len);
        if k != i && k != j {
            assert!(deque[k] == arr[k]);
        }
    }
}
