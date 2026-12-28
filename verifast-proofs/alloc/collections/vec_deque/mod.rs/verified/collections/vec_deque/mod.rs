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

//@ use raw_vec::{RawVec, RawVec_inv2, logical_capacity};
//@ use std::alloc::alloc_id_t;
//@ use collections::vec_deque::VecDeque;
//@ use collections::vec_deque::index::WrappedIndex;

unsafe fn range_contains__VeriFast_wrapper(range: core::ops::RangeInclusive<usize>, item: usize) -> bool
//@ req true;
//@ ens result == (!range.exhausted && range.start <= item && item <= range.end);
//@ on_unwind_ens false;
//@ assume_correct
{
    range.contains(&item)
}

// Used for the shrink guard, whose value contains only a reborrow and indices.
// Forgetting the value leaves all external storage untouched.
unsafe fn forget_guard__VeriFast_wrapper<G>(guard: G)
//@ req true;
//@ ens true;
//@ on_unwind_ens false;
//@ assume_correct
{
    mem::forget(guard);
}

/*@

fix wrap_once(i: usize, cap: usize) -> usize {
    if i < cap { i } else { i - cap }
}

fix in_ring(i: usize, cap: usize) -> bool {
    0 <= i && (i < cap || i == 0 && cap == 0)
}

fix segment<T>(xs: list<T>, start: usize, count: usize) -> list<T> {
    take(count, drop(start, xs))
}

fix copy_bytes(bytes: list<option<u8>>, src: usize, dst: usize, count: usize) -> list<option<u8>> {
    append(take(dst, bytes), append(segment(bytes, src, count), drop(dst + count, bytes)))
}

fix copy_slots<T>(bytes: list<option<u8>>, src: usize, dst: usize, count: usize) -> list<option<u8>> {
    copy_bytes(bytes, src * std::mem::size_of::<T>(), dst * std::mem::size_of::<T>(), count * std::mem::size_of::<T>())
}

fix replace_bytes(bytes: list<option<u8>>, start: usize, copied: list<option<u8>>) -> list<option<u8>> {
    append(take(start, bytes), append(copied, drop(start + length(copied), bytes)))
}

fix slice_copy_bytes<T>(bytes: list<option<u8>>, source: list<option<u8>>, cap: usize, dst: usize, count: usize) -> list<option<u8>> {
    if count <= cap - dst {
        replace_bytes(bytes, dst * std::mem::size_of::<T>(), source)
    } else {
        replace_bytes(
            replace_bytes(bytes, dst * std::mem::size_of::<T>(), take((cap - dst) * std::mem::size_of::<T>(), source)),
            0,
            drop((cap - dst) * std::mem::size_of::<T>(), source))
    }
}

fix growth_bytes<T>(bytes: list<option<u8>>, cap: usize, old_cap: usize, head: usize, len: usize) -> list<option<u8>> {
    if head <= old_cap - len {
        bytes
    } else if old_cap - head > len - (old_cap - head) && cap - old_cap >= len - (old_cap - head) {
        copy_slots::<T>(bytes, 0, old_cap, len - (old_cap - head))
    } else {
        copy_slots::<T>(bytes, head, cap - (old_cap - head), old_cap - head)
    }
}

fix growth_head(cap: usize, old_cap: usize, head: usize, len: usize) -> usize {
    if head <= old_cap - len {
        head
    } else if old_cap - head > len - (old_cap - head) && cap - old_cap >= len - (old_cap - head) {
        head
    } else {
        cap - (old_cap - head)
    }
}

fix shrink_tail_outside(cap: usize, target: usize, head: usize, len: usize) -> bool {
    target < head + len && head + len <= cap
}

fix shrink_head(cap: usize, target: usize, head: usize, len: usize) -> usize {
    if len == 0 || head >= target && shrink_tail_outside(cap, target, head, len) {
        0
    } else if cap - head < len {
        target - (cap - head)
    } else {
        head
    }
}

fix shrink_bytes<T>(before: list<option<u8>>, cap: usize, target: usize, head: usize, len: usize) -> list<option<u8>> {
    if len == 0 {
        before
    } else if shrink_tail_outside(cap, target, head, len) {
        if head >= target {
            copy_slots::<T>(before, head, 0, len)
        } else {
            copy_slots::<T>(before, target, 0, head + len - target)
        }
    } else if cap - head < len {
        copy_slots::<T>(before, head, target - (cap - head), cap - head)
    } else {
        before
    }
}

fix abort_head(cap: usize, target: usize, head: usize, len: usize, old_head: usize) -> usize {
    if head <= target - len ||
        len - (target - head) <= target - head && len - (target - head) <= cap - target {
        head
    } else {
        old_head
    }
}

fix abort_bytes<T>(prepared: list<option<u8>>, cap: usize, target: usize, head: usize, len: usize, old_head: usize) -> list<option<u8>> {
    if head <= target - len {
        prepared
    } else if len - (target - head) <= target - head && len - (target - head) <= cap - target {
        copy_slots::<T>(prepared, 0, target, len - (target - head))
    } else {
        copy_slots::<T>(prepared, head, old_head, target - head)
    }
}

fix ring_segments<T>(xs: list<T>, cap: usize, head: usize, len: usize) -> list<T> {
    if len <= cap - head {
        segment(xs, head, len)
    } else {
        append(drop(head, xs), take(len - (cap - head), xs))
    }
}

lem ring_pop_front<X>(slots: list<X>, cap: usize, head: usize, count: usize)
    req length(slots) == cap &*& 0 <= head &*& head < cap &*& 0 < count &*& count <= cap;
    ens ring_segments(slots, cap, head, count) ==
        cons(nth(head, slots), ring_segments(slots, cap, wrap_once(head + 1, cap), count - 1));
{
    length_drop(head, slots);
    nth_drop(0, head, slots);
    drop_n_plus_one(head, slots);
    match drop(head, slots) {
        nil => {}
        cons(first, rest) => {
            if head + 1 == cap {
                assert length(rest) == 0;
                match rest { nil => {} cons(x, xs) => { length_nonnegative(xs); } }
            }
        }
    }
}

lem deque_take_last<X>(xs: list<X>, n: usize)
    req 0 <= n &*& n < length(xs);
    ens take(n + 1, xs) == append(take(n, xs), [nth(n, xs)]);
{
    match xs {
        nil => {}
        cons(x, rest) => {
            if n != 0 { deque_take_last(rest, n - 1); }
        }
    }
}

lem ring_pop_back<X>(slots: list<X>, cap: usize, head: usize, count: usize)
    req length(slots) == cap &*& 0 <= head &*& head < cap &*& 0 < count &*& count <= cap;
    ens ring_segments(slots, cap, head, count) ==
        append(ring_segments(slots, cap, head, count - 1), [nth(wrap_once(head + count - 1, cap), slots)]) &*&
        length(ring_segments(slots, cap, head, count - 1)) == count - 1;
{
    let front = cap - head;
    let suffix = drop(head, slots);
    length_drop(head, slots);
    if count <= front {
        deque_take_last(suffix, count - 1);
        nth_drop(count - 1, head, slots);
        length_take(count - 1, suffix);
    } else {
        let back = count - front;
        deque_take_last(slots, back - 1);
        length_take(back - 1, slots);
        append_assoc(suffix, take(back - 1, slots), [nth(back - 1, slots)]);
        if back == 1 { take_length(suffix); }
    }
}

// The insertion slot is outside the old logical sequence. Its previous
// representation can be initialized when a move has left stale bytes there.
lem ring_insert<X>(prefix: list<X>, previous: X, suffix: list<X>, value: X,
                   cap: usize, head: usize, len: usize, front: bool)
    req 0 <= head &*& head < cap &*& 0 <= len &*& len < cap &*&
        length(prefix) == (if front { if head == 0 { cap - 1 } else { head - 1 } } else { wrap_once(head + len, cap) }) &*&
        length(suffix) == cap - length(prefix) - 1;
    ens ring_segments(append(prefix, cons(value, suffix)), cap, if front { length(prefix) } else { head }, len + 1) ==
        (if front { cons(value, ring_segments(append(prefix, cons(previous, suffix)), cap, head, len)) } else {
            append(ring_segments(append(prefix, cons(previous, suffix)), cap, head, len), [value]) });
{
    let off = length(prefix);
    let before = append(prefix, cons(previous, suffix));
    let after = append(prefix, cons(value, suffix));
    nth_append_r(prefix, cons(value, suffix), 0);
    if front {
        if head == 0 {
            take_append_l(len, prefix, cons(previous, suffix));
            take_append_l(len, prefix, cons(value, suffix));
        } else {
            drop_append(off, prefix, cons(previous, suffix));
            drop_append(off, prefix, cons(value, suffix));
            drop_n_plus_one(off, before);
            drop_n_plus_one(off, after);
            if cap - head < len {
                take_append_l(len - (cap - head), prefix, cons(previous, suffix));
                take_append_l(len - (cap - head), prefix, cons(value, suffix));
            }
        }
        ring_pop_front(after, cap, off, len + 1);
    } else {
        if head + len < cap {
            let lead = take(head, prefix);
            let live = drop(head, prefix);
            append_take_drop_n(prefix, head);
            length_take(head, prefix);
            length_drop(head, prefix);
            append_assoc(lead, live, cons(previous, suffix));
            append_assoc(lead, live, cons(value, suffix));
            drop_append(head, lead, append(live, cons(previous, suffix)));
            drop_append(head, lead, append(live, cons(value, suffix)));
            take_append_l(len, live, cons(previous, suffix));
            take_append_l(len, live, cons(value, suffix));
        } else {
            drop_append(head, prefix, cons(previous, suffix));
            drop_append(head, prefix, cons(value, suffix));
            take_append_l(off, prefix, cons(previous, suffix));
            take_append_l(off, prefix, cons(value, suffix));
        }
        ring_pop_back(after, cap, head, len + 1);
    }
}

fix init_mask<T>(bytes: list<option<u8>>, cap: usize) -> list<option<T>> {
    vals__of_u8s_::<T>(bytes, cap)
}

fix deque_capacity<T>(capacity: usize) -> usize {
    if std::mem::size_of::<T>() == 0 { usize::MAX } else { capacity }
}

fix deque_wrapping_add(a: usize, b: usize) -> usize {
    if a + b <= usize::MAX { a + b } else { a + b - (usize::MAX + 1) }
}

fix back_slot(head: usize, len: usize, cap: usize) -> usize {
    wrap_once(deque_wrapping_add(head, len), cap)
}

fix front_slot(head: usize, cap: usize) -> usize {
    wrap_once(deque_wrapping_add(std::num::wrapping_sub_usize(head, 1), cap), cap)
}

fix forward_distance(cap: usize, src: usize, dst: usize) -> usize {
    if src <= dst { dst - src } else { cap - src + dst }
}

fix ring_copy_min_distance(cap: usize, src: usize, dst: usize) -> usize {
    if forward_distance(cap, src, dst) <= cap - forward_distance(cap, src, dst) {
        forward_distance(cap, src, dst)
    } else {
        cap - forward_distance(cap, src, dst)
    }
}

inductive copy_step = copy_step(source: usize, destination: usize, count: usize);

fix wrapping_copy_steps(src: usize, dst: usize, len: usize, src_room: usize, dst_room: usize, forward: bool) -> list<copy_step> {
    if len <= src_room && len <= dst_room {
        [copy_step(src, dst, len)]
    } else if len <= src_room {
        if forward {
            [copy_step(src + dst_room, 0, len - dst_room), copy_step(src, dst, dst_room)]
        } else {
            [copy_step(src, dst, dst_room), copy_step(src + dst_room, 0, len - dst_room)]
        }
    } else if len <= dst_room {
        if forward {
            [copy_step(0, dst + src_room, len - src_room), copy_step(src, dst, src_room)]
        } else {
            [copy_step(src, dst, src_room), copy_step(0, dst + src_room, len - src_room)]
        }
    } else if forward {
        [copy_step(0, src_room - dst_room, len - src_room),
         copy_step(src + dst_room, 0, src_room - dst_room),
         copy_step(src, dst, dst_room)]
    } else {
        [copy_step(src, dst, src_room),
         copy_step(0, dst + src_room, dst_room - src_room),
         copy_step(dst_room - src_room, 0, len - dst_room)]
    }
}

fix apply_copy_steps<T>(bytes: list<option<u8>>, steps: list<copy_step>) -> list<option<u8>> {
    match steps {
        nil => bytes,
        cons(step, rest) => apply_copy_steps::<T>(copy_slots::<T>(bytes, step.source, step.destination, step.count), rest),
    }
}

fix wrapping_copy_bytes<T>(bytes: list<option<u8>>, cap: usize, src: usize, dst: usize, count: usize) -> list<option<u8>> {
    if std::mem::size_of::<T>() == 0 || src == dst || count == 0 {
        bytes
    } else {
        apply_copy_steps::<T>(bytes, wrapping_copy_steps(src, dst, count, cap - src, cap - dst, forward_distance(cap, src, dst) < count))
    }
}

// The deque header can already describe the new logical range while this slot
// is still vacant. The values' ownership does not depend on the slot address.
pred partial_ring<T>(t: thread_id_t, k: lifetime_t, slot: *T, count: usize, values: list<T>, state: option<T>) =
    points_to_at_lft_(k, slot, state) &*& foreach(values, own::<T>(t)) &*& length(values) == count;

pred buf_mem<T, A>(t: thread_id_t, buf: RawVec<T, A>,
                  id: alloc_id_t, p: *T, cap: usize, bytes: list<option<u8>>) =
    raw_vec::RawVec(t, buf, id, p, cap) &*&
    array_at_lft_(id.lft, p as *u8, cap * std::mem::size_of::<T>(), bytes);

// Preparation copies representations. Old bytes outside its destination
// survive, including the old tail at target when only that tail was copied.
pred prepared_shrink<T, A>(t: thread_id_t, d: VecDeque<T, A>, old_head: usize, target: usize,
                           id: alloc_id_t, p: *T, cap: usize, before: list<option<u8>>) =
    0 < std::mem::size_of::<T>() &*&
    in_ring(old_head, cap) == true &*& 0 <= d.len &*& d.len <= target &*& target < cap &*&
    length(before) == cap * std::mem::size_of::<T>() &*&
    d.head.0 == shrink_head(cap, target, old_head, d.len) &*&
    buf_mem(t, d.buf, id, p, cap, shrink_bytes::<T>(before, cap, target, old_head, d.len));

lem deque_raw_geometry<T, A>()
    req raw_vec::RawVec::<T, A>(?t, ?buf, ?id, ?p, ?cap);
    ens raw_vec::RawVec::<T, A>(t, buf, id, p, cap) &*&
        p == buf.inner.ptr.as_ptr() as *T &*&
        cap == raw_vec::logical_capacity(buf.inner.cap, std::mem::size_of::<T>());
{
    open raw_vec::RawVec(t, buf, id, p, cap);
    open raw_vec::RawVecInner(t, buf.inner, ?layout, id, ?bytes, cap);
    close raw_vec::RawVecInner(t, buf.inner, layout, id, bytes, cap);
    close raw_vec::RawVec(t, buf, id, p, cap);
}

lem deque_byte_offset<T>(p: *T, cap: usize, start: usize, count: usize)
    req array_at_lft_(?k, p as *u8, cap * std::mem::size_of::<T>(), ?bytes) &*&
        0 <= start &*& 0 <= count &*& start + count <= cap;
    ens array_at_lft_(k, p as *u8, cap * std::mem::size_of::<T>(), bytes) &*&
        pointer_within_limits(p + start) == true &*& (start + count) * std::mem::size_of::<T>() <= cap * std::mem::size_of::<T>();
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    let size = std::mem::size_of::<T>();
    mul_mono_l(0, start, size);
    mul_mono_l(start, start + count, size);
    mul_mono_l(start + count, cap, size);
    array_at_lft__split(p as *u8, start * size);
    assert array_at_lft_(k, p as *u8 + start * size, _, _);
    array_at_lft__join(p as *u8);
}

lem deque_pointer_zero<T>(p: *T)
    req true;
    ens p + 0 == p;
{
    assert 0 * std::mem::size_of::<T>() == 0;
    match p as pointer {
        pointer_ctor(provenance, address, metadata) => {}
    }
}

lem deque_nonnull_offset<T>(p: *T, offset: usize)
    req p as usize != 0 &*& pointer_within_limits(p) == true &*& 0 <= offset;
    ens p + offset != 0 &*& (p + offset) as usize != 0;
{
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, offset, std::mem::size_of::<T>());
    match p as pointer {
        pointer_ctor(provenance, address, metadata) => {}
    }
}

lem deque_pointer_offsets<T>(p: *T, first: usize, second: usize)
    req 0 <= first &*& 0 <= second;
    ens p + (first + second) == p + first + second;
{
    let size = std::mem::size_of::<T>();
    let i = 0;
    while i < second
        inv 0 <= i &*& i <= second &*& (first + i) * size == first * size + i * size;
        decreases second - i;
    {
        i = i + 1;
    }
}

lem deque_drop_drop<X>(bytes: list<X>, start: usize, count: usize)
    req 0 <= start &*& 0 <= count &*& start + count <= length(bytes);
    ens drop(count, drop(start, bytes)) == drop(start + count, bytes);
{
    match bytes {
        nil => {}
        cons(byte, rest) => {
            if start != 0 {
                deque_drop_drop(rest, start - 1, count);
            }
        }
    }
}

lem copy_preserves_suffix(bytes: list<option<u8>>, src: usize, dst: usize, count: usize, start: usize)
    req 0 <= src &*& 0 <= dst &*& 0 <= count &*& src + count <= length(bytes) &*&
        dst + count <= start &*& start <= length(bytes);
    ens drop(start, copy_bytes(bytes, src, dst, count)) == drop(start, bytes);
{
    let copied = segment(bytes, src, count);
    length_drop(src, bytes);
    length_take(count, drop(src, bytes));
    length_take(dst, bytes);
    drop_append(start, take(dst, bytes), append(copied, drop(dst + count, bytes)));
    drop_append(start - dst, copied, drop(dst + count, bytes));
    deque_drop_drop(bytes, dst + count, start - dst - count);
}

lem deque_take_take<X>(xs: list<X>, n: usize, m: usize)
    req 0 <= n &*& n <= m &*& m <= length(xs);
    ens take(n, take(m, xs)) == take(n, xs);
{
    match xs {
        nil => {}
        cons(x, tail) => {
            if n != 0 { deque_take_take(tail, n - 1, m - 1); }
        }
    }
}

lem deque_segment_take<X>(xs: list<X>, start: usize, count: usize, end: usize)
    req 0 <= start &*& 0 <= count &*& start + count <= end &*& end <= length(xs);
    ens segment(take(end, xs), start, count) == segment(xs, start, count);
{
    match xs {
        nil => {}
        cons(x, tail) => {
            if start == 0 {
                deque_take_take(xs, count, end);
            } else {
                deque_segment_take(tail, start - 1, count, end - 1);
            }
        }
    }
}

lem deque_segment_append<X>(left: list<X>, right: list<X>, start: usize, count: usize)
    req 0 <= start &*& 0 <= count &*& start + count <= length(left) + length(right) &*&
        (start + count <= length(left) || length(left) <= start);
    ens segment(append(left, right), start, count) ==
        (if start + count <= length(left) { segment(left, start, count) }
         else { segment(right, start - length(left), count) });
{
    if start + count <= length(left) {
        take_append_l(start + count, left, right);
        deque_segment_take(append(left, right), start, count, start + count);
        deque_segment_take(left, start, count, start + count);
    } else {
        drop_append(start, left, right);
    }
}

lem deque_copy_slot<T>(bytes: list<option<u8>>, cap: usize, src: usize, dst: usize, count: usize, i: usize)
    req length(bytes) == cap * std::mem::size_of::<T>() &*&
        0 <= i &*& i < cap &*& 0 <= src &*& 0 <= dst &*& 0 <= count &*&
        src + count <= cap &*& dst + count <= cap;
    ens length(copy_slots::<T>(bytes, src, dst, count)) == length(bytes) &*&
        nth(i, init_mask::<T>(copy_slots::<T>(bytes, src, dst, count), cap)) ==
        nth(if dst <= i && i < dst + count { src + i - dst } else { i }, init_mask::<T>(bytes, cap));
{
    let size = std::mem::size_of::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, dst, size);
    mul_mono_l(0, src, size);
    mul_mono_l(0, count, size);
    mul_mono_l(src + count, cap, size);
    mul_mono_l(dst + count, cap, size);
    mul_mono_l(0, i, size);
    mul_mono_l(i + 1, cap, size);
    let before = take(dst * size, bytes);
    let copied = segment(bytes, src * size, count * size);
    let after = drop((dst + count) * size, bytes);
    let out = copy_slots::<T>(bytes, src, dst, count);
    length_drop(src * size, bytes);
    length_take(count * size, drop(src * size, bytes));
    length_take(dst * size, bytes);
    length_drop((dst + count) * size, bytes);
    assert length(out) == length(bytes);
    let j = if dst <= i && i < dst + count { src + i - dst } else { i };
    if size == 0 {
        assert i * size == j * size;
    } else if i < dst {
        mul_mono_l(i + 1, dst, size);
        deque_segment_append(before, append(copied, after), i * size, size);
        deque_segment_take(bytes, i * size, size, dst * size);
    } else if i < dst + count {
        mul_mono_l(dst, i, size);
        mul_mono_l(i + 1, dst + count, size);
        mul_mono_l(1, size, 1);
        assert 0 < size;
        deque_segment_append(before, append(copied, after), i * size, size);
        deque_segment_append(copied, after, (i - dst) * size, size);
        deque_segment_take(drop(src * size, bytes), (i - dst) * size, size, count * size);
        deque_drop_drop(bytes, src * size, (i - dst) * size);
    } else {
        mul_mono_l(dst + count, i, size);
        deque_segment_append(before, append(copied, after), i * size, size);
        deque_segment_append(copied, after, (i - dst) * size, size);
        deque_drop_drop(bytes, (dst + count) * size, (i - dst - count) * size);
    }
    std::deque_decode_slot::<T>(bytes, cap, j);
    std::deque_decode_slot::<T>(out, cap, i);
}

fix copy_step_source(step: copy_step, i: usize) -> usize {
    if step.destination <= i && i < step.destination + step.count {
        step.source + i - step.destination
    } else {
        i
    }
}

fix copy_steps_source(steps: list<copy_step>, i: usize) -> usize {
    match steps {
        nil => i,
        cons(step, rest) => copy_step_source(step, copy_steps_source(rest, i)),
    }
}

fix valid_copy_steps(steps: list<copy_step>, cap: usize) -> bool {
    match steps {
        nil => true,
        cons(step, rest) => 0 <= step.source && 0 <= step.destination && 0 <= step.count &&
            step.source + step.count <= cap && step.destination + step.count <= cap &&
            valid_copy_steps(rest, cap),
    }
}

lem deque_copy_steps_slot<T>(bytes: list<option<u8>>, cap: usize, steps: list<copy_step>, i: usize)
    req length(bytes) == cap * std::mem::size_of::<T>() &*&
        0 <= i &*& i < cap &*& valid_copy_steps(steps, cap) == true;
    ens length(apply_copy_steps::<T>(bytes, steps)) == length(bytes) &*&
        0 <= copy_steps_source(steps, i) &*& copy_steps_source(steps, i) < cap &*&
        nth(i, init_mask::<T>(apply_copy_steps::<T>(bytes, steps), cap)) ==
            nth(copy_steps_source(steps, i), init_mask::<T>(bytes, cap));
{
    match steps {
        nil => {}
        cons(step, rest) => {
            deque_copy_slot::<T>(bytes, cap, step.source, step.destination, step.count, i);
            let copied = copy_slots::<T>(bytes, step.source, step.destination, step.count);
            deque_copy_steps_slot::<T>(copied, cap, rest, i);
            let j = copy_steps_source(rest, i);
            deque_copy_slot::<T>(bytes, cap, step.source, step.destination, step.count, j);
        }
    }
}

fix wrapped_copy_source(cap: usize, src: usize, dst: usize, count: usize, i: usize) -> usize {
    if forward_distance(cap, dst, i) < count {
        wrap_once(src + forward_distance(cap, dst, i), cap)
    } else { i }
}

// Read the copy schedule backwards at the queried destination slot. The
// single-overlap bound ensures an earlier step never overwrites its source.
lem deque_wrap_copy_slot<T>(bytes: list<option<u8>>, cap: usize,
                           src: usize, dst: usize, count: usize, i: usize)
    req length(bytes) == cap * std::mem::size_of::<T>() &*&
        0 <= i &*& i < cap &*& 0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        0 <= count &*& ring_copy_min_distance(cap, src, dst) + count <= cap;
    ens length(wrapping_copy_bytes::<T>(bytes, cap, src, dst, count)) == length(bytes) &*&
        nth(i, init_mask::<T>(wrapping_copy_bytes::<T>(bytes, cap, src, dst, count), cap)) ==
            nth(wrapped_copy_source(cap, src, dst, count, i), init_mask::<T>(bytes, cap));
{
    let j = wrapped_copy_source(cap, src, dst, count, i);
    assert 0 <= j && j < cap;
    if std::mem::size_of::<T>() == 0 {
        std::deque_decode_slot::<T>(bytes, cap, i);
        std::deque_decode_slot::<T>(bytes, cap, j);
    } else if src != dst && count != 0 {
        let forward = forward_distance(cap, src, dst) < count;
        let steps = wrapping_copy_steps(src, dst, count, cap - src, cap - dst, forward);
        assert valid_copy_steps(steps, cap) == true;
        deque_copy_steps_slot::<T>(bytes, cap, steps, i);
        assert copy_steps_source(steps, i) == j;
    }
}

lem deque_ring_nth<X>(slots: list<X>, cap: usize, head: usize, len: usize, i: usize)
    req length(slots) == cap &*& in_ring(head, cap) == true &*& 0 <= i &*& i < len &*& len <= cap;
    ens length(ring_segments(slots, cap, head, len)) == len &*&
        nth(i, ring_segments(slots, cap, head, len)) == nth(wrap_once(head + i, cap), slots);
{
    if len <= cap - head {
        length_drop(head, slots);
        length_take(len, drop(head, slots));
        nth_drop(i, head, slots);
    } else {
        let first = drop(head, slots);
        let second = take(len - (cap - head), slots);
        length_drop(head, slots);
        length_take(len - (cap - head), slots);
        if i < cap - head {
            nth_append(first, second, i);
            nth_drop(i, head, slots);
        } else {
            nth_append_r(first, second, i - (cap - head));
        }
    }
}

lem deque_ring_length<X>(slots: list<X>, cap: usize, head: usize, len: usize)
    req length(slots) == cap &*& in_ring(head, cap) == true &*& 0 <= len &*& len <= cap;
    ens length(ring_segments(slots, cap, head, len)) == len;
{
    if len != 0 { deque_ring_nth(slots, cap, head, len, 0); }
}

lem deque_map_length<X, Y>(f: fix(X, Y), xs: list<X>)
    req true;
    ens length(map(f, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(x, tail) => { deque_map_length(f, tail); }
    }
}

lem deque_wrap_offset(cap: usize, head: usize, start: usize, i: usize)
    req 0 < cap &*& 0 <= head &*& head < cap &*& 0 <= start &*& 0 <= i &*& start + i <= cap;
    ens wrap_once(wrap_once(head + start, cap) + i, cap) == wrap_once(head + start + i, cap) &*&
        (i == cap || forward_distance(cap, wrap_once(head + start, cap), wrap_once(head + start + i, cap)) == i);
{}

lem deque_wrap_add_index<T>(cap: usize, head: usize, i: usize)
    req in_ring(head, cap) == true &*& 0 <= i &*& i <= cap &*&
        (if std::mem::size_of::<T>() == 0 { cap == usize::MAX } else { cap <= isize::MAX });
    ens in_ring(wrap_once(deque_wrapping_add(head, i), cap), cap) == true &*&
        (std::mem::size_of::<T>() == 0 ||
            wrap_once(deque_wrapping_add(head, i), cap) == wrap_once(head + i, cap));
{}

lem deque_wrap_sub_index<T>(cap: usize, head: usize, i: usize)
    req in_ring(head, cap) == true &*& 0 <= i &*& i <= cap &*&
        (if std::mem::size_of::<T>() == 0 { cap == usize::MAX } else { cap <= isize::MAX });
    ens in_ring(wrap_once(deque_wrapping_add(std::num::wrapping_sub_usize(head, i), cap), cap), cap) == true &*&
        (std::mem::size_of::<T>() == 0 ||
            wrap_once(deque_wrapping_add(std::num::wrapping_sub_usize(head, i), cap), cap) ==
            (if head < i { head + cap - i } else { head - i }));
{}

lem deque_copy_half(cap: usize, src: usize, dst: usize, count: usize)
    req in_ring(src, cap) == true &*& in_ring(dst, cap) == true &*& 0 <= count &*& count + count <= cap;
    ens ring_copy_min_distance(cap, src, dst) + count <= cap;
{}

// Each logical run either moves in its entirety or avoids the copy destination.
lem deque_ring_move_run<T>(bytes: list<option<u8>>, cap: usize,
                           src: usize, dst: usize, count: usize,
                           head: usize, len: usize, start: usize,
                           next_head: usize, next_len: usize, next_start: usize,
                           n: usize, moved: bool)
    req length(bytes) == cap * std::mem::size_of::<T>() &*&
        in_ring(src, cap) == true &*& in_ring(dst, cap) == true &*&
        in_ring(head, cap) == true &*& in_ring(next_head, cap) == true &*&
        0 <= count &*& ring_copy_min_distance(cap, src, dst) + count <= cap &*&
        0 <= start &*& 0 <= next_start &*& 0 <= n &*& start + n <= len &*& next_start + n <= next_len &*&
        len <= cap &*& next_len <= cap &*&
        (n == 0 || std::mem::size_of::<T>() == 0 ||
            if moved {
                n == count && wrap_once(head + start, cap) == src && wrap_once(next_head + next_start, cap) == dst
            } else {
                wrap_once(head + start, cap) == wrap_once(next_head + next_start, cap) &&
                (count == 0 || src == dst ||
                    count <= forward_distance(cap, dst, wrap_once(next_head + next_start, cap)) &&
                    forward_distance(cap, dst, wrap_once(next_head + next_start, cap)) + n <= cap)
            });
    ens segment(ring_segments(init_mask::<T>(wrapping_copy_bytes::<T>(bytes, cap, src, dst, count), cap),
                 cap, next_head, next_len), next_start, n) ==
        segment(ring_segments(init_mask::<T>(bytes, cap), cap, head, len), start, n);
{
    let after = wrapping_copy_bytes::<T>(bytes, cap, src, dst, count);
    let before_ring = ring_segments(init_mask::<T>(bytes, cap), cap, head, len);
    let after_ring = ring_segments(init_mask::<T>(after, cap), cap, next_head, next_len);
    let i = n;
    while i > 0
        inv 0 <= i &*& i <= n &*& segment(before_ring, start + i, n - i) == segment(after_ring, next_start + i, n - i);
        decreases i;
    {
        i = i - 1;
        let old_slot = wrap_once(head + start + i, cap);
        let new_slot = wrap_once(next_head + next_start + i, cap);
        deque_wrap_copy_slot::<T>(bytes, cap, src, dst, count, new_slot);
        std::deque_decode_slot::<T>(bytes, cap, old_slot);
        std::deque_decode_slot::<T>(after, cap, new_slot);
        if std::mem::size_of::<T>() == 0 {
            assert old_slot * std::mem::size_of::<T>() == new_slot * std::mem::size_of::<T>();
        } else {
            deque_wrap_offset(cap, head, start, i);
            deque_wrap_offset(cap, next_head, next_start, i);
            if !moved && count != 0 && src != dst {
                let offset = forward_distance(cap, dst, wrap_once(next_head + next_start, cap));
                deque_wrap_offset(cap, dst, offset, i);
            }
            assert wrapped_copy_source(cap, src, dst, count, new_slot) == old_slot;
        }
        deque_ring_nth(init_mask::<T>(bytes, cap), cap, head, len, start + i);
        deque_ring_nth(init_mask::<T>(after, cap), cap, next_head, next_len, next_start + i);
        nth_drop(0, start + i, before_ring);
        nth_drop(0, next_start + i, after_ring);
        drop_n_plus_one(start + i, before_ring);
        drop_n_plus_one(next_start + i, after_ring);
    }
}

lem deque_shrunk_ring<T>(bytes: list<option<u8>>, cap: usize, target: usize, head: usize, len: usize)
    req length(bytes) == cap * std::mem::size_of::<T>() &*& 0 < std::mem::size_of::<T>() &*&
        in_ring(head, cap) == true &*& 0 <= len &*& len <= target &*& target < cap;
    ens in_ring(shrink_head(cap, target, head, len), target) == true &*&
        ring_segments(take(target, init_mask::<T>(shrink_bytes::<T>(bytes, cap, target, head, len), cap)),
            target, shrink_head(cap, target, head, len), len) ==
        ring_segments(init_mask::<T>(bytes, cap), cap, head, len);
{
    let next = shrink_head(cap, target, head, len);
    let prepared = shrink_bytes::<T>(bytes, cap, target, head, len);
    let before = ring_segments(init_mask::<T>(bytes, cap), cap, head, len);
    let slots = take(target, init_mask::<T>(prepared, cap));
    let after = ring_segments(slots, target, next, len);
    if len != 0 && shrink_tail_outside(cap, target, head, len) {
        if head >= target {
            deque_copy_slot::<T>(bytes, cap, head, 0, len, 0);
        } else {
            deque_copy_slot::<T>(bytes, cap, target, 0, head + len - target, 0);
        }
    } else if len != 0 && cap - head < len {
        deque_copy_slot::<T>(bytes, cap, head, next, cap - head, 0);
    }
    std::deque_decode_slot::<T>(bytes, cap, 0);
    std::deque_decode_slot::<T>(prepared, cap, 0);
    deque_ring_length(init_mask::<T>(bytes, cap), cap, head, len);
    length_take(target, init_mask::<T>(prepared, cap));
    deque_ring_length(slots, target, next, len);
    let i = len;
    while i > 0
        inv 0 <= i &*& i <= len &*& drop(i, before) == drop(i, after);
        decreases i;
    {
        i = i - 1;
        let dst = wrap_once(next + i, target);
        if shrink_tail_outside(cap, target, head, len) {
            if head >= target {
                deque_copy_slot::<T>(bytes, cap, head, 0, len, dst);
            } else {
                deque_copy_slot::<T>(bytes, cap, target, 0, head + len - target, dst);
            }
        } else if cap - head < len {
            deque_copy_slot::<T>(bytes, cap, head, next, cap - head, dst);
        }
        let source = wrap_once(head + i, cap);
        std::deque_decode_slot::<T>(bytes, cap, source);
        std::deque_decode_slot::<T>(prepared, cap, dst);
        assert nth(dst, init_mask::<T>(prepared, cap)) == nth(source, init_mask::<T>(bytes, cap));
        deque_ring_nth(init_mask::<T>(bytes, cap), cap, head, len, i);
        deque_ring_nth(slots, target, next, len, i);
        nth_take(dst, target, init_mask::<T>(prepared, cap));
        assert nth(i, before) == nth(i, after);
        assert drop(i + 1, before) == drop(i + 1, after);
        nth_drop(0, i, before);
        nth_drop(0, i, after);
        drop_n_plus_one(i, before);
        drop_n_plus_one(i, after);
    }
}

lem deque_edit_ring<T>(bytes: list<option<u8>>, cap: usize, head: usize, len: usize,
                      after_head: usize, index: usize, src: usize, dst: usize, front: bool, inserting: bool)
    req length(bytes) == cap * std::mem::size_of::<T>() &*&
        0 < cap &*& 0 <= head &*& head < cap &*& 0 <= after_head &*& after_head < cap &*&
        0 <= src &*& src < cap &*& 0 <= dst &*& dst < cap &*&
        0 <= len &*& len <= cap &*& (if inserting { len < cap } else { 0 < len }) &*&
        0 <= index &*& index <= (if inserting { len } else { len - 1 }) &*&
        (if front { index <= len - index } else { len - index <= index + 1 }) &*&
        (std::mem::size_of::<T>() == 0 ||
            if front {
                if inserting {
                    src == head && dst == after_head && wrap_once(after_head + 1, cap) == head
                } else {
                    src == head && dst == after_head && after_head == wrap_once(head + 1, cap)
                }
            } else {
                after_head == head &&
                (if inserting {
                    src == wrap_once(head + index, cap) && dst == wrap_once(head + index + 1, cap)
                } else {
                    src == wrap_once(head + index + 1, cap) && dst == wrap_once(head + index, cap)
                })
            });
    ens length(wrapping_copy_bytes::<T>(bytes, cap, src, dst,
            if front { index } else { len - index - (if inserting { 0 } else { 1 }) })) == length(bytes) &*&
        segment(ring_segments(init_mask::<T>(wrapping_copy_bytes::<T>(bytes, cap, src, dst,
            if front { index } else { len - index - (if inserting { 0 } else { 1 }) }), cap),
            cap, after_head, if inserting { len + 1 } else { len - 1 }), 0, index) ==
            take(index, ring_segments(init_mask::<T>(bytes, cap), cap, head, len)) &*&
        drop(index + (if inserting { 1 } else { 0 }), ring_segments(init_mask::<T>(
            wrapping_copy_bytes::<T>(bytes, cap, src, dst,
                if front { index } else { len - index - (if inserting { 0 } else { 1 }) }), cap),
            cap, after_head, if inserting { len + 1 } else { len - 1 })) ==
            drop(index + (if inserting { 0 } else { 1 }), ring_segments(init_mask::<T>(bytes, cap), cap, head, len));
{
    let suffix = len - index - (if inserting { 0 } else { 1 });
    let count = if front { index } else { suffix };
    let before_start = len - suffix;
    let after_start = index + (if inserting { 1 } else { 0 });
    let after_len = if inserting { len + 1 } else { len - 1 };
    deque_copy_half(cap, src, dst, count);
    if std::mem::size_of::<T>() != 0 {
        if front {
            if inserting {
                deque_wrap_offset(cap, after_head, 1, index);
            } else {
                deque_wrap_offset(cap, head, 1, index);
            }
        } else {
            deque_wrap_offset(cap, head, 0, after_start);
        }
    }
    deque_ring_move_run::<T>(bytes, cap, src, dst, count, head, len, 0, after_head, after_len, 0, index, front);
    deque_ring_move_run::<T>(bytes, cap, src, dst, count, head, len, before_start, after_head, after_len, after_start, suffix, !front);
    let copied = wrapping_copy_bytes::<T>(bytes, cap, src, dst, count);
    deque_wrap_copy_slot::<T>(bytes, cap, src, dst, count, 0);
    std::deque_decode_slot::<T>(bytes, cap, 0);
    std::deque_decode_slot::<T>(copied, cap, 0);
    deque_ring_length(init_mask::<T>(bytes, cap), cap, head, len);
    deque_ring_length(init_mask::<T>(copied, cap), cap, after_head, after_len);
    let before = ring_segments(init_mask::<T>(bytes, cap), cap, head, len);
    let after = ring_segments(init_mask::<T>(copied, cap), cap, after_head, after_len);
    take_length(drop(before_start, before));
    take_length(drop(after_start, after));
}

lem deque_ring_write<T>(prefix: list<option<T>>, old: option<T>, value: T, suffix: list<option<T>>,
                        cap: usize, head: usize, len: usize, index: usize)
    req 0 <= head &*& head < cap &*& 0 <= index &*& index < len &*& len <= cap &*&
        length(prefix) == wrap_once(head + index, cap) &*& length(prefix) + 1 + length(suffix) == cap;
    ens ring_segments(append(prefix, cons(some(value), suffix)), cap, head, len) ==
        append(take(index, ring_segments(append(prefix, cons(old, suffix)), cap, head, len)),
            cons(some(value), drop(index + 1, ring_segments(append(prefix, cons(old, suffix)), cap, head, len))));
{
    let before = append(prefix, cons(old, suffix));
    let after = append(prefix, cons(some(value), suffix));
    let before_ring = ring_segments(before, cap, head, len);
    let after_ring = ring_segments(after, cap, head, len);
    let result = append(take(index, before_ring), cons(some(value), drop(index + 1, before_ring)));
    deque_ring_length(before, cap, head, len);
    deque_ring_length(after, cap, head, len);
    length_take(index, before_ring);
    length_drop(index + 1, before_ring);
    length_append(take(index, before_ring), cons(some(value), drop(index + 1, before_ring)));
    assert length(result) == len;
    let i = len;
    while i > 0
        inv 0 <= i &*& i <= len &*& drop(i, after_ring) == drop(i, result);
        decreases i;
    {
        i = i - 1;
        let slot = wrap_once(head + i, cap);
        deque_ring_nth(after, cap, head, len, i);
        if i == index {
            nth_append_r(prefix, cons(some(value), suffix), 0);
            nth_append_r(take(index, before_ring), cons(some(value), drop(index + 1, before_ring)), 0);
        } else {
            deque_ring_nth(before, cap, head, len, i);
            if slot < length(prefix) {
                nth_append(prefix, cons(old, suffix), slot);
                nth_append(prefix, cons(some(value), suffix), slot);
            } else {
                nth_append_r(prefix, cons(old, suffix), slot - length(prefix));
                nth_append_r(prefix, cons(some(value), suffix), slot - length(prefix));
            }
            if i < index {
                nth_append(take(index, before_ring), cons(some(value), drop(index + 1, before_ring)), i);
            } else {
                nth_append_r(take(index, before_ring), cons(some(value), drop(index + 1, before_ring)), i - index);
                nth_drop(i - index - 1, index + 1, before_ring);
            }
        }
        drop_n_plus_one(i, after_ring);
        drop_n_plus_one(i, result);
    }
}

lem cut_deque_bytes<T>(p: *T, cap: usize, start: usize, count: usize)
    req array_at_lft_(?k, p as *u8, cap * std::mem::size_of::<T>(), ?bytes) &*&
        0 <= start &*& 0 <= count &*& start + count <= cap;
    ens array_at_lft_(k, p as *u8, start * std::mem::size_of::<T>(), take(start * std::mem::size_of::<T>(), bytes)) &*&
        array_at_lft_(k, (p + start) as *u8, count * std::mem::size_of::<T>(), segment(bytes, start * std::mem::size_of::<T>(), count * std::mem::size_of::<T>())) &*&
        array_at_lft_(k, (p + start + count) as *u8, (cap - start - count) * std::mem::size_of::<T>(), drop((start + count) * std::mem::size_of::<T>(), bytes)) &*&
        pointer_within_limits(p + start) == true;
{
    deque_byte_offset(p, cap, start, count);
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    let size = std::mem::size_of::<T>();
    mul_mono_l(0, start, size);
    mul_mono_l(0, count, size);
    mul_mono_l(start, start + count, size);
    array_at_lft__split(p as *u8, start * size);
    array_at_lft__split((p + start) as *u8, count * size);
    deque_drop_drop(bytes, start * size, count * size);
}

// Only the positions in values own elements. Spare storage can contain copies
// of old representations, including fully initialized bytes.
pred live_slots<T>(t: thread_id_t, cap: usize, head: usize, len: usize,
                   bytes: list<option<u8>>, values: list<T>) =
    length(values) == len &*& foreach(values, own::<T>(t)) &*&
    ring_segments(init_mask::<T>(bytes, cap), cap, head, len) == map(some, values);

pred<T, A> <collections::vec_deque::VecDeque<T, A>>.own(t, d) =
    buf_mem(t, d.buf, ?id, ?p, ?cap, ?bytes) &*&
    in_ring(d.head.0, cap) == true &*& 0 <= d.len &*& d.len <= cap &*&
    live_slots::<T>(t, cap, d.head.0, d.len, bytes, _);

fix first_run(head: usize, len: usize, cap: usize) -> usize {
    if len <= cap - head { len } else { cap - head }
}

fix slice_first_start(head: usize, start: usize, end: usize, cap: usize) -> usize {
    if start == end { 0 } else { wrap_once(deque_wrapping_add(head, start), cap) }
}

fix first_start(head: usize, len: usize) -> usize {
    if len == 0 { 0 } else { head }
}

lem join_map<X, Y>(f: fix(X, Y), left: list<X>, right: list<X>)
    req true;
    ens map(f, append(left, right)) == append(map(f, left), map(f, right));
{
    match left {
        nil => {}
        cons(x, xs) => { join_map(f, xs, right); }
    }
}

lem cut_map<X, Y>(f: fix(X, Y), xs: list<X>, n: usize)
    req 0 <= n &*& n <= length(xs);
    ens take(n, map(f, xs)) == map(f, take(n, xs)) &*&
        drop(n, map(f, xs)) == map(f, drop(n, xs)) &*& length(map(f, xs)) == length(xs);
{
    match xs {
        nil => {}
        cons(x, tail) => {
            if n != 0 { cut_map(f, tail, n - 1); }
            else { cut_map(f, tail, 0); }
        }
    }
}

lem deque_finish_rotation<T, A>(d: VecDeque<T, A>, after: VecDeque<T, A>, bytes: list<option<u8>>,
                               src: usize, dst: usize, count: usize, left: bool)
    req buf_mem(?t, after.buf, ?id, ?p, ?cap, wrapping_copy_bytes::<T>(bytes, cap, src, dst, count)) &*&
        live_slots::<T>(t, cap, d.head.0, d.len, bytes, ?values) &*&
        length(bytes) == cap * std::mem::size_of::<T>() &*&
        after.len == d.len &*& after.buf == d.buf &*& in_ring(d.head.0, cap) == true &*&
        in_ring(after.head.0, cap) == true &*&
        in_ring(src, cap) == true &*& in_ring(dst, cap) == true &*&
        0 <= count &*& count + count <= d.len &*& d.len <= cap &*&
        (std::mem::size_of::<T>() == 0 ||
            if left {
                src == d.head.0 && dst == wrap_once(d.head.0 + d.len, cap) &&
                after.head.0 == wrap_once(d.head.0 + count, cap)
            } else {
                dst == after.head.0 && src == wrap_once(after.head.0 + d.len, cap) &&
                wrap_once(after.head.0 + count, cap) == d.head.0
            });
    ens collections::vec_deque::VecDeque_own::<T, A>(t, after);
{
    open live_slots::<T>(t, cap, d.head.0, d.len, bytes, values);
    deque_copy_half(cap, src, dst, count);
    let cut = if left { count } else { d.len - count };
    let kept = d.len - count;
    if cap != 0 && std::mem::size_of::<T>() != 0 {
        if left {
            deque_wrap_offset(cap, d.head.0, count, kept);
            if src != dst && kept != 0 {
                deque_wrap_offset(cap, dst, cap - kept, kept);
                assert forward_distance(cap, dst, after.head.0) == cap - kept;
            }
        } else {
            deque_wrap_offset(cap, after.head.0, count, kept);
            if count != 0 {
                assert wrap_once(d.head.0 + kept, cap) == src;
            }
        }
    }
    if left {
        deque_ring_move_run::<T>(bytes, cap, src, dst, count, d.head.0, d.len, count, after.head.0, d.len, 0, kept, false);
        deque_ring_move_run::<T>(bytes, cap, src, dst, count, d.head.0, d.len, 0, after.head.0, d.len, kept, count, true);
    } else {
        deque_ring_move_run::<T>(bytes, cap, src, dst, count, d.head.0, d.len, kept, after.head.0, d.len, 0, count, true);
        deque_ring_move_run::<T>(bytes, cap, src, dst, count, d.head.0, d.len, 0, after.head.0, d.len, count, kept, false);
    }
    let copied = wrapping_copy_bytes::<T>(bytes, cap, src, dst, count);
    let result = ring_segments(init_mask::<T>(copied, cap), cap, after.head.0, after.len);
    let first = if left { kept } else { count };
    if cap == 0 {
        assert result == nil;
    } else {
        deque_wrap_copy_slot::<T>(bytes, cap, src, dst, count, 0);
        std::deque_decode_slot::<T>(copied, cap, 0);
        deque_ring_length(init_mask::<T>(copied, cap), cap, after.head.0, after.len);
    }
    deque_map_length(some, values);
    cut_map(some, values, cut);
    take_length(drop(first, result));
    append_take_drop_n(result, first);
    take_length(drop(cut, map(some, values)));
    join_map(some, drop(cut, values), take(cut, values));
    foreach_split(values, own::<T>(t), cut);
    foreach_append(drop(cut, values), take(cut, values));
    close live_slots::<T>(t, cap, after.head.0, after.len, copied, append(drop(cut, values), take(cut, values)));
    close collections::vec_deque::VecDeque_own::<T, A>(t, after);
}

pred_ctor deque_run<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize)() =
    array_at_lft(k, p, n, ?values) &*& foreach(values, own::<T>(t));

fix contiguous_moves(head: usize, free: usize, front: usize, back: usize) -> list<copy_step> {
    if free >= front {
        [copy_step(0, front, back), copy_step(head, 0, front)]
    } else if free >= back {
        [copy_step(head, back, front), copy_step(0, back + front, back)]
    } else if free == 0 {
        nil
    } else if front > back {
        [copy_step(0, free, back)]
    } else {
        [copy_step(head, back, front)]
    }
}

fix contiguous_copy_steps(cap: usize, head: usize, len: usize) -> list<copy_step> {
    contiguous_moves(head, cap - len, cap - head, len - (cap - head))
}

lem deque_contiguous_copies<T>(bytes: list<option<u8>>, cap: usize, head: usize, len: usize,
                              start: usize, cut: usize)
    req length(bytes) == cap * std::mem::size_of::<T>() &*& 0 <= head &*& head < cap &*&
        cap - head < len &*& len <= cap &*&
        start == (if cap - len >= cap - head { 0 } else if cap - len >= len - (cap - head) { len - (cap - head) }
                  else if cap - head > len - (cap - head) { cap - len } else { 0 }) &*&
        cut == (if cap - len >= cap - head || cap - len >= len - (cap - head) { 0 } else { cap - head });
    ens length(apply_copy_steps::<T>(bytes, contiguous_copy_steps(cap, head, len))) == length(bytes) &*&
        segment(init_mask::<T>(apply_copy_steps::<T>(bytes, contiguous_copy_steps(cap, head, len)), cap), start, len) ==
        append(drop(cut, ring_segments(init_mask::<T>(bytes, cap), cap, head, len)),
               take(cut, ring_segments(init_mask::<T>(bytes, cap), cap, head, len)));
{
    let steps = contiguous_copy_steps(cap, head, len);
    assert valid_copy_steps(steps, cap) == true;
    let after = apply_copy_steps::<T>(bytes, steps);
    let slots = init_mask::<T>(bytes, cap);
    let next = init_mask::<T>(after, cap);
    std::deque_decode_slot::<T>(bytes, cap, 0);
    deque_copy_steps_slot::<T>(bytes, cap, steps, 0);
    std::deque_decode_slot::<T>(after, cap, 0);
    let ring = ring_segments(slots, cap, head, len);
    deque_ring_length(slots, cap, head, len);
    length_drop(cut, ring);
    length_take(cut, ring);
    let ordered = append(drop(cut, ring), take(cut, ring));
    length_append(drop(cut, ring), take(cut, ring));
    drop_length(ordered);
    let i = len;
    while i > 0
        inv 0 <= i &*& i <= len &*& segment(next, start + i, len - i) == drop(i, ordered);
        decreases i;
    {
        i = i - 1;
        let j = if i < len - cut { cut + i } else { i - (len - cut) };
        deque_copy_steps_slot::<T>(bytes, cap, steps, start + i);
        assert copy_steps_source(steps, start + i) == wrap_once(head + j, cap);
        deque_ring_nth(slots, cap, head, len, j);
        if i < len - cut {
            nth_append(drop(cut, ring), take(cut, ring), i);
            nth_drop(i, cut, ring);
        } else {
            nth_append_r(drop(cut, ring), take(cut, ring), j);
            nth_take(j, cut, ring);
        }
        nth_drop(0, i, ordered);
        nth_drop(0, start + i, next);
        drop_n_plus_one(i, ordered);
        drop_n_plus_one(start + i, next);
    }
}

pred deque_linear_spare<T>(k: lifetime_t, p: *T, cap: usize, start: usize, len: usize) =
    array_at_lft_(k, p, start, _) &*& array_at_lft_(k, p + start + len, cap - start - len, _);

lem deque_close_linear<T, A>(d: VecDeque<T, A>)
    req raw_vec::RawVec(?t, d.buf, ?id, ?p, ?cap) &*&
        in_ring(d.head.0, cap) == true &*& 0 <= d.len &*& d.head.0 + d.len <= cap &*&
        deque_linear_spare(id.lft, p, cap, d.head.0, d.len) &*&
        array_at_lft(id.lft, p + d.head.0, d.len, ?values) &*& foreach(values, own::<T>(t));
    ens collections::vec_deque::VecDeque_own::<T, A>(t, d);
{
    let start = d.head.0;
    open deque_linear_spare(id.lft, p, cap, start, d.len);
    assert array_at_lft_(id.lft, p, start, ?before);
    assert array_at_lft_(id.lft, p + start + d.len, cap - start - d.len, ?after);
    array_at_lft_to_array_at_lft_(p + start);
    array_at_lft__join(p + start);
    array_at_lft__join(p);
    raw_vec::RawVec_inv2::<T, A>();
    array_at_lft__to_u8s_at_lft_(p, cap);
    assert array_at_lft_(id.lft, p as *u8, _, ?bytes);
    drop_append(start, before, append(map(some, values), after));
    deque_map_length(some, values);
    take_append(d.len, map(some, values), after);
    close live_slots::<T>(t, cap, start, d.len, bytes, values);
    close buf_mem(t, d.buf, id, p, cap, bytes);
    close collections::vec_deque::VecDeque_own::<T, A>(t, d);
}

pred_ctor deque_linear_frame<T, A>(t: thread_id_t, self: *VecDeque<T, A>, d: VecDeque<T, A>,
                                  id: alloc_id_t, p: *T, cap: usize)() =
    *self |-> d &*& raw_vec::RawVec(t, d.buf, id, p, cap) &*&
    deque_linear_spare(id.lft, p, cap, d.head.0, d.len) &*&
    in_ring(d.head.0, cap) == true &*& 0 <= d.len &*& d.head.0 + d.len <= cap;

lem deque_restore_linear<T, A>(t: thread_id_t, self: *VecDeque<T, A>, d: VecDeque<T, A>,
                              id: alloc_id_t, p: *T, cap: usize, s: *[T])
    req deque_linear_frame::<T, A>(t, self, d, id, p, cap)() &*& std::slice::slice_at_lft::<T>(id.lft, t, s)() &*&
        strip_pointer_metadata(s as pointer) as *T == p + d.head.0 &*& s.len() == d.len;
    ens (<VecDeque<T, A>>.full_borrow_content(t, self))();
{
    open deque_linear_frame::<T, A>(t, self, d, id, p, cap)();
    open std::slice::slice_at_lft::<T>(id.lft, t, s)();
    deque_close_linear(d);
    open_points_to(self);
    close_points_to(&(*self).head);
    close_points_to(&(*self).buf);
    close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
}

pred deque_spare<T>(k: lifetime_t, p: *T, start: usize, front: usize, back: usize, cap: usize) =
    array_at_lft_(k, p + back, start - back, _) &*&
    array_at_lft_(k, p + (start + front), cap - start - front, _);

lem deque_split_slots<T>(k: lifetime_t, p: *T, n: usize, slots: list<option<T>>, first: usize)
    req array_at_lft_(k, p, n, slots) &*& 0 <= first &*& first <= n;
    ens array_at_lft_(k, p, first, take(first, slots)) &*&
        array_at_lft_(k, p + first, n - first, drop(first, slots));
{
    array_at_lft__split(p, first);
}

lem deque_split_values<T>(k: lifetime_t, p: *T, n: usize, values: list<T>, cut: usize)
    req array_at_lft(k, p, n, values) &*& 0 <= cut &*& cut <= n;
    ens array_at_lft(k, p, cut, take(cut, values)) &*& array_at_lft(k, p + cut, n - cut, drop(cut, values));
{
    array_at_lft_split(p, cut);
}

pred deque_values_frame<T>(k: lifetime_t, p: *T, n: usize, values: list<T>) =
    array_at_lft(k, p, n, values);

lem deque_join_values<T>(k: lifetime_t, p: *T, n: usize, m: usize, left: list<T>, right: list<T>)
    req array_at_lft(k, p, n, left) &*& array_at_lft(k, p + n, m, right);
    ens array_at_lft(k, p, n + m, append(left, right));
{
    // At a ZST address, select the first run by its length and values.
    close deque_values_frame(k, p, n, left);
    open deque_values_frame(k, p, n, left);
    array_at_lft_join(p);
}

lem deque_initialize_run<T>(k: lifetime_t, p: *T, n: usize, values: list<T>)
    req array_at_lft_(k, p, n, map(some, values));
    ens array_at_lft(k, p, n, values);
{
    array_at_lft__to_array_at_lft(p, values);
}

// Split into the old physical back and front and the newly allocated spare.
// Decoding these byte blocks separately after the move preserves the old
// elements even when a copy leaves a second representation in spare storage.
pred grown_blocks<T>(t: thread_id_t, p: *T, cap: usize, old: usize, head: usize,
                     bytes: list<option<u8>>, back: list<option<u8>>, front: list<option<u8>>,
                     spare: list<option<u8>>, left: list<T>, right: list<T>) =
    bytes == append(back, append(front, spare)) &*&
    length(back) == head * std::mem::size_of::<T>() &*&
    length(front) == (old - head) * std::mem::size_of::<T>() &*&
    length(spare) == (cap - old) * std::mem::size_of::<T>() &*&
    foreach(left, own::<T>(t)) &*& foreach(right, own::<T>(t)) &*&
    take(length(right), vals__of_u8s_::<T>(back, head)) == map(some, right) &*&
    vals__of_u8s_::<T>(front, old - head) == map(some, left) &*&
    0 < length(right) &*& length(right) <= head &*& length(left) == old - head &*&
    (p + head) as usize % std::mem::align_of::<T>() == 0 &*&
    (p + old) as usize % std::mem::align_of::<T>() == 0 &*&
    (p + cap) as usize % std::mem::align_of::<T>() == 0 &*&
    if old - head > length(right) && cap - old >= length(right) { true }
    else { (p + (cap - (old - head))) as usize % std::mem::align_of::<T>() == 0 };

lem deque_aligned_slot<T>(p: *T, off: usize)
    req array_at_lft_(?k, p, ?cap, ?slots) &*& 0 < std::mem::size_of::<T>() &*& 0 < off &*& off <= cap;
    ens array_at_lft_(k, p, cap, slots) &*& (p + off) as usize % std::mem::align_of::<T>() == 0;
{
    mul_mono_l(1, off, std::mem::size_of::<T>());
    assert p != p + off;
    array_at_lft__split(p, off);
    array_at_lft__to_u8s_at_lft_(p + off, cap - off);
    u8s_at_lft__to_array_at_lft_(p + off, cap - off);
    array_at_lft__join(p);
    append_take_drop_n(slots, off);
}

lem deque_open_linear<T, A>(start: usize, len: usize)
    req buf_mem::<T, A>(?t, ?buf, ?id, ?p, ?cap, ?bytes) &*& 0 <= start &*& 0 <= len &*& start + len <= cap &*&
        foreach(?values, own::<T>(t)) &*& length(values) == len &*&
        segment(init_mask::<T>(bytes, cap), start, len) == map(some, values);
    ens raw_vec::RawVec::<T, A>(t, buf, id, p, cap) &*&
        deque_linear_spare(id.lft, p, cap, start, len) &*&
        array_at_lft(id.lft, p + start, len, values) &*& foreach(values, own::<T>(t)) &*&
        p + start != 0 &*& (p + start) as usize % std::mem::align_of::<T>() == 0;
{
    open buf_mem(t, buf, id, p, cap, bytes);
    raw_vec::RawVec_inv2::<T, A>();
    deque_raw_geometry::<T, A>();
    std::ptr::NonNull_as_ptr_as_usize_nonzero(buf.inner.ptr);
    deque_nonnull_offset(p, start);
    u8s_at_lft__to_array_at_lft_(p, cap);
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    if std::mem::size_of::<T>() == 0 { assert p + start == p; }
    if start == 0 { deque_pointer_zero(p); }
    if 0 < std::mem::size_of::<T>() && 0 < start {
        deque_aligned_slot(p, start);
        mul_mono_l(0, start, std::mem::size_of::<T>());
    }
    array_at_lft__split(p, start);
    array_at_lft__split(p + start, len);
    deque_initialize_run(id.lft, p + start, len, values);
    close deque_linear_spare(id.lft, p, cap, start, len);
}

lem deque_prepare_linear<T, A>(d: VecDeque<T, A>, bytes: list<option<u8>>, start: usize, cut: usize)
    req buf_mem(?t, d.buf, ?id, ?p, ?cap, ?copied) &*&
        copied == apply_copy_steps::<T>(bytes, contiguous_copy_steps(cap, d.head.0, d.len)) &*&
        live_slots::<T>(t, cap, d.head.0, d.len, bytes, ?values) &*&
        length(bytes) == cap * std::mem::size_of::<T>() &*& 0 <= d.head.0 &*& d.head.0 < cap &*&
        cap - d.head.0 < d.len &*& d.len <= cap &*&
        start == (if cap - d.len >= cap - d.head.0 { 0 } else if cap - d.len >= d.len - (cap - d.head.0) { d.len - (cap - d.head.0) }
                  else if cap - d.head.0 > d.len - (cap - d.head.0) { cap - d.len } else { 0 }) &*&
        cut == (if cap - d.len >= cap - d.head.0 || cap - d.len >= d.len - (cap - d.head.0) { 0 } else { cap - d.head.0 });
    ens raw_vec::RawVec::<T, A>(t, d.buf, id, p, cap) &*& deque_linear_spare(id.lft, p, cap, start, d.len) &*&
        array_at_lft(id.lft, p + start, d.len, append(drop(cut, values), take(cut, values))) &*&
        foreach(append(drop(cut, values), take(cut, values)), own::<T>(t)) &*&
        p + start != 0 &*& (p + start) as usize % std::mem::align_of::<T>() == 0;
{
    open live_slots::<T>(t, cap, d.head.0, d.len, bytes, values);
    deque_contiguous_copies::<T>(bytes, cap, d.head.0, d.len, start, cut);
    cut_map(some, values, cut);
    join_map(some, drop(cut, values), take(cut, values));
    foreach_split(values, own::<T>(t), cut);
    foreach_append(drop(cut, values), take(cut, values));
    deque_open_linear::<T, A>(start, d.len);
}

lem deque_pack_growth<T, A>(old: usize, head: usize, values: list<T>)
    req raw_vec::RawVec::<T, A>(?t, ?buf, ?id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p, cap, ?slots) &*& 0 < std::mem::size_of::<T>() &*&
        0 <= old &*& old < cap &*& in_ring(head, old) == true &*&
        old - head < length(values) &*& length(values) <= old &*& foreach(values, own::<T>(t)) &*&
        ring_segments(take(old, slots), old, head, length(values)) == map(some, values);
    ens buf_mem(t, buf, id, p, cap, ?bytes) &*&
        grown_blocks::<T>(t, p, cap, old, head, bytes, _, _, _, _, ?right) &*&
        length(right) == length(values) - (old - head);
{
    raw_vec::RawVec_inv2::<T, A>();
    let size = std::mem::size_of::<T>();
    let right_len = length(values) - (old - head);
    deque_aligned_slot(p, cap);
    if old - head <= right_len || cap - old < right_len {
        deque_aligned_slot(p, cap - (old - head));
    }
    array_at_lft__split(p, old);
    let prefix = take(old, slots);
    length_take(old, slots);
    length_drop(head, prefix);
    mul_mono_l(1, head, size);
    mul_mono_l(head + 1, old, size);
    mul_mono_l(head, head + 1, size);
    assert p != p + head;
    assert p + head != p + old;
    array_at_lft__split(p, head);
    array_at_lft__to_u8s_at_lft_(p, head);
    array_at_lft__to_u8s_at_lft_(p + head, old - head);
    array_at_lft__to_u8s_at_lft_(p + old, cap - old);
    cut_map(some, values, old - head);
    foreach_split(values, own::<T>(t), old - head);
    take_append(old - head, drop(head, prefix), take(right_len, prefix));
    drop_append(old - head, drop(head, prefix), take(right_len, prefix));
    append_take_drop_n(prefix, head);
    take_append_l(right_len, take(head, prefix), drop(head, prefix));
    assert array_at_lft_(id.lft, p as *u8, head * size, ?back);
    assert array_at_lft_(id.lft, (p + head) as *u8, (old - head) * size, ?front);
    assert array_at_lft_(id.lft, (p + old) as *u8, (cap - old) * size, ?spare);
    array_at_lft__join((p + head) as *u8);
    array_at_lft__join(p as *u8);
    append_assoc(back, front, spare);
    close grown_blocks::<T>(t, p, cap, old, head, append(back, append(front, spare)), back, front, spare,
        take(old - head, values), drop(old - head, values));
    close buf_mem(t, buf, id, p, cap, append(back, append(front, spare)));
}

// An element reborrow can change the contents, while the deque header is fixed.
pred_ctor deque_element_loan<T, A>(t: thread_id_t, place: *VecDeque<T, A>, d: VecDeque<T, A>)() =
    *place |-> d &*& <collections::vec_deque::VecDeque<T, A>>.own(t, d);

lem deque_open_runs<T, A>()
    req collections::vec_deque::VecDeque_own::<T, A>(?t, ?d);
    ens raw_vec::RawVec(t, d.buf, ?id, ?p, ?cap) &*&
        in_ring(d.head.0, cap) == true &*& 0 <= d.len &*& d.len <= cap &*&
        pointer_within_limits(p) == true &*& pointer_within_limits(p + cap) == true &*&
        deque_spare(id.lft, p, first_start(d.head.0, d.len), first_run(d.head.0, d.len, cap),
            d.len - first_run(d.head.0, d.len, cap), cap) &*&
        deque_run::<T>(id.lft, t, p + first_start(d.head.0, d.len), first_run(d.head.0, d.len, cap))() &*&
        deque_run::<T>(id.lft, t, p, d.len - first_run(d.head.0, d.len, cap))();
{
    open collections::vec_deque::VecDeque_own::<T, A>(t, d);
    open buf_mem(t, d.buf, ?id, ?p, ?cap, ?bytes);
    open live_slots::<T>(t, cap, d.head.0, d.len, bytes, ?values);
    raw_vec::RawVec_inv2::<T, A>();
    u8s_at_lft__to_array_at_lft_(p, cap);
    assert array_at_lft_(id.lft, p, cap, ?slots);
    let front = first_run(d.head.0, d.len, cap);
    let back = d.len - front;
    let start = first_start(d.head.0, d.len);
    deque_split_slots(id.lft, p, cap, slots, start);
    deque_split_slots(id.lft, p + start, cap - start, drop(start, slots), front);
    deque_split_slots(id.lft, p, start, take(start, slots), back);
    if back != 0 {
        take_length(drop(start, slots));
        cut_map(some, values, front);
        length_drop(start, slots);
        length_take(back, slots);
        length_take(start, slots);
        append_take_drop_n(slots, start);
        take_append_l(back, take(start, slots), drop(start, slots));
        take_append(front, drop(start, slots), take(back, slots));
        drop_append(front, drop(start, slots), take(back, slots));
    }
    if d.len == 0 { match values { nil => {} cons(x, xs) => { length_nonnegative(xs); } } }
    foreach_split(values, own::<T>(t), front);
    deque_initialize_run(id.lft, p + start, front, take(front, values));
    deque_initialize_run(id.lft, p, back, drop(front, values));
    close deque_spare(id.lft, p, start, front, back, cap);
    close deque_run::<T>(id.lft, t, p + start, front)();
    close deque_run::<T>(id.lft, t, p, back)();
}

lem deque_pack_runs<T, A>(d: VecDeque<T, A>, start: usize, front: usize, back: usize, left: list<T>, right: list<T>)
    req raw_vec::RawVec(?t, d.buf, ?id, ?p, ?cap) &*&
        in_ring(d.head.0, cap) == true &*& 0 <= d.len &*& d.len <= cap &*&
        start == first_start(d.head.0, d.len) &*& front == first_run(d.head.0, d.len, cap) &*&
        back == d.len - front &*& deque_spare(id.lft, p, start, front, back, cap) &*&
        array_at_lft(id.lft, p + start, front, left) &*& array_at_lft(id.lft, p, back, right);
    ens buf_mem(t, d.buf, id, p, cap, ?bytes) &*& length(left) == front &*& length(right) == back &*&
        ring_segments(init_mask::<T>(bytes, cap), cap, d.head.0, d.len) == map(some, append(left, right));
{
    open deque_spare(id.lft, p, start, front, back, cap);
    assert array_at_lft_(id.lft, p + back, start - back, ?spare_before);
    assert array_at_lft_(id.lft, p + (start + front), cap - start - front, ?spare_after);
    array_at_lft_to_array_at_lft_(p + start);
    array_at_lft_to_array_at_lft_(p);
    array_at_lft__join(p);
    assert array_at_lft_(id.lft, p, start, ?prefix);
    array_at_lft__join(p + start);
    assert array_at_lft_(id.lft, p + start, cap - start, ?suffix);
    array_at_lft__join(p);
    assert array_at_lft_(id.lft, p, cap, ?slots);
    raw_vec::RawVec_inv2::<T, A>();
    array_at_lft__to_u8s_at_lft_(p, cap);
    assert array_at_lft_(id.lft, p as *u8, _, ?bytes);
    assert init_mask::<T>(bytes, cap) == slots;
    join_map(some, left, right);
    cut_map(some, right, back);
    drop_append(start, prefix, suffix);
    if back == 0 {
        assert length(right) == 0;
        match right { nil => {} cons(x, xs) => { length_nonnegative(xs); } }
        if d.len == 0 {
            assert length(left) == 0;
            match left { nil => {} cons(x, xs) => { length_nonnegative(xs); } }
            assert take(0, drop(d.head.0, slots)) == nil;
        }
        else {
            assert start == d.head.0;
            assert suffix == append(map(some, left), spare_after);
            cut_map(some, left, front);
            take_append(front, map(some, left), spare_after);
        }
    } else {
        assert prefix == append(map(some, right), spare_before);
        take_append(back, map(some, right), spare_before);
        take_append_l(back, prefix, suffix);
        assert length(spare_after) == 0;
        match spare_after { nil => {} cons(x, xs) => { length_nonnegative(xs); } }
        assert suffix == map(some, left);
    }
    assert ring_segments(slots, cap, d.head.0, d.len) == map(some, append(left, right));
    close buf_mem(t, d.buf, id, p, cap, bytes);
}

lem deque_close_runs<T, A>(d: VecDeque<T, A>, start: usize, front: usize, back: usize)
    req raw_vec::RawVec(?t, d.buf, ?id, ?p, ?cap) &*&
        in_ring(d.head.0, cap) == true &*& 0 <= d.len &*& d.len <= cap &*&
        start == first_start(d.head.0, d.len) &*& front == first_run(d.head.0, d.len, cap) &*&
        back == d.len - front &*& deque_spare(id.lft, p, start, front, back, cap) &*&
        deque_run::<T>(id.lft, t, p + start, front)() &*& deque_run::<T>(id.lft, t, p, back)();
    ens collections::vec_deque::VecDeque_own::<T, A>(t, d);
{
    open deque_run::<T>(id.lft, t, p + start, front)();
    assert array_at_lft(id.lft, p + start, front, ?left);
    open deque_run::<T>(id.lft, t, p, back)();
    assert array_at_lft(id.lft, p, back, ?right);
    deque_pack_runs(d, start, front, back, left, right);
    assert buf_mem(t, d.buf, id, p, cap, ?bytes);
    foreach_append(left, right);
    close live_slots::<T>(t, cap, d.head.0, d.len, bytes, append(left, right));
    close collections::vec_deque::VecDeque_own::<T, A>(t, d);
}

lem deque_keep_prefix<T, A>(d: VecDeque<T, A>, after: VecDeque<T, A>, values: list<T>)
    req buf_mem(?t, d.buf, ?id, ?p, ?cap, ?bytes) &*&
        in_ring(d.head.0, cap) == true &*& 0 <= after.len &*& after.len <= d.len &*& d.len <= cap &*&
        after.head == d.head &*& after.buf == d.buf &*& length(values) == d.len &*&
        ring_segments(init_mask::<T>(bytes, cap), cap, d.head.0, d.len) == map(some, values) &*&
        foreach(take(after.len, values), own::<T>(t));
    ens collections::vec_deque::VecDeque_own::<T, A>(t, after);
{
    open buf_mem(t, d.buf, id, p, cap, bytes);
    close buf_mem(t, d.buf, id, p, cap, bytes);
    if cap != 0 {
        deque_ring_move_run::<T>(bytes, cap, 0, 0, 0, d.head.0, d.len,
            0, d.head.0, after.len, 0, after.len, false);
        std::deque_decode_slot::<T>(bytes, cap, 0);
        deque_ring_length(init_mask::<T>(bytes, cap), cap, d.head.0, after.len);
        take_length(ring_segments(init_mask::<T>(bytes, cap), cap, d.head.0, after.len));
    }
    cut_map(some, values, after.len);
    length_take(after.len, values);
    close live_slots::<T>(t, cap, after.head.0, after.len, bytes, take(after.len, values));
    close collections::vec_deque::VecDeque_own::<T, A>(t, after);
}

// Keep the open runs while truncate publishes the new length and drops the suffix.
pred deque_slices_for_truncate<T, A>(t: thread_id_t, d: VecDeque<T, A>, a: *[T], b: *[T]) =
    raw_vec::RawVec(t, d.buf, ?id, ?p, ?cap) &*&
    in_ring(d.head.0, cap) == true &*& 0 <= d.len &*& d.len <= cap &*&
    pointer_within_limits(p) == true &*& pointer_within_limits(p + cap) == true &*&
    a as *T == p + first_start(d.head.0, d.len) &*& b as *T == p &*&
    a.len() == first_run(d.head.0, d.len, cap) &*& b.len() == d.len - a.len() &*&
    deque_spare(id.lft, p, first_start(d.head.0, d.len), a.len(), b.len(), cap) &*&
    deque_run::<T>(id.lft, t, a as *T, a.len())() &*&
    deque_run::<T>(id.lft, t, b as *T, b.len())();

lem deque_restore_truncated<T, A>(d: VecDeque<T, A>, after: VecDeque<T, A>, a: *[T], b: *[T])
    req raw_vec::RawVec(?t, d.buf, ?id, ?p, ?cap) &*& d.buf == after.buf &*& d.head == after.head &*&
        in_ring(d.head.0, cap) == true &*& 0 <= after.len &*& after.len < d.len &*& d.len <= cap &*&
        a as *T == p + d.head.0 &*& b as *T == p &*& a.len() == first_run(d.head.0, d.len, cap) &*&
        b.len() == d.len - a.len() &*& deque_spare(id.lft, p, d.head.0, a.len(), b.len(), cap) &*&
        if after.len <= a.len() {
            deque_run::<T>(id.lft, t, a as *T, after.len)() &*&
            array_at_lft_(id.lft, a as *T + after.len, a.len() - after.len, _) &*&
            array_at_lft_(id.lft, p, b.len(), _)
        } else {
            deque_run::<T>(id.lft, t, a as *T, a.len())() &*&
            deque_run::<T>(id.lft, t, p, after.len - a.len())() &*&
            array_at_lft_(id.lft, p + (after.len - a.len()), d.len - after.len, _)
        };
    ens <collections::vec_deque::VecDeque<T, A>>.own(t, after);
{
    let start = d.head.0;
    let front = a.len();
    let back = b.len();
    let n = after.len;
    let k = id.lft;
    open deque_spare(k, p, start, front, back, cap);
    if n <= front {
        array_at_lft__join(p);
        assert array_at_lft_(k, p, start, ?before);
        array_at_lft__join((a as *T) + n);
        assert array_at_lft_(k, (a as *T) + n, cap - start - n, ?rest);
        if n == 0 {
            open deque_run::<T>(k, t, a as *T, 0)();
            open array_at_lft(k, a as *T, 0, ?none);
            open foreach(none, own::<T>(t));
            array_at_lft__join(p);
            raw_vec::RawVec_inv2::<T, A>();
            array_at_lft__to_u8s_at_lft_(p, cap);
            assert array_at_lft_(k, p as *u8, _, ?bytes);
            close buf_mem(t, after.buf, id, p, cap, bytes);
            close foreach(nil, own::<T>(t));
            close live_slots::<T>(t, cap, after.head.0, 0, bytes, nil);
            close <collections::vec_deque::VecDeque<T, A>>.own(t, after);
        } else {
            close array_at_lft(k, p, 0, nil);
            close foreach(nil, own::<T>(t));
            close deque_run::<T>(k, t, p, 0)();
            close deque_spare(k, p, start, n, 0, cap);
            deque_close_runs(after, start, n, 0);
        }
    } else {
        deque_pointer_offsets(p, n - front, d.len - n);
        array_at_lft__join(p + (n - front));
        close deque_spare(k, p, start, front, n - front, cap);
        deque_close_runs(after, start, front, n - front);
    }
}

// Read a destination slot after copying a contiguous source into the ring.
lem deque_replace_slot<T>(bytes: list<option<u8>>, source: list<option<u8>>,
                          cap: usize, dst: usize, count: usize, i: usize)
    req 0 <= dst &*& 0 <= count &*& dst + count <= cap &*& 0 <= i &*& i < cap &*&
        length(bytes) == cap * std::mem::size_of::<T>() &*&
        length(source) == count * std::mem::size_of::<T>();
    ens length(replace_bytes(bytes, dst * std::mem::size_of::<T>(), source)) == length(bytes) &*&
        nth(i, init_mask::<T>(replace_bytes(bytes, dst * std::mem::size_of::<T>(), source), cap)) ==
            (if dst <= i && i < dst + count {
                nth(i - dst, init_mask::<T>(source, count))
            } else { nth(i, init_mask::<T>(bytes, cap)) });
{
    let size = std::mem::size_of::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, dst, size);
    mul_mono_l(dst, dst + count, size);
    mul_mono_l(dst + count, cap, size);
    mul_mono_l(0, i, size);
    mul_mono_l(i + 1, cap, size);
    let before = take(dst * size, bytes);
    let after = drop((dst + count) * size, bytes);
    let output = replace_bytes(bytes, dst * size, source);
    length_take(dst * size, bytes);
    length_drop((dst + count) * size, bytes);
    std::deque_decode_slot::<T>(output, cap, i);
    if i < dst {
        mul_mono_l(i + 1, dst, size);
        deque_segment_append(before, append(source, after), i * size, size);
        deque_segment_take(bytes, i * size, size, dst * size);
        std::deque_decode_slot::<T>(bytes, cap, i);
    } else if i < dst + count {
        mul_mono_l(dst, i, size);
        mul_mono_l(i + 1, dst + count, size);
        deque_segment_append(before, append(source, after), i * size, size);
        deque_segment_append(source, after, (i - dst) * size, size);
        std::deque_decode_slot::<T>(source, count, i - dst);
    } else {
        mul_mono_l(dst + count, i, size);
        deque_segment_append(before, append(source, after), i * size, size);
        deque_segment_append(source, after, (i - dst) * size, size);
        deque_drop_drop(bytes, (dst + count) * size, (i - dst - count) * size);
        std::deque_decode_slot::<T>(bytes, cap, i);
    }
}

lem deque_decode_contiguous_part<T>(source: list<option<u8>>, count: usize, start: usize, n: usize, i: usize)
    req length(source) == count * std::mem::size_of::<T>() &*&
        0 <= start &*& 0 <= i &*& i < n &*& start + n <= count;
    ens nth(i, init_mask::<T>(segment(source, start * std::mem::size_of::<T>(), n * std::mem::size_of::<T>()), n)) ==
        nth(start + i, init_mask::<T>(source, count));
{
    let size = std::mem::size_of::<T>();
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, start, size);
    mul_mono_l(start + n, count, size);
    mul_mono_l(0, i, size);
    mul_mono_l(i + 1, n, size);
    length_drop(start * size, source);
    length_take(n * size, drop(start * size, source));
    deque_segment_take(drop(start * size, source), i * size, size, n * size);
    deque_drop_drop(source, start * size, i * size);
    std::deque_decode_slot::<T>(source, count, start + i);
    std::deque_decode_slot::<T>(segment(source, start * size, n * size), n, i);
}

lem deque_append_slice<T>(bytes: list<option<u8>>, cap: usize, head: usize, len: usize,
                          source: list<option<u8>>, values: list<T>, added: list<T>)
    req length(bytes) == cap * std::mem::size_of::<T>() &*&
        in_ring(head, cap) == true &*& length(values) == len &*& len + length(added) <= cap &*&
        length(source) == length(added) * std::mem::size_of::<T>() &*&
        ring_segments(init_mask::<T>(bytes, cap), cap, head, len) == map(some, values) &*&
        init_mask::<T>(source, length(added)) == map(some, added);
    ens length(slice_copy_bytes::<T>(bytes, source, cap, wrap_once(head + len, cap), length(added))) == length(bytes) &*&
        ring_segments(init_mask::<T>(slice_copy_bytes::<T>(bytes, source, cap, wrap_once(head + len, cap),
            length(added)), cap), cap, head, len + length(added)) == map(some, append(values, added));
{
    let count = length(added);
    let dst = wrap_once(head + len, cap);
    let size = std::mem::size_of::<T>();
    let output = slice_copy_bytes::<T>(bytes, source, cap, dst, count);
    if cap == 0 {
        assert len == 0 && count == 0;
        match source { nil => {} cons(b, bs) => { length_nonnegative(bs); } }
        match bytes { nil => {} cons(b, bs) => { length_nonnegative(bs); } }
        match values { nil => {} cons(v, vs) => { length_nonnegative(vs); } }
        match added { nil => {} cons(v, vs) => { length_nonnegative(vs); } }
    } else {
        let first = first_run(dst, count, cap);
        let left = take(first * size, source);
        let right = drop(first * size, source);
        std::alloc::is_valid_layout_size_of_align_of::<T>();
        mul_mono_l(0, first, size);
        mul_mono_l(first, count, size);
        length_take(first * size, source);
        length_drop(first * size, source);
        let middle = replace_bytes(bytes, dst * size, left);
        if first == count {
            take_length(source);
            assert left == source;
            deque_replace_slot::<T>(bytes, left, cap, dst, first, 0);
        } else {
            deque_replace_slot::<T>(bytes, left, cap, dst, first, 0);
            deque_replace_slot::<T>(middle, right, cap, 0, count - first, 0);
        }
        let slots = init_mask::<T>(output, cap);
        let live = ring_segments(slots, cap, head, len + count);
        let expected = map(some, append(values, added));
        deque_map_length(some, append(values, added));
        deque_map_length(some, values);
        deque_map_length(some, added);
        std::deque_decode_slot::<T>(output, cap, 0);
        deque_ring_length(slots, cap, head, len + count);
        let i = len + count;
        while i > 0
            inv 0 <= i &*& i <= len + count &*& drop(i, live) == drop(i, expected);
            decreases i;
        {
            i = i - 1;
            let physical = wrap_once(head + i, cap);
            deque_ring_nth(slots, cap, head, len + count, i);
            deque_replace_slot::<T>(bytes, left, cap, dst, first, physical);
            if first != count {
                deque_replace_slot::<T>(middle, right, cap, 0, count - first, physical);
            }
            join_map(some, values, added);
            if i < len {
                assert !(dst <= physical && physical < dst + first);
                if first != count { assert count - first <= physical; }
                std::deque_decode_slot::<T>(bytes, cap, physical);
                deque_ring_nth(init_mask::<T>(bytes, cap), cap, head, len, i);
                nth_append(map(some, values), map(some, added), i);
            } else {
                deque_wrap_offset(cap, head, len, i - len);
                if i - len < first {
                    assert physical == dst + i - len;
                    deque_decode_contiguous_part::<T>(source, count, 0, first, i - len);
                } else {
                    assert physical == i - len - first;
                    deque_decode_contiguous_part::<T>(source, count, first, count - first, physical);
                }
                nth_append_r(map(some, values), map(some, added), i - len);
            }
            nth_drop(0, i, live);
            nth_drop(0, i, expected);
            drop_n_plus_one(i, live);
            drop_n_plus_one(i, expected);
        }
    }
}

lem deque_drop_append_left<X>(n: usize, left: list<X>, right: list<X>)
    req 0 <= n &*& n <= length(left);
    ens drop(n, append(left, right)) == append(drop(n, left), right);
{
    match left {
        nil => {}
        cons(x, xs) => { if n != 0 { deque_drop_append_left(n - 1, xs, right); } }
    }
}

lem deque_unpack_growth<T, A>(self: *VecDeque<T, A>, old: usize, old_head: usize)
    req buf_mem::<T, A>(?t, ?buf, ?id, ?p, ?cap, ?after) &*&
        grown_blocks::<T>(t, p, cap, old, old_head, ?before, ?back, ?front, ?spare, ?left, ?right) &*&
        *self |-> ?d &*& d.buf == buf &*& old - old_head < d.len &*& d.len <= old &*&
        length(right) == d.len - (old - old_head) &*&
        in_ring(old_head, old) == true &*& 0 <= old &*& old < cap &*&
        in_ring(d.head.0, cap) == true &*&
        d.head.0 == growth_head(cap, old, old_head, d.len) &*&
        after == growth_bytes::<T>(before, cap, old, old_head, d.len) &*& 0 < std::mem::size_of::<T>();
    ens *self |-> d &*& collections::vec_deque::VecDeque_own::<T, A>(t, d) &*& deque_cap(d) == cap;
{
    open grown_blocks::<T>(t, p, cap, old, old_head, before, back, front, spare, left, right);
    open buf_mem(t, buf, id, p, cap, after);
    raw_vec::RawVec_inv2::<T, A>();
    deque_raw_geometry::<T, A>();
    let size = std::mem::size_of::<T>();
    let left_len = old - old_head;
    let left_bytes = left_len * size;
    let right_len = d.len - left_len;
    let right_bytes = right_len * size;
    let head_bytes = old_head * size;
    let start = d.head.0;
    std::alloc::is_valid_layout_size_of_align_of::<T>();
    mul_mono_l(0, old_head, size);
    mul_mono_l(old_head, old, size);
    mul_mono_l(0, right_len, size);
    mul_mono_l(right_len, old_head, size);
    let live_back = take(right_bytes, back);
    length_take(right_bytes, back);
    vals__of_u8s__take::<T>(right_len, back, old_head);
    take_append_l(right_bytes, back, append(front, spare));
    take_length(back);
    drop_append(head_bytes, back, append(front, spare));
    take_append_l(left_bytes, front, spare);
    take_length(front);
    drop_append(left_bytes, front, spare);
    drop_append(old * size, back, append(front, spare));
    take_append(old * size, back, append(front, spare));
    if left_len > right_len && cap - old >= right_len {
        mul_mono_l(old + right_len, cap, size);
        deque_drop_drop(before, old * size, right_bytes);
        assert after == append(append(back, front), append(live_back, drop(right_bytes, spare)));
        let copied_tail = append(live_back, drop(right_bytes, spare));
        append_assoc(back, front, copied_tail);
        drop_append(head_bytes, back, append(front, copied_tail));
        take_append_l(left_bytes, front, copied_tail);
        drop_append(left_bytes, front, copied_tail);
        drop_append(old * size, append(back, front), copied_tail);
        take_append_l(right_bytes, live_back, drop(right_bytes, spare));
        cut_deque_bytes(p, cap, old_head, left_len);
        u8s_at_lft__to_array_at_lft_(p + old_head, left_len);
        deque_initialize_run(id.lft, p + old_head, left_len, left);
        u8s_at_lft__to_array_at_lft_(p + old, cap - old);
        length_drop(right_bytes, spare);
        assert length(copied_tail) == (cap - old) * size;
        vals__of_u8s__take::<T>(right_len, copied_tail, cap - old);
        array_at_lft__split(p + old, right_len);
        deque_initialize_run(id.lft, p + old, right_len, right);
        array_at_lft_join(p + old_head);
        foreach_append(left, right);
        close deque_run::<T>(id.lft, t, p + old_head, d.len)();
        u8s_at_lft__to_array_at_lft_(p, old_head);
        deque_pointer_offsets(p, old, right_len);
        close array_at_lft(id.lft, p, 0, nil);
        close foreach([], own::<T>(t));
        close deque_run::<T>(id.lft, t, p, 0)();
        close deque_spare(id.lft, p, old_head, d.len, 0, cap);
        deque_close_runs(d, old_head, d.len, 0);
    } else {
        mul_mono_l(old_head, start, size);
        let start_bytes = start * size;
        assert length(before) == cap * size;
        assert drop(start_bytes + left_bytes, before) == nil;
        assert after == append(take(start_bytes, before), front);
        length_take(start_bytes, before);
        take_append_l(start_bytes, take(start_bytes, before), front);
        take_length(take(start_bytes, before));
        take_append(start_bytes, back, append(front, spare));
        take_append_l(right_bytes, back, take(start_bytes - head_bytes, append(front, spare)));
        drop_append(start_bytes, take(start_bytes, before), front);
        cut_deque_bytes(p, cap, start, left_len);
        vals__of_u8s__take::<T>(right_len, take(start_bytes, before), start);
        u8s_at_lft__to_array_at_lft_(p, start);
        array_at_lft__split(p, right_len);
        deque_initialize_run(id.lft, p, right_len, right);
        u8s_at_lft__to_array_at_lft_(p + start, left_len);
        deque_initialize_run(id.lft, p + start, left_len, left);
        deque_pointer_offsets(p, start, left_len);
        u8s_at_lft__to_array_at_lft_(p + cap, 0);
        close deque_run::<T>(id.lft, t, p, right_len)();
        close deque_run::<T>(id.lft, t, p + start, left_len)();
        close deque_spare(id.lft, p, start, left_len, right_len, cap);
        deque_close_runs(d, start, left_len, right_len);
    }
}

// RawVec preserves the old slots as a prefix. Keep the logical sequence
// framed while preparing the contiguous or wrapped layout for the move.
lem deque_prepare_growth<T, A>(old_cap: usize, head: usize, values: list<T>)
    req raw_vec::RawVec::<T, A>(?t, ?buf, ?id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p, cap, ?slots) &*& 0 < std::mem::size_of::<T>() &*&
        0 <= old_cap &*& old_cap < cap &*& in_ring(head, old_cap) == true &*&
        length(values) <= old_cap &*& foreach(values, own::<T>(t)) &*&
        ring_segments(take(old_cap, slots), old_cap, head, length(values)) == map(some, values);
    ens buf_mem(t, buf, id, p, cap, ?new_bytes) &*&
        if length(values) <= old_cap - head {
            live_slots::<T>(t, cap, head, length(values), new_bytes, values)
        } else {
            grown_blocks::<T>(t, p, cap, old_cap, head, new_bytes, _, _, _, _, ?right) &*&
            length(right) == length(values) - (old_cap - head)
        };
{
    let len = length(values);
    if len <= old_cap - head {
        length_take(old_cap, slots);
        let prefix = take(old_cap, slots);
        append_take_drop_n(slots, old_cap);
        append_take_drop_n(prefix, head);
        length_take(head, prefix);
        append_assoc(take(head, prefix), drop(head, prefix), drop(old_cap, slots));
        drop_append(head, take(head, prefix), append(drop(head, prefix), drop(old_cap, slots)));
        length_drop(head, prefix);
        take_append_l(len, drop(head, prefix), drop(old_cap, slots));
        raw_vec::RawVec_inv2::<T, A>();
        array_at_lft__to_u8s_at_lft_(p, cap);
        assert array_at_lft_(id.lft, p as *u8, _, ?new_bytes);
        close buf_mem(t, buf, id, p, cap, new_bytes);
        close live_slots::<T>(t, cap, head, len, new_bytes, values);
    } else {
        deque_pack_growth::<T, A>(old_cap, head, values);
    }
}

lem deque_open_slot<T, A>(off: usize)
    req collections::vec_deque::VecDeque_own::<T, A>(?t, ?d) &*& 0 <= off &*& off < deque_cap(d);
    ens raw_vec::RawVec(t, d.buf, ?id, ?p, ?cap) &*& cap == deque_cap(d) &*&
        array_at_lft_(id.lft, p, off, ?prefix) &*&
        partial_ring(t, id.lft, p + off, d.len, ?values, ?state) &*&
        array_at_lft_(id.lft, p + (off + 1), cap - off - 1, ?suffix) &*&
        in_ring(d.head.0, cap) == true &*& 0 <= d.len &*& d.len <= cap &*&
        ring_segments(append(prefix, cons(state, suffix)), cap, d.head.0, d.len) == map(some, values);
{
    open collections::vec_deque::VecDeque_own::<T, A>(t, d);
    open buf_mem(t, d.buf, ?id, ?p, ?cap, ?bytes);
    open live_slots::<T>(t, cap, d.head.0, d.len, bytes, ?values);
    raw_vec::RawVec_inv2::<T, A>();
    deque_raw_geometry::<T, A>();
    u8s_at_lft__to_array_at_lft_(p, cap);
    let slots = init_mask::<T>(bytes, cap);
    deque_split_slots(id.lft, p, cap, slots, off);
    let rest = drop(off, slots);
    deque_split_slots(id.lft, p + off, cap - off, rest, 1);
    open array_at_lft_(id.lft, p + off, 1, take(1, rest));
    assert points_to_at_lft_(id.lft, p + off, ?state);
    assert array_at_lft_(id.lft, p + off + 1, 0, ?end);
    open array_at_lft_(id.lft, p + off + 1, 0, end);
    append_take_drop_n(rest, 1);
    append_take_drop_n(slots, off);
    close partial_ring(t, id.lft, p + off, d.len, values, state);
}

lem deque_close_slot<T, A>(d: VecDeque<T, A>, off: usize)
    req raw_vec::RawVec(?t, d.buf, ?id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p, off, ?prefix) &*&
        partial_ring(t, id.lft, p + off, d.len, ?values, ?state) &*&
        array_at_lft_(id.lft, p + (off + 1), cap - off - 1, ?suffix) &*&
        in_ring(d.head.0, cap) == true &*& 0 <= d.len &*& d.len <= cap &*& 0 <= off &*& off < cap &*&
        ring_segments(append(prefix, cons(state, suffix)), cap, d.head.0, d.len) == map(some, values);
    ens collections::vec_deque::VecDeque_own::<T, A>(t, d);
{
    open partial_ring(t, id.lft, p + off, d.len, values, state);
    close array_at_lft_(id.lft, p + off, cap - off, cons(state, suffix));
    array_at_lft__join(p);
    raw_vec::RawVec_inv2::<T, A>();
    array_at_lft__to_u8s_at_lft_(p, cap);
    assert array_at_lft_(id.lft, p as *u8, cap * std::mem::size_of::<T>(), ?bytes);
    close live_slots::<T>(t, cap, d.head.0, d.len, bytes, values);
    close buf_mem(t, d.buf, id, p, cap, bytes);
    close collections::vec_deque::VecDeque_own::<T, A>(t, d);
}

// Zero-sized slots all decode from the same empty byte sequence. Extracting
// any ring range therefore yields the same slots for a given length.
pred zst_frame<T>(k: lifetime_t, p: *T, n: usize, vs: list<option<T>>) =
    array_at_lft_(k, p, n, vs);

lem deque_zst_slots<T>(p: *T, n: usize)
    req std::mem::size_of::<T>() == 0 &*& array_at_lft_(?k, p, n, ?slots);
    ens array_at_lft_(k, p, n, slots) &*& slots == init_mask::<T>(nil, n);
{
    array_at_lft__to_u8s_at_lft_(p, n);
    assert array_at_lft_(k, p as *u8, 0, ?bytes);
    match bytes { nil => {} cons(b, bs) => { length_nonnegative(bs); } }
    u8s_at_lft__to_array_at_lft_(p, n);
}

// Compare the physical runs with the same slots joined in logical order.
lem deque_zst_segments<T>(p: *T, cap: usize, head: usize, len: usize)
    req array_at_lft_(?k, p, cap, ?slots) &*& std::mem::size_of::<T>() == 0 &*&
        0 <= head &*& head < cap &*& 0 <= len &*& len <= cap;
    ens array_at_lft_(k, p, cap, slots) &*& ring_segments(slots, cap, head, len) == init_mask::<T>(nil, len);
{
    deque_zst_slots(p, cap);
    let front = cap - head;
    let left = drop(head, slots);
    let right = take(head, slots);
    append_take_drop_n(slots, head);
    length_drop(head, slots);
    length_take(head, slots);
    assert p + head == p;
    array_at_lft__split(p, head);
    close zst_frame(k, p, head, right);
    if len <= front {
        array_at_lft__split(p, len);
        close zst_frame(k, p, front - len, drop(len, left));
        deque_zst_slots(p, len);
        open zst_frame(k, p, front - len, drop(len, left));
        open zst_frame(k, p, head, right);
        array_at_lft__join(p);
        array_at_lft__join(p);
    } else {
        let back = len - front;
        close zst_frame(k, p, front, left);
        open zst_frame(k, p, head, right);
        array_at_lft__split(p, back);
        close zst_frame(k, p, head - back, drop(back, right));
        open zst_frame(k, p, front, left);
        array_at_lft__join(p);
        assert array_at_lft_(k, p, len, append(left, take(back, right)));
        deque_zst_slots(p, len);
        take_append_l(back, right, left);
        open zst_frame(k, p, head - back, drop(back, right));
        array_at_lft__join(p);
    }
    deque_zst_slots(p, cap);
}

lem deque_restore_insert<T, A>(d: VecDeque<T, A>, after: VecDeque<T, A>, off: usize,
                             previous: option<T>, front: bool)
    req raw_vec::RawVec(?t, after.buf, ?id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p, off, ?prefix) &*&
        array_at_lft_(id.lft, p + (off + 1), cap - off - 1, ?suffix) &*&
        foreach(?values, own::<T>(t)) &*& length(values) == d.len &*&
        full_borrow_content_at_lft::<T>(id.lft, t, p + off)() &*&
        0 <= d.head.0 &*& d.head.0 < cap &*& 0 <= d.len &*& d.len < cap &*&
        off == (if front { if d.head.0 == 0 { cap - 1 } else { d.head.0 - 1 } } else { wrap_once(d.head.0 + d.len, cap) }) &*&
        in_ring(after.head.0, cap) == true &*& after.len == d.len + 1 &*&
        (std::mem::size_of::<T>() == 0 || after.head.0 == (if front { off } else { d.head.0 })) &*&
        ring_segments(append(prefix, cons(previous, suffix)), cap, d.head.0, d.len) == map(some, values);
    ens collections::vec_deque::VecDeque_own::<T, A>(t, after);
{
    open full_borrow_content_at_lft::<T>(id.lft, t, p + off)();
    assert points_to_at_lft(id.lft, p + off, ?value);
    open points_to_at_lft(id.lft, p + off, value);
    deque_raw_geometry::<T, A>();
    ring_insert(prefix, previous, suffix, some(value), cap, d.head.0, d.len, front);
    close own::<T>(t)(value);
    if front {
        close foreach(cons(value, values), own::<T>(t));
        close partial_ring(t, id.lft, p + off, after.len, cons(value, values), some(value));
    } else {
        close foreach([], own::<T>(t));
        close foreach([value], own::<T>(t));
        foreach_append(values, [value]);
        let inserted = append(values, [value]);
        take_append_l(d.len, values, [value]);
        drop_append(d.len, values, [value]);
        cut_map(some, inserted, d.len);
        append_take_drop_n(map(some, inserted), d.len);
        close partial_ring(t, id.lft, p + off, after.len, append(values, [value]), some(value));
    }
    let logical_head = if front { off } else { d.head.0 };
    let logical = collections::vec_deque::VecDeque::<T, A> {
        head: collections::vec_deque::index::WrappedIndex { 0: logical_head }, len: after.len, buf: after.buf
    };
    deque_close_slot::<T, A>(logical, off);
    if after.head.0 != logical_head {
        open collections::vec_deque::VecDeque_own::<T, A>(t, logical);
        open buf_mem(t, after.buf, ?storage, ?base, ?n, ?bytes);
        open live_slots::<T>(t, n, logical_head, logical.len, bytes, ?inserted);
        raw_vec::RawVec_inv2::<T, A>();
        deque_raw_geometry::<T, A>();
        open array_at_lft_(storage.lft, base as *u8, 0, bytes);
        close array_at_lft_(storage.lft, base as *u8, 0, nil);
        u8s_at_lft__to_array_at_lft_(base, n);
        deque_zst_segments(base, n, logical_head, logical.len);
        deque_zst_segments(base, n, after.head.0, after.len);
        array_at_lft__to_u8s_at_lft_(base, n);
        assert array_at_lft_(storage.lft, base as *u8, 0, ?empty);
        open array_at_lft_(storage.lft, base as *u8, 0, empty);
        close array_at_lft_(storage.lft, base as *u8, 0, nil);
        close live_slots::<T>(t, n, after.head.0, after.len, nil, inserted);
        close buf_mem(t, after.buf, storage, base, n, nil);
        close collections::vec_deque::VecDeque_own::<T, A>(t, after);
    } else {
        assert logical == after;
    }
}

lem deque_restore_index_insert<T, A>(after: VecDeque<T, A>, index: usize, off: usize, old: option<T>)
    req raw_vec::RawVec(?t, after.buf, ?id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p, off, ?prefix) &*&
        array_at_lft_(id.lft, p + (off + 1), cap - off - 1, ?suffix) &*&
        foreach(?values, own::<T>(t)) &*& length(values) + 1 == after.len &*&
        full_borrow_content_at_lft::<T>(id.lft, t, p + off)() &*&
        0 <= after.head.0 &*& after.head.0 < cap &*& 0 <= index &*& index < after.len &*& after.len <= cap &*&
        off == wrap_once(after.head.0 + index, cap) &*&
        take(index, ring_segments(append(prefix, cons(old, suffix)), cap, after.head.0, after.len)) ==
            map(some, take(index, values)) &*&
        drop(index + 1, ring_segments(append(prefix, cons(old, suffix)), cap, after.head.0, after.len)) ==
            map(some, drop(index, values));
    ens collections::vec_deque::VecDeque_own::<T, A>(t, after);
{
    open full_borrow_content_at_lft::<T>(id.lft, t, p + off)();
    assert points_to_at_lft(id.lft, p + off, ?value);
    open points_to_at_lft(id.lft, p + off, value);
    deque_ring_write(prefix, old, value, suffix, cap, after.head.0, after.len, index);
    let left = take(index, values);
    let right = drop(index, values);
    let inserted = append(left, cons(value, right));
    foreach_split(values, own::<T>(t), index);
    close own::<T>(t)(value);
    close foreach(cons(value, right), own::<T>(t));
    foreach_append(left, cons(value, right));
    join_map(some, left, cons(value, right));
    close partial_ring(t, id.lft, p + off, after.len, inserted, some(value));
    deque_close_slot::<T, A>(after, off);
}

// Carries the deque's outstanding borrow and the two sides of the insertion gap.
pred buffer_write_insert<T, A>(t: thread_id_t, self: *VecDeque<T, A>, d: VecDeque<T, A>,
                               id: alloc_id_t, p: *T, cap: usize, slot: *T, gap: usize, index: usize, old: option<T>, q: real,
                               borrow: lifetime_t, borrow_q: real, caller_lft: lifetime_t, caller_q: real) =
    close_lifetime_trade_token(q, id.lft, caller_q, caller_lft) &*&
    close_full_borrow_token_strong_(borrow, <VecDeque<T, A>>.full_borrow_content(t, self), borrow_q) &*&
    lifetime_inclusion(borrow, id.lft) == true &*&
    array_at_lft_(id.lft, p, gap, ?prefix) &*&
    array_at_lft_(id.lft, p + (gap + 1), cap - gap - 1, ?suffix) &*& p + gap == slot &*&
    foreach(?values, own::<T>(t)) &*& length(values) + 1 == d.len &*&
    0 <= d.head.0 &*& d.head.0 < cap &*& d.len <= cap &*&
    0 <= index &*& index < d.len &*& gap == wrap_once(d.head.0 + index, cap) &*&
    take(index, ring_segments(append(prefix, cons(old, suffix)), cap, d.head.0, d.len)) == map(some, take(index, values)) &*&
    drop(index + 1, ring_segments(append(prefix, cons(old, suffix)), cap, d.head.0, d.len)) == map(some, drop(index, values));

lem deque_open_gap<T, A>(off: usize)
    req buf_mem::<T, A>(?t, ?buf, ?id, ?p, ?cap, ?bytes) &*& 0 <= off &*& off < cap;
    ens raw_vec::RawVec(t, buf, id, p, cap) &*&
        array_at_lft_(id.lft, p, off, ?prefix) &*&
        points_to_at_lft_(id.lft, p + off, ?state) &*&
        array_at_lft_(id.lft, p + (off + 1), cap - off - 1, ?suffix) &*&
        init_mask::<T>(bytes, cap) == append(prefix, cons(state, suffix));
{
    open buf_mem(t, buf, id, p, cap, bytes);
    raw_vec::RawVec_inv2::<T, A>();
    u8s_at_lft__to_array_at_lft_(p, cap);
    let slots = init_mask::<T>(bytes, cap);
    deque_split_slots(id.lft, p, cap, slots, off);
    let rest = drop(off, slots);
    deque_split_slots(id.lft, p + off, cap - off, rest, 1);
    open array_at_lft_(id.lft, p + off, 1, take(1, rest));
    assert array_at_lft_(id.lft, p + off + 1, 0, ?end);
    open array_at_lft_(id.lft, p + off + 1, 0, end);
    append_take_drop_n(rest, 1);
    append_take_drop_n(slots, off);
}

lem deque_close_gap<T, A>(off: usize)
    req raw_vec::RawVec::<T, A>(?t, ?buf, ?id, ?p, ?cap) &*&
        0 <= off &*& off < cap &*& array_at_lft_(id.lft, p, off, ?prefix) &*&
        points_to_at_lft_(id.lft, p + off, ?state) &*&
        array_at_lft_(id.lft, p + (off + 1), cap - off - 1, ?suffix);
    ens buf_mem(t, buf, id, p, cap, ?bytes) &*& init_mask::<T>(bytes, cap) == append(prefix, cons(state, suffix));
{
    close array_at_lft_(id.lft, p + off, cap - off, cons(state, suffix));
    array_at_lft__join(p);
    raw_vec::RawVec_inv2::<T, A>();
    array_at_lft__to_u8s_at_lft_(p, cap);
    close buf_mem(t, buf, id, p, cap, _);
}

lem foreach_send<T>(t0: thread_id_t, t1: thread_id_t, values: list<T>)
    req foreach(values, own::<T>(t0)) &*& type_interp::<T>() &*& is_Send(typeid(T)) == true;
    ens type_interp::<T>() &*& foreach(values, own::<T>(t1));
{
    open foreach(values, own::<T>(t0));
    match values {
        nil => {}
        cons(value, rest) => {
            open own::<T>(t0)(value);
            Send::send::<T>(t0, t1, value);
            close own::<T>(t1)(value);
            foreach_send(t0, t1, rest);
        }
    }
    close foreach(values, own::<T>(t1));
}

lem collections::vec_deque::VecDeque_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(T)) == true &*&
        is_Send(typeid(A)) == true &*& collections::vec_deque::VecDeque_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& collections::vec_deque::VecDeque_own::<T, A>(t1, v);
{
    open collections::vec_deque::VecDeque_own::<T, A>(t0, v);
    open buf_mem(t0, v.buf, ?id, ?p, ?cap, ?bytes);
    open live_slots::<T>(t0, cap, v.head.0, v.len, bytes, ?values);
    raw_vec::RawVec_send_::<T, A>(t1);
    foreach_send(t0, t1, values);
    close live_slots::<T>(t1, cap, v.head.0, v.len, bytes, values);
    close buf_mem(t1, v.buf, id, p, cap, bytes);
    close collections::vec_deque::VecDeque_own::<T, A>(t1, v);
}

fix upcast_values<T0, T1>(values: list<T0>) -> list<T1> {
    match values {
        nil => nil,
        cons(value, rest) => cons::<T1>(upcast(value), upcast_values::<T0, T1>(rest)),
    }
}

lem foreach_covariant<T0, T1>(t: thread_id_t, values: list<T0>)
    req foreach(values, own::<T0>(t)) &*& type_interp::<T0>() &*& type_interp::<T1>() &*&
        is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*&
        foreach(upcast_values::<T0, T1>(values), own::<T1>(t)) &*&
        length(upcast_values::<T0, T1>(values)) == length(values);
{
    open foreach(values, own::<T0>(t));
    match values {
        nil => {}
        cons(value, rest) => {
            open own::<T0>(t)(value);
            own_mono::<T0, T1>(t, value);
            close own::<T1>(t)(upcast(value));
            foreach_covariant::<T0, T1>(t, rest);
        }
    }
    close foreach(upcast_values::<T0, T1>(values), own::<T1>(t));
}

lem ring_mask_covariant<T0, T1>(bytes: list<option<u8>>, cap: usize, head: usize, len: usize, values: list<T0>)
    req is_subtype_of::<T0, T1>() == true &*&
        ring_segments(init_mask::<T0>(bytes, cap), cap, head, len) == map(some, values);
    ens ring_segments(init_mask::<T1>(bytes, cap), cap, head, len) == map(some, upcast_values::<T0, T1>(values));
{
    // A lifetime-only change in the element type preserves the decoded values.
    assume(ring_segments(init_mask::<T1>(bytes, cap), cap, head, len) == map(some, upcast_values::<T0, T1>(values)));
}

lem usize_upcast_identity(n: usize)
    req true;
    ens upcast::<usize, usize>(n) == n;
{
    assume(upcast::<usize, usize>(n) == n);
}

lem wrapped_index_upcast_identity(i: WrappedIndex)
    req true;
    ens upcast::<WrappedIndex, WrappedIndex>(i) == i;
{
    assume(upcast::<WrappedIndex, WrappedIndex>(i) == i);
}

lem collections::vec_deque::VecDeque_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true &*& collections::vec_deque::VecDeque_own::<T0, A0>(?t, ?v);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        collections::vec_deque::VecDeque_own::<T1, A1>(t, collections::vec_deque::VecDeque::<T1, A1> { head: upcast(v.head), len: upcast(v.len), buf: upcast(v.buf) });
{
    open collections::vec_deque::VecDeque_own::<T0, A0>(t, v);
    open buf_mem(t, v.buf, ?id, ?p, ?cap, ?bytes);
    open live_slots::<T0>(t, cap, v.head.0, v.len, bytes, ?values);
    raw_vec::subtype_layout::<T0, T1>();
    open raw_vec::RawVec(t, v.buf, id, p, cap);
    open raw_vec::RawVecInner(t, v.buf.inner, _, id, _, cap);
    raw_vec::RawVec_upcast::<T0, T1, A0, A1>(v.buf);
    raw_vec::RawVecInner_upcast::<A0, A1>(v.buf.inner);
    std::ptr::NonNull_upcast::<u8, u8>(v.buf.inner.ptr);
    std::alloc::Allocator_upcast::<A0, A1>(v.buf.inner.alloc);
    raw_vec::cap_upcast_preserves_value(v.buf.inner.cap);
    usize_upcast_identity(v.len);
    wrapped_index_upcast_identity(v.head);
    let widened = collections::vec_deque::VecDeque::<T1, A1> { head: upcast(v.head), len: upcast(v.len), buf: upcast(v.buf) };
    close raw_vec::RawVecInner(t, widened.buf.inner, std::alloc::Layout::new::<T1>(), id, p as *u8, cap);
    close raw_vec::RawVec(t, widened.buf, id, p as *T1, cap);
    close buf_mem(t, widened.buf, id, p as *T1, cap, bytes);
    foreach_covariant::<T0, T1>(t, values);
    ring_mask_covariant::<T0, T1>(bytes, cap, v.head.0, v.len, values);
    close live_slots::<T1>(t, cap, widened.head.0, widened.len, bytes, upcast_values::<T0, T1>(values));
    close collections::vec_deque::VecDeque_own::<T1, A1>(t, widened);
}

lem deque_share_run_head<T>(k: lifetime_t, storage: lifetime_t, t: thread_id_t, p: *T, n: usize)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*&
        lifetime_inclusion(k, storage) == true &*& 0 < n &*& full_borrow(k, deque_run::<T>(storage, t, p, n));
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*&
        [_](<T>.share)(k, t, p) &*& full_borrow(k, deque_run::<T>(storage, t, p + 1, n - 1));
{
    let inner = open_full_borrow_strong_m(k, deque_run::<T>(storage, t, p, n), q);
    open deque_run::<T>(storage, t, p, n)();
    assert array_at_lft(storage, p, n, ?values);
    open array_at_lft(storage, p, n, values);
    assert values == cons(?value, ?rest);
    open foreach(values, own::<T>(t));
    open own::<T>(t)(value);
    let cell = full_borrow_content_at_lft::<T>(storage, t, p);
    let tail = deque_run::<T>(storage, t, p + 1, n - 1);
    let whole = deque_run::<T>(storage, t, p, n);
    close full_borrow_content_at_lft::<T>(storage, t, p)();
    close deque_run::<T>(storage, t, p + 1, n - 1)();
    close sep(cell, tail)();
    produce_lem_ptr_chunk full_borrow_convert_strong(True, sep(cell, tail), inner, whole)() {
        open sep(cell, tail)();
        open full_borrow_content_at_lft::<T>(storage, t, p)();
        open deque_run::<T>(storage, t, p + 1, n - 1)();
        assert points_to_at_lft(storage, p, ?v);
        assert array_at_lft(storage, p + 1, n - 1, ?vs);
        close own::<T>(t)(v);
        close foreach(cons(v, vs), own::<T>(t));
        close array_at_lft(storage, p, n, cons(v, vs));
        close deque_run::<T>(storage, t, p, n)();
    } {
        close True();
        close_full_borrow_strong_m(inner, whole, sep(cell, tail));
    }
    full_borrow_mono(inner, k, sep(cell, tail));
    full_borrow_split_m(k, cell, tail);
    full_borrow_at_lft_to_full_borrow(k, storage, t, p);
    share_full_borrow_m(k, t, p);
}

lem deque_run_share<T>(k: lifetime_t, storage: lifetime_t, t: thread_id_t, p: *T, n: usize)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& 0 <= n &*&
        lifetime_inclusion(k, storage) == true &*& full_borrow(k, deque_run::<T>(storage, t, p, n));
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*&
        [_]array_share(k, t, p, n);
{
    let current = p;
    let left = n;
    while true
        req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& 0 <= left &*&
            full_borrow(k, deque_run::<T>(storage, t, current, left));
        ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*&
            [_]array_share(k, t, old_current, old_left);
        decreases left;
    {
        if left == 0 {
            leak full_borrow(k, deque_run::<T>(storage, t, current, left));
            close array_share(k, t, current, left);
            leak array_share(k, t, current, left);
            break;
        }
        deque_share_run_head(k, storage, t, current, left);
        current = current + 1;
        left = left - 1;
        recursive_call();
        close array_share(k, t, old_current, old_left);
        leak array_share(k, t, old_current, old_left);
    }
}

lem deque_array_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, p: *T, n: usize)
    req [_]array_share(k, t, p, n) &*& type_interp::<T>() &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& [_]array_share(k1, t, p, n);
{
    open array_share(k, t, p, n);
    if n != 0 {
        share_mono(k, k1, t, p);
        deque_array_share_mono(k, k1, t, p + 1, n - 1);
    }
    close array_share(k1, t, p, n);
    leak array_share(k1, t, p, n);
}

lem deque_array_sync<T>(k: lifetime_t, t: thread_id_t, t1: thread_id_t, p: *T, n: usize)
    req [_]array_share(k, t, p, n) &*& type_interp::<T>() &*& is_Sync(typeid(T)) == true;
    ens type_interp::<T>() &*& [_]array_share(k, t1, p, n);
{
    open array_share(k, t, p, n);
    if n != 0 {
        Sync::sync::<T>(k, t, t1, p);
        deque_array_sync(k, t, t1, p + 1, n - 1);
    }
    close array_share(k, t1, p, n);
    leak array_share(k, t1, p, n);
}

lem deque_array_share_at<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, index: usize)
    req [_]array_share(k, t, p, n) &*& 0 <= index &*& index < n;
    ens [_](<T>.share)(k, t, p + index);
{
    open array_share(k, t, p, n);
    if index != 0 { deque_array_share_at(k, t, p + 1, n - 1, index - 1); }
}

pred_ctor deque_run_except<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, i: usize)() =
    array_at_lft(k, p, i, ?left) &*& foreach(left, own::<T>(t)) &*&
    array_at_lft(k, p + (i + 1), n - i - 1, ?right) &*& foreach(right, own::<T>(t));

lem deque_run_extract<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, i: usize)
    req deque_run::<T>(k, t, p, n)() &*& 0 <= i &*& i < n;
    ens deque_run_except::<T>(k, t, p, n, i)() &*& full_borrow_content_at_lft::<T>(k, t, p + i)();
{
    open deque_run::<T>(k, t, p, n)();
    assert array_at_lft(k, p, n, ?values);
    array_at_lft_split(p, i);
    array_at_lft_split(p + i, 1);
    deque_pointer_offsets(p, i, 1);
    foreach_split(values, own::<T>(t), i);
    let tail = drop(i, values);
    length_drop(i, values);
    match tail {
        nil => {}
        cons(value, rest) => {
            open array_at_lft(k, p + i, 1, [value]);
            open array_at_lft(k, p + (i + 1), 0, nil);
            open foreach(tail, own::<T>(t));
            open own::<T>(t)(value);
            close full_borrow_content_at_lft::<T>(k, t, p + i)();
        }
    }
    close deque_run_except::<T>(k, t, p, n, i)();
}

lem deque_run_restore<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, i: usize)
    req deque_run_except::<T>(k, t, p, n, i)() &*&
        full_borrow_content_at_lft::<T>(k, t, p + i)() &*& 0 <= i &*& i < n;
    ens deque_run::<T>(k, t, p, n)();
{
    open deque_run_except::<T>(k, t, p, n, i)();
    open full_borrow_content_at_lft::<T>(k, t, p + i)();
    assert points_to_at_lft(k, p + i, ?value);
    assert array_at_lft(k, p, i, ?left);
    assert array_at_lft(k, p + (i + 1), n - i - 1, ?right);
    deque_pointer_offsets(p, i, 1);
    close array_at_lft(k, p + i, n - i, cons(value, right));
    array_at_lft_join(p);
    close own::<T>(t)(value);
    close foreach(cons(value, right), own::<T>(t));
    foreach_append(left, cons(value, right));
    close deque_run::<T>(k, t, p, n)();
}

lem deque_run_split<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, cut: usize)
    req deque_run::<T>(k, t, p, n)() &*& 0 <= cut &*& cut <= n;
    ens deque_run::<T>(k, t, p, cut)() &*& deque_run::<T>(k, t, p + cut, n - cut)();
{
    open deque_run::<T>(k, t, p, n)();
    assert array_at_lft(k, p, n, ?values);
    array_at_lft_split(p, cut);
    foreach_split(values, own::<T>(t), cut);
    close deque_run::<T>(k, t, p, cut)();
    close deque_run::<T>(k, t, p + cut, n - cut)();
}

lem deque_run_join<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, cut: usize)
    req deque_run::<T>(k, t, p, cut)() &*& deque_run::<T>(k, t, p + cut, n - cut)();
    ens deque_run::<T>(k, t, p, n)();
{
    open deque_run::<T>(k, t, p, cut)();
    assert array_at_lft(k, p, cut, ?left);
    open deque_run::<T>(k, t, p + cut, n - cut)();
    assert array_at_lft(k, p + cut, n - cut, ?right);
    array_at_lft_join(p);
    foreach_append(left, right);
    close deque_run::<T>(k, t, p, n)();
}

lem deque_range_layout<T, A>(d: VecDeque<T, A>, bounds: std::ops::Range<usize>,
                            a: std::ops::Range<usize>, b: std::ops::Range<usize>)
    req in_ring(d.head.0, deque_cap(d)) == true &*& 0 <= d.len &*& d.len <= deque_cap(d) &*&
        deque_cap(d) <= isize::MAX &*& 0 <= bounds.start &*& bounds.start <= bounds.end &*& bounds.end <= d.len &*&
        a.start == slice_first_start(d.head.0, bounds.start, bounds.end, deque_cap(d)) &*&
        a.end == a.start + first_run(a.start, bounds.end - bounds.start, deque_cap(d)) &*&
        b.start == 0 &*& b.end == bounds.end - bounds.start - (a.end - a.start);
    ens 0 <= a.end - a.start &*& 0 <= b.end &*& a.end - a.start + b.end == bounds.end - bounds.start &*&
        if bounds.start == bounds.end {
            a.start == 0 &*& a.end == 0 &*& b.end == 0
        } else if bounds.start < first_run(d.head.0, d.len, deque_cap(d)) {
            a.start == d.head.0 + bounds.start &*& a.end <= d.head.0 + first_run(d.head.0, d.len, deque_cap(d)) &*&
            b.end <= d.len - first_run(d.head.0, d.len, deque_cap(d))
        } else {
            a.start == bounds.start - first_run(d.head.0, d.len, deque_cap(d)) &*&
            a.end <= d.len - first_run(d.head.0, d.len, deque_cap(d)) &*& b.end == 0
        };
{}

lem deque_share_slice<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, start: usize, count: usize)
    req [_]array_share(k, t, p, n) &*& 0 <= start &*& 0 <= count &*& start + count <= n;
    ens [_]array_share(k, t, p + start, count);
{
    let i = 0;
    while i < start
        inv 0 <= i &*& i <= start &*& [_]array_share(k, t, p + i, n - i);
        decreases start - i;
    {
        deque_pointer_offsets(p, i, 1);
        open array_share(k, t, p + i, n - i);
        i = i + 1;
    }
    let base = p + start;
    let available = n - start;
    while true
        req [_]array_share(k, t, base, available) &*& 0 <= count &*& count <= available;
        ens [_]array_share(k, t, old_base, old_count);
        decreases count;
    {
        if count == 0 {
            close array_share(k, t, base, count);
            leak array_share(k, t, base, count);
            break;
        }
        open array_share(k, t, base, available);
        base = base + 1;
        available = available - 1;
        count = count - 1;
        recursive_call();
        close array_share(k, t, old_base, old_count);
        leak array_share(k, t, old_base, old_count);
    }
}

lem deque_share_join_zst<T>(k: lifetime_t, t: thread_id_t, p: *T, first: usize, second: usize)
    req std::mem::size_of::<T>() == 0 &*& 0 <= first &*& 0 <= second &*&
        [_]array_share(k, t, p, first) &*& [_]array_share(k, t, p, second);
    ens [_]array_share(k, t, p, first + second);
{
    while first > 0
        req 0 <= first &*& [_]array_share(k, t, p, first) &*& [_]array_share(k, t, p, second);
        ens [_]array_share(k, t, p, old_first + second);
        decreases first;
    {
        open array_share(k, t, p, first);
        assert p + 1 == p;
        first = first - 1;
        recursive_call();
        close array_share(k, t, p, old_first + second);
        leak array_share(k, t, p, old_first + second);
    }
}

lem deque_share_selected<T, A>(k: lifetime_t, t: thread_id_t, d: VecDeque<T, A>,
                              bounds: std::ops::Range<usize>, a: std::ops::Range<usize>, b: std::ops::Range<usize>)
    req deque_shared_runs(k, t, d) &*& 0 <= d.len &*& d.len <= deque_cap(d) &*&
        0 <= bounds.start &*& bounds.start <= bounds.end &*& bounds.end <= d.len &*&
        a.start == slice_first_start(d.head.0, bounds.start, bounds.end, deque_cap(d)) &*&
        a.end == a.start + first_run(a.start, bounds.end - bounds.start, deque_cap(d)) &*&
        b.start == 0 &*& b.end == bounds.end - bounds.start - (a.end - a.start);
    ens [_]array_share(k, t, deque_base(d) + a.start, a.end - a.start) &*&
        [_]array_share(k, t, deque_base(d), b.end);
{
    open deque_shared_runs(k, t, d);
    let p = deque_base(d);
    let front = first_run(d.head.0, d.len, deque_cap(d));
    let back = d.len - front;
    let n = a.end - a.start;
    deque_pointer_zero(p);
    if bounds.start == bounds.end {
        close array_share(k, t, p, 0);
        leak array_share(k, t, p, 0);
    } else if std::mem::size_of::<T>() == 0 {
        assert p + a.start == p;
        deque_share_join_zst(k, t, p, front, back);
        deque_share_slice(k, t, p, d.len, 0, n);
        deque_share_slice(k, t, p, d.len, 0, b.end);
    } else {
        deque_range_layout(d, bounds, a, b);
        if bounds.start < front {
            deque_pointer_offsets(p, d.head.0, bounds.start);
            deque_share_slice(k, t, p + d.head.0, front, bounds.start, n);
        } else {
            deque_share_slice(k, t, p, back, a.start, n);
        }
        deque_share_slice(k, t, p, back, 0, b.end);
    }
}

pred deque_range_remainder<T>(k: lifetime_t, t: thread_id_t, p: *T, start: usize, front: usize, back: usize,
                              a: usize, n: usize, m: usize, from_front: bool) =
    if std::mem::size_of::<T>() == 0 {
        deque_run::<T>(k, t, p, front + back - n - m)()
    } else if from_front {
        deque_run::<T>(k, t, p + start, a - start)() &*&
        deque_run::<T>(k, t, p + (a + n), start + front - a - n)() &*&
        deque_run::<T>(k, t, p + m, back - m)()
    } else {
        deque_run::<T>(k, t, p + start, front)() &*&
        deque_run::<T>(k, t, p, a)() &*& deque_run::<T>(k, t, p + (a + n), back - a - n)() &*& m == 0
    };

lem deque_cut_selected<T>(k: lifetime_t, t: thread_id_t, p: *T, start: usize, front: usize, back: usize,
                         a: usize, n: usize, m: usize, from_front: bool)
    req deque_run::<T>(k, t, p + start, front)() &*& deque_run::<T>(k, t, p, back)() &*&
        pointer_within_limits(p) == true &*& 0 <= a &*& 0 <= start &*& 0 <= n &*& 0 <= m &*&
        if std::mem::size_of::<T>() == 0 { n + m <= front + back } else if from_front {
            start <= a &*& a + n <= start + front &*& m <= back
        } else { a + n <= back &*& m == 0 };
    ens deque_range_remainder(k, t, p, start, front, back, a, n, m, from_front) &*&
        deque_run::<T>(k, t, p + a, n)() &*& deque_run::<T>(k, t, p, m)();
{
    if std::mem::size_of::<T>() == 0 {
        assert p + start == p && p + front == p && p + n == p && p + m == p && p + a == p;
        deque_run_join(k, t, p, front + back, front);
        deque_run_split(k, t, p, front + back, n);
        deque_run_split(k, t, p, front + back - n, m);
    } else if from_front {
        deque_pointer_offsets(p, start, a - start);
        deque_pointer_offsets(p, a, n);
        deque_run_split(k, t, p + start, front, a - start);
        deque_run_split(k, t, p + a, front - (a - start), n);
        deque_run_split(k, t, p, back, m);
    } else {
        deque_pointer_offsets(p, a, n);
        deque_run_split(k, t, p, back, a);
        deque_run_split(k, t, p + a, back - a, n);
        close array_at_lft(k, p, 0, nil);
        close foreach(nil, own::<T>(t));
        close deque_run::<T>(k, t, p, 0)();
    }
    close deque_range_remainder(k, t, p, start, front, back, a, n, m, from_front);
}

lem deque_join_selected<T>(k: lifetime_t, t: thread_id_t, p: *T, start: usize, front: usize, back: usize,
                          a: usize, n: usize, m: usize, from_front: bool)
    req deque_range_remainder(k, t, p, start, front, back, a, n, m, from_front) &*&
        deque_run::<T>(k, t, p + a, n)() &*& deque_run::<T>(k, t, p, m)() &*&
        0 <= start &*& 0 <= a &*& 0 <= n &*& 0 <= front &*& 0 <= back &*&
        (std::mem::size_of::<T>() == 0 || !from_front || start <= a);
    ens deque_run::<T>(k, t, p + start, front)() &*& deque_run::<T>(k, t, p, back)();
{
    open deque_range_remainder(k, t, p, start, front, back, a, n, m, from_front);
    if std::mem::size_of::<T>() == 0 {
        assert p + start == p && p + front == p && p + n == p && p + m == p && p + a == p;
        deque_run_join(k, t, p, front + back - n, m);
        deque_run_join(k, t, p, front + back, n);
        deque_run_split(k, t, p, front + back, front);
    } else if from_front {
        deque_pointer_offsets(p, start, a - start);
        deque_pointer_offsets(p, a, n);
        deque_run_join(k, t, p, back, m);
        deque_run_join(k, t, p + a, front - (a - start), n);
        deque_run_join(k, t, p + start, front, a - start);
    } else {
        open deque_run::<T>(k, t, p, 0)();
        open array_at_lft(k, p, 0, ?empty);
        open foreach(empty, own::<T>(t));
        deque_pointer_offsets(p, a, n);
        deque_run_join(k, t, p + a, back - a, n);
        deque_run_join(k, t, p, back, a);
    }
}

pred_ctor deque_two_slots_frame<T>(k: lifetime_t, t: thread_id_t, p: *T, front_base: *T,
                                  front: usize, back: usize, low: usize, high: usize)() =
    if high < front {
        deque_run_except::<T>(k, t, front_base, high, low)() &*&
        deque_run_except::<T>(k, t, front_base + high, front - high, 0)() &*&
        deque_run::<T>(k, t, p, back)()
    } else if low < front {
        deque_run_except::<T>(k, t, front_base, front, low)() &*&
        deque_run_except::<T>(k, t, p, back, high - front)()
    } else {
        deque_run_except::<T>(k, t, p, high - front, low - front)() &*&
        deque_run_except::<T>(k, t, p + (high - front), front + back - high, 0)() &*&
        deque_run::<T>(k, t, front_base, front)()
    };

fix deque_run_slot<T>(p: *T, first: *T, front: usize, i: usize) -> *T {
    if i < front { first + i } else { p + (i - front) }
}

lem deque_two_slots_open<T>(k: lifetime_t, t: thread_id_t, p: *T, first: *T,
                           front: usize, back: usize, low: usize, high: usize)
    req deque_run::<T>(k, t, first, front)() &*& deque_run::<T>(k, t, p, back)() &*&
        0 <= low &*& low < high &*& high < front + back &*& 0 <= front &*& 0 <= back;
    ens deque_two_slots_frame::<T>(k, t, p, first, front, back, low, high)() &*&
        full_borrow_content_at_lft::<T>(k, t, deque_run_slot(p, first, front, low))() &*&
        full_borrow_content_at_lft::<T>(k, t, deque_run_slot(p, first, front, high))();
{
    if high < front {
        deque_run_split(k, t, first, front, high);
        deque_run_extract(k, t, first, high, low);
        deque_run_extract(k, t, first + high, front - high, 0);
    } else if low < front {
        deque_run_extract(k, t, first, front, low);
        deque_run_extract(k, t, p, back, high - front);
    } else {
        deque_run_split(k, t, p, back, high - front);
        deque_run_extract(k, t, p, high - front, low - front);
        deque_run_extract(k, t, p + (high - front), front + back - high, 0);
    }
    close deque_two_slots_frame::<T>(k, t, p, first, front, back, low, high)();
}

lem deque_two_slots_close<T>(k: lifetime_t, t: thread_id_t, p: *T, first: *T,
                            front: usize, back: usize, low: usize, high: usize)
    req deque_two_slots_frame::<T>(k, t, p, first, front, back, low, high)() &*&
        full_borrow_content_at_lft::<T>(k, t, deque_run_slot(p, first, front, low))() &*&
        full_borrow_content_at_lft::<T>(k, t, deque_run_slot(p, first, front, high))() &*&
        0 <= low &*& low < high &*& high < front + back &*& 0 <= front &*& 0 <= back;
    ens deque_run::<T>(k, t, first, front)() &*& deque_run::<T>(k, t, p, back)();
{
    open deque_two_slots_frame::<T>(k, t, p, first, front, back, low, high)();
    if high < front {
        deque_run_restore(k, t, first, high, low);
        deque_run_restore(k, t, first + high, front - high, 0);
        deque_run_join(k, t, first, front, high);
    } else if low < front {
        deque_run_restore(k, t, first, front, low);
        deque_run_restore(k, t, p, back, high - front);
    } else {
        deque_run_restore(k, t, p, high - front, low - front);
        deque_run_restore(k, t, p + (high - front), front + back - high, 0);
        deque_run_join(k, t, p, back, high - front);
    }
}

fix deque_base<T, A>(d: VecDeque<T, A>) -> *T { d.buf.inner.ptr.as_ptr() as *T }

fix deque_cap<T, A>(d: VecDeque<T, A>) -> usize {
    raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>())
}

pred deque_ref_header<T, A>(view: *VecDeque<T, A>, f: real) =
    [f]ref_padding_initialized(view) &*& [f]ref_initialized(&(*view).head) &*& [f]ref_initialized(&(*view).len);

lem deque_own_geometry<T, A>()
    req collections::vec_deque::VecDeque_own::<T, A>(?t, ?d);
    ens collections::vec_deque::VecDeque_own::<T, A>(t, d) &*&
        in_ring(d.head.0, deque_cap(d)) == true &*& d.head.0 <= usize::MAX &*&
        0 <= d.len &*& d.len <= deque_cap(d) &*& deque_cap(d) <= usize::MAX;
{
    open collections::vec_deque::VecDeque_own::<T, A>(t, d);
    open buf_mem(t, d.buf, ?id, ?p, ?cap, ?bytes);
    raw_vec::RawVec_inv::<T, A>();
    deque_raw_geometry::<T, A>();
    close buf_mem(t, d.buf, id, p, cap, bytes);
    close collections::vec_deque::VecDeque_own::<T, A>(t, d);
}

lem deque_close_empty<T, A>(d: VecDeque<T, A>)
    req raw_vec::RawVec(?t, d.buf, ?id, ?p, ?cap) &*&
        array_at_lft_(id.lft, p, cap, _) &*& d.head.0 == 0 &*& d.len == 0;
    ens collections::vec_deque::VecDeque_own::<T, A>(t, d) &*& cap == deque_cap(d);
{
    deque_raw_geometry::<T, A>();
    raw_vec::RawVec_inv2::<T, A>();
    array_at_lft__to_u8s_at_lft_(p, cap);
    assert array_at_lft_(id.lft, p as *u8, _, ?bytes);
    close buf_mem(t, d.buf, id, p, cap, bytes);
    close foreach(nil, own::<T>(t));
    close live_slots::<T>(t, cap, 0, 0, bytes, nil);
    close collections::vec_deque::VecDeque_own::<T, A>(t, d);
}

pred deque_shared_runs<T, A>(k: lifetime_t, t: thread_id_t, d: VecDeque<T, A>) =
    in_ring(d.head.0, deque_cap(d)) == true &*&
    (std::mem::size_of::<T>() == 0 || deque_cap(d) <= isize::MAX) &*&
    pointer_within_limits(deque_base(d)) == true &*&
    pointer_within_limits(deque_base(d) + deque_cap(d)) == true &*&
    [_]array_share(k, t, deque_base(d) + first_start(d.head.0, d.len), first_run(d.head.0, d.len, deque_cap(d))) &*&
    [_]array_share(k, t, deque_base(d), d.len - first_run(d.head.0, d.len, deque_cap(d)));

lem deque_share_runs<T, A>(k: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>)
    req [_]collections::vec_deque::VecDeque_share::<T, A>(k, t, l);
    ens exists(?d) &*& [_]frac_borrow(k, mk_points_to::<VecDeque<T, A>>(l, d)) &*&
        (std::mem::size_of::<T>() == 0 || deque_cap(d) <= isize::MAX) &*&
        pointer_within_limits(deque_base(d)) == true &*&
        pointer_within_limits(deque_base(d) + deque_cap(d)) == true &*&
        0 <= d.len &*& d.len <= deque_cap(d) &*& deque_cap(d) <= usize::MAX &*& in_ring(d.head.0, deque_cap(d)) == true &*&
        [_]array_share(k, t, deque_base(d) + first_start(d.head.0, d.len), first_run(d.head.0, d.len, deque_cap(d))) &*&
        [_]array_share(k, t, deque_base(d), d.len - first_run(d.head.0, d.len, deque_cap(d)));
{
    open collections::vec_deque::VecDeque_share::<T, A>(k, t, l);
    open exists(?d);
    open deque_shared_runs(k, t, d);
    close exists(d);
}

pred<T, A> <collections::vec_deque::VecDeque<T, A>>.share(k, t, l) =
    exists(?d) &*& [_]frac_borrow(k, mk_points_to::<VecDeque<T, A>>(l, d)) &*&
    0 <= d.head.0 &*& d.head.0 <= usize::MAX &*&
    0 <= d.len &*& d.len <= raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>()) &*& [_]deque_shared_runs(k, t, d);

lem collections::vec_deque::VecDeque_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*&
        [_]collections::vec_deque::VecDeque_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]collections::vec_deque::VecDeque_share::<T, A>(k1, t, l);
{
    open collections::vec_deque::VecDeque_share::<T, A>(k, t, l);
    open exists(?d);
    frac_borrow_mono(k, k1, mk_points_to::<VecDeque<T, A>>(l, d));
    open deque_shared_runs(k, t, d);
    let p = d.buf.inner.ptr.as_ptr() as *T;
    let front = first_run(d.head.0, d.len, raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>()));
    deque_array_share_mono(k, k1, t, p + first_start(d.head.0, d.len), front);
    deque_array_share_mono(k, k1, t, p, d.len - front);
    close deque_shared_runs(k1, t, d);
    leak deque_shared_runs(k1, t, d);
    close exists(d);
    close collections::vec_deque::VecDeque_share::<T, A>(k1, t, l);
    leak collections::vec_deque::VecDeque_share::<T, A>(k1, t, l);
}

// Both shared and exclusive Rust borrows of VecDeque<T, A> are bounded
// by A. Stock VeriFast omits this implied outlives bound.
lem deque_borrow_outlives_allocator<T, A>(k: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>)
    req full_borrow(k, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l));
    ens full_borrow(k, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l)) &*&
        lifetime_inclusion(k, lft_of_type::<A>()) == true;
{
    assume(lifetime_inclusion(k, lft_of_type::<A>()));
}

lem collections::vec_deque::VecDeque_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *VecDeque<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        [_]collections::vec_deque::VecDeque_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    deque_borrow_outlives_allocator(k, t, l);
    let klong = open_full_borrow_strong_m(k, collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l), q);
    open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l)();
    open_points_to(&(*l).head);
    open_points_to(&(*l).buf);
    close_points_to(l);
    assert *l |-> ?d;
    deque_open_runs::<T, A>();
    assert raw_vec::RawVec(t, d.buf, ?id, ?p, ?cap);
    let start = first_start(d.head.0, d.len);
    let front = first_run(d.head.0, d.len, cap);
    let back = d.len - front;
    raw_vec::RawVec_inv2::<T, A>();
    deque_raw_geometry::<T, A>();
    let header = mk_points_to::<VecDeque<T, A>>(l, d);
    let first = deque_run::<T>(id.lft, t, p + start, front);
    let second = deque_run::<T>(id.lft, t, p, back);
    let runs = sep(first, second);
    let parts = sep(header, runs);
    let whole = collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l);
    {
        pred Storage() = raw_vec::RawVec(t, d.buf, id, p, cap) &*& deque_spare(id.lft, p, start, front, back, cap);
        produce_lem_ptr_chunk full_borrow_convert_strong(Storage, parts, klong, whole)() {
            open Storage();
            open sep(header, runs)();
            open sep(first, second)();
            open mk_points_to::<VecDeque<T, A>>(l, d)();
            deque_close_runs(d, start, front, back);
            open_points_to(l);
            close_points_to(&(*l).head);
            close_points_to(&(*l).buf);
            close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, l)();
        } {
            close Storage();
            close mk_points_to::<VecDeque<T, A>>(l, d)();
            close sep(first, second)();
            close sep(header, runs)();
            close_full_borrow_strong_m(klong, whole, parts);
        }
    }
    full_borrow_mono(klong, k, parts);
    full_borrow_split_m(k, header, runs);
    full_borrow_split_m(k, first, second);
    full_borrow_into_frac_m(k, header);
    lifetime_inclusion_trans(k, lft_of_type::<A>(), id.lft);
    deque_run_share(k, id.lft, t, p + start, front);
    deque_run_share(k, id.lft, t, p, back);
    close deque_shared_runs(k, t, d);
    leak deque_shared_runs(k, t, d);
    close exists(d);
    close collections::vec_deque::VecDeque_share::<T, A>(k, t, l);
    leak collections::vec_deque::VecDeque_share::<T, A>(k, t, l);
}

lem deque_init_ref_snapshot<X>(p: *X, k: lifetime_t, l: *X, d: X)
    req atomic_mask(Nlft) &*& ref_init_perm(p, l) &*&
        [_]frac_borrow(k, mk_points_to::<X>(l, d)) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_]frac_borrow(k, mk_points_to::<X>(p, d)) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    let klong = open_frac_borrow_strong_m(k, mk_points_to::<X>(l, d), q);
    open [?f]mk_points_to::<X>(l, d)();
    init_ref_readonly(p, 1/2);
    close ref_initialized_::<X>(p)();
    close [f/2]mk_points_to::<X>(p, d)();
    close scaledp(f/2, mk_points_to::<X>(p, d))();
    close sep_(ref_initialized_::<X>(p), scaledp(f/2, mk_points_to::<X>(p, d)))();
    {
        pred Restore() = ref_readonly_end_token(p, l, f/2) &*& [f/2](*l |-> d);
        produce_lem_ptr_chunk frac_borrow_convert_strong(Restore, sep_(ref_initialized_::<X>(p), scaledp(f/2, mk_points_to::<X>(p, d))), klong, f, mk_points_to::<X>(l, d))() {
            open Restore();
            open sep_(ref_initialized_::<X>(p), scaledp(f/2, mk_points_to::<X>(p, d)))();
            open scaledp(f/2, mk_points_to::<X>(p, d))();
            open [f/2]mk_points_to::<X>(p, d)();
            open ref_initialized_::<X>(p)();
            end_ref_readonly(p);
            close [f]mk_points_to::<X>(l, d)();
        } {
            close Restore();
            close_frac_borrow_strong_m();
        }
    }
    full_borrow_mono(klong, k, sep_(ref_initialized_::<X>(p), scaledp(f/2, mk_points_to::<X>(p, d))));
    full_borrow_into_frac_m(k, sep_(ref_initialized_::<X>(p), scaledp(f/2, mk_points_to::<X>(p, d))));
    frac_borrow_split(k, ref_initialized_::<X>(p), scaledp(f/2, mk_points_to::<X>(p, d)));
    frac_borrow_implies_scaled(k, f/2, mk_points_to::<X>(p, d));
}

lem collections::vec_deque::init_ref_VecDeque<T, A>(p: *VecDeque<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?l) &*&
        [_]collections::vec_deque::VecDeque_share::<T, A>(?k, ?t, l) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_]collections::vec_deque::VecDeque_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_::<VecDeque<T, A>>(p));
{
    open collections::vec_deque::VecDeque_share::<T, A>(k, t, l);
    open exists(?d);
    deque_init_ref_snapshot(p, k, l, d);
    close exists(d);
    close collections::vec_deque::VecDeque_share::<T, A>(k, t, p);
    leak collections::vec_deque::VecDeque_share::<T, A>(k, t, p);
}

lem collections::vec_deque::VecDeque_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Sync(typeid(T)) == true &*&
        is_Sync(typeid(A)) == true &*& [_]collections::vec_deque::VecDeque_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]collections::vec_deque::VecDeque_share::<T, A>(k, t1, l);
{
    open collections::vec_deque::VecDeque_share::<T, A>(k, t0, l);
    open exists(?d);
    open deque_shared_runs(k, t0, d);
    let p = d.buf.inner.ptr.as_ptr() as *T;
    let front = first_run(d.head.0, d.len, raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>()));
    deque_array_sync(k, t0, t1, p + first_start(d.head.0, d.len), front);
    deque_array_sync(k, t0, t1, p, d.len - front);
    close deque_shared_runs(k, t1, d);
    leak deque_shared_runs(k, t1, d);
    close exists(d);
    close collections::vec_deque::VecDeque_share::<T, A>(k, t1, l);
    leak collections::vec_deque::VecDeque_share::<T, A>(k, t1, l);
}

@*/

// The stock byte-copy contracts require initialized destination bytes (and
// initialized source elements for copy_nonoverlapping). These contracts expose
// the primitives' untyped copy semantics for one allocation.
unsafe fn copy_raw__VeriFast_wrapper<T>(src: *const T, dst: *mut T, count: usize)
/*@
req exists::<*T>(?base) &*& exists::<pair<usize, usize>>(pair(?source, ?destination)) &*&
    array_at_lft_(?k, base as *u8, ?bytes_len, ?bytes) &*& [?q]lifetime_token(k) &*&
    base != 0 &*& base as usize % std::mem::align_of::<T>() == 0 &*&
    0 <= source &*& 0 <= destination &*&
    src == base + source &*& dst == base + destination &*&
    (source + count) * std::mem::size_of::<T>() <= bytes_len &*&
    (destination + count) * std::mem::size_of::<T>() <= bytes_len;
@*/
/*@
ens [q]lifetime_token(k) &*& array_at_lft_(k, base as *u8, bytes_len,
    copy_bytes(bytes, source * std::mem::size_of::<T>(), destination * std::mem::size_of::<T>(), count * std::mem::size_of::<T>()));
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::copy(src, dst, count) }
}

unsafe fn copy_nonoverlapping_raw__VeriFast_wrapper<T>(src: *const T, dst: *mut T, count: usize)
/*@
req exists(?separated) &*& if separated {
    exists::<pair<pair<*T, usize>, pair<*T, usize>>>(pair(pair(?source_base, ?source_offset), pair(?destination_base, ?destination_offset))) &*&
    source_base as usize != 0 &*& destination_base as usize != 0 &*&
    source_base as usize % std::mem::align_of::<T>() == 0 &*& destination_base as usize % std::mem::align_of::<T>() == 0 &*&
    0 <= source_offset &*& 0 <= destination_offset &*&
    src == source_base + source_offset &*& dst == destination_base + destination_offset &*&
    [?f]array_(source_base as *u8 + source_offset * std::mem::size_of::<T>(), ?source_size, ?source_bytes) &*&
    source_size == count * std::mem::size_of::<T>() &*&
    array_at_lft_(?kd, dst as *u8, count * std::mem::size_of::<T>(), _) &*&
    [?qd]lifetime_token(kd) &*&
    ens [qd]lifetime_token(kd) &*&
        [f]array_(source_base as *u8 + source_offset * std::mem::size_of::<T>(), source_size, source_bytes) &*&
        array_at_lft_(kd, dst as *u8, count * std::mem::size_of::<T>(), source_bytes)
} else {
    exists::<*T>(?base) &*& exists::<pair<usize, usize>>(pair(?source, ?destination)) &*&
    array_at_lft_(?k, base as *u8, ?bytes_len, ?bytes) &*& [?q]lifetime_token(k) &*&
    base != 0 &*& base as usize % std::mem::align_of::<T>() == 0 &*&
    0 <= source &*& 0 <= destination &*&
    src == base + source &*& dst == base + destination &*&
    (source + count) * std::mem::size_of::<T>() <= bytes_len &*&
    (destination + count) * std::mem::size_of::<T>() <= bytes_len &*&
    (std::mem::size_of::<T>() == 0 || source + count <= destination || destination + count <= source) &*&
    ens [q]lifetime_token(k) &*& array_at_lft_(k, base as *u8, bytes_len,
        copy_bytes(bytes, source * std::mem::size_of::<T>(), destination * std::mem::size_of::<T>(), count * std::mem::size_of::<T>()))
};
@*/
//@ ens true;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::copy_nonoverlapping(src, dst, count) }
}

unsafe fn split_slice__VeriFast_wrapper<T>(src: &[T], mid: usize) -> (&[T], &[T])
//@ req mid <= src.len();
/*@
ens result.0.len() == mid &*& result.1.len() == src.len() - mid &*&
    result.1.len() * std::mem::size_of::<T>() == src.len() * std::mem::size_of::<T>() - mid * std::mem::size_of::<T>() &*&
    strip_pointer_metadata(result.0 as pointer) == strip_pointer_metadata(src as pointer) &*&
    strip_pointer_metadata(result.1 as pointer) == ptr_add_(strip_pointer_metadata(src as pointer), mid, typeid(T));
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    src.split_at(mid)
}

unsafe fn slice_rotate_left__VeriFast_wrapper<T>(s: &mut [T], mid: usize)
/*@
req mid <= s.len() &*&
    array_at_lft(?k, strip_pointer_metadata(s as pointer) as *T, s.len(), ?values) &*&
    foreach(values, own::<T>(currentThread));
@*/
/*@
ens array_at_lft(k, strip_pointer_metadata(s as pointer) as *T, s.len(), append(drop(mid, values), take(mid, values))) &*&
    foreach(append(drop(mid, values), take(mid, values)), own::<T>(currentThread));
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    s.rotate_left(mid)
}

unsafe fn slice_rotate_right__VeriFast_wrapper<T>(s: &mut [T], k: usize)
/*@
req k <= s.len() &*&
    array_at_lft(?storage, strip_pointer_metadata(s as pointer) as *T, s.len(), ?values) &*&
    foreach(values, own::<T>(currentThread));
@*/
/*@
ens array_at_lft(storage, strip_pointer_metadata(s as pointer) as *T, s.len(), append(drop(s.len() - k, values), take(s.len() - k, values))) &*&
    foreach(append(drop(s.len() - k, values), take(s.len() - k, values)), own::<T>(currentThread));
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    s.rotate_right(k)
}

unsafe fn slice_iter__VeriFast_wrapper<'a, T>(s: &'a [T]) -> slice::Iter<'a, T>
//@ req [_]array_share('a, currentThread, strip_pointer_metadata(s as pointer) as *T, s.len());
//@ ens <std::slice::Iter<'a, T>>.own(currentThread, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    s.iter()
}

unsafe fn slice_iter_mut__VeriFast_wrapper<'a, T>(s: &'a mut [T]) -> slice::IterMut<'a, T>
//@ req full_borrow('a, <[T]>.full_borrow_content(currentThread, s));
//@ ens <std::slice::IterMut<'a, T>>.own(currentThread, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    s.iter_mut()
}


unsafe fn allocator_ref__VeriFast_wrapper<'a, T, A: Allocator>(buf: &'a RawVec<T, A>) -> &'a A
/*@
    req [?q]lifetime_token('a) &*& [_]raw_vec::RawVec_share_::<T, A>('a, currentThread, buf, ?id, ?p, ?cap) &*&
        [_]frac_borrow('a, ref_initialized_(buf));
@*/
//@ ens [q]lifetime_token('a) &*& [_]std::alloc::Allocator_share('a, currentThread, result, id) &*& [_]frac_borrow('a, ref_initialized_(result));
//@ on_unwind_ens false;
{
    //@ close exists(false);
    let result = buf.allocator();
    result
}

unsafe fn deque_allocator__VeriFast_wrapper<'a, T, A: Allocator>(deque: &'a VecDeque<T, A>) -> &'a A
/*@
req [?q]lifetime_token('a) &*& [_]raw_vec::RawVec_share_::<T, A>('a, currentThread, &(*deque).buf, ?id, ?p, ?cap);
@*/
//@ ens [q]lifetime_token('a) &*& [_]std::alloc::Allocator_share('a, currentThread, result, id) &*& [_]frac_borrow('a, ref_initialized_(result));
//@ on_unwind_ens false;
//@ assume_correct
{
    deque.allocator()
}

unsafe fn clone_allocator__VeriFast_wrapper<'a, A: Allocator + Clone>(alloc: &'a A) -> A
//@ req thread_token(currentThread) &*& [_]std::alloc::Allocator_share('a, currentThread, alloc, ?id);
//@ ens thread_token(currentThread) &*& <A>.own(currentThread, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    alloc.clone()
}

unsafe fn split_copy__VeriFast_wrapper<T>(src: *const T, dst: *mut T, count: usize)
/*@
req array_at_lft(?source, src, count, ?values) &*& array_at_lft_(?destination, dst, count, _) &*&
    [?qs]lifetime_token(source) &*& [?qd]lifetime_token(destination) &*& src as usize != 0 &*& dst as usize != 0;
@*/
/*@
ens array_at_lft(source, src, count, values) &*& array_at_lft(destination, dst, count, values) &*&
    [qs]lifetime_token(source) &*& [qd]lifetime_token(destination);
@*/
//@ on_unwind_ens false;
{
    //@ array_at_lft_to_array_at_lft_(src);
    //@ array_at_lft__to_u8s_at_lft_(src, count);
    //@ array_at_lft__to_u8s_at_lft_(dst, count);
    //@ open_array_at_lft_(src as *u8, qs);
    //@ deque_pointer_zero(src);
    //@ deque_pointer_zero(dst);
    //@ close exists(pair(pair(src, 0 as usize), pair(dst, 0 as usize)));
    //@ close exists(true);
    unsafe { copy_nonoverlapping_raw__VeriFast_wrapper(src, dst, count) }
    //@ close_array_at_lft_(src as *u8);
    //@ u8s_at_lft__to_array_at_lft_(src, count);
    //@ u8s_at_lft__to_array_at_lft_(dst, count);
    //@ deque_initialize_run(source, src, count, values);
    //@ deque_initialize_run(destination, dst, count, values);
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

unsafe fn slice_range__VeriFast_wrapper<R: RangeBounds<usize>>(range: R, len: usize) -> Range<usize>
//@ req <R>.own(currentThread, range);
/*@
ens 0 <= result.start &*& result.start <= result.end &*& result.end <= len &*& (if typeid(R) == typeid(std::ops::RangeFull) { result.start == 0 && result.end == len } else { true }) &*&
    (if typeid(R) == typeid(std::ops::Range<usize>) {
        if 0 <= std::ops::deque_normalized_range(range).start && std::ops::deque_normalized_range(range).start <= std::ops::deque_normalized_range(range).end && std::ops::deque_normalized_range(range).end <= len {
            result == std::ops::deque_normalized_range(range)
        } else { true }
    } else { true });
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    slice::range(range, ..len)
}

// Stock VeriFast specifies checked_add but has no Option::expect contract.
fn expect_capacity__VeriFast_wrapper(capacity: Option<usize>) -> usize
//@ req true;
//@ ens capacity == std::option::Option::Some(result);
//@ on_unwind_ens capacity == std::option::Option::None;
/*@ safety_proof {
    open <std::option::Option<usize>>.own(_t, capacity);
    match capacity {
        Option::None => {}
        Option::Some(n) => { open usize_own(_t, n); }
    }
    call();
} @*/
//@ assume_correct
{
    capacity.expect("capacity overflow")
}

// The callback may update its captures and the element through their exclusive accesses.
unsafe fn apply_filter__VeriFast_wrapper<'a, T, F: FnMut(&mut T) -> bool>(callback: &'a mut F, elem: &'a mut T) -> bool
/*@
req thread_token(currentThread) &*& *callback |-> ?before &*& <F>.own(currentThread, before) &*&
    full_borrow('a, <T>.full_borrow_content(currentThread, elem));
@*/
/*@
ens thread_token(currentThread) &*& *callback |-> ?after &*& <F>.own(currentThread, after) &*&
    full_borrow('a, <T>.full_borrow_content(currentThread, elem));
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    <F as FnMut<(&mut T,)>>::call_mut(callback, (elem,))
}

unsafe fn slice_suffix__VeriFast_wrapper<T>(slice: &mut [T], start: usize) -> *mut [T]
//@ req 0 <= start &*& start <= slice.len() &*& exists(?k) &*& deque_run::<T>(k, currentThread, slice as *T, slice.len())();
/*@
ens deque_run::<T>(k, currentThread, slice as *T, slice.len())() &*& result.len() == slice.len() - start &*& result as *T == (slice as *T) + start &*&
    strip_pointer_metadata(result as pointer) as *T == result as *T;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { slice.get_unchecked_mut(start..) as *mut [T] }
}

/// Runs the destructor for all items in the slice when it gets dropped (normally or
/// during unwinding).
struct Dropper<'a, T>(&'a mut [T]);

/*@
fix dropper_thread<T>(t: thread_id_t) -> thread_id_t {
    if is_Send(typeid(T)) { default_tid } else { t }
}

pred<'a, T> <collections::vec_deque::Dropper<'a, T>>.own(t, guard) =
    exists::<*[T]>(?slice) &*&
    strip_pointer_metadata(slice as pointer) == strip_pointer_metadata(guard.0 as pointer) &*&
    full_borrow('a, <[T]>.full_borrow_content(dropper_thread::<T>(t), slice));

lem collections::vec_deque::Dropper_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*& <collections::vec_deque::Dropper<'a0, T>>.own(?t, ?guard) &*& lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*& <collections::vec_deque::Dropper<'a1, T>>.own(t, collections::vec_deque::Dropper::<'a1, T> { 0: guard.0 as *_ });
{
    open <collections::vec_deque::Dropper<'a0, T>>.own(t, guard);
    open exists::<*[T]>(?slice);
    full_borrow_mono('a0, 'a1, <[T]>.full_borrow_content(dropper_thread::<T>(t), slice));
    close exists::<*[T]>(slice);
    close <collections::vec_deque::Dropper<'a1, T>>.own(t, collections::vec_deque::Dropper::<'a1, T> { 0: guard.0 as *_ });
}

lem collections::vec_deque::Dropper_send<'a, T>(to: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(collections::vec_deque::Dropper<'a, T>)) == true &*& <collections::vec_deque::Dropper<'a, T>>.own(?from, ?guard);
    ens type_interp::<T>() &*& <collections::vec_deque::Dropper<'a, T>>.own(to, guard);
{
    open <collections::vec_deque::Dropper<'a, T>>.own(from, guard);
    assume(is_Send(typeid(T)));
    close <collections::vec_deque::Dropper<'a, T>>.own(to, guard);
}
@*/

impl<T> Drop for Dropper<'_, T> {
    fn drop(&mut self) {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            dropper_drop_body__VeriFast_wrapper(self);
        }
    }
}

unsafe fn dropper_drop_body__VeriFast_wrapper<T>(dropper: &mut Dropper<'_, T>)
//@ req thread_token(currentThread) &*& *dropper |-> ?d &*& *d.0 |-> ?values &*& <[T]>.own(currentThread, values);
//@ ens thread_token(currentThread) &*& *dropper |-> d &*& *d.0 |-> _;
//@ on_unwind_ens false;
{
    //@ open_points_to(dropper);
    unsafe { ptr::drop_in_place(dropper.0) };
    //@ close_points_to(dropper);
}

unsafe fn drop_with_back_guard__VeriFast_wrapper<'a, T>(front: *mut [T], back: &'a mut [T])
/*@
req thread_token(currentThread) &*& *front |-> ?values &*& <[T]>.own(currentThread, values) &*&
    full_borrow('a, <[T]>.full_borrow_content(dropper_thread::<T>(currentThread), back));
@*/
//@ ens thread_token(currentThread) &*& *front |-> _;
//@ on_unwind_ens false;
{
    let _back_dropper = Dropper(back);
    //@ close exists::<*[T]>(back);
    //@ close <Dropper<'a, T>>.own(currentThread, _back_dropper);
    unsafe { ptr::drop_in_place(front) };
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<#[may_dangle] T, A: Allocator> Drop for VecDeque<T, A> {
    fn drop(&mut self) {
        let (front, back) = self.as_mut_slices();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let _back_dropper = Dropper(back);
            // use drop for [T]
            ptr::drop_in_place(front);
        }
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
    //@ req [?f](*self |-> ?d);
    //@ ens [f](*self |-> d) &*& result == d.buf.inner.ptr.as_ptr() as *T;
    //@ on_unwind_ens false;
    /*@ safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        open exists(?d);
        assert [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_points_to::<VecDeque<T, A>>(self, d), q);
        open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        call();
        close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
    } @*/
    {
        //@ let child = precreate_ref(&(*self).buf);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf, f);
        //@ init_ref_readonly(child, 1/2);
        //@ close exists(true);
        let result = self.buf.ptr();
        //@ end_ref_readonly(child);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self, f);
        result
    }

    #[cfg(kani)]
    #[inline]
    fn writable_slots(&self, start: usize, count: usize) -> *mut [mem::MaybeUninit<T>] {
        ptr::slice_from_raw_parts_mut(
            self.ptr().wrapping_add(start).cast::<mem::MaybeUninit<T>>(),
            if T::IS_ZST { 0 } else { count },
        )
    }

    /// Appends an element to the buffer.
    ///
    /// # Safety
    ///
    /// May only be called if `deque.len() < deque.capacity()`
    #[inline]
    #[safety::requires({
        let cap = self.capacity();
        let head = self.head.as_index();
        (head < cap || (cap == 0 && head == 0))
            && self.len < cap
            && core::ub_checks::can_write(
                self.ptr().wrapping_add(self.to_wrapped_index(self.len).as_index()),
            )
    })]
    #[safety::ensures(|_| self.len == old(self.len) + 1
        && self.head.as_index() == old(self.head.as_index())
        && self.capacity() == old(self.capacity())
        && self.ptr() == old(self.ptr()))]
    #[cfg_attr(kani, kani::modifies(
        &mut self.len,
        self.writable_slots(self.to_wrapped_index(self.len).as_index(), 1),
    ))]
    unsafe fn push_unchecked(&mut self, element: T)
    /*@
    req *self |-> ?d &*& raw_vec::RawVec(currentThread, d.buf, ?id, ?p, ?cap) &*&
        in_ring(d.head.0, cap) == true &*& 0 <= d.len &*& d.len < cap &*&
        partial_ring(currentThread, id.lft, p + back_slot(d.head.0, d.len, cap), d.len, ?values, _) &*&
        [?q]lifetime_token(id.lft) &*& <T>.own(currentThread, element);
    @*/
    /*@
    ens *self |-> ?after &*& after.head == d.head &*& after.len == d.len + 1 &*& after.buf == d.buf &*&
        raw_vec::RawVec(currentThread, d.buf, id, p, cap) &*& [q]lifetime_token(id.lft) &*&
        points_to_at_lft(id.lft, p + back_slot(d.head.0, d.len, cap), element) &*&
        foreach(append(values, [element]), own::<T>(currentThread));
    @*/
    //@ on_unwind_ens false;
    {
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ let slot = p + back_slot(d.head.0, d.len, cap);
        //@ open partial_ring(currentThread, id.lft, slot, d.len, values, _);
        // SAFETY: Because of the precondition, it's guaranteed that there is space
        // in the logical array after the last element.
        //@ close exists(false);
        let written = unsafe {
            self.buffer_write(
                {
                    //@ let view = precreate_ref(self);
                    //@ init_ref_readonly(view, 1/2);
                    let index = self.to_wrapped_index({
                        //@ open_points_to(self);
                        let len = self.len;
                        //@ close_points_to(self, 1/2);
                        len
                    });
                    //@ end_ref_readonly(view);
                    index
                },
                element,
            )
        };
        //@ assert written == slot;
        //@ close_points_to_at_lft(written);
        //@ close own::<T>(currentThread)(element);
        //@ close foreach([], own::<T>(currentThread));
        //@ close foreach([element], own::<T>(currentThread));
        //@ foreach_append(values, [element]);
        // This can't overflow because `deque.len() < deque.capacity() <= usize::MAX`.
        //@ open_points_to(self);
        self.len += 1;
        //@ close_points_to(self);
    }

    /// Prepends an element to the buffer.
    ///
    /// # Safety
    ///
    /// May only be called if `deque.len() < deque.capacity()`
    #[inline]
    unsafe fn push_front_unchecked(&mut self, element: T)
    /*@
    req *self |-> ?d &*& raw_vec::RawVec(currentThread, d.buf, ?id, ?p, ?cap) &*&
        in_ring(d.head.0, cap) == true &*& 0 <= d.len &*& d.len < cap &*&
        partial_ring(currentThread, id.lft, p + front_slot(d.head.0, cap), d.len, ?values, _) &*&
        [?q]lifetime_token(id.lft) &*& <T>.own(currentThread, element);
    @*/
    /*@
    ens *self |-> ?after &*& after.head.0 == front_slot(d.head.0, cap) &*& after.len == d.len + 1 &*& after.buf == d.buf &*&
        raw_vec::RawVec(currentThread, d.buf, id, p, cap) &*& [q]lifetime_token(id.lft) &*&
        points_to_at_lft(id.lft, p + after.head.0, element) &*&
        foreach(cons(element, values), own::<T>(currentThread));
    @*/
    //@ on_unwind_ens false;
    {
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ let slot = p + front_slot(d.head.0, cap);
        //@ open partial_ring(currentThread, id.lft, slot, d.len, values, _);
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let head = self.wrap_sub(
            {
                //@ open_points_to(self);
                let head = self.head;
                //@ close_points_to(self, 1/2);
                head
            },
            1,
        );
        //@ end_ref_readonly(view);
        //@ open_points_to(self);
        self.head = head;
        //@ close_points_to(self);
        // SAFETY: Because of the precondition, it's guaranteed that there is space
        // in the logical array before the first element (where self.head is now).
        //@ close exists(false);
        let written = unsafe {
            self.buffer_write(
                {
                    //@ open_points_to(self);
                    let head = self.head;
                    //@ close_points_to(self);
                    head
                },
                element,
            )
        };
        //@ assert written == slot;
        //@ close_points_to_at_lft(written);
        //@ close own::<T>(currentThread)(element);
        //@ close foreach(cons(element, values), own::<T>(currentThread));
        // This can't overflow because `deque.len() < deque.capacity() <= usize::MAX`.
        //@ open_points_to(self);
        self.len += 1;
        //@ close_points_to(self);
    }

    /// Moves an element out of the buffer
    #[inline]
    #[safety::requires(off.as_index() < self.capacity()
        && core::ub_checks::can_dereference(self.ptr().wrapping_add(off.as_index())))]
    #[safety::ensures(|_| self.len == old(self.len)
        && self.head.as_index() == old(self.head.as_index())
        && self.capacity() == old(self.capacity())
        && self.ptr() == old(self.ptr()))]
    unsafe fn buffer_read(&mut self, off: WrappedIndex) -> T
    /*@
    req *self |-> ?d &*& 0 <= off.0 &*& off.0 < deque_cap(d) &*& off.0 <= usize::MAX &*&
        [?q]lifetime_token(?storage) &*& points_to_at_lft(storage, deque_base(d) + off.0, ?value) &*& <T>.own(currentThread, value);
    @*/
    /*@
    ens *self |-> d &*& [q]lifetime_token(storage) &*& points_to_at_lft(storage, deque_base(d) + off.0, value) &*& result == value &*& <T>.own(currentThread, result);
    @*/
    //@ on_unwind_ens false;
    {
        //@ let p = deque_base(d);
        //@ open_points_to_at_lft(p + off.0, q);
        //@ points_to_limits(p + off.0);
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let base = self.ptr();
        //@ end_ref_readonly(view);
        // SAFETY: Upheld by caller.
        let loaded = unsafe { ptr::read(base.add(off.as_index())) };
        //@ close_points_to_at_lft(p + off.0);
        loaded
    }

    /// Writes an element into the buffer, moving it and returning a pointer to it.
    // The insertion path completes the deque's borrow at this write. The other
    // callers receive the initialized slot and close their own storage frame.
    /// # Safety
    ///
    /// May only be called if `off < self.capacity()`.
    #[inline]
    #[safety::requires(off.as_index() < self.capacity()
        && core::ub_checks::can_write(self.ptr().wrapping_add(off.as_index())))]
    #[safety::ensures(|result| core::ptr::eq(
        &**result as *const T,
        old(self.ptr().wrapping_add(off.as_index())) as *const T,
    ))]
    #[cfg_attr(kani, kani::modifies(self.writable_slots(off.as_index(), 1)))]
    unsafe fn buffer_write(&mut self, off: WrappedIndex, value: T) -> &mut T
    /*@
    req *self |-> ?d &*& raw_vec::RawVec(currentThread, d.buf, ?id, ?p, ?cap) &*&
        0 <= off.0 &*& off.0 < cap &*& off.0 <= usize::MAX &*&
        [?q]lifetime_token(id.lft) &*& points_to_at_lft_(id.lft, p + off.0, ?old) &*& <T>.own(currentThread, value) &*&
        exists(?inserting) &*& if inserting {
            buffer_write_insert(currentThread, self, d, id, p, cap, p + off.0, ?gap, ?index, old, q,
                ?borrow, ?borrow_q, ?caller_lft, ?caller_q) &*&
            ens result == p + off.0 &*& [caller_q]lifetime_token(caller_lft) &*&
                [borrow_q]lifetime_token(borrow) &*& full_borrow(borrow, <T>.full_borrow_content(currentThread, result))
        } else {
            ens *self |-> d &*& raw_vec::RawVec(currentThread, d.buf, id, p, cap) &*&
                *result |-> value &*& <T>.own(currentThread, value) &*&
                result == p + off.0 &*& close_points_to_at_lft_token(1, id.lft, p + off.0, q)
        };
    @*/
    //@ ens true;
    //@ on_unwind_ens false;
    {
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ open_points_to_at_lft_(p + off.0, q);
        //@ points_to__limits(p + off.0);
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        // SAFETY: Upheld by caller.
        unsafe {
            let base = self.ptr();
            //@ end_ref_readonly(view);
            let ptr = base.add(off.as_index());
            ptr::write(ptr, value);
            /*@
            if inserting {
                open buffer_write_insert(currentThread, self, d, id, p, cap, p + off.0, ?gap, ?index, old, q,
                    ?borrow, ?borrow_q, ?caller_lft, ?caller_q);
                assert array_at_lft_(id.lft, p, gap, ?prefix);
                assert array_at_lft_(id.lft, p + (gap + 1), cap - gap - 1, ?suffix);
                assert foreach(?values, own::<T>(currentThread));
                let slot = p + gap;
                let t = currentThread;
                let deque = <VecDeque<T, A>>.full_borrow_content(t, self);
                close_points_to_at_lft(ptr);
                lifetime_token_trade_back(q, id.lft);
                close full_borrow_content_at_lft::<T>(id.lft, t, slot)();
                let element = full_borrow_content_at_lft::<T>(id.lft, t, slot);
                {
                    pred Rest() =
                        *self |-> d &*& raw_vec::RawVec(t, d.buf, id, p, cap) &*&
                        array_at_lft_(id.lft, p, gap, prefix) &*&
                        array_at_lft_(id.lft, p + (gap + 1), cap - gap - 1, suffix) &*&
                        foreach(values, own::<T>(t));
                    close Rest();
                    produce_lem_ptr_chunk restore_full_borrow_(Rest, element, deque)() {
                        open Rest();
                        deque_restore_index_insert::<T, A>(d, index, gap, old);
                        open_points_to(self);
                        close_points_to(&(*self).head);
                        close_points_to(&(*self).buf);
                        close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
                    } {
                        close_full_borrow_strong_();
                    }
                }
                full_borrow_at_lft_to_full_borrow(borrow, id.lft, t, slot);
            }
            @*/
            &mut *ptr
        }
    }

    /// Returns a slice pointer into the buffer.
    /// `range` must lie inside `0..self.capacity()`.
    #[inline]
    #[safety::requires(range.start <= range.end
        && range.end <= self.capacity()
        && core::ub_checks::can_dereference(ptr::slice_from_raw_parts(
            self.ptr().wrapping_add(range.start).cast::<mem::MaybeUninit<T>>(),
            range.end - range.start,
        )))]
    #[safety::ensures(|result| result.cast::<T>() == old(self.ptr().wrapping_add(range.start))
        && result.len() == old(range.end - range.start))]
    unsafe fn buffer_range(&self, range: Range<usize>) -> *mut [T]
    /*@
    req [?f](*self |-> ?d) &*&
        pointer_within_limits(deque_base(d)) == true &*&
        pointer_within_limits(deque_base(d) + deque_cap(d)) == true &*&
        0 <= range.start &*& range.start <= range.end &*& range.end <= deque_cap(d) &*& deque_cap(d) <= usize::MAX;
    @*/
    /*@
    ens [f](*self |-> d) &*&
        result as *T == deque_base(d) + range.start &*&
        strip_pointer_metadata(result as pointer) as *T == deque_base(d) + range.start &*&
        result.len() == range.end - range.start;
    @*/
    //@ on_unwind_ens false;
    {
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ mul_mono_l(0, range.start, std::mem::size_of::<T>());
        //@ mul_mono_l(range.start, deque_cap(d), std::mem::size_of::<T>());
        // SAFETY: Upheld by caller.
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let base = unsafe { &*(self as *const Self) }.ptr();
        //@ end_ref_readonly(view);
        //@ std::ptr::NonNull_as_ptr_new(base);
        //@ std::ptr::NonNull_Sized_as_ptr(std::ptr::NonNull::new(base));
        unsafe { base.add(range.start).cast_slice(range.end - range.start) }
    }

    /// Returns `true` if the buffer is at full capacity.
    #[inline]
    fn is_full(&self) -> bool
    //@ req [?f](*self |-> ?d);
    //@ ens [f](*self |-> d) &*& result == (d.len == raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>()));
    //@ on_unwind_ens false;
    /*@ safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        open exists(?d);
        assert [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_points_to::<VecDeque<T, A>>(self, d), q);
        open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        call();
        close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
    } @*/
    {
        let len = self.len;
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let capacity = unsafe { &*(self as *const Self) }.capacity();
        //@ end_ref_readonly(view);
        len == capacity
    }

    /// Returns the index in the underlying buffer for a given logical element
    /// index + addend.
    #[inline]
    fn wrap_add(&self, idx: WrappedIndex, addend: usize) -> WrappedIndex
    //@ req [?f](*self |-> ?d) &*& 0 <= idx.0 &*& idx.0 <= usize::MAX;
    //@ ens [f](*self |-> d) &*& result.0 == wrap_once(deque_wrapping_add(idx.0, addend), raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>())) &*& 0 <= result.0 &*& result.0 <= usize::MAX;
    //@ on_unwind_ens false;
    /*@ safety_proof {
        open collections::vec_deque::index::WrappedIndex_own(_t, idx);
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        open exists(?d);
        assert [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_points_to::<VecDeque<T, A>>(self, d), q);
        open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        let r = call();
        close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
        close collections::vec_deque::index::WrappedIndex_own(_t, r);
    } @*/
    {
        let logical = idx.as_index().wrapping_add(addend);
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let capacity = unsafe { &*(self as *const Self) }.capacity();
        //@ end_ref_readonly(view);
        wrap_index(logical, capacity)
    }

    #[inline]
    fn to_wrapped_index(&self, idx: usize) -> WrappedIndex
    //@ req [?f](*self |-> ?d) &*& 0 <= d.head.0 &*& d.head.0 <= usize::MAX;
    //@ ens [f](*self |-> d) &*& result.0 == wrap_once(deque_wrapping_add(d.head.0, idx), raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>())) &*& 0 <= result.0 &*& result.0 <= usize::MAX;
    //@ on_unwind_ens false;
    /*@ safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        open exists(?d);
        assert [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_points_to::<VecDeque<T, A>>(self, d), q);
        open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        let r = call();
        close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
        close collections::vec_deque::index::WrappedIndex_own(_t, r);
    } @*/
    {
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let result = unsafe { &*(self as *const Self) }.wrap_add(
            {
                //@ open_points_to(self);
                let head = self.head;
                //@ close_points_to(self, f/2);
                head
            },
            idx,
        );
        //@ end_ref_readonly(view);
        result
    }

    /// Returns the index in the underlying buffer for a given logical element
    /// index - subtrahend.
    #[inline]
    fn wrap_sub(&self, idx: WrappedIndex, subtrahend: usize) -> WrappedIndex
    //@ req [?f](*self |-> ?d) &*& 0 <= idx.0 &*& idx.0 <= usize::MAX;
    /*@
    ens [f](*self |-> d) &*&
        result.0 == wrap_once(deque_wrapping_add(std::num::wrapping_sub_usize(idx.0, subtrahend), raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>())), raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>())) &*&
        0 <= result.0 &*& result.0 <= usize::MAX;
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof {
        open collections::vec_deque::index::WrappedIndex_own(_t, idx);
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        open exists(?d);
        assert [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_points_to::<VecDeque<T, A>>(self, d), q);
        open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        let r = call();
        close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
        close collections::vec_deque::index::WrappedIndex_own(_t, r);
    } @*/
    {
        let difference = idx.as_index().wrapping_sub(subtrahend);
        //@ let first_view = precreate_ref(self);
        //@ init_ref_readonly(first_view, 1/2);
        let addend = unsafe { &*(self as *const Self) }.capacity();
        //@ end_ref_readonly(first_view);
        let logical = difference.wrapping_add(addend);
        //@ let second_view = precreate_ref(self);
        //@ init_ref_readonly(second_view, 1/2);
        let capacity = unsafe { &*(self as *const Self) }.capacity();
        //@ end_ref_readonly(second_view);
        wrap_index(logical, capacity)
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
    #[safety::requires({
        let cap = self.capacity();
        let (s, d) = (src.as_index(), dst.as_index());
        (s < cap || (cap == 0 && s == 0))
            && (d < cap || (cap == 0 && d == 0))
            && len <= cap - s
            && len <= cap - d
            && core::ub_checks::can_dereference(ptr::slice_from_raw_parts(
                self.ptr().wrapping_add(s).cast::<mem::MaybeUninit<T>>(), len,
            ))
            && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(
                self.ptr().wrapping_add(d).cast::<mem::MaybeUninit<T>>(), len,
            ))
    })]
    #[safety::ensures(|_| self.len == old(self.len)
        && self.head.as_index() == old(self.head.as_index())
        && self.capacity() == old(self.capacity())
        && self.ptr() == old(self.ptr()))]
    #[cfg_attr(kani, kani::modifies(self.writable_slots(dst.as_index(), len)))]
    unsafe fn copy(&mut self, src: WrappedIndex, dst: WrappedIndex, len: usize)
    /*@
    req *self |-> ?d &*& buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes) &*&
        0 <= src.0 &*& src.0 + len <= cap &*& 0 <= dst.0 &*& dst.0 + len <= cap &*&
        [?q]lifetime_token(id.lft);
    @*/
    /*@
    ens *self |-> d &*& [q]lifetime_token(id.lft) &*& buf_mem(currentThread, d.buf, id, p, cap,
        copy_bytes(bytes, src.0 * std::mem::size_of::<T>(), dst.0 * std::mem::size_of::<T>(), len * std::mem::size_of::<T>()));
    @*/
    //@ on_unwind_ens false;
    {
        debug_assert!(
            dst + len <= self.capacity(),
            "cpy dst={} src={} len={} cap={}",
            dst,
            src,
            len,
            self.capacity()
        );
        debug_assert!(
            src + len <= self.capacity(),
            "cpy dst={} src={} len={} cap={}",
            dst,
            src,
            len,
            self.capacity()
        );
        //@ open buf_mem(currentThread, d.buf, id, p, cap, bytes);
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ deque_byte_offset::<T>(p, cap, src.0, len);
        //@ deque_byte_offset::<T>(p, cap, dst.0, len);
        //@ let src_view = precreate_ref(self);
        //@ init_ref_readonly(src_view, 1/2);
        let src_ptr = self.ptr();
        //@ end_ref_readonly(src_view);
        let src_ptr: *const T = unsafe { src_ptr.add(src.as_index()) };
        //@ let dst_view = precreate_ref(self);
        //@ init_ref_readonly(dst_view, 1/2);
        let dst_ptr = self.ptr();
        //@ end_ref_readonly(dst_view);
        let dst_ptr = unsafe { dst_ptr.add(dst.as_index()) };
        //@ close exists(p);
        //@ close exists(pair(src.0, dst.0));
        // SAFETY: Upheld by caller.
        unsafe { copy_raw__VeriFast_wrapper(src_ptr, dst_ptr, len) };
        //@ close buf_mem(currentThread, d.buf, id, p, cap, _);
    }

    /// Copies a contiguous block of memory len long from src to dst
    #[inline]
    #[safety::requires({
        let cap = self.capacity();
        let (s, d) = (src.as_index(), dst.as_index());
        (s < cap || (cap == 0 && s == 0))
            && (d < cap || (cap == 0 && d == 0))
            && len <= cap - s
            && len <= cap - d
            && (T::IS_ZST || s.abs_diff(d) >= len)
            && core::ub_checks::can_dereference(ptr::slice_from_raw_parts(
                self.ptr().wrapping_add(s).cast::<mem::MaybeUninit<T>>(), len,
            ))
            && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(
                self.ptr().wrapping_add(d).cast::<mem::MaybeUninit<T>>(), len,
            ))
    })]
    #[safety::ensures(|_| self.len == old(self.len)
        && self.head.as_index() == old(self.head.as_index())
        && self.capacity() == old(self.capacity())
        && self.ptr() == old(self.ptr()))]
    #[cfg_attr(kani, kani::modifies(self.writable_slots(dst.as_index(), len)))]
    unsafe fn copy_nonoverlapping(&mut self, src: WrappedIndex, dst: WrappedIndex, len: usize)
    /*@
    req *self |-> ?d &*& buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes) &*&
        0 <= src.0 &*& src.0 + len <= cap &*& 0 <= dst.0 &*& dst.0 + len <= cap &*&
            (std::mem::size_of::<T>() == 0 || src.0 + len <= dst.0 || dst.0 + len <= src.0) &*&
        [?q]lifetime_token(id.lft);
    @*/
    /*@
    ens *self |-> d &*& [q]lifetime_token(id.lft) &*& buf_mem(currentThread, d.buf, id, p, cap,
        copy_bytes(bytes, src.0 * std::mem::size_of::<T>(), dst.0 * std::mem::size_of::<T>(), len * std::mem::size_of::<T>()));
    @*/
    //@ on_unwind_ens false;
    {
        debug_assert!(
            dst + len <= self.capacity(),
            "cno dst={} src={} len={} cap={}",
            dst,
            src,
            len,
            self.capacity()
        );
        debug_assert!(
            src + len <= self.capacity(),
            "cno dst={} src={} len={} cap={}",
            dst,
            src,
            len,
            self.capacity()
        );
        //@ open buf_mem(currentThread, d.buf, id, p, cap, bytes);
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ deque_byte_offset::<T>(p, cap, src.0, len);
        //@ deque_byte_offset::<T>(p, cap, dst.0, len);
        //@ let src_view = precreate_ref(self);
        //@ init_ref_readonly(src_view, 1/2);
        let src_ptr = self.ptr();
        //@ end_ref_readonly(src_view);
        let src_ptr: *const T = unsafe { src_ptr.add(src.as_index()) };
        //@ let dst_view = precreate_ref(self);
        //@ init_ref_readonly(dst_view, 1/2);
        let dst_ptr = self.ptr();
        //@ end_ref_readonly(dst_view);
        let dst_ptr = unsafe { dst_ptr.add(dst.as_index()) };
        //@ close exists(p);
        //@ close exists(pair(src.0, dst.0));
        //@ close exists(false);
        // SAFETY: Upheld by caller.
        unsafe { copy_nonoverlapping_raw__VeriFast_wrapper(src_ptr, dst_ptr, len) };
        //@ close buf_mem(currentThread, d.buf, id, p, cap, _);
    }

    /// Copies a potentially wrapping block of memory len long from src to dest.
    /// (abs(dst - src) + len) must be no larger than capacity() (There must be at
    /// most one continuous overlapping region between src and dest).
    #[safety::requires({
        let cap = self.capacity();
        let (s, d) = (src.as_index(), dst.as_index());
        let gap = s.abs_diff(d);
        let read = cmp::min(len, cap.saturating_sub(s));
        let write = cmp::min(len, cap.saturating_sub(d));
        let base = self.ptr().cast::<mem::MaybeUninit<T>>();
        (s < cap || (cap == 0 && s == 0))
            && (d < cap || (cap == 0 && d == 0))
            && len <= cap
            && cmp::min(gap, cap - gap) <= cap - len
            && core::ub_checks::can_dereference(ptr::slice_from_raw_parts(base.wrapping_add(s), read))
            && core::ub_checks::can_dereference(ptr::slice_from_raw_parts(base, len - read))
            && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(base.wrapping_add(d), write))
            && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(base, len - write))
    })]
    #[safety::ensures(|_| self.len == old(self.len)
        && self.head.as_index() == old(self.head.as_index())
        && self.capacity() == old(self.capacity())
        && self.ptr() == old(self.ptr()))]
    #[cfg_attr(kani, kani::modifies(
        self.writable_slots(dst.as_index(), cmp::min(len, self.capacity().saturating_sub(dst.as_index()))),
        self.writable_slots(0, len - cmp::min(len, self.capacity().saturating_sub(dst.as_index()))),
    ))]
    unsafe fn wrap_copy(&mut self, /*@~mut@*/ src: WrappedIndex, /*@~mut@*/ dst: WrappedIndex, /*@~mut@*/ len: usize)
    /*@
    req *self |-> ?d &*& buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes) &*& [?q]lifetime_token(id.lft) &*&
        in_ring(src.0, cap) == true &*& in_ring(dst.0, cap) == true &*&
        ring_copy_min_distance(cap, src.0, dst.0) + len <= cap;
    @*/
    /*@
    ens *self |-> d &*& [q]lifetime_token(id.lft) &*& buf_mem(currentThread, d.buf, id, p, cap,
        wrapping_copy_bytes::<T>(bytes, cap, src.0, dst.0, len));
    @*/
    //@ on_unwind_ens false;
    {
        //@ open buf_mem(currentThread, d.buf, id, p, cap, bytes);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ close buf_mem(currentThread, d.buf, id, p, cap, bytes);
        debug_assert!(
            cmp::min(src.abs_diff(dst), self.capacity() - src.abs_diff(dst)) + len
                <= self.capacity(),
            "wrc dst={} src={} len={} cap={}",
            dst,
            src,
            len,
            self.capacity()
        );

        // If T is a ZST, don't do any copying.
        if T::IS_ZST || {
            //@ let src_ref = precreate_ref(&src);
            //@ init_ref_readonly(src_ref, 1/2);
            //@ let dst_ref = precreate_ref(&dst);
            //@ init_ref_readonly(dst_ref, 1/2);
            let same = unsafe { index::index_eq__VeriFast_wrapper(&src, &dst) };
            //@ end_ref_readonly(dst_ref);
            //@ end_ref_readonly(src_ref);
            same
        } || len == 0 {
            return;
        }

        //@ let sub_view = precreate_ref(self);
        //@ init_ref_readonly(sub_view, 1/2);
        let distance = self.wrap_sub(dst, src.as_index());
        //@ end_ref_readonly(sub_view);
        //@ assert distance.0 == forward_distance(cap, src.0, dst.0);
        //@ let len_ref = precreate_ref(&len);
        //@ init_ref_readonly(len_ref, 1/2);
        let dst_after_src = unsafe { index::index_lt__VeriFast_wrapper(distance, &len) };
        //@ end_ref_readonly(len_ref);

        //@ let src_view = precreate_ref(self);
        //@ init_ref_readonly(src_view, 1/2);
        let capacity = self.capacity();
        //@ end_ref_readonly(src_view);
        let src_pre_wrap_len = capacity - src.as_index();
        //@ let dst_view = precreate_ref(self);
        //@ init_ref_readonly(dst_view, 1/2);
        let capacity = self.capacity();
        //@ end_ref_readonly(dst_view);
        let dst_pre_wrap_len = capacity - dst.as_index();
        let src_wraps = src_pre_wrap_len < len;
        let dst_wraps = dst_pre_wrap_len < len;

        match (dst_after_src, src_wraps, dst_wraps) {
            (_, false, false) => {
                // src doesn't wrap, dst doesn't wrap
                //
                //        S . . .
                // 1 [_ _ A A B B C C _]
                // 2 [_ _ A A A A B B _]
                //            D . . .
                //
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, len);
                }
            }
            (false, false, true) => {
                // dst before src, src doesn't wrap, dst wraps
                //
                //    S . . .
                // 1 [A A B B _ _ _ C C]
                // 2 [A A B B _ _ _ A A]
                // 3 [B B B B _ _ _ A A]
                //    . .           D .
                //
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, dst_pre_wrap_len);
                    self.copy(
                        src.add(dst_pre_wrap_len),
                        WrappedIndex::zero(),
                        len - dst_pre_wrap_len,
                    );
                }
            }
            (true, false, true) => {
                // src before dst, src doesn't wrap, dst wraps
                //
                //              S . . .
                // 1 [C C _ _ _ A A B B]
                // 2 [B B _ _ _ A A B B]
                // 3 [B B _ _ _ A A A A]
                //    . .           D .
                //
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(
                        src.add(dst_pre_wrap_len),
                        WrappedIndex::zero(),
                        len - dst_pre_wrap_len,
                    );
                    self.copy(src, dst, dst_pre_wrap_len);
                }
            }
            (false, true, false) => {
                // dst before src, src wraps, dst doesn't wrap
                //
                //    . .           S .
                // 1 [C C _ _ _ A A B B]
                // 2 [C C _ _ _ B B B B]
                // 3 [C C _ _ _ B B C C]
                //              D . . .
                //
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, src_pre_wrap_len);
                    self.copy(
                        WrappedIndex::zero(),
                        dst.add(src_pre_wrap_len),
                        len - src_pre_wrap_len,
                    );
                }
            }
            (true, true, false) => {
                // src before dst, src wraps, dst doesn't wrap
                //
                //    . .           S .
                // 1 [A A B B _ _ _ C C]
                // 2 [A A A A _ _ _ C C]
                // 3 [C C A A _ _ _ C C]
                //    D . . .
                //
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(
                        WrappedIndex::zero(),
                        dst.add(src_pre_wrap_len),
                        len - src_pre_wrap_len,
                    );
                    self.copy(src, dst, src_pre_wrap_len);
                }
            }
            (false, true, true) => {
                // dst before src, src wraps, dst wraps
                //
                //    . . .         S .
                // 1 [A B C D _ E F G H]
                // 2 [A B C D _ E G H H]
                // 3 [A B C D _ E G H A]
                // 4 [B C C D _ E G H A]
                //    . .         D . .
                //
                debug_assert!(dst_pre_wrap_len > src_pre_wrap_len);
                let delta = dst_pre_wrap_len - src_pre_wrap_len;
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(src, dst, src_pre_wrap_len);
                    self.copy(WrappedIndex::zero(), dst.add(src_pre_wrap_len), delta);
                    self.copy(
                        WrappedIndex::from_arbitrary_number(delta),
                        WrappedIndex::zero(),
                        len - dst_pre_wrap_len,
                    );
                }
            }
            (true, true, true) => {
                // src before dst, src wraps, dst wraps
                //
                //    . .         S . .
                // 1 [A B C D _ E F G H]
                // 2 [A A B D _ E F G H]
                // 3 [H A B D _ E F G H]
                // 4 [H A B D _ E F F G]
                //    . . .         D .
                //
                debug_assert!(src_pre_wrap_len > dst_pre_wrap_len);
                let delta = src_pre_wrap_len - dst_pre_wrap_len;
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy(
                        WrappedIndex::zero(),
                        WrappedIndex::from_arbitrary_number(delta),
                        len - src_pre_wrap_len,
                    );
                    self.copy(
                        WrappedIndex::from_arbitrary_number({
                            //@ let view = precreate_ref(self);
                            //@ init_ref_readonly(view, 1/2);
                            let capacity = self.capacity();
                            //@ end_ref_readonly(view);
                            capacity - delta
                        }),
                        WrappedIndex::zero(),
                        delta,
                    );
                    self.copy(src, dst, dst_pre_wrap_len);
                }
            }
        }
    }

    /// Copies all values from `src` to `dst`, wrapping around if needed.
    /// Assumes capacity is sufficient.
    #[inline]
    #[safety::requires({
        let cap = self.capacity();
        let d = dst.as_index();
        let len = src.len();
        let first = cmp::min(len, cap.saturating_sub(d));
        let base = self.ptr().cast::<mem::MaybeUninit<T>>();
        let tail = base.wrapping_add(d);
        let disjoint = |out: *mut mem::MaybeUninit<T>, count: usize| {
            if T::IS_ZST || len == 0 || count == 0 {
                return true;
            }
            let from = src.as_ptr().addr();
            let to = out.addr();
            let size = mem::size_of::<T>();
            if from <= to { to - from >= len * size } else { from - to >= count * size }
        };
        (d < cap || (cap == 0 && d == 0))
            && len <= cap
            && core::ub_checks::can_dereference(src as *const [T])
            && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(tail, first))
            && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(base, len - first))
            && disjoint(tail, first)
            && disjoint(base, len - first)
    })]
    #[safety::ensures(|_| self.len == old(self.len)
        && self.head.as_index() == old(self.head.as_index())
        && self.capacity() == old(self.capacity())
        && self.ptr() == old(self.ptr()))]
    #[cfg_attr(kani, kani::modifies(
        self.writable_slots(dst.as_index(), cmp::min(src.len(), self.capacity().saturating_sub(dst.as_index()))),
        self.writable_slots(0, src.len() - cmp::min(src.len(), self.capacity().saturating_sub(dst.as_index()))),
    ))]
    unsafe fn copy_slice(&mut self, dst: WrappedIndex, src: &[T])
    /*@
    req *self |-> ?d &*& buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes) &*& [?q]lifetime_token(id.lft) &*&
        0 <= dst.0 &*& dst.0 <= cap &*& 0 <= src.len() &*& src.len() <= cap &*&
        (src as *T) as usize != 0 &*& (src as *T) as usize % std::mem::align_of::<T>() == 0 &*&
        [?f]array_at_lft_(?ks, (src as *T) as *u8, src.len() * std::mem::size_of::<T>(), ?source_bytes) &*& [?qs]lifetime_token(ks);
    @*/
    /*@
    ens *self |-> d &*& [q]lifetime_token(id.lft) &*& [qs]lifetime_token(ks) &*&
        [f]array_at_lft_(ks, (src as *T) as *u8, src.len() * std::mem::size_of::<T>(), source_bytes) &*&
        buf_mem(currentThread, d.buf, id, p, cap, slice_copy_bytes::<T>(bytes, source_bytes, cap, dst.0, src.len()));
    @*/
    //@ on_unwind_ens false;
    {
        //@ open buf_mem(currentThread, d.buf, id, p, cap, bytes);
        //@ deque_raw_geometry::<T, A>();
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ std::ptr::NonNull_as_ptr_as_usize_nonzero(d.buf.inner.ptr);
        //@ let size = std::mem::size_of::<T>();
        //@ let source = src as *T;
        //@ open_array_at_lft_(source as *u8, qs);
        debug_assert!(src.len() <= self.capacity());
        //@ let room_view = precreate_ref(self);
        //@ init_ref_readonly(room_view, 1/2);
        let capacity = self.capacity();
        //@ end_ref_readonly(room_view);
        let head_room = capacity - dst.as_index();
        if src.len() <= head_room {
            //@ cut_deque_bytes::<T>(p, cap, dst.0, src.len());
            //@ let data_view = precreate_ref(self);
            //@ init_ref_readonly(data_view, 1/2);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                copy_nonoverlapping_raw__VeriFast_wrapper(
                    src.as_ptr(),
                    {
                        let data = self.ptr();
                        //@ end_ref_readonly(data_view);
                        data.add(dst.as_index())
                    },
                    {
                        //@ close exists(pair(pair(source, (0 as usize)), pair(p, dst.0)));
                        //@ close exists(true);
                        src.len()
                    },
                );
            }
            //@ array_at_lft__join((p + dst.0) as *u8);
            //@ array_at_lft__join(p as *u8);
        } else {
            let (left, right) = unsafe { split_slice__VeriFast_wrapper(src, head_room) };
            //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
            //@ mul_mono_l(0, head_room, size);
            //@ mul_mono_l(head_room, src.len(), size);
            //@ array__split(source as *u8, head_room * size);
            //@ assert right as *T == source + head_room;
            //@ assert right.len() == src.len() - head_room;
            //@ assert pointer_within_limits(source + head_room) == true;
            //@ cut_deque_bytes::<T>(p, cap, dst.0, head_room);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                copy_nonoverlapping_raw__VeriFast_wrapper(
                    left.as_ptr(),
                    {
                        //@ let left_view = precreate_ref(self);
                        //@ init_ref_readonly(left_view, 1/2);
                        let data = self.ptr();
                        //@ end_ref_readonly(left_view);
                        data.add(dst.as_index())
                    },
                    {
                        //@ close exists(pair(pair(source, (0 as usize)), pair(p, dst.0)));
                        //@ close exists(true);
                        left.len()
                    },
                );
                //@ array_at_lft__join((p + dst.0) as *u8);
                //@ array_at_lft__join(p as *u8);
                //@ mul_mono_l(0, right.len(), size);
                //@ mul_mono_l(right.len(), cap, size);
                //@ array_at_lft__split(p as *u8, right.len() * size);
                copy_nonoverlapping_raw__VeriFast_wrapper(
                    right.as_ptr(),
                    {
                        //@ let right_view = precreate_ref(self);
                        //@ init_ref_readonly(right_view, 1/2);
                        let data = self.ptr();
                        //@ end_ref_readonly(right_view);
                        data
                    },
                    {
                        let count = right.len();
                        //@ close exists(pair(pair(source, head_room), pair(p, (0 as usize))));
                        //@ close exists(true);
                        count
                    },
                );
                //@ array_at_lft__join(p as *u8);
            }
            //@ array__join(source as *u8);
        }
        //@ close_array_at_lft_(source as *u8);
        //@ close buf_mem(currentThread, d.buf, id, p, cap, _);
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
    #[safety::requires({
        let cap = self.capacity();
        let dst = dst.as_index();
        let base = self.ptr().wrapping_add(dst).cast::<mem::MaybeUninit<T>>();
        (dst < cap || (cap == 0 && dst == 0))
            && (T::IS_ZST
                || core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(base, cap - dst)))
            && core::ub_checks::can_write(written as *mut usize)
    })]
    #[safety::ensures(|_| {
        self.capacity() == old(self.capacity())
            && self.len == old(self.len)
            && self.head.as_index() == old(self.head.as_index())
            && self.ptr() == old(self.ptr())
            && *written >= old(*written)
            && *written - old(*written) <= old(self.capacity() - dst.as_index())
    })]
    #[cfg_attr(kani, kani::modifies(written, self.writable_slots(dst.as_index(), self.capacity().saturating_sub(dst.as_index()))))]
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
    #[safety::requires({
        let cap = self.capacity();
        let head = self.head.as_index();
        let dst = dst.as_index();
        let base = self.ptr().cast::<mem::MaybeUninit<T>>();
        let first = cmp::min(len, cap.saturating_sub(dst));
        (head < cap || (cap == 0 && head == 0))
            && (dst < cap || (cap == 0 && dst == 0))
            && self.len <= cap
            && dst == self.to_wrapped_index(self.len).as_index()
            && len <= cap - self.len
            && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(
                base.wrapping_add(dst),
                if T::IS_ZST { 0 } else { first },
            ))
            && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(
                base,
                if T::IS_ZST { 0 } else { len - first },
            ))
    })]
    #[safety::ensures(|result| {
        *result <= old(len)
            && self.len == old(self.len) + *result
            && self.head.as_index() == old(self.head.as_index())
            && self.capacity() == old(self.capacity())
            && self.ptr() == old(self.ptr())
    })]
    #[cfg_attr(kani, kani::modifies(
        &mut self.len,
        self.writable_slots(dst.as_index(), cmp::min(len, self.capacity().saturating_sub(dst.as_index()))),
        {
            let first = cmp::min(len, self.capacity().saturating_sub(dst.as_index()));
            self.writable_slots(0, len - first)
        },
    ))]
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
    #[safety::requires({
        let cap = self.capacity();
        let head = self.head.as_index();
        let base = self.ptr().cast::<mem::MaybeUninit<T>>();
        old_capacity <= cap
            && self.len <= old_capacity
            && (head < old_capacity || (old_capacity == 0 && head == 0))
            && (T::IS_ZST
                || (core::ub_checks::can_dereference(ptr::slice_from_raw_parts(base, cap))
                    && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(base, cap))))
    })]
    #[safety::ensures(|_| {
        let (cap, len, head) = (old(self.capacity()), old(self.len), old(self.head.as_index()));
        let previous_cap = old(old_capacity);
        let expected_head = if head <= previous_cap - len {
            head
        } else {
            let head_len = previous_cap - head;
            let tail_len = len - head_len;
            if head_len > tail_len && cap - previous_cap >= tail_len { head } else { cap - head_len }
        };
        self.capacity() == cap && self.len == len && self.ptr() == old(self.ptr())
            && self.head.as_index() == expected_head
    })]
    #[cfg_attr(kani, kani::modifies(&mut self.head, {
        let head = self.head.as_index();
        let cap = self.capacity();
        let (dst, count) = if T::IS_ZST || head <= old_capacity - self.len {
            (0, 0)
        } else {
            let head_len = old_capacity - head;
            let tail_len = self.len - head_len;
            if head_len > tail_len && cap - old_capacity >= tail_len {
                (old_capacity, tail_len)
            } else {
                (cap - head_len, head_len)
            }
        };
        self.writable_slots(dst, count)
    }))]
    unsafe fn handle_capacity_increase(&mut self, old_capacity: usize)
    /*@
    req *self |-> ?d &*& buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?before) &*& [?q]lifetime_token(id.lft) &*&
        old_capacity <= cap &*& in_ring(d.head.0, old_capacity) == true &*& 0 <= d.len &*& d.len <= old_capacity;
    @*/
    /*@
    ens *self |-> ?after &*& after.buf == d.buf &*& after.len == d.len &*&
        after.head.0 == growth_head(cap, old_capacity, d.head.0, d.len) &*& in_ring(after.head.0, cap) == true &*&
        buf_mem(currentThread, after.buf, id, p, cap, growth_bytes::<T>(before, cap, old_capacity, d.head.0, d.len)) &*&
        [q]lifetime_token(id.lft);
    @*/
    //@ on_unwind_ens false;
    {
        //@ open buf_mem(currentThread, d.buf, id, p, cap, before);
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ close buf_mem(currentThread, d.buf, id, p, cap, before);
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let new_capacity = self.capacity();
        //@ end_ref_readonly(view);
        debug_assert!(new_capacity >= old_capacity);

        // Move the shortest contiguous section of the ring buffer
        //
        // H := head
        // L := last element (`self.to_wrapped_index(self.len - 1)`)
        //
        //    H             L
        //   [o o o o o o o o ]
        //    H             L
        // A [o o o o o o o o . . . . . . . . ]
        //        L H
        //   [o o o o o o o o ]
        //          H             L
        // B [. . . o o o o o o o o . . . . . ]
        //              L H
        //   [o o o o o o o o ]
        //              L                 H
        // C [o o o o o o . . . . . . . . o o ]

        // can't use is_contiguous() because the capacity is already updated.
        //@ open_points_to(self);
        //@ close_points_to(&(*self).head);
        //@ let head_ref = precreate_ref(&(*self).head);
        //@ init_ref_readonly(head_ref, 1/2);
        let fits = unsafe { index::index_le__VeriFast_wrapper(&self.head, old_capacity, self.len) };
        //@ end_ref_readonly(head_ref);
        //@ open_points_to(&(*self).head);
        //@ close_points_to(self);
        if fits {
            // A
            // Nop
        } else {
            //@ open_points_to(self);
            let head_len = old_capacity - self.head.as_index();
            let tail_len = self.len - head_len;
            //@ close_points_to(self);
            if head_len > tail_len && new_capacity - old_capacity >= tail_len {
                // B
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    self.copy_nonoverlapping(
                        WrappedIndex::zero(),
                        WrappedIndex::from_arbitrary_number(old_capacity),
                        tail_len,
                    );
                }
            } else {
                // C
                let new_head = WrappedIndex::from_arbitrary_number(new_capacity - head_len);
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    // can't use copy_nonoverlapping here, because if e.g. head_len = 2
                    // and new_capacity = old_capacity + 1, then the heads overlap.
                    self.copy(
                        {
                            //@ open_points_to(self);
                            let old_head = self.head;
                            //@ close_points_to(self);
                            old_head
                        },
                        new_head,
                        head_len,
                    );
                }
                //@ open_points_to(self);
                self.head = new_head;
                //@ close_points_to(self);
            }
        }
        debug_assert!(self.head < self.capacity() || self.capacity() == 0);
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
    //@ req thread_token(currentThread) &*& <A>.own(currentThread, alloc);
    //@ ens thread_token(currentThread) &*& <VecDeque<T, A>>.own(currentThread, result) &*& result.len == 0 &*& result.head.0 == 0;
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ std::alloc::open_Allocator_own(alloc);
        let result = VecDeque { head: WrappedIndex::zero(), len: 0, buf: RawVec::new_in(alloc) };
        //@ deque_close_empty::<T, A>(result);
        result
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
    //@ req thread_token(currentThread) &*& <A>.own(currentThread, alloc);
    //@ ens thread_token(currentThread) &*& <VecDeque<T, A>>.own(currentThread, result) &*& result.len == 0 &*& result.head.0 == 0 &*& capacity <= deque_cap(result);
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ std::alloc::open_Allocator_own(alloc);
        let result = VecDeque {
            head: WrappedIndex::zero(),
            len: 0,
            buf: RawVec::with_capacity_in(capacity, alloc),
        };
        //@ deque_close_empty::<T, A>(result);
        result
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
    #[safety::requires(initialized.start <= initialized.end
        && initialized.end <= capacity
        && (initialized.start < capacity || (initialized.start == 0 && capacity == 0))
        && !ptr.is_null()
        && ptr.is_aligned()
        && (T::IS_ZST || capacity <= isize::MAX as usize / mem::size_of::<T>())
        && core::ub_checks::can_dereference(ptr::slice_from_raw_parts(
            ptr.cast::<mem::MaybeUninit<T>>(),
            if T::IS_ZST { 0 } else { capacity },
        ))
        && core::ub_checks::can_dereference(ptr::slice_from_raw_parts(
            ptr.wrapping_add(initialized.start),
            if T::IS_ZST { 0 } else { initialized.end - initialized.start },
        )))]
    #[safety::ensures(|result| result.head.as_index() == old(initialized.start)
        && result.len == old(initialized.end - initialized.start)
        && result.ptr() == old(ptr)
        && result.capacity() == if T::IS_ZST { usize::MAX } else { old(capacity) })]
    pub(crate) unsafe fn from_contiguous_raw_parts_in(
        ptr: *mut T,
        initialized: Range<usize>,
        capacity: usize,
        alloc: A,
    ) -> Self
    /*@
    req 0 <= initialized.start &*& initialized.start <= initialized.end &*& initialized.end <= capacity &*&
        in_ring(initialized.start, capacity) == true &*&
        (std::mem::size_of::<T>() == 0 || capacity <= isize::MAX) &*&
        ptr as usize != 0 &*& pointer_within_limits(ptr) == true &*& ptr as usize % std::mem::align_of::<T>() == 0 &*&
        std::alloc::Allocator(currentThread, alloc, ?id) &*&
        std::alloc::Layout::new::<T>().repeat(deque_capacity::<T>(capacity)) == some(pair(?layout, ?stride)) &*&
        array_at_lft_(id.lft, ptr as *u8, capacity * std::mem::size_of::<T>(), ?bytes) &*&
        live_slots::<T>(currentThread, deque_capacity::<T>(capacity), initialized.start, initialized.end - initialized.start, bytes, ?values) &*&
        if capacity * std::mem::size_of::<T>() != 0 { std::alloc::alloc_block_in(id, ptr as *u8, layout) } else { true };
    @*/
    /*@
    ens collections::vec_deque::VecDeque_own::<T, A>(currentThread, result) &*&
        result.head.0 == initialized.start &*& result.len == initialized.end - initialized.start &*&
        result.buf.inner.ptr.as_ptr() == ptr as *u8 &*& result.buf.inner.alloc == alloc;
    @*/
    //@ on_unwind_ens false;
    {
        debug_assert!(initialized.start <= initialized.end);
        debug_assert!(initialized.end <= capacity);
        debug_assert!(initialized.start == 0 && capacity == 0 || initialized.start < capacity);

        // SAFETY: Our safety precondition guarantees the range length won't wrap,
        // that the allocation is valid for use in `RawVec` with `alloc`,
        // and that the range contains valid elements.
        // We have `head`, `len` ≤ `cap`, since `start`, `end` ≤ `cap`.
        // Also, `head` < `cap` unless `head` = `cap` = `0`.
        let result = unsafe {
            VecDeque {
                head: WrappedIndex::from_arbitrary_number(initialized.start),
                len: initialized.end.unchecked_sub(initialized.start),
                buf: RawVec::from_raw_parts_in(ptr, capacity, alloc),
            }
        };
        //@ let cap = deque_capacity::<T>(capacity);
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ close raw_vec::RawVecInner(currentThread, result.buf.inner, std::alloc::Layout::new::<T>(), id, ptr as *u8, cap);
        //@ close raw_vec::RawVec(currentThread, result.buf, id, ptr, cap);
        //@ close buf_mem(currentThread, result.buf, id, ptr, cap, bytes);
        //@ close collections::vec_deque::VecDeque_own::<T, A>(currentThread, result);
        result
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
    //@ req thread_token(currentThread) &*& [?q]lifetime_token('a) &*& [_]VecDeque_share::<T, A>('a, currentThread, self);
    //@ ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& <std::option::Option<&'a T>>.own(currentThread, result);
    //@ on_unwind_ens false;
    {
        //@ deque_share_runs('a, currentThread, self);
        //@ open exists(?d);
        //@ let f = open_frac_borrow('a, mk_points_to::<VecDeque<T, A>>(self, d), q/2);
        //@ open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        //@ open_points_to(self);
        let len = self.len;
        //@ close_points_to(self, f);
        let element_at_index = if index < len {
            //@ let index_view = precreate_ref(self);
            //@ init_ref_readonly(index_view, 1/2);
            let idx = unsafe { &*(self as *const Self) }.to_wrapped_index(index);
            //@ end_ref_readonly(index_view);
            //@ let ptr_view = precreate_ref(self);
            //@ init_ref_readonly(ptr_view, 1/2);
            let base = unsafe { &*(self as *const Self) }.ptr();
            //@ end_ref_readonly(ptr_view);
            //@ let cap = deque_cap(d);
            //@ let front = first_run(d.head.0, d.len, cap);
            /*@
            if std::mem::size_of::<T>() == 0 {
                // Every initialized logical slot has the same address.
                deque_array_share_at('a, currentThread, base + d.head.0, front, 0);
            } else if index < front {
                assert idx.0 == d.head.0 + index;
                deque_pointer_offsets(base, d.head.0, index);
                deque_array_share_at('a, currentThread, base + d.head.0, front, index);
            } else {
                assert idx.0 == index - front;
                deque_array_share_at('a, currentThread, base, d.len - front, index - front);
            }
            @*/
            //@ let slot = base + idx.0;
            //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
            //@ mul_mono_l(0, idx.0, std::mem::size_of::<T>());
            //@ mul_mono_l(idx.0, cap, std::mem::size_of::<T>());
            //@ assert pointer_within_limits(slot) == true;
            //@ let element_ref = precreate_ref(slot);
            //@ produce_type_interp::<T>();
            //@ init_ref_share('a, currentThread, element_ref);
            //@ leak type_interp::<T>();
            //@ let r = open_frac_borrow('a, ref_initialized_::<T>(element_ref), q/2);
            //@ open [r]ref_initialized_::<T>(element_ref)();
            // ignore-tidy-undocumented-unsafe
            let element = unsafe { &*base.add(idx.as_index()) };
            let found = Some(&*element);
            //@ close [r]ref_initialized_::<T>(element_ref)();
            //@ close_frac_borrow(r, ref_initialized_::<T>(element_ref));
            //@ close_ref_own::<'a, T>(element);
            found
        } else {
            None
        };
        //@ close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        //@ close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
        //@ merge_fractions lifetime_token('a);
        //@ close <std::option::Option<&'a T>>.own(currentThread, element_at_index);
        element_at_index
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
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        exists::<option<VecDeque<T, A>>>(?fixed) &*&
        match fixed {
            none => full_borrow('a, <VecDeque<T, A>>.full_borrow_content(currentThread, self)),
            some(d) => lifetime_inclusion('a, lft_of_type::<A>()) == true &*&
                full_borrow('a, deque_element_loan::<T, A>(currentThread, self, d))
        };
    @*/
    /*@
    ens thread_token(currentThread) &*& [q]lifetime_token('a) &*&
        match result {
            Option::None => true,
            Option::Some(element) => full_borrow('a, <T>.full_borrow_content(currentThread, element))
        };
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof {
        close exists::<option<VecDeque<T, A>>>(none);
        let result = call();
        match result {
            Option::None => {}
            Option::Some(element) => { close_ref_mut_own::<'a, T>(_t, element); }
        }
        close <std::option::Option<&'a mut T>>.own(_t, result);
    } @*/
    {
        //@ let t = currentThread;
        //@ open exists(fixed);
        /*@ {
        match fixed {
            none => {
                deque_borrow_outlives_allocator('a, t, self);
                close exists(<VecDeque<T, A>>.full_borrow_content(t, self));
            }
            some(snapshot) => { close exists(deque_element_loan::<T, A>(t, self, snapshot)); }
        }
        } @*/
        //@ open exists(?deque);
        //@ open_full_borrow_strong_('a, deque);
        /*@ {
        match fixed {
            none => {
                open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
                open_points_to(&(*self).head);
                open_points_to(&(*self).buf);
                close_points_to(self);
            }
            some(snapshot) => { open deque_element_loan::<T, A>(t, self, snapshot)(); }
        }
        } @*/
        //@ assert *self |-> ?d;
        //@ open_points_to(self);
        let len = self.len;
        //@ close_points_to(self);
        let element_at_index = if index < len {
            //@ let index_view = precreate_ref(self);
            //@ init_ref_readonly(index_view, 1/2);
            let idx = self.to_wrapped_index(index);
            //@ end_ref_readonly(index_view);
            //@ let ptr_view = precreate_ref(self);
            //@ init_ref_readonly(ptr_view, 1/2);
            let base = self.ptr();
            //@ end_ref_readonly(ptr_view);
            //@ deque_open_runs::<T, A>();
            //@ assert raw_vec::RawVec(currentThread, d.buf, ?id, ?p, ?cap);
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ let start = first_start(d.head.0, d.len);
            //@ let front = first_run(d.head.0, d.len, cap);
            //@ let back = d.len - front;
            //@ let run_base = if index < front { p + start } else { p };
            //@ let run_len = if index < front { front } else { back };
            //@ let in_run = if index < front { index } else { index - front };
            //@ deque_run_extract(id.lft, currentThread, run_base, run_len, in_run);
            //@ let slot = base + idx.0;
            /*@
            if std::mem::size_of::<T>() == 0 {
                assert slot == p;
            } else if index < front {
                deque_pointer_offsets(p, start, index);
            }
            @*/
            //@ assert slot == run_base + in_run;
            //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
            //@ mul_mono_l(0, idx.0, std::mem::size_of::<T>());
            //@ mul_mono_l(idx.0, cap, std::mem::size_of::<T>());
            //@ assert pointer_within_limits(slot) == true;
            // ignore-tidy-undocumented-unsafe
            let element = unsafe { &mut *base.add(idx.as_index()) };
            /*@
            {
                pred Rest() =
                    *self |-> d &*& raw_vec::RawVec(t, d.buf, id, p, cap) &*&
                    deque_spare(id.lft, p, start, front, back, cap) &*&
                    deque_run_except::<T>(id.lft, t, run_base, run_len, in_run)() &*&
                    if index < front {
                        deque_run::<T>(id.lft, t, p, back)()
                    } else {
                        deque_run::<T>(id.lft, t, p + start, front)()
                    };
                let borrowed = full_borrow_content_at_lft::<T>(id.lft, t, slot);
                close Rest();
                produce_lem_ptr_chunk restore_full_borrow_(Rest, borrowed, deque)() {
                    open Rest();
                    deque_run_restore(id.lft, t, run_base, run_len, in_run);
                    deque_close_runs(d, start, front, back);
                    match fixed {
                        none => {
                            open_points_to(self);
                            close_points_to(&(*self).head);
                            close_points_to(&(*self).buf);
                            close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
                        }
                        some(snapshot) => { close deque_element_loan::<T, A>(t, self, snapshot)(); }
                    }
                } {
                    close_full_borrow_strong_();
                }
            }
            @*/
            //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
            //@ full_borrow_at_lft_to_full_borrow('a, id.lft, currentThread, slot);
            Some(&mut *element)
        } else {
            /*@ {
            match fixed {
                none => {
                    open_points_to(self);
                    close_points_to(&(*self).head);
                    close_points_to(&(*self).buf);
                    close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
                }
                some(snapshot) => { close deque_element_loan::<T, A>(t, self, snapshot)(); }
            }
            } @*/
            /*@
            {
                close True();
                produce_lem_ptr_chunk restore_full_borrow_(True, deque, deque)() {
                    open True();
                } {
                    close_full_borrow_strong_();
                }
            }
            @*/
            //@ leak full_borrow('a, deque);
            None
        };
        element_at_index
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    //@ ens thread_token(currentThread) &*& *self |-> d &*& <VecDeque<T, A>>.own(currentThread, d);
    //@ on_unwind_ens false;
    {
        //@ deque_own_geometry::<T, A>();
        //@ let first_view = precreate_ref(self);
        //@ init_ref_readonly(first_view, 1/2);
        assert!(i < self.len());
        //@ end_ref_readonly(first_view);
        //@ let second_view = precreate_ref(self);
        //@ init_ref_readonly(second_view, 1/2);
        assert!(j < self.len());
        //@ end_ref_readonly(second_view);
        //@ let i_view = precreate_ref(self);
        //@ init_ref_readonly(i_view, 1/2);
        let ri = self.to_wrapped_index(i);
        //@ end_ref_readonly(i_view);
        //@ let j_view = precreate_ref(self);
        //@ init_ref_readonly(j_view, 1/2);
        let rj = self.to_wrapped_index(j);
        //@ end_ref_readonly(j_view);
        //@ deque_open_runs::<T, A>();
        //@ assert raw_vec::RawVec(currentThread, d.buf, ?id, ?p, ?cap);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ let size = std::mem::size_of::<T>();
        //@ mul_mono_l(0, ri.0, size);
        //@ mul_mono_l(ri.0, cap, size);
        //@ mul_mono_l(0, rj.0, size);
        //@ mul_mono_l(rj.0, cap, size);
        //@ let p_view = precreate_ref(self);
        //@ init_ref_readonly(p_view, 1/2);
        let i_base = self.ptr();
        //@ end_ref_readonly(p_view);
        let x = unsafe { i_base.add(ri.as_index()) };
        //@ let q_view = precreate_ref(self);
        //@ init_ref_readonly(q_view, 1/2);
        let j_base = self.ptr();
        //@ end_ref_readonly(q_view);
        let y = unsafe { j_base.add(rj.as_index()) };
        //@ let start = first_start(d.head.0, d.len);
        //@ let first = p + start;
        //@ let front = first_run(d.head.0, d.len, cap);
        //@ let back = d.len - front;
        //@ let low = if i <= j { i } else { j };
        //@ let high = if i <= j { j } else { i };
        /*@
        if size != 0 {
            if i < front { deque_pointer_offsets(p, start, i); }
            if j < front { deque_pointer_offsets(p, start, j); }
            assert x == deque_run_slot(p, first, front, i);
            assert y == deque_run_slot(p, first, front, j);
            lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            let q = lifetime_token_trade(func_lft, 1, id.lft);
            if i == j {
                let base = if i < front { first } else { p };
                let n = if i < front { front } else { back };
                let offset = if i < front { i } else { i - front };
                deque_run_extract(id.lft, currentThread, base, n, offset);
                open full_borrow_content_at_lft::<T>(id.lft, currentThread, x)();
                points_to_at_lft_inv(x);
                open_points_to_at_lft(x, q);
            } else {
                assert ri.0 != rj.0;
                if ri.0 < rj.0 {
                    mul_mono_l(ri.0 + 1, rj.0, size);
                } else {
                    mul_mono_l(rj.0 + 1, ri.0, size);
                }
                assert x != y;
                deque_two_slots_open(id.lft, currentThread, p, first, front, back, low, high);
                open full_borrow_content_at_lft::<T>(id.lft, currentThread, x)();
                open full_borrow_content_at_lft::<T>(id.lft, currentThread, y)();
                points_to_at_lft_inv(x);
                points_to_at_lft_inv(y);
                open_points_to_at_lft(x, q/2);
                open_points_to_at_lft(y, q/2);
            }
        }
        @*/
        // ignore-tidy-undocumented-unsafe
        unsafe { ptr::swap(x, y) }
        /*@
        if size != 0 {
            close_points_to_at_lft(x);
            close full_borrow_content_at_lft::<T>(id.lft, currentThread, x)();
            if i == j {
                let base = if i < front { first } else { p };
                let n = if i < front { front } else { back };
                let offset = if i < front { i } else { i - front };
                deque_run_restore(id.lft, currentThread, base, n, offset);
            } else {
                close_points_to_at_lft(y);
                close full_borrow_content_at_lft::<T>(id.lft, currentThread, y)();
                deque_two_slots_close(id.lft, currentThread, p, first, front, back, low, high);
                merge_fractions lifetime_token(id.lft);
            }
            assert [?q]lifetime_token(id.lft);
            lifetime_token_trade_back(q, id.lft);
        }
        @*/
        //@ deque_close_runs(d, start, front, back);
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
    //@ req [?f](*self |-> ?d);
    //@ ens [f](*self |-> d) &*& result == raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>());
    //@ on_unwind_ens false;
    /*@ safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        open exists(?d);
        assert [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_points_to::<VecDeque<T, A>>(self, d), q);
        open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        call();
        close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
    } @*/
    {
        let result = if T::IS_ZST {
            usize::MAX
        } else {
            //@ let child = precreate_ref(&(*self).buf);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf, f);
            //@ init_ref_readonly(child, 1/2);
            //@ close exists(true);
            let result = self.buf.capacity();
            //@ end_ref_readonly(child);
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self, f);
            result
        };
        result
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    //@ ens thread_token(currentThread) &*& *self |-> ?out &*& <VecDeque<T, A>>.own(currentThread, out) &*& out.len == d.len &*& deque_cap(d) <= deque_cap(out) &*& d.len + additional <= deque_cap(out) &*& (deque_cap(out) == deque_cap(d) || deque_cap(out) == d.len + additional);
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ deque_own_geometry::<T, A>();
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ open_points_to(self);
        let new_cap = expect_capacity__VeriFast_wrapper(self.len.checked_add(additional));
        //@ close_points_to(self);
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let old_cap = self.capacity();
        //@ end_ref_readonly(view);

        if new_cap > old_cap {
            //@ assert new_cap <= usize::MAX;
            //@ if std::mem::size_of::<T>() == 0 { assert old_cap == usize::MAX; }
            //@ open <VecDeque<T, A>>.own(currentThread, d);
            //@ open buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes);
            //@ open live_slots::<T>(currentThread, cap, d.head.0, d.len, bytes, ?values);
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ u8s_at_lft__to_array_at_lft_(p, old_cap);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            self.buf.reserve_exact(self.len, additional);
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            //@ assert *self |-> ?grown;
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ deque_prepare_growth::<T, A>(old_cap, d.head.0, values);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let storage_fraction = lifetime_token_trade(func_lft, 1, id.lft);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
            //@ lifetime_token_trade_back(storage_fraction, id.lft);
            /*@
            if d.len <= old_cap - d.head.0 {
                assert *self |-> ?out;
                close <VecDeque<T, A>>.own(currentThread, out);
            } else {
                deque_unpack_growth::<T, A>(self, old_cap, d.head.0);
            }
            @*/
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    //@ ens thread_token(currentThread) &*& *self |-> ?out &*& <VecDeque<T, A>>.own(currentThread, out) &*& out.len == d.len &*& deque_cap(d) <= deque_cap(out) &*& d.len + additional <= deque_cap(out);
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ deque_own_geometry::<T, A>();
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ open_points_to(self);
        let new_cap = expect_capacity__VeriFast_wrapper(self.len.checked_add(additional));
        //@ close_points_to(self);
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let old_cap = self.capacity();
        //@ end_ref_readonly(view);

        if new_cap > old_cap {
            //@ assert new_cap <= usize::MAX;
            //@ if std::mem::size_of::<T>() == 0 { assert old_cap == usize::MAX; }
            // we don't need to reserve_exact(), as the size doesn't have
            // to be a power of 2.
            //@ open <VecDeque<T, A>>.own(currentThread, d);
            //@ open buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes);
            //@ open live_slots::<T>(currentThread, cap, d.head.0, d.len, bytes, ?values);
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ u8s_at_lft__to_array_at_lft_(p, old_cap);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            self.buf.reserve(self.len, additional);
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            //@ assert *self |-> ?grown;
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ deque_prepare_growth::<T, A>(old_cap, d.head.0, values);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let storage_fraction = lifetime_token_trade(func_lft, 1, id.lft);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
            //@ lifetime_token_trade_back(storage_fraction, id.lft);
            /*@
            if d.len <= old_cap - d.head.0 {
                assert *self |-> ?out;
                close <VecDeque<T, A>>.own(currentThread, out);
            } else {
                deque_unpack_growth::<T, A>(self, old_cap, d.head.0);
            }
            @*/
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    /*@
    ens thread_token(currentThread) &*& *self |-> ?out &*& <VecDeque<T, A>>.own(currentThread, out) &*&
        match result {
            Result::Ok(u) => out.len == d.len &*& deque_cap(d) <= deque_cap(out) &*& d.len + additional <= deque_cap(out) &*&
                (deque_cap(out) == deque_cap(d) || deque_cap(out) == d.len + additional),
            Result::Err(e) =>
                out.head == d.head &*& out.len == d.len &*& deque_cap(out) == deque_cap(d) &*&
                deque_base(out) == deque_base(d) &*& <collections::TryReserveError>.own(currentThread, e)
        };
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof {
        let r = call();
        match r {
            Result::Ok(u) => { tuple_0_eq(u); close_tuple_0_own(_t); }
            Result::Err(e) => {}
        }
        close <std::result::Result<(), collections::TryReserveError>>.own(_t, r);
    } @*/
    {
        //@ deque_own_geometry::<T, A>();
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ open_points_to(self);
        //@ close <collections::TryReserveErrorKind>.own(currentThread, collections::TryReserveErrorKind::CapacityOverflow);
        let len = self.len;
        //@ close_points_to(self);
        let new_cap = len.checked_add(additional).ok_or(TryReserveErrorKind::CapacityOverflow)?;
        //@ leak <collections::TryReserveErrorKind>.own(currentThread, collections::TryReserveErrorKind::CapacityOverflow);
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let old_cap = self.capacity();
        //@ end_ref_readonly(view);

        if new_cap > old_cap {
            //@ assert new_cap <= usize::MAX;
            //@ if std::mem::size_of::<T>() == 0 { assert old_cap == usize::MAX; }
            //@ open <VecDeque<T, A>>.own(currentThread, d);
            //@ open buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes);
            //@ open live_slots::<T>(currentThread, cap, d.head.0, d.len, bytes, ?values);
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ u8s_at_lft__to_array_at_lft_(p, old_cap);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            let reserved = self.buf.try_reserve_exact(self.len, additional);
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            //@ assert *self |-> ?grown;
            /*@
            match reserved {
                Result::Ok(u) => {}
                Result::Err(e) => {
                    deque_raw_geometry::<T, A>();
                    array_at_lft__to_u8s_at_lft_(p, old_cap);
                    assert array_at_lft_(id.lft, p as *u8, _, ?unchanged);
                    close buf_mem(currentThread, grown.buf, id, p, old_cap, unchanged);
                    close live_slots::<T>(currentThread, old_cap, d.head.0, d.len, unchanged, values);
                    close <VecDeque<T, A>>.own(currentThread, grown);
                }
            }
            @*/
            reserved?;
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ deque_prepare_growth::<T, A>(old_cap, d.head.0, values);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let storage_fraction = lifetime_token_trade(func_lft, 1, id.lft);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
            //@ lifetime_token_trade_back(storage_fraction, id.lft);
            /*@
            if d.len <= old_cap - d.head.0 {
                assert *self |-> ?out;
                close <VecDeque<T, A>>.own(currentThread, out);
            } else {
                deque_unpack_growth::<T, A>(self, old_cap, d.head.0);
            }
            @*/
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    /*@
    ens thread_token(currentThread) &*& *self |-> ?out &*& <VecDeque<T, A>>.own(currentThread, out) &*&
        match result {
            Result::Ok(u) => out.len == d.len &*& deque_cap(d) <= deque_cap(out) &*& d.len + additional <= deque_cap(out),
            Result::Err(e) =>
                out.head == d.head &*& out.len == d.len &*& deque_cap(out) == deque_cap(d) &*&
                deque_base(out) == deque_base(d) &*& <collections::TryReserveError>.own(currentThread, e)
        };
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof {
        let r = call();
        match r {
            Result::Ok(u) => { tuple_0_eq(u); close_tuple_0_own(_t); }
            Result::Err(e) => {}
        }
        close <std::result::Result<(), collections::TryReserveError>>.own(_t, r);
    } @*/
    {
        //@ deque_own_geometry::<T, A>();
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ open_points_to(self);
        //@ close <collections::TryReserveErrorKind>.own(currentThread, collections::TryReserveErrorKind::CapacityOverflow);
        let len = self.len;
        //@ close_points_to(self);
        let new_cap = len.checked_add(additional).ok_or(TryReserveErrorKind::CapacityOverflow)?;
        //@ leak <collections::TryReserveErrorKind>.own(currentThread, collections::TryReserveErrorKind::CapacityOverflow);
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let old_cap = self.capacity();
        //@ end_ref_readonly(view);

        if new_cap > old_cap {
            //@ assert new_cap <= usize::MAX;
            //@ if std::mem::size_of::<T>() == 0 { assert old_cap == usize::MAX; }
            //@ open <VecDeque<T, A>>.own(currentThread, d);
            //@ open buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes);
            //@ open live_slots::<T>(currentThread, cap, d.head.0, d.len, bytes, ?values);
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ u8s_at_lft__to_array_at_lft_(p, old_cap);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            let reserved = self.buf.try_reserve(self.len, additional);
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            //@ assert *self |-> ?grown;
            /*@
            match reserved {
                Result::Ok(u) => {}
                Result::Err(e) => {
                    deque_raw_geometry::<T, A>();
                    array_at_lft__to_u8s_at_lft_(p, old_cap);
                    assert array_at_lft_(id.lft, p as *u8, _, ?unchanged);
                    close buf_mem(currentThread, grown.buf, id, p, old_cap, unchanged);
                    close live_slots::<T>(currentThread, old_cap, d.head.0, d.len, unchanged, values);
                    close <VecDeque<T, A>>.own(currentThread, grown);
                }
            }
            @*/
            reserved?;
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ deque_prepare_growth::<T, A>(old_cap, d.head.0, values);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let storage_fraction = lifetime_token_trade(func_lft, 1, id.lft);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.handle_capacity_increase(old_cap);
            }
            //@ lifetime_token_trade_back(storage_fraction, id.lft);
            /*@
            if d.len <= old_cap - d.head.0 {
                assert *self |-> ?out;
                close <VecDeque<T, A>>.own(currentThread, out);
            } else {
                deque_unpack_growth::<T, A>(self, old_cap, d.head.0);
            }
            @*/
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    //@ ens thread_token(currentThread) &*& *self |-> ?after &*& <VecDeque<T, A>>.own(currentThread, after) &*& after.len == d.len;
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ deque_own_geometry::<T, A>();
        //@ open_points_to(self);
        let /*@~mut@*/ target_cap = min_capacity.max(self.len);
        //@ close_points_to(self);

        // never shrink ZSTs
        if T::IS_ZST || {
            //@ let view = precreate_ref(self);
            //@ init_ref_readonly(view, 1/2);
            let capacity = self.capacity();
            //@ end_ref_readonly(view);
            capacity <= target_cap
        } {
            return;
        }
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ assert 0 < std::mem::size_of::<T>();
        //@ open <VecDeque<T, A>>.own(currentThread, d);
        //@ open buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ close buf_mem(currentThread, d.buf, id, p, cap, bytes);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let fraction = lifetime_token_trade(func_lft, 1, id.lft);

        // There are three cases of interest:
        //   All elements are out of desired bounds
        //   Elements are contiguous, and tail is out of desired bounds
        //   Elements are discontiguous
        //
        // At all other times, element positions are unaffected.

        // `head` and `len` are at most `isize::MAX` and `target_cap < self.capacity()`, so nothing can
        // overflow.
        //@ let capacity_view = precreate_ref(self);
        //@ init_ref_readonly(capacity_view, 1/2);
        let bounds = target_cap + 1..=self.capacity();
        //@ end_ref_readonly(capacity_view);
        //@ open_points_to(self);
        let tail = unsafe { index::wrapped_index_sum__VeriFast_wrapper(self.head, self.len) };
        let tail_outside = unsafe { range_contains__VeriFast_wrapper(bounds, tail) };
        // Used in the drop guard below.
        let old_head = self.head;
        let len = self.len;
        //@ close_points_to(self);

        if len == 0 {
            //@ open_points_to(self);
            self.head = WrappedIndex::zero();
            //@ close_points_to(self);
        } else if {
            //@ open_points_to(self);
            let head = self.head.as_index();
            //@ close_points_to(self);
            head
        } >= target_cap && tail_outside {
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
            unsafe {
                self.copy_nonoverlapping(
                    {
                        //@ open_points_to(self);
                        let head = self.head;
                        //@ close_points_to(self);
                        head
                    },
                    WrappedIndex::zero(),
                    {
                        //@ open_points_to(self);
                        let len = self.len;
                        //@ close_points_to(self);
                        len
                    },
                );
            }
            //@ open_points_to(self);
            self.head = WrappedIndex::zero();
            //@ close_points_to(self);
        } else if {
            //@ open_points_to(self);
            //@ close_points_to(&(*self).head);
            //@ let head_view = precreate_ref(&(*self).head);
            //@ init_ref_readonly(head_view, 1/2);
            //@ let target_view = precreate_ref(&target_cap);
            //@ init_ref_readonly(target_view, 1/2);
            let below = unsafe { index::index_lt_ref__VeriFast_wrapper(&self.head, &target_cap) };
            //@ end_ref_readonly(target_view);
            //@ end_ref_readonly(head_view);
            //@ open_points_to(&(*self).head);
            //@ close_points_to(self);
            below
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
            //@ open_points_to(self);
            let len = unsafe { index::wrapped_index_sum__VeriFast_wrapper(self.head, self.len) } - target_cap;
            //@ close_points_to(self);
            // SAFETY: head is < target_cap, so the index is wrapped
            unsafe {
                self.copy_nonoverlapping(
                    WrappedIndex::from_arbitrary_number(target_cap),
                    WrappedIndex::zero(),
                    len,
                );
            }
        } else if !{
            //@ let contiguous_view = precreate_ref(self);
            //@ init_ref_readonly(contiguous_view, 1/2);
            let contiguous = self.is_contiguous();
            //@ end_ref_readonly(contiguous_view);
            contiguous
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
            //@ let head_capacity_view = precreate_ref(self);
            //@ init_ref_readonly(head_capacity_view, 1/2);
            let capacity = self.capacity();
            //@ end_ref_readonly(head_capacity_view);
            //@ open_points_to(self);
            let head_len = capacity - self.head.as_index();
            //@ close_points_to(self);

            // head_len is at least one, so new_head will be < target_cap
            let new_head = WrappedIndex::from_arbitrary_number(target_cap - head_len);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                // can't use `copy_nonoverlapping()` here because the new and old
                // regions for the head might overlap.
                self.copy(
                    {
                        //@ open_points_to(self);
                        let head = self.head;
                        //@ close_points_to(self);
                        head
                    },
                    new_head,
                    head_len,
                );
            }
            //@ open_points_to(self);
            self.head = new_head;
            //@ close_points_to(self);
        }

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

        //@ assert *self |-> ?prepared;
        //@ assert prepared.head.0 == shrink_head(cap, target_cap, d.head.0, d.len);
        //@ open buf_mem(currentThread, d.buf, id, p, cap, ?copied);
        //@ assert copied == shrink_bytes::<T>(bytes, cap, target_cap, d.head.0, d.len);
        //@ lifetime_token_trade_back(fraction, id.lft);
        //@ deque_shrunk_ring::<T>(bytes, cap, target_cap, d.head.0, d.len);
        //@ u8s_at_lft__to_array_at_lft_(p, cap);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf);
        let guard = Guard { deque: self, old_head, target_cap };
        guard.deque.buf.shrink_to_fit(target_cap);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ assert *self |-> ?after;
        //@ let target = target_cap;
        //@ assert raw_vec::RawVec(currentThread, after.buf, id, ?base, target);
        //@ array_at_lft__to_u8s_at_lft_(base, target);
        //@ assert array_at_lft_(id.lft, base as *u8, target * std::mem::size_of::<T>(), ?kept);
        //@ open live_slots::<T>(currentThread, cap, d.head.0, d.len, bytes, ?values);
        //@ close live_slots::<T>(currentThread, target, after.head.0, after.len, kept, values);
        //@ close buf_mem(currentThread, after.buf, id, base, target, kept);
        //@ close <VecDeque<T, A>>.own(currentThread, after);

        // Don't drop the guard if we didn't unwind.
        unsafe { forget_guard__VeriFast_wrapper(guard) };

        debug_assert!(self.head < self.capacity() || self.capacity() == 0);
        debug_assert!(self.len <= self.capacity());
    }

    /// Reverts the deque back into a consistent state in case `shrink_to` failed.
    /// This is necessary to prevent UB if the backing allocator returns an error
    /// from `shrink` and `handle_alloc_error` subsequently unwinds (see #123369).
    ///
    /// `old_head` refers to the head index before `shrink_to` was called. `target_cap`
    /// is the capacity that it was trying to shrink to.
    #[safety::requires({
        let (cap, len, head) = (self.capacity(), self.len, self.head.as_index());
        let previous_head = old_head.as_index();
        let base = self.ptr().cast::<mem::MaybeUninit<T>>();
        !T::IS_ZST
            && target_cap < cap
            && len <= target_cap
            && previous_head < cap
            && head < cap
            && head == if len == 0 {
                0
            } else if len <= cap - previous_head {
                if previous_head >= target_cap { 0 } else { previous_head }
            } else {
                target_cap - (cap - previous_head)
            }
            && core::ub_checks::can_dereference(ptr::slice_from_raw_parts(base, cap))
            && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(base, cap))
    })]
    #[safety::ensures(|_| {
        let (cap, len, head) = (old(self.capacity()), old(self.len), old(self.head.as_index()));
        let target = old(target_cap);
        let expected_head = if head <= target - len {
            head
        } else {
            let head_len = target - head;
            let tail_len = len - head_len;
            if tail_len <= cmp::min(head_len, cap - target) { head } else { old(old_head.as_index()) }
        };
        self.capacity() == cap && self.len == len && self.ptr() == old(self.ptr())
            && self.head.as_index() == expected_head
    })]
    #[cfg_attr(kani, kani::modifies(&mut self.head, {
        let head = self.head.as_index();
        let (dst, count) = if T::IS_ZST || head <= target_cap - self.len {
            (0, 0)
        } else {
            let head_len = target_cap - head;
            let tail_len = self.len - head_len;
            if tail_len <= cmp::min(head_len, self.capacity() - target_cap) {
                (target_cap, tail_len)
            } else {
                (old_head.as_index(), head_len)
            }
        };
        self.writable_slots(dst, count)
    }))]
    unsafe fn abort_shrink(&mut self, old_head: WrappedIndex, target_cap: usize)
    /*@
    req *self |-> ?d &*&
        prepared_shrink(currentThread, d, old_head.0, target_cap, ?id, ?p, ?cap, ?before) &*& [?q]lifetime_token(id.lft);
    @*/
    /*@
    ens *self |-> ?after &*& after.buf == d.buf &*& after.len == d.len &*&
        after.head.0 == abort_head(cap, target_cap, d.head.0, d.len, old_head.0) &*& in_ring(after.head.0, cap) == true &*&
        buf_mem(currentThread, d.buf, id, p, cap,
            abort_bytes::<T>(shrink_bytes::<T>(before, cap, target_cap, old_head.0, d.len), cap, target_cap, d.head.0, d.len, old_head.0)) &*&
        [q]lifetime_token(id.lft);
    @*/
    //@ on_unwind_ens false;
    {
        //@ open prepared_shrink(currentThread, d, old_head.0, target_cap, id, p, cap, before);
        //@ open buf_mem(currentThread, d.buf, id, p, cap, ?prepared);
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ close buf_mem(currentThread, d.buf, id, p, cap, prepared);
        /*@
        if d.len != 0 && old_head.0 < target_cap && shrink_tail_outside(cap, target_cap, old_head.0, d.len) {
            let size = std::mem::size_of::<T>();
            let tail = old_head.0 + d.len - target_cap;
            mul_mono_l(0, tail, size);
            mul_mono_l(tail, target_cap, size);
            mul_mono_l(target_cap + tail, cap, size);
            copy_preserves_suffix(before, target_cap * size, 0, tail * size, target_cap * size);
            assert drop(target_cap * size, prepared) == drop(target_cap * size, before);
        }
        @*/
        // Moral equivalent of self.head + self.len <= target_cap. Won't overflow
        // because `self.len <= target_cap`.
        //@ open_points_to(self);
        //@ close_points_to(&(*self).head);
        //@ let head_ref = precreate_ref(&(*self).head);
        //@ init_ref_readonly(head_ref, 1/2);
        let fits = unsafe { index::index_le__VeriFast_wrapper(&self.head, target_cap, self.len) };
        //@ end_ref_readonly(head_ref);
        //@ open_points_to(&(*self).head);
        //@ close_points_to(self);
        if fits {
            // The deque's buffer is contiguous, so no need to copy anything around.
            return;
        }

        //@ open_points_to(self);
        // `shrink_to` already copied the head to fit into the new capacity, so this won't overflow.
        let head_len = target_cap - self.head.as_index();
        // `self.head > target_cap - self.len` => `self.len > target_cap - self.head =: head_len` so this must be positive.
        let tail_len = self.len - head_len;

        //@ close_points_to(self);
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let capacity = self.capacity();
        //@ end_ref_readonly(view);
        if tail_len <= cmp::min(head_len, capacity - target_cap) {
            // There's enough spare capacity to copy the tail to the back (because `tail_len < self.capacity() - target_cap`),
            // and copying the tail should be cheaper than copying the head (because `tail_len <= head_len`).

            // SAFETY: The old tail and the new tail can't overlap because the head slice lies
            // between them. The head slice ends at `target_cap`, so that's where we copy to.
            unsafe {
                self.copy_nonoverlapping(
                    WrappedIndex::zero(),
                    WrappedIndex::from_arbitrary_number(target_cap),
                    tail_len,
                );
            }
        } else {
            // Either there's not enough spare capacity to make the deque contiguous, or the head is shorter than the tail
            // (and therefore hopefully cheaper to copy).
            // ignore-tidy-undocumented-unsafe
            unsafe {
                // The old and the new head slice can overlap, so we can't use `copy_nonoverlapping` here.
                self.copy(
                    {
                        //@ open_points_to(self);
                        let prepared_head = self.head;
                        //@ close_points_to(self);
                        prepared_head
                    },
                    old_head,
                    head_len,
                );
                //@ open_points_to(self);
                self.head = old_head;
                //@ close_points_to(self);
            }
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    /*@
    ens thread_token(currentThread) &*& *self |-> ?after &*& <VecDeque<T, A>>.own(currentThread, after) &*&
        after.len == (if len < d.len { len } else { d.len });
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ open_points_to(self);
        if len >= self.len {
            //@ close_points_to(self);
            return;
        }
        //@ close_points_to(self);
        //@ close exists(true);

        {
            //@ let_lft 'slices = func_lft;
            let (front, back) = self.as_mut_slices/*@::<T, A, 'slices>@*/();
            //@ let t = currentThread;
            //@ let a = front as *[T];
            //@ let b = back as *[T];
            //@ open deque_slices_for_truncate(t, d, a, b);
            //@ assert raw_vec::RawVec(t, d.buf, ?id, ?p, ?cap);
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let token = lifetime_token_trade(func_lft, 1/4, id.lft);
            //@ let front_len = a.len();
            //@ let back_len = b.len();
            //@ let k = id.lft;

            // SAFETY: The split selects just the tail of the logical sequence.
            // Publish the shorter length before the first destructor runs.
            unsafe {
                if len > front.len() {
                    let begin = len - front.len();
                    //@ close exists(k);
                    let drop_back = slice_suffix__VeriFast_wrapper(back, begin);
                    //@ open_points_to(self);
                    self.len = len;
                    //@ close_points_to(self);
                    //@ deque_run_split(k, t, p, back_len, begin);
                    //@ open deque_run::<T>(k, t, p + begin, back_len - begin)();
                    //@ close_points_to_slice_at_lft(drop_back);
                    //@ open_points_to_at_lft(drop_back, token);
                    //@ assert *drop_back |-> ?values;
                    //@ close <[T]>.own(t, values);
                    ptr::drop_in_place(drop_back);
                    //@ close_points_to_at_lft_(drop_back);
                    //@ open_points_to_slice_at_lft_(drop_back);
                } else {
                    let drop_back = back as *mut _;
                    //@ close exists(k);
                    let drop_front = slice_suffix__VeriFast_wrapper(front, len);
                    //@ open_points_to(self);
                    self.len = len;
                    //@ close_points_to(self);

                    //@ deque_run_split(k, t, a as *T, front_len, len);
                    //@ open deque_run::<T>(k, t, a as *T + len, front_len - len)();
                    //@ close_points_to_slice_at_lft(drop_front);
                    //@ open_points_to_at_lft(drop_front, token);
                    //@ assert *drop_front |-> ?values;
                    //@ close <[T]>.own(t, values);

                    // Keep the back run in the guard until the front is dropped.
                    //@ let owner = dropper_thread::<T>(t);
                    //@ let scope = begin_lifetime();
                    //@ let guard_scope = lifetime_intersection(scope, func_lft);
                    //@ close_lifetime_intersection_token(1/4, scope, func_lft);
                    {
                        //@ let_lft 'guard = guard_scope;
                        //@ lifetime_inclusion_intersection(scope, func_lft);
                        //@ lifetime_intersection_symm(scope, func_lft);
                        //@ lifetime_inclusion_intersection(func_lft, scope);
                        //@ lifetime_inclusion_trans(guard_scope, func_lft, k);
                        //@ open deque_run::<T>(k, t, p, back_len)();
                        //@ assert array_at_lft(k, p, back_len, ?back_values);
                        /*@ {
                        if is_Send(typeid(T)) {
                            produce_type_interp::<T>();
                            foreach_send::<T>(t, owner, back_values);
                            leak type_interp::<T>();
                        }
                        } @*/
                        //@ close std::slice::slice_at_lft::<T>(k, owner, b)();
                        //@ borrow(scope, std::slice::slice_at_lft::<T>(k, owner, b));
                        //@ full_borrow_mono(scope, guard_scope, std::slice::slice_at_lft::<T>(k, owner, b));
                        //@ std::slice::slice_at_lft_to_full_borrow(guard_scope, k, owner, b);
                        drop_with_back_guard__VeriFast_wrapper/*@::<T, 'guard>@*/(drop_front, &mut *drop_back);
                        //@ close_points_to_at_lft_(drop_front);
                        //@ open_points_to_slice_at_lft_(drop_front);
                    }
                    //@ open_lifetime_intersection_token(1/4, scope, func_lft);
                    //@ merge_fractions lifetime_token(scope);
                    //@ merge_fractions lifetime_token(func_lft);
                    //@ end_lifetime(scope);
                    //@ borrow_end(scope, std::slice::slice_at_lft::<T>(k, owner, b));
                    //@ open std::slice::slice_at_lft::<T>(k, owner, b)();
                    //@ array_at_lft_to_array_at_lft_(p);
                    //@ leak foreach::<T>(_, own::<T>(owner));
                }
            }
            //@ lifetime_token_trade_back(token, k);
            //@ assert *self |-> ?after;
            //@ deque_restore_truncated(d, after, a, b);
        }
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
    pub fn allocator<'a>(&'a self) -> &'a A {
        unsafe { allocator_ref__VeriFast_wrapper(&self.buf) }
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
    req [?f](*self |-> ?d) &*& in_ring(d.head.0, deque_cap(d)) == true &*&
        0 <= d.len &*& d.len <= deque_cap(d) &*& deque_cap(d) <= usize::MAX &*&
        pointer_within_limits(deque_base(d)) == true &*& pointer_within_limits(deque_base(d) + deque_cap(d)) == true;
    @*/
    /*@
    ens [f](*self |-> d) &*& result.0.len() == first_run(d.head.0, d.len, deque_cap(d)) &*&
        result.1.len() == d.len - result.0.len() &*&
        result.0 as *T == deque_base(d) + first_start(d.head.0, d.len) &*& result.1 as *T == deque_base(d) &*&
        strip_pointer_metadata(result.0 as pointer) as *T == deque_base(d) + first_start(d.head.0, d.len) &*&
        strip_pointer_metadata(result.1 as pointer) as *T == deque_base(d);
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof {
        deque_share_runs('a, _t, self);
        open exists(?d);
        assert [?q]lifetime_token('a);
        let f = open_frac_borrow('a, mk_points_to::<VecDeque<T, A>>(self, d), q);
        open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        let result = call();
        std::slice::close_shared_slice_pair::<'a, T>(_t, result.0, result.1);
        close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
    } @*/
    {
        //@ let ranges_view = precreate_ref(self);
        //@ init_ref_readonly(ranges_view, 1/2);
        let (a_range, b_range) = unsafe { (&*(self as *const Self)).slice_ranges({
            //@ close <std::ops::RangeFull>.own(currentThread, std::ops::RangeFull {});
            ..
        }, {
            //@ open_points_to(self);
            let len = self.len;
            //@ close_points_to(self, f/2);
            len
        }) };
        //@ end_ref_readonly(ranges_view);
        //@ open exists::<std::ops::Range<usize>>(?bounds);
        //@ assert bounds.start == 0 && bounds.end == d.len;
        //@ if d.len == 0 {} else {}
        //@ assert a_range.start == first_start(d.head.0, d.len);
        //@ assert a_range.end - a_range.start == first_run(d.head.0, d.len, deque_cap(d));
        //@ assert b_range.end - b_range.start == d.len - first_run(d.head.0, d.len, deque_cap(d));
        // SAFETY: The ranges are the two initialized runs.
        unsafe {
            (&*{
                //@ let a_view = precreate_ref(self);
                //@ init_ref_readonly(a_view, 1/2);
                let raw_first = (&*(self as *const Self)).buffer_range(a_range);
                //@ end_ref_readonly(a_view);
                raw_first
            }, &*{
                //@ let b_view = precreate_ref(self);
                //@ init_ref_readonly(b_view, 1/2);
                let raw_second = (&*(self as *const Self)).buffer_range(b_range);
                //@ end_ref_readonly(b_view);
                //@ assert b_range.start == 0;
                //@ deque_pointer_zero(deque_base(d));
                raw_second
            })
        }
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
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        exists(?raw) &*& if raw {
            *self |-> ?snapshot &*& <VecDeque<T, A>>.own(currentThread, snapshot) &*&
            ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& *self |-> snapshot &*&
                deque_slices_for_truncate(currentThread, snapshot, result.0, result.1)
        } else {
            full_borrow('a, <VecDeque<T, A>>.full_borrow_content(currentThread, self)) &*&
            ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& <(&'a mut [T], &'a mut [T])>.own(currentThread, result)
        };
    @*/
    //@ ens true;
    //@ on_unwind_ens false;
    /*@ safety_proof { close exists(false); call(); } @*/
    {
        //@ let deque = <VecDeque<T, A>>.full_borrow_content(currentThread, self);
        //@ open exists(raw);
        /*@ {
        if !raw {
            deque_borrow_outlives_allocator('a, currentThread, self);
            open_full_borrow_strong_('a, deque);
            open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(currentThread, self)();
            open_points_to(&(*self).head);
            open_points_to(&(*self).buf);
            close_points_to(self);
        }
        } @*/
        //@ assert *self |-> ?d;
        //@ deque_own_geometry::<T, A>();
        //@ let ranges_view = precreate_ref(self);
        //@ init_ref_readonly(ranges_view, 1/2);
        let (a_range, b_range) = unsafe { (&*(self as *const Self)).slice_ranges({
            //@ close <std::ops::RangeFull>.own(currentThread, std::ops::RangeFull {});
            ..
        }, {
            //@ open_points_to(self);
            let len = self.len;
            //@ close_points_to(self, 1/2);
            len
        }) };
        //@ end_ref_readonly(ranges_view);
        //@ open exists::<std::ops::Range<usize>>(?bounds);
        //@ assert bounds.start == 0 && bounds.end == d.len;
        //@ if d.len == 0 {} else {}
        //@ assert a_range.start == first_start(d.head.0, d.len);
        //@ assert a_range.end - a_range.start == first_run(d.head.0, d.len, deque_cap(d));
        //@ assert b_range.end - b_range.start == d.len - first_run(d.head.0, d.len, deque_cap(d));
        //@ deque_open_runs::<T, A>();
        //@ assert raw_vec::RawVec(currentThread, d.buf, ?id, ?p, ?cap);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        // SAFETY: `slice_ranges` always returns valid ranges into
        // the physical buffer.
        unsafe {
            (&mut *{
                //@ let a_view = precreate_ref(self);
                //@ init_ref_readonly(a_view, 1/2);
                let raw_first = (&*(self as *const Self)).buffer_range(a_range);
                //@ end_ref_readonly(a_view);
                //@ close exists::<*[T]>(raw_first);
                raw_first
            }, &mut *{
                //@ let b_view = precreate_ref(self);
                //@ init_ref_readonly(b_view, 1/2);
                let raw_second = (&*(self as *const Self)).buffer_range(b_range);
                //@ end_ref_readonly(b_view);
                /*@ {
                let t = currentThread;
                let start = first_start(d.head.0, d.len);
                let front = first_run(d.head.0, d.len, cap);
                let back = d.len - front;
                open exists::<*[T]>(?a);
                let b = raw_second;
                let first = std::slice::slice_at_lft::<T>(id.lft, t, a);
                let second = std::slice::slice_at_lft::<T>(id.lft, t, b);
                if raw {
                    close deque_slices_for_truncate(t, d, a, b);
                } else {
                {
                    pred Frame() = *self |-> d &*& raw_vec::RawVec(t, d.buf, id, p, cap) &*&
                        deque_spare(id.lft, p, start, front, back, cap) &*&
                        strip_pointer_metadata(a as pointer) as *T == p + start &*& a.len() == front &*&
                        strip_pointer_metadata(b as pointer) as *T == p &*& b.len() == back;
                    produce_lem_ptr_chunk restore_full_borrow_(Frame, sep(first, second), deque)() {
                        open Frame();
                        open sep(first, second)();
                        open std::slice::slice_at_lft::<T>(id.lft, t, a)();
                        assert array_at_lft::<T>(id.lft, strip_pointer_metadata(a as pointer) as *T, a.len(), ?left);
                        assert foreach(left, own::<T>(t));
                        close deque_run::<T>(id.lft, t, p + start, front)();
                        open std::slice::slice_at_lft::<T>(id.lft, t, b)();
                        close deque_run::<T>(id.lft, t, p, back)();
                        deque_close_runs(d, start, front, back);
                        open_points_to(self);
                        close_points_to(&(*self).head);
                        close_points_to(&(*self).buf);
                        close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
                    } {
                        open deque_run::<T>(id.lft, t, p + start, front)();
                        close std::slice::slice_at_lft::<T>(id.lft, t, a)();
                        open deque_run::<T>(id.lft, t, p, back)();
                        close std::slice::slice_at_lft::<T>(id.lft, t, b)();
                        close sep(first, second)();
                        close Frame();
                        close_full_borrow_strong_();
                    }
                }
                full_borrow_split('a, first, second);
                lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
                std::slice::slice_at_lft_to_full_borrow('a, id.lft, t, a);
                std::slice::slice_at_lft_to_full_borrow('a, id.lft, t, b);
                std::slice::close_mut_slice_pair::<'a, T>(t, std_tuple_2_::<&'a mut [T], &'a mut [T]> { 0: a as &'a mut [T], 1: b as &'a mut [T] });
                }
                } @*/
                raw_second
            })
        }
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
    //@ req [?f](*self |-> ?d);
    //@ ens [f](*self |-> d) &*& result == d.len;
    //@ on_unwind_ens false;
    /*@ safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        open exists(?d);
        assert [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_points_to::<VecDeque<T, A>>(self, d), q);
        open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        call();
        close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
    } @*/
    {
        let result = self.len;
        result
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
    //@ req [?f](*self |-> ?d);
    //@ ens [f](*self |-> d) &*& result == (d.len == 0);
    //@ on_unwind_ens false;
    /*@ safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        open exists(?d);
        assert [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_points_to::<VecDeque<T, A>>(self, d), q);
        open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        call();
        close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
    } @*/
    {
        let result = self.len == 0;
        result
    }

    /// Given a range into the logical buffer of the deque, this function
    /// return two ranges into the physical buffer that correspond to
    /// the given range. The `len` parameter should usually just be `self.len`;
    /// the reason it's passed explicitly is that if the deque is wrapped in
    /// a `Drain`, then `self.len` is not actually the length of the deque.
    ///
    /// # Safety
    ///
    /// This proof entry point takes a logical length at most the capacity.
    /// The caller must still establish initialization before dereferencing a range.
    unsafe fn slice_ranges<R>(&self, range: R, len: usize) -> (Range<usize>, Range<usize>)
    where
        R: RangeBounds<usize>,
    /*@
    req [?f](*self |-> ?d) &*& <R>.own(currentThread, range) &*&
        in_ring(d.head.0, deque_cap(d)) == true &*& 0 <= len &*& len <= deque_cap(d) &*& deque_cap(d) <= usize::MAX;
    @*/
    /*@
    ens [f](*self |-> d) &*&
        exists::<std::ops::Range<usize>>(?bounds) &*& 0 <= bounds.start &*& bounds.start <= bounds.end &*& bounds.end <= len &*&
        (if typeid(R) == typeid(std::ops::RangeFull) { bounds.start == 0 && bounds.end == len } else { true }) &*&
        (if typeid(R) == typeid(std::ops::Range<usize>) {
            if 0 <= std::ops::deque_normalized_range(range).start && std::ops::deque_normalized_range(range).start <= std::ops::deque_normalized_range(range).end && std::ops::deque_normalized_range(range).end <= len {
                bounds == std::ops::deque_normalized_range(range)
            } else { true }
        } else { true }) &*&
        result.0.start == slice_first_start(d.head.0, bounds.start, bounds.end, deque_cap(d)) &*&
        result.0.end == result.0.start + first_run(result.0.start, bounds.end - bounds.start, deque_cap(d)) &*&
        result.1.start == 0 &*& result.1.end == bounds.end - bounds.start - (result.0.end - result.0.start);
    @*/
    //@ on_unwind_ens false;
    {
        let Range { start, end } = unsafe { slice_range__VeriFast_wrapper(range, len) };
        //@ close exists(std::ops::Range::<usize> { start: start, end: end });
        //@ let cap = deque_cap(d);
        let len = end - start;

        if len == 0 {
            (0..0, 0..0)
        } else {
            // `slice::range` guarantees that `start <= end <= len`.
            // because `len != 0`, we know that `start < end`, so `start < len`
            // and the indexing is valid.
            //@ let index_view = precreate_ref(self);
            //@ init_ref_readonly(index_view, 1/2);
            let wrapped_start = unsafe { &*(self as *const Self) }.to_wrapped_index(start);
            //@ end_ref_readonly(index_view);
            //@ assert wrapped_start.0 == slice_first_start(d.head.0, start, end, cap);

            // The wrapped index is at most the capacity, so subtraction is in bounds.
            //@ let cap_view = precreate_ref(self);
            //@ init_ref_readonly(cap_view, 1/2);
            let head_len = unsafe { &*(self as *const Self) }.capacity() - wrapped_start.as_index();
            //@ end_ref_readonly(cap_view);

            if head_len >= len {
                // we know that `len + wrapped_start <= self.capacity <= usize::MAX`, so this addition can't overflow
                (wrapped_start.as_index()..unsafe {
                    index::wrapped_index_sum__VeriFast_wrapper(wrapped_start, len)
                }, 0..0)
            } else {
                // can't overflow because of the if condition
                let tail_len = len - head_len;
                (wrapped_start.as_index()..{
                    //@ let tail_view = precreate_ref(self);
                    //@ init_ref_readonly(tail_view, 1/2);
                    let capacity = unsafe { &*(self as *const Self) }.capacity();
                    //@ end_ref_readonly(tail_view);
                    capacity
                }, 0..tail_len)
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
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        [_]VecDeque_share::<T, A>('a, currentThread, self) &*& <R>.own(currentThread, range);
    @*/
    //@ ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& <collections::vec_deque::iter::Iter<'a, T>>.own(currentThread, result);
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ deque_share_runs('a, currentThread, self);
        //@ open exists(?d);
        //@ let f = open_frac_borrow('a, mk_points_to::<VecDeque<T, A>>(self, d), q);
        //@ open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        //@ let ranges_view = precreate_ref(self);
        //@ init_ref_readonly(ranges_view, 1/2);
        let (a_range, b_range) = unsafe { (&*(self as *const Self)).slice_ranges(range, {
            //@ open_points_to(self);
            let len = self.len;
            //@ close_points_to(self, f/2);
            len
        }) };
        //@ end_ref_readonly(ranges_view);
        //@ open exists::<std::ops::Range<usize>>(?bounds);
        //@ close deque_shared_runs('a, currentThread, d);
        //@ deque_share_selected('a, currentThread, d, bounds, a_range, b_range);
        // SAFETY: The ranges returned by `slice_ranges`
        // are valid ranges into the physical buffer, so
        // it's ok to pass them to `buffer_range` and
        // dereference the result.
        let (a, b) = unsafe {
            (&*{
                //@ let a_view = precreate_ref(self);
                //@ init_ref_readonly(a_view, 1/2);
                let raw = (&*(self as *const Self)).buffer_range(a_range);
                //@ end_ref_readonly(a_view);
                raw
            }, &*{
                //@ let b_view = precreate_ref(self);
                //@ init_ref_readonly(b_view, 1/2);
                let raw = (&*(self as *const Self)).buffer_range(b_range);
                //@ end_ref_readonly(b_view);
                //@ deque_pointer_zero(deque_base(d));
                //@ close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
                //@ close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
                raw
            })
        };

        unsafe {
            Iter::new/*@::<'a, T>@*/(
                slice_iter__VeriFast_wrapper/*@::<T, 'a>@*/(a),
                slice_iter__VeriFast_wrapper/*@::<T, 'a>@*/(b),
            )
        }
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
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(currentThread, self)) &*& <R>.own(currentThread, range);
    @*/
    //@ ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& <collections::vec_deque::iter_mut::IterMut<'a, T>>.own(currentThread, result);
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let t = currentThread;
        //@ let deque = <VecDeque<T, A>>.full_borrow_content(t, self);
        //@ deque_borrow_outlives_allocator('a, t, self);
        //@ open_full_borrow_strong_('a, deque);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).head);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ assert *self |-> ?d;
        //@ deque_own_geometry::<T, A>();
        //@ let ranges_view = precreate_ref(self);
        //@ init_ref_readonly(ranges_view, 1/2);
        let (a_range, b_range) = unsafe { (&*(self as *const Self)).slice_ranges(range, {
            //@ open_points_to(self);
            let len = self.len;
            //@ close_points_to(self, 1/2);
            len
        }) };
        //@ end_ref_readonly(ranges_view);
        //@ open exists::<std::ops::Range<usize>>(?bounds);
        //@ deque_open_runs::<T, A>();
        //@ assert raw_vec::RawVec(t, d.buf, ?id, ?p, ?cap);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ let selected_first = a_range;
        //@ let selected_second = b_range;
        let (a, b) =
            // SAFETY: The ranges returned by `slice_ranges`
            // are valid ranges into the physical buffer, so
            // it's ok to pass them to `buffer_range` and
            // dereference the result.
            unsafe {
                (&mut *{
                    //@ let a_view = precreate_ref(self);
                    //@ init_ref_readonly(a_view, 1/2);
                    let raw = (&*(self as *const Self)).buffer_range(a_range);
                    //@ end_ref_readonly(a_view);
                    //@ close exists::<*[T]>(raw);
                    raw
                }, &mut *{
                    //@ let b_view = precreate_ref(self);
                    //@ init_ref_readonly(b_view, 1/2);
                    let raw_second = (&*(self as *const Self)).buffer_range(b_range);
                    //@ end_ref_readonly(b_view);
                    //@ assert raw_second.len() == selected_second.end - selected_second.start;
                    /*@ {
                        open exists::<*[T]>(?first_raw);
                        let start = first_start(d.head.0, d.len);
                        let front = first_run(d.head.0, d.len, cap);
                        let back = d.len - front;
                        let from_front = bounds.start != bounds.end && bounds.start < front;
                        let offset = selected_first.start;
                        let n = selected_first.end - offset;
                        let m = selected_second.end;
                        if std::mem::size_of::<T>() != 0 { deque_range_layout(d, bounds, selected_first, selected_second); }
                        deque_pointer_zero(p);
                        assert selected_second.start == 0;
                        assert strip_pointer_metadata(raw_second as pointer) as *T == p;
                        assert raw_second.len() == m;
                        deque_cut_selected(id.lft, t, p, start, front, back, offset, n, m, from_front);
                        let first = std::slice::slice_at_lft::<T>(id.lft, t, first_raw);
                        let second = std::slice::slice_at_lft::<T>(id.lft, t, raw_second);
                        {
                            pred Frame() = *self |-> d &*& raw_vec::RawVec(t, d.buf, id, p, cap) &*&
                                deque_spare(id.lft, p, start, front, back, cap) &*&
                                deque_range_remainder(id.lft, t, p, start, front, back, offset, n, m, from_front);
                            produce_lem_ptr_chunk restore_full_borrow_(Frame, sep(first, second), deque)() {
                                open Frame();
                                open sep(first, second)();
                                open std::slice::slice_at_lft::<T>(id.lft, t, first_raw)();
                                close deque_run::<T>(id.lft, t, p + offset, n)();
                                open std::slice::slice_at_lft::<T>(id.lft, t, raw_second)();
                                close deque_run::<T>(id.lft, t, p, m)();
                                deque_join_selected(id.lft, t, p, start, front, back, offset, n, m, from_front);
                                deque_close_runs(d, start, front, back);
                                open_points_to(self);
                                close_points_to(&(*self).head);
                                close_points_to(&(*self).buf);
                                close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
                            } {
                                open deque_run::<T>(id.lft, t, p + offset, n)();
                                close std::slice::slice_at_lft::<T>(id.lft, t, first_raw)();
                                open deque_run::<T>(id.lft, t, p, m)();
                                close std::slice::slice_at_lft::<T>(id.lft, t, raw_second)();
                                close sep(first, second)();
                                close Frame();
                                close_full_borrow_strong_();
                            }
                        }
                        full_borrow_split('a, first, second);
                        lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
                        std::slice::slice_at_lft_to_full_borrow('a, id.lft, t, first_raw);
                        std::slice::slice_at_lft_to_full_borrow('a, id.lft, t, raw_second);
                    } @*/
                    raw_second
                })
            };

        unsafe {
            IterMut::new/*@::<'a, T>@*/(
                slice_iter_mut__VeriFast_wrapper/*@::<T, 'a>@*/(a),
                slice_iter_mut__VeriFast_wrapper/*@::<T, 'a>@*/(b),
            )
        }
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
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(currentThread, self)) &*& <R>.own(currentThread, range);
    @*/
    //@ ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& <collections::vec_deque::drain::Drain<'a, T, A>>.own(currentThread, result);
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        // Memory safety
        //
        // When the Drain is first created, the source deque is shortened to
        // make sure no uninitialized or moved-from elements are accessible at
        // all if the Drain's destructor never gets to run.
        //
        // Drain will ptr::read out the values to remove.
        // When finished, the remaining data will be copied back to cover the hole,
        // and the head/tail values will be restored correctly.
        //
        //@ let t = currentThread;
        //@ let whole = <VecDeque<T, A>>.full_borrow_content(t, self);
        //@ deque_borrow_outlives_allocator('a, t, self);
        //@ open_full_borrow_strong_('a, whole);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).head);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ open_points_to(self);
        let len = self.len;
        //@ close_points_to(self);
        let Range { start, end } = unsafe { slice_range__VeriFast_wrapper(range, len) };
        let drain_start = start;
        let drain_len = end - start;

        // The deque's elements are parted into three segments:
        // * 0  -> drain_start
        // * drain_start -> drain_start+drain_len
        // * drain_start+drain_len -> self.len
        //
        // H = self.head; T = self.head+self.len; t = drain_start+drain_len; h = drain_head
        //
        // We store drain_start as self.len, and drain_len and self.len as
        // drain_len and orig_len respectively on the Drain. This also
        // truncates the effective array such that if the Drain is leaked, we
        // have forgotten about the potentially moved values after the start of
        // the drain.
        //
        //        H   h   t   T
        // [. . . o o x x o o . . .]
        //
        // "forget" about the values after the start of the drain until after
        // the drain is complete and the Drain destructor is run.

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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    //@ ens thread_token(currentThread) &*& *self |-> ?updated &*& <VecDeque<T, A>>.own(currentThread, updated) &*& <std::option::Option<T>>.own(currentThread, result);
    //@ on_unwind_ens false;
    {
        //@ deque_own_geometry::<T, A>();
        //@ let empty_view = precreate_ref(self);
        //@ init_ref_readonly(empty_view, 1/2);
        let empty = self.is_empty();
        //@ end_ref_readonly(empty_view);
        let popped = if empty {
            None
        } else {
            //@ open_points_to(self);
            let old_head = self.head;
            //@ close_points_to(self);
            //@ deque_open_slot::<T, A>(d.head.0);
            //@ assert raw_vec::RawVec(currentThread, d.buf, ?id, ?p, ?cap);
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ let index_view = precreate_ref(self);
            //@ init_ref_readonly(index_view, 1/2);
            let next = self.to_wrapped_index(1);
            //@ end_ref_readonly(index_view);
            //@ open_points_to(self);
            self.head = next;
            self.len -= 1;
            //@ close_points_to(self);
            //@ assert *self |-> ?after;
            //@ assert array_at_lft_(id.lft, p, d.head.0, ?prefix);
            //@ assert array_at_lft_(id.lft, p + (d.head.0 + 1), cap - d.head.0 - 1, ?suffix);
            //@ open partial_ring(currentThread, id.lft, p + d.head.0, d.len, ?values, ?state);
            //@ let slots = append(prefix, cons(state, suffix));
            //@ ring_pop_front(slots, cap, d.head.0, d.len);
            //@ nth_append_r(prefix, cons(state, suffix), 0);
            //@ open foreach(values, own::<T>(currentThread));
            //@ assert values == cons(?value, ?rest);
            //@ open own::<T>(currentThread)(value);
            //@ assert state == some(value);
            //@ close points_to_at_lft(id.lft, p + d.head.0, value);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let storage_fraction = lifetime_token_trade(func_lft, 1, id.lft);
            //@ let capacity_view = precreate_ref(self);
            //@ init_ref_readonly(capacity_view, 1/2);
            // ignore-tidy-undocumented-unsafe
            let removed = unsafe {
                //@ open_points_to(self);
                let len = self.len;
                //@ close_points_to(self, 1/2);
                let capacity = self.capacity();
                //@ end_ref_readonly(capacity_view);
                core::hint::assert_unchecked(len < capacity);
                self.buffer_read(old_head)
            };
            //@ lifetime_token_trade_back(storage_fraction, id.lft);
            //@ open points_to_at_lft(id.lft, p + d.head.0, value);
            //@ close partial_ring(currentThread, id.lft, p + d.head.0, after.len, rest, some(value));
            //@ deque_close_slot::<T, A>(after, d.head.0);
            Some(removed)
        };
        //@ close <std::option::Option<T>>.own(currentThread, popped);
        popped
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    //@ ens thread_token(currentThread) &*& *self |-> ?updated &*& <VecDeque<T, A>>.own(currentThread, updated) &*& <std::option::Option<T>>.own(currentThread, result);
    //@ on_unwind_ens false;
    {
        //@ deque_own_geometry::<T, A>();
        //@ let empty_view = precreate_ref(self);
        //@ init_ref_readonly(empty_view, 1/2);
        let empty = self.is_empty();
        //@ end_ref_readonly(empty_view);
        let popped = if empty {
            None
        } else {
            //@ let off = wrap_once(d.head.0 + d.len - 1, deque_cap(d));
            //@ deque_open_slot::<T, A>(off);
            //@ assert raw_vec::RawVec(currentThread, d.buf, ?id, ?p, ?cap);
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ assert array_at_lft_(id.lft, p, off, ?prefix);
            //@ assert array_at_lft_(id.lft, p + (off + 1), cap - off - 1, ?suffix);
            //@ open partial_ring(currentThread, id.lft, p + off, d.len, ?values, ?state);
            //@ let slots = append(prefix, cons(state, suffix));
            //@ ring_pop_back(slots, cap, d.head.0, d.len);
            //@ nth_append_r(prefix, cons(state, suffix), 0);
            //@ let kept = ring_segments(slots, cap, d.head.0, d.len - 1);
            //@ cut_map(some, values, d.len - 1);
            //@ take_append_l(d.len - 1, kept, [state]);
            //@ drop_append(d.len - 1, kept, [state]);
            //@ let tail = drop(d.len - 1, values);
            /*@
            match tail {
                nil => {}
                cons(v, rest) => { match rest { nil => {} cons(x, xs) => {} } }
            }
            @*/
            //@ assert tail == cons(?value, nil);
            //@ assert state == some(value);
            //@ foreach_split(values, own::<T>(currentThread), d.len - 1);
            //@ open foreach(tail, own::<T>(currentThread));
            //@ open foreach(nil, own::<T>(currentThread));
            //@ open own::<T>(currentThread)(value);
            //@ close points_to_at_lft(id.lft, p + off, value);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let storage_fraction = lifetime_token_trade(func_lft, 1, id.lft);
            //@ open_points_to(self);
            self.len -= 1;
            let len = self.len;
            //@ close_points_to(self);
            //@ assert *self |-> ?after;
            //@ let capacity_view = precreate_ref(self);
            //@ init_ref_readonly(capacity_view, 1/2);
            // ignore-tidy-undocumented-unsafe
            let removed = unsafe {
                let capacity = self.capacity();
                //@ end_ref_readonly(capacity_view);
                core::hint::assert_unchecked(len < capacity);
                self.buffer_read({
                    //@ let index_view = precreate_ref(self);
                    //@ init_ref_readonly(index_view, 1/2);
                    let index = self.to_wrapped_index({
                        //@ open_points_to(self);
                        let len = self.len;
                        //@ close_points_to(self, 1/2);
                        len
                    });
                    //@ end_ref_readonly(index_view);
                    //@ if std::mem::size_of::<T>() != 0 { assert index.0 == off; }
                    index
                })
            };
            //@ lifetime_token_trade_back(storage_fraction, id.lft);
            //@ open points_to_at_lft(id.lft, p + off, value);
            //@ close partial_ring(currentThread, id.lft, p + off, after.len, take(after.len, values), some(value));
            //@ deque_close_slot::<T, A>(after, off);
            Some(removed)
        };
        //@ close <std::option::Option<T>>.own(currentThread, popped);
        popped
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d) &*& <T>.own(currentThread, value);
    //@ ens thread_token(currentThread) &*& *self |-> ?out &*& <VecDeque<T, A>>.own(currentThread, out);
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let scope = begin_lifetime();
        //@ let deque = <VecDeque<T, A>>.full_borrow_content(currentThread, self);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).head);
        //@ close_points_to(&(*self).buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(currentThread, self)();
        //@ borrow(scope, deque);
        {
            //@ let_lft 'a = scope;
            let inserted = self.push_front_mut/*@::<T, A, 'a>@*/(value);
            //@ leak full_borrow(scope, <T>.full_borrow_content(currentThread, inserted));
        }
        //@ end_lifetime(scope);
        //@ borrow_end(scope, deque);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(currentThread, self)();
        //@ open_points_to(&(*self).head);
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
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(currentThread, self)) &*& <T>.own(currentThread, value);
    @*/
    //@ ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& full_borrow('a, <T>.full_borrow_content(currentThread, result));
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let deque = <VecDeque<T, A>>.full_borrow_content(currentThread, self);
        //@ deque_borrow_outlives_allocator('a, currentThread, self);
        //@ open_full_borrow_strong_('a, deque);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(currentThread, self)();
        //@ open_points_to(&(*self).head);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ let full_view = precreate_ref(self);
        //@ init_ref_readonly(full_view, 1/2);
        let full = self.is_full();
        //@ end_ref_readonly(full_view);
        if full {
            self.grow();
        }

        //@ assert *self |-> ?d;
        //@ deque_own_geometry::<T, A>();
        //@ let cap = deque_cap(d);
        //@ let off = if d.head.0 == 0 { cap - 1 } else { d.head.0 - 1 };
        //@ let index_view = precreate_ref(self);
        //@ init_ref_readonly(index_view, 1/2);
        let head = self.wrap_sub({
            //@ open_points_to(self);
            let head = self.head;
            //@ close_points_to(self, 1/2);
            head
        }, 1);
        //@ end_ref_readonly(index_view);
        //@ assert head.0 < cap;
        //@ deque_open_slot::<T, A>(off);
        //@ assert raw_vec::RawVec(currentThread, d.buf, ?id, ?p, cap);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ assert array_at_lft_(id.lft, p, off, ?prefix);
        //@ assert array_at_lft_(id.lft, p + (off + 1), cap - off - 1, ?suffix);
        //@ open partial_ring(currentThread, id.lft, p + off, d.len, ?values, ?previous);
        //@ open_points_to(self);
        self.head = head;
        self.len += 1;
        //@ close_points_to(self);
        //@ assert *self |-> ?after;
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let storage_fraction = lifetime_token_trade(func_lft, 1, id.lft);
        // SAFETY: We know that self.head is within range of the deque.
        //@ close exists(false);
        let written = unsafe { self.buffer_write({
            //@ open_points_to(self);
            let head = self.head;
            //@ close_points_to(self);
            //@ raw_vec::RawVec_inv::<T, A>();
            //@ assert p + head.0 == p + off;
            head
        }, value) };
        //@ let slot = p + off;
        //@ assert written == slot;
        //@ close_points_to_at_lft(written);
        //@ lifetime_token_trade_back(storage_fraction, id.lft);
        //@ close full_borrow_content_at_lft::<T>(id.lft, currentThread, slot)();
        //@ let t = currentThread;
        /*@
        {
            pred Rest() =
                *self |-> after &*& raw_vec::RawVec(t, after.buf, id, p, cap) &*&
                array_at_lft_(id.lft, p, off, prefix) &*&
                array_at_lft_(id.lft, p + (off + 1), cap - off - 1, suffix) &*&
                foreach(values, own::<T>(t));
            let borrowed = full_borrow_content_at_lft::<T>(id.lft, t, slot);
            close Rest();
            produce_lem_ptr_chunk restore_full_borrow_(Rest, borrowed, deque)() {
                open Rest();
                deque_restore_insert::<T, A>(d, after, off, previous, true);
                open_points_to(self);
                close_points_to(&(*self).head);
                close_points_to(&(*self).buf);
                close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
            } {
                close_full_borrow_strong_();
            }
        }
        @*/
        //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
        //@ full_borrow_at_lft_to_full_borrow('a, id.lft, currentThread, slot);
        written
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d) &*& <T>.own(currentThread, value);
    //@ ens thread_token(currentThread) &*& *self |-> ?out &*& <VecDeque<T, A>>.own(currentThread, out);
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let scope = begin_lifetime();
        //@ let deque = <VecDeque<T, A>>.full_borrow_content(currentThread, self);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).head);
        //@ close_points_to(&(*self).buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(currentThread, self)();
        //@ borrow(scope, deque);
        {
            //@ let_lft 'a = scope;
            let inserted = self.push_back_mut/*@::<T, A, 'a>@*/(value);
            //@ leak full_borrow(scope, <T>.full_borrow_content(currentThread, inserted));
        }
        //@ end_lifetime(scope);
        //@ borrow_end(scope, deque);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(currentThread, self)();
        //@ open_points_to(&(*self).head);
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
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(currentThread, self)) &*& <T>.own(currentThread, value);
    @*/
    //@ ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& full_borrow('a, <T>.full_borrow_content(currentThread, result));
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let deque = <VecDeque<T, A>>.full_borrow_content(currentThread, self);
        //@ deque_borrow_outlives_allocator('a, currentThread, self);
        //@ open_full_borrow_strong_('a, deque);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(currentThread, self)();
        //@ open_points_to(&(*self).head);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ let full_view = precreate_ref(self);
        //@ init_ref_readonly(full_view, 1/2);
        let full = self.is_full();
        //@ end_ref_readonly(full_view);
        if full {
            self.grow();
        }

        //@ assert *self |-> ?d;
        //@ deque_own_geometry::<T, A>();
        //@ let cap = deque_cap(d);
        // The physical pointer ignores this index for a zero-sized element.
        //@ let off = wrap_once(d.head.0 + d.len, cap);
        //@ deque_open_slot::<T, A>(off);
        //@ assert raw_vec::RawVec(currentThread, d.buf, ?id, ?p, cap);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ assert array_at_lft_(id.lft, p, off, ?prefix);
        //@ assert array_at_lft_(id.lft, p + (off + 1), cap - off - 1, ?suffix);
        //@ open partial_ring(currentThread, id.lft, p + off, d.len, ?values, ?previous);
        //@ open_points_to(self);
        let len = self.len;
        self.len += 1;
        //@ close_points_to(self);
        //@ assert *self |-> ?after;
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let storage_fraction = lifetime_token_trade(func_lft, 1, id.lft);
        // ignore-tidy-undocumented-unsafe
        //@ close exists(false);
        let written = unsafe { self.buffer_write({
            //@ let index_view = precreate_ref(self);
            //@ init_ref_readonly(index_view, 1/2);
            let index = self.to_wrapped_index(len);
            //@ end_ref_readonly(index_view);
            //@ raw_vec::RawVec_inv::<T, A>();
            //@ assert p + index.0 == p + off;
            index
        }, value) };
        //@ let slot = p + off;
        //@ assert written == slot;
        //@ close_points_to_at_lft(written);
        //@ lifetime_token_trade_back(storage_fraction, id.lft);
        //@ close full_borrow_content_at_lft::<T>(id.lft, currentThread, slot)();
        //@ let t = currentThread;
        /*@
        {
            pred Rest() =
                *self |-> after &*& raw_vec::RawVec(t, after.buf, id, p, cap) &*&
                array_at_lft_(id.lft, p, off, prefix) &*&
                array_at_lft_(id.lft, p + (off + 1), cap - off - 1, suffix) &*&
                foreach(values, own::<T>(t));
            let borrowed = full_borrow_content_at_lft::<T>(id.lft, t, slot);
            close Rest();
            produce_lem_ptr_chunk restore_full_borrow_(Rest, borrowed, deque)() {
                open Rest();
                deque_restore_insert::<T, A>(d, after, off, previous, false);
                open_points_to(self);
                close_points_to(&(*self).head);
                close_points_to(&(*self).buf);
                close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
            } {
                close_full_borrow_strong_();
            }
        }
        @*/
        //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
        //@ full_borrow_at_lft_to_full_borrow('a, id.lft, currentThread, slot);
        written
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
    /*@
    req [?f](*self |-> ?d) &*& 0 <= d.len &*&
        d.len <= raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>());
    @*/
    /*@
    ens [f](*self |-> d) &*&
        result == (d.head.0 <= raw_vec::logical_capacity(d.buf.inner.cap, std::mem::size_of::<T>()) - d.len);
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof {
        open collections::vec_deque::VecDeque_share::<T, A>(?k, _t, self);
        open exists(?d);
        assert [?q]lifetime_token(k);
        let f = open_frac_borrow(k, mk_points_to::<VecDeque<T, A>>(self, d), q);
        open [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        call();
        close [f]mk_points_to::<VecDeque<T, A>>(self, d)();
        close_frac_borrow(f, mk_points_to::<VecDeque<T, A>>(self, d));
    } @*/
    {
        // Do the calculation like this to avoid overflowing if len + head > usize::MAX
        //@ open_points_to(self);
        //@ close_points_to(&(*self).head, f);
        //@ let head_ref = precreate_ref(&(*self).head);
        //@ init_ref_readonly(head_ref, 1/2);
        let head = &self.head;
        //@ open_points_to(&(*self).head);
        //@ close_points_to(self, f/2);
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let capacity = unsafe { &*(self as *const Self) }.capacity();
        //@ end_ref_readonly(view);
        let len = self.len;
        //@ let head_scope = begin_lifetime();
        //@ close ref_initialized_::<collections::vec_deque::index::WrappedIndex>(head_ref)();
        //@ borrow(head_scope, ref_initialized_::<collections::vec_deque::index::WrappedIndex>(head_ref));
        //@ full_borrow_into_frac(head_scope, ref_initialized_::<collections::vec_deque::index::WrappedIndex>(head_ref));
        let result = unsafe { index::index_le__VeriFast_wrapper(head, capacity, len) };
        //@ end_lifetime(head_scope);
        //@ borrow_end(head_scope, ref_initialized_::<collections::vec_deque::index::WrappedIndex>(head_ref));
        //@ open ref_initialized_::<collections::vec_deque::index::WrappedIndex>(head_ref)();
        //@ end_ref_readonly(head_ref);
        //@ open_points_to(&(*self).head);
        //@ close_points_to(self, f/2);
        //@ merge_fractions points_to::<VecDeque<T, A>>(self, _);
        result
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d) &*& <T>.own(currentThread, value);
    //@ ens thread_token(currentThread) &*& *self |-> ?after &*& <VecDeque<T, A>>.own(currentThread, after);
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let scope = begin_lifetime();
        //@ let deque = <VecDeque<T, A>>.full_borrow_content(currentThread, self);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).head);
        //@ close_points_to(&(*self).buf);
        //@ close collections::vec_deque::VecDeque_full_borrow_content::<T, A>(currentThread, self)();
        //@ borrow(scope, deque);
        {
            //@ let_lft 'a = scope;
            let inserted = self.insert_mut/*@::<T, A, 'a>@*/(index, value);
            //@ leak full_borrow(scope, <T>.full_borrow_content(currentThread, inserted));
        }
        //@ end_lifetime(scope);
        //@ borrow_end(scope, deque);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(currentThread, self)();
        //@ open_points_to(&(*self).head);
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
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(currentThread, self)) &*& <T>.own(currentThread, value);
    @*/
    //@ ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& full_borrow('a, <T>.full_borrow_content(currentThread, result));
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let deque = <VecDeque<T, A>>.full_borrow_content(currentThread, self);
        //@ deque_borrow_outlives_allocator('a, currentThread, self);
        //@ open_full_borrow_strong_('a, deque);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(currentThread, self)();
        //@ open_points_to(&(*self).head);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ let len_view = precreate_ref(self);
        //@ init_ref_readonly(len_view, 1/2);
        assert!(index <= self.len(), "index out of bounds");
        //@ end_ref_readonly(len_view);
        //@ let full_view = precreate_ref(self);
        //@ init_ref_readonly(full_view, 1/2);
        let full = self.is_full();
        //@ end_ref_readonly(full_view);
        if full {
            self.grow();
        }

        //@ assert *self |-> ?d;
        //@ open <VecDeque<T, A>>.own(currentThread, d);
        //@ open buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes);
        //@ open live_slots::<T>(currentThread, cap, d.head.0, d.len, bytes, ?values);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ close buf_mem(currentThread, d.buf, id, p, cap, bytes);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let fraction = lifetime_token_trade(func_lft, 1, id.lft);
        //@ open_points_to(self);
        let k = self.len - index;
        //@ close_points_to(self);
        if k < index {
            // `index + 1` can't overflow, because if index was usize::MAX, then either the
            // assert would've failed, or the deque would've tried to grow past usize::MAX
            // and panicked.
            // ignore-tidy-undocumented-unsafe
            unsafe {
                // see `remove()` for explanation why this wrap_copy() call is safe.
                self.wrap_copy({
                    //@ let src_view = precreate_ref(self);
                    //@ init_ref_readonly(src_view, 1/2);
                    let src = self.to_wrapped_index(index);
                    //@ end_ref_readonly(src_view);
                    //@ deque_wrap_add_index::<T>(cap, d.head.0, index);
                    //@ close exists(src);
                    src
                }, {
                    //@ let dst_view = precreate_ref(self);
                    //@ init_ref_readonly(dst_view, 1/2);
                    let dst = self.to_wrapped_index(index + 1);
                    //@ end_ref_readonly(dst_view);
                    //@ deque_wrap_add_index::<T>(cap, d.head.0, index + 1);
                    //@ open exists(?source);
                    //@ deque_copy_half(cap, source.0, dst.0, k);
                    //@ close exists(pair(source, dst));
                    dst
                }, k);
                //@ open exists(pair(?source_index, ?destination_index));
                //@ deque_edit_ring::<T>(bytes, cap, d.head.0, d.len, d.head.0, index, source_index.0, destination_index.0, false, true);
                //@ open_points_to(self);
                self.len += 1;
                //@ close_points_to(self);
                self.buffer_write({
                    //@ assert *self |-> ?shifted_header;
                    //@ let gap = wrap_once(shifted_header.head.0 + index, cap);
                    //@ deque_open_gap::<T, A>(gap);
                    //@ cut_map(some, values, index);
                    //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
                    //@ let slot_view = precreate_ref(self);
                    //@ init_ref_readonly(slot_view, 1/2);
                    let slot_index = self.to_wrapped_index(index);
                    //@ end_ref_readonly(slot_view);
                    //@ deque_wrap_add_index::<T>(cap, shifted_header.head.0, index);
                    //@ assert points_to_at_lft_(id.lft, p + gap, ?old);
                    //@ close buffer_write_insert(currentThread, self, shifted_header, id, p, cap, p + gap, gap, index, old, fraction, 'a, q, func_lft, 1);
                    //@ close exists(true);
                    slot_index
                }, value)
            }
        } else {
            //@ open_points_to(self);
            let old_head = self.head;
            //@ close_points_to(self);
            //@ let head_view = precreate_ref(self);
            //@ init_ref_readonly(head_view, 1/2);
            let head = self.wrap_sub({
                //@ open_points_to(self);
                let head = self.head;
                //@ close_points_to(self, 1/2);
                head
            }, 1);
            //@ end_ref_readonly(head_view);
            //@ deque_wrap_sub_index::<T>(cap, old_head.0, 1);
            //@ open_points_to(self);
            self.head = head;
            //@ close_points_to(self);
            //@ deque_copy_half(cap, old_head.0, head.0, index);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                self.wrap_copy(old_head, {
                    //@ open_points_to(self);
                    let head = self.head;
                    //@ close_points_to(self);
                    head
                }, index);
                //@ deque_edit_ring::<T>(bytes, cap, d.head.0, d.len, head.0, index, old_head.0, head.0, true, true);
                //@ open_points_to(self);
                self.len += 1;
                //@ close_points_to(self);
                self.buffer_write({
                    //@ assert *self |-> ?shifted_header;
                    //@ let gap = wrap_once(shifted_header.head.0 + index, cap);
                    //@ deque_open_gap::<T, A>(gap);
                    //@ cut_map(some, values, index);
                    //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
                    //@ let slot_view = precreate_ref(self);
                    //@ init_ref_readonly(slot_view, 1/2);
                    let slot_index = self.to_wrapped_index(index);
                    //@ end_ref_readonly(slot_view);
                    //@ deque_wrap_add_index::<T>(cap, shifted_header.head.0, index);
                    //@ assert points_to_at_lft_(id.lft, p + gap, ?old);
                    //@ close buffer_write_insert(currentThread, self, shifted_header, id, p, cap, p + gap, gap, index, old, fraction, 'a, q, func_lft, 1);
                    //@ close exists(true);
                    slot_index
                }, value)
            }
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    /*@
    ens thread_token(currentThread) &*& *self |-> ?after &*& <VecDeque<T, A>>.own(currentThread, after) &*&
        <std::option::Option<T>>.own(currentThread, result) &*&
        if index < d.len { after.len == d.len - 1 &*& result != std::option::Option::None }
        else { after == d &*& result == std::option::Option::None };
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ open_points_to(self);
        let len = self.len;
        //@ close_points_to(self);
        if len <= index {
            //@ close <std::option::Option<T>>.own(currentThread, std::option::Option::None);
            return None;
        }

        //@ open <VecDeque<T, A>>.own(currentThread, d);
        //@ open buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?original);
        //@ open live_slots::<T>(currentThread, cap, d.head.0, d.len, original, ?values);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ close buf_mem(currentThread, d.buf, id, p, cap, original);
        //@ let index_view = precreate_ref(self);
        //@ init_ref_readonly(index_view, 1/2);
        let wrapped_idx = self.to_wrapped_index(index);
        //@ end_ref_readonly(index_view);
        //@ deque_wrap_add_index::<T>(cap, d.head.0, index);
        //@ let off = wrap_once(d.head.0 + index, cap);
        //@ assert p + wrapped_idx.0 == p + off;
        //@ deque_open_gap::<T, A>(off);
        //@ assert points_to_at_lft_(id.lft, p + off, ?state);
        //@ assert array_at_lft_(id.lft, p, off, ?prefix);
        //@ assert array_at_lft_(id.lft, p + (off + 1), cap - off - 1, ?suffix);
        //@ deque_ring_nth(init_mask::<T>(original, cap), cap, d.head.0, d.len, index);
        //@ nth_append_r(prefix, cons(state, suffix), 0);
        //@ cut_map(some, values, index);
        //@ foreach_split(values, own::<T>(currentThread), index);
        //@ open foreach(drop(index, values), own::<T>(currentThread));
        //@ assert drop(index, values) == cons(?value, ?rest);
        //@ nth_append_r(map(some, take(index, values)), map(some, drop(index, values)), 0);
        //@ drop_n_plus_one(index, values);
        //@ open own::<T>(currentThread)(value);
        //@ close points_to_at_lft(id.lft, p + off, value);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let fraction = lifetime_token_trade(func_lft, 1, id.lft);

        // ignore-tidy-undocumented-unsafe
        let elem = unsafe { Some(self.buffer_read(wrapped_idx)) };
        //@ close <std::option::Option<T>>.own(currentThread, elem);
        //@ open points_to_at_lft(id.lft, p + off, value);
        //@ deque_close_gap::<T, A>(off);
        //@ assert buf_mem(currentThread, d.buf, id, p, cap, ?bytes);
        //@ open buf_mem(currentThread, d.buf, id, p, cap, bytes);
        //@ close buf_mem(currentThread, d.buf, id, p, cap, bytes);
        //@ assert ring_segments(init_mask::<T>(bytes, cap), cap, d.head.0, d.len) == map(some, values);

        //@ open_points_to(self);
        let k = self.len - index - 1;
        //@ close_points_to(self);
        if k < index {
            // SAFETY: due to the nature of the if-condition, whichever wrap_copy gets called,
            // its length argument will be at most `self.len / 2`, so there can't be more than
            // one overlapping area.
            unsafe {
                self.wrap_copy({
                    //@ let source_view = precreate_ref(self);
                    //@ init_ref_readonly(source_view, 1/2);
                    let src = self.wrap_add(wrapped_idx, 1);
                    //@ end_ref_readonly(source_view);
                    //@ deque_wrap_add_index::<T>(cap, wrapped_idx.0, 1);
                    //@ if std::mem::size_of::<T>() != 0 { deque_wrap_offset(cap, d.head.0, index, 1); }
                    //@ deque_copy_half(cap, src.0, wrapped_idx.0, k);
                    //@ close exists(src);
                    src
                }, wrapped_idx, k);
            }
            //@ open exists(?source);
            //@ deque_edit_ring::<T>(bytes, cap, d.head.0, d.len, d.head.0, index, source.0, wrapped_idx.0, false, false);
            //@ open_points_to(self);
            self.len -= 1;
            //@ close_points_to(self);
        } else {
            //@ open_points_to(self);
            let old_head = self.head;
            //@ close_points_to(self);
            //@ let head_view = precreate_ref(self);
            //@ init_ref_readonly(head_view, 1/2);
            let head = self.to_wrapped_index(1);
            //@ end_ref_readonly(head_view);
            //@ deque_wrap_add_index::<T>(cap, d.head.0, 1);
            //@ open_points_to(self);
            self.head = head;
            //@ close_points_to(self);
            //@ deque_copy_half(cap, old_head.0, head.0, index);
            // ignore-tidy-undocumented-unsafe
            unsafe { self.wrap_copy(old_head, {
                //@ open_points_to(self);
                let head = self.head;
                //@ close_points_to(self);
                head
            }, index) };
            //@ deque_edit_ring::<T>(bytes, cap, d.head.0, d.len, head.0, index, old_head.0, head.0, true, false);
            //@ open_points_to(self);
            self.len -= 1;
            //@ close_points_to(self);
        }

        //@ lifetime_token_trade_back(fraction, id.lft);
        //@ assert *self |-> ?after;
        //@ assert buf_mem(currentThread, after.buf, id, p, cap, ?shifted);
        //@ let remaining = append(take(index, values), rest);
        //@ foreach_append(take(index, values), rest);
        //@ cut_map(some, values, index + 1);
        //@ join_map(some, take(index, values), rest);
        //@ std::deque_decode_slot::<T>(shifted, cap, 0);
        //@ deque_ring_length(init_mask::<T>(shifted, cap), cap, after.head.0, after.len);
        //@ append_take_drop_n(ring_segments(init_mask::<T>(shifted, cap), cap, after.head.0, after.len), index);
        //@ close live_slots::<T>(currentThread, cap, after.head.0, after.len, shifted, remaining);
        //@ close <VecDeque<T, A>>.own(currentThread, after);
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    /*@
    ens thread_token(currentThread) &*& *self |-> ?prefix &*& <VecDeque<T, A>>.own(currentThread, prefix) &*&
        <VecDeque<T, A>>.own(currentThread, result) &*& prefix.len == at &*& result.len == d.len - at;
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let t = currentThread;
        //@ open_points_to(self);
        let len = self.len;
        assert!(at <= len, "`at` out of bounds");

        let other_len = len - at;
        //@ close_points_to(self);
        //@ deque_open_runs::<T, A>();
        //@ assert raw_vec::RawVec(t, d.buf, ?id, ?p, ?cap);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf);
        //@ let borrow = begin_lifetime();
        //@ raw_vec::share_RawVec(borrow, &(*self).buf);
        //@ let view = precreate_ref(self);
        //@ open_ref_init_perm_VecDeque(view);
        //@ init_ref_padding_VecDeque(view, 1/2);
        //@ init_ref_readonly(&(*view).head, 1/2);
        //@ init_ref_readonly(&(*view).len, 1/2);
        //@ raw_vec::init_ref_RawVec_(&(*view).buf);
        //@ let buf_initialized = ref_initialized_(&(*view).buf);
        //@ open_frac_borrow_strong_(borrow, buf_initialized, 1/2);
        //@ assert [?f]buf_initialized();
        //@ open [f]ref_initialized_::<raw_vec::RawVec<T, A>>(&(*view).buf)();
        //@ close deque_ref_header(view, 1 - f);
        //@ close_ref_initialized_VecDeque(view);
        //@ let start = first_start(d.head.0, d.len);
        //@ let first_count = first_run(d.head.0, d.len, cap);
        //@ let second_count = d.len - first_count;
        let alloc;
        unsafe {
            //@ let_lft 'allocator_borrow = borrow;
            let original = deque_allocator__VeriFast_wrapper/*@::<T, A, 'allocator_borrow>@*/(self);
            alloc = clone_allocator__VeriFast_wrapper/*@::<A, 'allocator_borrow>@*/(original);
        }
        //@ open_ref_initialized_VecDeque(view);
        //@ close [f]ref_initialized_::<raw_vec::RawVec<T, A>>(&(*view).buf)();
        /*@
        produce_lem_ptr_chunk restore_frac_borrow(True, scaledp(f, buf_initialized), f, buf_initialized)() {
            open True();
            open scaledp(f, buf_initialized)();
        } {
            close True();
            close scaledp(f, buf_initialized)();
            close_frac_borrow_strong_();
        } @*/
        //@ full_borrow_into_frac(borrow, scaledp(f, buf_initialized));
        //@ open deque_ref_header(view, 1 - f);
        //@ merge_fractions ref_padding_initialized(view);
        //@ merge_fractions ref_initialized(&(*view).head);
        //@ merge_fractions ref_initialized(&(*view).len);
        //@ end_ref_padding_VecDeque(view);
        //@ end_ref_readonly(&(*view).head);
        //@ end_ref_readonly(&(*view).len);
        //@ end_lifetime(borrow);
        //@ raw_vec::end_share_RawVec(&(*self).buf);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ assert *self |-> ?before;
        //@ deque_raw_geometry::<T, A>();
        //@ std::ptr::NonNull_as_ptr_as_usize_nonzero(before.buf.inner.ptr);
        let mut other = VecDeque::with_capacity_in(other_len, alloc);

        //@ let slices_view = precreate_ref(self);
        //@ init_ref_readonly(slices_view, 1/2);
        let (first_half, second_half) = self.as_slices();
        //@ end_ref_readonly(slices_view);
        let first_len = first_half.len();
        let second_len = second_half.len();
        //@ let other_place = &other;
        //@ close_points_to(other_place);
        //@ assert *other_place |-> ?empty;
        //@ open <VecDeque<T, A>>.own(t, empty);
        //@ open buf_mem(t, empty.buf, ?other_id, ?dst, ?other_cap, ?empty_bytes);
        //@ open live_slots::<T>(t, other_cap, 0, 0, empty_bytes, ?empty_values);
        //@ match empty_values { nil => { open foreach(empty_values, own::<T>(t)); } cons(x, xs) => { length_nonnegative(xs); } }
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ std::ptr::NonNull_as_ptr_as_usize_nonzero(empty.buf.inner.ptr);
        //@ u8s_at_lft__to_array_at_lft_(dst, other_cap);
        //@ array_at_lft__split(dst, other_len);
        //@ deque_pointer_zero(dst);
        //@ close array_at_lft_(other_id.lft, dst, 0, nil);
        //@ close deque_linear_spare(other_id.lft, dst, other_cap, 0, other_len);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), other_id.lft);
        //@ let source_token = lifetime_token_trade(func_lft, 1/2, id.lft);
        //@ let other_token = lifetime_token_trade(func_lft, 1/2, other_id.lft);
        //@ open deque_run::<T>(id.lft, t, p + start, first_count)();
        //@ assert array_at_lft(id.lft, p + start, first_count, ?left);
        //@ open deque_run::<T>(id.lft, t, p, second_count)();
        //@ assert array_at_lft(id.lft, p, second_count, ?right);
        //@ let values = append(left, right);
        //@ deque_nonnull_offset(p, start);

        // ignore-tidy-undocumented-unsafe
        unsafe {
            if at < first_len {
                // `at` lies in the first half.
                let amount_in_first = first_len - at;

                //@ deque_pointer_offsets(p, start, at);
                //@ deque_nonnull_offset(p, start + at);
                //@ deque_split_values(id.lft, p + start, first_count, left, at);
                //@ array_at_lft__split(dst, amount_in_first);
                split_copy__VeriFast_wrapper(first_half.as_ptr().add(at), {
                    //@ let dst_view = precreate_ref(other_place);
                    //@ init_ref_readonly(dst_view, 1/2);
                    let ptr = other.ptr();
                    //@ end_ref_readonly(dst_view);
                    ptr
                }, amount_in_first);
                //@ deque_join_values(id.lft, p + start, at, amount_in_first, take(at, left), drop(at, left));
                //@ append_take_drop_n(left, at);

                // just take all of the second half.
                //@ deque_nonnull_offset(dst, amount_in_first);
                split_copy__VeriFast_wrapper(
                    second_half.as_ptr(),
                    {
                        //@ let second_dst_view = precreate_ref(other_place);
                        //@ init_ref_readonly(second_dst_view, 1/2);
                        let ptr = other.ptr();
                        //@ end_ref_readonly(second_dst_view);
                        ptr.add(amount_in_first)
                    },
                    second_len,
                );
                //@ deque_join_values(other_id.lft, dst, amount_in_first, second_len, drop(at, left), right);
                //@ deque_drop_append_left(at, left, right);
            } else {
                // `at` lies in the second half, need to factor in the elements we skipped
                // in the first half.
                let offset = at - first_len;
                let amount_in_second = second_len - offset;
                //@ deque_nonnull_offset(p, offset);
                //@ deque_split_values(id.lft, p, second_count, right, offset);
                split_copy__VeriFast_wrapper(
                    second_half.as_ptr().add(offset),
                    {
                        //@ let suffix_dst_view = precreate_ref(other_place);
                        //@ init_ref_readonly(suffix_dst_view, 1/2);
                        let ptr = other.ptr();
                        //@ end_ref_readonly(suffix_dst_view);
                        ptr
                    },
                    amount_in_second,
                );
                //@ deque_join_values(id.lft, p, offset, amount_in_second, take(offset, right), drop(offset, right));
                //@ append_take_drop_n(right, offset);
                //@ drop_append(at, left, right);
            }
        }

        // Cleanup where the ends of the buffers are
        //@ lifetime_token_trade_back(other_token, other_id.lft);
        //@ lifetime_token_trade_back(source_token, id.lft);
        //@ deque_pack_runs(before, start, first_count, second_count, left, right);
        //@ foreach_append(left, right);
        //@ foreach_split(values, own::<T>(t), at);
        //@ open_points_to(self);
        self.len = at;
        //@ close_points_to(self);
        //@ open_points_to(other_place);
        other.len = other_len;
        //@ close_points_to(other_place);
        //@ assert *self |-> ?after;
        //@ assert *other_place |-> ?suffix;
        //@ deque_keep_prefix(before, after, values);
        //@ deque_close_linear(suffix);
        //@ open_points_to(other_place);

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
    req thread_token(currentThread) &*& *self |-> ?original &*& *other |-> ?source &*&
        <VecDeque<T, A>>.own(currentThread, original) &*& <VecDeque<T, A>>.own(currentThread, source);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?destination &*& *other |-> ?empty &*&
        <VecDeque<T, A>>.own(currentThread, destination) &*& <VecDeque<T, A>>.own(currentThread, empty) &*&
        destination.len == original.len + source.len &*& empty.len == 0 &*& empty.head.0 == 0;
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let t = currentThread;
        //@ deque_own_geometry::<T, A>();
        if T::IS_ZST {
            //@ open_points_to(self);
            //@ open_points_to(other);
            self.len = expect_capacity__VeriFast_wrapper(self.len.checked_add(other.len));
            other.len = 0;
            other.head = WrappedIndex::zero();
            //@ close_points_to(other);
            //@ close_points_to(self);
            //@ assert *self |-> ?out;
            //@ assert *other |-> ?empty;
            //@ open <VecDeque<T, A>>.own(t, original);
            //@ open <VecDeque<T, A>>.own(t, source);
            //@ open live_slots::<T>(t, ?cap, original.head.0, original.len, ?bytes, ?values);
            //@ open live_slots::<T>(t, ?source_cap, source.head.0, source.len, ?source_bytes, ?added);
            //@ open buf_mem(t, original.buf, ?id, ?p, cap, bytes);
            //@ open buf_mem(t, source.buf, ?source_id, ?src, source_cap, source_bytes);
            //@ assert length(bytes) == 0 && length(source_bytes) == 0;
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ deque_raw_geometry::<T, A>();
            //@ u8s_at_lft__to_array_at_lft_(src, source_cap);
            //@ deque_zst_segments(src, source_cap, source.head.0, source.len);
            //@ array_at_lft__to_u8s_at_lft_(src, source_cap);
            //@ assert array_at_lft_(source_id.lft, src as *u8, 0, ?new_source_bytes);
            //@ match new_source_bytes { nil => {} cons(b, bs) => { length_nonnegative(bs); } }
            //@ close buf_mem(t, source.buf, source_id, src, source_cap, new_source_bytes);
            //@ deque_raw_geometry::<T, A>();
            //@ assert cap == usize::MAX;
            //@ deque_append_slice::<T>(bytes, cap, original.head.0, original.len, nil, values, added);
            //@ assert slice_copy_bytes::<T>(bytes, nil, cap, wrap_once(original.head.0 + original.len, cap), length(added)) == bytes;
            //@ foreach_append(values, added);
            //@ close live_slots::<T>(t, cap, out.head.0, out.len, bytes, append(values, added));
            //@ close buf_mem(t, out.buf, id, p, cap, bytes);
            //@ close <VecDeque<T, A>>.own(t, out);
            //@ close foreach(nil, own::<T>(t));
            //@ close live_slots::<T>(t, source_cap, 0, 0, new_source_bytes, nil);
            //@ close <VecDeque<T, A>>.own(t, empty);
            return;
        }

        //@ open_points_to(other);
        self.reserve(other.len);
        //@ close_points_to(other);
        //@ assert *self |-> ?before;
        //@ deque_open_runs::<T, A>();
        //@ assert raw_vec::RawVec(t, source.buf, ?source_id, ?src, ?source_cap);
        //@ deque_raw_geometry::<T, A>();
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ std::ptr::NonNull_as_ptr_as_usize_nonzero(source.buf.inner.ptr);
        //@ let source_start = first_start(source.head.0, source.len);
        //@ let left_count = first_run(source.head.0, source.len, source_cap);
        //@ let right_count = source.len - left_count;
        //@ let source_view = precreate_ref(other);
        //@ init_ref_readonly(source_view, 1/2);
        let (left, right) = other.as_slices();
        //@ end_ref_readonly(source_view);
        //@ open <VecDeque<T, A>>.own(t, before);
        //@ open live_slots::<T>(t, ?cap, before.head.0, before.len, ?bytes, ?values);
        //@ assert buf_mem(t, before.buf, ?id, ?p, cap, bytes);
        //@ open buf_mem(t, before.buf, id, p, cap, bytes);
        //@ deque_raw_geometry::<T, A>();
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ close buf_mem(t, before.buf, id, p, cap, bytes);
        //@ open deque_run::<T>(source_id.lft, t, src + source_start, left_count)();
        //@ open deque_run::<T>(source_id.lft, t, src, right_count)();
        //@ assert array_at_lft(source_id.lft, src + source_start, left_count, ?left_values);
        //@ assert array_at_lft(source_id.lft, src, right_count, ?right_values);
        //@ array_at_lft_to_array_at_lft_(src + source_start);
        //@ array_at_lft_to_array_at_lft_(src);
        //@ array_at_lft__to_u8s_at_lft_(src + source_start, left_count);
        //@ array_at_lft__to_u8s_at_lft_(src, right_count);
        //@ assert array_at_lft_(source_id.lft, (src + source_start) as *u8, _, ?left_bytes);
        //@ assert array_at_lft_(source_id.lft, src as *u8, _, ?right_bytes);
        //@ deque_nonnull_offset(src, source_start);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), source_id.lft);
        //@ let destination_token = lifetime_token_trade(func_lft, 1/2, id.lft);
        //@ let source_token = lifetime_token_trade(func_lft, 1/2, source_id.lft);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.copy_slice({
                //@ let left_view = precreate_ref(self);
                //@ init_ref_readonly(left_view, 1/2);
                let start = self.to_wrapped_index({
                    //@ open_points_to(self);
                    let len = self.len;
                    //@ close_points_to(self, 1/2);
                    len
                });
                //@ end_ref_readonly(left_view);
                //@ deque_wrap_add_index::<T>(cap, before.head.0, before.len);
                start
            }, left);
            //@ deque_append_slice::<T>(bytes, cap, before.head.0, before.len, left_bytes, values, left_values);
            // no overflow, because self.capacity() >= old_cap + left.len() >= self.len + left.len()
            self.copy_slice({
                //@ let right_view = precreate_ref(self);
                //@ init_ref_readonly(right_view, 1/2);
                let start = self.to_wrapped_index({
                    //@ open_points_to(self);
                    let len = self.len + left.len();
                    //@ close_points_to(self, 1/2);
                    len
                });
                //@ end_ref_readonly(right_view);
                //@ deque_wrap_add_index::<T>(cap, before.head.0, before.len + left_count);
                start
            }, right);
        }
        //@ let middle = slice_copy_bytes::<T>(bytes, left_bytes, cap, wrap_once(before.head.0 + before.len, cap), left_count);
        //@ deque_append_slice::<T>(middle, cap, before.head.0, before.len + left_count, right_bytes, append(values, left_values), right_values);
        //@ lifetime_token_trade_back(source_token, source_id.lft);
        //@ lifetime_token_trade_back(destination_token, id.lft);
        //@ u8s_at_lft__to_array_at_lft_(src + source_start, left_count);
        //@ u8s_at_lft__to_array_at_lft_(src, right_count);
        //@ array_at_lft__to_array_at_lft(src + source_start, left_values);
        //@ array_at_lft__to_array_at_lft(src, right_values);
        //@ deque_pack_runs(source, source_start, left_count, right_count, left_values, right_values);
        //@ foreach_append(values, left_values);
        //@ foreach_append(append(values, left_values), right_values);
        // SAFETY: Update pointers after copying to avoid leaving doppelganger
        // in case of panics.
        //@ open_points_to(self);
        //@ open_points_to(other);
        self.len += other.len;
        // Now that we own its values, forget everything in `other`.
        other.len = 0;
        other.head = WrappedIndex::zero();
        //@ close_points_to(self);
        //@ close_points_to(other);
        //@ assert *self |-> ?out;
        //@ assert *other |-> ?empty;
        //@ assert buf_mem(t, out.buf, id, p, cap, ?result_bytes);
        //@ close live_slots::<T>(t, cap, out.head.0, out.len, result_bytes, append(append(values, left_values), right_values));
        //@ close <VecDeque<T, A>>.own(t, out);
        //@ close foreach(nil, own::<T>(t));
        //@ assert buf_mem(t, empty.buf, source_id, src, source_cap, ?empty_bytes);
        //@ close live_slots::<T>(t, source_cap, 0, 0, empty_bytes, nil);
        //@ close <VecDeque<T, A>>.own(t, empty);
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
    req thread_token(currentThread) &*& *self |-> ?d &*&
        <VecDeque<T, A>>.own(currentThread, d) &*& <F>.own(currentThread, f);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?after &*&
        <VecDeque<T, A>>.own(currentThread, after) &*& after.len <= d.len;
    @*/
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let t = currentThread;
        //@ open_points_to(self);
        let len = self.len;
        //@ close_points_to(self);
        //@ close_points_to(&f);
        let mut idx = 0;
        let mut cur = 0;
        let mut args: (&mut T,);

        // Stage 1: All values are retained.
        loop {
            /*@
            inv thread_token(t) &*& lifetime_token(func_lft) &*& *self |-> d &*& <VecDeque<T, A>>.own(t, d) &*&
                (*(&args)).0 |-> _ &*& *(&f) |-> ?initial_closure &*& <F>.own(t, initial_closure) &*& cur == idx &*& 0 <= idx &*& cur <= len &*& len <= usize::MAX;
            @*/
            if !(cur < len) {
                break;
            }
            //@ let scope = begin_lifetime();
            //@ let loan = lifetime_intersection(scope, func_lft);
            //@ close_lifetime_intersection_token(1/2, scope, func_lft);
            //@ close deque_element_loan::<T, A>(t, self, d)();
            //@ borrow(scope, deque_element_loan::<T, A>(t, self, d));
            //@ lifetime_inclusion_intersection(scope, func_lft);
            //@ lifetime_intersection_symm(scope, func_lft);
            //@ lifetime_inclusion_intersection(func_lft, scope);
            //@ full_borrow_mono(scope, loan, deque_element_loan::<T, A>(t, self, d));
            //@ lifetime_inclusion_trans(loan, func_lft, lft_of_type::<A>());
            //@ assert cur < len;
            let keep;
            {
                //@ let_lft 'element = loan;
                let callback = &mut f;
                //@ close exists(some(d));
                let item = &mut *<Self as IndexMut<usize>>::index_mut/*@::<T, A, 'element>@*/(self, cur);
                args = (&mut *item,);
                keep = unsafe { apply_filter__VeriFast_wrapper/*@::<T, F, 'element>@*/(callback, args.0) };
                //@ assert (*(&args)).0 |-> ?selected;
                //@ leak full_borrow('element, <T>.full_borrow_content(t, selected));
            }
            //@ open_lifetime_intersection_token(1/2, scope, func_lft);
            //@ merge_fractions lifetime_token(scope);
            //@ merge_fractions lifetime_token(func_lft);
            //@ end_lifetime(scope);
            //@ borrow_end(scope, deque_element_loan::<T, A>(t, self, d));
            //@ open deque_element_loan::<T, A>(t, self, d)();
            if !keep {
                cur += 1;
                break;
            }
            cur += 1;
            idx += 1;
        }
        // The middle interval contains rejected, still initialized elements.
        // The suffix starting at cur has yet to be visited.
        // Stage 2: Swap retained value into current idx.
        loop {
            /*@
            inv thread_token(t) &*& lifetime_token(func_lft) &*& *self |-> d &*& <VecDeque<T, A>>.own(t, d) &*&
                (*(&args)).0 |-> _ &*& *(&f) |-> ?current_closure &*& <F>.own(t, current_closure) &*& 0 <= idx &*& idx <= cur &*& cur <= len &*& len <= usize::MAX;
            @*/
            if !(cur < len) {
                break;
            }
            //@ let second_scope = begin_lifetime();
            //@ let second_loan = lifetime_intersection(second_scope, func_lft);
            //@ close_lifetime_intersection_token(1/2, second_scope, func_lft);
            //@ close deque_element_loan::<T, A>(t, self, d)();
            //@ borrow(second_scope, deque_element_loan::<T, A>(t, self, d));
            //@ lifetime_inclusion_intersection(second_scope, func_lft);
            //@ lifetime_intersection_symm(second_scope, func_lft);
            //@ lifetime_inclusion_intersection(func_lft, second_scope);
            //@ full_borrow_mono(second_scope, second_loan, deque_element_loan::<T, A>(t, self, d));
            //@ lifetime_inclusion_trans(second_loan, func_lft, lft_of_type::<A>());
            //@ assert cur < len;
            let keep;
            {
                //@ let_lft 'element = second_loan;
                let callback = &mut f;
                //@ close exists(some(d));
                let item = &mut *<Self as IndexMut<usize>>::index_mut/*@::<T, A, 'element>@*/(self, cur);
                args = (&mut *item,);
                keep = unsafe { apply_filter__VeriFast_wrapper/*@::<T, F, 'element>@*/(callback, args.0) };
                //@ assert (*(&args)).0 |-> ?second_selected;
                //@ leak full_borrow('element, <T>.full_borrow_content(t, second_selected));
            }
            //@ open_lifetime_intersection_token(1/2, second_scope, func_lft);
            //@ merge_fractions lifetime_token(second_scope);
            //@ merge_fractions lifetime_token(func_lft);
            //@ end_lifetime(second_scope);
            //@ borrow_end(second_scope, deque_element_loan::<T, A>(t, self, d));
            //@ open deque_element_loan::<T, A>(t, self, d)();
            if !keep {
                cur += 1;
                continue;
            }

            self.swap(idx, cur);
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    //@ ens thread_token(currentThread) &*& *self |-> ?out &*& <VecDeque<T, A>>.own(currentThread, out) &*& out.len == d.len &*& out.len < deque_cap(out);
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        // Extend or possibly remove this assertion when valid use-cases for growing the
        // buffer without it being full emerge
        debug_assert!(self.is_full());
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let old_cap = self.capacity();
        //@ end_ref_readonly(view);
        //@ open <VecDeque<T, A>>.own(currentThread, d);
        //@ open buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes);
        //@ open live_slots::<T>(currentThread, cap, d.head.0, d.len, bytes, ?values);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ u8s_at_lft__to_array_at_lft_(p, cap);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf);
        self.buf.grow_one();
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ assert *self |-> ?grown;
        //@ assert raw_vec::RawVec(currentThread, grown.buf, id, ?new_base, ?new_cap);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ std::alloc::is_valid_layout_size_of_align_of::<T>();
        //@ assert cap < new_cap;
        //@ assert std::mem::size_of::<T>() != 0;
        //@ deque_prepare_growth::<T, A>(old_cap, d.head.0, values);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let storage_fraction = lifetime_token_trade(func_lft, 1, id.lft);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.handle_capacity_increase(old_cap);
        }
        //@ lifetime_token_trade_back(storage_fraction, id.lft);
        /*@
        if d.len <= old_cap - d.head.0 {
            assert *self |-> ?after;
            close collections::vec_deque::VecDeque_own::<T, A>(currentThread, after);
        } else {
            deque_unpack_growth::<T, A>(self, old_cap, d.head.0);
        }
        @*/
        //@ deque_own_geometry::<T, A>();
        debug_assert!(!self.is_full());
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
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        full_borrow('a, <VecDeque<T, A>>.full_borrow_content(currentThread, self));
    @*/
    //@ ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& full_borrow('a, <[T]>.full_borrow_content(currentThread, result));
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let t = currentThread;
        //@ let deque = <VecDeque<T, A>>.full_borrow_content(t, self);
        //@ deque_borrow_outlives_allocator('a, t, self);
        //@ open_full_borrow_strong_('a, deque);
        //@ open collections::vec_deque::VecDeque_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(&(*self).head);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ assert *self |-> ?original;
        //@ open <VecDeque<T, A>>.own(t, original);
        //@ open buf_mem(t, original.buf, ?id, ?p, ?capacity, ?bytes);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ close buf_mem(t, original.buf, id, p, capacity, bytes);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ lifetime_inclusion_trans('a, lft_of_type::<A>(), id.lft);
        //@ let fraction = lifetime_token_trade(func_lft, 1, id.lft);
        if T::IS_ZST {
            //@ open_points_to(self);
            self.head = WrappedIndex::zero();
            //@ close_points_to(self);
        }

        //@ assert *self |-> ?d;
        //@ let contiguous_view = precreate_ref(self);
        //@ init_ref_readonly(contiguous_view, 1/2);
        let contiguous = self.is_contiguous();
        //@ end_ref_readonly(contiguous_view);
        if contiguous {
            /*@ {
                open live_slots::<T>(t, capacity, original.head.0, d.len, bytes, ?values);
                if d.head.0 != original.head.0 {
                    deque_ring_move_run::<T>(bytes, capacity, 0, 0, 0, original.head.0, d.len,
                        0, d.head.0, d.len, 0, d.len, false);
                    std::deque_decode_slot::<T>(bytes, capacity, 0);
                    deque_ring_length(init_mask::<T>(bytes, capacity), capacity, d.head.0, d.len);
                    take_length(ring_segments(init_mask::<T>(bytes, capacity), capacity, d.head.0, d.len));
                    deque_map_length(some, values);
                    take_length(map(some, values));
                }
                deque_open_linear::<T, A>(d.head.0, d.len);
                open_array_at_lft(p + d.head.0, fraction);
            } @*/
            // ignore-tidy-undocumented-unsafe
            unsafe {
                let result = slice::from_raw_parts_mut({
                    //@ let ptr_view = precreate_ref(self);
                    //@ init_ref_readonly(ptr_view, 1/2);
                    let base = self.ptr();
                    //@ end_ref_readonly(ptr_view);
                    //@ open_points_to(self);
                    base.add(self.head.as_index())
                }, {
                    let len = self.len;
                    //@ close_points_to(self);
                    len
                });
                //@ close_array_at_lft(p + d.head.0);
                //@ lifetime_token_trade_back(fraction, id.lft);
                //@ close std::slice::slice_at_lft::<T>(id.lft, t, result)();
                //@ close deque_linear_frame::<T, A>(t, self, d, id, p, capacity)();
                /*@
                produce_lem_ptr_chunk restore_full_borrow_(deque_linear_frame::<T, A>(t, self, d, id, p, capacity),
                    std::slice::slice_at_lft::<T>(id.lft, t, result), deque)() {
                    deque_restore_linear(t, self, d, id, p, capacity, result);
                } {
                    close_full_borrow_strong_();
                } @*/
                //@ std::slice::slice_at_lft_to_full_borrow('a, id.lft, t, result);
                return result;
            }
        }

        //@ assert std::mem::size_of::<T>() != 0;
        //@ assert d == original;
        //@ open_points_to(self);
        let &mut Self { head, len, .. } = self;
        //@ close_points_to(self);
        //@ let ptr_view = precreate_ref(self);
        //@ init_ref_readonly(ptr_view, 1/2);
        let ptr = self.ptr();
        //@ end_ref_readonly(ptr_view);
        //@ let capacity_view = precreate_ref(self);
        //@ init_ref_readonly(capacity_view, 1/2);
        let cap = self.capacity();
        //@ end_ref_readonly(capacity_view);

        let free = cap - len;
        let head_len = cap - head.as_index();

        // tail <= head < capacity
        // head cannot be <= capacity, because we know that VecDeque is non-empty, since it is not
        // contiguous at this point
        let tail = WrappedIndex::from_arbitrary_number(len - head_len);
        let tail_len = tail.as_index();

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
                // ...DEFGH.ABC
                self.copy_nonoverlapping(head, WrappedIndex::zero(), head_len);
                // ABCDEFGH....
            }

            //@ deque_prepare_linear::<T, A>(d, bytes, 0, 0);
            //@ open_points_to(self);
            self.head = WrappedIndex::zero();
            //@ close_points_to(self);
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
                // FGHABCDE....
                self.copy_nonoverlapping(WrappedIndex::zero(), tail.add(head_len), tail_len);
                // ...ABCDEFGH.
            }

            //@ deque_prepare_linear::<T, A>(d, bytes, tail_len, 0);
            //@ open_points_to(self);
            self.head = tail;
            //@ close_points_to(self);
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
                    }

                    // We just copied the tail right next to the head slice,
                    // so all of the elements in the range are initialized
                    //@ deque_prepare_linear::<T, A>(d, bytes, free, head_len);
                    //@ let slice_view = precreate_ref(self);
                    //@ init_ref_readonly(slice_view, 1/2);
                    let slice = &mut *self.buffer_range(free..{
                        //@ let cap_view = precreate_ref(self);
                        //@ init_ref_readonly(cap_view, 1/2);
                        let end = (&*(self as *const Self)).capacity();
                        //@ end_ref_readonly(cap_view);
                        end
                    });
                    //@ end_ref_readonly(slice_view);

                    // because the deque wasn't contiguous, we know that `tail_len < self.len == slice.len()`,
                    // so this will never panic.
                    slice_rotate_left__VeriFast_wrapper(slice, tail_len);

                    // the used part of the buffer now is `free..self.capacity()`, so set
                    // `head` to the beginning of that range.
                    //@ open_points_to(self);
                    self.head = WrappedIndex::from_arbitrary_number(free);
                    //@ close_points_to(self);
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
                                //@ open_points_to(self);
                                let head = self.head;
                                //@ close_points_to(self);
                                head
                            },
                            WrappedIndex::from_arbitrary_number(tail_len),
                            head_len,
                        );
                    }

                    // because we copied the head slice so that both slices lie right
                    // next to each other, all the elements in the range are initialized.
                    //@ deque_prepare_linear::<T, A>(d, bytes, 0, head_len);
                    //@ let slice_view = precreate_ref(self);
                    //@ init_ref_readonly(slice_view, 1/2);
                    let slice = &mut *self.buffer_range(0..{
                        //@ open_points_to(self);
                        let end = self.len;
                        //@ close_points_to(self, 1/2);
                        end
                    });
                    //@ end_ref_readonly(slice_view);

                    // because the deque wasn't contiguous, we know that `head_len < self.len == slice.len()`
                    // so this will never panic.
                    slice_rotate_right__VeriFast_wrapper(slice, head_len);

                    // the used part of the buffer now is `0..self.len`, so set
                    // `head` to the beginning of that range.
                    //@ open_points_to(self);
                    self.head = WrappedIndex::zero();
                    //@ close_points_to(self);
                }
            }
        }

        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ assert *self |-> ?after;
            //@ open_array_at_lft(p + after.head.0, fraction);
            //@ open_points_to(self);
            let contiguous_slice = slice::from_raw_parts_mut(ptr.add(self.head.as_index()), {
                let len = self.len;
                //@ close_points_to(self);
                len
            });
            //@ close_array_at_lft(p + after.head.0);
            //@ lifetime_token_trade_back(fraction, id.lft);
            //@ close std::slice::slice_at_lft::<T>(id.lft, t, contiguous_slice)();
            //@ close deque_linear_frame::<T, A>(t, self, after, id, p, capacity)();
            /*@
            produce_lem_ptr_chunk restore_full_borrow_(deque_linear_frame::<T, A>(t, self, after, id, p, capacity),
                std::slice::slice_at_lft::<T>(id.lft, t, contiguous_slice), deque)() {
                deque_restore_linear(t, self, after, id, p, capacity, contiguous_slice);
            } {
                close_full_borrow_strong_();
            } @*/
            //@ std::slice::slice_at_lft_to_full_borrow('a, id.lft, t, contiguous_slice);
            contiguous_slice
        }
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    //@ ens thread_token(currentThread) &*& *self |-> ?after &*& <VecDeque<T, A>>.own(currentThread, after) &*& after.len == d.len;
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        assert!(n <= self.len());
        //@ end_ref_readonly(view);
        //@ open_points_to(self);
        let k = self.len - n;
        //@ close_points_to(self);
        //@ div_rem_nonneg(d.len, 2);
        if n <= k {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_left_inner(n) }
        } else {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_right_inner(k) }
        }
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
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d);
    //@ ens thread_token(currentThread) &*& *self |-> ?after &*& <VecDeque<T, A>>.own(currentThread, after) &*& after.len == d.len;
    //@ on_unwind_ens false;
    /*@ safety_proof { call(); } @*/
    {
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        assert!(n <= self.len());
        //@ end_ref_readonly(view);
        //@ open_points_to(self);
        let k = self.len - n;
        //@ close_points_to(self);
        //@ div_rem_nonneg(d.len, 2);
        if n <= k {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_right_inner(n) }
        } else {
            // SAFETY: Ensured by check.
            unsafe { self.rotate_left_inner(k) }
        }
    }

    // SAFETY: the following two methods require that the rotation amount
    // be less than half the length of the deque.
    //
    // `wrap_copy` requires that `min(x, capacity() - x) + copy_len <= capacity()`,
    // but then `min` is never more than half the capacity, regardless of x,
    // so it's sound to call here because we're calling with something
    // less than half the length, which is never above half the capacity.

    #[safety::requires({
        let (cap, head) = (self.capacity(), self.head.as_index());
        let base = self.ptr().cast::<mem::MaybeUninit<T>>();
        let slots = if T::IS_ZST { 0 } else { cap };
        (head < cap || (cap == 0 && head == 0))
            && self.len <= cap
            && mid <= self.len / 2
            && core::ub_checks::can_dereference(ptr::slice_from_raw_parts(base, slots))
            && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(base, slots))
    })]
    #[safety::ensures(|_| self.capacity() == old(self.capacity())
        && self.len == old(self.len)
        && self.ptr() == old(self.ptr())
        && self.head.as_index() == old(self.to_wrapped_index(mid).as_index()))]
    #[cfg_attr(kani, kani::modifies(
        &mut self.head,
        {
            let dst = self.to_wrapped_index(self.len).as_index();
            let count = cmp::min(mid, self.capacity() - dst);
            self.writable_slots(dst, count)
        },
        self.writable_slots(0, mid.saturating_sub(self.capacity() - self.to_wrapped_index(self.len).as_index())),
    ))]
    unsafe fn rotate_left_inner(&mut self, mid: usize)
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d) &*& mid <= d.len / 2;
    //@ ens thread_token(currentThread) &*& *self |-> ?after &*& <VecDeque<T, A>>.own(currentThread, after) &*& after.len == d.len;
    //@ on_unwind_ens false;
    {
        //@ open <VecDeque<T, A>>.own(currentThread, d);
        //@ open buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ close buf_mem(currentThread, d.buf, id, p, cap, bytes);
        //@ div_rem_nonneg(d.len, 2);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let fraction = lifetime_token_trade(func_lft, 1, id.lft);
        debug_assert!(mid * 2 <= self.len());
        // SAFETY: Upheld by caller.
        unsafe {
            self.wrap_copy({
                //@ open_points_to(self);
                let head = self.head;
                //@ close_points_to(self);
                head
            }, {
                //@ let view = precreate_ref(self);
                //@ init_ref_readonly(view, 1/2);
                let end = self.to_wrapped_index({
                    //@ open_points_to(self);
                    let len = self.len;
                    //@ close_points_to(self, 1/2);
                    len
                });
                //@ end_ref_readonly(view);
                //@ deque_wrap_add_index::<T>(cap, d.head.0, d.len);
                //@ deque_copy_half(cap, d.head.0, end.0, mid);
                //@ close exists(end);
                end
            }, mid);
        }
        //@ open exists(?end_index);
        //@ let view_after = precreate_ref(self);
        //@ init_ref_readonly(view_after, 1/2);
        let next = self.to_wrapped_index(mid);
        //@ end_ref_readonly(view_after);
        //@ open_points_to(self);
        self.head = next;
        //@ close_points_to(self);
        //@ assert *self |-> ?after;
        //@ deque_wrap_add_index::<T>(cap, d.head.0, mid);
        //@ lifetime_token_trade_back(fraction, id.lft);
        //@ deque_finish_rotation::<T, A>(d, after, bytes, d.head.0, end_index.0, mid, true);
    }

    #[safety::requires({
        let (cap, head) = (self.capacity(), self.head.as_index());
        let base = self.ptr().cast::<mem::MaybeUninit<T>>();
        let slots = if T::IS_ZST { 0 } else { cap };
        (head < cap || (cap == 0 && head == 0))
            && self.len <= cap
            && k <= self.len / 2
            && core::ub_checks::can_dereference(ptr::slice_from_raw_parts(base, slots))
            && core::ub_checks::can_write(ptr::slice_from_raw_parts_mut(base, slots))
    })]
    #[safety::ensures(|_| self.capacity() == old(self.capacity())
        && self.len == old(self.len)
        && self.ptr() == old(self.ptr())
        && self.head.as_index() == old(self.wrap_sub(self.head, k).as_index()))]
    #[cfg_attr(kani, kani::modifies(
        &mut self.head,
        {
            let dst = self.wrap_sub(self.head, k).as_index();
            let count = cmp::min(k, self.capacity() - dst);
            self.writable_slots(dst, count)
        },
        self.writable_slots(0, k.saturating_sub(self.capacity() - self.wrap_sub(self.head, k).as_index())),
    ))]
    unsafe fn rotate_right_inner(&mut self, k: usize)
    //@ req thread_token(currentThread) &*& *self |-> ?d &*& <VecDeque<T, A>>.own(currentThread, d) &*& k <= d.len / 2;
    //@ ens thread_token(currentThread) &*& *self |-> ?after &*& <VecDeque<T, A>>.own(currentThread, after) &*& after.len == d.len;
    //@ on_unwind_ens false;
    {
        //@ open <VecDeque<T, A>>.own(currentThread, d);
        //@ open buf_mem(currentThread, d.buf, ?id, ?p, ?cap, ?bytes);
        //@ raw_vec::RawVec_inv2::<T, A>();
        //@ raw_vec::RawVec_inv::<T, A>();
        //@ deque_raw_geometry::<T, A>();
        //@ close buf_mem(currentThread, d.buf, id, p, cap, bytes);
        //@ div_rem_nonneg(d.len, 2);
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
        //@ let fraction = lifetime_token_trade(func_lft, 1, id.lft);
        debug_assert!(k * 2 <= self.len());
        //@ let view = precreate_ref(self);
        //@ init_ref_readonly(view, 1/2);
        let next = self.wrap_sub({
            //@ open_points_to(self);
            let head = self.head;
            //@ close_points_to(self, 1/2);
            head
        }, k);
        //@ end_ref_readonly(view);
        //@ deque_wrap_sub_index::<T>(cap, d.head.0, k);
        //@ open_points_to(self);
        self.head = next;
        //@ close_points_to(self);
        // SAFETY: Upheld by caller.
        unsafe {
            self.wrap_copy({
                //@ let view_after = precreate_ref(self);
                //@ init_ref_readonly(view_after, 1/2);
                let end = self.to_wrapped_index({
                    //@ open_points_to(self);
                    let len = self.len;
                    //@ close_points_to(self, 1/2);
                    len
                });
                //@ end_ref_readonly(view_after);
                //@ deque_wrap_add_index::<T>(cap, next.0, d.len);
                //@ deque_copy_half(cap, end.0, next.0, k);
                //@ close exists(end);
                end
            }, {
                //@ open_points_to(self);
                let head = self.head;
                //@ close_points_to(self);
                head
            }, k);
        }
        //@ open exists(?end_index);
        //@ assert *self |-> ?after;
        //@ lifetime_token_trade_back(fraction, id.lft);
        //@ deque_finish_rotation::<T, A>(d, after, bytes, end_index.0, next.0, k, false);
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
    //@ use std::cmp::Ordering;
    //@ use std::option::Option;

    /*@
    fix index_distance(a: usize, b: usize) -> usize {
        if a < b { b - a } else { a - b }
    }

    fix index_order(a: usize, b: usize) -> Ordering {
        if a < b { Ordering::Less } else if a == b { Ordering::Equal } else { Ordering::Greater }
    }
    @*/

    /// Returns the index in the underlying buffer for a given logical element index.
    #[inline]
    pub(super) fn wrap_index(logical_index: usize, capacity: usize) -> WrappedIndex
    //@ req true;
    //@ ens result.0 == wrap_once(logical_index, capacity) &*& 0 <= result.0 &*& result.0 <= usize::MAX;
    //@ on_unwind_ens false;
    /*@ safety_proof {
        let r = call();
        close <WrappedIndex>.own(_t, r);
    } @*/
    {
        debug_assert!(
            (logical_index == 0 && capacity == 0)
                || logical_index < capacity
                || (logical_index - capacity) < capacity
        );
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

    /*@
    pred <collections::vec_deque::index::WrappedIndex>.own(t, v) = 0 <= v.0 &*& v.0 <= usize::MAX;

    pred <collections::vec_deque::index::WrappedIndex>.share(k, t, l) =
        exists(?v) &*& [_]frac_borrow(k, mk_points_to::<WrappedIndex>(l, v));

    lem collections::vec_deque::index::WrappedIndex_share_mono(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *WrappedIndex)
        req [_]collections::vec_deque::index::WrappedIndex_share(k, t, l) &*& lifetime_inclusion(k1, k) == true;
        ens [_]collections::vec_deque::index::WrappedIndex_share(k1, t, l);
    {
        open collections::vec_deque::index::WrappedIndex_share(k, t, l);
        open exists(?v);
        frac_borrow_mono(k, k1, mk_points_to::<WrappedIndex>(l, v));
        close exists(v);
        close collections::vec_deque::index::WrappedIndex_share(k1, t, l);
        leak collections::vec_deque::index::WrappedIndex_share(k1, t, l);
    }

    lem collections::vec_deque::index::WrappedIndex_share_full(k: lifetime_t, t: thread_id_t, l: *WrappedIndex)
        req atomic_mask(MaskTop) &*& full_borrow(k, collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l)) &*& [?q]lifetime_token(k) &*& ref_origin(l) == l;
        ens atomic_mask(MaskTop) &*& [_]collections::vec_deque::index::WrappedIndex_share(k, t, l) &*& [q]lifetime_token(k);
    {
        let klong = open_full_borrow_strong_m(k, collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l), q);
        open collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l)();
        close_points_to(l);
        assert *l |-> ?v;
        {
            pred Bounds() = collections::vec_deque::index::WrappedIndex_own(t, v);
            produce_lem_ptr_chunk full_borrow_convert_strong(Bounds, mk_points_to::<WrappedIndex>(l, v), klong, collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l))() {
                open Bounds();
                open mk_points_to::<WrappedIndex>(l, v)();
                open_points_to(l);
                close collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l)();
            } {
                close Bounds();
                close mk_points_to::<WrappedIndex>(l, v)();
                close_full_borrow_strong_m(klong, collections::vec_deque::index::WrappedIndex_full_borrow_content(t, l), mk_points_to::<WrappedIndex>(l, v));
            }
        }
        full_borrow_mono(klong, k, mk_points_to::<WrappedIndex>(l, v));
        full_borrow_into_frac_m(k, mk_points_to::<WrappedIndex>(l, v));
        close exists(v);
        close collections::vec_deque::index::WrappedIndex_share(k, t, l);
        leak collections::vec_deque::index::WrappedIndex_share(k, t, l);
    }

    lem collections::vec_deque::index::init_ref_WrappedIndex(p: *WrappedIndex)
        req atomic_mask(Nlft) &*& ref_init_perm(p, ?l) &*&
            [_]collections::vec_deque::index::WrappedIndex_share(?k, ?t, l) &*& [?q]lifetime_token(k);
        ens atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
            [_]collections::vec_deque::index::WrappedIndex_share(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
    {
        open collections::vec_deque::index::WrappedIndex_share(k, t, l);
        open exists(?v);
        deque_init_ref_snapshot(p, k, l, v);
        close exists(v);
        close collections::vec_deque::index::WrappedIndex_share(k, t, p);
        leak collections::vec_deque::index::WrappedIndex_share(k, t, p);
    }
    @*/

    impl WrappedIndex {
        /// The newly constructed index has to be in-bounds for the VecDeque
        /// that uses the index.
        #[inline(always)]
        pub(super) fn from_arbitrary_number(index: usize) -> Self
        //@ req true;
        //@ ens result.0 == index;
        //@ on_unwind_ens false;
        /*@ safety_proof {
            let r = call();
            close <WrappedIndex>.own(_t, r);
        } @*/
        {
            Self(index)
        }

        /// Safety invariant: the newly constructed index must still be in-bounds for the VecDeque
        #[inline(always)]
        pub(super) unsafe fn add(self, offset: usize) -> Self
        //@ req 0 <= self.0 &*& self.0 + offset <= usize::MAX;
        //@ ens result.0 == self.0 + offset;
        //@ on_unwind_ens false;
        {
            Self(self.0 + offset)
        }

        /// Safety invariant: the newly constructed index must still be in-bounds for the VecDeque
        #[inline(always)]
        pub(super) unsafe fn sub(self, offset: usize) -> Self
        //@ req offset <= self.0 &*& self.0 <= usize::MAX;
        //@ ens result.0 == self.0 - offset;
        //@ on_unwind_ens false;
        {
            debug_assert!(self.0 >= offset);
            Self(self.0 - offset)
        }

        #[inline(always)]
        pub(super) const fn zero() -> Self
        //@ req true;
        //@ ens result.0 == 0;
        //@ on_unwind_ens false;
        /*@ safety_proof {
            let r = call();
            close <WrappedIndex>.own(_t, r);
        } @*/
        {
            Self(0)
        }

        #[inline(always)]
        pub(super) fn abs_diff(self, other: Self) -> usize
        //@ req 0 <= self.0 &*& self.0 <= usize::MAX &*& 0 <= other.0 &*& other.0 <= usize::MAX;
        //@ ens result == index_distance(self.0, other.0);
        //@ on_unwind_ens false;
        /*@ safety_proof {
            open <WrappedIndex>.own(_t, self);
            open <WrappedIndex>.own(_t, other);
            call();
        } @*/
        {
            self.0.abs_diff(other.0)
        }

        #[inline(always)]
        pub(super) fn as_index(self) -> usize
        //@ req 0 <= self.0 &*& self.0 <= usize::MAX;
        //@ ens result == self.0;
        //@ on_unwind_ens false;
        /*@ safety_proof {
            open <WrappedIndex>.own(_t, self);
            call();
        } @*/
        {
            self.0
        }

        #[inline(always)]
        pub(super) fn is_zero(self) -> bool
        //@ req true;
        //@ ens result == (self.0 == 0);
        //@ on_unwind_ens false;
        /*@ safety_proof {
            open <WrappedIndex>.own(_t, self);
            call();
        } @*/
        {
            self.0 == 0
        }
    }

    impl core::ops::Add<usize> for WrappedIndex {
        // The output might not be wrapped anymore
        type Output = usize;

        #[inline(always)]
        fn add(self, rhs: usize) -> usize
        //@ req 0 <= self.0 &*& self.0 <= usize::MAX;
        //@ ens result == deque_wrapping_add(self.0, rhs);
        //@ on_unwind_ens false;
        /*@ safety_proof {
            open collections::vec_deque::index::WrappedIndex_own(_t, self);
            call();
        } @*/
        {
            index_add__VeriFast_wrapper(self.0, rhs)
        }
    }

    // Keep the trait call in the defining module for VeriFast's symbol lookup.
    pub(super) unsafe fn wrapped_index_sum__VeriFast_wrapper(index: WrappedIndex, offset: usize) -> usize
    //@ req 0 <= index.0 &*& index.0 <= usize::MAX;
    //@ ens result == deque_wrapping_add(index.0, offset);
    //@ on_unwind_ens false;
    {
        index + offset
    }

    // Rust's unchecked-overflow build wraps for all inputs to this safe trait
    // method. VeriFast checks arithmetic with a bounded mathematical addition.
    fn index_add__VeriFast_wrapper(a: usize, b: usize) -> usize
    //@ req true;
    //@ ens result == deque_wrapping_add(a, b);
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        a + b
    }

    pub(super) unsafe fn index_le__VeriFast_wrapper(a: &WrappedIndex, capacity: usize, len: usize) -> bool
    //@ req [?f](*a |-> ?left) &*& len <= capacity;
    //@ ens [f](*a |-> left) &*& result == (left.0 <= capacity - len);
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        <WrappedIndex as PartialOrd<usize>>::le(a, &(capacity - len))
    }

    pub(super) unsafe fn index_eq__VeriFast_wrapper(a: &WrappedIndex, b: &WrappedIndex) -> bool
    //@ req [?f](*a |-> ?left) &*& [?g](*b |-> ?right);
    //@ ens [f](*a |-> left) &*& [g](*b |-> right) &*& result == (left.0 == right.0);
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        <WrappedIndex as PartialEq<WrappedIndex>>::eq(a, b)
    }

    pub(super) unsafe fn index_lt__VeriFast_wrapper(a: WrappedIndex, b: &usize) -> bool
    //@ req [?g](*b |-> ?right);
    //@ ens [g](*b |-> right) &*& result == (a.0 < right);
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        <WrappedIndex as PartialOrd<usize>>::lt(&a, b)
    }

    pub(super) unsafe fn index_lt_ref__VeriFast_wrapper(a: &WrappedIndex, b: &usize) -> bool
    //@ req [?f](*a |-> ?left) &*& [?g](*b |-> ?right);
    //@ ens [f](*a |-> left) &*& [g](*b |-> right) &*& result == (left.0 < right);
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        <WrappedIndex as PartialOrd<usize>>::lt(a, b)
    }

    impl core::fmt::Display for WrappedIndex {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            self.0.fmt(f)
        }
    }

    impl core::cmp::PartialEq<usize> for WrappedIndex {
        #[inline(always)]
        fn eq(&self, other: &usize) -> bool
        //@ req [?f](*self |-> ?left) &*& [?g](*other |-> ?right);
        //@ ens [f](*self |-> left) &*& [g](*other |-> right) &*& result == (left.0 == right);
        //@ on_unwind_ens false;
        /*@ safety_proof {
            open collections::vec_deque::index::WrappedIndex_share(?k, _t, self);
            open exists(?v);
            assert [?ql]lifetime_token(k);
            let f = open_frac_borrow(k, mk_points_to::<WrappedIndex>(self, v), ql/2);
            open [f]mk_points_to::<WrappedIndex>(self, v)();
            assert [_]frac_borrow(?kr, usize_full_borrow_content(_t, other));
            assert [?qr]lifetime_token(kr);
            let g = open_frac_borrow(kr, usize_full_borrow_content(_t, other), qr/2);
            open [g]usize_full_borrow_content(_t, other)();
            assert [g](*other |-> ?right);
            let r = call();
            close [g]usize_full_borrow_content(_t, other)();
            close_frac_borrow(g, usize_full_borrow_content(_t, other));
            close [f]mk_points_to::<WrappedIndex>(self, v)();
            close_frac_borrow(f, mk_points_to::<WrappedIndex>(self, v));

        } @*/
        {
            //@ open_points_to(self);
            //@ let left_ref = precreate_ref(&(*self).0);
            //@ init_ref_readonly(left_ref, 1/2);
            //@ let right_ref = precreate_ref(other);
            //@ init_ref_readonly(right_ref, 1/2);
            let result = self.0.eq(unsafe { &*(other as *const usize) });
            //@ end_ref_readonly(right_ref);
            //@ end_ref_readonly(left_ref);
            //@ close_points_to(self, f);
            result
        }
    }

    unsafe fn usize_partial_cmp__VeriFast_wrapper(a: &usize, b: &usize) -> Option<Ordering>
    //@ req [?f](*a |-> ?left) &*& [?g](*b |-> ?right);
    //@ ens [f](*a |-> left) &*& [g](*b |-> right) &*& result == std::option::Option::Some(index_order(left, right));
    //@ on_unwind_ens false;
    //@ assume_correct
    {
        <usize as PartialOrd<usize>>::partial_cmp(a, b)
    }

    impl core::cmp::PartialOrd<usize> for WrappedIndex {
        #[inline(always)]
        fn partial_cmp(&self, other: &usize) -> Option<Ordering>
        //@ req [?f](*self |-> ?left) &*& [?g](*other |-> ?right);
        //@ ens [f](*self |-> left) &*& [g](*other |-> right) &*& result == std::option::Option::Some(index_order(left.0, right));
        //@ on_unwind_ens false;
        /*@ safety_proof {
            open collections::vec_deque::index::WrappedIndex_share(?k, _t, self);
            open exists(?v);
            assert [?ql]lifetime_token(k);
            let f = open_frac_borrow(k, mk_points_to::<WrappedIndex>(self, v), ql/2);
            open [f]mk_points_to::<WrappedIndex>(self, v)();
            assert [_]frac_borrow(?kr, usize_full_borrow_content(_t, other));
            assert [?qr]lifetime_token(kr);
            let g = open_frac_borrow(kr, usize_full_borrow_content(_t, other), qr/2);
            open [g]usize_full_borrow_content(_t, other)();
            assert [g](*other |-> ?right);
            let r = call();
            close [g]usize_full_borrow_content(_t, other)();
            close_frac_borrow(g, usize_full_borrow_content(_t, other));
            close [f]mk_points_to::<WrappedIndex>(self, v)();
            close_frac_borrow(f, mk_points_to::<WrappedIndex>(self, v));
            close <std::cmp::Ordering>.own(_t, index_order(v.0, right));
            close <std::option::Option<std::cmp::Ordering>>.own(_t, r);
        } @*/
        {
            //@ open_points_to(self);
            //@ let left_ref = precreate_ref(&(*self).0);
            //@ init_ref_readonly(left_ref, 1/2);
            //@ let right_ref = precreate_ref(other);
            //@ init_ref_readonly(right_ref, 1/2);
            let left_view = &self.0;
            let right_view = unsafe { &*(other as *const usize) };
            //@ let views = begin_lifetime();
            //@ close ref_initialized_::<usize>(left_ref)();
            //@ borrow(views, ref_initialized_::<usize>(left_ref));
            //@ full_borrow_into_frac(views, ref_initialized_::<usize>(left_ref));
            //@ close ref_initialized_::<usize>(right_ref)();
            //@ borrow(views, ref_initialized_::<usize>(right_ref));
            //@ full_borrow_into_frac(views, ref_initialized_::<usize>(right_ref));
            let result = unsafe { usize_partial_cmp__VeriFast_wrapper(left_view, right_view) };
            //@ end_lifetime(views);
            //@ borrow_end(views, ref_initialized_::<usize>(right_ref));
            //@ open ref_initialized_::<usize>(right_ref)();
            //@ borrow_end(views, ref_initialized_::<usize>(left_ref));
            //@ open ref_initialized_::<usize>(left_ref)();
            //@ end_ref_readonly(right_ref);
            //@ end_ref_readonly(left_ref);
            //@ close_points_to(self, f);
            result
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

unsafe fn expect_element__VeriFast_wrapper<'a, T>(value: Option<&'a mut T>) -> &'a mut T
//@ req <std::option::Option<&'a mut T>>.own(currentThread, value);
//@ ens full_borrow('a, <T>.full_borrow_content(currentThread, result)) &*& value == std::option::Option::Some(result);
//@ on_unwind_ens value == std::option::Option::None;
//@ assume_correct
{
    value.expect("out of bounds access")
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> IndexMut<usize> for VecDeque<T, A> {
    #[inline]
    fn index_mut<'a>(&'a mut self, index: usize) -> &'a mut T
    /*@
    req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
        exists::<option<VecDeque<T, A>>>(?fixed) &*&
        match fixed {
            none => full_borrow('a, <VecDeque<T, A>>.full_borrow_content(currentThread, self)),
            some(d) => lifetime_inclusion('a, lft_of_type::<A>()) == true &*&
                full_borrow('a, deque_element_loan::<T, A>(currentThread, self, d))
        };
    @*/
    //@ ens thread_token(currentThread) &*& [q]lifetime_token('a) &*& full_borrow('a, <T>.full_borrow_content(currentThread, result));
    //@ on_unwind_ens false;
    /*@ safety_proof { close exists::<option<VecDeque<T, A>>>(none); call(); } @*/
    {
        let value = self.get_mut/*@::<T, A, 'a>@*/(index);
        /*@
        match value {
            Option::None => {}
            Option::Some(element) => { close_ref_mut_own::<'a, T>(currentThread, element); }
        }
        @*/
        //@ close <std::option::Option<&'a mut T>>.own(currentThread, value);
        unsafe { expect_element__VeriFast_wrapper/*@::<T, 'a>@*/(value) }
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
    use core::num::NonZeroU8;
    use core::{kani, mem, ptr, slice};

    use super::TryReserveErrorKind::CapacityOverflow;
    use super::{
        Allocator, Global, ManuallyDrop, RawVec, SizedTypeProperties, TryReserveError, VecDeque,
        WrappedIndex, cmp,
    };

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

    #[derive(Clone, Copy, PartialEq, kani::Arbitrary)]
    #[repr(align(16))]
    struct Align16([u64; 2]);

    #[derive(Clone, Copy, PartialEq, kani::Arbitrary)]
    #[repr(align(16))]
    struct Align16Zst;

    fn valid_index(index: usize, cap: usize) -> bool {
        index < cap || (cap == 0 && index == 0)
    }

    /// # Safety
    ///
    /// Every byte of a value may be initialized to `0x01`.
    unsafe trait ValidOnesPattern: Sized {}

    /// # Safety
    ///
    /// Every fully initialized byte pattern must represent a valid value.
    unsafe trait ValidAnyByte: ValidOnesPattern {}

    // SAFETY: Every byte pattern is valid for these integers and byte arrays.
    unsafe impl ValidOnesPattern for u8 {}
    unsafe impl ValidAnyByte for u8 {}
    unsafe impl ValidOnesPattern for u16 {}
    unsafe impl ValidAnyByte for u16 {}
    unsafe impl ValidOnesPattern for u64 {}
    unsafe impl ValidAnyByte for u64 {}
    unsafe impl ValidOnesPattern for [u8; 3] {}
    unsafe impl ValidAnyByte for [u8; 3] {}
    unsafe impl ValidOnesPattern for [u8; 2048] {}
    unsafe impl ValidAnyByte for [u8; 2048] {}

    // SAFETY: Align16 contains only two u64s and has no padding.
    unsafe impl ValidOnesPattern for Align16 {}
    unsafe impl ValidAnyByte for Align16 {}

    // SAFETY: These types have no bytes to initialize.
    unsafe impl ValidOnesPattern for () {}
    unsafe impl ValidAnyByte for () {}
    unsafe impl ValidOnesPattern for Align16Zst {}
    unsafe impl ValidAnyByte for Align16Zst {}

    // SAFETY: The byte 0x01 represents true and a nonzero integer, respectively.
    unsafe impl ValidOnesPattern for bool {}
    unsafe impl ValidOnesPattern for NonZeroU8 {}

    // run-kani.sh reserves 12 object bits. The signed offset must represent
    // the address one past the allocation, including for cap..cap ranges.
    const MAX_ALLOCATION_BYTES: usize = (1 << (usize::BITS - 12 - 1)) - 1;

    fn alloc_raw_buffer<T>(capacity: usize) -> Option<RawVec<T>> {
        if T::IS_ZST {
            Some(RawVec::new())
        } else if capacity <= MAX_ALLOCATION_BYTES / mem::size_of::<T>() {
            RawVec::try_with_capacity_in(capacity, Global).ok()
        } else {
            None
        }
    }

    fn deque_with_initialized_buffer<T: ValidOnesPattern + Copy>() -> Option<VecDeque<T>> {
        let (cap, head, len) = kani::any();
        let buf = alloc_raw_buffer::<T>(cap)?;
        let cap = buf.capacity();
        if !valid_index(head, cap) || len > cap {
            return None;
        }
        if !T::IS_ZST && cap != 0 {
            // SAFETY: buf owns cap slots, and ValidOnesPattern permits initializing them this way.
            unsafe { ptr::write_bytes(buf.ptr(), 1, cap) };
        }
        Some(VecDeque { head: WrappedIndex::from_arbitrary_number(head), len, buf })
    }

    // Used for non-ZST buffers within MAX_ALLOCATION_BYTES, where the sum fits in usize.
    fn ring_add(start: usize, offset: usize, cap: usize) -> usize {
        let room = cap - start;
        if offset < room { start + offset } else { offset - room }
    }

    fn ring_distance(start: usize, end: usize, cap: usize) -> usize {
        if end >= start { end - start } else { cap - (start - end) }
    }

    fn cover_push_wrap(head: usize, len: usize, cap: usize) {
        kani::cover(len < cap - head, "push before the end of the buffer");
        kani::cover(len >= cap - head, "push wraps around the buffer");
    }

    fn verify_push_unchecked<T: ValidOnesPattern + kani::Arbitrary + Copy + PartialEq>(
        cover: impl FnOnce(usize, usize, usize),
    ) {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let cap = deque.capacity();
        let head = deque.head.as_index();
        if deque.len == cap {
            deque.len = 0;
            return;
        }
        kani::cover(cap > 1024, "push with spare capacity in a buffer larger than 1024 slots");
        cover(head, deque.len, cap);
        let tail = deque.to_wrapped_index(deque.len).as_index();
        let value = kani::any();
        // SAFETY: the deque has space for one more element.
        unsafe {
            deque.push_unchecked(value);
            assert!(deque.ptr().add(tail).read() == value);
        }
        deque.len = 0;
    }

    fn verify_buffer_read<T: ValidOnesPattern + kani::Arbitrary + Copy + PartialEq>() {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let index: usize = kani::any();
        if index >= deque.capacity() {
            deque.len = 0;
            return;
        }
        kani::cover(
            deque.capacity() > 1024,
            "read an initialized slot in a buffer larger than 1024 slots",
        );
        let value = kani::any();
        // SAFETY: index identifies a slot, and the write initializes the value being read.
        unsafe {
            deque.ptr().add(index).write(value);
            assert!(deque.buffer_read(WrappedIndex::from_arbitrary_number(index)) == value);
        }
        deque.len = 0;
    }

    fn verify_buffer_write<T: ValidOnesPattern + kani::Arbitrary + Copy + PartialEq>() {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let index: usize = kani::any();
        if index >= deque.capacity() {
            deque.len = 0;
            return;
        }
        kani::cover(deque.capacity() > 1024, "write a slot in a buffer larger than 1024 slots");
        let value = kani::any();
        // SAFETY: index identifies a writable slot in the deque.
        unsafe {
            assert!(
                *deque.buffer_write(WrappedIndex::from_arbitrary_number(index), value) == value
            );
        }
        deque.len = 0;
    }

    fn cover_empty_buffer(cap: usize) {
        kani::cover(cap == 0, "empty range in a zero-capacity buffer");
    }

    fn verify_buffer_range<T: ValidOnesPattern + Copy>(cover: impl FnOnce(usize)) {
        let Some(deque) = deque_with_initialized_buffer::<T>() else { return };
        // VecDeque::drop also calls buffer_range. Release the buffer directly so
        // the contract proof sees a single call.
        let deque = ManuallyDrop::new(deque);
        let cap = deque.capacity();
        let start: usize = kani::any();
        let end: usize = kani::any();
        if start <= end && end <= cap {
            // SAFETY: both endpoints are within the buffer or one past its end.
            let _ = unsafe { deque.buffer_range(start..end) };
            kani::cover(
                start < end && cap > 1024,
                "nonempty range in a buffer larger than 1024 slots",
            );
            kani::cover(
                cap > 0 && start == cap && end == cap,
                "empty range at the end of the buffer",
            );
            cover(cap);
        }
        // SAFETY: the elements are Copy and ManuallyDrop leaves the deque's buffer
        // for us to release exactly once.
        drop(unsafe { ptr::read(&deque.buf) });
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum CopyKind {
        Contiguous,
        Nonoverlapping,
    }

    // Check value preservation for three elements in addition to the symbolic-length contract check.
    const OBSERVED_COUNT: usize = 3;

    unsafe fn transfer<T>(
        deque: &mut VecDeque<T>,
        kind: CopyKind,
        src: WrappedIndex,
        dst: WrappedIndex,
        count: usize,
    ) {
        // SAFETY: the caller checks the bounds and overlap rule for this kind.
        unsafe {
            match kind {
                CopyKind::Contiguous => deque.copy(src, dst, count),
                CopyKind::Nonoverlapping => deque.copy_nonoverlapping(src, dst, count),
            }
        }
    }

    fn cover_wrap_copy(src: usize, dst: usize, count: usize, cap: usize) {
        let after = ring_distance(src, dst, cap) < count;
        let src_wraps = cap - src < count;
        let dst_wraps = cap - dst < count;
        let moves = count == OBSERVED_COUNT && src != dst;
        let gap = src.abs_diff(dst);
        kani::cover(moves && !src_wraps && !dst_wraps, "neither range wraps");
        kani::cover(
            moves && !after && !src_wraps && dst_wraps,
            "only destination wraps, destination before source",
        );
        kani::cover(
            moves && after && !src_wraps && dst_wraps,
            "only destination wraps, destination after source",
        );
        kani::cover(
            moves && !after && src_wraps && !dst_wraps,
            "only source wraps, destination before source",
        );
        kani::cover(
            moves && after && src_wraps && !dst_wraps,
            "only source wraps, destination after source",
        );
        kani::cover(
            moves && !after && src_wraps && dst_wraps,
            "both ranges wrap, destination before source",
        );
        kani::cover(
            moves && after && src_wraps && dst_wraps,
            "both ranges wrap, destination after source",
        );
        kani::cover(moves && cmp::min(gap, cap - gap) < count, "distinct overlapping ranges");
    }

    fn verify_copy<T: ValidAnyByte + Copy>(kind: CopyKind) {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let cap = deque.capacity();
        let src: usize = kani::any();
        let dst: usize = kani::any();
        let count: usize = kani::any();
        let slot: usize = kani::any();
        let byte: usize = kani::any();
        if !valid_index(src, cap)
            || !valid_index(dst, cap)
            || !valid_index(slot, cap)
            || count > cap
            || (!T::IS_ZST && byte >= mem::size_of::<T>())
        {
            deque.len = 0;
            return;
        }
        let gap = src.abs_diff(dst);
        let src_room = cap - src;
        let dst_room = cap - dst;
        if count > src_room
            || count > dst_room
            || (kind == CopyKind::Nonoverlapping && !T::IS_ZST && gap < count)
        {
            deque.len = 0;
            return;
        }
        let from = WrappedIndex::from_arbitrary_number(src);
        let to = WrappedIndex::from_arbitrary_number(dst);
        // SAFETY: The input checks establish the transfer bounds and overlap rule.
        // ValidAnyByte permits changing the observed byte without invalidating a slot.
        unsafe {
            if !T::IS_ZST && count == OBSERVED_COUNT {
                let offset = ring_distance(dst, slot, cap);
                let original = if offset < count { ring_add(src, offset, cap) } else { slot };
                let value: u8 = kani::any();
                deque.ptr().add(original).cast::<u8>().add(byte).write(value);
                transfer(&mut deque, kind, from, to, OBSERVED_COUNT);
                assert!(deque.ptr().add(slot).cast::<u8>().add(byte).read() == value);
            } else {
                transfer(&mut deque, kind, from, to, count);
            }
        }
        kani::cover(count > 1024, "copy more than 1024 slots");
        deque.len = 0;
    }

    fn cover_long_wrap(_: usize, _: usize, count: usize, _: usize) {
        kani::cover(count > 1024, "wrapped-copy contract with more than 1024 slots");
    }

    fn cover_u8_wrap(src: usize, dst: usize, count: usize, cap: usize) {
        cover_long_wrap(src, dst, count, cap);
        cover_wrap_copy(src, dst, count, cap);
    }

    fn verify_wrap_copy<T: ValidOnesPattern + Copy>(
        cover: impl FnOnce(usize, usize, usize, usize),
    ) {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let cap = deque.capacity();
        let src: usize = kani::any();
        let dst: usize = kani::any();
        let count: usize = kani::any();
        if !valid_index(src, cap) || !valid_index(dst, cap) || count > cap {
            deque.len = 0;
            return;
        }
        let gap = src.abs_diff(dst);
        if cmp::min(gap, cap - gap) > cap - count {
            deque.len = 0;
            return;
        }
        let from = WrappedIndex::from_arbitrary_number(src);
        let to = WrappedIndex::from_arbitrary_number(dst);
        // SAFETY: the inputs satisfy the ring geometry and overlap rule.
        unsafe { deque.wrap_copy(from, to, count) };
        cover(src, dst, count, cap);
        deque.len = 0;
    }

    fn verify_copy_slice<T: ValidAnyByte + Copy>() {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let cap = deque.capacity();
        let dst: usize = kani::any();
        let count: usize = kani::any();
        let slot: usize = kani::any();
        let byte: usize = kani::any();
        if !valid_index(dst, cap)
            || !valid_index(slot, cap)
            || count > cap
            || (!T::IS_ZST && byte >= mem::size_of::<T>())
        {
            deque.len = 0;
            return;
        }
        let buf = if T::IS_ZST {
            RawVec::<T>::new()
        } else {
            let Ok(buf) = RawVec::<T>::try_with_capacity_in(count, Global) else {
                deque.len = 0;
                return;
            };
            buf
        };
        let to = WrappedIndex::from_arbitrary_number(dst);
        // SAFETY: Both buffers own disjoint allocations for nonempty non-ZST ranges.
        // ValidAnyByte permits the byte writes, and the source is initialized before slicing.
        unsafe {
            if !T::IS_ZST && count != 0 {
                ptr::write_bytes(buf.ptr(), 1, count);
            }
            if !T::IS_ZST && count == OBSERVED_COUNT {
                let offset = ring_distance(dst, slot, cap);
                let value: u8 = kani::any();
                if offset < count {
                    buf.ptr().add(offset).cast::<u8>().add(byte).write(value);
                } else {
                    deque.ptr().add(slot).cast::<u8>().add(byte).write(value);
                }
                deque.copy_slice(to, slice::from_raw_parts(buf.ptr(), OBSERVED_COUNT));
                assert!(deque.ptr().add(slot).cast::<u8>().add(byte).read() == value);
            } else {
                deque.copy_slice(to, slice::from_raw_parts(buf.ptr(), count));
            }
        }
        kani::cover(count > 1024 && count <= cap - dst, "one-segment copy of more than 1024 slots");
        kani::cover(count > cap - dst, "two-segment copy");
        deque.len = 0;
    }

    macro_rules! contract_harnesses {
        (
            #[kani::proof_for_contract(VecDeque::<T>::$target:ident)]
            $body:ident $(, $arg:expr)*;
            $($name:ident: $ty:ty),+ $(,)?
        ) => {
            contract_harnesses!(@cases $target, $body, ($($arg),*); $($name: $ty),+);
        };
        (@cases $target:ident, $body:ident, $args:tt; $($name:ident: $ty:ty),+) => {
            $(
                contract_harnesses!(@case $target, $body, $args; $name: $ty);
            )+
        };
        (@case $target:ident, $body:ident, ($($arg:expr),*); $name:ident: $ty:ty) => {
            #[kani::proof_for_contract(VecDeque::<$ty>::$target)]
            fn $name() {
                $body::<$ty>($($arg),*);
            }
        };
    }

    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::push_unchecked)]
        verify_push_unchecked, cover_push_wrap;
        check_push_unchecked_u8: u8,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::push_unchecked)]
        verify_push_unchecked, |_, _, _| {};
        check_push_unchecked_u64: u64,
        check_push_unchecked_align16_zst: Align16Zst, check_push_unchecked_nonzero: NonZeroU8,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::buffer_read)]
        verify_buffer_read;
        check_buffer_read_u8: u8, check_buffer_read_u64: u64,
        check_buffer_read_zst: (), check_buffer_read_bool: bool,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::buffer_write)]
        verify_buffer_write;
        check_buffer_write_u8: u8, check_buffer_write_zst: (),
        check_buffer_write_align16: Align16, check_buffer_write_nonzero: NonZeroU8,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::buffer_range)]
        verify_buffer_range, cover_empty_buffer;
        check_buffer_range_u8: u8, check_buffer_range_u64: u64,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::buffer_range)]
        verify_buffer_range, |_| {};
        check_buffer_range_zst: (),
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::copy)]
        verify_copy, CopyKind::Contiguous;
        check_copy_u8: u8, check_copy_u64: u64, check_copy_zst: (),
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::copy_nonoverlapping)]
        verify_copy, CopyKind::Nonoverlapping;
        check_copy_nonoverlapping_u8: u8, check_copy_nonoverlapping_u64: u64,
        check_copy_nonoverlapping_zst: (), check_copy_nonoverlapping_align16_zst: Align16Zst,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::wrap_copy)]
        verify_wrap_copy, cover_u8_wrap;
        check_wrap_copy_u8: u8,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::wrap_copy)]
        verify_wrap_copy, cover_long_wrap;
        check_wrap_copy_zst: (),
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::copy_slice)]
        verify_copy_slice;
        check_copy_slice_u8: u8, check_copy_slice_u16: u16,
        check_copy_slice_zst: (), check_copy_slice_align16_zst: Align16Zst,
    );

    fn verify_handle_capacity_increase<T: ValidOnesPattern + Copy>(
        cover: impl FnOnce(usize, usize, usize, usize),
    ) {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let (cap, len, head) = (deque.capacity(), deque.len, deque.head.as_index());
        let old_cap: usize = kani::any();
        if old_cap > cap || len > old_cap || !valid_index(head, old_cap) {
            deque.len = 0;
            return;
        }
        // SAFETY: the initialized buffer covers cap slots, and the metadata fits old_cap.
        unsafe { deque.handle_capacity_increase(old_cap) };
        cover(cap, len, head, old_cap);
        deque.len = 0;
    }

    fn cover_capacity_increase(cap: usize, len: usize, head: usize, old_cap: usize) {
        let wrapped = head > old_cap - len;
        let head_len = old_cap - head;
        let tail_len = len.saturating_sub(head_len);
        let move_tail = head_len > tail_len && cap - old_cap >= tail_len;
        kani::cover(!wrapped, "A: the deque is contiguous");
        kani::cover(wrapped && move_tail, "B: move the tail");
        kani::cover(wrapped && !move_tail, "C: move the head");
        kani::cover(cap > 1024, "capacity increase to more than 1024 slots");
    }

    #[cfg(not(test))]
    fn verify_from_contiguous_raw_parts_in<T: ValidOnesPattern + Copy>(
        cover: impl FnOnce(usize, usize, usize),
    ) {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let cap = if T::IS_ZST { kani::any() } else { deque.capacity() };
        let (len, start) = (deque.len, deque.head.as_index());
        if !valid_index(start, cap) || len > cap - start {
            deque.len = 0;
            return;
        }

        let deque = ManuallyDrop::new(deque);
        let end = start + len;
        // SAFETY: the allocation came from Global, all slots are initialized, and the range
        // fits within cap with a valid start. ManuallyDrop lets result take ownership.
        let mut result =
            unsafe { VecDeque::from_contiguous_raw_parts_in(deque.ptr(), start..end, cap, Global) };
        cover(cap, start, end);
        result.len = 0;
    }

    #[cfg(not(test))]
    fn cover_raw_parts(cap: usize, start: usize, end: usize) {
        kani::cover(cap == 0 && start == 0 && end == 0, "empty range with zero capacity");
        kani::cover(start == end && end < cap, "empty range inside an allocation");
        kani::cover(start < end && cap > 1024, "nonempty range in more than 1024 slots");
    }

    fn verify_abort_shrink<T: ValidOnesPattern + Copy>(
        cover: impl FnOnce(usize, usize, usize, usize),
    ) {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let (cap, len, old_head) = (deque.capacity(), deque.len, deque.head);
        let target: usize = kani::any();
        if target >= cap || len > target {
            deque.len = 0;
            return;
        }

        let old_head = old_head.as_index();
        let old_head_room = cap - old_head;
        let head = if len > old_head_room {
            target - old_head_room
        } else if len == 0 || old_head >= target {
            0
        } else {
            old_head
        };
        deque.head = WrappedIndex::from_arbitrary_number(head);
        // SAFETY: the buffer is initialized and head is the prepared index for target.
        unsafe { deque.abort_shrink(WrappedIndex::from_arbitrary_number(old_head), target) };
        cover(cap, len, head, target);
        deque.len = 0;
    }

    fn cover_abort_shrink(cap: usize, len: usize, head: usize, target: usize) {
        let wrapped = head > target - len;
        let head_len = target - head;
        let tail_len = len.saturating_sub(head_len);
        let move_tail = tail_len <= cmp::min(head_len, cap - target);
        kani::cover(!wrapped, "prepared deque is contiguous");
        kani::cover(wrapped && move_tail, "move the tail beyond the shrink target");
        kani::cover(wrapped && !move_tail, "restore the old head");
        kani::cover(cap > 1024, "abort shrink with more than 1024 slots");
    }

    fn verify_rotate_left_inner<T: ValidOnesPattern + Copy>(
        cover: impl FnOnce(usize, usize, usize),
    ) {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let mid: usize = kani::any();
        if mid > deque.len / 2 {
            deque.len = 0;
            return;
        }
        let cap = deque.capacity();
        let dst = deque.to_wrapped_index(deque.len).as_index();
        // SAFETY: the rotation amount is at most half the length.
        unsafe { deque.rotate_left_inner(mid) };
        cover(mid, cap, dst);
        deque.len = 0;
    }

    fn verify_rotate_right_inner<T: ValidOnesPattern + Copy>(
        cover: impl FnOnce(usize, usize, usize),
    ) {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let k: usize = kani::any();
        if k > deque.len / 2 {
            deque.len = 0;
            return;
        }
        let cap = deque.capacity();
        let dst = deque.wrap_sub(deque.head, k).as_index();
        // SAFETY: the rotation amount is at most half the length.
        unsafe { deque.rotate_right_inner(k) };
        cover(k, cap, dst);
        deque.len = 0;
    }

    fn cover_rotation(count: usize, cap: usize, dst: usize) {
        kani::cover(count == 0, "rotate by zero");
        kani::cover(count > cap - dst, "nonzero rotation writes across the ring boundary");
        kani::cover(cap > 1024 && count != 0, "rotate in a buffer larger than 1024 slots");
    }

    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::handle_capacity_increase)]
        verify_handle_capacity_increase, cover_capacity_increase;
        check_handle_capacity_increase_u8: u8,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::handle_capacity_increase)]
        verify_handle_capacity_increase, |_, _, _, _| {};
        check_handle_capacity_increase_u64: u64, check_handle_capacity_increase_zst: (),
    );
    #[cfg(not(test))]
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::from_contiguous_raw_parts_in)]
        verify_from_contiguous_raw_parts_in, cover_raw_parts;
        check_from_contiguous_raw_parts_in_u8: u8,
    );
    #[cfg(not(test))]
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::from_contiguous_raw_parts_in)]
        verify_from_contiguous_raw_parts_in, |_, _, _| {};
        check_from_contiguous_raw_parts_in_u64: u64, check_from_contiguous_raw_parts_in_zst: (),
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::abort_shrink)]
        verify_abort_shrink, cover_abort_shrink;
        check_abort_shrink_u8: u8,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::abort_shrink)]
        verify_abort_shrink, |_, _, _, _| {};
        check_abort_shrink_u64: u64,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::rotate_left_inner)]
        verify_rotate_left_inner, cover_rotation;
        check_rotate_left_inner_u8: u8,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::rotate_left_inner)]
        verify_rotate_left_inner, |_, _, _| {};
        check_rotate_left_inner_u64: u64, check_rotate_left_inner_zst: (),
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::rotate_right_inner)]
        verify_rotate_right_inner, cover_rotation;
        check_rotate_right_inner_u8: u8,
    );
    contract_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::rotate_right_inner)]
        verify_rotate_right_inner, |_, _, _| {};
        check_rotate_right_inner_u64: u64, check_rotate_right_inner_zst: (),
    );

    #[cfg(not(test))]
    #[kani::proof]
    fn check_from_exhausted_into_iter() {
        if kani::any() {
            let deque: VecDeque<u8> = super::Vec::new().into_iter().collect();
            assert!(deque.is_empty() && deque.capacity() == 0 && deque.head.is_zero());
            kani::cover(deque.is_empty(), "convert an empty Vec with no allocation");
            return;
        }

        let mut vec = super::Vec::<u8>::with_capacity(2);
        vec.push(1);
        vec.push(2);
        let base = vec.as_ptr();
        assert!(vec.capacity() == 2);
        let mut iter = vec.into_iter();
        assert!(iter.next() == Some(1));
        if kani::any() {
            let mut deque: VecDeque<u8> = iter.collect();
            assert!(deque.capacity() == 2 && deque.ptr() == base.cast_mut());
            assert!(valid_index(deque.head.as_index(), deque.capacity()));
            assert!(deque.len() == 1 && deque.front() == Some(&2));
            deque.push_back(4);
            assert!(deque.len() == 2 && deque[0] == 2 && deque[1] == 4);
            kani::cover(deque.len() == 2, "partially consumed Vec retains its remaining element");
            return;
        }

        assert!(iter.next() == Some(2));
        assert!(iter.as_slice().is_empty());
        assert!(iter.as_slice().as_ptr() == base.wrapping_add(2));
        let mut deque: VecDeque<u8> = iter.collect();
        assert!(deque.capacity() == 2 && deque.ptr() == base.cast_mut());
        assert!(valid_index(deque.head.as_index(), deque.capacity()));
        assert!(deque.is_empty());
        deque.push_back(3);
        deque.push_back(4);
        assert!(deque.len() == 2 && deque[0] == 3 && deque[1] == 4);
        kani::cover(deque.len() == 2, "exhausted a full Vec and refilled its buffer");
    }

    fn verify_reserve_capacity_overflow(
        reserve_u8: impl FnOnce(&mut VecDeque<u8>, usize) -> Result<(), TryReserveError>,
        reserve_u64: impl FnOnce(&mut VecDeque<u64>, usize) -> Result<(), TryReserveError>,
    ) {
        let mut nonempty = VecDeque::from([1u8]);
        let error = reserve_u8(&mut nonempty, usize::MAX);
        let overflow = matches!(error, Err(err) if err.kind() == CapacityOverflow);
        assert!(overflow);
        assert!(nonempty.len() == 1 && nonempty.front() == Some(&1));
        kani::cover(overflow, "length addition overflows");

        let mut empty = VecDeque::<u64>::new();
        let oversized = isize::MAX as usize / mem::size_of::<u64>() + 1;
        let error = reserve_u64(&mut empty, oversized);
        let overflow = matches!(error, Err(err) if err.kind() == CapacityOverflow);
        assert!(overflow);
        assert!(empty.is_empty() && empty.capacity() == 0);
        kani::cover(overflow, "allocation layout overflows");
    }

    #[kani::proof]
    fn check_try_reserve_capacity_overflow() {
        verify_reserve_capacity_overflow(VecDeque::try_reserve, VecDeque::try_reserve);
    }

    #[kani::proof]
    fn check_try_reserve_exact_capacity_overflow() {
        verify_reserve_capacity_overflow(VecDeque::try_reserve_exact, VecDeque::try_reserve_exact);
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_reserve_capacity_overflow_panics() {
        let mut deque = VecDeque::from([1u8]);
        deque.reserve(usize::MAX);
    }

    #[kani::proof]
    #[kani::should_panic]
    fn check_reserve_exact_capacity_overflow_panics() {
        let mut deque = VecDeque::from([1u8]);
        deque.reserve_exact(usize::MAX);
    }

    #[derive(Clone, kani::Arbitrary)]
    #[repr(transparent)]
    struct NoopDrop(u8);

    impl Drop for NoopDrop {
        fn drop(&mut self) {}
    }

    // SAFETY: NoopDrop is transparent over u8.
    unsafe impl ValidOnesPattern for NoopDrop {}

    fn deque_with_initialized_elements<T: ValidOnesPattern>(
        cap: usize,
        head: usize,
        len: usize,
    ) -> Option<VecDeque<T>> {
        let buf = alloc_raw_buffer::<T>(cap)?;
        let cap = buf.capacity();
        if !valid_index(head, cap) || len > cap {
            return None;
        }
        if !T::IS_ZST && len != 0 {
            // SAFETY: The two live ranges fit in the allocation and are disjoint because len <= cap.
            // ValidOnesPattern permits initializing both ranges with 0x01.
            let first = cmp::min(len, cap - head);
            unsafe {
                ptr::write_bytes(buf.ptr().add(head), 1, first);
                ptr::write_bytes(buf.ptr(), 1, len - first);
            }
        }
        Some(VecDeque { head: WrappedIndex::from_arbitrary_number(head), len, buf })
    }

    struct SymbolicIter<T> {
        remaining: usize,
        item: core::marker::PhantomData<T>,
    }

    impl<T: kani::Arbitrary> SymbolicIter<T> {
        fn new(remaining: usize) -> Self {
            Self { remaining, item: core::marker::PhantomData }
        }
    }

    impl<T: kani::Arbitrary> Iterator for SymbolicIter<T> {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            self.nth(0)
        }

        fn nth(&mut self, index: usize) -> Option<T> {
            let remaining = self.remaining;
            self.remaining = remaining.saturating_sub(index.saturating_add(1));
            (index < remaining).then(kani::any)
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            (self.remaining, Some(self.remaining))
        }
    }

    // Instantiate the real fold callback at the last index of a symbolic
    // prefix. Varying the prefix length reaches any legal iteration index.
    struct SingleStepEnumerateFold<I>(core::marker::PhantomData<I>);

    impl<I: Iterator> SingleStepEnumerateFold<I> {
        fn fold<Acc, Fold>(mut iter: core::iter::Enumerate<I>, init: Acc, mut fold: Fold) -> Acc
        where
            Fold: FnMut(Acc, (usize, I::Item)) -> Acc,
        {
            if let Some(last) = iter.size_hint().0.checked_sub(1) {
                fold(init, iter.nth(last).unwrap())
            } else {
                init
            }
        }
    }

    fn verify_write_iter_step<T: ValidOnesPattern + kani::Arbitrary>(
        cover: impl FnOnce(usize, usize, usize, bool),
    ) {
        let (cap, head, len, count, initial) = kani::any();
        let Some(deque) = deque_with_initialized_elements::<T>(cap, head, len) else { return };
        let mut deque = ManuallyDrop::new(deque);
        let cap = deque.capacity();
        let dst: usize = kani::any();
        if valid_index(dst, cap) && count <= cap - dst && initial <= usize::MAX - count {
            let mut written = initial;
            // SAFETY: At most count items fit in the contiguous destination and written cannot
            // overflow. The single modeled write initializes the last slot of the prefix.
            unsafe {
                deque.write_iter(
                    WrappedIndex::from_arbitrary_number(dst),
                    SymbolicIter::new(count),
                    &mut written,
                );
                if count != 0 {
                    ptr::drop_in_place(deque.ptr().add(dst + (count - 1)));
                }
            }
            assert_eq!(written, initial + usize::from(count != 0));
            cover(cap, count, initial, len != 0 && dst == head && count != 0);
        }

        // SAFETY: ManuallyDrop suppresses deque destruction. Any overwritten active value and
        // the remaining elements have inert destructors in these harnesses. Release buf once.
        unsafe { ptr::drop_in_place(&mut deque.buf) };
    }

    struct WriteIterLoopModel<T, A>(core::marker::PhantomData<(T, A)>);

    impl<T: Clone, A: Allocator> WriteIterLoopModel<T, A> {
        unsafe fn write_iter(
            deque: &mut VecDeque<T, A>,
            dst: WrappedIndex,
            mut iter: impl Iterator<Item = T>,
            written: &mut usize,
        ) {
            let (n, upper) = iter.size_hint();
            assert_eq!(upper, Some(n));
            assert!(n <= deque.capacity() - dst.as_index());
            if let Some(last) = n.checked_sub(1) {
                // Advance the real iterator before abstracting the writes. The
                // first segment borrows the iterator used by the second segment.
                let item = iter.nth(last).unwrap();
                assert_eq!(iter.size_hint(), (0, Some(0)));
                let initial = *written;
                let end = initial + n;
                let mut count = initial;
                let slots = ptr::slice_from_raw_parts_mut(
                    deque.ptr().wrapping_add(dst.as_index()).cast::<mem::MaybeUninit<T>>(),
                    if T::IS_ZST { 0 } else { n },
                );
                #[kani::loop_invariant(initial <= count && count <= end)]
                #[kani::loop_modifies(&count, slots)]
                while count < end {
                    // SAFETY: The invariant confines each write to the modeled segment.
                    unsafe { deque.buffer_write(dst.add(count - initial), item.clone()) };
                    count += 1;
                }
                *written = count;
            }
        }
    }

    fn verify_write_iter_wrapping<T: ValidOnesPattern + Clone + kani::Arbitrary>(
        cover: impl FnOnce(usize, usize, usize, usize),
    ) {
        let (cap, head, len, limit, count) = kani::any();
        let Some(deque) = deque_with_initialized_elements::<T>(cap, head, len) else { return };
        // The modeled elements have inert destructors. Release the allocation
        // directly so dropping a symbolic-length deque adds no second loop.
        let mut deque = ManuallyDrop::new(deque);
        let cap = deque.capacity();
        if limit <= cap - len && count <= limit {
            let dst = deque.to_wrapped_index(len).as_index();
            // SAFETY: At most limit elements fit in the spare ring starting at dst.
            let result = unsafe {
                deque.write_iter_wrapping(
                    WrappedIndex::from_arbitrary_number(dst),
                    SymbolicIter::new(count),
                    limit,
                )
            };
            assert_eq!(result, count);
            assert_eq!(deque.len, len + count);
            cover(cap, dst, count, limit);
        }
        // SAFETY: This is the sole owner of the allocation and it is manually dropped.
        unsafe { ptr::drop_in_place(&mut deque.buf) };
    }

    trait SkipRepeatAdvance: Iterator {
        fn advance_by(&mut self, count: usize) -> Result<(), core::num::NonZeroUsize> {
            self.advance_for_model(count)
        }

        fn advance_for_model(&mut self, count: usize) -> Result<(), core::num::NonZeroUsize>;
    }

    impl<I: Iterator> SkipRepeatAdvance for I {
        default fn advance_for_model(
            &mut self,
            count: usize,
        ) -> Result<(), core::num::NonZeroUsize> {
            // Kani resolves the default Iterator method by definition. Preserve
            // its Sized behavior for other iterators reached in these harnesses.
            let Some(count) = core::num::NonZeroUsize::new(count) else { return Ok(()) };
            self.try_fold(count, |left, _| core::num::NonZeroUsize::new(left.get() - 1))
                .map_or(Ok(()), Err)
        }
    }

    impl<T> SkipRepeatAdvance for core::iter::RepeatWith<fn() -> T> {
        fn advance_for_model(&mut self, _: usize) -> Result<(), core::num::NonZeroUsize> {
            // The growth harnesses supply a constant generator and the skipped
            // values have inert destructors. The real nth still calls next once.
            Ok(())
        }
    }

    // The common iterator stubs use the u8 path to identify the generic Iterator method.
    // The optional write_iter stub is instantiated with the harness's element type.
    macro_rules! iter_harnesses {
        (
            #[kani::$proof:ident $((VecDeque::<T>::$target:ident))?]
            $([#[kani::stub(VecDeque::<T>::$method:ident, $model:ident::<T, Global>::$replacement:ident)]])?
            $(#[kani::stub $stub_args:tt])*
            $verify:ident($($arg:expr),* $(,)?);
            $($name:ident: $ty:ty),+ $(,)?
        ) => {
            iter_harnesses!(@cases [
                #[kani::$proof $((VecDeque::<T>::$target))?]
                $([#[kani::stub(VecDeque::<T>::$method, $model::<T, Global>::$replacement)]])?
                $(#[kani::stub $stub_args])*
                $verify($($arg),*)
            ]; $($name: $ty),+);
        };
        (@cases $spec:tt; $($name:ident: $ty:ty),+) => {
            $(iter_harnesses!(@case $spec; $name: $ty);)+
        };
        (@case [
            #[kani::$proof:ident $((VecDeque::<T>::$target:ident))?]
            $([#[kani::stub(VecDeque::<T>::$method:ident, $model:ident::<T, Global>::$replacement:ident)]])?
            $(#[$stub:meta])*
            $verify:ident($($arg:expr),*)
        ]; $name:ident: $ty:ty) => {
            #[kani::$proof $((VecDeque::<$ty>::$target))?]
            $(#[kani::stub(VecDeque::<$ty>::$method, $model::<$ty, Global>::$replacement)])?
            $(#[$stub])*
            fn $name() {
                $verify::<$ty>($($arg),*);
            }
        };
    }

    iter_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::write_iter)]
        #[kani::stub(
            <core::iter::Enumerate<SymbolicIter<u8>> as core::iter::Iterator>::fold,
            SingleStepEnumerateFold::<SymbolicIter<u8>>::fold
        )]
        verify_write_iter_step(|cap, count, initial, overwrites_head| {
            kani::cover(cap > 1024 && count != 0, "write into a buffer larger than 1024 slots");
            kani::cover(count == 1, "callback index is zero");
            kani::cover(count > 1, "callback index is nonzero");
            kani::cover(count != 0 && initial != 0, "increment a nonzero write count");
            kani::cover(overwrites_head, "write starts at the head of a nonempty deque");
        });
        check_write_iter_step_u8: u8,
    );
    iter_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::write_iter)]
        #[kani::stub(
            <core::iter::Enumerate<SymbolicIter<u8>> as core::iter::Iterator>::fold,
            SingleStepEnumerateFold::<SymbolicIter<u8>>::fold
        )]
        verify_write_iter_step(|_, _, _, _| {});
        check_write_iter_step_u64: u64,
        check_write_iter_step_bool: bool,
        check_write_iter_step_nonzero: NonZeroU8,
        check_write_iter_step_arr3: [u8; 3],
        check_write_iter_step_align16: Align16,
        check_write_iter_step_zst: (),
        check_write_iter_step_align16_zst: Align16Zst,
        check_write_iter_step_drop: NoopDrop,
    );

    iter_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::write_iter_wrapping)]
        [#[kani::stub(VecDeque::<T>::write_iter, WriteIterLoopModel::<T, Global>::write_iter)]]
        verify_write_iter_wrapping(|cap, dst, n, limit| {
            let room = cap - dst;
            kani::cover(cap > 1024 && n != 0, "write into a buffer larger than 1024 slots");
            kani::cover(n == 0, "iterator yields zero items");
            kani::cover(n != 0 && n < room && limit <= room, "write strictly before the end");
            kani::cover(n != 0 && n == room && limit == room, "write exactly to the end");
            kani::cover(n > room, "write in both segments");
        });
        check_write_iter_wrapping_u8: u8,
    );
    iter_harnesses!(
        #[kani::proof_for_contract(VecDeque::<T>::write_iter_wrapping)]
        [#[kani::stub(VecDeque::<T>::write_iter, WriteIterLoopModel::<T, Global>::write_iter)]]
        verify_write_iter_wrapping(|_, _, _, _| {});
        check_write_iter_wrapping_u64: u64,
        check_write_iter_wrapping_bool: bool,
        check_write_iter_wrapping_nonzero: NonZeroU8,
        check_write_iter_wrapping_arr3: [u8; 3],
        check_write_iter_wrapping_align16: Align16,
        check_write_iter_wrapping_zst: (),
        check_write_iter_wrapping_align16_zst: Align16Zst,
        check_write_iter_wrapping_drop: NoopDrop,
    );

    trait ConstantValue {
        fn constant() -> Self;
    }

    impl ConstantValue for u8 {
        fn constant() -> Self {
            1
        }
    }

    impl ConstantValue for u64 {
        fn constant() -> Self {
            1
        }
    }

    impl ConstantValue for bool {
        fn constant() -> Self {
            true
        }
    }

    impl ConstantValue for NonZeroU8 {
        fn constant() -> Self {
            Self::MIN
        }
    }

    impl ConstantValue for [u8; 3] {
        fn constant() -> Self {
            [1; 3]
        }
    }

    impl ConstantValue for Align16 {
        fn constant() -> Self {
            Self([1; 2])
        }
    }

    impl ConstantValue for [u8; 2048] {
        fn constant() -> Self {
            [1; 2048]
        }
    }

    impl ConstantValue for () {
        fn constant() -> Self {
            ()
        }
    }

    impl ConstantValue for Align16Zst {
        fn constant() -> Self {
            Self
        }
    }

    impl ConstantValue for NoopDrop {
        fn constant() -> Self {
            Self(1)
        }
    }

    enum GrowthKind {
        InPlace,
        Realloc,
        Either,
    }

    fn verify_resize_with_grow<T: ValidOnesPattern + Clone + ConstantValue>(
        growth: GrowthKind,
        cover: impl FnOnce(usize, usize, usize, usize),
    ) {
        let (cap, head, len, new_len) = kani::any();
        let cap = if T::IS_ZST { usize::MAX } else { cap };
        if new_len <= len || len > cap || !valid_index(head, cap) {
            return;
        }
        if !T::IS_ZST {
            // Leave room for RawVec's capacity doubling within the Kani object.
            let max_slots = MAX_ALLOCATION_BYTES / mem::size_of::<T>();
            if new_len > max_slots || (new_len > cap && cap > max_slots / 2) {
                return;
            }
        }
        if match growth {
            GrowthKind::InPlace => new_len > cap,
            GrowthKind::Realloc => new_len <= cap,
            GrowthKind::Either => false,
        } {
            return;
        }

        let Some(deque) = deque_with_initialized_elements::<T>(cap, head, len) else { return };
        let mut deque = ManuallyDrop::new(deque);
        deque.resize_with(new_len, T::constant as fn() -> T);
        assert_growth(&deque, cap, head, new_len);
        cover(cap, head, len, new_len);
        // SAFETY: The modeled elements have inert destructors and the deque is manually dropped.
        unsafe { ptr::drop_in_place(&mut deque.buf) };
    }

    fn assert_growth<T>(deque: &VecDeque<T>, old_cap: usize, old_head: usize, new_len: usize) {
        assert_eq!(deque.len, new_len);
        assert!(deque.capacity() >= new_len);
        if new_len <= old_cap {
            assert_eq!(deque.capacity(), old_cap);
            assert_eq!(deque.head.as_index(), old_head);
        }
    }

    iter_harnesses!(
        #[kani::proof]
        [#[kani::stub(VecDeque::<T>::write_iter, WriteIterLoopModel::<T, Global>::write_iter)]]
        #[kani::stub(
            <core::iter::RepeatWith<fn() -> u8> as core::iter::Iterator>::advance_by,
            SkipRepeatAdvance::advance_by
        )]
        verify_resize_with_grow(GrowthKind::InPlace, |cap, head, len, new_len| {
            let room = cap - ring_add(head, len, cap);
            kani::cover(cap > 1024, "grow in a buffer larger than 1024 slots");
            kani::cover(cap > MAX_ALLOCATION_BYTES / 2, "grow in place above half the allocation limit");
            kani::cover(new_len - len <= room, "grow in a single segment without allocating");
            kani::cover(new_len - len > room, "grow across the end without allocating");
        });
        check_resize_with_grow_in_place_u8: u8,
    );

    iter_harnesses!(
        #[kani::proof]
        [#[kani::stub(VecDeque::<T>::write_iter, WriteIterLoopModel::<T, Global>::write_iter)]]
        #[kani::stub(
            <core::iter::RepeatWith<fn() -> u8> as core::iter::Iterator>::advance_by,
            SkipRepeatAdvance::advance_by
        )]
        verify_resize_with_grow(GrowthKind::Realloc, |cap, head, len, _| {
            kani::cover(cap == 0, "allocate for an empty deque");
            kani::cover(len != 0 && len <= cap - head, "reallocate a contiguous deque");
            kani::cover(len > cap - head, "reallocate a wrapped deque");
        });
        check_resize_with_grow_realloc_u8: u8,
    );

    iter_harnesses!(
        #[kani::proof]
        [#[kani::stub(VecDeque::<T>::write_iter, WriteIterLoopModel::<T, Global>::write_iter)]]
        #[kani::stub(
            <core::iter::RepeatWith<fn() -> u8> as core::iter::Iterator>::advance_by,
            SkipRepeatAdvance::advance_by
        )]
        verify_resize_with_grow(GrowthKind::Either, |_, _, _, _| {});
        check_resize_with_grow_u64: u64,
        check_resize_with_grow_bool: bool,
        check_resize_with_grow_nonzero: NonZeroU8,
        check_resize_with_grow_arr3: [u8; 3],
        check_resize_with_grow_align16: Align16,
        check_resize_with_grow_zst: (),
        check_resize_with_grow_align16_zst: Align16Zst,
    );

    iter_harnesses!(
        #[kani::proof]
        [#[kani::stub(VecDeque::<T>::write_iter, WriteIterLoopModel::<T, Global>::write_iter)]]
        #[kani::stub(
            <core::iter::RepeatWith<fn() -> u8> as core::iter::Iterator>::advance_by,
            SkipRepeatAdvance::advance_by
        )]
        verify_resize_with_grow(GrowthKind::Realloc, |cap, _, _, new_len| {
            kani::cover(cap == 0 && new_len == 1, "allocate one slot for a large element");
        });
        check_resize_with_grow_large: [u8; 2048],
    );

    #[kani::proof]
    #[kani::stub(VecDeque::<NoopDrop>::write_iter, WriteIterLoopModel::<NoopDrop, Global>::write_iter)]
    #[kani::stub(
        <core::iter::RepeatWith<fn() -> u8> as core::iter::Iterator>::advance_by,
        SkipRepeatAdvance::advance_by
    )]
    fn check_resize_with_grow_empty_drop() {
        let (cap, head, new_len) = kani::any();
        let max_slots = MAX_ALLOCATION_BYTES / mem::size_of::<NoopDrop>();
        if new_len == 0 || new_len > max_slots || (new_len > cap && cap > max_slots / 2) {
            return;
        }
        let Some(buf) = alloc_raw_buffer::<NoopDrop>(cap) else { return };
        let cap = buf.capacity();
        if !valid_index(head, cap) {
            return;
        }
        // A literal empty length keeps the symbolic growth path out of the drop loop.
        let mut deque = ManuallyDrop::new(VecDeque {
            head: WrappedIndex::from_arbitrary_number(head),
            len: 0,
            buf,
        });
        deque.resize_with(new_len, NoopDrop::constant as fn() -> NoopDrop);
        assert_growth(&deque, cap, head, new_len);
        kani::cover(new_len > 1024 && new_len <= cap, "grow an empty deque in place past 1024");
        kani::cover(new_len > cap, "reallocate an empty deque");
        // SAFETY: NoopDrop's destructor is inert and ManuallyDrop leaves buf to release once.
        unsafe { ptr::drop_in_place(&mut deque.buf) };
    }

    fn verify_resize_with_shrink_or_equal<T: ValidOnesPattern + Copy>(
        cover: impl FnOnce(usize, usize, usize, usize),
    ) {
        let Some(mut deque) = deque_with_initialized_buffer::<T>() else { return };
        let (cap, head, len, base) =
            (deque.capacity(), deque.head.as_index(), deque.len, deque.ptr());
        let new_len = kani::any_where(|&n| n <= len);
        deque.resize_with(new_len, || panic!("generator called without growth"));
        assert_eq!(deque.len, new_len);
        assert!(deque.capacity() == cap && deque.head.as_index() == head && deque.ptr() == base);
        cover(cap, head, len, new_len);
    }

    #[kani::proof]
    fn check_resize_with_shrink_or_equal_u8() {
        verify_resize_with_shrink_or_equal::<u8>(|cap, head, len, new_len| {
            kani::cover(new_len == len, "equal length skips the generator");
            kani::cover(new_len < len && len <= cap - head, "shrink a contiguous deque");
            kani::cover(new_len < len && len > cap - head, "shrink a wrapped deque");
            kani::cover(new_len < len && cap > 1024, "shrink in a buffer larger than 1024 slots");
        });
    }

    #[kani::proof]
    fn check_resize_with_shrink_or_equal_u64() {
        verify_resize_with_shrink_or_equal::<u64>(|_, _, _, _| {});
    }

    #[kani::proof]
    fn check_resize_with_shrink_or_equal_zst() {
        verify_resize_with_shrink_or_equal::<()>(|_, _, _, _| {});
    }

    mod exact_companions {
        //! Concrete-length checks exercise exact values, drop counts, and stateful
        //! generators alongside the symbolic-length proofs. Only the wrapped Drop
        //! growth check uses the iterator models, with symbolic capacity and head.

        use core::cell::Cell;
        use core::{kani, mem, ptr};

        use super::{
            ConstantValue, Global, ManuallyDrop, NoopDrop, SkipRepeatAdvance, VecDeque,
            WrappedIndex, WriteIterLoopModel, alloc_raw_buffer, assert_growth, cmp,
        };

        #[kani::proof]
        fn check_write_iter_exact_u8() {
            let mut deque = VecDeque::with_capacity(4);
            let values: [u8; 3] = kani::any();
            let count = kani::any_where(|&n: &usize| n <= 3);
            let initial = kani::any_where(|&n: &usize| n <= usize::MAX - count);
            let mut written = initial;
            // SAFETY: Slots 1 through count fit in the allocation and are all spare.
            unsafe {
                deque.write_iter(
                    WrappedIndex::from_arbitrary_number(1),
                    values.into_iter().take(count),
                    &mut written,
                );
                let index: usize = kani::any();
                if index < count {
                    assert_eq!(deque.ptr().add(1 + index).read(), values[index]);
                }
            }
            assert_eq!(written, initial + count);
            kani::cover(count == 0, "write zero items");
            kani::cover(count == 1, "write one item");
            kani::cover(count == 2, "write two items");
            kani::cover(
                count == 3 && initial != 0,
                "write three items with a nonzero initial count",
            );
        }

        #[kani::proof]
        fn check_write_iter_wrapping_exact_u8() {
            let mut deque = VecDeque::with_capacity(5);
            let two_segments: bool = kani::any();
            let head = if two_segments { 3 } else { 0 };
            deque.head = WrappedIndex::from_arbitrary_number(head);
            deque.push_back(7u8);
            let values: [u8; 3] = kani::any();
            let count = kani::any_where(|&n: &usize| n <= 3);
            // SAFETY: Three spare slots are available starting at the deque's tail.
            let written = unsafe {
                deque.write_iter_wrapping(
                    deque.to_wrapped_index(1),
                    values.into_iter().take(count),
                    3,
                )
            };
            assert_eq!(written, count);
            assert_eq!(deque.len(), 1 + count);
            assert_eq!(deque[0], 7);
            let index: usize = kani::any();
            if index < count {
                let physical = deque.to_wrapped_index(1 + index).as_index();
                // SAFETY: The write initialized this slot in one of the two segments.
                unsafe { assert_eq!(deque.ptr().add(physical).read(), values[index]) };
                assert_eq!(deque[1 + index], values[index]);
            }
            kani::cover(count == 0 && two_segments, "empty iterator in the two-segment branch");
            kani::cover(count == 1, "write one item");
            kani::cover(count == 2 && two_segments, "write two items across the end");
            kani::cover(count == 3 && two_segments, "write three items across the end");
            kani::cover(count == 3 && !two_segments, "write three contiguous items");
        }

        struct CountedDrop<'a>(&'a Cell<usize>);

        impl Drop for CountedDrop<'_> {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }

        fn verify_resize_with_shrink_drop_exact<const NEW_LEN: usize>() {
            let drops = Cell::new(0);
            let mut deque = VecDeque::with_capacity(4);
            deque.push_back(CountedDrop(&drops));
            deque.push_back(CountedDrop(&drops));
            deque.push_front(CountedDrop(&drops));
            let old_len = deque.len();
            let mut generated = 0;
            deque.resize_with(NEW_LEN, || {
                generated += 1;
                CountedDrop(&drops)
            });
            assert_eq!(deque.len(), NEW_LEN);
            assert_eq!(drops.get(), old_len - NEW_LEN);
            assert_eq!(generated, 0);
            drop(deque);
            assert_eq!(drops.get(), old_len);
        }

        #[kani::proof]
        fn check_resize_with_shrink_drop_exact() {
            let new_len: u8 = kani::any();
            match new_len {
                0 => verify_resize_with_shrink_drop_exact::<0>(),
                1 => verify_resize_with_shrink_drop_exact::<1>(),
                2 => verify_resize_with_shrink_drop_exact::<2>(),
                3 => verify_resize_with_shrink_drop_exact::<3>(),
                _ => return,
            }
            kani::cover(new_len == 3, "drop zero elements");
            kani::cover(new_len == 2, "drop one element");
            kani::cover(new_len == 1, "drop two elements");
            kani::cover(new_len == 0, "drop three elements");
        }

        fn verify_resize_with_stateful_growth<const COUNT: usize, const REALLOC: bool>() {
            let (cap, head) = if REALLOC {
                (1, 0)
            } else if COUNT == 1 {
                (4, 3)
            } else {
                (4, 2)
            };
            let mut deque = VecDeque::with_capacity(cap);
            deque.head = WrappedIndex::from_arbitrary_number(head);
            deque.push_back(7u8);
            let mut next = kani::any_where(|&n: &u8| n <= u8::MAX - COUNT as u8);
            let initial = next;
            let cap = deque.capacity();
            deque.resize_with(1 + COUNT, || {
                next += 1;
                next
            });
            assert_eq!(deque.len(), 1 + COUNT);
            assert_eq!(deque[0], 7);
            assert_eq!(next, initial + COUNT as u8);
            let index: usize = kani::any();
            if index < COUNT {
                assert_eq!(deque[1 + index], initial + (index + 1) as u8);
            }
            assert_eq!(deque.capacity() > cap, REALLOC);
            if !REALLOC {
                assert!(!deque.as_slices().1.is_empty());
            }
        }

        #[kani::proof]
        fn check_resize_with_exact_stateful_u8() {
            let realloc: bool = kani::any();
            let count: u8 = kani::any();
            // Instantiate the actual adapter loops at concrete lengths.
            match (realloc, count) {
                (false, 1) => verify_resize_with_stateful_growth::<1, false>(),
                (false, 2) => verify_resize_with_stateful_growth::<2, false>(),
                (false, 3) => verify_resize_with_stateful_growth::<3, false>(),
                (true, 1) => verify_resize_with_stateful_growth::<1, true>(),
                (true, 2) => verify_resize_with_stateful_growth::<2, true>(),
                (true, 3) => verify_resize_with_stateful_growth::<3, true>(),
                _ => return,
            }
            kani::cover(!realloc && count == 1, "grow across the end with one new item");
            kani::cover(!realloc && count == 2, "grow across the end with two new items");
            kani::cover(!realloc && count == 3, "grow across the end with three new items");
            kani::cover(realloc && count == 1, "reallocate and generate one item");
            kani::cover(realloc && count == 2, "reallocate and generate two items");
            kani::cover(realloc && count == 3, "reallocate and generate three items");
        }

        #[kani::proof]
        #[kani::stub(VecDeque::<NoopDrop>::write_iter, WriteIterLoopModel::<NoopDrop, Global>::write_iter)]
        #[kani::stub(
            <core::iter::RepeatWith<fn() -> u8> as core::iter::Iterator>::advance_by,
            SkipRepeatAdvance::advance_by
        )]
        fn check_resize_with_grow_wrapped_exact_drop() {
            let (cap, head): (usize, usize) = kani::any();
            let Some(buf) = alloc_raw_buffer::<NoopDrop>(cap) else { return };
            let cap = buf.capacity();
            if cap < 2 || head >= cap {
                return;
            }
            let first = cmp::min(2, cap - head);
            // SAFETY: The two ring slots are distinct and belong to buf.
            // NoopDrop accepts the 0x01 byte pattern.
            unsafe {
                ptr::write_bytes(buf.ptr().add(head), 1, first);
                ptr::write_bytes(buf.ptr(), 1, 2 - first);
            }
            // Keep the literal length visible to the backend's drop analysis.
            let mut deque = ManuallyDrop::new(VecDeque {
                head: WrappedIndex::from_arbitrary_number(head),
                len: 2,
                buf,
            });
            deque.resize_with(4, NoopDrop::constant as fn() -> NoopDrop);
            assert_growth(&deque, cap, head, 4);
            kani::cover(head == cap - 1 && cap >= 4, "grow a wrapped deque in place");
            kani::cover(head == cap - 1 && cap < 4, "reallocate a wrapped deque");
            // SAFETY: NoopDrop's destructor is inert and ManuallyDrop leaves buf to release once.
            unsafe { ptr::drop_in_place(&mut deque.buf) };
        }
    }
}
