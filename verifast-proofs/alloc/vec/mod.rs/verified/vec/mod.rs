//! A contiguous growable array type with heap-allocated contents, written
//! `Vec<T>`.
//!
//! Vectors have *O*(1) indexing, amortized *O*(1) push (to the end) and
//! *O*(1) pop (from the end).
//!
//! Vectors ensure they never allocate more than `isize::MAX` bytes.
//!
//! # Examples
//!
//! You can explicitly create a [`Vec`] with [`Vec::new`]:
//!
//! ```
//! let v: Vec<i32> = Vec::new();
//! ```
//!
//! ...or by using the [`vec!`] macro:
//!
//! ```
//! let v: Vec<i32> = vec![];
//!
//! let v = vec![1, 2, 3, 4, 5];
//!
//! let v = vec![0; 10]; // ten zeroes
//! ```
//!
//! You can [`push`] values onto the end of a vector (which will grow the vector
//! as needed):
//!
//! ```
//! let mut v = vec![1, 2];
//!
//! v.push(3);
//! ```
//!
//! Popping values works in much the same way:
//!
//! ```
//! let mut v = vec![1, 2];
//!
//! let two = v.pop();
//! ```
//!
//! Vectors also support indexing (through the [`Index`] and [`IndexMut`] traits):
//!
//! ```
//! let mut v = vec![1, 2, 3];
//! let three = v[2];
//! v[1] = v[1] + 5;
//! ```
//!
//! # Memory layout
//!
//! A [`Vec`] conceptually consists of a raw pointer `ptr` to the start of the allocation, a
//! length `len`, a capacity `cap`, and an allocator `alloc`.
//! While the exact fields and their order are not specified, a [`Vec`] can be converted to and
//! from these parts using [`Vec::into_raw_parts_with_allocator`], [`Vec::from_raw_parts_in`],
//! [`Vec::into_raw_parts`], and [`Vec::from_raw_parts`], as well as their [`NonNull`]-based
//! versions.
//!
//! The parts of a [`Vec`] have the following invariants:
//!
//! * If [`size_of::<T>()`](size_of) and `cap` are non-zero, then:
//!   - `ptr` must point to the start of a memory block [*currently allocated*] via `alloc`.
//!   - [`Layout::array::<T>(cap)`] must [*fit*] the memory block of `ptr`. In particular,
//!     * `T` must have the same alignment as the [`Layout`] `ptr` was allocated with, and
//!     * `size_of::<T>() * cap` must be at least the size of the [`Layout`] `ptr` was
//!       allocated with, and at most the size of the allocation returned the allocator.
//!   - `size_of::<T>() * cap` must be at most [`isize::MAX`].
//!     See the safety documentation of [`pointer::offset`].
//! * If [`size_of::<T>()`](size_of) or `cap` is zero, then `ptr` must be any sufficiently aligned non-null pointer.
//!
//!   NOTE: `ptr` will not be passed to the allocator for deallocation by the destructor of [`Vec`]
//!   in this case. Thus, it is unwise to use a pointer acquired from the allocator for this, as
//!   overallocated memory may end up being leaked. Use [`ptr::dangling`] instead.
//! * The following must always be satisfied:
//!   - `len` needs to be less than or equal to `cap`.
//!   - At `ptr`, there are at least `len` valid values of type `T`, laid out contiguously
//!     (like an array). These values are considered owned by the [`Vec`].
//!
//! It is sound to create a [`Vec`] from parts that satisfy these invariants.
//!
//! Conversely, the memory backing `ptr` obtained from [`Vec::as_mut_ptr`] or
//! [`Vec::into_raw_parts_with_allocator`]-like methods may be deallocated
//! using the allocator, with layout [`Layout::array::<T>(cap)`], provided
//! that [`size_of::<T>()`](size_of) or `cap` is non-zero.
//! To automatically handle the case where the allocation is zero-sized,
//! it is recommended to use [`Vec::from_raw_parts_in`], instead of manually
//! deallocating.
//!
//! [*fit*]: crate::alloc::Allocator#memory-fitting
//! [*currently allocated*]: crate::alloc::Allocator#currently-allocated-memory
//! [`allocate`]: crate::alloc::Allocator::allocate
//! [`push`]: Vec::push
//! [`ptr::NonNull::dangling`]: NonNull::dangling
//! [`Layout`]: crate::alloc::Layout
//! [`Layout::array::<T>(cap)`]: crate::alloc::Layout::array

#![stable(feature = "rust1", since = "1.0.0")]

#[cfg(not(no_global_oom_handling))]
use core::clone::TrivialClone;
use core::cmp::Ordering;
use core::hash::{Hash, Hasher};
#[cfg(not(no_global_oom_handling))]
use core::iter;
#[cfg(kani)]
use core::kani;
use core::marker::{Destruct, Freeze, PhantomData};
use core::mem::{self, Assume, ManuallyDrop, MaybeUninit, SizedTypeProperties, TransmuteFrom};
use core::ops::{self, Index, IndexMut, Range, RangeBounds};
use core::ptr::{self, NonNull};
use core::slice::{self, SliceIndex};
use core::{cmp, fmt, hint, intrinsics, ub_checks};

use safety::{ensures, requires};

/*@
pred logical_block<T>(id: std::alloc::alloc_id_t, p: *T, cap: usize) =
    if std::mem::size_of::<T>() == 0 || cap == 0 { true } else {
        std::alloc::alloc_block_in(id, p as *u8,
            std::alloc::Layout::from_size_align(cap * std::mem::size_of::<T>(), std::mem::align_of::<T>()))
    };

pred parts_storage<T, A>(t: thread_id_t, a: A, p: *T, len: usize, cap: usize) =
    std::alloc::Allocator(t, a, ?id) &*&
    p != 0 &*& pointer_within_limits(p) == true &*&
    p as usize % std::mem::align_of::<T>() == 0 &*& len <= cap &*&
    array_at_lft(id.lft, p, len, ?values) &*& foreach(values, own(t)) &*&
    if std::mem::size_of::<T>() == 0 || cap == 0 { true } else {
        std::alloc::alloc_block_in(id, p as *u8,
            std::alloc::Layout::from_size_align(cap * std::mem::size_of::<T>(), std::mem::align_of::<T>())) &*&
        array_at_lft_(id.lft, (p + len) as *u8, (cap - len) * std::mem::size_of::<T>(), _)
    };

pred fitting_parts_storage<T, A>(t: thread_id_t, a: A, p: *T, len: usize, cap: usize,
                                  requested: usize, actual: usize, id: std::alloc::alloc_id_t) =
    std::alloc::Allocator(t, a, id) &*&
    p != 0 &*& pointer_within_limits(p) == true &*&
    p as usize % std::mem::align_of::<T>() == 0 &*& len <= cap &*&
    0 <= requested &*& requested <= cap * std::mem::size_of::<T>() &*&
    cap * std::mem::size_of::<T>() <= actual &*& actual <= isize::MAX &*&
    array_at_lft(id.lft, p, len, ?values) &*& foreach(values, own(t)) &*&
    if std::mem::size_of::<T>() == 0 || cap == 0 {
        true
    } else {
        array_at_lft_(id.lft, (p + len) as *u8, (cap - len) * std::mem::size_of::<T>(), _) &*&
        array_at_lft_(id.lft, (p + cap) as *u8, actual - cap * std::mem::size_of::<T>(), _)
    };

fix logical_cap<T, A>(v: Vec<T, A>) -> usize {
    if std::mem::size_of::<T>() == 0 { usize::MAX } else { v.buf.inner.cap.as_inner() }
}

pred initialized_growth<T>(k: lifetime_t, t: thread_id_t, p: *T, old: usize, n: usize) =
    if n > old { array_at_lft(k, p + old, n - old, ?vs) &*& foreach(vs, own(t)) } else { true };

pred<T, A> <Vec<T, A>>.own(t, v) =
    v.len <= std::mem::MAX_SLICE_LEN::<T>() &*&
    raw_vec::raw_geometry(v.buf.inner, std::alloc::Layout::new::<T>()) &*&
    parts_storage(t, v.buf.inner.alloc, v.buf.inner.ptr.as_ptr() as *T, v.len, logical_cap(v));

// Keep each callback result together with the corresponding element permission.
pred callback_cell<T>(t: thread_id_t, p: *T, value: T) =
    *p |-> value &*& <T>.own(t, value);

lem open_owned_head<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, vs: list<T>)
    req array_at_lft(k, p, n, vs) &*& foreach(vs, own(t)) &*& 0 < n;
    ens points_to_at_lft(k, p, head(vs)) &*& <T>.own(t, head(vs)) &*&
        array_at_lft(k, p + 1, n - 1, tail(vs)) &*& foreach(tail(vs), own(t));
{
    open array_at_lft(k, p, n, vs);
    open foreach(vs, own(t));
    open own::<T>(t)(head(vs));
}

lem split_owned_segment<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize, first: usize, values: list<T>)
    req array_at_lft(k, p, n, values) &*& foreach(values, own(t)) &*& first <= n &*& 0 <= first;
    ens array_at_lft(k, p, first, take(first, values)) &*& foreach(take(first, values), own(t)) &*&
        array_at_lft(k, p + first, n - first, drop(first, values)) &*& foreach(drop(first, values), own(t));
{
    array_at_lft_split(p, first);
    foreach_split(values, own(t), first);
}

// Logical positions of zero-sized elements can have identical addresses.
// Select both segments by length and contents before applying the stock join.
lem join_initialized_segments<T>(k: lifetime_t, p: *T, a: usize, b: usize, xs: list<T>, ys: list<T>)
    req array_at_lft(k, p + a, b, ys) &*& array_at_lft(k, p, a, xs);
    ens array_at_lft(k, p, a + b, append(xs, ys));
{
    array_at_lft_join(p);
}

lem join_spare_segments<T>(k: lifetime_t, p: *T, a: usize, b: usize, xs: list<option<T>>, ys: list<option<T>>)
    req array_at_lft_(k, p + a, b, ys) &*& array_at_lft_(k, p, a, xs);
    ens array_at_lft_(k, p, a + b, append(xs, ys));
{
    array_at_lft__join(p);
}

lem length_limit<T>(p: *T, n: usize)
    req [?f]array_at_lft::<T>(?k, p, n, ?vs) &*& n <= usize::MAX;
    ens [f]array_at_lft(k, p, n, vs) &*& n <= std::mem::MAX_SLICE_LEN::<T>();
{
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    std::mem::MAX_SLICE_LEN_def::<T>();
    let size = std::mem::size_of::<T>();
    if size != 0 {
        div_rem_nonneg(isize::MAX, size);
        if n > isize::MAX / size {
            mul_mono_l(isize::MAX / size + 1, n, size);
        }
    }
}

lem take_of_prefix<T>(n: usize, m: usize, xs: list<T>)
    req 0 <= n &*& n <= m &*& m <= length(xs);
    ens take(n, take(m, xs)) == take(n, xs);
{
    take_append_l(n, take(m, xs), drop(m, xs));
}



lem read_initialized_prefix<T>(k: lifetime_t, p: *T, n: usize, values: list<T>)
    req array_at_lft_(k, p, n, map(some, values));
    ens array_at_lft(k, p, n, values);
{
    array_at_lft__to_array_at_lft(p, values);
}

lem split_storage<T>(k: lifetime_t, p: *T, cap: usize, n: usize, values: list<T>)
    req array_at_lft(k, p, n, values) &*& 0 <= cap &*& n <= cap &*&
        p as usize % std::mem::align_of::<T>() == 0 &*&
        if std::mem::size_of::<T>() == 0 || cap == 0 { true } else {
            array_at_lft_(k, (p + n) as *u8, (cap - n) * std::mem::size_of::<T>(), _)
        };
    ens array_at_lft(k, p, n, values) &*& array_at_lft_(k, p + n, cap - n, _);
{
    let size = std::mem::size_of::<T>();
    array_at_lft_to_array_at_lft_(p);
    array_at_lft__to_u8s_at_lft_(p, n);
    assert array_at_lft_(k, p as *u8, n * size, ?prefix);
    if size == 0 || cap == 0 {
        close array_at_lft_::<u8>(k, (p + n) as *u8, 0, []);
    }
    assert array_at_lft_(k, (p + n) as *u8, (cap - n) * size, ?tail);
    join_spare_segments(k, p as *u8, n * size, (cap - n) * size, prefix, tail);
    take_append_l(n * size, prefix, tail);
    vals__of_u8s__take::<T>(n, append(prefix, tail), cap);
    u8s_at_lft__to_array_at_lft_(p, cap);
    array_at_lft__split(p, n);
    read_initialized_prefix(k, p, n, values);
}

lem take_spare_slot<T>(k: lifetime_t, p: *T, n: usize, cap: usize, values: list<T>)
    req array_at_lft(k, p, n, values) &*& n < cap &*& p as usize % std::mem::align_of::<T>() == 0 &*&
        if std::mem::size_of::<T>() == 0 { true } else {
            array_at_lft_(k, (p + n) as *u8, (cap - n) * std::mem::size_of::<T>(), _)
        };
    ens array_at_lft(k, p, n, values) &*& points_to_at_lft_(k, p + n, _) &*& array_at_lft_(k, p + (n + 1), cap - n - 1, _);
{
    split_storage(k, p, cap, n, values);
    array_at_lft__split(p + n, 1);
    open array_at_lft_(k, p + n, 1, _);
    open array_at_lft_(k, p + (n + 1), 0, _);
}

lem into_raw_buffer<T, A>(t: thread_id_t, v: Vec<T, A>)
    req Vec_own::<T, A>(t, v);
    ens raw_vec::RawVec(t, v.buf, ?id, v.buf.inner.ptr.as_ptr() as *T, logical_cap(v)) &*&
        array_at_lft_(id.lft, v.buf.inner.ptr.as_ptr() as *T, logical_cap(v), ?slots) &*&
        foreach(?values, own::<T>(t)) &*& length(values) == v.len &*&
        take(v.len, slots) == map(some, values) &*& v.len <= logical_cap(v) &*& v.len <= std::mem::MAX_SLICE_LEN::<T>();
{
    open Vec_own::<T, A>(t, v);
    let p = v.buf.inner.ptr.as_ptr() as *T;
    let cap = logical_cap(v);
    let layout = std::alloc::Layout::new::<T>();
    open raw_vec::raw_geometry(v.buf.inner, layout);
    open parts_storage(t, v.buf.inner.alloc, p, v.len, cap);
    assert std::alloc::Allocator(t, v.buf.inner.alloc, ?id);
    size_align::<T>();
    assert layout.repeat(cap) == some(pair(?allocation, ?stride));
    std::alloc::Layout_repeat_some_size_aligned(layout, cap);
    std::alloc::Layout_from_size_align_Layout_size_Layout_align(allocation);
    std::alloc::Layout_inv(layout);
    if cap != 0 && layout.size() > 0 {
        mul_mono_l(1, cap, layout.size());
    }
    close raw_vec::RawVecInner(t, v.buf.inner, layout, id, p as *u8, cap);
    close raw_vec::RawVec(t, v.buf, id, p, cap);
    assert array_at_lft(id.lft, p, v.len, ?values);
    split_storage(id.lft, p, cap, v.len, values);
    array_at_lft_to_array_at_lft_(p);
    assert array_at_lft_(id.lft, p + v.len, cap - v.len, ?spare);
    join_spare_segments(id.lft, p, v.len, cap - v.len, map(some, values), spare);
    take_append_l(v.len, map(some, values), spare);
}

lem from_raw_buffer<T, A>(t: thread_id_t, v: Vec<T, A>, id: std::alloc::alloc_id_t, p: *T, cap: usize, values: list<T>)
    req raw_vec::RawVec(t, v.buf, id, p, cap) &*& array_at_lft_(id.lft, p, cap, ?slots) &*&
        foreach(values, own(t)) &*& take(v.len, slots) == map(some, values) &*&
        length(values) == v.len &*& v.len <= cap &*& v.len <= usize::MAX;
    ens Vec_own::<T, A>(t, v) &*& v.buf.inner.ptr.as_ptr() as *T == p &*& logical_cap(v) == cap;
{
    raw_vec::RawVec_inv2::<T, A>();
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    open raw_vec::RawVec(t, v.buf, id, p, cap);
    let layout = std::alloc::Layout::new::<T>();
    open raw_vec::RawVecInner(t, v.buf.inner, layout, id, p as *u8, cap);
    size_align::<T>();
    assert layout.repeat(cap) == some(pair(?allocation, ?stride));
    std::alloc::Layout_repeat_some_size_aligned(layout, cap);
    std::alloc::Layout_from_size_align_Layout_size_Layout_align(allocation);
    if cap != 0 && layout.size() > 0 {
        mul_mono_l(1, cap, layout.size());
    }
    array_at_lft__split(p, v.len);
    read_initialized_prefix(id.lft, p, v.len, values);
    array_at_lft__to_u8s_at_lft_(p + v.len, cap - v.len);
    if std::mem::size_of::<T>() == 0 || cap == 0 {
        open array_at_lft_::<u8>(id.lft, (p + v.len) as *u8, 0, _);
    }
    std::mem::MAX_SLICE_LEN_def::<T>();
    let size = std::mem::size_of::<T>();
    if size != 0 {
        div_rem_nonneg(isize::MAX, size);
        if v.len > isize::MAX / size {
            mul_mono_l(isize::MAX / size + 1, v.len, size);
            mul_mono_l(v.len, cap, size);
            assert (isize::MAX / size + 1) * size > isize::MAX;
        }
    }
    close raw_vec::raw_geometry(v.buf.inner, layout);
    close parts_storage(t, v.buf.inner.alloc, p, v.len, cap);
    close Vec_own::<T, A>(t, v);
}

lem own_from_fitting_parts<T, A>(t: thread_id_t, v: Vec<T, A>, cap: usize)
    req 0 <= cap &*& 0 <= v.len &*& v.len <= usize::MAX &*&
        v.buf.inner.cap.as_inner() == (if std::mem::size_of::<T>() == 0 { 0 } else { cap }) &*&
        fitting_parts_storage(t, v.buf.inner.alloc, v.buf.inner.ptr.as_ptr() as *T, v.len, cap, ?requested, ?actual, ?id) &*&
        logical_block(id, v.buf.inner.ptr.as_ptr() as *T, cap);
    ens Vec_own::<T, A>(t, v);
{
    let a = v.buf.inner.alloc;
    let p = v.buf.inner.ptr.as_ptr() as *T;
    std::ptr::NonNull_Sized_as_ptr(v.buf.inner.ptr);
    open fitting_parts_storage(t, a, p, v.len, cap, requested, actual, id);
    open logical_block::<T>(id, p, cap);
    std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
    std::mem::MAX_SLICE_LEN_def::<T>();
    let size = std::mem::size_of::<T>();
    if size != 0 {
        div_rem_nonneg(isize::MAX, size);
        if v.len > isize::MAX / size {
            mul_mono_l(isize::MAX / size + 1, v.len, size);
            mul_mono_l(v.len, cap, size);
            assert (isize::MAX / size + 1) * size > isize::MAX;
        }
    }
    size_align::<T>();
    std::alloc::Layout_repeat_size_aligned_intro(std::alloc::Layout::new::<T>(), logical_cap(v));
    close raw_vec::raw_geometry(v.buf.inner, std::alloc::Layout::new::<T>());
    if size != 0 && cap != 0 {
        // Stock deallocation accounts for the logical layout only.
        leak array_at_lft_::<u8>(id.lft, (p + cap) as *u8, actual - cap * size, _);
    }
    close parts_storage(t, a, p, v.len, logical_cap(v));
    close Vec_own::<T, A>(t, v);
}

pred_ctor length_field<T,A>(l: *Vec<T,A>, n: usize)(;) =
    (*l).len |-> n &*& struct_Vec_padding(l);

pred<T,A> <Vec<T,A>>.share(k,t,l) =
    pointer_within_limits(&(*l).buf) == true &*&
    [_]raw_vec::RawVec_share_(k, t, &(*l).buf, ?id, ?p, ?cap) &*&
    exists::<usize>(?n) &*& [_]frac_borrow(k, length_field(l, n)) &*& n <= std::mem::MAX_SLICE_LEN::<T>();

lem Vec_share_mono<T,A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Vec<T,A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& [_]Vec_share::<T,A>(k,t,l) &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Vec_share::<T,A>(k1,t,l);
{
    open Vec_share::<T,A>(k,t,l);
    raw_vec::RawVec_share__mono(k, k1, t, &(*l).buf);
    assert [_]exists::<usize>(?n);
    frac_borrow_mono(k,k1,length_field(l,n));
    close exists(n);
    close Vec_share::<T,A>(k1,t,l);
    leak Vec_share::<T,A>(k1,t,l);
}

lem Vec_share_full<T,A>(k: lifetime_t, t: thread_id_t, l: *Vec<T,A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& full_borrow(k, Vec_full_borrow_content::<T,A>(t,l)) &*&
        [?q]lifetime_token(k) &*& ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [_]Vec_share::<T,A>(k,t,l) &*& [q]lifetime_token(k);
{
    open_full_borrow_strong_m_(k, Vec_full_borrow_content::<T,A>(t,l));
    open Vec_full_borrow_content::<T,A>(t,l)();
    assert *l |-> ?v;
    into_raw_buffer(t,v);
    assert raw_vec::RawVec(t,v.buf,?id,?p,?cap);
    assert array_at_lft_(id.lft,p,cap,?slots);
    assert foreach(?values,own::<T>(t));
    open_points_to(l);
    close_points_to(&(*l).buf);
    raw_vec::close_RawVec_full_borrow_content_(t, &(*l).buf, id,p,cap);
    close length_field::<T,A>(l,v.len)();
    let field = raw_vec::RawVec_full_borrow_content_::<T,A>(t,&(*l).buf,id,p,cap);
    let len = length_field(l,v.len);
    close sep(field,len)();
    {
        pred Elements() = array_at_lft_(id.lft,p,cap,slots) &*& foreach(values,own::<T>(t));
        close Elements();
        produce_lem_ptr_chunk restore_full_borrow_(Elements, sep(field,len), Vec_full_borrow_content::<T,A>(t,l))() {
            open Elements();
            open sep(field,len)();
            raw_vec::open_RawVec_full_borrow_content_(t,&(*l).buf,id,p,cap);
            open length_field::<T,A>(l,v.len)();
            open_points_to(&(*l).buf);
            close_points_to(l);
            assert *l |-> ?after;
            from_raw_buffer(t,after,id,p,cap,values);
            open_points_to(l);
            close_points_to(&(*l).buf);
            close Vec_full_borrow_content::<T,A>(t,l)();
        } {
            close_full_borrow_strong_m_();
        }
    }
    full_borrow_split_m(k,field,len);
    raw_vec::close_RawVec_full_borrow(k,t,&(*l).buf,id,p,cap);
    raw_vec::RawVec_share_full_(k,&(*l).buf);
    full_borrow_into_frac_m(k,len);
    close exists(v.len);
    close Vec_share::<T,A>(k,t,l);
    leak Vec_share::<T,A>(k,t,l);
}

lem init_ref_Vec<T,A>(l: *Vec<T,A>)
    req type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(l,?src) &*& [_]Vec_share::<T,A>(?k,?t,src) &*& [?q]lifetime_token(k);
    ens type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Vec_share::<T,A>(k,t,l) &*& [_]frac_borrow(k,ref_initialized_(l));
{
    open Vec_share::<T,A>(k,t,src);
    assert [_]exists::<usize>(?n);
    open_ref_init_perm_Vec(l);
    raw_vec::init_ref_RawVec_m(&(*l).buf);
    let raw = ref_initialized_(&(*l).buf);
    let from = length_field(src,n);
    let to = length_field(l,n);
    frac_borrow_sep(k,raw,from);
    open_frac_borrow_strong__m(k,sep_(raw,from),q);
    open [?f]sep_(raw,from)();
    open [f]ref_initialized_::<raw_vec::RawVec<T,A>>(&(*l).buf)();
    open [f]length_field::<T,A>(src,n)();
    init_ref_readonly(&(*l).len,1/2);
    init_ref_padding_Vec(l,1/2);
    {
        pred Pad() = ref_padding_initialized(l);
        close [1-f]Pad();
        close_ref_initialized_Vec(l);
        open [1-f]Pad();
    }
    close [f]ref_initialized_::<Vec<T,A>>(l)();
    close [f/2]length_field::<T,A>(l,n)();
    let child = scaledp(f,ref_initialized_(l));
    let lengths = scaledp(f/2,to);
    close scaledp(f,ref_initialized_(l))();
    close scaledp(f/2,to)();
    close sep_(child,lengths)();
    {
        pred Restore() =
            ref_readonly_end_token(&(*l).len,&(*src).len,f/2) &*& [f/2](*src).len |-> n &*&
            [1-f]ref_initialized(&(*l).len) &*& ref_padding_end_token(l,src,f/2) &*&
            [f/2]struct_Vec_padding(src) &*& [1-f]ref_padding_initialized(l);
        close Restore();
        produce_lem_ptr_chunk restore_frac_borrow(Restore,sep_(child,lengths),f,sep_(raw,from))() {
            open Restore();
            open sep_(child,lengths)();
            open scaledp(f,ref_initialized_(l))();
            open scaledp(f/2,to)();
            open [f]ref_initialized_::<Vec<T,A>>(l)();
            open [f/2]length_field::<T,A>(l,n)();
            open_ref_initialized_Vec(l);
            end_ref_readonly(&(*l).len);
            end_ref_padding_Vec(l);
            close [f]ref_initialized_::<raw_vec::RawVec<T,A>>(&(*l).buf)();
            close [f]length_field::<T,A>(src,n)();
            close [f]sep_(raw,from)();
        } {
            close_frac_borrow_strong__m();
        }
    }
    full_borrow_into_frac_m(k,sep_(child,lengths));
    frac_borrow_split(k,child,lengths);
    frac_borrow_implies_scaled(k,f,ref_initialized_(l));
    frac_borrow_implies_scaled(k,f/2,to);
    ref_origin_min_addr((l as pointer).provenance);
    ref_origin_max_addr((l as pointer).provenance);
    close exists(n);
    close Vec_share::<T,A>(k,t,l);
    leak Vec_share::<T,A>(k,t,l);
}

lem Vec_sync<T,A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Sync(typeid(Vec<T,A>)) == true &*& [_]Vec_share::<T,A>(?k,?t,?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Vec_share::<T,A>(k,t1,l);
{
    open Vec_share::<T,A>(k,t,l);
    assert [_]exists::<usize>(?n);
    raw_vec::RawVec_sync_::<T,A>(t1);
    close exists(n);
    close Vec_share::<T,A>(k,t1,l);
    leak Vec_share::<T,A>(k,t1,l);
}

lem send_prefix<T>(elems: list<T>, t: thread_id_t, t1: thread_id_t)
    req foreach(elems, own(t)) &*& type_interp::<T>() &*& is_Send(typeid(T)) == true;
    ens type_interp::<T>() &*& foreach(elems, own(t1));
{
    open foreach(elems, own(t));
    match elems {
        nil => {}
        cons(v, tail) => {
            open own::<T>(t)(v);
            Send::send::<T>(t, t1, v);
            close own::<T>(t1)(v);
            send_prefix(tail, t, t1);
        }
    }
    close foreach(elems, own(t1));
}

lem Vec_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(Vec<T, A>)) == true &*& Vec_own::<T, A>(?t, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& Vec_own::<T, A>(t1, v);
{
    open Vec_own::<T, A>(t, v);
    open parts_storage(t, ?a, ?p, ?len, ?cap);
    std::alloc::Allocator_send(t1, a);
    assert foreach(?elems, own::<T>(t));
    send_prefix(elems, t, t1);
    close parts_storage(t1, a, p, len, cap);
    close Vec_own::<T, A>(t1, v);
}

lem upcast_prefix<T0, T1>(p: *T0, values: list<T0>, t: thread_id_t)
    req foreach(values, own(t)) &*& type_interp::<T0>() &*& type_interp::<T1>() &*&
        is_subtype_of::<T0, T1>() == true &*& array_at_lft(?k, p, ?n, values);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*&
        array_at_lft(k, p as *T1, n, ?converted) &*& foreach(converted, own(t));
{
    raw_vec::subtype_layout::<T0, T1>();
    open array_at_lft(k, p, n, values);
    open foreach(values, own(t));
    match values {
        nil => {
            close array_at_lft(k, p as *T1, 0, []);
            close foreach::<T1>([], own(t));
        }
        cons(v, tail) => {
            points_to_at_lft_inv(p);
            open points_to_at_lft(k, p, v);
            close array_at_lft_(k, p + 1, 0, []);
            close array_at_lft_(k, p, 1, [some(v)]);
            array_at_lft__to_u8s_at_lft_(p, 1);
            assert array_at_lft_(k, p as *u8, _, ?bs);
            let w = upcast::<T0, T1>(v);
            // Same bytes, one initialized element, and a Rust lifetime upcast.
            assert vals__of_u8s_::<T0>(bs, 1) == [some(v)];
            assume(vals__of_u8s_::<T1>(bs, 1) == [some(w)]);
            u8s_at_lft__to_array_at_lft_(p as *T1, 1);
            open array_at_lft_(k, p as *T1, 1, _);
            open array_at_lft_(k, (p as *T1) + 1, 0, _);
            close points_to_at_lft(k, p as *T1, w);
            open own::<T0>(t)(v);
            own_mono::<T0, T1>(t, v);
            close own::<T1>(t)(w);
            upcast_prefix::<T0, T1>(p + 1, tail, t);
            assert array_at_lft(k, (p as *T1) + 1, n - 1, ?tail1);
            close array_at_lft(k, p as *T1, n, cons(w, tail1));
            close foreach(cons(w, tail1), own(t));
        }
    }
}

lem Vec_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Vec_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Vec_own::<T1, A1>(t, Vec::<T1, A1> { buf: upcast(v.buf), len: upcast(v.len) });
{
    open Vec_own::<T0, A0>(t, v);
    open raw_vec::raw_geometry(v.buf.inner, _);
    open parts_storage(t, ?a, ?p, ?len, ?cap);
    raw_vec::RawVec_upcast::<T0, T1, A0, A1>(v.buf);
    raw_vec::RawVecInner_upcast::<A0, A1>(v.buf.inner);
    std::ptr::NonNull_upcast::<u8, u8>(v.buf.inner.ptr);
    std::ptr::NonNull_Sized_as_ptr(v.buf.inner.ptr);
    raw_vec::cap_upcast_preserves_value(v.buf.inner.cap);
    raw_vec::subtype_layout::<T0, T1>();
    std::alloc::Allocator_upcast::<A0, A1>(a);
    assert array_at_lft(_, p, len, ?elems);
    upcast_prefix::<T0, T1>(p, elems, t);
    let widened = Vec::<T1, A1> { buf: upcast(v.buf), len: upcast(v.len) };
    // The length field is usize before and after the coercion.
    assume(widened.len == v.len);
    std::mem::MAX_SLICE_LEN_def::<T0>();
    std::mem::MAX_SLICE_LEN_def::<T1>();
    close raw_vec::raw_geometry(widened.buf.inner, std::alloc::Layout::new::<T1>());
    close parts_storage(t, widened.buf.inner.alloc, p as *T1, len, cap);
    close Vec_own::<T1, A1>(t, widened);
}
@*/

unsafe fn size_hint_lower__VeriFast_wrapper<I: Iterator>(it: &I) -> usize
//@ req thread_token(?t) &*& [_](<I>.share)(?k, t, it) &*& [?f]lifetime_token(k);
//@ ens thread_token(t) &*& [f]lifetime_token(k) &*& 0 <= result &*& result <= usize::MAX;
//@ assume_correct
{
    it.size_hint().0
}

fn saturating_add_one__VeriFast_wrapper(n: usize) -> usize
//@ req n <= usize::MAX;
//@ ens result == if n == usize::MAX { n } else { n + 1 };
//@ assume_correct
{
    n.saturating_add(1)
}

unsafe fn raw_vec_reserve__VeriFast_wrapper<T, A: Allocator>(buf: &mut RawVec<T, A>, len: usize, additional: usize)
/*@
req thread_token(?t) &*& t == currentThread &*& *buf |-> ?before &*& raw_vec::RawVec(t, before, ?id, ?p0, ?cap0) &*&
    array_at_lft_(id.lft, p0, cap0, ?slots0);
@*/
/*@
ens thread_token(t) &*& *buf |-> ?after &*& raw_vec::RawVec(t, after, id, ?p1, ?cap1) &*&
    array_at_lft_(id.lft, p1, cap1, ?slots1) &*& cap0 <= cap1 &*& take(cap0, slots1) == slots0 &*&
    (len > cap0 || len + additional <= cap1);
@*/
//@ assume_correct
{
    buf.reserve(len, additional)
}

// The callback may update both its captured state and the element.
unsafe fn apply_filter__VeriFast_wrapper<T, F: FnMut(&mut T) -> bool>(callback: &mut F, elem: &mut T) -> bool
/*@
req thread_token(currentThread) &*& *callback |-> ?f0 &*& <F>.own(currentThread, f0) &*&
    *elem |-> ?x0 &*& <T>.own(currentThread, x0);
@*/
/*@
ens thread_token(currentThread) &*& *callback |-> ?f1 &*& <F>.own(currentThread, f1) &*&
    *elem |-> ?x1 &*& <T>.own(currentThread, x1);
@*/
//@ assume_correct
{
    <F as FnMut<(&mut T,)>>::call_mut(callback, (elem,))
}

// Read the address. The caller opens the Vec to access the element.
unsafe fn vec_get_unchecked_mut__VeriFast_wrapper<'a, T, A: Allocator>(v: &'a mut Vec<T, A>, index: usize) -> &'a mut T
//@ req *v |-> ?w &*& Vec_own::<T, A>(currentThread, w) &*& index < w.len;
//@ ens *v |-> w &*& Vec_own::<T, A>(currentThread, w) &*& result == w.buf.inner.ptr.as_ptr() as *T + index;
//@ assume_correct
{
    unsafe { v.get_unchecked_mut(index) }
}

fn unlikely__VeriFast_wrapper(value: bool) -> bool
//@ req true;
//@ ens result == value;
//@ assume_correct
{
    hint::unlikely(value)
}

// Both callers commit the length and restore Vec ownership before forgetting their guard.
unsafe fn forget_guard__VeriFast_wrapper<G>(guard: G)
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
//@ assume_correct
{
    mem::forget(guard)
}

// Both arguments may be mutated. The caller provides and recovers their element permissions.
unsafe fn same_bucket__VeriFast_wrapper<T, F: FnMut(&mut T, &mut T) -> bool>(callback: &mut F, left: &mut T, right: &mut T) -> bool
/*@
req thread_token(currentThread) &*& *callback |-> ?f0 &*& <F>.own(currentThread, f0) &*&
    *left |-> ?x &*& <T>.own(currentThread, x) &*& *right |-> ?y &*& <T>.own(currentThread, y);
@*/
/*@
ens thread_token(currentThread) &*& *callback |-> ?f1 &*& <F>.own(currentThread, f1) &*&
    callback_cell(currentThread, left, ?x1) &*& callback_cell(currentThread, right, ?y1);
@*/
//@ assume_correct
{
    <F as FnMut<(&mut T, &mut T)>>::call_mut(callback, (left, right))
}

const unsafe fn drop_in_place_slice__VeriFast_wrapper<T: [const] Destruct>(s: *mut [T])
//@ req thread_token(?t) &*& *s |-> ?v &*& <[T]>.own(t, v);
//@ ens thread_token(t) &*& *s |-> _;
//@ assume_correct
{
    #![rustc_const_unstable(feature = "const_heap", issue = "79597")]
    unsafe { s.drop_in_place() }
}

unsafe fn vec_as_slice_raw__VeriFast_wrapper<T, A: Allocator>(v: &Vec<T, A>) -> *const [T]
//@ req [?f](*v |-> ?w) &*& Vec_own::<T, A>(currentThread, w);
//@ ens [f](*v |-> w) &*& Vec_own::<T, A>(currentThread, w) &*& result as *T == w.buf.inner.ptr.as_ptr() as *T &*& result.len() == w.len;
//@ assume_correct
{
    v.as_slice()
}

unsafe fn vec_as_mut_slice_raw__VeriFast_wrapper<T, A: Allocator>(v: &mut Vec<T, A>) -> *mut [T]
//@ req *v |-> ?w &*& Vec_own::<T, A>(currentThread, w);
//@ ens *v |-> w &*& Vec_own::<T, A>(currentThread, w) &*& result as *T == w.buf.inner.ptr.as_ptr() as *T &*& result.len() == w.len;
//@ assume_correct
{
    v.as_mut_slice()
}

#[stable(feature = "extract_if", since = "1.87.0")]
pub use self::extract_if::ExtractIf;
use crate::alloc::{Allocator, AllocatorNightly, Global};
use crate::borrow::{Cow, ToOwned};
use crate::boxed::Box;
use crate::collections::TryReserveError;
use crate::raw_vec::RawVec;

mod extract_if;

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "vec_splice", since = "1.21.0")]
pub use self::splice::Splice;

#[cfg(not(no_global_oom_handling))]
mod splice;

#[stable(feature = "drain", since = "1.6.0")]
pub use self::drain::Drain;

mod drain;

#[cfg(not(no_global_oom_handling))]
mod cow;

#[cfg(not(no_global_oom_handling))]
pub(crate) use self::in_place_collect::AsVecIntoIter;
#[stable(feature = "rust1", since = "1.0.0")]
pub use self::into_iter::IntoIter;

mod into_iter;

#[cfg(not(no_global_oom_handling))]
use self::is_zero::IsZero;

#[cfg(not(no_global_oom_handling))]
mod is_zero;

#[cfg(not(no_global_oom_handling))]
mod in_place_collect;

mod partial_eq;

#[unstable(feature = "vec_peek_mut", issue = "122742")]
pub use self::peek_mut::PeekMut;

mod peek_mut;

#[cfg(not(no_global_oom_handling))]
use self::spec_from_elem::SpecFromElem;

#[cfg(not(no_global_oom_handling))]
mod spec_from_elem;

#[cfg(not(no_global_oom_handling))]
use self::set_len_on_drop::SetLenOnDrop;

#[cfg(not(no_global_oom_handling))]
mod set_len_on_drop;

#[cfg(not(no_global_oom_handling))]
use self::in_place_drop::{InPlaceDrop, InPlaceDstDataSrcBufDrop};

#[cfg(not(no_global_oom_handling))]
mod in_place_drop;

#[cfg(not(no_global_oom_handling))]
use self::spec_from_iter_nested::SpecFromIterNested;

#[cfg(not(no_global_oom_handling))]
mod spec_from_iter_nested;

#[cfg(not(no_global_oom_handling))]
use self::spec_from_iter::SpecFromIter;

#[cfg(not(no_global_oom_handling))]
mod spec_from_iter;

#[cfg(not(no_global_oom_handling))]
use self::spec_extend::SpecExtend;

#[cfg(not(no_global_oom_handling))]
mod spec_extend;

#[cfg(not(no_global_oom_handling))]
use self::spec_extend_with::SpecExtendWith;

#[cfg(not(no_global_oom_handling))]
mod spec_extend_with;

#[cfg(all(target_arch = "aarch64", target_feature = "sve"))]
mod sve_retain;

/// A contiguous growable array type, written as `Vec<T>`, short for 'vector'.
///
/// # Examples
///
/// ```
/// let mut vec = Vec::new();
/// vec.push(1);
/// vec.push(2);
///
/// assert_eq!(vec.len(), 2);
/// assert_eq!(vec[0], 1);
///
/// assert_eq!(vec.pop(), Some(2));
/// assert_eq!(vec.len(), 1);
///
/// vec[0] = 7;
/// assert_eq!(vec[0], 7);
///
/// vec.extend([1, 2, 3]);
///
/// for x in &vec {
///     println!("{x}");
/// }
/// assert_eq!(vec, [7, 1, 2, 3]);
/// ```
///
/// The [`vec!`] macro is provided for convenient initialization:
///
/// ```
/// let mut vec1 = vec![1, 2, 3];
/// vec1.push(4);
/// let vec2 = Vec::from([1, 2, 3, 4]);
/// assert_eq!(vec1, vec2);
/// ```
///
/// It can also initialize each element of a `Vec<T>` with a given value.
/// This may be more efficient than performing allocation and initialization
/// in separate steps, especially when initializing a vector of zeros:
///
/// ```
/// let vec = vec![0; 5];
/// assert_eq!(vec, [0, 0, 0, 0, 0]);
///
/// // The following is equivalent, but potentially slower:
/// let mut vec = Vec::with_capacity(5);
/// vec.resize(5, 0);
/// assert_eq!(vec, [0, 0, 0, 0, 0]);
/// ```
///
/// For more information, see
/// [Capacity and Reallocation](#capacity-and-reallocation).
///
/// Use a `Vec<T>` as an efficient stack:
///
/// ```
/// let mut stack = Vec::new();
///
/// stack.push(1);
/// stack.push(2);
/// stack.push(3);
///
/// while let Some(top) = stack.pop() {
///     // Prints 3, 2, 1
///     println!("{top}");
/// }
/// ```
///
/// # Indexing
///
/// The `Vec` type allows access to values by index, because it implements the
/// [`Index`] trait. An example will be more explicit:
///
/// ```
/// let v = vec![0, 2, 4, 6];
/// println!("{}", v[1]); // it will display '2'
/// ```
///
/// However be careful: if you try to access an index which isn't in the `Vec`,
/// your software will panic! You cannot do this:
///
/// ```should_panic
/// let v = vec![0, 2, 4, 6];
/// println!("{}", v[6]); // it will panic!
/// ```
///
/// Use [`get`] and [`get_mut`] if you want to check whether the index is in
/// the `Vec`.
///
/// # Slicing
///
/// A `Vec` can be mutable. On the other hand, slices are read-only objects.
/// To get a [slice][prim@slice], use [`&`]. Example:
///
/// ```
/// fn read_slice(slice: &[usize]) {
///     // ...
/// }
///
/// let v = vec![0, 1];
/// read_slice(&v);
///
/// // ... and that's all!
/// // you can also do it like this:
/// let u: &[usize] = &v;
/// // or like this:
/// let u: &[_] = &v;
/// ```
///
/// In Rust, it's more common to pass slices as arguments rather than vectors
/// when you just want to provide read access. The same goes for [`String`] and
/// [`&str`].
///
/// # Capacity and reallocation
///
/// The capacity of a vector is the amount of space allocated for any future
/// elements that will be added onto the vector. This is not to be confused with
/// the *length* of a vector, which specifies the number of actual elements
/// within the vector. If a vector's length exceeds its capacity, its capacity
/// will automatically be increased, but its elements will have to be
/// reallocated.
///
/// For example, a vector with capacity 10 and length 0 would be an empty vector
/// with space for 10 more elements. Pushing 10 or fewer elements onto the
/// vector will not change its capacity or cause reallocation to occur. However,
/// if the vector's length is increased to 11, it will have to reallocate, which
/// can be slow. For this reason, it is recommended to use [`Vec::with_capacity`]
/// whenever possible to specify how big the vector is expected to get.
///
/// # Guarantees
///
/// The following section is to be read as an addendum of the
/// [memory layout](self#memory-layout) section.
///
/// Due to its incredibly fundamental nature, `Vec` makes a lot of guarantees
/// about its design. This ensures that it's as low-overhead as possible in
/// the general case, and can be correctly manipulated in primitive ways
/// by unsafe code.
///
/// A vector containing the elements `'a'` and `'b'` with capacity 4 can be
/// visualized as below. The top part is the `Vec` struct, it contains a
/// pointer to the head of the allocation in the heap, length and capacity.
/// The bottom part is the allocation on the heap, a contiguous memory block.
///
/// ```text
///             ptr      len  capacity
///        +--------+--------+--------+
///        | 0x0123 |      2 |      4 |
///        +--------+--------+--------+
///             |
///             v
/// Heap   +--------+--------+--------+--------+
///        |    'a' |    'b' | uninit | uninit |
///        +--------+--------+--------+--------+
/// ```
///
/// - **uninit** represents memory that is not initialized, see [`MaybeUninit`].
/// - Note: the ABI is not stable and `Vec` makes no guarantees about its memory
///   layout (including the order of fields).
///
/// `Vec` will never perform a "small optimization" where elements are actually
/// stored on the stack for two reasons:
///
/// * It would make it more difficult for unsafe code to correctly manipulate
///   a `Vec`. The contents of a `Vec` wouldn't have a stable address if it were
///   only moved, and it would be more difficult to determine if a `Vec` had
///   actually allocated memory.
///
/// * It would penalize the general case, incurring an additional branch
///   on every access.
///
/// `Vec` will never automatically shrink itself, even if completely empty. This
/// ensures no unnecessary allocations or deallocations occur. Emptying a `Vec`
/// and then filling it back up to the same [`len`] should incur no calls to
/// the allocator. If you wish to free up unused memory, use
/// [`shrink_to_fit`] or [`shrink_to`].
///
/// [`push`] and [`insert`] will never (re)allocate if the reported capacity is
/// sufficient. [`push`] and [`insert`] *will* (re)allocate if
/// <code>[len] == [capacity]</code>. That is, the reported capacity is completely
/// accurate, and can be relied on. It can even be used to manually free the memory
/// allocated by a `Vec` if desired. Bulk insertion methods *may* reallocate, even
/// when not necessary.
///
/// `Vec` does not guarantee any particular growth strategy when reallocating
/// when full, nor when [`reserve`] is called. The current strategy is basic
/// and it may prove desirable to use a non-constant growth factor. Whatever
/// strategy is used will of course guarantee *O*(1) amortized [`push`].
///
/// It is guaranteed, in order to respect the intentions of the programmer, that
/// all of `vec![e_1, e_2, ..., e_n]`, `vec![x; n]`, and [`Vec::with_capacity(n)`] produce a `Vec`
/// that requests an allocation of the exact size needed for precisely `n` elements from the allocator,
/// and no other size (such as, for example: a size rounded up to the nearest power of 2).
/// The allocator will return an allocation that is at least as large as requested, but it may be larger.
///
/// It is guaranteed that the [`Vec::capacity`] method returns a value that is at least the requested capacity
/// and not more than the allocated capacity.
///
/// The method [`Vec::shrink_to_fit`] will attempt to discard excess capacity an allocator has given to a `Vec`.
/// If <code>[len] == [capacity]</code>, then a `Vec<T>` can be converted
/// to and from a [`Box<[T]>`][owned slice] without reallocating or moving the elements.
/// `Vec` exploits this fact as much as reasonable when implementing common conversions
/// such as [`into_boxed_slice`].
///
/// `Vec` will not specifically overwrite any data that is removed from it,
/// but also won't specifically preserve it. Its uninitialized memory is
/// scratch space that it may use however it wants. It will generally just do
/// whatever is most efficient or otherwise easy to implement. Do not rely on
/// removed data to be erased for security purposes. Even if you drop a `Vec`, its
/// buffer may simply be reused by another allocation. Even if you zero a `Vec`'s memory
/// first, that might not actually happen because the optimizer does not consider
/// this a side-effect that must be preserved. There is one case which we will
/// not break, however: using `unsafe` code to write to the excess capacity,
/// and then increasing the length to match, is always valid.
///
/// Currently, `Vec` does not guarantee the order in which elements are dropped.
/// The order has changed in the past and may change again.
///
/// [`get`]: slice::get
/// [`get_mut`]: slice::get_mut
/// [`String`]: crate::string::String
/// [`&str`]: type@str
/// [`shrink_to_fit`]: Vec::shrink_to_fit
/// [`shrink_to`]: Vec::shrink_to
/// [capacity]: Vec::capacity
/// [`capacity`]: Vec::capacity
/// [`Vec::capacity`]: Vec::capacity
/// [size_of::\<T>]: size_of
/// [len]: Vec::len
/// [`len`]: Vec::len
/// [`push`]: Vec::push
/// [`insert`]: Vec::insert
/// [`reserve`]: Vec::reserve
/// [`Vec::with_capacity(n)`]: Vec::with_capacity
/// [`MaybeUninit`]: core::mem::MaybeUninit
/// [owned slice]: Box
/// [`into_boxed_slice`]: Vec::into_boxed_slice
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_diagnostic_item = "Vec"]
#[rustc_insignificant_dtor]
#[doc(alias = "list")]
#[doc(alias = "vector")]
pub struct Vec<T, #[stable(feature = "allocator_api", since = "1.100.0")] A: Allocator = Global> {
    buf: RawVec<T, A>,
    len: usize,
}

////////////////////////////////////////////////////////////////////////////////
// Inherent methods
////////////////////////////////////////////////////////////////////////////////

impl<T> Vec<T> {
    /// Constructs a new, empty `Vec<T>`.
    ///
    /// The vector will not allocate until elements are pushed onto it.
    ///
    /// # Examples
    ///
    /// ```
    /// # #![allow(unused_mut)]
    /// let mut vec: Vec<i32> = Vec::new();
    /// ```
    #[inline]
    #[rustc_const_stable(feature = "const_vec_new", since = "1.39.0")]
    #[rustc_diagnostic_item = "vec_new"]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[must_use]
    pub const fn new() -> Self {
        Vec { buf: RawVec::new(), len: 0 }
    }

    /// Constructs a new, empty `Vec<T>` with at least the specified capacity.
    ///
    /// The vector will be able to hold at least `capacity` elements without
    /// reallocating. This method is allowed to allocate for more elements than
    /// `capacity`. If `capacity` is zero, the vector [will not allocate].
    ///
    /// It is important to note that although the returned vector has the
    /// minimum *capacity* specified, the vector will have a zero *length*. For
    /// an explanation of the difference between length and capacity, see
    /// *[Capacity and reallocation]*.
    ///
    /// If it is important to know the exact allocated capacity of a `Vec`,
    /// always use the [`capacity`] method after construction.
    ///
    /// For `Vec<T>` where `T` is a zero-sized type, the vector
    /// [will not allocate], and the capacity will always be `usize::MAX`.
    ///
    /// [Capacity and reallocation]: #capacity-and-reallocation
    /// [`capacity`]: Vec::capacity
    /// [will not allocate]: self#memory-layout
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = Vec::with_capacity(10);
    ///
    /// // The vector contains no items, even though it has capacity for more
    /// assert_eq!(vec.len(), 0);
    /// assert!(vec.capacity() >= 10);
    ///
    /// // These are all done without reallocating...
    /// for i in 0..10 {
    ///     vec.push(i);
    /// }
    /// assert_eq!(vec.len(), 10);
    /// assert!(vec.capacity() >= 10);
    ///
    /// // ...but this may make the vector reallocate
    /// vec.push(11);
    /// assert_eq!(vec.len(), 11);
    /// assert!(vec.capacity() >= 11);
    ///
    /// // A vector of a zero-sized type will always over-allocate, since no
    /// // allocation is necessary
    /// let vec_units = Vec::<()>::with_capacity(10);
    /// assert_eq!(vec_units.capacity(), usize::MAX);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[must_use]
    #[rustc_diagnostic_item = "vec_with_capacity"]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const fn with_capacity(capacity: usize) -> Self {
        Self::with_capacity_in(capacity, Global)
    }

    /// Constructs a new, empty `Vec<T>` with at least the specified capacity.
    ///
    /// The vector will be able to hold at least `capacity` elements without
    /// reallocating. This method is allowed to allocate for more elements than
    /// `capacity`. If `capacity` is zero, the vector [will not allocate].
    ///
    /// # Errors
    ///
    /// Returns an error if the capacity exceeds `isize::MAX` _bytes_,
    /// or if the allocator reports allocation failure.
    ///
    /// [will not allocate]: self#memory-layout
    #[inline]
    #[unstable(feature = "try_with_capacity", issue = "91913")]
    pub fn try_with_capacity(capacity: usize) -> Result<Self, TryReserveError> {
        Self::try_with_capacity_in(capacity, Global)
    }

    /// Creates a `Vec<T>` directly from a pointer, a length, and a capacity.
    ///
    /// # Safety
    ///
    /// The parts must satisfy the invariants described in the [memory layout] section,
    /// with allocator [`Global`].
    ///
    /// Violating them may cause problems like corrupting the allocator's
    /// internal data structures. For example it is normally **not** safe
    /// to build a `Vec<u8>` from a pointer to a C `char` array with length
    /// `size_t`, doing so is only safe if the array was initially allocated by
    /// a `Vec` or `String`.
    /// It's also not safe to build one from a `Vec<u16>` and its length, because
    /// the allocator cares about the alignment, and these two types have different
    /// alignments. The buffer was allocated with alignment 2 (for `u16`), but after
    /// turning it into a `Vec<u8>` it'll be deallocated with alignment 1. To avoid
    /// these issues, it is often preferable to do casting/transmuting using
    /// [`slice::from_raw_parts`] instead.
    ///
    /// The ownership of `ptr` is effectively transferred to the
    /// `Vec<T>` which may then deallocate, reallocate or change the
    /// contents of memory pointed to by the pointer at will. Ensure
    /// that nothing else uses the pointer after calling this
    /// function.
    ///
    /// [`String`]: crate::string::String
    /// [memory layout]: self#memory-layout
    ///
    /// # Examples
    ///
    /// ```
    /// use std::ptr;
    ///
    /// let v = vec![1, 2, 3];
    ///
    /// // Deconstruct the vector into parts.
    /// let (p, len, cap) = v.into_raw_parts();
    ///
    /// unsafe {
    ///     // Overwrite memory with 4, 5, 6
    ///     for i in 0..len {
    ///         ptr::write(p.add(i), 4 + i);
    ///     }
    ///
    ///     // Put everything back together into a Vec
    ///     let rebuilt = Vec::from_raw_parts(p, len, cap);
    ///     assert_eq!(rebuilt, [4, 5, 6]);
    /// }
    /// ```
    ///
    /// Using memory that was allocated elsewhere:
    ///
    /// ```rust
    /// use std::alloc::{alloc, Layout};
    ///
    /// fn main() {
    ///     let layout = Layout::array::<u32>(16).expect("16 u32s take 64 bytes, so it shouldn't overflow");
    ///
    ///     let vec = unsafe {
    ///         let mem = alloc(layout).cast::<u32>();
    ///         if mem.is_null() {
    ///             return;
    ///         }
    ///
    ///         mem.write(1_000_000);
    ///
    ///         Vec::from_raw_parts(mem, 1, 16)
    ///     };
    ///
    ///     assert_eq!(vec, &[1_000_000]);
    ///     assert_eq!(vec.capacity(), 16);
    /// }
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    #[requires(!ptr.is_null() && verify::vec_parts_valid(ptr, length, capacity))]
    pub const unsafe fn from_raw_parts(ptr: *mut T, length: usize, capacity: usize) -> Self
    //@ req ptr as usize != 0 &*& fitting_parts_storage(?t, alloc::Global {}, ptr, length, capacity, ?requested, ?actual, ?id) &*& logical_block(id, ptr, capacity);
    /*@
    ens <Vec<T, alloc::Global>>.own(t, result) &*& result.len == length &*&
        result.buf.inner.ptr.as_ptr() == ptr as *u8 &*&
        logical_cap(result) == if std::mem::size_of::<T>() == 0 { usize::MAX } else { capacity };
    @*/
    {
        // SAFETY: Upheld by caller.
        let v = unsafe { Self::from_raw_parts_in(ptr, length, capacity, Global) };
        //@ own_from_fitting_parts(t, v, capacity);
        v
    }

    #[doc(alias = "from_non_null_parts")]
    /// Creates a `Vec<T>` directly from a `NonNull` pointer, a length, and a capacity.
    ///
    /// # Safety
    ///
    /// The parts must satisfy the invariants described in the [memory layout] section,
    /// with allocator [`Global`].
    ///
    /// Violating them may cause problems like corrupting the allocator's
    /// internal data structures. For example it is normally **not** safe
    /// to build a `Vec<u8>` from a pointer to a C `char` array with length
    /// `size_t`, doing so is only safe if the array was initially allocated by
    /// a `Vec` or `String`.
    /// It's also not safe to build one from a `Vec<u16>` and its length, because
    /// the allocator cares about the alignment, and these two types have different
    /// alignments. The buffer was allocated with alignment 2 (for `u16`), but after
    /// turning it into a `Vec<u8>` it'll be deallocated with alignment 1. To avoid
    /// these issues, it is often preferable to do casting/transmuting using
    /// [`NonNull::slice_from_raw_parts`] instead.
    ///
    /// The ownership of `ptr` is effectively transferred to the
    /// `Vec<T>` which may then deallocate, reallocate or change the
    /// contents of memory pointed to by the pointer at will. Ensure
    /// that nothing else uses the pointer after calling this
    /// function.
    ///
    /// [`String`]: crate::string::String
    /// [memory layout]: self#memory-layout
    ///
    /// # Examples
    ///
    /// ```
    /// let v = vec![1, 2, 3];
    ///
    /// // Deconstruct the vector into parts.
    /// let (p, len, cap) = v.into_parts();
    ///
    /// unsafe {
    ///     // Overwrite memory with 4, 5, 6
    ///     for i in 0..len {
    ///         p.add(i).write(4 + i);
    ///     }
    ///
    ///     // Put everything back together into a Vec
    ///     let rebuilt = Vec::from_parts(p, len, cap);
    ///     assert_eq!(rebuilt, [4, 5, 6]);
    /// }
    /// ```
    ///
    /// Using memory that was allocated elsewhere:
    ///
    /// ```rust
    /// use std::alloc::{alloc, Layout};
    /// use std::ptr::NonNull;
    ///
    /// fn main() {
    ///     let layout = Layout::array::<u32>(16).expect("16 u32s take 64 bytes, so it shouldn't overflow");
    ///
    ///     let vec = unsafe {
    ///         let Some(mem) = NonNull::new(alloc(layout).cast::<u32>()) else {
    ///             return;
    ///         };
    ///
    ///         mem.write(1_000_000);
    ///
    ///         Vec::from_parts(mem, 1, 16)
    ///     };
    ///
    ///     assert_eq!(vec, &[1_000_000]);
    ///     assert_eq!(vec.capacity(), 16);
    /// }
    /// ```
    #[inline]
    #[stable(feature = "box_vec_non_null", since = "1.99.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    #[requires(verify::vec_parts_valid(ptr.as_ptr(), length, capacity))]
    pub const unsafe fn from_parts(ptr: NonNull<T>, length: usize, capacity: usize) -> Self
    //@ req fitting_parts_storage(?t, alloc::Global {}, ptr.as_ptr(), length, capacity, ?requested, ?actual, ?id) &*& logical_block(id, ptr.as_ptr(), capacity);
    /*@
    ens <Vec<T, alloc::Global>>.own(t, result) &*& result.len == length &*&
        result.buf.inner.ptr.as_ptr() == ptr.as_ptr() as *u8 &*&
        logical_cap(result) == if std::mem::size_of::<T>() == 0 { usize::MAX } else { capacity };
    @*/
    {
        // SAFETY: Upheld by caller.
        let v = unsafe { Self::from_parts_in(ptr, length, capacity, Global) };
        //@ own_from_fitting_parts(t, v, capacity);
        v
    }

    /// Creates a `Vec<T>` where each element is produced by calling `f` with
    /// that element's index while walking forward through the `Vec<T>`.
    ///
    /// This is essentially the same as writing
    ///
    /// ```text
    /// vec![f(0), f(1), f(2), …, f(length - 2), f(length - 1)]
    /// ```
    /// and is similar to `(0..i).map(f)`, just for `Vec<T>`s not iterators.
    ///
    /// If `length == 0`, this produces an empty `Vec<T>` without ever calling `f`.
    ///
    /// # Example
    ///
    /// ```rust
    /// let vec = Vec::from_fn(5, |i| i);
    ///
    /// // indexes are:  0  1  2  3  4
    /// assert_eq!(vec, [0, 1, 2, 3, 4]);
    ///
    /// let vec2 = Vec::from_fn(8, |i| i * 2);
    ///
    /// // indexes are:   0  1  2  3  4  5   6   7
    /// assert_eq!(vec2, [0, 2, 4, 6, 8, 10, 12, 14]);
    ///
    /// let bool_vec = Vec::from_fn(5, |i| i % 2 == 0);
    ///
    /// // indexes are:       0     1      2     3      4
    /// assert_eq!(bool_vec, [true, false, true, false, true]);
    /// ```
    ///
    /// The `Vec<T>` is generated in ascending index order, starting from the front
    /// and going towards the back, so you can use closures with mutable state:
    /// ```
    /// let mut state = 1;
    /// let a = Vec::from_fn(6, |_| { let x = state; state *= 2; x });
    ///
    /// assert_eq!(a, [1, 2, 4, 8, 16, 32]);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "vec_from_fn", since = "1.100.0")]
    pub fn from_fn<F>(length: usize, f: F) -> Self
    where
        F: FnMut(usize) -> T,
    {
        (0..length).map(f).collect()
    }

    /// Decomposes a `Vec<T>` into its raw components: `(pointer, length, capacity)`.
    ///
    /// Returns the raw pointer to the underlying data, the length of
    /// the vector (in elements), and the allocated capacity of the
    /// data (in elements). These are the same arguments in the same
    /// order as the arguments to [`from_raw_parts`].
    ///
    /// After calling this function, the caller is responsible for the
    /// memory previously managed by the `Vec`. Most often, one does
    /// this by converting the raw pointer, length, and capacity back
    /// into a `Vec` with the [`from_raw_parts`] function; more generally,
    /// if `T` is non-zero-sized and the capacity is nonzero, one may use
    /// any method that calls [`dealloc`] with a layout of
    /// `Layout::array::<T>(capacity)`; if `T` is zero-sized or the
    /// capacity is zero, nothing needs to be done.
    ///
    /// [`from_raw_parts`]: Vec::from_raw_parts
    /// [`dealloc`]: crate::alloc::GlobalAlloc::dealloc
    ///
    /// # Examples
    ///
    /// ```
    /// let v: Vec<i32> = vec![-1, 0, 1];
    ///
    /// let (ptr, len, cap) = v.into_raw_parts();
    ///
    /// let rebuilt = unsafe {
    ///     // We can now make changes to the components, such as
    ///     // transmuting the raw pointer to a compatible type.
    ///     let ptr = ptr as *mut u32;
    ///
    ///     Vec::from_raw_parts(ptr, len, cap)
    /// };
    /// assert_eq!(rebuilt, [4294967295, 0, 1]);
    /// ```
    #[must_use = "losing the pointer will leak memory"]
    #[stable(feature = "vec_into_raw_parts", since = "1.93.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const fn into_raw_parts(self) -> (*mut T, usize, usize) {
        let mut me = ManuallyDrop::new(self);
        (me.as_mut_ptr(), me.len(), me.capacity())
    }

    #[doc(alias = "into_non_null_parts")]
    /// Decomposes a `Vec<T>` into its raw components: `(NonNull pointer, length, capacity)`.
    ///
    /// Returns the `NonNull` pointer to the underlying data, the length of
    /// the vector (in elements), and the allocated capacity of the
    /// data (in elements). These are the same arguments in the same
    /// order as the arguments to [`from_parts`].
    ///
    /// After calling this function, the caller is responsible for the
    /// memory previously managed by the `Vec`. The only way to do
    /// this is to convert the `NonNull` pointer, length, and capacity back
    /// into a `Vec` with the [`from_parts`] function, allowing
    /// the destructor to perform the cleanup.
    ///
    /// [`from_parts`]: Vec::from_parts
    ///
    /// # Examples
    ///
    /// ```
    /// let v: Vec<i32> = vec![-1, 0, 1];
    ///
    /// let (ptr, len, cap) = v.into_parts();
    ///
    /// let rebuilt = unsafe {
    ///     // We can now make changes to the components, such as
    ///     // transmuting the raw pointer to a compatible type.
    ///     let ptr = ptr.cast::<u32>();
    ///
    ///     Vec::from_parts(ptr, len, cap)
    /// };
    /// assert_eq!(rebuilt, [4294967295, 0, 1]);
    /// ```
    #[must_use = "losing the pointer will leak memory"]
    #[stable(feature = "box_vec_non_null", since = "1.99.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const fn into_parts(self) -> (NonNull<T>, usize, usize) {
        let (ptr, len, capacity) = self.into_raw_parts();
        // SAFETY: A `Vec` always has a non-null pointer.
        (unsafe { NonNull::new_unchecked(ptr) }, len, capacity)
    }

    /// Interns the `Vec<T>`, making the underlying memory read-only. This method should be
    /// called during compile time. (This is a no-op if called during runtime)
    ///
    /// This method must be called if the memory used by `Vec` needs to appear in the final
    /// values of constants.
    #[unstable(feature = "const_heap", issue = "79597")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const fn const_make_global(mut self) -> &'static [T]
    where
        T: Freeze,
    {
        // `const_make_global` requires the pointer to point to the beginning of a heap allocation,
        // which is not the case when `self.capacity()` is 0, or if `T::IS_ZST`,
        // which is why we instead return a new slice in this case.
        if self.capacity() == 0 || T::IS_ZST {
            let me = ManuallyDrop::new(self);
            // ignore-tidy-undocumented-unsafe
            unsafe { slice::from_raw_parts(NonNull::<T>::dangling().as_ptr(), me.len) }
        } else {
            // ignore-tidy-undocumented-unsafe
            unsafe { core::intrinsics::const_make_global(self.as_mut_ptr().cast()) };
            let me = ManuallyDrop::new(self);
            // ignore-tidy-undocumented-unsafe
            unsafe { slice::from_raw_parts(me.as_ptr(), me.len) }
        }
    }
}

#[cfg(not(no_global_oom_handling))]
#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
#[rustfmt::skip] // FIXME(fee1-dead): temporary measure before rustfmt is bumped
const impl<T, A: [const] Allocator + [const] Destruct> Vec<T, A> {
    /// Constructs a new, empty `Vec<T, A>` with at least the specified capacity
    /// with the provided allocator.
    ///
    /// The vector will be able to hold at least `capacity` elements without
    /// reallocating. This method is allowed to allocate for more elements than
    /// `capacity`. If `capacity` is zero, the vector [will not allocate].
    ///
    /// It is important to note that although the returned vector has the
    /// minimum *capacity* specified, the vector will have a zero *length*. For
    /// an explanation of the difference between length and capacity, see
    /// *[Capacity and reallocation]*.
    ///
    /// If it is important to know the exact allocated capacity of a `Vec`,
    /// always use the [`capacity`] method after construction.
    ///
    /// For `Vec<T, A>` where `T` is a zero-sized type, the vector
    /// [will not allocate], and the capacity will always be `usize::MAX`.
    ///
    /// [Capacity and reallocation]: #capacity-and-reallocation
    /// [`capacity`]: Vec::capacity
    /// [will not allocate]: self#memory-layout
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::alloc::System;
    ///
    /// let mut vec = Vec::with_capacity_in(10, System);
    ///
    /// // The vector contains no items, even though it has capacity for more
    /// assert_eq!(vec.len(), 0);
    /// assert!(vec.capacity() >= 10);
    ///
    /// // These are all done without reallocating...
    /// for i in 0..10 {
    ///     vec.push(i);
    /// }
    /// assert_eq!(vec.len(), 10);
    /// assert!(vec.capacity() >= 10);
    ///
    /// // ...but this may make the vector reallocate
    /// vec.push(11);
    /// assert_eq!(vec.len(), 11);
    /// assert!(vec.capacity() >= 11);
    ///
    /// // A vector of a zero-sized type will always over-allocate, since no
    /// // allocation is necessary
    /// let vec_units = Vec::<(), System>::with_capacity_in(10, System);
    /// assert_eq!(vec_units.capacity(), usize::MAX);
    /// ```
    #[inline]
    #[stable(feature = "allocator_api", since = "1.100.0")]
    pub fn with_capacity_in(capacity: usize, alloc: A) -> Self {
        Vec { buf: RawVec::with_capacity_in(capacity, alloc), len: 0 }
    }

    /// Appends an element to the back of a collection.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1, 2];
    /// vec.push(3);
    /// assert_eq!(vec, [1, 2, 3]);
    /// ```
    ///
    /// # Time complexity
    ///
    /// Takes amortized *O*(1) time. If the vector's length would exceed its
    /// capacity after the push, *O*(*capacity*) time is taken to copy the
    /// vector's elements to a larger allocation. This expensive operation is
    /// offset by the *capacity* *O*(1) insertions it allows.
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_confusables("push_back", "put", "append")]
    pub fn push(&mut self, value: T) {
        let _ = self.push_mut(value);
    }

    /// Appends an element to the back of a collection, returning a reference to it.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1, 2];
    /// let last = vec.push_mut(3);
    /// assert_eq!(*last, 3);
    /// assert_eq!(vec, [1, 2, 3]);
    ///
    /// let last = vec.push_mut(3);
    /// *last += 1;
    /// assert_eq!(vec, [1, 2, 3, 4]);
    /// ```
    ///
    /// # Time complexity
    ///
    /// Takes amortized *O*(1) time. If the vector's length would exceed its
    /// capacity after the push, *O*(*capacity*) time is taken to copy the
    /// vector's elements to a larger allocation. This expensive operation is
    /// offset by the *capacity* *O*(1) insertions it allows.
    #[inline]
    #[stable(feature = "push_mut", since = "1.95.0")]
    #[must_use = "if you don't need a reference to the value, use `Vec::push` instead"]
    pub fn push_mut(&mut self, value: T) -> &mut T {
        // Inform codegen that the length does not change across grow_one().
        let len = self.len;
        // This will panic or abort if we would allocate > isize::MAX bytes
        // or if the length increment would overflow for zero-sized types.
        if len == self.buf.capacity() {
            self.buf.grow_one();
        }
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let end = self.as_mut_ptr().add(len);
            ptr::write(end, value);
            self.len = len + 1;
            // SAFETY: We just wrote a value to the pointer that will live the lifetime of the reference.
            &mut *end
        }
    }
}

impl<T, A: Allocator> Vec<T, A> {
    /// Constructs a new, empty `Vec<T, A>`.
    ///
    /// The vector will not allocate until elements are pushed onto it.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::alloc::System;
    ///
    /// let vec: Vec<i32, System> = Vec::new_in(System);
    /// ```
    #[inline]
    #[stable(feature = "allocator_api", since = "1.100.0")]
    #[rustc_const_unstable(feature = "allocator_ext", issue = "163177")]
    pub const fn new_in(alloc: A) -> Self {
        Vec { buf: RawVec::new_in(alloc), len: 0 }
    }

    /// Constructs a new, empty `Vec<T, A>` with at least the specified capacity
    /// with the provided allocator.
    ///
    /// The vector will be able to hold at least `capacity` elements without
    /// reallocating. This method is allowed to allocate for more elements than
    /// `capacity`. If `capacity` is zero, the vector [will not allocate].
    ///
    /// # Errors
    ///
    /// Returns an error if the capacity exceeds `isize::MAX` _bytes_,
    /// or if the allocator reports allocation failure.
    ///
    /// [will not allocate]: self#memory-layout
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    // #[unstable(feature = "try_with_capacity", issue = "91913")]
    pub fn try_with_capacity_in(capacity: usize, alloc: A) -> Result<Self, TryReserveError> {
        Ok(Vec { buf: RawVec::try_with_capacity_in(capacity, alloc)?, len: 0 })
    }

    /// Creates a `Vec<T, A>` directly from a pointer, a length, a capacity,
    /// and an allocator.
    ///
    /// # Safety
    ///
    /// The parts must satisfy the invariants described in the [memory layout] section.
    ///
    /// Violating them may cause problems like corrupting the allocator's
    /// internal data structures. For example it is **not** safe
    /// to build a `Vec<u8>` from a pointer to a C `char` array with length `size_t`.
    /// It's also not safe to build one from a `Vec<u16>` and its length, because
    /// the allocator cares about the alignment, and these two types have different
    /// alignments. The buffer was allocated with alignment 2 (for `u16`), but after
    /// turning it into a `Vec<u8>` it'll be deallocated with alignment 1.
    ///
    /// The ownership of `ptr` is effectively transferred to the
    /// `Vec<T>` which may then deallocate, reallocate or change the
    /// contents of memory pointed to by the pointer at will. Ensure
    /// that nothing else uses the pointer after calling this
    /// function.
    ///
    /// [`String`]: crate::string::String
    /// [`allocate`]: crate::alloc::Allocator::allocate
    /// [memory layout]: self#memory-layout
    ///
    /// # Examples
    ///
    /// ```
    /// use std::alloc::System;
    ///
    /// use std::ptr;
    ///
    /// let mut v = Vec::with_capacity_in(3, System);
    /// v.push(1);
    /// v.push(2);
    /// v.push(3);
    ///
    /// // Deconstruct the vector into parts.
    /// let (p, len, cap, alloc) = v.into_raw_parts_with_allocator();
    ///
    /// unsafe {
    ///     // Overwrite memory with 4, 5, 6
    ///     for i in 0..len {
    ///         ptr::write(p.add(i), 4 + i);
    ///     }
    ///
    ///     // Put everything back together into a Vec
    ///     let rebuilt = Vec::from_raw_parts_in(p, len, cap, alloc.clone());
    ///     assert_eq!(rebuilt, [4, 5, 6]);
    /// }
    /// ```
    ///
    /// Using memory that was allocated elsewhere:
    ///
    /// ```rust
    /// use std::alloc::{AllocError, Allocator, Global, Layout};
    ///
    /// fn main() {
    ///     let layout = Layout::array::<u32>(16).expect("16 u32s take 64 bytes, so it shouldn't overflow");
    ///
    ///     let vec = unsafe {
    ///         let mem = match Global.allocate(layout) {
    ///             Ok(mem) => mem.cast::<u32>().as_ptr(),
    ///             Err(AllocError) => return,
    ///         };
    ///
    ///         mem.write(1_000_000);
    ///
    ///         Vec::from_raw_parts_in(mem, 1, 16, Global)
    ///     };
    ///
    ///     assert_eq!(vec, &[1_000_000]);
    ///     assert_eq!(vec.capacity(), 16);
    /// }
    /// ```
    #[inline]
    #[stable(feature = "allocator_api", since = "1.100.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    #[requires(!ptr.is_null() && verify::vec_parts_valid(ptr, length, capacity))]
    pub const unsafe fn from_raw_parts_in(
        ptr: *mut T,
        length: usize,
        capacity: usize,
        alloc: A,
    ) -> Self
    //@ req ptr as usize != 0 &*& fitting_parts_storage(?t, alloc, ptr, length, capacity, ?requested, ?actual, ?id);
    /*@
    ens fitting_parts_storage(t, result.buf.inner.alloc, ptr, length, capacity, requested, actual, id) &*&
        result.buf.inner.alloc == alloc &*& result.buf.inner.ptr.as_ptr() == ptr as *u8 &*&
        result.len == length &*&
        result.buf.inner.cap.as_inner() == if std::mem::size_of::<T>() == 0 { 0 } else { capacity };
    @*/
    {
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        //@ open fitting_parts_storage(t, alloc, ptr, length, capacity, requested, actual, id);
        /*@
        if std::mem::size_of::<T>() != 0 && capacity != 0 {
            mul_mono_l(1, std::mem::size_of::<T>(), capacity);
        }
        @*/
        //@ close fitting_parts_storage(t, alloc, ptr, length, capacity, requested, actual, id);
        ub_checks::assert_unsafe_precondition!(
            check_library_ub,
            "Vec::from_raw_parts_in requires that length <= capacity",
            (length: usize = length, capacity: usize = capacity) => length <= capacity
        );
        // SAFETY: Upheld by caller.
        unsafe { Vec { buf: RawVec::from_raw_parts_in(ptr, capacity, alloc), len: length } }
    }

    #[doc(alias = "from_non_null_parts_in")]
    /// Creates a `Vec<T, A>` directly from a `NonNull` pointer, a length, a capacity,
    /// and an allocator.
    ///
    /// # Safety
    ///
    /// The parts must satisfy the invariants described in the [memory layout] section.
    ///
    /// Violating them may cause problems like corrupting the allocator's
    /// internal data structures. For example it is **not** safe
    /// to build a `Vec<u8>` from a pointer to a C `char` array with length `size_t`.
    /// It's also not safe to build one from a `Vec<u16>` and its length, because
    /// the allocator cares about the alignment, and these two types have different
    /// alignments. The buffer was allocated with alignment 2 (for `u16`), but after
    /// turning it into a `Vec<u8>` it'll be deallocated with alignment 1.
    ///
    /// The ownership of `ptr` is effectively transferred to the
    /// `Vec<T>` which may then deallocate, reallocate or change the
    /// contents of memory pointed to by the pointer at will. Ensure
    /// that nothing else uses the pointer after calling this
    /// function.
    ///
    /// [`String`]: crate::string::String
    /// [`dealloc`]: crate::alloc::GlobalAlloc::dealloc
    /// [memory layout]: self#memory-layout
    ///
    /// # Examples
    ///
    /// ```
    /// use std::alloc::System;
    ///
    /// let mut v = Vec::with_capacity_in(3, System);
    /// v.push(1);
    /// v.push(2);
    /// v.push(3);
    ///
    /// // Deconstruct the vector into parts.
    /// let (p, len, cap, alloc) = v.into_parts_with_allocator();
    ///
    /// unsafe {
    ///     // Overwrite memory with 4, 5, 6
    ///     for i in 0..len {
    ///         p.add(i).write(4 + i);
    ///     }
    ///
    ///     // Put everything back together into a Vec
    ///     let rebuilt = Vec::from_parts_in(p, len, cap, alloc.clone());
    ///     assert_eq!(rebuilt, [4, 5, 6]);
    /// }
    /// ```
    ///
    /// Using memory that was allocated elsewhere:
    ///
    /// ```rust
    /// use std::alloc::{AllocError, Allocator, Global, Layout};
    ///
    /// fn main() {
    ///     let layout = Layout::array::<u32>(16).expect("16 u32s take 64 bytes, so it shouldn't overflow");
    ///
    ///     let vec = unsafe {
    ///         let mem = match Global.allocate(layout) {
    ///             Ok(mem) => mem.cast::<u32>(),
    ///             Err(AllocError) => return,
    ///         };
    ///
    ///         mem.write(1_000_000);
    ///
    ///         Vec::from_parts_in(mem, 1, 16, Global)
    ///     };
    ///
    ///     assert_eq!(vec, &[1_000_000]);
    ///     assert_eq!(vec.capacity(), 16);
    /// }
    /// ```
    #[inline]
    #[stable(feature = "allocator_api", since = "1.100.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    #[requires(verify::vec_parts_valid(ptr.as_ptr(), length, capacity))]
    pub const unsafe fn from_parts_in(
        ptr: NonNull<T>,
        length: usize,
        capacity: usize,
        alloc: A,
    ) -> Self
    /*@
    req fitting_parts_storage(?t, alloc, ptr.as_ptr(), length, capacity, ?requested, ?actual, ?id);
    @*/
    /*@
    ens fitting_parts_storage(t, result.buf.inner.alloc, ptr.as_ptr(), length, capacity, requested, actual, id) &*&
        result.buf.inner.alloc == alloc &*& result.buf.inner.ptr.as_ptr() == ptr.as_ptr() as *u8 &*&
        result.len == length &*&
        result.buf.inner.cap.as_inner() == if std::mem::size_of::<T>() == 0 { 0 } else { capacity };
    @*/
    {
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        //@ open fitting_parts_storage(t, alloc, ptr.as_ptr(), length, capacity, requested, actual, id);
        /*@
        if std::mem::size_of::<T>() != 0 && capacity != 0 {
            mul_mono_l(1, std::mem::size_of::<T>(), capacity);
        }
        @*/
        //@ close fitting_parts_storage(t, alloc, ptr.as_ptr(), length, capacity, requested, actual, id);
        ub_checks::assert_unsafe_precondition!(
            check_library_ub,
            "Vec::from_parts_in requires that length <= capacity",
            (length: usize = length, capacity: usize = capacity) => length <= capacity
        );
        // SAFETY: Upheld by caller.
        unsafe { Vec { buf: RawVec::from_nonnull_in(ptr, capacity, alloc), len: length } }
    }

    /// Decomposes a `Vec<T>` into its raw components: `(pointer, length, capacity, allocator)`.
    ///
    /// Returns the raw pointer to the underlying data, the length of the vector (in elements),
    /// the allocated capacity of the data (in elements), and the allocator. These are the same
    /// arguments in the same order as the arguments to [`from_raw_parts_in`].
    ///
    /// After calling this function, the caller is responsible for the
    /// memory previously managed by the `Vec`. The only way to do
    /// this is to convert the raw pointer, length, and capacity back
    /// into a `Vec` with the [`from_raw_parts_in`] function, allowing
    /// the destructor to perform the cleanup.
    ///
    /// [`from_raw_parts_in`]: Vec::from_raw_parts_in
    ///
    /// # Examples
    ///
    /// ```
    /// use std::alloc::System;
    ///
    /// let mut v: Vec<i32, System> = Vec::new_in(System);
    /// v.push(-1);
    /// v.push(0);
    /// v.push(1);
    ///
    /// let (ptr, len, cap, alloc) = v.into_raw_parts_with_allocator();
    ///
    /// let rebuilt = unsafe {
    ///     // We can now make changes to the components, such as
    ///     // transmuting the raw pointer to a compatible type.
    ///     let ptr = ptr as *mut u32;
    ///
    ///     Vec::from_raw_parts_in(ptr, len, cap, alloc)
    /// };
    /// assert_eq!(rebuilt, [4294967295, 0, 1]);
    /// ```
    #[must_use = "losing the pointer will leak memory"]
    #[stable(feature = "allocator_api", since = "1.100.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const fn into_raw_parts_with_allocator(self) -> (*mut T, usize, usize, A)
    //@ req thread_token(currentThread) &*& Vec_own::<T, A>(currentThread, self);
    /*@
    ens thread_token(currentThread) &*& result.0 == self.buf.inner.ptr.as_ptr() as *T &*&
        result.1 == self.len &*& result.2 == logical_cap(self) &*& result.3 == self.buf.inner.alloc &*&
        parts_storage(currentThread, result.3, result.0, result.1, result.2);
    @*/
    /*@
    safety_proof {
        let result = call();
        open parts_storage(_t, result.3, result.0, result.1, result.2);
        std::alloc::Allocator_to_own(result.3);
        close raw_ptr_own::<T>(_t, result.0);
        close usize_own(_t, result.1);
        close usize_own(_t, result.2);
        close_tuple_4_own(_t, result);
        leak array_at_lft(_, _, _, _) &*& foreach(_, own::<T>(_t));
        if logical_cap(self) != 0 && std::mem::size_of::<T>() != 0 {
            leak std::alloc::alloc_block_in(_, _, _);
            leak array_at_lft_::<u8>(_, _, _, _);
        }
    }
    @*/
    {
        let mut me = ManuallyDrop::new(self);
        //@ open Vec_own::<T,A>(currentThread, self);
        //@ close_points_to(&me.buf);
        //@ let len_ref = precreate_ref(&me);
        //@ init_ref_readonly(len_ref, 1/2);
        //@ let k = begin_lifetime();
        //@ close ref_initialized_::<Vec<T,A>>(len_ref)();
        //@ borrow(k, ref_initialized_(len_ref));
        //@ full_borrow_into_frac(k, ref_initialized_(len_ref));
        //@ open_frac_borrow(k, ref_initialized_(len_ref), 1/2);
        //@ open [?f]ref_initialized_::<Vec<T,A>>(len_ref)();
        //@ open_points_to(len_ref);
        let len = me.len();
        //@ close_points_to(len_ref, 1/2);
        //@ close [f]ref_initialized_::<Vec<T,A>>(len_ref)();
        //@ close_frac_borrow(f, ref_initialized_(len_ref));
        //@ end_lifetime(k);
        //@ borrow_end(k, ref_initialized_(len_ref));
        //@ open ref_initialized_::<Vec<T,A>>(len_ref)();
        //@ end_ref_readonly(len_ref);
        //@ let cap_ref = precreate_ref(&me);
        //@ init_ref_readonly(cap_ref, 1/2);
        //@ let k2 = begin_lifetime();
        //@ close ref_initialized_::<Vec<T,A>>(cap_ref)();
        //@ borrow(k2, ref_initialized_(cap_ref));
        //@ full_borrow_into_frac(k2, ref_initialized_(cap_ref));
        //@ open_frac_borrow(k2, ref_initialized_(cap_ref), 1/2);
        //@ open [?g]ref_initialized_::<Vec<T,A>>(cap_ref)();
        //@ close exists(true);
        let capacity = me.capacity();
        //@ close [g]ref_initialized_::<Vec<T,A>>(cap_ref)();
        //@ close_frac_borrow(g, ref_initialized_(cap_ref));
        //@ end_lifetime(k2);
        //@ borrow_end(k2, ref_initialized_(cap_ref));
        //@ open ref_initialized_::<Vec<T,A>>(cap_ref)();
        //@ end_ref_readonly(cap_ref);
        let ptr = me.as_mut_ptr();
        //@ let alloc_ref = precreate_ref(&me);
        //@ init_ref_readonly(alloc_ref, 1/2);
        //@ let k3 = begin_lifetime();
        //@ close ref_initialized_::<Vec<T,A>>(alloc_ref)();
        //@ borrow(k3, ref_initialized_(alloc_ref));
        //@ full_borrow_into_frac(k3, ref_initialized_(alloc_ref));
        //@ open_frac_borrow(k3, ref_initialized_(alloc_ref), 1/2);
        //@ open [?af]ref_initialized_::<Vec<T,A>>(alloc_ref)();
        //@ assert [?copy](*alloc_ref |-> self);
        //@ close [copy]mk_points_to::<Vec<T,A>>(alloc_ref,self)();
        //@ let receiver = mk_points_to(alloc_ref,self);
        //@ close scaledp(copy,receiver)();
        //@ borrow(k3,scaledp(copy,receiver));
        //@ full_borrow_into_frac(k3,scaledp(copy,receiver));
        //@ frac_borrow_implies_scaled(k3,copy,receiver);
        //@ close points_to_shared(k3,alloc_ref,self);
        //@ leak points_to_shared(k3,alloc_ref,self);
        //@ close exists(true);
        let a = me.allocator();
        //@ close [af]ref_initialized_::<Vec<T,A>>(alloc_ref)();
        //@ close_frac_borrow(af,ref_initialized_(alloc_ref));
        //@ open points_to_shared(k3,a,self.buf.inner.alloc);
        //@ open_frac_borrow(k3,mk_points_to(a,self.buf.inner.alloc),1/2);
        //@ open [?fa]mk_points_to::<A>(a,self.buf.inner.alloc)();
        let alloc = unsafe { ptr::read(a) };
        //@ close [fa]mk_points_to::<A>(a,self.buf.inner.alloc)();
        //@ close_frac_borrow(fa,mk_points_to(a,self.buf.inner.alloc));
        //@ end_lifetime(k3);
        //@ borrow_end(k3,scaledp(copy,receiver));
        //@ open scaledp(copy,receiver)();
        //@ open [copy]mk_points_to::<Vec<T,A>>(alloc_ref,self)();
        //@ borrow_end(k3,ref_initialized_(alloc_ref));
        //@ open ref_initialized_::<Vec<T,A>>(alloc_ref)();
        //@ end_ref_readonly(alloc_ref);
        //@ open_points_to(&me);
        //@ open raw_vec::raw_geometry(self.buf.inner, std::alloc::Layout::new::<T>());
        (ptr, len, capacity, alloc)
    }

    #[doc(alias = "into_non_null_parts_with_alloc")]
    /// Decomposes a `Vec<T>` into its raw components: `(NonNull pointer, length, capacity, allocator)`.
    ///
    /// Returns the `NonNull` pointer to the underlying data, the length of the vector (in elements),
    /// the allocated capacity of the data (in elements), and the allocator. These are the same
    /// arguments in the same order as the arguments to [`from_parts_in`].
    ///
    /// After calling this function, the caller is responsible for the
    /// memory previously managed by the `Vec`. The only way to do
    /// this is to convert the `NonNull` pointer, length, and capacity back
    /// into a `Vec` with the [`from_parts_in`] function, allowing
    /// the destructor to perform the cleanup.
    ///
    /// [`from_parts_in`]: Vec::from_parts_in
    ///
    /// # Examples
    ///
    /// ```
    /// use std::alloc::System;
    ///
    /// let mut v: Vec<i32, System> = Vec::new_in(System);
    /// v.push(-1);
    /// v.push(0);
    /// v.push(1);
    ///
    /// let (ptr, len, cap, alloc) = v.into_parts_with_allocator();
    ///
    /// let rebuilt = unsafe {
    ///     // We can now make changes to the components, such as
    ///     // transmuting the raw pointer to a compatible type.
    ///     let ptr = ptr.cast::<u32>();
    ///
    ///     Vec::from_parts_in(ptr, len, cap, alloc)
    /// };
    /// assert_eq!(rebuilt, [4294967295, 0, 1]);
    /// ```
    #[must_use = "losing the pointer will leak memory"]
    #[stable(feature = "allocator_api", since = "1.100.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    pub const fn into_parts_with_allocator(self) -> (NonNull<T>, usize, usize, A) {
        let (ptr, len, capacity, alloc) = self.into_raw_parts_with_allocator();
        // SAFETY: A `Vec` always has a non-null pointer.
        (unsafe { NonNull::new_unchecked(ptr) }, len, capacity, alloc)
    }

    /// Returns the total number of elements the vector can hold without
    /// reallocating.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec: Vec<i32> = Vec::with_capacity(10);
    /// vec.push(42);
    /// assert!(vec.capacity() >= 10);
    /// ```
    ///
    /// A vector with zero-sized elements will always have a capacity of usize::MAX:
    ///
    /// ```
    /// #[derive(Clone)]
    /// struct ZeroSized;
    ///
    /// fn main() {
    ///     assert_eq!(std::mem::size_of::<ZeroSized>(), 0);
    ///     let v = vec![ZeroSized; 0];
    ///     assert_eq!(v.capacity(), usize::MAX);
    /// }
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn capacity(&self) -> usize
    /*@
    req exists::<bool>(?snapshot) &*& if snapshot {
        [?f](*self |-> ?v) &*& ens [f](*self |-> v) &*& result == logical_cap(v)
    } else {
        pointer_within_limits(&(*self).buf) == true &*&
        [_]raw_vec::RawVec_share_(?k, ?t, &(*self).buf, ?id, ?p, ?cap) &*& [?q]lifetime_token(k) &*&
        ens [q]lifetime_token(k) &*& result == cap
    };
    @*/
    //@ ens true;
    /*@
    safety_proof {
        open Vec_share::<T,A>(?k,_t,self);
        close exists(false);
        call();
    }
    @*/
    {
        //@ let child = precreate_ref(&(*self).buf);
        /*@
        if snapshot {
            assert [?f](*self |-> ?before);
            open_points_to(self);
            close_points_to(&(*self).buf,f);
            init_ref_readonly(child,1/2);
        } else {
            assert [_]raw_vec::RawVec_share_(?k, ?t, &(*self).buf, ?id, ?p, ?cap);
            assert [?q]lifetime_token(k);
            raw_vec::init_ref_RawVec_(child);
            open_frac_borrow(k,ref_initialized_(child),q/2);
            open [?held]ref_initialized_::<raw_vec::RawVec<T,A>>(child)();
        }
        @*/
        //@ close exists(snapshot);
        let value = self.buf.capacity();
        /*@
        if snapshot {
            end_ref_readonly(child);
            assert [?f](*self).buf |-> _;
            open_points_to(&(*self).buf);
            close_points_to(self,f);
        } else {
            assert [?held]ref_initialized::<raw_vec::RawVec<T,A>>(child);
            close [held]ref_initialized_::<raw_vec::RawVec<T,A>>(child)();
            close_frac_borrow(held,ref_initialized_(child));
        }
        @*/
        value
    }

    /// Reserves capacity for at least `additional` more elements to be inserted
    /// in the given `Vec<T>`. The collection may reserve more space to
    /// speculatively avoid frequent reallocations. After calling `reserve`,
    /// capacity will be greater than or equal to `self.len() + additional`.
    /// Does nothing if capacity is already sufficient.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1];
    /// vec.reserve(10);
    /// assert!(vec.capacity() >= 11);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_diagnostic_item = "vec_reserve"]
    pub fn reserve(&mut self, additional: usize)
    //@ req thread_token(currentThread) &*& *self |-> ?v &*& Vec_own::<T, A>(currentThread, v);
    /*@
    ens thread_token(currentThread) &*& *self |-> ?w &*& Vec_own::<T, A>(currentThread, w) &*&
        w.len == v.len &*& w.len + additional <= logical_cap(w) &*& logical_cap(v) <= logical_cap(w);
    @*/
    /*@ safety_proof { call(); } @*/
    {
        //@ into_raw_buffer(currentThread, v);
        //@ assert raw_vec::RawVec(currentThread, v.buf, ?id, ?p, ?cap);
        //@ assert foreach(?values, own::<T>(currentThread));
        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf);
        unsafe { raw_vec_reserve__VeriFast_wrapper(&mut self.buf, self.len, additional) };
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ assert *self |-> ?w;
        //@ assert raw_vec::RawVec(currentThread, w.buf, id, ?p1, ?cap1);
        //@ assert array_at_lft_(id.lft, p1, cap1, ?slots);
        //@ take_of_prefix(v.len, cap, slots);
        //@ from_raw_buffer(currentThread, w, id, p1, cap1, values);
    }

    /// Reserves the minimum capacity for at least `additional` more elements to
    /// be inserted in the given `Vec<T>`. Unlike [`reserve`], this will not
    /// deliberately over-allocate to speculatively avoid frequent allocations.
    /// After calling `reserve_exact`, capacity will be greater than or equal to
    /// `self.len() + additional`. Does nothing if the capacity is already
    /// sufficient.
    ///
    /// Note that the allocator may give the collection more space than it
    /// requests. Therefore, capacity can not be relied upon to be precisely
    /// minimal. Prefer [`reserve`] if future insertions are expected.
    ///
    /// [`reserve`]: Vec::reserve
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1];
    /// vec.reserve_exact(10);
    /// assert!(vec.capacity() >= 11);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn reserve_exact(&mut self, additional: usize) {
        self.buf.reserve_exact(self.len, additional);
    }

    /// Tries to reserve capacity for at least `additional` more elements to be inserted
    /// in the given `Vec<T>`. The collection may reserve more space to speculatively avoid
    /// frequent reallocations. After calling `try_reserve`, capacity will be
    /// greater than or equal to `self.len() + additional` if it returns
    /// `Ok(())`. Does nothing if capacity is already sufficient. This method
    /// preserves the contents even if an error occurs.
    ///
    /// # Errors
    ///
    /// If the capacity overflows, or the allocator reports a failure, then an error
    /// is returned.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::TryReserveError;
    ///
    /// fn process_data(data: &[u32]) -> Result<Vec<u32>, TryReserveError> {
    ///     let mut output = Vec::new();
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
    /// # process_data(&[1, 2, 3]).expect("this test needs 12 bytes, so it shouldn't fail");
    /// ```
    #[stable(feature = "try_reserve", since = "1.57.0")]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), TryReserveError> {
        self.buf.try_reserve(self.len, additional)
    }

    /// Tries to reserve the minimum capacity for at least `additional`
    /// elements to be inserted in the given `Vec<T>`. Unlike [`try_reserve`],
    /// this will not deliberately over-allocate to speculatively avoid frequent
    /// allocations. After calling `try_reserve_exact`, capacity will be greater
    /// than or equal to `self.len() + additional` if it returns `Ok(())`.
    /// Does nothing if the capacity is already sufficient.
    ///
    /// Note that the allocator may give the collection more space than it
    /// requests. Therefore, capacity can not be relied upon to be precisely
    /// minimal. Prefer [`try_reserve`] if future insertions are expected.
    ///
    /// [`try_reserve`]: Vec::try_reserve
    ///
    /// # Errors
    ///
    /// If the capacity overflows, or the allocator reports a failure, then an error
    /// is returned.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::collections::TryReserveError;
    ///
    /// fn process_data(data: &[u32]) -> Result<Vec<u32>, TryReserveError> {
    ///     let mut output = Vec::new();
    ///
    ///     // Pre-reserve the memory, exiting if we can't
    ///     output.try_reserve_exact(data.len())?;
    ///
    ///     // Now we know this can't OOM in the middle of our complex work
    ///     output.extend(data.iter().map(|&val| {
    ///         val * 2 + 5 // very complicated
    ///     }));
    ///
    ///     Ok(output)
    /// }
    /// # process_data(&[1, 2, 3]).expect("this test needs 12 bytes, so it shouldn't fail");
    /// ```
    #[stable(feature = "try_reserve", since = "1.57.0")]
    pub fn try_reserve_exact(&mut self, additional: usize) -> Result<(), TryReserveError> {
        self.buf.try_reserve_exact(self.len, additional)
    }

    /// Shrinks the capacity of the vector as much as possible.
    ///
    /// When `vec.len() == vec.capacity()` the allocation is unchanged. Otherwise, the behavior of
    /// this method depends on the allocator, which may either shrink the vector in-place or
    /// reallocate. The resulting vector might still have some excess capacity, just as
    /// is the case for [`with_capacity`]. See [`Allocator::shrink`] for more details.
    ///
    /// [`with_capacity`]: Vec::with_capacity
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = Vec::with_capacity(10);
    /// vec.extend([1, 2, 3]);
    /// assert!(vec.capacity() >= 10);
    /// vec.shrink_to_fit();
    /// assert!(vec.capacity() >= 3);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn shrink_to_fit(&mut self)
    //@ req thread_token(currentThread) &*& *self |-> ?v &*& Vec_own::<T, A>(currentThread, v);
    /*@
    ens thread_token(currentThread) &*& *self |-> ?w &*& Vec_own::<T, A>(currentThread, w) &*&
        w.len == v.len &*& logical_cap(w) == if std::mem::size_of::<T>() == 0 { usize::MAX } else { v.len };
    @*/
    /*@ safety_proof { call(); } @*/
    {
        //@ into_raw_buffer(currentThread, v);
        //@ assert raw_vec::RawVec(currentThread, v.buf, ?id, ?p, ?cap);
        //@ assert foreach(?values, own::<T>(currentThread));
        //@ assert array_at_lft_(id.lft, p, cap, ?slots);
        //@ let receiver = precreate_ref(self);
        //@ init_ref_readonly(receiver, 1/2);
        //@ close exists(true);
        let capacity = self.capacity();
        //@ end_ref_readonly(receiver);
        //@ open_points_to(self);
        if capacity > self.len {
            //@ close_points_to(&(*self).buf);
            self.buf.shrink_to_fit(self.len);
            //@ open_points_to(&(*self).buf);
            //@ close_points_to(self);
            //@ assert *self |-> ?w;
            //@ assert raw_vec::RawVec(currentThread, w.buf, id, ?p1, ?cap1);
            //@ take_of_prefix(v.len, cap1, slots);
            //@ from_raw_buffer(currentThread, w, id, p1, cap1, values);
        } else {
            //@ close_points_to(self);
            //@ from_raw_buffer(currentThread, v, id, p, cap, values);
        }
    }

    /// Shrinks the capacity of the vector with a lower bound.
    ///
    /// The capacity will remain at least as large as both the length
    /// and the supplied value.
    ///
    /// If the current capacity is less than the lower limit, this is a no-op.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = Vec::with_capacity(10);
    /// vec.extend([1, 2, 3]);
    /// assert!(vec.capacity() >= 10);
    /// vec.shrink_to(4);
    /// assert!(vec.capacity() >= 4);
    /// vec.shrink_to(0);
    /// assert!(vec.capacity() >= 3);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "shrink_to", since = "1.56.0")]
    pub fn shrink_to(&mut self, min_capacity: usize) {
        if self.capacity() > min_capacity {
            self.buf.shrink_to_fit(cmp::max(self.len, min_capacity));
        }
    }

    /// Tries to shrink the capacity of the vector as much as possible
    ///
    /// The behavior of this method depends on the allocator, which may either shrink the vector
    /// in-place or reallocate. The resulting vector might still have some excess capacity, just as
    /// is the case for [`with_capacity`]. See [`Allocator::shrink`] for more details.
    ///
    /// [`with_capacity`]: Vec::with_capacity
    ///
    /// # Errors
    ///
    /// This function returns an error if the allocator fails to shrink the allocation,
    /// the vector thereafter is still safe to use, the capacity remains unchanged
    /// however. See [`Allocator::shrink`].
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(vec_fallible_shrink)]
    ///
    /// let mut vec = Vec::with_capacity(10);
    /// vec.extend([1, 2, 3]);
    /// assert!(vec.capacity() >= 10);
    /// vec.try_shrink_to_fit().expect("for this test, shrink shouldn't fail");
    /// assert!(vec.capacity() >= 3);
    /// ```
    #[unstable(feature = "vec_fallible_shrink", issue = "152350")]
    #[inline]
    pub fn try_shrink_to_fit(&mut self) -> Result<(), TryReserveError> {
        if self.capacity() > self.len { self.buf.try_shrink_to_fit(self.len) } else { Ok(()) }
    }

    /// Shrinks the capacity of the vector with a lower bound.
    ///
    /// The capacity will remain at least as large as both the length
    /// and the supplied value.
    ///
    /// If the current capacity is less than the lower limit, this is a no-op.
    ///
    /// # Errors
    ///
    /// This function returns an error if the allocator fails to shrink the allocation,
    /// the vector thereafter is still safe to use, the capacity remains unchanged
    /// however. See [`Allocator::shrink`].
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(vec_fallible_shrink)]
    ///
    /// let mut vec = Vec::with_capacity(10);
    /// vec.extend([1, 2, 3]);
    /// assert!(vec.capacity() >= 10);
    /// vec.try_shrink_to(4).expect("for this test, shrink shouldn't fail");
    /// assert!(vec.capacity() >= 4);
    /// vec.try_shrink_to(0).expect("this is a no-op and thus the allocator isn't involved.");
    /// assert!(vec.capacity() >= 3);
    /// ```
    #[unstable(feature = "vec_fallible_shrink", issue = "152350")]
    #[inline]
    pub fn try_shrink_to(&mut self, min_capacity: usize) -> Result<(), TryReserveError> {
        if self.capacity() > min_capacity {
            self.buf.try_shrink_to_fit(cmp::max(self.len, min_capacity))
        } else {
            Ok(())
        }
    }

    /// Converts the vector into a boxed slice.
    ///
    /// This conversion is in-place if `vec.len() == vec.capacity()`.
    ///
    /// Before doing the conversion, this method adjusts the vector's allocation as
    /// needed so that, if a backing allocation is present, the layout of the returned
    /// slice [*fits*] that allocation. Thus, the vector's former capacity is not needed
    /// to determine a layout suitable for deallocation.
    ///
    /// [*fits*]: crate::alloc::Allocator#memory-fitting
    ///
    /// # Examples
    ///
    /// ```
    /// let v = vec![1, 2, 3];
    ///
    /// let slice = v.into_boxed_slice();
    /// ```
    ///
    /// The vector's spare capacity is not retained:
    ///
    /// ```
    /// let mut vec = Vec::with_capacity(10);
    /// vec.extend([1, 2, 3]);
    ///
    /// assert!(vec.capacity() >= 10);
    /// let slice = vec.into_boxed_slice();
    /// assert_eq!(slice.into_vec().capacity(), 3);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn into_boxed_slice(mut self) -> Box<[T], A> {
        self.shrink_to_fit();
        let me = ManuallyDrop::new(self);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let buf = ptr::read(&me.buf);
            let len = me.len();
            buf.into_box(len).assume_init()
        }
    }

    /// Converts the Vec into a boxed array. This conversion will discard any spare capacity,
    /// if there is any, see [`Vec::into_boxed_slice`].
    /// If you merely wish for a reference to an array, use [`as_array`](https://doc.rust-lang.org/stable/std/primitive.slice.html#method.as_array).
    ///
    /// # Errors
    ///
    /// Returns the original `Vec<T>` in the `Err` variant if [`Vec::len`] does not equal `N`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(alloc_slice_into_array)]
    /// let vec: Vec<i32> = vec![1, 2, 3];
    /// let box_array: Box<[i32; 3]> = vec.clone().into_array().unwrap();
    /// let not_enough_elements: Result<Box<[i32; 4]>, Vec<i32>> = vec.into_array::<4>();
    /// assert_eq!(not_enough_elements, Err(vec![1, 2, 3]));
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "alloc_slice_into_array", issue = "148082")]
    pub fn into_array<const N: usize>(self) -> Result<Box<[T; N], A>, Self> {
        if self.len() == N {
            // SAFETY: `Box::into_array` is guaranteed to return `Ok` if the
            // length of the slice is equal to `N`.
            // `self.into_boxed_slice().len()` is equal to `self.len()`,
            // which we just checked.
            Ok(unsafe { self.into_boxed_slice().into_array().unwrap_unchecked() })
        } else {
            Err(self)
        }
    }

    /// Shortens the vector, keeping the first `len` elements and dropping
    /// the rest.
    ///
    /// If `len` is greater or equal to the vector's current length, this has
    /// no effect.
    ///
    /// The [`drain`] method can emulate `truncate`, but causes the excess
    /// elements to be returned instead of dropped.
    ///
    /// Note that this method has no effect on the allocated capacity
    /// of the vector.
    ///
    /// # Examples
    ///
    /// Truncating a five element vector to two elements:
    ///
    /// ```
    /// let mut vec = vec![1, 2, 3, 4, 5];
    /// vec.truncate(2);
    /// assert_eq!(vec, [1, 2]);
    /// ```
    ///
    /// No truncation occurs when `len` is greater than or equal to the
    /// vector's current length:
    ///
    /// ```
    /// let mut vec = vec![1, 2, 3];
    /// vec.truncate(8);
    /// assert_eq!(vec, [1, 2, 3]);
    /// ```
    ///
    /// Truncating when `len == 0` is equivalent to calling the [`clear`]
    /// method.
    ///
    /// ```
    /// let mut vec = vec![1, 2, 3];
    /// vec.truncate(0);
    /// assert_eq!(vec, []);
    /// ```
    ///
    /// [`clear`]: Vec::clear
    /// [`drain`]: Vec::drain
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn truncate(&mut self, len: usize)
    //@ req thread_token(currentThread) &*& *self |-> ?v &*& Vec_own::<T, A>(currentThread, v);
    /*@
    ens thread_token(currentThread) &*& *self |-> ?w &*& Vec_own::<T, A>(currentThread, w) &*&
        w.len == if len < v.len { len } else { v.len };
    @*/
    /*@ safety_proof { call(); } @*/
    {
        // SAFETY: `BufWriter::flush_buf` assumes that this will not
        // de-initialize any elements of the spare capacity.

        // This is safe because:
        //
        // * the slice passed to `drop_in_place` is valid; the `len >= self.len`
        //   case avoids creating an invalid slice, and
        // * the `len` of the vector is shrunk before calling `drop_in_place`,
        //   such that no value will be dropped twice in case `drop_in_place`
        //   were to panic once (if it panics twice, the program aborts).
        unsafe {
            //@ open_points_to(self);
            if len >= self.len {
                //@ close_points_to(self);
                return;
            }
            let remaining_len = self.len - len;
            //@ close_points_to(self);
            //@ open Vec_own::<T, A>(currentThread, v);
            //@ open parts_storage(currentThread, _, ?p, _, _);
            //@ assert std::alloc::Allocator(currentThread, v.buf.inner.alloc, ?id);
            //@ assert array_at_lft(id.lft, p, v.len, ?values);
            //@ array_at_lft_split(p, len);
            //@ foreach_split(values, own::<T>(currentThread), len);
            let s = self.as_mut_ptr().add(len).cast_slice(remaining_len);
            //@ assert *self |-> ?same_buffer;
            //@ open_points_to(self);
            self.len = len;
            //@ close_points_to(self);
            //@ assert *self |-> ?w;
            //@ close_points_to_slice_at_lft(s);
            //@ std::alloc::Allocator_inv();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let q = lifetime_token_trade(func_lft, 1/2, id.lft);
            //@ open_points_to_at_lft(s, q);
            //@ close <[T]>.own(currentThread, slice_of_elems(drop(len, values)));
            ptr::drop_in_place(s);
            //@ close_points_to_at_lft_(s);
            //@ lifetime_token_trade_back(q, id.lft);
            //@ open_points_to_slice_at_lft_(s);
            //@ array_at_lft__to_u8s_at_lft_(p + len, remaining_len);
            /*@
            if std::mem::size_of::<T>() == 0 {
                open array_at_lft_::<u8>(id.lft, (p + len) as *u8, 0, _);
            } else {
                array_at_lft__join((p + len) as *u8);
            }
            @*/
            //@ close parts_storage(currentThread, w.buf.inner.alloc, p, len, logical_cap(w));
            //@ close Vec_own::<T, A>(currentThread, w);
        }
    }

    /// Extracts a slice containing the entire vector.
    ///
    /// Equivalent to `&s[..]`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::io::{self, Write};
    /// let buffer = vec![1, 2, 3, 5, 8];
    /// io::sink().write(buffer.as_slice()).unwrap();
    /// ```
    #[inline]
    #[stable(feature = "vec_as_slice", since = "1.7.0")]
    #[rustc_diagnostic_item = "vec_as_slice"]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn as_slice(&self) -> &[T] {
        // SAFETY: `slice::from_raw_parts` requires pointee is a contiguous, aligned buffer of size
        // `len` containing properly-initialized `T`s. Data must not be mutated for the returned
        // lifetime. Further, `len * size_of::<T>` <= `isize::MAX`, and allocation does not
        // "wrap" through overflowing memory addresses.
        //
        // * Vec API guarantees that self.buf:
        //      * contains only properly-initialized items within 0..len
        //      * is aligned, contiguous, and valid for `len` reads
        //      * obeys size and address-wrapping constraints
        //
        // * We only construct `&mut` references to `self.buf` through `&mut self` methods; borrow-
        //   check ensures that it is not possible to mutably alias `self.buf` within the
        //   returned lifetime.
        unsafe {
            // normally this would use `slice::from_raw_parts`, but it's
            // instantiated often enough that avoiding the UB check is worth it
            &*core::intrinsics::aggregate_raw_ptr::<*const [T], _, _>(self.as_ptr(), self.len)
        }
    }

    /// Extracts a mutable slice of the entire vector.
    ///
    /// Equivalent to `&mut s[..]`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::io::{self, Read};
    /// let mut buffer = vec![0; 3];
    /// io::repeat(0b101).read_exact(buffer.as_mut_slice()).unwrap();
    /// ```
    #[inline]
    #[stable(feature = "vec_as_slice", since = "1.7.0")]
    #[rustc_diagnostic_item = "vec_as_mut_slice"]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn as_mut_slice(&mut self) -> &mut [T] {
        // SAFETY: `BufWriter::flush_buf` assumes that this will not
        // de-initialize any elements of the spare capacity.

        // SAFETY: `slice::from_raw_parts_mut` requires pointee is a contiguous, aligned buffer of
        // size `len` containing properly-initialized `T`s. Data must not be accessed through any
        // other pointer for the returned lifetime. Further, `len * size_of::<T>` <=
        // `isize::MAX` and allocation does not "wrap" through overflowing memory addresses.
        //
        // * Vec API guarantees that self.buf:
        //      * contains only properly-initialized items within 0..len
        //      * is aligned, contiguous, and valid for `len` reads
        //      * obeys size and address-wrapping constraints
        //
        // * We only construct references to `self.buf` through `&self` and `&mut self` methods;
        //   borrow-check ensures that it is not possible to construct a reference to `self.buf`
        //   within the returned lifetime.
        unsafe {
            // normally this would use `slice::from_raw_parts_mut`, but it's
            // instantiated often enough that avoiding the UB check is worth it
            &mut *core::intrinsics::aggregate_raw_ptr::<*mut [T], _, _>(self.as_mut_ptr(), self.len)
        }
    }

    /// Returns a raw pointer to the vector's buffer, or a dangling raw pointer
    /// valid for zero sized reads if the vector [didn't allocate].
    ///
    /// The caller must ensure that the vector outlives the pointer this
    /// function returns, or else it will end up dangling.
    /// Modifying the vector may cause its buffer to be reallocated,
    /// which would also make any pointers to it invalid.
    ///
    /// The caller must also ensure that the memory the pointer (non-transitively) points to
    /// is never written to (except inside an `UnsafeCell`) using this pointer or any pointer
    /// derived from it. If you need to mutate the contents of the slice, use [`as_mut_ptr`].
    ///
    /// This method guarantees that for the purpose of the aliasing model, this method
    /// does not materialize a reference to the underlying slice, and thus the returned pointer
    /// will remain valid when mixed with other calls to [`as_ptr`], [`as_mut_ptr`],
    /// and [`as_non_null`].
    /// Note that calling other methods that materialize mutable references to the slice,
    /// or mutable references to specific elements you are planning on accessing through this pointer,
    /// as well as writing to those elements, may still invalidate this pointer.
    /// See the second example below for how this guarantee can be used.
    ///
    ///
    /// # Examples
    ///
    /// ```
    /// let x = vec![1, 2, 4];
    /// let x_ptr = x.as_ptr();
    ///
    /// unsafe {
    ///     for i in 0..x.len() {
    ///         assert_eq!(*x_ptr.add(i), 1 << i);
    ///     }
    /// }
    /// ```
    ///
    /// Due to the aliasing guarantee, the following code is legal:
    ///
    /// ```rust
    /// unsafe {
    ///     let mut v = vec![0, 1, 2];
    ///     let ptr1 = v.as_ptr();
    ///     let _ = ptr1.read();
    ///     let ptr2 = v.as_mut_ptr().offset(2);
    ///     ptr2.write(2);
    ///     // Notably, the write to `ptr2` did *not* invalidate `ptr1`
    ///     // because it mutated a different element:
    ///     let _ = ptr1.read();
    /// }
    /// ```
    ///
    /// [`as_mut_ptr`]: Vec::as_mut_ptr
    /// [`as_ptr`]: Vec::as_ptr
    /// [`as_non_null`]: Vec::as_non_null
    /// [didn't allocate]: self#memory-layout
    #[stable(feature = "vec_as_ptr", since = "1.37.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    #[inline]
    #[lint::as_ptr]
    #[lint::never_returns_null_ptr]
    pub const fn as_ptr(&self) -> *const T
    /*@
    req exists::<bool>(?snapshot) &*& if snapshot {
        [?f](*self |-> ?v) &*& ens [f](*self |-> v) &*& result == v.buf.inner.ptr.as_ptr() as *T
    } else {
        pointer_within_limits(&(*self).buf) == true &*&
        [_]raw_vec::RawVec_share_(?k, ?t, &(*self).buf, ?id, ?p, ?cap) &*& [?q]lifetime_token(k) &*&
        ens [q]lifetime_token(k) &*& result == p
    };
    @*/
    //@ ens true;
    /*@
    safety_proof {
        open Vec_share::<T,A>(?k,_t,self);
        close exists(false);
        call();
    }
    @*/
    {
        //@ let child = precreate_ref(&(*self).buf);
        /*@
        if snapshot {
            assert [?f](*self |-> ?before);
            open_points_to(self);
            close_points_to(&(*self).buf,f);
            init_ref_readonly(child,1/2);
        } else {
            assert [_]raw_vec::RawVec_share_(?k, ?t, &(*self).buf, ?id, ?p, ?cap);
            assert [?q]lifetime_token(k);
            raw_vec::init_ref_RawVec_(child);
            open_frac_borrow(k,ref_initialized_(child),q/2);
            open [?held]ref_initialized_::<raw_vec::RawVec<T,A>>(child)();
        }
        @*/
        //@ close exists(snapshot);
        let value = self.buf.ptr();
        /*@
        if snapshot {
            end_ref_readonly(child);
            assert [?f](*self).buf |-> _;
            open_points_to(&(*self).buf);
            close_points_to(self,f);
        } else {
            assert [?held]ref_initialized::<raw_vec::RawVec<T,A>>(child);
            close [held]ref_initialized_::<raw_vec::RawVec<T,A>>(child)();
            close_frac_borrow(held,ref_initialized_(child));
        }
        @*/
        value
    }

    /// Returns a raw mutable pointer to the vector's buffer, or a dangling
    /// raw pointer valid for zero sized reads if the vector [didn't allocate].
    ///
    /// The caller must ensure that the vector outlives the pointer this
    /// function returns, or else it will end up dangling.
    /// Modifying the vector may cause its buffer to be reallocated,
    /// which would also make any pointers to it invalid.
    ///
    /// This method guarantees that for the purpose of the aliasing model, this method
    /// does not materialize a reference to the underlying slice, and thus the returned pointer
    /// will remain valid when mixed with other calls to [`as_ptr`], [`as_mut_ptr`],
    /// and [`as_non_null`].
    /// Note that calling other methods that materialize references to the slice,
    /// or references to specific elements you are planning on accessing through this pointer,
    /// may still invalidate this pointer.
    /// See the second example below for how this guarantee can be used.
    ///
    /// The method also guarantees that, as long as `T` is not zero-sized and the capacity is
    /// nonzero, the pointer may be passed into [`dealloc`] with a layout of
    /// `Layout::array::<T>(capacity)` in order to deallocate the backing memory. If this is done,
    /// be careful not to run the destructor of the `Vec`, as dropping it will result in
    /// double-frees. Wrapping the `Vec` in a [`ManuallyDrop`] is the typical way to achieve this.
    ///
    /// # Examples
    ///
    /// ```
    /// // Allocate vector big enough for 4 elements.
    /// let size = 4;
    /// let mut x: Vec<i32> = Vec::with_capacity(size);
    /// let x_ptr = x.as_mut_ptr();
    ///
    /// // Initialize elements via raw pointer writes, then set length.
    /// unsafe {
    ///     for i in 0..size {
    ///         *x_ptr.add(i) = i as i32;
    ///     }
    ///     x.set_len(size);
    /// }
    /// assert_eq!(&*x, &[0, 1, 2, 3]);
    /// ```
    ///
    /// Due to the aliasing guarantee, the following code is legal:
    ///
    /// ```rust
    /// unsafe {
    ///     let mut v = vec![0];
    ///     let ptr1 = v.as_mut_ptr();
    ///     ptr1.write(1);
    ///     let ptr2 = v.as_mut_ptr();
    ///     ptr2.write(2);
    ///     // Notably, the write to `ptr2` did *not* invalidate `ptr1`:
    ///     ptr1.write(3);
    /// }
    /// ```
    ///
    /// Deallocating a vector using [`Box`] (which uses [`dealloc`] internally):
    ///
    /// ```
    /// use std::mem::{ManuallyDrop, MaybeUninit};
    ///
    /// let mut v = ManuallyDrop::new(vec![0, 1, 2]);
    /// let ptr = v.as_mut_ptr();
    /// let capacity = v.capacity();
    /// let slice_ptr: *mut [MaybeUninit<i32>] =
    ///     std::ptr::slice_from_raw_parts_mut(ptr.cast(), capacity);
    /// drop(unsafe { Box::from_raw(slice_ptr) });
    /// ```
    ///
    /// [`as_mut_ptr`]: Vec::as_mut_ptr
    /// [`as_ptr`]: Vec::as_ptr
    /// [`as_non_null`]: Vec::as_non_null
    /// [`dealloc`]: crate::alloc::GlobalAlloc::dealloc
    /// [`ManuallyDrop`]: core::mem::ManuallyDrop
    /// [didn't allocate]: self#memory-layout
    #[stable(feature = "vec_as_ptr", since = "1.37.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    #[lint::as_ptr]
    #[lint::never_returns_null_ptr]
    #[inline]
    pub const fn as_mut_ptr(&mut self) -> *mut T
    //@ req *self |-> ?v;
    //@ ens *self |-> v &*& result == v.buf.inner.ptr.as_ptr() as *T;
    /*@ safety_proof { call(); } @*/
    {
        // We shadow the slice method of the same name to avoid going through
        // `deref_mut`, which creates an intermediate reference.
        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf);
        //@ let buf = precreate_ref(&(*self).buf);
        //@ init_ref_readonly(buf, 1/2);
        //@ close exists(true);
        let p = self.buf.ptr();
        //@ end_ref_readonly(buf);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        p
    }

    /// Returns a `NonNull` pointer to the vector's buffer, or a dangling
    /// `NonNull` pointer valid for zero sized reads if the vector [didn't allocate].
    ///
    /// The caller must ensure that the vector outlives the pointer this
    /// function returns, or else it will end up dangling.
    /// Modifying the vector may cause its buffer to be reallocated,
    /// which would also make any pointers to it invalid.
    ///
    /// This method guarantees that for the purpose of the aliasing model, this method
    /// does not materialize a reference to the underlying slice, and thus the returned pointer
    /// will remain valid when mixed with other calls to [`as_ptr`], [`as_mut_ptr`],
    /// and [`as_non_null`].
    /// Note that calling other methods that materialize references to the slice,
    /// or references to specific elements you are planning on accessing through this pointer,
    /// may still invalidate this pointer.
    /// See the second example below for how this guarantee can be used.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(vec_as_non_null)]
    ///
    /// // Allocate vector big enough for 4 elements.
    /// let size = 4;
    /// let mut x: Vec<i32> = Vec::with_capacity(size);
    /// let x_ptr = x.as_non_null();
    ///
    /// // Initialize elements via raw pointer writes, then set length.
    /// unsafe {
    ///     for i in 0..size {
    ///         x_ptr.add(i).write(i as i32);
    ///     }
    ///     x.set_len(size);
    /// }
    /// assert_eq!(&*x, &[0, 1, 2, 3]);
    /// ```
    ///
    /// Due to the aliasing guarantee, the following code is legal:
    ///
    /// ```rust
    /// #![feature(vec_as_non_null)]
    ///
    /// unsafe {
    ///     let mut v = vec![0];
    ///     let ptr1 = v.as_non_null();
    ///     ptr1.write(1);
    ///     let ptr2 = v.as_non_null();
    ///     ptr2.write(2);
    ///     // Notably, the write to `ptr2` did *not* invalidate `ptr1`:
    ///     ptr1.write(3);
    /// }
    /// ```
    ///
    /// [`as_mut_ptr`]: Vec::as_mut_ptr
    /// [`as_ptr`]: Vec::as_ptr
    /// [`as_non_null`]: Vec::as_non_null
    /// [didn't allocate]: self#memory-layout
    #[unstable(feature = "vec_as_non_null", issue = "157843")]
    #[rustc_const_unstable(feature = "vec_as_non_null", issue = "157843")]
    #[lint::as_ptr]
    #[inline]
    pub const fn as_non_null(&mut self) -> NonNull<T> {
        self.buf.non_null()
    }

    /// Returns a reference to the underlying allocator.
    #[stable(feature = "allocator_api", since = "1.100.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    #[inline]
    pub const fn allocator(&self) -> &A
    /*@
    req [?q]lifetime_token(?k) &*& exists::<bool>(?snapshot) &*& if snapshot {
        [_]points_to_shared(k, self, ?v) &*&
        ens [q]lifetime_token(k) &*& [_]points_to_shared(k, result, v.buf.inner.alloc) &*& [_]frac_borrow(k, ref_initialized_(result))
    } else {
        pointer_within_limits(&(*self).buf) == true &*&
        [_]raw_vec::RawVec_share_(k, ?t, &(*self).buf, ?id, ?p, ?cap) &*&
        ens [q]lifetime_token(k) &*& [_]std::alloc::Allocator_share(k, t, result, id) &*& [_]frac_borrow(k, ref_initialized_(result))
    };
    @*/
    //@ ens true;
    /*@
    safety_proof {
        open Vec_share::<T,A>(?k,_t,self);
        close exists(false);
        let r = call();
        std::alloc::close_Allocator_share(k,_t,r);
    }
    @*/
    {
        //@ let child = precreate_ref(&(*self).buf);
        /*@
        if snapshot {
            open points_to_shared(k,self,?v);
            open_frac_borrow_strong_(k,mk_points_to(self,v),q);
            open [?f]mk_points_to::<Vec<T,A>>(self,v)();
            open_points_to(self);
            close_points_to(&(*self).buf,f);
            let buf_at = mk_points_to(&(*self).buf,v.buf);
            close [f]mk_points_to::<raw_vec::RawVec<T,A>>(&(*self).buf,v.buf)();
            close scaledp(f,buf_at)();
            {
                pred OtherFields() = [f]struct_Vec_padding(self) &*& [f](*self).len |-> v.len;
                close OtherFields();
                produce_lem_ptr_chunk restore_frac_borrow(OtherFields,scaledp(f,buf_at),f,mk_points_to(self,v))() {
                    open OtherFields();
                    open scaledp(f,buf_at)();
                    open [f]mk_points_to::<raw_vec::RawVec<T,A>>(&(*self).buf,v.buf)();
                    open_points_to(&(*self).buf);
                    close_points_to(self,f);
                    close [f]mk_points_to::<Vec<T,A>>(self,v)();
                } {
                    close_frac_borrow_strong_();
                }
            }
            full_borrow_into_frac(k,scaledp(f,buf_at));
            frac_borrow_implies_scaled(k,f,buf_at);
            close points_to_shared(k,&(*self).buf,v.buf);
            leak points_to_shared(k,&(*self).buf,v.buf);
            init_ref_readonly_points_to_shared(child);
        } else {
            raw_vec::init_ref_RawVec_(child);
        }
        @*/
        //@ open_frac_borrow(k,ref_initialized_(child),q/2);
        //@ open [?f]ref_initialized_::<raw_vec::RawVec<T,A>>(child)();
        //@ close exists(snapshot);
        let r = self.buf.allocator();
        //@ close [f]ref_initialized_::<raw_vec::RawVec<T,A>>(child)();
        //@ close_frac_borrow(f,ref_initialized_(child));
        r
    }

    /// Forces the length of the vector to `new_len`.
    ///
    /// This is a low-level operation that maintains none of the normal
    /// invariants of the type. Normally changing the length of a vector
    /// is done using one of the safe operations instead, such as
    /// [`truncate`], [`resize`], [`extend`], or [`clear`].
    ///
    /// [`truncate`]: Vec::truncate
    /// [`resize`]: Vec::resize
    /// [`extend`]: Extend::extend
    /// [`clear`]: Vec::clear
    ///
    /// # Safety
    ///
    /// - `new_len` must be less than or equal to [`capacity()`].
    /// - The elements at `old_len..new_len` must be initialized.
    ///
    /// [`capacity()`]: Vec::capacity
    ///
    /// # Examples
    ///
    /// See [`spare_capacity_mut()`] for an example with safe
    /// initialization of capacity elements and use of this method.
    ///
    /// `set_len()` can be useful for situations in which the vector
    /// is serving as a buffer for other code, particularly over FFI:
    ///
    /// ```no_run
    /// # #![allow(dead_code)]
    /// # // This is just a minimal skeleton for the doc example;
    /// # // don't use this as a starting point for a real library.
    /// # pub struct StreamWrapper { strm: *mut std::ffi::c_void }
    /// # const Z_OK: i32 = 0;
    /// # unsafe extern "C" {
    /// #     fn deflateGetDictionary(
    /// #         strm: *mut std::ffi::c_void,
    /// #         dictionary: *mut u8,
    /// #         dictLength: *mut usize,
    /// #     ) -> i32;
    /// # }
    /// # impl StreamWrapper {
    /// pub fn get_dictionary(&self) -> Option<Vec<u8>> {
    ///     // Per the FFI method's docs, "32768 bytes is always enough".
    ///     let mut dict = Vec::with_capacity(32_768);
    ///     let mut dict_length = 0;
    ///     // SAFETY: When `deflateGetDictionary` returns `Z_OK`, it holds that:
    ///     // 1. `dict_length` elements were initialized.
    ///     // 2. `dict_length` <= the capacity (32_768)
    ///     // which makes `set_len` safe to call.
    ///     unsafe {
    ///         // Make the FFI call...
    ///         let r = deflateGetDictionary(self.strm, dict.as_mut_ptr(), &mut dict_length);
    ///         if r == Z_OK {
    ///             // ...and update the length to what was initialized.
    ///             dict.set_len(dict_length);
    ///             Some(dict)
    ///         } else {
    ///             None
    ///         }
    ///     }
    /// }
    /// # }
    /// ```
    ///
    /// While the following example is sound, there is a memory leak since
    /// the inner vectors were not freed prior to the `set_len` call:
    ///
    /// ```
    /// let mut vec = vec![vec![1, 0, 0],
    ///                    vec![0, 1, 0],
    ///                    vec![0, 0, 1]];
    /// // SAFETY:
    /// // 1. `old_len..0` is empty so no elements need to be initialized.
    /// // 2. `0 <= capacity` always holds whatever `capacity` is.
    /// unsafe {
    ///     vec.set_len(0);
    /// #   // FIXME(https://github.com/rust-lang/miri/issues/3670):
    /// #   // use -Zmiri-disable-leak-check instead of unleaking in tests meant to leak.
    /// #   vec.set_len(3);
    /// }
    /// ```
    ///
    /// Normally, here, one would use [`clear`] instead to correctly drop
    /// the contents and thus not leak memory.
    ///
    /// [`spare_capacity_mut()`]: Vec::spare_capacity_mut
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    #[requires(new_len <= self.capacity())]
    #[requires(
        new_len <= self.len
            || ub_checks::can_dereference(ptr::slice_from_raw_parts(
                self.as_ptr().wrapping_add(self.len),
                new_len - self.len,
            ))
    )]
    #[cfg_attr(kani, kani::modifies(&raw mut self.len))]
    #[ensures(|_| self.len() == new_len)]
    #[ensures(|_| self.capacity() == old(self.capacity()) && self.as_ptr() == old(self.as_ptr()))]
    pub const unsafe fn set_len(&mut self, new_len: usize)
    /*@
    req *self |-> ?v &*& raw_vec::raw_geometry(v.buf.inner, std::alloc::Layout::new::<T>()) &*&
        std::alloc::Allocator(?t, v.buf.inner.alloc, ?id) &*& v.len <= logical_cap(v) &*& new_len <= logical_cap(v) &*&
        initialized_growth(id.lft, t, v.buf.inner.ptr.as_ptr() as *T, v.len, new_len);
    @*/
    /*@
    ens *self |-> ?w &*& w.buf == v.buf &*& w.len == new_len &*&
        raw_vec::raw_geometry(v.buf.inner, std::alloc::Layout::new::<T>()) &*&
        std::alloc::Allocator(t, v.buf.inner.alloc, id) &*&
        initialized_growth(id.lft, t, v.buf.inner.ptr.as_ptr() as *T, v.len, new_len);
    @*/
    {
        ub_checks::assert_unsafe_precondition!(
            check_library_ub,
            "Vec::set_len requires that new_len <= capacity()",
            (new_len: usize = new_len, capacity: usize = self.capacity()) => new_len <= capacity
        );

        //@ open_points_to(self);
        self.len = new_len;
        //@ close_points_to(self);
    }

    /// Removes an element from the vector and returns it.
    ///
    /// The removed element is replaced by the last element of the vector.
    ///
    /// This does not preserve ordering of the remaining elements, but is *O*(1).
    /// If you need to preserve the element order, use [`remove`] instead.
    ///
    /// [`remove`]: Vec::remove
    ///
    /// # Panics
    ///
    /// Panics if `index` is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = vec!["foo", "bar", "baz", "qux"];
    ///
    /// assert_eq!(v.swap_remove(1), "bar");
    /// assert_eq!(v, ["foo", "qux", "baz"]);
    ///
    /// assert_eq!(v.swap_remove(0), "foo");
    /// assert_eq!(v, ["baz", "qux"]);
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn swap_remove(&mut self, index: usize) -> T {
        #[cold]
        #[cfg_attr(not(panic = "immediate-abort"), inline(never))]
        #[optimize(size)]
        fn assert_failed(index: usize, len: usize) -> ! {
            panic!("swap_remove index (is {index}) should be < len (is {len})");
        }

        let len = self.len();
        if index >= len {
            assert_failed(index, len);
        }
        // ignore-tidy-undocumented-unsafe
        unsafe {
            // We replace self[index] with the last element. Note that if the
            // bounds check above succeeds there must be a last element (which
            // can be self[index] itself).
            let value = ptr::read(self.as_ptr().add(index));
            let base_ptr = self.as_mut_ptr();
            ptr::copy(base_ptr.add(len - 1), base_ptr.add(index), 1);
            self.set_len(len - 1);
            value
        }
    }

    /// Inserts an element at position `index` within the vector, shifting all
    /// elements after it to the right.
    ///
    /// # Panics
    ///
    /// Panics if `index > len`.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec!['a', 'b', 'c'];
    /// vec.insert(1, 'd');
    /// assert_eq!(vec, ['a', 'd', 'b', 'c']);
    /// vec.insert(4, 'e');
    /// assert_eq!(vec, ['a', 'd', 'b', 'c', 'e']);
    /// ```
    ///
    /// # Time complexity
    ///
    /// Takes *O*([`Vec::len`]) time. All items after the insertion index must be
    /// shifted to the right. In the worst case, all elements are shifted when
    /// the insertion index is 0.
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[track_caller]
    pub fn insert(&mut self, index: usize, element: T) {
        let _ = self.insert_mut(index, element);
    }

    /// Inserts an element at position `index` within the vector, shifting all
    /// elements after it to the right, and returning a reference to the new
    /// element.
    ///
    /// # Panics
    ///
    /// Panics if `index > len`.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1, 3, 5, 9];
    /// let x = vec.insert_mut(3, 6);
    /// *x += 1;
    /// assert_eq!(vec, [1, 3, 5, 7, 9]);
    /// ```
    ///
    /// # Time complexity
    ///
    /// Takes *O*([`Vec::len`]) time. All items after the insertion index must be
    /// shifted to the right. In the worst case, all elements are shifted when
    /// the insertion index is 0.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "push_mut", since = "1.95.0")]
    #[track_caller]
    #[must_use = "if you don't need a reference to the value, use `Vec::insert` instead"]
    pub fn insert_mut(&mut self, index: usize, element: T) -> &mut T {
        #[cold]
        #[cfg_attr(not(panic = "immediate-abort"), inline(never))]
        #[track_caller]
        #[optimize(size)]
        fn assert_failed(index: usize, len: usize) -> ! {
            panic!("insertion index (is {index}) should be <= len (is {len})");
        }

        let len = self.len();
        if index > len {
            assert_failed(index, len);
        }

        // space for the new element
        if len == self.buf.capacity() {
            self.buf.grow_one();
        }

        // ignore-tidy-undocumented-unsafe
        unsafe {
            // infallible
            // The spot to put the new value
            let p = self.as_mut_ptr().add(index);
            {
                if index < len {
                    // Shift everything over to make space. (Duplicating the
                    // `index`th element into two consecutive places.)
                    ptr::copy(p, p.add(1), len - index);
                }
                // Write it in, overwriting the first copy of the `index`th
                // element.
                ptr::write(p, element);
            }
            self.set_len(len + 1);
            &mut *p
        }
    }

    /// Removes and returns the element at position `index` within the vector,
    /// shifting all elements after it to the left.
    ///
    /// Note: Because this shifts over the remaining elements, it has a
    /// worst-case performance of *O*(*n*). If you don't need the order of elements
    /// to be preserved, use [`swap_remove`] instead. If you'd like to remove
    /// elements from the beginning of the `Vec`, consider using
    /// [`VecDeque::pop_front`] instead.
    ///
    /// [`swap_remove`]: Vec::swap_remove
    /// [`VecDeque::pop_front`]: crate::collections::VecDeque::pop_front
    ///
    /// # Panics
    ///
    /// Panics if `index` is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = vec!['a', 'b', 'c'];
    /// assert_eq!(v.remove(1), 'b');
    /// assert_eq!(v, ['a', 'c']);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[track_caller]
    #[rustc_confusables("delete", "take")]
    pub fn remove(&mut self, index: usize) -> T {
        #[cold]
        #[cfg_attr(not(panic = "immediate-abort"), inline(never))]
        #[track_caller]
        #[optimize(size)]
        fn assert_failed(index: usize, len: usize) -> ! {
            panic!("removal index (is {index}) should be < len (is {len})");
        }

        match self.try_remove(index) {
            Some(elem) => elem,
            None => assert_failed(index, self.len()),
        }
    }

    /// Remove and return the element at position `index` within the vector,
    /// shifting all elements after it to the left, or [`None`] if it does not
    /// exist.
    ///
    /// Note: Because this shifts over the remaining elements, it has a
    /// worst-case performance of *O*(*n*). If you'd like to remove
    /// elements from the beginning of the `Vec`, consider using
    /// [`VecDeque::pop_front`] instead.
    ///
    /// [`VecDeque::pop_front`]: crate::collections::VecDeque::pop_front
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = vec![1, 2, 3];
    /// assert_eq!(v.try_remove(0), Some(1));
    /// assert_eq!(v.try_remove(2), None);
    /// ```
    #[stable(feature = "vec_try_remove", since = "1.101.0")]
    #[rustc_confusables("delete", "take", "remove")]
    pub fn try_remove(&mut self, index: usize) -> Option<T> {
        let len = self.len();
        if index >= len {
            return None;
        }
        // infallible
        let ret;
        // ignore-tidy-undocumented-unsafe
        unsafe {
            {
                // the place we are taking from.
                let ptr = self.as_mut_ptr().add(index);
                // copy it out, unsafely having a copy of the value on
                // the stack and in the vector at the same time.
                ret = ptr::read(ptr);

                // Shift everything down to fill in that spot.
                ptr::copy(ptr.add(1), ptr, len - index - 1);
            }
            self.set_len(len - 1);
        }
        Some(ret)
    }

    /// Retains only the elements specified by the predicate.
    ///
    /// In other words, remove all elements `e` for which `f(&e)` returns `false`.
    /// This method operates in place, visiting each element exactly once in the
    /// original order, and preserves the order of the retained elements.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1, 2, 3, 4];
    /// vec.retain(|&x| x % 2 == 0);
    /// assert_eq!(vec, [2, 4]);
    /// ```
    ///
    /// Because the elements are visited exactly once in the original order,
    /// external state may be used to decide which elements to keep.
    ///
    /// ```
    /// let mut vec = vec![1, 2, 3, 4, 5];
    /// let keep = [false, true, true, false, true];
    /// let mut iter = keep.iter();
    /// vec.retain(|_| *iter.next().unwrap());
    /// assert_eq!(vec, [2, 3, 5]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn retain<F>(&mut self, mut f: F)
    where
        F: FnMut(&T) -> bool,
    {
        self.retain_mut(|elem| f(elem));
    }

    /// Retains only the elements specified by the predicate, passing a mutable reference to it.
    ///
    /// In other words, remove all elements `e` such that `f(&mut e)` returns `false`.
    /// This method operates in place, visiting each element exactly once in the
    /// original order, and preserves the order of the retained elements.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1, 2, 3, 4];
    /// vec.retain_mut(|x| if *x <= 3 {
    ///     *x += 1;
    ///     true
    /// } else {
    ///     false
    /// });
    /// assert_eq!(vec, [2, 3, 4]);
    /// ```
    #[stable(feature = "vec_retain_mut", since = "1.61.0")]
    pub fn retain_mut<F>(&mut self, mut f: F)
    where
        F: FnMut(&mut T) -> bool,
    /*@ req thread_token(currentThread) &*& *self |-> ?v &*& Vec_own::<T, A>(currentThread, v) &*& <F>.own(currentThread, f); @*/
    /*@ ens thread_token(currentThread) &*& *self |-> ?w &*& Vec_own::<T, A>(currentThread, w) &*& w.buf == v.buf &*& w.len <= v.len; @*/
    /*@ safety_proof { call(); } @*/
    {
        //@ open Vec_own::<T, A>(currentThread, v);
        //@ close Vec_own::<T, A>(currentThread, v);
        //@ let r = precreate_ref(self);
        //@ init_ref_readonly(r, 1/2);
        //@ open_points_to(r);
        let original_len = self.len();
        //@ close_points_to(r, 1/2);
        //@ end_ref_readonly(r);

        if original_len == 0 {
            // Empty case: explicit return allows better optimization, vs letting compiler infer it
            return;
        }

        #[cfg(all(target_arch = "aarch64", target_feature = "sve"))]
        {
            let long_enough = match mem::size_of::<T>() {
                1 => original_len >= sve_retain::MIN_SVE_SIZE_1,
                2 => original_len >= sve_retain::MIN_SVE_SIZE_2,
                4 => original_len >= sve_retain::MIN_SVE_SIZE_4,
                8 => original_len >= sve_retain::MIN_SVE_SIZE_8,
                _ => false,
            };
            if long_enough {
                // SAFETY: size_of::<T>() is 1, 2, 4 or 8, matching
                // the kernel lane widths.
                return unsafe { sve_retain::chunked_retain(self, f) };
            }
        }

        // Vec: [Kept, Kept, Hole, Hole, Hole, Hole, Unchecked, Unchecked]
        //      |            ^- write                ^- read             |
        //      |<-              original_len                          ->|
        // Kept: Elements which predicate returns true on.
        // Hole: Moved or dropped element slot.
        // Unchecked: Unchecked valid elements.
        //
        // This drop guard will be invoked when predicate or `drop` of element panicked.
        // It shifts unchecked elements to cover holes and `set_len` to the correct length.
        // In cases when predicate and `drop` never panick, it will be optimized out.
        struct PanicGuard<'a, T, A: Allocator> {
            v: &'a mut Vec<T, A>,
            read: usize,
            write: usize,
            original_len: usize,
        }

        impl<T, A: Allocator> Drop for PanicGuard<'_, T, A> {
            #[cold]
            fn drop(&mut self) {
                let remaining = self.original_len - self.read;
                // SAFETY: Trailing unchecked items must be valid since we never touch them.
                unsafe {
                    ptr::copy(
                        self.v.as_ptr().add(self.read),
                        self.v.as_mut_ptr().add(self.write),
                        remaining,
                    );
                }
                // SAFETY: After filling holes, all items are in contiguous memory.
                unsafe {
                    self.v.set_len(self.write + remaining);
                }
            }
        }

        let mut read = 0;
        loop {
            /*@
            inv lifetime_token(func_lft) &*& thread_token(currentThread) &*&
                *self |-> v &*& Vec_own::<T, A>(currentThread, v) &*&
                f |-> ?predval &*& <F>.own(currentThread, predval) &*&
                original_len == v.len &*& read < original_len;
            @*/
            // SAFETY: read < original_len
            let cur = unsafe { vec_get_unchecked_mut__VeriFast_wrapper(self, read) };
            //@ open Vec_own::<T, A>(currentThread, v);
            //@ open parts_storage(currentThread, _, ?ptr, _, _);
            //@ assert std::alloc::Allocator(currentThread, v.buf.inner.alloc, ?id);
            //@ assert array_at_lft(id.lft, ptr, v.len, ?values);
            //@ array_at_lft_split(ptr, read);
            //@ foreach_split(values, own::<T>(currentThread), read);
            //@ open array_at_lft(id.lft, cur, v.len - read, _);
            //@ assert points_to_at_lft(id.lft, cur, ?x0);
            //@ open foreach(drop(read, values), own::<T>(currentThread));
            //@ open own::<T>(currentThread)(x0);
            //@ std::alloc::Allocator_inv();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let fraction = lifetime_token_trade(func_lft, 1/2, id.lft);
            //@ open_points_to_at_lft(cur, fraction);
            let keep = {
                let callback = &mut f;
                let elem = &mut *cur;
                unsafe { apply_filter__VeriFast_wrapper(callback, elem) }
            };
            //@ assert *cur |-> ?x1;
            //@ close_points_to_at_lft(cur);
            //@ lifetime_token_trade_back(fraction, id.lft);
            //@ assert array_at_lft(id.lft, (cur as *T)+1, v.len - read - 1, ?tail);
            //@ close own::<T>(currentThread)(x1);
            //@ close foreach(cons(x1, tail), own::<T>(currentThread));
            //@ close array_at_lft(id.lft, cur, v.len - read, cons(x1, tail));
            //@ foreach_append(take(read, values), cons(x1, tail));
            //@ array_at_lft_join(ptr);
            //@ close parts_storage(currentThread, v.buf.inner.alloc, ptr, v.len, logical_cap(v));
            //@ close Vec_own::<T, A>(currentThread, v);
            if unlikely__VeriFast_wrapper(!keep) {
                break;
            }
            read += 1;
            if read == original_len {
                // All elements are kept, return early.
                return;
            }
        }

        // Critical section starts here and at least one element is going to be removed.
        // Advance `g.read` early to avoid double drop if `drop_in_place` panicked.
        let mut g = PanicGuard { v: self, read: read + 1, write: read, original_len };
        // SAFETY: previous `read` is always less than original_len.
        //@ open Vec_own::<T, A>(currentThread, v);
        //@ open parts_storage(currentThread, _, ?data, _, ?capacity);
        //@ assert std::alloc::Allocator(currentThread, v.buf.inner.alloc, ?alloc_id);
        //@ assert array_at_lft(alloc_id.lft, data, original_len, ?all);
        //@ array_at_lft_split(data, read);
        //@ foreach_split(all, own::<T>(currentThread), read);
        //@ open array_at_lft(alloc_id.lft, data + read, original_len - read, _);
        //@ open foreach(drop(read, all), own::<T>(currentThread));
        //@ assert points_to_at_lft(alloc_id.lft, data + read, ?removed);
        //@ open own::<T>(currentThread)(removed);
        //@ std::alloc::Allocator_inv();
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let first_fraction = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        //@ open_points_to_at_lft(data + read, first_fraction);
        unsafe { ptr::drop_in_place(&mut *g.v.as_mut_ptr().add(read)) };
        //@ close_points_to_at_lft_(data + read);
        //@ lifetime_token_trade_back(first_fraction, alloc_id.lft);
        //@ assert points_to_at_lft_(alloc_id.lft, data + read, ?dead_value);
        //@ close array_at_lft_(alloc_id.lft, data + read + 1, 0, []);
        //@ close array_at_lft_(alloc_id.lft, data + read, 1, [dead_value]);

        loop {
            /*@
            inv thread_token(currentThread) &*& lifetime_token(func_lft) &*&
                *self |-> v &*& f |-> ?filter_value &*& <F>.own(currentThread, filter_value) &*&
                g.read |-> ?i &*& g.write |-> ?j &*& g.original_len |-> original_len &*& g.v |-> self &*&
                j < i &*& i <= original_len &*& original_len == v.len &*&
                array_at_lft(alloc_id.lft, data, j, ?kept) &*& foreach(kept, own::<T>(currentThread)) &*&
                array_at_lft_(alloc_id.lft, data + j, i - j, ?holes) &*&
                array_at_lft(alloc_id.lft, data + i, original_len - i, ?unchecked) &*& foreach(unchecked, own::<T>(currentThread));
            @*/
            if !(g.read < g.original_len) {
                break;
            }
            // SAFETY: `read` is always less than original_len.
            let current_slot = unsafe { &mut *g.v.as_mut_ptr().add(g.read) };
            //@ open array_at_lft(alloc_id.lft, data + i, original_len - i, unchecked);
            //@ assert points_to_at_lft(alloc_id.lft, data + i, ?prior);
            //@ open foreach(unchecked, own::<T>(currentThread));
            //@ open own::<T>(currentThread)(prior);
            //@ let client_fraction = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
            //@ open_points_to_at_lft(data + i, client_fraction);
            let keep = {
                let callback = &mut f;
                let elem = &mut *current_slot;
                unsafe { apply_filter__VeriFast_wrapper(callback, elem) }
            };
            //@ assert *(data + i) |-> ?after_call;
            //@ close_points_to_at_lft(data + i);
            //@ lifetime_token_trade_back(client_fraction, alloc_id.lft);
            if !keep {
                //@ let release_fraction = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
                //@ open_points_to_at_lft(data + i, release_fraction);
                // Advance `read` early to avoid double drop if `drop_in_place` panicked.
                g.read += 1;
                // SAFETY: We never touch this element again after dropped.
                unsafe { ptr::drop_in_place(current_slot) };
                //@ close_points_to_at_lft_(data + i);
                //@ lifetime_token_trade_back(release_fraction, alloc_id.lft);
                //@ assert points_to_at_lft_(alloc_id.lft, data + i, ?dropped);
                //@ close array_at_lft_(alloc_id.lft, data + i + 1, 0, []);
                //@ close array_at_lft_(alloc_id.lft, data + i, 1, [dropped]);
                //@ join_spare_segments(alloc_id.lft, data + j, i - j, 1, holes, [dropped]);
            } else {
                // SAFETY: `read` > `write`, so the slots don't overlap.
                // We use copy for move, and never touch the source element again.
                unsafe {
                    let hole = g.v.as_mut_ptr().add(g.write);
                    //@ assert current_slot as *T == data + i;
                    //@ assert hole == data + j;
                    //@ open array_at_lft_(alloc_id.lft, data + j, i - j, holes);
                    //@ assert points_to_at_lft_(alloc_id.lft, data + j, ?hole_bits);
                    //@ let move_fraction = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
                    //@ open_points_to_at_lft(data + i, move_fraction/2);
                    //@ open_points_to_at_lft_(data + j, move_fraction/2);
                    //@ close array(data + i + 1, 0, []);
                    //@ close array(data + i, 1, [after_call]);
                    //@ close array_(data + j + 1, 0, []);
                    //@ close array_(data + j, 1, [hole_bits]);
                    ptr::copy_nonoverlapping(current_slot, hole, 1);
                    //@ open array(data + j, 1, [after_call]);
                    //@ open array(data + j + 1, 0, []);
                    //@ open array(data + i, 1, [after_call]);
                    //@ open array(data + i + 1, 0, []);
                    //@ close_points_to_at_lft(data + j);
                    //@ close_points_to_at_lft_(data + i);
                    //@ merge_fractions lifetime_token(alloc_id.lft);
                    //@ lifetime_token_trade_back(move_fraction, alloc_id.lft);
                    //@ close array_at_lft(alloc_id.lft, data + j + 1, 0, []);
                    //@ close array_at_lft(alloc_id.lft, data + j, 1, [after_call]);
                    //@ close array_at_lft_(alloc_id.lft, data + i + 1, 0, []);
                    //@ close array_at_lft_(alloc_id.lft, data + i, 1, [some(after_call)]);
                    //@ join_initialized_segments(alloc_id.lft, data, j, 1, kept, [after_call]);
                    //@ close own::<T>(currentThread)(after_call);
                    //@ close foreach::<T>([], own(currentThread));
                    //@ close foreach([after_call], own::<T>(currentThread));
                    //@ foreach_append(kept, [after_call]);
                    //@ join_spare_segments(alloc_id.lft, data + j + 1, i - j - 1, 1, tail(holes), [some(after_call)]);
                }
                g.write += 1;
                g.read += 1;
            }
        }

        // We are leaving the critical section and no panic happened,
        // Commit the length change and forget the guard.
        // SAFETY: `write` is always less than or equal to original_len.
        //@ assert g.write |-> ?final_len;
        //@ open array_at_lft(alloc_id.lft, data + v.len, 0, _);
        //@ open foreach::<T>([], own(currentThread));
        //@ close initialized_growth(alloc_id.lft, currentThread, data, v.len, final_len);
        unsafe { g.v.set_len(g.write) };
        //@ open initialized_growth(alloc_id.lft, currentThread, data, v.len, final_len);
        //@ assert *self |-> ?w;
        //@ array_at_lft__to_u8s_at_lft_(data + final_len, v.len - final_len);
        /*@
        if std::mem::size_of::<T>() == 0 {
            open array_at_lft_::<u8>(alloc_id.lft, (data + final_len) as *u8, 0, _);
        } else {
            array_at_lft__join((data + final_len) as *u8);
        }
        @*/
        //@ close parts_storage(currentThread, w.buf.inner.alloc, data, w.len, capacity);
        //@ close Vec_own::<T, A>(currentThread, w);
        unsafe { forget_guard__VeriFast_wrapper(g) };
    }

    /// Retains only the elements specified by the predicate, passing a mutable reference to it.
    ///
    /// In other words, remove all elements `e` such that `f(&mut e)` returns `false`.
    /// This method does not maintain the relative order of the retained elements. If order matters,
    /// consider using [`Vec::retain_mut`] instead. However, if no items are removed, then all items
    /// are left in their original positions.
    ///
    /// Generally, this method is faster than [`Vec::retain_mut`] due to its weak ordering guarantees.
    ///
    /// [`Vec::retain_mut`]: crate::vec::Vec::retain_mut
    ///
    /// Time complexity: *O*(*n*)
    ///
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(retain_unstable)]
    /// let mut vec = vec![4, 3, 2, 1];
    /// vec.retain_unstable(|x| if *x <= 3 {
    ///     *x += 1;
    ///     true
    /// } else {
    ///     false
    /// });
    ///
    /// vec.sort(); // it might be in any order, so normalize before asserting
    /// assert_eq!(vec, [2, 3, 4]);
    /// ```
    #[unstable(feature = "retain_unstable", issue = "164152")]
    pub fn retain_unstable<F>(&mut self, mut f: F)
    where
        F: FnMut(&mut T) -> bool,
    {
        // Currently this does the following:
        // 1) Search backward until you find an element you want to remove
        // 2) Swap this element with an element that was kept in the back
        //    (or if there are no remaining elements, simply truncate the vec)
        // 3) Repeat from 1) until there's no element to iterate through

        let original_len = self.len();

        if original_len == 0 {
            // Empty case: explicit return allows better optimization, vs letting compiler infer it
            return;
        }

        let mut read_back = original_len;
        let mut hole = loop {
            if read_back == 0 {
                // All elements are kept
                return;
            }
            // SAFETY: read_back - 1 < original_len
            let cur = unsafe { &mut *self.as_mut_ptr().add(read_back - 1) };
            if hint::unlikely(!f(cur)) {
                break cur;
            }
            read_back -= 1;
        };

        if read_back < self.len {
            let swap = self.pop().unwrap();
            *hole = swap;
        } else {
            self.truncate(self.len - 1);
        }
        read_back -= 1;

        while read_back > 0 {
            // SAFETY: read_back - 1 is always less than current length of
            // the vector and the loop condition, read_back > 0, prevents
            // read_back from underflowing
            hole = unsafe { &mut *self.as_mut_ptr().add(read_back - 1) };
            if !f(hole) {
                if read_back < self.len {
                    let swap = self.pop().unwrap();
                    *hole = swap;
                } else {
                    self.truncate(self.len - 1);
                }
            }
            read_back -= 1;
        }
    }

    /// Removes all but the first of consecutive elements in the vector that resolve to the same
    /// key.
    ///
    /// If the vector is sorted, this removes all duplicates.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![10, 20, 21, 30, 20];
    ///
    /// vec.dedup_by_key(|i| *i / 10);
    ///
    /// assert_eq!(vec, [10, 20, 30, 20]);
    /// ```
    #[stable(feature = "dedup_by", since = "1.16.0")]
    #[inline]
    pub fn dedup_by_key<F, K>(&mut self, mut key: F)
    where
        F: FnMut(&mut T) -> K,
        K: PartialEq,
    {
        self.dedup_by(|a, b| key(a) == key(b))
    }

    /// Removes all but the first of consecutive elements in the vector that are
    /// "equal" according to the given predicate function.
    ///
    /// The predicate `same_bucket(x, p)` is passed references to two elements.
    /// If it returns `true`, the element `x` is removed from the vector.
    ///
    /// The element `p` occurs *before* `x` in the vector (`[.., p, .., x, ..]`),
    /// so `same_bucket(x, p)` is receiving them in reversed order (unlike [`windows`]).
    ///
    /// If the vector is sorted, this removes all duplicates. For more complicated predicates
    /// however, the order (ascending vs. descending) can matter.
    ///
    /// [`windows`]: slice::windows
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec!["foo", "bar", "Bar", "baz", "bar"];
    /// vec.dedup_by(|x, p| x.eq_ignore_ascii_case(p));
    /// assert_eq!(vec, ["foo", "bar", "baz", "bar"]);
    /// ```
    ///
    /// Both references passed to `same_bucket` are mutable.
    /// This allows merging elements by mutating `p` and returning `true`:
    ///
    /// ```
    /// let mut ranges = vec![1..2, 2..4, 2..5, 8..9];
    ///
    /// // Sort ranges by start, and if equal, by end (lexicographically)
    /// // Sorting in reverse instead (`x.start.cmp(&p.start)...`) would later fail
    /// ranges.sort_unstable_by(|p, x| p.start.cmp(&x.start).then(p.end.cmp(&x.end)));
    ///
    /// // Merge touching (`1..2` and `2..4`) and then overlapping (`1..4` and `2..5`) ranges
    /// ranges.dedup_by(|x, p| {
    ///     if p.end >= x.start {
    ///         p.end = p.end.max(x.end);
    ///         true
    ///     } else {
    ///         false
    ///     }
    /// });
    ///
    /// assert_eq!(ranges, [1..5, 8..9]);
    /// ```
    #[stable(feature = "dedup_by", since = "1.16.0")]
    pub fn dedup_by<F>(&mut self, mut same_bucket: F)
    where
        F: FnMut(&mut T, &mut T) -> bool,
    /*@ req thread_token(currentThread) &*& *self |-> ?v &*& Vec_own::<T, A>(currentThread, v) &*& <F>.own(currentThread, same_bucket); @*/
    /*@ ens thread_token(currentThread) &*& *self |-> ?w &*& Vec_own::<T, A>(currentThread, w) &*&
            w.buf == v.buf &*& w.len <= v.len &*& (v.len == 0 || 1 <= w.len); @*/
    /*@ safety_proof { call(); } @*/
    {
        //@ open Vec_own::<T, A>(currentThread, v);
        //@ close Vec_own::<T, A>(currentThread, v);
        //@ let snapshot = precreate_ref(self);
        //@ init_ref_readonly(snapshot, 1/2);
        //@ open_points_to(snapshot);
        let len = self.len();
        //@ close_points_to(snapshot, 1/2);
        //@ end_ref_readonly(snapshot);
        if len <= 1 {
            return;
        }

        // Check if we ever want to remove anything.
        // This allows to use copy_non_overlapping in next cycle.
        // And avoids any memory writes if we don't need to remove anything.
        let mut first_duplicate_idx: usize = 1;
        let start = self.as_mut_ptr();
        loop {
            /*@
            inv thread_token(currentThread) &*& lifetime_token(func_lft) &*& *self |-> v &*& Vec_own::<T, A>(currentThread, v) &*&
                same_bucket |-> ?bucket_value &*& <F>.own(currentThread, bucket_value) &*&
                1 <= first_duplicate_idx &*& first_duplicate_idx <= len &*& len == v.len &*&
                start == v.buf.inner.ptr.as_ptr() as *T;
            @*/
            if !(first_duplicate_idx != len) {
                break;
            }
            let found_duplicate = {
                // SAFETY: first_duplicate always in range [1..len).
                // Note that we start iteration from 1 so we never overflow.
                //@ open Vec_own::<T, A>(currentThread, v);
                //@ open parts_storage(currentThread, _, ?p, _, ?cap);
                //@ assert std::alloc::Allocator(currentThread, v.buf.inner.alloc, ?id);
                //@ assert array_at_lft(id.lft, p, len, ?values);
                //@ let before = first_duplicate_idx - 1;
                //@ split_owned_segment(id.lft, currentThread, p, len, before, values);
                let prev = unsafe { start.add(first_duplicate_idx.wrapping_sub(1)) };
                //@ open_owned_head(id.lft, currentThread, prev, len - before, drop(before, values));
                //@ std::alloc::Allocator_inv();
                //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
                //@ let fraction = lifetime_token_trade(func_lft, 1/2, id.lft);
                //@ open_points_to_at_lft(prev, fraction/2);
                // ignore-tidy-undocumented-unsafe
                let current = unsafe { start.add(first_duplicate_idx) };
                // We explicitly say in docs that references are reversed.
                // ignore-tidy-undocumented-unsafe
                //@ open_owned_head(id.lft, currentThread, current, len - first_duplicate_idx, tail(drop(before, values)));
                //@ open_points_to_at_lft(current, fraction/2);
                let answer = unsafe {
                    let callback = &mut same_bucket;
                    // Expose the two reborrows that rustc inserts for the FnMut call.
                    let left = &mut *(&mut *current);
                    let right = &mut *(&mut *prev);
                    same_bucket__VeriFast_wrapper(callback, left, right)
                };
                //@ open callback_cell(currentThread, current, ?new2);
                //@ close_points_to_at_lft(current);
                //@ assert array_at_lft(id.lft, current + 1, len - first_duplicate_idx - 1, ?suffix);
                //@ close own::<T>(currentThread)(new2);
                //@ close foreach(cons(new2, suffix), own::<T>(currentThread));
                //@ close array_at_lft(id.lft, current, len - first_duplicate_idx, cons(new2, suffix));
                //@ open callback_cell(currentThread, prev, ?new1);
                //@ close_points_to_at_lft(prev);
                //@ merge_fractions lifetime_token(id.lft);
                //@ lifetime_token_trade_back(fraction, id.lft);
                //@ close own::<T>(currentThread)(new1);
                //@ close foreach(cons(new1, cons(new2, suffix)), own::<T>(currentThread));
                //@ close array_at_lft(id.lft, prev, len - before, cons(new1, cons(new2, suffix)));
                //@ join_initialized_segments(id.lft, p, before, len - before, take(before, values), cons(new1, cons(new2, suffix)));
                //@ foreach_append(take(before, values), cons(new1, cons(new2, suffix)));
                //@ close parts_storage(currentThread, v.buf.inner.alloc, p, len, cap);
                //@ close Vec_own::<T, A>(currentThread, v);
                answer
            };
            if found_duplicate {
                break;
            }
            first_duplicate_idx += 1;
        }
        // Don't need to remove anything.
        // We cannot get bigger than len.
        if first_duplicate_idx == len {
            return;
        }
        // SAFETY: first_duplicate_idx always in range [1..len)
        unsafe {
            self.dedup_tail(same_bucket, first_duplicate_idx);
        }
    }

    /// Continues deduplication after the first duplicate is found.
    ///
    /// The function treats `self[first_duplicate]` as the first duplicated
    /// element and drops it.
    ///
    /// # Safety
    ///
    /// `1 <= first_duplicate < self.len()`
    unsafe fn dedup_tail<F>(&mut self, mut same_bucket: F, first_duplicate: usize)
    where
        F: FnMut(&mut T, &mut T) -> bool,
    /*@ req thread_token(currentThread) &*& *self |-> ?v &*& Vec_own::<T, A>(currentThread, v) &*&
            <F>.own(currentThread, same_bucket) &*& 1 <= first_duplicate &*& first_duplicate < v.len; @*/
    /*@ ens thread_token(currentThread) &*& *self |-> ?w &*& Vec_own::<T, A>(currentThread, w) &*&
            w.buf == v.buf &*& 1 <= w.len &*& w.len <= v.len; @*/
    {
        /* INVARIANT: vec.len() > read > write > write-1 >= 0 */
        struct FillGapOnDrop<'a, T, A: core::alloc::Allocator> {
            /* Offset of the element we want to check if it is duplicate */
            read: usize,

            /* Offset of the place where we want to place the non-duplicate
             * when we find it. */
            write: usize,

            /* The Vec that would need correction if `same_bucket` panicked */
            vec: &'a mut Vec<T, A>,
        }

        impl<'a, T, A: core::alloc::Allocator> Drop for FillGapOnDrop<'a, T, A> {
            fn drop(&mut self) {
                /* This code gets executed when `same_bucket` panics */

                // SAFETY: invariant guarantees that `read - write`
                // and `len - read` never overflow and that the copy is always
                // in-bounds.
                unsafe {
                    let ptr = self.vec.as_mut_ptr();
                    let len = self.vec.len();

                    /* How many items were left when `same_bucket` panicked.
                     * Basically vec[read..].len() */
                    let items_left = len.wrapping_sub(self.read);

                    /* Pointer to first item in vec[write..write+items_left] slice */
                    let dropped_ptr = ptr.add(self.write);
                    /* Pointer to first item in vec[read..] slice */
                    let valid_ptr = ptr.add(self.read);

                    /* Copy `vec[read..]` to `vec[write..write+items_left]`.
                     * The slices can overlap, so `copy_nonoverlapping` cannot be used */
                    ptr::copy(valid_ptr, dropped_ptr, items_left);

                    /* How many items have been already dropped
                     * Basically vec[read..write].len() */
                    let dropped = self.read.wrapping_sub(self.write);

                    self.vec.set_len(len - dropped);
                }
            }
        }

        let start = self.as_mut_ptr();
        //@ open Vec_own::<T, A>(currentThread, v);
        //@ close Vec_own::<T, A>(currentThread, v);
        //@ let snapshot = precreate_ref(self);
        //@ init_ref_readonly(snapshot, 1/2);
        //@ open_points_to(snapshot);
        let len = self.len();
        //@ close_points_to(snapshot, 1/2);
        //@ end_ref_readonly(snapshot);

        /* Drop items while going through Vec, it should be more efficient than
         * doing slice partition_dedup + truncate */

        // Construct gap first and then drop item to avoid memory corruption if `T::drop` panics.
        let mut gap =
            FillGapOnDrop { read: first_duplicate + 1, write: first_duplicate, vec: self };

        // SAFETY: By this function's safety contract, `first_duplicate < self.len()`.
        // If drop panics, `gap` would remove this item without drop.
        //@ open Vec_own::<T, A>(currentThread, v);
        //@ open parts_storage(currentThread, _, ?data, _, ?capacity);
        //@ assert std::alloc::Allocator(currentThread, v.buf.inner.alloc, ?alloc_id);
        //@ assert array_at_lft(alloc_id.lft, data, len, ?all);
        //@ array_at_lft_split(data, first_duplicate);
        //@ foreach_split(all, own::<T>(currentThread), first_duplicate);
        //@ open array_at_lft(alloc_id.lft, data + first_duplicate, len - first_duplicate, _);
        //@ open foreach(drop(first_duplicate, all), own::<T>(currentThread));
        //@ assert points_to_at_lft(alloc_id.lft, data + first_duplicate, ?removed);
        //@ open own::<T>(currentThread)(removed);
        //@ std::alloc::Allocator_inv();
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let first_fraction = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        //@ open_points_to_at_lft(data + first_duplicate, first_fraction);
        unsafe {
            ptr::drop_in_place(start.add(first_duplicate));
        }
        //@ close_points_to_at_lft_(data + first_duplicate);
        //@ lifetime_token_trade_back(first_fraction, alloc_id.lft);
        //@ assert points_to_at_lft_(alloc_id.lft, data + first_duplicate, ?dead_value);
        //@ close array_at_lft_(alloc_id.lft, data + first_duplicate + 1, 0, []);
        //@ close array_at_lft_(alloc_id.lft, data + first_duplicate, 1, [dead_value]);

        // SAFETY: Because of the invariant, read_ptr, prev_ptr and write_ptr
        // are always in-bounds and read_ptr never aliases prev_ptr
        unsafe {
            loop {
                /*@
                inv thread_token(currentThread) &*& lifetime_token(func_lft) &*&
                    *self |-> v &*& same_bucket |-> ?bucket_value &*& <F>.own(currentThread, bucket_value) &*&
                    gap.read |-> ?i &*& gap.write |-> ?j &*& gap.vec |-> self &*&
                    1 <= j &*& j < i &*& i <= len &*& len == v.len &*&
                    array_at_lft(alloc_id.lft, data, j, ?kept) &*& foreach(kept, own::<T>(currentThread)) &*&
                    array_at_lft_(alloc_id.lft, data + j, i - j, ?holes) &*&
                    array_at_lft(alloc_id.lft, data + i, len - i, ?unchecked) &*& foreach(unchecked, own::<T>(currentThread));
                @*/
                if !(gap.read < len) {
                    break;
                }
                //@ let last = j - 1;
                //@ split_owned_segment(alloc_id.lft, currentThread, data, j, last, kept);
                let read_ptr = start.add(gap.read);
                let prev_ptr = start.add(gap.write.wrapping_sub(1));

                //@ open_owned_head(alloc_id.lft, currentThread, prev_ptr, 1, drop(last, kept));
                //@ let fraction = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
                //@ open_points_to_at_lft(prev_ptr, fraction/2);
                //@ open_owned_head(alloc_id.lft, currentThread, read_ptr, len - i, unchecked);
                //@ open_points_to_at_lft(read_ptr, fraction/2);
                // We explicitly say in docs that references are reversed.
                let callback = &mut same_bucket;
                let left = &mut *(&mut *read_ptr);
                let right = &mut *(&mut *prev_ptr);
                let found_duplicate = same_bucket__VeriFast_wrapper(callback, left, right);
                //@ open callback_cell(currentThread, prev_ptr, ?updated_previous);
                //@ close_points_to_at_lft(prev_ptr);
                //@ open array_at_lft(alloc_id.lft, prev_ptr + 1, 0, tail(drop(last, kept)));
                //@ close array_at_lft(alloc_id.lft, prev_ptr + 1, 0, []);
                //@ close array_at_lft(alloc_id.lft, prev_ptr, 1, [updated_previous]);
                //@ close own::<T>(currentThread)(updated_previous);
                //@ close foreach([updated_previous], own::<T>(currentThread));
                //@ join_initialized_segments(alloc_id.lft, data, last, 1, take(last, kept), [updated_previous]);
                //@ foreach_append(take(last, kept), [updated_previous]);
                //@ let new_kept = append(take(last, kept), [updated_previous]);
                //@ open callback_cell(currentThread, read_ptr, ?after_call);
                //@ close_points_to_at_lft(read_ptr);
                //@ merge_fractions lifetime_token(alloc_id.lft);
                //@ lifetime_token_trade_back(fraction, alloc_id.lft);
                if found_duplicate {
                    //@ let release_fraction = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
                    //@ open_points_to_at_lft(data + i, release_fraction);
                    // Increase `gap.read` now since the drop may panic.
                    gap.read += 1;
                    /* We have found duplicate, drop it in-place */
                    ptr::drop_in_place(read_ptr);
                    //@ close_points_to_at_lft_(data + i);
                    //@ lifetime_token_trade_back(release_fraction, alloc_id.lft);
                    //@ assert points_to_at_lft_(alloc_id.lft, data + i, ?dropped);
                    //@ close array_at_lft_(alloc_id.lft, data + i + 1, 0, []);
                    //@ close array_at_lft_(alloc_id.lft, data + i, 1, [dropped]);
                    //@ join_spare_segments(alloc_id.lft, data + j, i - j, 1, holes, [dropped]);
                } else {
                    let write_ptr = start.add(gap.write);
                    //@ assert read_ptr as *T == data + i;
                    //@ assert write_ptr == data + j;
                    //@ open array_at_lft_(alloc_id.lft, data + j, i - j, holes);
                    //@ assert points_to_at_lft_(alloc_id.lft, data + j, ?hole_bits);
                    //@ let move_fraction = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
                    //@ open_points_to_at_lft(data + i, move_fraction/2);
                    //@ open_points_to_at_lft_(data + j, move_fraction/2);
                    //@ close array(data + i + 1, 0, []);
                    //@ close array(data + i, 1, [after_call]);
                    //@ close array_(data + j + 1, 0, []);
                    //@ close array_(data + j, 1, [hole_bits]);
                    /* read_ptr cannot be equal to write_ptr because at this point
                     * we guaranteed to skip at least one element (before loop starts).
                     */
                    ptr::copy_nonoverlapping(read_ptr, write_ptr, 1);
                    //@ open array(data + j, 1, [after_call]);
                    //@ open array(data + j + 1, 0, []);
                    //@ open array(data + i, 1, [after_call]);
                    //@ open array(data + i + 1, 0, []);
                    //@ close_points_to_at_lft(data + j);
                    //@ close_points_to_at_lft_(data + i);
                    //@ merge_fractions lifetime_token(alloc_id.lft);
                    //@ lifetime_token_trade_back(move_fraction, alloc_id.lft);
                    //@ close array_at_lft(alloc_id.lft, data + j + 1, 0, []);
                    //@ close array_at_lft(alloc_id.lft, data + j, 1, [after_call]);
                    //@ close array_at_lft_(alloc_id.lft, data + i + 1, 0, []);
                    //@ close array_at_lft_(alloc_id.lft, data + i, 1, [some(after_call)]);
                    //@ join_initialized_segments(alloc_id.lft, data, j, 1, new_kept, [after_call]);
                    //@ close own::<T>(currentThread)(after_call);
                    //@ close foreach::<T>([], own(currentThread));
                    //@ close foreach([after_call], own::<T>(currentThread));
                    //@ foreach_append(new_kept, [after_call]);
                    //@ join_spare_segments(alloc_id.lft, data + j + 1, i - j - 1, 1, tail(holes), [some(after_call)]);
                    /* We have filled that place, so go further */
                    gap.write += 1;
                    gap.read += 1;
                }
            }

            /* Technically we could let `gap` clean up with its Drop, but
             * when `same_bucket` is guaranteed to not panic, this bloats a little
             * the codegen, so we just do it manually */
            //@ assert gap.write |-> ?final_len;
            //@ open array_at_lft(alloc_id.lft, data + v.len, 0, _);
            //@ open foreach::<T>([], own(currentThread));
            //@ close initialized_growth(alloc_id.lft, currentThread, data, v.len, final_len);
            gap.vec.set_len(gap.write);
            //@ open initialized_growth(alloc_id.lft, currentThread, data, v.len, final_len);
            //@ assert *self |-> ?w;
            //@ array_at_lft__to_u8s_at_lft_(data + final_len, v.len - final_len);
            /*@
            if std::mem::size_of::<T>() == 0 {
                open array_at_lft_::<u8>(alloc_id.lft, (data + final_len) as *u8, 0, _);
            } else {
                array_at_lft__join((data + final_len) as *u8);
            }
            @*/
            //@ close parts_storage(currentThread, w.buf.inner.alloc, data, w.len, capacity);
            //@ close Vec_own::<T, A>(currentThread, w);
            forget_guard__VeriFast_wrapper(gap);
        }
    }

    /// Appends an element and returns a reference to it if there is sufficient spare capacity,
    /// otherwise an error is returned with the element.
    ///
    /// Unlike [`push`] this method will not reallocate when there's insufficient capacity.
    /// The caller should use [`reserve`] or [`try_reserve`] to ensure that there is enough capacity.
    ///
    /// [`push`]: Vec::push
    /// [`reserve`]: Vec::reserve
    /// [`try_reserve`]: Vec::try_reserve
    ///
    /// # Examples
    ///
    /// A manual, panic-free alternative to [`FromIterator`]:
    ///
    /// ```
    /// #![feature(vec_push_within_capacity)]
    ///
    /// use std::collections::TryReserveError;
    /// fn from_iter_fallible<T>(iter: impl Iterator<Item=T>) -> Result<Vec<T>, TryReserveError> {
    ///     let mut vec = Vec::new();
    ///     for value in iter {
    ///         if let Err(value) = vec.push_within_capacity(value) {
    ///             vec.try_reserve(1)?;
    ///             // this cannot fail, the previous line either returned or added at least 1 free slot
    ///             let _ = vec.push_within_capacity(value);
    ///         }
    ///     }
    ///     Ok(vec)
    /// }
    /// assert_eq!(from_iter_fallible(0..100), Ok(Vec::from_iter(0..100)));
    /// ```
    ///
    /// # Time complexity
    ///
    /// Takes *O*(1) time.
    #[inline]
    #[unstable(feature = "vec_push_within_capacity", issue = "100486")]
    pub fn push_within_capacity(&mut self, value: T) -> Result<&mut T, T> {
        if self.len == self.buf.capacity() {
            return Err(value);
        }

        // ignore-tidy-undocumented-unsafe
        let end = unsafe { self.as_mut_ptr().add(self.len) };
        // ignore-tidy-undocumented-unsafe
        unsafe { ptr::write(end, value) };
        self.len += 1;

        // SAFETY: We just wrote a value to the pointer that will live the lifetime of the reference.
        Ok(unsafe { &mut *end })
    }

    /// Removes the last element from a vector and returns it, or [`None`] if it
    /// is empty.
    ///
    /// If you'd like to pop the first element, consider using
    /// [`VecDeque::pop_front`] instead.
    ///
    /// [`VecDeque::pop_front`]: crate::collections::VecDeque::pop_front
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1, 2, 3];
    /// assert_eq!(vec.pop(), Some(3));
    /// assert_eq!(vec, [1, 2]);
    /// ```
    ///
    /// # Time complexity
    ///
    /// Takes *O*(1) time.
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_diagnostic_item = "vec_pop"]
    pub fn pop(&mut self) -> Option<T>
    //@ req thread_token(currentThread) &*& *self |-> ?v &*& Vec_own::<T, A>(currentThread, v);
    /*@
    ens thread_token(currentThread) &*& *self |-> ?w &*& Vec_own::<T, A>(currentThread, w) &*& w.buf == v.buf &*&
        match result {
            Option::None => v.len == 0 &*& w.len == 0,
            Option::Some(x) => w.len + 1 == v.len &*& <T>.own(currentThread, x)
        };
    @*/
    /*@ safety_proof { let r = call(); close <std::option::Option<T>>.own(_t, r); } @*/
    {
        //@ open_points_to(self);
        if self.len == 0 {
            //@ close_points_to(self);
            None
        } else {
            //@ open Vec_own::<T, A>(currentThread, v);
            //@ open parts_storage(currentThread, _, ?ptr, _, _);
            //@ assert std::alloc::Allocator(currentThread, v.buf.inner.alloc, ?id);
            //@ assert array_at_lft(id.lft, ptr, v.len, ?values);
            //@ let n = v.len - 1;
            //@ array_at_lft_split(ptr, n);
            //@ foreach_split(values, own::<T>(currentThread), n);
            //@ open array_at_lft(id.lft, ptr + n, 1, _);
            //@ assert points_to_at_lft(id.lft, ptr + n, ?last);
            //@ open array_at_lft(id.lft, ptr + n + 1, 0, _);
            //@ open foreach(drop(n, values), own::<T>(currentThread));
            //@ open own::<T>(currentThread)(last);
            //@ open foreach::<T>([], own(currentThread));
            self.len -= 1;
            let index = self.len;
            //@ close_points_to(self);
            //@ assert *self |-> ?w;
            unsafe {
                //@ let capacity_ref = precreate_ref(self);
                //@ init_ref_readonly(capacity_ref, 1/2);
                //@ close exists(true);
                let cap = self.capacity();
                //@ end_ref_readonly(capacity_ref);
                core::hint::assert_unchecked(index < cap);
                //@ let ptr_ref = precreate_ref(self);
                //@ init_ref_readonly(ptr_ref, 1/2);
                //@ close exists(true);
                let p = self.as_ptr();
                //@ end_ref_readonly(ptr_ref);
                //@ let len_ref = precreate_ref(self);
                //@ init_ref_readonly(len_ref, 1/2);
                //@ open_points_to(len_ref);
                let index = self.len();
                //@ assert [?held]struct_Vec_padding(len_ref);
                //@ close_points_to(len_ref, held);
                //@ end_ref_readonly(len_ref);
                //@ std::alloc::Allocator_inv();
                //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
                //@ let q = lifetime_token_trade(func_lft, 1/2, id.lft);
                //@ open_points_to_at_lft(ptr + n, q);
                let value = ptr::read(p.add(index));
                //@ close_points_to_at_lft_(ptr + n);
                //@ lifetime_token_trade_back(q, id.lft);
                //@ close array_at_lft_(id.lft, ptr + n + 1, 0, []);
                //@ close array_at_lft_(id.lft, ptr + n, 1, [some(value)]);
                //@ array_at_lft__to_u8s_at_lft_(ptr + n, 1);
                /*@
                if std::mem::size_of::<T>() == 0 {
                    open array_at_lft_::<u8>(id.lft, (ptr + n) as *u8, 0, _);
                } else {
                    array_at_lft__join((ptr + n) as *u8);
                }
                @*/
                //@ close parts_storage(currentThread, w.buf.inner.alloc, ptr, n, logical_cap(w));
                //@ close Vec_own::<T, A>(currentThread, w);
                Some(value)
            }
        }
    }

    /// Removes and returns the last element from a vector if the predicate
    /// returns `true`, or [`None`] if the predicate returns false or the vector
    /// is empty (the predicate will not be called in that case).
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1, 2, 3, 4];
    /// let pred = |x: &mut i32| *x % 2 == 0;
    ///
    /// assert_eq!(vec.pop_if(pred), Some(4));
    /// assert_eq!(vec, [1, 2, 3]);
    /// assert_eq!(vec.pop_if(pred), None);
    /// ```
    #[stable(feature = "vec_pop_if", since = "1.86.0")]
    pub fn pop_if(&mut self, predicate: impl FnOnce(&mut T) -> bool) -> Option<T> {
        let last = self.last_mut()?;
        if predicate(last) { self.pop() } else { None }
    }

    /// Returns a mutable reference to the last item in the vector, or
    /// `None` if it is empty.
    ///
    /// # Examples
    ///
    /// Basic usage:
    ///
    /// ```
    /// #![feature(vec_peek_mut)]
    /// let mut vec = Vec::new();
    /// assert!(vec.peek_mut().is_none());
    ///
    /// vec.push(1);
    /// vec.push(5);
    /// vec.push(2);
    /// assert_eq!(vec.last(), Some(&2));
    /// if let Some(mut val) = vec.peek_mut() {
    ///     *val = 0;
    /// }
    /// assert_eq!(vec.last(), Some(&0));
    /// ```
    #[inline]
    #[unstable(feature = "vec_peek_mut", issue = "122742")]
    pub fn peek_mut(&mut self) -> Option<PeekMut<'_, T, A>>
    where
        A: AllocatorNightly,
    {
        PeekMut::new(self)
    }

    /// Moves all the elements of `other` into `self`, leaving `other` empty.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1, 2, 3];
    /// let mut vec2 = vec![4, 5, 6];
    /// vec.append(&mut vec2);
    /// assert_eq!(vec, [1, 2, 3, 4, 5, 6]);
    /// assert_eq!(vec2, []);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "append", since = "1.4.0")]
    pub fn append(&mut self, other: &mut Self)
    /*@
    req thread_token(currentThread) &*& *self |-> ?dest &*& Vec_own::<T, A>(currentThread, dest) &*&
        *other |-> ?src &*& Vec_own::<T, A>(currentThread, src);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?joined &*& Vec_own::<T, A>(currentThread, joined) &*&
        *other |-> ?empty &*& Vec_own::<T, A>(currentThread, empty) &*&
        joined.len == dest.len + src.len &*& empty.len == 0 &*& empty.buf == src.buf;
    @*/
    /*@ safety_proof { call(); } @*/
    {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            //@ let p = src.buf.inner.ptr.as_ptr() as *T;
            //@ let cap = logical_cap(src);
            self.append_elements({
                //@ let view = precreate_ref(other);
                //@ init_ref_readonly(view, 1/2);
                let slice = vec_as_slice_raw__VeriFast_wrapper(other);
                //@ end_ref_readonly(view);
                //@ open Vec_own::<T, A>(currentThread, src);
                //@ open parts_storage(currentThread, src.buf.inner.alloc, p, src.len, cap);
                //@ assert std::alloc::Allocator(currentThread, src.buf.inner.alloc, ?id);
                //@ assert array_at_lft(id.lft, p, src.len, ?values);
                /*@
                if src.len != 0 {
                    std::alloc::Allocator_inv();
                    lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
                    let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
                    open_array_at_lft(p, loan);
                } else {
                    open foreach(values, own(currentThread));
                }
                @*/
                //@ close exists(values);
                //@ close exists::<real>(1);
                slice
            });
            /*@
            if src.len != 0 {
                assert close_array_at_lft_token(1, id.lft, p, src.len, ?loan);
                close_array_at_lft(p);
                lifetime_token_trade_back(loan, id.lft);
            }
            @*/
            //@ close initialized_growth(id.lft, currentThread, p, src.len, 0);
            other.set_len(0);
            //@ open initialized_growth(id.lft, currentThread, p, src.len, 0);
            //@ assert *other |-> ?empty;
            //@ array_at_lft_to_array_at_lft_(p);
            //@ array_at_lft__to_u8s_at_lft_(p, src.len);
            /*@
            if cap == 0 || std::mem::size_of::<T>() == 0 {
                open array_at_lft_::<u8>(id.lft, p as *u8, 0, _);
            } else {
                array_at_lft__join(p as *u8);
            }
            @*/
            //@ close array_at_lft(id.lft, p, 0, []);
            //@ close foreach::<T>([], own(currentThread));
            //@ close parts_storage(currentThread, empty.buf.inner.alloc, p, 0, cap);
            //@ close Vec_own::<T, A>(currentThread, empty);
        }
    }

    /// Appends elements to `self` from other buffer.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    unsafe fn append_elements(&mut self, other: *const [T])
    /*@
    req thread_token(currentThread) &*& *self |-> ?v &*& Vec_own::<T, A>(currentThread, v) &*&
        exists::<list<T>>(?input) &*& exists::<real>(?f) &*&
        if other.len() == 0 { input == [] } else {
            [f](other as *T)[..other.len()] |-> input &*& foreach(input, own(currentThread))
        };
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?w &*& Vec_own::<T, A>(currentThread, w) &*&
        w.len == v.len + other.len() &*& if other.len() == 0 { true } else { [f](other as *T)[..other.len()] |-> input };
    @*/
    {
        self.reserve(other.len());
        //@ assert *self |-> ?r;
        //@ open Vec_own::<T, A>(currentThread, r);
        //@ open parts_storage(currentThread, _, ?p, _, ?cap);
        //@ assert std::alloc::Allocator(currentThread, _, ?id);
        //@ assert array_at_lft(id.lft, p, r.len, ?values);
        //@ let n = other.len();
        //@ let size = std::mem::size_of::<T>();
        /*@
        if n != 0 {
            std::alloc::Allocator_inv();
            lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            split_storage(id.lft, p, cap, r.len, values);
            array_at_lft__split(p + r.len, n);
            let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
            open_array_at_lft_(p + r.len, loan);
        }
        @*/
        unsafe {
            self.append_elements_unreserved(other);
        }
        //@ assert *self |-> ?w;
        /*@
        if n != 0 {
            assert [?fraction](other as *T)[..n] |-> ?copied;
            assert close_array_at_lft_token(_, _, _, _, ?loan);
            close_array_at_lft(p + r.len);
            lifetime_token_trade_back(loan, id.lft);
            join_initialized_segments(id.lft, p, r.len, n, values, copied);
            foreach_append(values, copied);
            array_at_lft__to_u8s_at_lft_(p + w.len, cap - w.len);
            if size == 0 {
                open array_at_lft_::<u8>(id.lft, (p + w.len) as *u8, 0, _);
            }
        }
        @*/
        //@ std::num::niche_types::UsizeNoHighBit_inv(w.buf.inner.cap);
        //@ length_limit(p, w.len);
        //@ close parts_storage(currentThread, w.buf.inner.alloc, p, w.len, cap);
        //@ close Vec_own::<T, A>(currentThread, w);
    }

    /// Appends elements to `self` from other buffer, returning [`TryReserveError`] on OOM.
    #[inline]
    unsafe fn try_append_elements(&mut self, other: *const [T]) -> Result<(), TryReserveError> {
        self.try_reserve(other.len())?;
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.append_elements_unreserved(other);
        }
        Ok(())
    }

    /// Appends elements to `self` from other buffer without reserving additional capacity.
    #[inline]
    #[requires(other.len() <= self.capacity() - self.len())]
    #[requires({
        let count = other.len();
        count == 0
            || (ub_checks::can_dereference(other)
                && (T::IS_ZST
                    || !ub_checks::same_allocation(other.cast::<T>(), self.as_ptr())
                    || count.checked_mul(mem::size_of::<T>()).is_some_and(|bytes| {
                        other.cast::<T>().addr().abs_diff(self.as_ptr().wrapping_add(self.len()).addr()) >= bytes
                    })))
    })]
    #[cfg_attr(kani, kani::modifies(
        &raw mut self.len,
        ptr::slice_from_raw_parts(self.as_ptr().wrapping_add(self.len()), other.len())
    ))]
    #[ensures(|_| self.len() == old(self.len()) + other.len())]
    #[ensures(|_| self.capacity() == old(self.capacity()) && self.as_ptr() == old(self.as_ptr()))]
    unsafe fn append_elements_unreserved(&mut self, other: *const [T])
    /*@
    req *self |-> ?v &*& raw_vec::raw_geometry(v.buf.inner, std::alloc::Layout::new::<T>()) &*&
        std::alloc::Allocator(currentThread, v.buf.inner.alloc, ?id) &*&
        v.len <= std::mem::MAX_SLICE_LEN::<T>() &*& v.len + other.len() <= logical_cap(v) &*&
        if other.len() == 0 {
            ens *self |-> v &*& raw_vec::raw_geometry(v.buf.inner, std::alloc::Layout::new::<T>()) &*& std::alloc::Allocator(currentThread, v.buf.inner.alloc, id)
        } else {
            pointer_within_limits(v.buf.inner.ptr.as_ptr() as *T + v.len) == true &*&
            [?f](other as *T)[..other.len()] |-> ?xs &*& foreach(xs, own(currentThread)) &*&
            (v.buf.inner.ptr.as_ptr() as *T + v.len)[..other.len()] |-> _ &*&
            ens *self |-> ?w &*& w.buf == v.buf &*& w.len == v.len + other.len() &*& logical_cap(w) == logical_cap(v) &*&
                w.buf.inner.ptr.as_ptr() == v.buf.inner.ptr.as_ptr() &*&
                raw_vec::raw_geometry(w.buf.inner, std::alloc::Layout::new::<T>()) &*&
                std::alloc::Allocator(currentThread, w.buf.inner.alloc, id) &*&
                foreach(xs, own(currentThread)) &*& [f](other as *T)[..other.len()] |-> xs &*& (w.buf.inner.ptr.as_ptr() as *T + v.len)[..other.len()] |-> xs
        };
    @*/
    //@ ens true;
    {
        //@ std::num::niche_types::UsizeNoHighBit_inv(v.buf.inner.cap);
        let count = other.len();
        //@ let receiver = precreate_ref(self);
        //@ init_ref_readonly(receiver, 1/2);
        //@ open_points_to(receiver);
        let len = self.len();
        //@ close_points_to(receiver, 1/2);
        //@ end_ref_readonly(receiver);
        if count > 0 {
            // ignore-tidy-undocumented-unsafe
            unsafe {
                ptr::copy_nonoverlapping(other as *const T, self.as_mut_ptr().add(len), count)
            };
        }
        //@ open_points_to(self);
        self.len += count;
        //@ close_points_to(self);
    }

    /// Removes the subslice indicated by the given range from the vector,
    /// returning a double-ended iterator over the removed subslice.
    ///
    /// If the iterator is dropped before being fully consumed,
    /// it drops the remaining removed elements.
    ///
    /// The returned iterator keeps a mutable borrow on the vector to optimize
    /// its implementation.
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and past the length of the vector.
    ///
    /// # Leaking
    ///
    /// If the returned iterator goes out of scope without being dropped (due to
    /// [`mem::forget`], for example), the vector may have lost and leaked
    /// elements arbitrarily, including elements outside the range.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = vec![1, 2, 3];
    /// let u: Vec<_> = v.drain(1..).collect();
    /// assert_eq!(v, &[1]);
    /// assert_eq!(u, &[2, 3]);
    ///
    /// // A full range clears the vector, like `clear()` does
    /// v.drain(..);
    /// assert_eq!(v, &[]);
    /// ```
    #[stable(feature = "drain", since = "1.6.0")]
    pub fn drain<R>(&mut self, range: R) -> Drain<'_, T, A>
    where
        A: AllocatorNightly,
        R: RangeBounds<usize>,
    {
        // Memory safety
        //
        // When the Drain is first created, it shortens the length of
        // the source vector to make sure no uninitialized or moved-from elements
        // are accessible at all if the Drain's destructor never gets to run.
        //
        // Drain will ptr::read out the values to remove.
        // When finished, remaining tail of the vec is copied back to cover
        // the hole, and the vector length is restored to the new length.
        //
        let len = self.len();
        let Range { start, end } = slice::range(range, ..len);

        // ignore-tidy-undocumented-unsafe
        unsafe {
            // set self.vec length's to start, to be safe in case Drain is leaked
            self.set_len(start);
            let range_slice = slice::from_raw_parts(self.as_ptr().add(start), end - start);
            Drain {
                tail_start: end,
                tail_len: len - end,
                iter: range_slice.iter(),
                vec: NonNull::from(self),
            }
        }
    }

    /// Clears the vector, removing all values.
    ///
    /// Note that this method has no effect on the allocated capacity
    /// of the vector.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = vec![1, 2, 3];
    ///
    /// v.clear();
    ///
    /// assert!(v.is_empty());
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn clear(&mut self)
    //@ req thread_token(currentThread) &*& *self |-> ?v &*& Vec_own::<T, A>(currentThread, v);
    //@ ens thread_token(currentThread) &*& *self |-> ?w &*& Vec_own::<T, A>(currentThread, w) &*& w.len == 0;
    /*@ safety_proof { call(); } @*/
    {
        // Though this is equivalent to `truncate(0)`, the manual version
        // optimizes better, justifying the additional complexity
        // (see #96002 and #154095 for context).

        let elems: *mut [T] = unsafe { vec_as_mut_slice_raw__VeriFast_wrapper(self) };
        //@ open Vec_own::<T, A>(currentThread, v);
        //@ open parts_storage(currentThread, _, ?p, _, _);
        //@ assert std::alloc::Allocator(currentThread, v.buf.inner.alloc, ?id);
        //@ assert array_at_lft(id.lft, p, v.len, ?values);

        // SAFETY:
        // - `elems` comes directly from `as_mut_slice` and is therefore valid.
        // - Setting `self.len` before calling `drop_in_place` means that,
        //   if an element's `Drop` impl panics, the vector's `Drop` impl will
        //   do nothing (leaking the rest of the elements) instead of dropping
        //   some twice.
        unsafe {
            //@ open_points_to(self);
            self.len = 0;
            //@ close_points_to(self);
            //@ assert *self |-> ?w;
            //@ close_points_to_slice_at_lft(elems);
            //@ std::alloc::Allocator_inv();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let q = lifetime_token_trade(func_lft, 1/2, id.lft);
            //@ open_points_to_at_lft(elems, q);
            //@ close <[T]>.own(currentThread, slice_of_elems(values));
            ptr::drop_in_place(elems);
            //@ close_points_to_at_lft_(elems);
            //@ lifetime_token_trade_back(q, id.lft);
            //@ open_points_to_slice_at_lft_(elems);
            //@ array_at_lft__to_u8s_at_lft_(p, v.len);
            /*@
            if logical_cap(v) == 0 || std::mem::size_of::<T>() == 0 {
                open array_at_lft_::<u8>(id.lft, p as *u8, 0, _);
            } else {
                array_at_lft__join(p as *u8);
            }
            @*/
            //@ close array_at_lft(id.lft, p, 0, []);
            //@ close foreach::<T>([], own(currentThread));
            //@ close parts_storage(currentThread, w.buf.inner.alloc, p, 0, logical_cap(w));
            //@ close Vec_own::<T, A>(currentThread, w);
        }
    }

    /// Returns the number of elements in the vector, also referred to
    /// as its 'length'.
    ///
    /// # Examples
    ///
    /// ```
    /// let a = vec![1, 2, 3];
    /// assert_eq!(a.len(), 3);
    /// ```
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    #[rustc_confusables("length", "size")]
    pub const fn len(&self) -> usize
    //@ req [?f](*self).len |-> ?n &*& n <= std::mem::MAX_SLICE_LEN::<T>();
    //@ ens [f](*self).len |-> n &*& result == n;
    /*@
    safety_proof {
        open [_]Vec_share::<T, A>(?k, _t, self);
        assert [_]exists::<usize>(?n);
        assert [?q]lifetime_token(k);
        open_frac_borrow(k, length_field(self,n), q);
        open [?f]length_field::<T,A>(self,n)();
        call();
        close [f]length_field::<T,A>(self,n)();
        close_frac_borrow(f, length_field(self,n));
    }
    @*/
    {
        let len = self.len;

        // SAFETY: The maximum capacity of `Vec<T>` is `isize::MAX` bytes, so the maximum value can
        // be returned is `usize::checked_div(size_of::<T>()).unwrap_or(usize::MAX)`, which
        // matches the definition of `T::MAX_SLICE_LEN`.
        unsafe { intrinsics::assume(len <= T::MAX_SLICE_LEN) };

        len
    }

    /// Returns `true` if the vector contains no elements.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = Vec::new();
    /// assert!(v.is_empty());
    ///
    /// v.push(1);
    /// assert!(!v.is_empty());
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[rustc_diagnostic_item = "vec_is_empty"]
    #[rustc_const_stable(feature = "const_vec_string_slice", since = "1.87.0")]
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Splits the collection into two at the given index.
    ///
    /// Returns a newly allocated vector containing the elements in the range
    /// `[at, len)`. After the call, the original vector will be left containing
    /// the elements `[0, at)` with its previous capacity unchanged.
    ///
    /// - If you want to take ownership of the entire contents and capacity of
    ///   the vector, see [`mem::take`] or [`mem::replace`].
    /// - If you don't need the returned vector at all, see [`Vec::truncate`].
    /// - If you want to take ownership of an arbitrary subslice, or you don't
    ///   necessarily want to store the removed items in a vector, see [`Vec::drain`].
    ///
    /// # Panics
    ///
    /// Panics if `at > len`.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec!['a', 'b', 'c'];
    /// let vec2 = vec.split_off(1);
    /// assert_eq!(vec, ['a']);
    /// assert_eq!(vec2, ['b', 'c']);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[must_use = "use `.truncate()` if you don't need the other half"]
    #[stable(feature = "split_off", since = "1.4.0")]
    #[track_caller]
    pub fn split_off(&mut self, at: usize) -> Self
    where
        A: Clone,
    {
        #[cold]
        #[cfg_attr(not(panic = "immediate-abort"), inline(never))]
        #[track_caller]
        #[optimize(size)]
        fn assert_failed(at: usize, len: usize) -> ! {
            panic!("`at` split index (is {at}) should be <= len (is {len})");
        }

        if at > self.len() {
            assert_failed(at, self.len());
        }

        let other_len = self.len - at;
        let mut other = Vec::with_capacity_in(other_len, self.allocator().clone());

        // Unsafely `set_len` and copy items to `other`.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.set_len(at);
            other.set_len(other_len);

            ptr::copy_nonoverlapping(self.as_ptr().add(at), other.as_mut_ptr(), other.len());
        }
        other
    }

    /// Resizes the `Vec` in-place so that `len` is equal to `new_len`.
    ///
    /// If `new_len` is greater than `len`, the `Vec` is extended by the
    /// difference, with each additional slot filled with the result of
    /// calling the closure `f`. The return values from `f` will end up
    /// in the `Vec` in the order they have been generated.
    ///
    /// If `new_len` is less than or equal to `len`, the `Vec` is simply
    /// truncated.
    ///
    /// This method uses a closure to create new values on every push. If
    /// you'd rather [`Clone`] a given value, use [`Vec::resize`]. If you
    /// want to use the [`Default`] trait to generate values, you can
    /// pass [`Default::default`] as the second argument.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1, 2, 3];
    /// vec.resize_with(5, Default::default);
    /// assert_eq!(vec, [1, 2, 3, 0, 0]);
    ///
    /// let mut vec = vec![];
    /// let mut p = 1;
    /// vec.resize_with(4, || { p *= 2; p });
    /// assert_eq!(vec, [2, 4, 8, 16]);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "vec_resize_with", since = "1.33.0")]
    pub fn resize_with<F>(&mut self, new_len: usize, f: F)
    where
        F: FnMut() -> T,
    {
        let len = self.len();
        if new_len > len {
            self.extend_trusted(iter::repeat_with(f).take(new_len - len));
        } else {
            self.truncate(new_len);
        }
    }

    /// Consumes and leaks the `Vec`, returning a mutable reference to the contents,
    /// `&'a mut [T]`.
    ///
    /// Note that the type `T` must outlive the chosen lifetime `'a`. If the type
    /// has only static references, or none at all, then this may be chosen to be
    /// `'static`.
    ///
    /// As of Rust 1.57, this method does not reallocate or shrink the `Vec`,
    /// so the leaked allocation may include unused capacity that is not part
    /// of the returned slice.
    ///
    /// This function is mainly useful for data that lives for the remainder of
    /// the program's life. Dropping the returned reference will cause a memory
    /// leak.
    ///
    /// # Examples
    ///
    /// Simple usage:
    ///
    /// ```
    /// let x = vec![1, 2, 3];
    /// let static_ref: &'static mut [usize] = x.leak();
    /// static_ref[0] += 1;
    /// assert_eq!(static_ref, &[2, 2, 3]);
    /// # // FIXME(https://github.com/rust-lang/miri/issues/3670):
    /// # // use -Zmiri-disable-leak-check instead of unleaking in tests meant to leak.
    /// # drop(unsafe { Box::from_raw(static_ref) });
    /// ```
    #[stable(feature = "vec_leak", since = "1.47.0")]
    #[inline]
    pub fn leak<'a>(self) -> &'a mut [T]
    where
        A: 'a,
    {
        let mut me = ManuallyDrop::new(self);
        // ignore-tidy-undocumented-unsafe
        unsafe { slice::from_raw_parts_mut(me.as_mut_ptr(), me.len) }
    }

    /// Returns the remaining spare capacity of the vector as a slice of
    /// `MaybeUninit<T>`.
    ///
    /// The returned slice can be used to fill the vector with data (e.g. by
    /// reading from a file) before marking the data as initialized using the
    /// [`set_len`] method.
    ///
    /// [`set_len`]: Vec::set_len
    ///
    /// # Examples
    ///
    /// ```
    /// // Allocate vector big enough for 10 elements.
    /// let mut v = Vec::with_capacity(10);
    ///
    /// // Fill in the first 3 elements.
    /// let uninit = v.spare_capacity_mut();
    /// uninit[0].write(0);
    /// uninit[1].write(1);
    /// uninit[2].write(2);
    ///
    /// // Mark the first 3 elements of the vector as being initialized.
    /// unsafe {
    ///     v.set_len(3);
    /// }
    ///
    /// assert_eq!(&v, &[0, 1, 2]);
    /// ```
    #[stable(feature = "vec_spare_capacity", since = "1.60.0")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    #[inline]
    pub const fn spare_capacity_mut(&mut self) -> &mut [MaybeUninit<T>] {
        // Note:
        // This method is not implemented in terms of `split_at_spare_mut`,
        // to prevent invalidation of pointers to the buffer.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            slice::from_raw_parts_mut(
                self.as_mut_ptr().add(self.len) as *mut MaybeUninit<T>,
                self.buf.capacity() - self.len,
            )
        }
    }

    /// Returns vector content as a slice of `T`, along with the remaining spare
    /// capacity of the vector as a slice of `MaybeUninit<T>`.
    ///
    /// The returned spare capacity slice can be used to fill the vector with data
    /// (e.g. by reading from a file) before marking the data as initialized using
    /// the [`set_len`] method.
    ///
    /// [`set_len`]: Vec::set_len
    ///
    /// Note that this is a low-level API, which should be used with care for
    /// optimization purposes. If you need to append data to a `Vec`
    /// you can use [`push`], [`extend`], [`extend_from_slice`],
    /// [`extend_from_within`], [`insert`], [`append`], [`resize`] or
    /// [`resize_with`], depending on your exact needs.
    ///
    /// [`push`]: Vec::push
    /// [`extend`]: Vec::extend
    /// [`extend_from_slice`]: Vec::extend_from_slice
    /// [`extend_from_within`]: Vec::extend_from_within
    /// [`insert`]: Vec::insert
    /// [`append`]: Vec::append
    /// [`resize`]: Vec::resize
    /// [`resize_with`]: Vec::resize_with
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(vec_split_at_spare)]
    ///
    /// let mut v = vec![1, 1, 2];
    ///
    /// // Reserve additional space big enough for 10 elements.
    /// v.reserve(10);
    ///
    /// let (init, uninit) = v.split_at_spare_mut();
    /// let sum = init.iter().copied().sum::<u32>();
    ///
    /// // Fill in the next 4 elements.
    /// uninit[0].write(sum);
    /// uninit[1].write(sum * 2);
    /// uninit[2].write(sum * 3);
    /// uninit[3].write(sum * 4);
    ///
    /// // Mark the 4 elements of the vector as being initialized.
    /// unsafe {
    ///     let len = v.len();
    ///     v.set_len(len + 4);
    /// }
    ///
    /// assert_eq!(&v, &[1, 1, 2, 4, 8, 12, 16]);
    /// ```
    #[unstable(feature = "vec_split_at_spare", issue = "81944")]
    #[rustc_const_unstable(feature = "const_heap", issue = "79597")]
    #[inline]
    pub const fn split_at_spare_mut(&mut self) -> (&mut [T], &mut [MaybeUninit<T>]) {
        // SAFETY:
        // - len is ignored and so never changed
        let (init, spare, _) = unsafe { self.split_at_spare_mut_with_len() };
        (init, spare)
    }

    /// Safety: changing returned .2 (&mut usize) is considered the same as calling `.set_len(_)`.
    ///
    /// This method provides unique access to all vec parts at once in `extend_from_within`.
    #[ensures(|result| *result.2 == old(self.len()))]
    #[ensures(|result| {
        result.0.len() == old(self.len())
            && result.1.len() == old(self.capacity()) - old(self.len())
    })]
    #[ensures(|result| {
        ptr::from_ref(&*result.2) == old(&raw const self.len)
    })]
    #[ensures(|result| {
        result.0.as_ptr() == old(self.as_ptr())
            && result.1.as_ptr()
                == old(self.as_ptr()).wrapping_add(result.0.len()).cast::<MaybeUninit<T>>()
    })]
    const unsafe fn split_at_spare_mut_with_len(
        &mut self,
    ) -> (&mut [T], &mut [MaybeUninit<T>], &mut usize) {
        let ptr = self.as_mut_ptr();
        // SAFETY:
        // - `ptr` is guaranteed to be valid for `self.len` elements
        // - but the allocation extends out to `self.buf.capacity()` elements, possibly
        // uninitialized
        let spare_ptr = unsafe { ptr.add(self.len) };
        let spare_ptr = spare_ptr.cast_uninit();
        let spare_len = self.buf.capacity() - self.len;

        // SAFETY:
        // - `ptr` is guaranteed to be valid for `self.len` elements
        // - `spare_ptr` is pointing one element past the buffer, so it doesn't overlap with `initialized`
        unsafe {
            let initialized = slice::from_raw_parts_mut(ptr, self.len);
            let spare = slice::from_raw_parts_mut(spare_ptr, spare_len);

            (initialized, spare, &mut self.len)
        }
    }

    /// Groups every `N` elements in the `Vec<T>` into chunks to produce a `Vec<[T; N]>`, dropping
    /// elements in the remainder. `N` must be greater than zero.
    ///
    /// If the capacity is not a multiple of the chunk size, the buffer will shrink down to the
    /// nearest multiple with a reallocation or deallocation.
    ///
    /// This function can be used to reverse [`Vec::into_flattened`].
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(vec_into_chunks)]
    ///
    /// let vec = vec![0, 1, 2, 3, 4, 5, 6, 7];
    /// assert_eq!(vec.into_chunks::<3>(), [[0, 1, 2], [3, 4, 5]]);
    ///
    /// let vec = vec![0, 1, 2, 3];
    /// let chunks: Vec<[u8; 10]> = vec.into_chunks();
    /// assert!(chunks.is_empty());
    ///
    /// let flat = vec![0; 8 * 8 * 8];
    /// let reshaped: Vec<[[[u8; 8]; 8]; 8]> = flat.into_chunks().into_chunks().into_chunks();
    /// assert_eq!(reshaped.len(), 1);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "vec_into_chunks", issue = "142137")]
    pub fn into_chunks<const N: usize>(mut self) -> Vec<[T; N], A> {
        const {
            assert!(N != 0, "chunk size must be greater than zero");
        }

        let (len, cap) = (self.len(), self.capacity());

        let len_remainder = len % N;
        if len_remainder != 0 {
            self.truncate(len - len_remainder);
        }

        let cap_remainder = cap % N;
        if !T::IS_ZST && cap_remainder != 0 {
            self.buf.shrink_to_fit(cap - cap_remainder);
        }

        let (ptr, _, _, alloc) = self.into_raw_parts_with_allocator();

        // SAFETY:
        // - `ptr` and `alloc` were just returned from `self.into_raw_parts_with_allocator()`
        // - `[T; N]` has the same alignment as `T`
        // - `size_of::<[T; N]>() * cap / N == size_of::<T>() * cap`
        // - `len / N <= cap / N` because `len <= cap`
        // - the allocated memory consists of `len / N` valid values of type `[T; N]`
        // - `cap / N` fits the size of the allocated memory after shrinking
        unsafe { Vec::from_raw_parts_in(ptr.cast(), len / N, cap / N, alloc) }
    }

    /// This clears out this `Vec` and recycles the allocation into a new `Vec`.
    /// The item type of the resulting `Vec` needs to have the same size and
    /// alignment as the item type of the original `Vec`.
    ///
    /// # Examples
    ///
    ///  ```
    /// #![feature(vec_recycle, transmutability)]
    /// let a: Vec<u8> = vec![0; 100];
    /// let capacity = a.capacity();
    /// let addr = a.as_ptr().addr();
    /// let b: Vec<i8> = a.recycle();
    /// assert_eq!(b.len(), 0);
    /// assert_eq!(b.capacity(), capacity);
    /// assert_eq!(b.as_ptr().addr(), addr);
    /// ```
    ///
    /// The `Recyclable` bound prevents this method from being called when `T` and `U` have different sizes; e.g.:
    ///
    ///  ```compile_fail,E0277
    /// #![feature(vec_recycle, transmutability)]
    /// let vec: Vec<[u8; 2]> = Vec::new();
    /// let _: Vec<[u8; 1]> = vec.recycle();
    /// ```
    /// ...or different alignments:
    ///
    ///  ```compile_fail,E0277
    /// #![feature(vec_recycle, transmutability)]
    /// let vec: Vec<[u16; 0]> = Vec::new();
    /// let _: Vec<[u8; 0]> = vec.recycle();
    /// ```
    ///
    /// However, due to temporary implementation limitations of `Recyclable`,
    /// this method is not yet callable when `T` or `U` are slices, trait objects,
    /// or other exotic types; e.g.:
    ///
    /// ```compile_fail,E0277
    /// #![feature(vec_recycle, transmutability)]
    /// # let inputs = ["a b c", "d e f"];
    /// # fn process(_: &[&str]) {}
    /// let mut storage: Vec<&[&str]> = Vec::new();
    ///
    /// for input in inputs {
    ///     let mut buffer: Vec<&str> = storage.recycle();
    ///     buffer.extend(input.split(" "));
    ///     process(&buffer);
    ///     storage = buffer.recycle();
    /// }
    /// ```
    #[unstable(feature = "vec_recycle", issue = "148227")]
    #[expect(private_bounds)]
    pub fn recycle<U>(mut self) -> Vec<U, A>
    where
        U: Recyclable<T>,
    {
        self.clear();
        const {
            // FIXME(const-hack, 146097): compare `Layout`s
            assert!(size_of::<T>() == size_of::<U>());
            assert!(align_of::<T>() == align_of::<U>());
        };
        let (ptr, length, capacity, alloc) = self.into_parts_with_allocator();
        debug_assert_eq!(length, 0);
        // SAFETY:
        // - `ptr` and `alloc` were just returned from `self.into_raw_parts_with_allocator()`
        // - `T` & `U` have the same layout, so `capacity` does not need to be changed and we can safely use `alloc.dealloc` later
        // - the original vector was cleared, so there is no problem with "transmuting" the stored values
        unsafe { Vec::from_parts_in(ptr.cast::<U>(), length, capacity, alloc) }
    }
}

/// Denotes that an allocation of `From` can be recycled into an allocation of `Self`.
///
/// # Safety
///
/// `Self` is `Recyclable<From>` if `Layout::new::<Self>() == Layout::new::<From>()`.
unsafe trait Recyclable<From: Sized>: Sized {}

#[unstable_feature_bound(transmutability)]
// SAFETY: enforced by `TransmuteFrom`
unsafe impl<From, To> Recyclable<From> for To
where
    for<'a> &'a MaybeUninit<To>: TransmuteFrom<&'a MaybeUninit<From>, { Assume::SAFETY }>,
    for<'a> &'a MaybeUninit<From>: TransmuteFrom<&'a MaybeUninit<To>, { Assume::SAFETY }>,
{
}

impl<T: Clone> Vec<T, Global> {
    /// Create a new `Vec` that contains `elem` `n` times.
    ///
    /// This method requires `T` to implement [`Clone`],
    /// in order to be able to clone the passed value.
    ///
    /// If `n` is zero, the vector will not allocate.
    ///
    /// # Panics
    ///
    /// Panics if `size_of::<T>() * n` exceeds `isize::MAX` bytes.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(vec_repeat)]
    /// let vec = Vec::repeat(0, 3);
    /// assert_eq!(vec, [0; 3]);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "vec_repeat", issue = "164215")]
    #[inline]
    pub fn repeat(elem: T, n: usize) -> Self {
        <T as SpecFromElem>::from_elem(elem, n, Global)
    }
}

impl<T: Clone, A: Allocator> Vec<T, A> {
    /// Create a new `Vec` with the provided allocator that contains `elem` `n` times.
    ///
    /// This method requires `T` to implement [`Clone`],
    /// in order to be able to clone the passed value.
    ///
    /// If `n` is zero, the vector will not allocate.
    ///
    /// # Panics
    ///
    /// Panics if `size_of::<T>() * n` exceeds `isize::MAX` bytes.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(vec_repeat)]
    /// use std::alloc::System;
    ///
    /// let vec = Vec::repeat_in(0, 3, System);
    /// assert_eq!(vec, [0; 3]);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "vec_repeat", issue = "164215")]
    #[inline]
    pub fn repeat_in(elem: T, n: usize, alloc: A) -> Self {
        <T as SpecFromElem>::from_elem(elem, n, alloc)
    }

    /// Resizes the `Vec` in-place so that `len` is equal to `new_len`.
    ///
    /// If `new_len` is greater than `len`, the `Vec` is extended by the
    /// difference, with each additional slot filled with `value`.
    /// If `new_len` is less than or equal to `len`, the `Vec` is simply
    /// truncated.
    ///
    /// This method requires `T` to implement [`Clone`],
    /// in order to be able to clone the passed value.
    /// If you need more flexibility (or want to rely on [`Default`] instead of
    /// [`Clone`]), use [`Vec::resize_with`].
    /// If you only need to resize to a smaller size, use [`Vec::truncate`].
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec!["hello"];
    /// vec.resize(3, "world");
    /// assert_eq!(vec, ["hello", "world", "world"]);
    ///
    /// let mut vec = vec!['a', 'b', 'c', 'd'];
    /// vec.resize(2, '_');
    /// assert_eq!(vec, ['a', 'b']);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "vec_resize", since = "1.5.0")]
    pub fn resize(&mut self, new_len: usize, value: T) {
        let len = self.len();

        if new_len > len {
            self.extend_with(new_len - len, value)
        } else {
            self.truncate(new_len);
        }
    }

    /// Clones and appends all elements in a slice to the `Vec`.
    ///
    /// Iterates over the slice `other`, clones each element, and then appends
    /// it to this `Vec`. The `other` slice is traversed in-order.
    ///
    /// Note that this function is the same as [`extend`],
    /// except that it also works with slice elements that are Clone but not Copy.
    /// If Rust gets specialization this function may be deprecated.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity exceeds `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1];
    /// vec.extend_from_slice(&[2, 3, 4]);
    /// assert_eq!(vec, [1, 2, 3, 4]);
    /// ```
    ///
    /// [`extend`]: Vec::extend
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "vec_extend_from_slice", since = "1.6.0")]
    pub fn extend_from_slice(&mut self, other: &[T]) {
        self.spec_extend(other.iter())
    }

    /// Given a range `src`, clones a slice of elements in that range and appends it to the end.
    ///
    /// `src` must be a range that can form a valid subslice of the `Vec`.
    ///
    /// # Panics
    ///
    /// Panics if starting index is greater than the end index, if the index is
    /// greater than the length of the vector, or if the new capacity exceeds
    /// `isize::MAX` _bytes_.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut characters = vec!['a', 'b', 'c', 'd', 'e'];
    /// characters.extend_from_within(2..);
    /// assert_eq!(characters, ['a', 'b', 'c', 'd', 'e', 'c', 'd', 'e']);
    ///
    /// let mut numbers = vec![0, 1, 2, 3, 4];
    /// numbers.extend_from_within(..2);
    /// assert_eq!(numbers, [0, 1, 2, 3, 4, 0, 1]);
    ///
    /// let mut strings = vec![String::from("hello"), String::from("world"), String::from("!")];
    /// strings.extend_from_within(1..=2);
    /// assert_eq!(strings, ["hello", "world", "!", "world", "!"]);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "vec_extend_from_within", since = "1.53.0")]
    pub fn extend_from_within<R>(&mut self, src: R)
    where
        R: RangeBounds<usize>,
    {
        let range = slice::range(src, ..self.len());
        self.reserve(range.len());

        // SAFETY:
        // - `slice::range` guarantees that the given range is valid for indexing self
        unsafe {
            self.spec_extend_from_within(range);
        }
    }
}

impl<A: Allocator> Vec<u8, A> {
    #[cfg_attr(
        not(no_global_oom_handling),
        expect(
            dead_code,
            reason = "currently only used in IO module when global OOM handling is disabled"
        )
    )]
    pub(crate) fn try_extend_from_slice_of_bytes(
        &mut self,
        other: &[u8],
    ) -> Result<(), TryReserveError> {
        // ignore-tidy-undocumented-unsafe
        unsafe { self.try_append_elements(other) }
    }
}

impl<T, A: Allocator, const N: usize> Vec<[T; N], A> {
    /// Takes a `Vec<[T; N]>` and flattens it into a `Vec<T>`.
    ///
    /// # Panics
    ///
    /// Panics if the length of the resulting vector would overflow a `usize`.
    ///
    /// This is only possible when flattening a vector of arrays of zero-sized
    /// types, and thus tends to be irrelevant in practice. If
    /// `size_of::<T>() > 0`, this will never panic.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![[1, 2, 3], [4, 5, 6], [7, 8, 9]];
    /// assert_eq!(vec.pop(), Some([7, 8, 9]));
    ///
    /// let mut flattened = vec.into_flattened();
    /// assert_eq!(flattened.pop(), Some(6));
    /// ```
    #[stable(feature = "slice_flatten", since = "1.80.0")]
    pub fn into_flattened(self) -> Vec<T, A> {
        let (ptr, len, cap, alloc) = self.into_raw_parts_with_allocator();
        let (new_len, new_cap) = if T::IS_ZST {
            (
                len.checked_mul(N).expect("the product of vec len and N shouldn't overflow"),
                usize::MAX,
            )
        } else {
            // SAFETY:
            // - `cap * N` cannot overflow because the allocation is already in
            // the address space.
            // - Each `[T; N]` has `N` valid elements, so there are `len * N`
            // valid elements in the allocation.
            unsafe { (len.unchecked_mul(N), cap.unchecked_mul(N)) }
        };
        // SAFETY:
        // - `ptr` was allocated by `self`
        // - `ptr` is well-aligned because `[T; N]` has the same alignment as `T`.
        // - `new_cap` refers to the same sized allocation as `cap` because
        // `new_cap * size_of::<T>()` == `cap * size_of::<[T; N]>()`
        // - `len` <= `cap`, so `len * N` <= `cap * N`.
        unsafe { Vec::<T, A>::from_raw_parts_in(ptr.cast(), new_len, new_cap, alloc) }
    }
}

impl<T: Clone, A: Allocator> Vec<T, A> {
    #[cfg(not(no_global_oom_handling))]
    /// Extend the vector by `n` clones of value.
    fn extend_with(&mut self, n: usize, value: T) {
        self.spec_extend_with(n, value);
    }
}

impl<T: PartialEq, A: Allocator> Vec<T, A> {
    /// Removes consecutive repeated elements in the vector according to the
    /// [`PartialEq`] trait implementation.
    ///
    /// If the vector is sorted, this removes all duplicates.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut vec = vec![1, 2, 2, 3, 2];
    ///
    /// vec.dedup();
    ///
    /// assert_eq!(vec, [1, 2, 3, 2]);
    /// ```
    #[stable(feature = "rust1", since = "1.0.0")]
    #[inline]
    pub fn dedup(&mut self) {
        // Vectorize the process of finding first duplicate if possible
        if let Some(chunk_size) = dedup_simd_chunk_size::<T>() {
            // Unlike dedup_by, we don't guarantee the order
            // and time in which we call `PartialEq::eq`.
            let Some(first_duplicate) = find_first_duplicate(self.as_slice(), chunk_size) else {
                return;
            };

            // SAFETY: `1 <= first_duplicate < self.len()`
            unsafe {
                self.dedup_tail(|a, b| a == b, first_duplicate);
            }
        } else {
            self.dedup_by(|a, b| a == b);
        }
    }
}

const fn dedup_simd_chunk_size<T>() -> Option<usize> {
    // The minimal SIMD width on supported platforms
    #[allow(unused)]
    const SIMD_WIDTH: usize = 16;
    let size = size_of::<T>();

    // We only have SIMD implementations for these element sizes.
    if !matches!(size, 1 | 2 | 4 | 8) {
        return None;
    }

    let simd_width: Option<usize> = cfg_select! {
        all(target_arch = "arm", target_feature = "neon") => {
            // Packed 64-bit integer lane equality is unavailable on arm neon
            if size == 8 { None } else { Some(SIMD_WIDTH) }
        }

        all(target_arch = "aarch64", target_feature = "neon") => Some(SIMD_WIDTH),

        all(any(target_arch = "x86", target_arch = "x86_64"), target_feature = "sse4.1") => {
            Some(SIMD_WIDTH)
        }

        all(any(target_arch = "x86", target_arch = "x86_64"), target_feature = "sse2") => {
            // Packed 64-bit integer lane equality is only available on sse4.1
            if size == 8 { None } else { Some(SIMD_WIDTH) }
        }

        all(any(target_arch = "riscv32", target_arch = "riscv64"), target_feature = "v") => {
            Some(SIMD_WIDTH)
        }

        all(any(target_arch = "loongarch32", target_arch = "loongarch64"), target_feature = "lsx") => {
            Some(SIMD_WIDTH)
        }

        _ => None,
    };

    if let Some(simd_width) = simd_width { Some(simd_width * 2 / size) } else { None }
}

fn find_first_duplicate<T: PartialEq>(v: &[T], chunk_size: usize) -> Option<usize> {
    let len = v.len();
    if len <= 1 {
        return None;
    }

    let mut i = 1;

    // The scalar fallback path if the length is not long enough
    if len < chunk_size + 1 {
        while i < len {
            // It keeps the same comparison order as `dedup_tail`
            //
            // SAFETY: i always in range [1..len)
            if unsafe { v.get_unchecked(i) == v.get_unchecked(i - 1) } {
                return Some(i);
            }
            i += 1;
        }
        return None;
    }

    /// # Safety
    /// - `start > 0` and `start + chunk_size <= v.len()`
    /// - `0 < chunk_size <= 32`
    #[inline(always)]
    unsafe fn find_duplicate<T: PartialEq>(
        v: &[T],
        start: usize,
        chunk_size: usize,
    ) -> Option<usize> {
        let mut mask: u32 = 0;
        debug_assert!(
            u32::BITS as usize >= chunk_size,
            "the bit width of mask must be greater than or equal to chunk_size"
        );
        for j in 0..chunk_size {
            // SAFETY: start + j always in range [1..v.len())
            let eq = unsafe { v.get_unchecked(start + j) == v.get_unchecked(start + j - 1) };
            mask |= (eq as u32) << j;
        }
        if mask != 0 {
            return Some(start + mask.trailing_zeros() as usize);
        }
        None
    }

    // This loop performs chunk_size comparisons in parallel without early exit,
    // which is what allows for SIMD optimization.
    while i + chunk_size <= len {
        // SAFETY: `i >= 1` and `i + chunk_size <= len`
        if let Some(duplicate) = unsafe { find_duplicate(v, i, chunk_size) } {
            return Some(duplicate);
        }
        i += chunk_size;
    }

    // This may check the same elements multiple times.
    // However we don't guarantee `PartialEq::eq` is only called once per pair.
    if i < len {
        let start = len - chunk_size;
        // SAFETY: `len - chunk_size >= 1` and `start + chunk_size <= len`
        if let Some(duplicate) = unsafe { find_duplicate(v, start, chunk_size) } {
            return Some(duplicate);
        }
    }

    None
}

////////////////////////////////////////////////////////////////////////////////
// Internal methods and functions
////////////////////////////////////////////////////////////////////////////////

// This function is no longer used internally (`from_elem_global` is used instead).
// It is only kept so as not to break a few crates who mistakenly used it at a
// time when we didn't have the ability to gate internal methods used by public macros.
#[doc(hidden)]
#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
// NOTE: the real deprecation version is the same as the stabilization version.
// I.e. it should never have been used even in version 1.0.
#[deprecated(since = "1.101.0", note = "use the `vec!` macro instead")]
pub fn from_elem<T: Clone>(elem: T, n: usize) -> Vec<T> {
    vec![elem; n]
}

// This function is required because it ensures the `vec_from_elem` diagnostic
// item is emitted, which is consumed by Clippy to detect calls to
// `vec![elem; n]`. We cannot add the item to `Vec::repeat` because then we
// would end up confusing Clippy.
#[doc(hidden)]
#[cfg(not(no_global_oom_handling))]
#[unstable(feature = "liballoc_internals", issue = "none")]
#[rustc_diagnostic_item = "vec_from_elem"]
pub fn from_elem_global<T: Clone>(elem: T, n: usize) -> Vec<T> {
    Vec::repeat(elem, n)
}

#[cfg(not(no_global_oom_handling))]
trait ExtendFromWithinSpec {
    /// # Safety
    ///
    /// - `src` needs to be valid index
    /// - `self.capacity() - self.len()` must be `>= src.len()`
    unsafe fn spec_extend_from_within(&mut self, src: Range<usize>);
}

#[cfg(not(no_global_oom_handling))]
impl<T: Clone, A: Allocator> ExtendFromWithinSpec for Vec<T, A> {
    default unsafe fn spec_extend_from_within(&mut self, src: Range<usize>) {
        // SAFETY:
        // - len is increased only after initializing elements
        let (this, spare, len) = unsafe { self.split_at_spare_mut_with_len() };

        // SAFETY:
        // - caller guarantees that src is a valid index
        let to_clone = unsafe { this.get_unchecked(src) };

        iter::zip(to_clone, spare)
            .map(|(src, dst)| dst.write(src.clone()))
            // Note:
            // - Element was just initialized with `MaybeUninit::write`, so it's ok to increase len
            // - len is increased after each element to prevent leaks (see issue #82533)
            .for_each(|_| *len += 1);
    }
}

#[cfg(not(no_global_oom_handling))]
impl<T: TrivialClone, A: Allocator> ExtendFromWithinSpec for Vec<T, A> {
    unsafe fn spec_extend_from_within(&mut self, src: Range<usize>) {
        let count = src.len();
        {
            let (init, spare) = self.split_at_spare_mut();

            // SAFETY:
            // - caller guarantees that `src` is a valid index
            let source = unsafe { init.get_unchecked(src) };

            // SAFETY:
            // - Both pointers are created from unique slice references (`&mut [_]`)
            //   so they are valid and do not overlap.
            // - Elements implement `TrivialClone` so this is equivalent to calling
            //   `clone` on every one of them.
            // - `count` is equal to the len of `source`, so source is valid for
            //   `count` reads
            // - `.reserve(count)` guarantees that `spare.len() >= count` so spare
            //   is valid for `count` writes
            unsafe { ptr::copy_nonoverlapping(source.as_ptr(), spare.as_mut_ptr() as _, count) };
        }

        // SAFETY:
        // - The elements were just initialized by `copy_nonoverlapping`
        self.len += count;
    }
}

////////////////////////////////////////////////////////////////////////////////
// Common trait implementations for Vec
////////////////////////////////////////////////////////////////////////////////

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_convert", issue = "143773")]
const impl<T, A: Allocator> ops::Deref for Vec<T, A> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_convert", issue = "143773")]
const impl<T, A: Allocator> ops::DerefMut for Vec<T, A> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

#[unstable(feature = "deref_pure_trait", issue = "87121")]
unsafe impl<T, A: Allocator> ops::DerefPure for Vec<T, A> {}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Clone, A: Allocator + Clone> Clone for Vec<T, A> {
    /// Creates a new `Vec` by deep-copying the contents of an existing `Vec`.
    ///
    /// This method will allocate a new `Vec` and `clone` all of `self`'s contents
    /// into it. The capacity of the duplicate `Vec` is not forced to match the
    /// capacity of the original.
    fn clone(&self) -> Self {
        let alloc = self.allocator().clone();
        <[T]>::to_vec_in(self, alloc)
    }

    /// Overwrites the contents of `self` with a clone of the contents of `source`.
    ///
    /// This method is preferred over simply assigning `source.clone()` to `self`,
    /// as it avoids reallocation if possible. Additionally, if the element type
    /// `T` overrides `clone_from()`, this will reuse the resources of `self`'s
    /// elements as well.
    ///
    /// # Examples
    ///
    /// ```
    /// let x = vec![5, 6, 7];
    /// let mut y = vec![8, 9, 10];
    /// let yp: *const i32 = y.as_ptr();
    ///
    /// y.clone_from(&x);
    ///
    /// // The value is the same
    /// assert_eq!(x, y);
    ///
    /// // And no reallocation occurred
    /// assert_eq!(yp, y.as_ptr());
    /// ```
    fn clone_from(&mut self, source: &Self) {
        crate::slice::SpecCloneIntoVec::clone_into(source.as_slice(), self);
    }
}

/// The hash of a vector is the same as that of the corresponding slice,
/// as required by the `core::borrow::Borrow` implementation.
///
/// ```
/// use std::hash::BuildHasher;
///
/// let b = std::hash::RandomState::new();
/// let v: Vec<u8> = vec![0xa8, 0x3c, 0x09];
/// let s: &[u8] = &[0xa8, 0x3c, 0x09];
/// assert_eq!(b.hash_one(v), b.hash_one(s));
/// ```
#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Hash, A: Allocator> Hash for Vec<T, A> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        Hash::hash(&**self, state)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const impl<T, I: [const] SliceIndex<[T]>, A: Allocator> Index<I> for Vec<T, A> {
    type Output = I::Output;

    #[inline]
    fn index(&self, index: I) -> &Self::Output {
        Index::index(&**self, index)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_index", issue = "143775")]
const impl<T, I: [const] SliceIndex<[T]>, A: Allocator> IndexMut<I> for Vec<T, A> {
    #[inline]
    fn index_mut(&mut self, index: I) -> &mut Self::Output {
        IndexMut::index_mut(&mut **self, index)
    }
}

/// Collects an iterator into a Vec, commonly called via [`Iterator::collect()`]
///
/// # Allocation behavior
///
/// In general `Vec` does not guarantee any particular growth or allocation strategy.
/// That also applies to this trait impl.
///
/// **Note:** This section covers implementation details and is therefore exempt from
/// stability guarantees.
///
/// Vec may use any or none of the following strategies,
/// depending on the supplied iterator:
///
/// * preallocate based on [`Iterator::size_hint()`]
///   * and panic if the number of items is outside the provided lower/upper bounds
/// * use an amortized growth strategy similar to `pushing` one item at a time
/// * perform the iteration in-place on the original allocation backing the iterator
///
/// The last case warrants some attention. It is an optimization that in many cases reduces peak memory
/// consumption and improves cache locality. But when big, short-lived allocations are created,
/// only a small fraction of their items get collected, no further use is made of the spare capacity
/// and the resulting `Vec` is moved into a longer-lived structure, then this can lead to the large
/// allocations having their lifetimes unnecessarily extended which can result in increased memory
/// footprint.
///
/// In cases where this is an issue, the excess capacity can be discarded with [`Vec::shrink_to()`],
/// [`Vec::shrink_to_fit()`] or by collecting into [`Box<[T]>`][owned slice] instead, which additionally reduces
/// the size of the long-lived struct.
///
/// [owned slice]: Box
///
/// ```rust
/// # use std::sync::Mutex;
/// static LONG_LIVED: Mutex<Vec<Vec<u16>>> = Mutex::new(Vec::new());
///
/// for i in 0..10 {
///     let big_temporary: Vec<u16> = (0..1024).collect();
///     // discard most items
///     let mut result: Vec<_> = big_temporary.into_iter().filter(|i| i % 100 == 0).collect();
///     // without this a lot of unused capacity might be moved into the global
///     result.shrink_to_fit();
///     LONG_LIVED.lock().unwrap().push(result);
/// }
/// ```
#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl<T> FromIterator<T> for Vec<T> {
    #[inline]
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Vec<T> {
        <Self as SpecFromIter<T, I::IntoIter>>::from_iter(iter.into_iter())
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> IntoIterator for Vec<T, A> {
    type Item = T;
    type IntoIter = IntoIter<T, A>;

    /// Creates a consuming iterator, that is, one that moves each value out of
    /// the vector (from start to end). The vector cannot be used after calling
    /// this.
    ///
    /// # Examples
    ///
    /// ```
    /// let v = vec!["a".to_string(), "b".to_string()];
    /// let mut v_iter = v.into_iter();
    ///
    /// let first_element: Option<String> = v_iter.next();
    ///
    /// assert_eq!(first_element, Some("a".to_string()));
    /// assert_eq!(v_iter.next(), Some("b".to_string()));
    /// assert_eq!(v_iter.next(), None);
    /// ```
    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        let me = ManuallyDrop::new(self);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let alloc = ManuallyDrop::new(ptr::read(me.allocator()));
            let buf = me.buf.non_null();
            let begin = buf.as_ptr();
            let end = if T::IS_ZST {
                begin.wrapping_byte_add(me.len())
            } else {
                begin.add(me.len()) as *const T
            };
            let cap = me.buf.capacity();
            IntoIter { buf, phantom: PhantomData, cap, alloc, ptr: buf, end }
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, A: Allocator> IntoIterator for &'a Vec<T, A> {
    type Item = &'a T;
    type IntoIter = slice::Iter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<'a, T, A: Allocator> IntoIterator for &'a mut Vec<T, A> {
    type Item = &'a mut T;
    type IntoIter = slice::IterMut<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> Extend<T> for Vec<T, A> {
    #[inline]
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        <Self as SpecExtend<T, I::IntoIter>>::spec_extend(self, iter.into_iter())
    }

    #[inline]
    fn extend_one(&mut self, item: T) {
        self.push(item);
    }

    #[inline]
    fn extend_reserve(&mut self, additional: usize) {
        self.reserve(additional);
    }

    #[inline]
    unsafe fn extend_one_unchecked(&mut self, item: T) {
        // SAFETY: Our preconditions ensure the space has been reserved, and `extend_reserve` is implemented correctly.
        unsafe {
            let len = self.len();
            ptr::write(self.as_mut_ptr().add(len), item);
            self.set_len(len + 1);
        }
    }
}

impl<T, A: Allocator> Vec<T, A> {
    // leaf method to which various SpecFrom/SpecExtend implementations delegate when
    // they have no further optimizations to apply
    #[cfg(not(no_global_oom_handling))]
    fn extend_desugared<I: Iterator<Item = T>>(&mut self, mut iterator: I)
    /*@
    req thread_token(currentThread) &*& *self |-> ?initial &*& Vec_own::<T, A>(currentThread, initial) &*&
        <I>.own(currentThread, iterator);
    @*/
    /*@
    ens thread_token(currentThread) &*& *self |-> ?final_v &*& Vec_own::<T, A>(currentThread, final_v) &*&
        initial.len <= final_v.len;
    @*/
    /*@ safety_proof { call(); } @*/
    {
        loop {
            /*@ inv thread_token(currentThread) &*& lifetime_token(func_lft) &*& *self |-> ?v &*& Vec_own::<T, A>(currentThread, v) &*&
                    initial.len <= v.len &*& iterator |-> ?it &*& <I>.own(currentThread, it); @*/
            let item = iterator.next();
            //@ open <std::option::Option<T>>.own(currentThread, item);
            let Some(element) = item else { break };
            //@ open Vec_own::<T, A>(currentThread, v);
            //@ close Vec_own::<T, A>(currentThread, v);
            //@ let len_ref = precreate_ref(self);
            //@ init_ref_readonly(len_ref, 1/2);
            //@ open_points_to(len_ref);
            let len = self.len();
            //@ close_points_to(len_ref, 1/2);
            //@ end_ref_readonly(len_ref);
            //@ let cap_ref = precreate_ref(self);
            //@ init_ref_readonly(cap_ref, 1/2);
            //@ close exists(true);
            let capacity = self.capacity();
            //@ end_ref_readonly(cap_ref);
            if len == capacity {
                //@ let k = begin_lifetime();
                //@ produce_type_interp::<I>();
                //@ close_full_borrow_content::<I>(currentThread, &iterator);
                //@ borrow(k, (<I>.full_borrow_content)(currentThread, &iterator));
                //@ share_full_borrow::<I>(k, currentThread, &iterator);
                //@ let it_ref = precreate_ref(&iterator);
                //@ init_ref_share::<I>(k, currentThread, it_ref);
                //@ open_frac_borrow(k, ref_initialized_(it_ref), 1/2);
                //@ open [?ref_frac]ref_initialized_::<I>(it_ref)();
                let lower = unsafe { size_hint_lower__VeriFast_wrapper(&iterator) };
                //@ close [ref_frac]ref_initialized_::<I>(it_ref)();
                //@ close_frac_borrow(ref_frac, ref_initialized_(it_ref));
                //@ end_lifetime(k);
                //@ borrow_end(k, (<I>.full_borrow_content)(currentThread, &iterator));
                //@ open_full_borrow_content::<I>(currentThread, &iterator);
                //@ leak type_interp::<I>();
                self.reserve(saturating_add_one__VeriFast_wrapper(lower));
            }
            //@ assert *self |-> ?r;
            //@ open Vec_own::<T, A>(currentThread, r);
            //@ open parts_storage(currentThread, _, ?p, _, ?cap);
            //@ assert std::alloc::Allocator(currentThread, _, ?id);
            //@ assert array_at_lft(id.lft, p, len, ?values);
            //@ take_spare_slot(id.lft, p, len, cap, values);
            //@ std::alloc::Allocator_inv();
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let loan = lifetime_token_trade(func_lft, 1/2, id.lft);
            //@ open_points_to_at_lft_(p + len, loan);
            unsafe {
                ptr::write(self.as_mut_ptr().add(len), element);
                //@ close_points_to_at_lft(p + len);
                //@ lifetime_token_trade_back(loan, id.lft);
                //@ close array_at_lft::<T>(id.lft, p + (len + 1), 0, []);
                //@ close array_at_lft(id.lft, p + len, 1, [element]);
                //@ close own::<T>(currentThread)(element);
                //@ close foreach::<T>([], own(currentThread));
                //@ close foreach([element], own(currentThread));
                //@ close initialized_growth::<T>(id.lft, currentThread, p, len, len + 1);
                //@ std::num::niche_types::UsizeNoHighBit_inv(r.buf.inner.cap);
                self.set_len(len + 1);
            }
            //@ assert *self |-> ?w;
            //@ open initialized_growth::<T>(id.lft, currentThread, p, len, len + 1);
            //@ assert array_at_lft(id.lft, p + len, 1, ?added);
            //@ join_initialized_segments(id.lft, p, len, 1, values, added);
            //@ foreach_append(values, added);
            //@ array_at_lft__to_u8s_at_lft_(p + w.len, cap - w.len);
            /*@ if std::mem::size_of::<T>() == 0 { open array_at_lft_::<u8>(id.lft, _, 0, _); } @*/
            //@ length_limit(p, w.len);
            //@ close parts_storage(currentThread, w.buf.inner.alloc, p, w.len, cap);
            //@ close Vec_own::<T, A>(currentThread, w);
        }
    }

    // specific extend for `TrustedLen` iterators, called both by the specializations
    // and internal places where resolving specialization makes compilation slower
    #[cfg(not(no_global_oom_handling))]
    fn extend_trusted(&mut self, iterator: impl iter::TrustedLen<Item = T>) {
        let (low, high) = iterator.size_hint();
        if let Some(additional) = high {
            debug_assert_eq!(
                low,
                additional,
                "TrustedLen iterator's size hint is not exact: {:?}",
                (low, high)
            );
            self.reserve(additional);
            let ptr = self.as_mut_ptr();
            let mut local_len = SetLenOnDrop::new(&mut self.len);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                iterator.for_each(move |element| {
                    ptr::write(ptr.add(local_len.current_len()), element);
                    // Since the loop executes user code which can panic we have to update
                    // the length every step to correctly drop what we've written.
                    // NB can't overflow since we would have had to alloc the address space
                    local_len.increment_len(1);
                });
            }
        } else {
            // Per TrustedLen contract a `None` upper bound means that the iterator length
            // truly exceeds usize::MAX, which would eventually lead to a capacity overflow anyway.
            // Since the other branch already panics eagerly (via `reserve()`) we do the same here.
            // This avoids additional codegen for a fallback code path which would eventually
            // panic anyway.
            panic!("capacity overflow");
        }
    }

    /// Creates a splicing iterator that replaces the specified range in the vector
    /// with the given `replace_with` iterator and yields the removed items.
    /// `replace_with` does not need to be the same length as `range`.
    ///
    /// `range` is removed even if the `Splice` iterator is not consumed before it is dropped.
    ///
    /// It is unspecified how many elements are removed from the vector
    /// if the `Splice` value is leaked.
    ///
    /// The input iterator `replace_with` is only consumed when the `Splice` value is dropped.
    ///
    /// This is optimal if:
    ///
    /// * The tail (elements in the vector after `range`) is empty,
    /// * or `replace_with` yields fewer or equal elements than `range`'s length
    /// * or the lower bound of its `size_hint()` is exact.
    ///
    /// Otherwise, a temporary vector is allocated and the tail is moved twice.
    ///
    /// # Panics
    ///
    /// Panics if the range has `start_bound > end_bound`, or, if the range is
    /// bounded on either end and past the length of the vector.
    ///
    /// # Examples
    ///
    /// ```
    /// let mut v = vec![1, 2, 3, 4];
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
    /// let mut v = vec![1, 5];
    /// let new = [2, 3, 4];
    /// v.splice(1..1, new);
    /// assert_eq!(v, [1, 2, 3, 4, 5]);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "vec_splice", since = "1.21.0")]
    pub fn splice<R, I>(&mut self, range: R, replace_with: I) -> Splice<'_, I::IntoIter, A>
    where
        A: AllocatorNightly,
        R: RangeBounds<usize>,
        I: IntoIterator<Item = T>,
    {
        Splice { drain: self.drain(range), replace_with: replace_with.into_iter() }
    }

    /// Creates an iterator which uses a closure to determine if an element in the range should be removed.
    ///
    /// If the closure returns `true`, the element is removed from the vector
    /// and yielded. If the closure returns `false`, or panics, the element
    /// remains in the vector and will not be yielded.
    ///
    /// Only elements that fall in the provided range are considered for extraction, but any elements
    /// after the range will still have to be moved if any element has been extracted.
    ///
    /// If the returned `ExtractIf` is not exhausted, e.g. because it is dropped without iterating
    /// or the iteration short-circuits, then the remaining elements will be retained.
    /// Use `extract_if().for_each(drop)` if you do not need the returned iterator,
    /// or [`retain_mut`] with a negated predicate if you also do not need to restrict the range.
    ///
    /// [`retain_mut`]: Vec::retain_mut
    ///
    /// Using this method is equivalent to the following code:
    ///
    /// ```
    /// # let some_predicate = |x: &mut i32| { *x % 2 == 1 };
    /// # let mut vec = vec![0, 1, 2, 3, 4, 5, 6];
    /// # let mut vec2 = vec.clone();
    /// # let range = 1..5;
    /// let mut i = range.start;
    /// let end_items = vec.len() - range.end;
    /// # let mut extracted = vec![];
    ///
    /// while i < vec.len() - end_items {
    ///     if some_predicate(&mut vec[i]) {
    ///         let val = vec.remove(i);
    ///         // your code here
    /// #         extracted.push(val);
    ///     } else {
    ///         i += 1;
    ///     }
    /// }
    ///
    /// # let extracted2: Vec<_> = vec2.extract_if(range, some_predicate).collect();
    /// # assert_eq!(vec, vec2);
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
    /// Splitting a vector into even and odd values, reusing the original vector:
    ///
    /// ```
    /// let mut numbers = vec![1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15];
    ///
    /// let evens = numbers.extract_if(.., |x| *x % 2 == 0).collect::<Vec<_>>();
    /// let odds = numbers;
    ///
    /// assert_eq!(evens, vec![2, 4, 6, 8, 14]);
    /// assert_eq!(odds, vec![1, 3, 5, 9, 11, 13, 15]);
    /// ```
    ///
    /// Using the range argument to only process a part of the vector:
    ///
    /// ```
    /// let mut items = vec![0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 2];
    /// let ones = items.extract_if(7.., |x| *x == 1).collect::<Vec<_>>();
    /// assert_eq!(items, vec![0, 0, 0, 0, 0, 0, 0, 2, 2, 2]);
    /// assert_eq!(ones.len(), 3);
    /// ```
    #[stable(feature = "extract_if", since = "1.87.0")]
    pub fn extract_if<F, R>(&mut self, range: R, filter: F) -> ExtractIf<'_, T, F, A>
    where
        A: AllocatorNightly,
        F: FnMut(&mut T) -> bool,
        R: RangeBounds<usize>,
    {
        ExtractIf::new(self, filter, range)
    }
}

/// Extend implementation that copies elements out of references before pushing them onto the Vec.
///
/// This implementation is specialized for slice iterators, where it uses [`copy_from_slice`] to
/// append the entire slice at once.
///
/// [`copy_from_slice`]: slice::copy_from_slice
#[cfg(not(no_global_oom_handling))]
#[stable(feature = "extend_ref", since = "1.2.0")]
impl<'a, T: Copy + 'a, A: Allocator> Extend<&'a T> for Vec<T, A> {
    fn extend<I: IntoIterator<Item = &'a T>>(&mut self, iter: I) {
        self.spec_extend(iter.into_iter())
    }

    #[inline]
    fn extend_one(&mut self, &item: &'a T) {
        self.push(item);
    }

    #[inline]
    fn extend_reserve(&mut self, additional: usize) {
        self.reserve(additional);
    }

    #[inline]
    unsafe fn extend_one_unchecked(&mut self, &item: &'a T) {
        // SAFETY: Our preconditions ensure the space has been reserved, and `extend_reserve` is implemented correctly.
        unsafe {
            let len = self.len();
            ptr::write(self.as_mut_ptr().add(len), item);
            self.set_len(len + 1);
        }
    }
}

/// Implements comparison of vectors, [lexicographically](Ord#lexicographical-comparison).
#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A1, A2> PartialOrd<Vec<T, A2>> for Vec<T, A1>
where
    T: PartialOrd,
    A1: Allocator,
    A2: Allocator,
{
    #[inline]
    fn partial_cmp(&self, other: &Vec<T, A2>) -> Option<Ordering> {
        PartialOrd::partial_cmp(&**self, &**other)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Eq, A: Allocator> Eq for Vec<T, A> {}

/// Implements ordering of vectors, [lexicographically](Ord#lexicographical-comparison).
#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Ord, A: Allocator> Ord for Vec<T, A> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        Ord::cmp(&**self, &**other)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_heap", issue = "79597")]
const unsafe impl<#[may_dangle] T: [const] Destruct, A: [const] Allocator + [const] Destruct> Drop
    for Vec<T, A>
{
    fn drop(&mut self) // Verify the Vec destructor
    //@ req thread_token(currentThread) &*& *self |-> ?v &*& Vec_own::<T, A>(currentThread, v);
    /*@
    ens thread_token(currentThread) &*& *self |-> ?w &*&
        <raw_vec::RawVec<T, A>>.own(currentThread, w.buf);
    @*/
    /*@
    safety_proof {
        open Vec_full_borrow_content::<T, A>(_t, self)();
        call();
        open_points_to(self);
        close_points_to(&(*self).buf);
        close usize_own(_t, (*self).len);
    }
    @*/
    {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            // use drop for [T]
            // use a raw slice to refer to the elements of the vector as weakest necessary type;
            // could avoid questions of validity in certain cases
            //@ into_raw_buffer(currentThread, v);
            //@ assert raw_vec::RawVec(currentThread, v.buf, ?id, ?p, ?cap);
            //@ raw_vec::RawVec_inv2::<T, A>();
            //@ assert foreach(?values, own::<T>(currentThread));
            //@ assert array_at_lft_(id.lft, p, cap, ?slots);
            //@ array_at_lft__split(p, v.len);
            //@ read_initialized_prefix(id.lft, p, v.len, values);
            let buf = self.as_mut_ptr();
            //@ assert *self |-> ?w;
            //@ open_points_to(self);
            let s = buf.cast_slice(self.len);
            //@ close_points_to(self);
            //@ close_points_to_slice_at_lft(s);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), id.lft);
            //@ let q = lifetime_token_trade(func_lft, 1/2, id.lft);
            //@ open_points_to_at_lft(s, q);
            //@ close <[T]>.own(currentThread, slice_of_elems(values));
            let result = drop_in_place_slice__VeriFast_wrapper(s);
            //@ close_points_to_at_lft_(s);
            //@ lifetime_token_trade_back(q, id.lft);
            //@ open_points_to_slice_at_lft_(s);
            //@ assert array_at_lft_(id.lft, p, v.len, ?dropped);
            //@ join_spare_segments(id.lft, p, v.len, cap - v.len, dropped, drop(v.len, slots));
            //@ raw_vec::RawVec_to_own(w.buf);
            result
        }
        // RawVec handles deallocation
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_const_unstable(feature = "const_default", issue = "143894")]
const impl<T> Default for Vec<T> {
    /// Creates an empty `Vec<T>`.
    ///
    /// The vector will not allocate until elements are pushed onto it.
    fn default() -> Vec<T> {
        Vec::new()
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: fmt::Debug, A: Allocator> fmt::Debug for Vec<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> AsRef<Vec<T, A>> for Vec<T, A> {
    fn as_ref(&self) -> &Vec<T, A> {
        self
    }
}

#[stable(feature = "vec_as_mut", since = "1.5.0")]
impl<T, A: Allocator> AsMut<Vec<T, A>> for Vec<T, A> {
    fn as_mut(&mut self) -> &mut Vec<T, A> {
        self
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T, A: Allocator> AsRef<[T]> for Vec<T, A> {
    fn as_ref(&self) -> &[T] {
        self
    }
}

#[stable(feature = "vec_as_mut", since = "1.5.0")]
impl<T, A: Allocator> AsMut<[T]> for Vec<T, A> {
    fn as_mut(&mut self) -> &mut [T] {
        self
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Clone> From<&[T]> for Vec<T> {
    /// Allocates a `Vec<T>` and fills it by cloning `s`'s items.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(Vec::from(&[1, 2, 3][..]), vec![1, 2, 3]);
    /// ```
    fn from(s: &[T]) -> Vec<T> {
        s.to_vec()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "vec_from_mut", since = "1.19.0")]
impl<T: Clone> From<&mut [T]> for Vec<T> {
    /// Allocates a `Vec<T>` and fills it by cloning `s`'s items.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(Vec::from(&mut [1, 2, 3][..]), vec![1, 2, 3]);
    /// ```
    fn from(s: &mut [T]) -> Vec<T> {
        s.to_vec()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "vec_from_array_ref", since = "1.74.0")]
impl<T: Clone, const N: usize> From<&[T; N]> for Vec<T> {
    /// Allocates a `Vec<T>` and fills it by cloning `s`'s items.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(Vec::from(&[1, 2, 3]), vec![1, 2, 3]);
    /// ```
    fn from(s: &[T; N]) -> Vec<T> {
        Self::from(s.as_slice())
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "vec_from_array_ref", since = "1.74.0")]
impl<T: Clone, const N: usize> From<&mut [T; N]> for Vec<T> {
    /// Allocates a `Vec<T>` and fills it by cloning `s`'s items.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(Vec::from(&mut [1, 2, 3]), vec![1, 2, 3]);
    /// ```
    fn from(s: &mut [T; N]) -> Vec<T> {
        Self::from(s.as_mut_slice())
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "vec_from_array", since = "1.44.0")]
impl<T, const N: usize> From<[T; N]> for Vec<T> {
    /// Allocates a `Vec<T>` and moves `s`'s items into it.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(Vec::from([1, 2, 3]), vec![1, 2, 3]);
    /// ```
    fn from(s: [T; N]) -> Vec<T> {
        <[T]>::into_vec(Box::new(s))
    }
}

#[stable(feature = "vec_from_cow_slice", since = "1.14.0")]
impl<'a, T> From<Cow<'a, [T]>> for Vec<T>
where
    [T]: ToOwned<Owned = Vec<T>>,
{
    /// Converts a clone-on-write slice into a vector.
    ///
    /// If `s` already owns a `Vec<T>`, it will be returned directly.
    /// If `s` is borrowing a slice, a new `Vec<T>` will be allocated and
    /// filled by cloning `s`'s items into it.
    ///
    /// # Examples
    ///
    /// ```
    /// # use std::borrow::Cow;
    /// let o: Cow<'_, [i32]> = Cow::Owned(vec![1, 2, 3]);
    /// let b: Cow<'_, [i32]> = Cow::Borrowed(&[1, 2, 3]);
    /// assert_eq!(Vec::from(o), Vec::from(b));
    /// ```
    fn from(s: Cow<'a, [T]>) -> Vec<T> {
        s.into_owned()
    }
}

#[stable(feature = "vec_from_box", since = "1.18.0")]
impl<T, A: Allocator> From<Box<[T], A>> for Vec<T, A> {
    /// Converts a boxed slice into a vector by transferring ownership of
    /// the existing heap allocation.
    ///
    /// # Examples
    ///
    /// ```
    /// let b: Box<[i32]> = vec![1, 2, 3].into_boxed_slice();
    /// assert_eq!(Vec::from(b), vec![1, 2, 3]);
    /// ```
    fn from(s: Box<[T], A>) -> Self {
        s.into_vec()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "box_from_vec", since = "1.20.0")]
impl<T, A: Allocator> From<Vec<T, A>> for Box<[T], A> {
    /// Converts a vector into a boxed slice.
    ///
    /// This is equivalent to [`Vec::into_boxed_slice`].
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(Box::from(vec![1, 2, 3]), vec![1, 2, 3].into_boxed_slice());
    /// ```
    fn from(v: Vec<T, A>) -> Self {
        v.into_boxed_slice()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl From<&str> for Vec<u8> {
    /// Allocates a `Vec<u8>` and fills it with a UTF-8 string.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(Vec::from("123"), vec![b'1', b'2', b'3']);
    /// ```
    fn from(s: &str) -> Vec<u8> {
        From::from(s.as_bytes())
    }
}

#[stable(feature = "array_try_from_vec", since = "1.48.0")]
#[rustc_const_unstable(feature = "const_convert", issue = "143773")]
const impl<T: [const] Destruct, A: [const] Allocator + [const] Destruct, const N: usize>
    TryFrom<Vec<T, A>> for [T; N]
{
    type Error = Vec<T, A>;

    /// Gets the entire contents of the `Vec<T>` as an array,
    /// if its size exactly matches that of the requested array.
    ///
    /// # Examples
    ///
    /// ```
    /// assert_eq!(vec![1, 2, 3].try_into(), Ok([1, 2, 3]));
    /// assert_eq!(<Vec<i32>>::new().try_into(), Ok([]));
    /// ```
    ///
    /// If the length doesn't match, the input comes back in `Err`:
    /// ```
    /// let r: Result<[i32; 4], _> = (0..10).collect::<Vec<_>>().try_into();
    /// assert_eq!(r, Err(vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9]));
    /// ```
    ///
    /// If you're fine with just getting a prefix of the `Vec<T>`,
    /// you can call [`.truncate(N)`](Vec::truncate) first.
    /// ```
    /// let mut v = String::from("hello world").into_bytes();
    /// v.sort();
    /// v.truncate(2);
    /// let [a, b]: [_; 2] = v.try_into().unwrap();
    /// assert_eq!(a, b' ');
    /// assert_eq!(b, b'd');
    /// ```
    fn try_from(mut vec: Vec<T, A>) -> Result<[T; N], Vec<T, A>> {
        if vec.len() != N {
            return Err(vec);
        }

        // SAFETY: `.set_len(0)` is always sound.
        unsafe { vec.set_len(0) };

        // SAFETY: A `Vec`'s pointer is always aligned properly, and
        // the alignment the array needs is the same as the items.
        // We checked earlier that we have sufficient items.
        // The items will not double-drop as the `set_len`
        // tells the `Vec` not to also drop them.
        let array = unsafe { ptr::read(vec.as_ptr() as *const [T; N]) };
        Ok(array)
    }
}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use core::alloc::Layout;
    use core::cell::Cell;
    use core::num::NonZero;

    use super::*;
    use crate::alloc::AllocError;

    // ---- Symbolic element shapes ----

    // Leave room in CBMC's signed pointer offsets for allocator growth.
    const MODEL_BYTES: usize = 1 << 47;

    // SAFETY: CBMC built-in array primitives provided by Kani's CBMC backend.
    unsafe extern "C" {
        fn __CPROVER_array_set(dst: *mut u8, value: u8);
        fn __CPROVER_array_copy(dst: *mut u8, src: *const u8);
    }

    trait Shape: Sized {
        fn with_marker(marker: u8) -> Self;
        fn has_marker(&self, marker: u8) -> bool;

        unsafe fn write_marker(slot: *mut Self, marker: u8) {
            // SAFETY: Caller guarantees `slot` is valid for aligned writes of `Self`.
            unsafe { slot.write(Self::with_marker(marker)) };
        }

        unsafe fn write_uninit(slot: *mut Self) {
            // SAFETY: Caller guarantees `slot` is valid for aligned writes of `MaybeUninit<Self>`.
            unsafe { slot.cast::<MaybeUninit<Self>>().write(MaybeUninit::uninit()) };
        }
    }

    macro_rules! impl_padded_u8_shape {
        ($($ty:ty),+ $(,)?) => {
            $(
                impl Shape for $ty {
                    fn with_marker(marker: u8) -> Self {
                        Self(marker)
                    }

                    fn has_marker(&self, marker: u8) -> bool {
                        self.0 == marker
                    }

                    // Only the single `u8` payload field determines initialization; writing only
                    // field `.0` prevents CBMC from modeling padding bytes as symbolic updates.
                    unsafe fn write_marker(slot: *mut Self, marker: u8) {
                        // SAFETY: Caller guarantees `slot` is valid for aligned writes of `Self`.
                        unsafe { (&raw mut (*slot).0).write(marker) };
                    }

                    unsafe fn write_uninit(slot: *mut Self) {
                        // SAFETY: Caller guarantees `slot` is valid for aligned writes of `Self`.
                        unsafe {
                            (&raw mut (*slot).0).cast::<MaybeUninit<u8>>().write(MaybeUninit::uninit());
                        }
                    }
                }
            )+
        };
    }

    macro_rules! impl_zst_shape {
        ($($ty:ty => $ctor:expr),+ $(,)?) => {
            $(
                impl Shape for $ty {
                    fn with_marker(_: u8) -> Self {
                        $ctor
                    }

                    fn has_marker(&self, _: u8) -> bool {
                        true
                    }
                }
            )+
        };
    }

    impl Shape for u8 {
        fn with_marker(marker: u8) -> Self {
            marker
        }

        fn has_marker(&self, marker: u8) -> bool {
            *self == marker
        }
    }

    impl Shape for u32 {
        fn with_marker(marker: u8) -> Self {
            u32::from(marker)
        }

        fn has_marker(&self, marker: u8) -> bool {
            *self == u32::from(marker)
        }
    }

    impl Shape for NonZero<u8> {
        fn with_marker(marker: u8) -> Self {
            NonZero::new(marker).unwrap()
        }

        fn has_marker(&self, marker: u8) -> bool {
            self.get() == marker
        }
    }

    #[derive(Clone, Copy)]
    #[repr(C)]
    struct PaddedNiche {
        niche: NonZero<u8>,
        value: u32,
    }

    impl Shape for PaddedNiche {
        fn with_marker(marker: u8) -> Self {
            Self { niche: NonZero::new(1).unwrap(), value: u32::from(marker) }
        }

        fn has_marker(&self, marker: u8) -> bool {
            self.niche.get() == 1 && self.value == u32::from(marker)
        }

        // Write live fields directly so CBMC does not model the 3 padding bytes as symbolic updates.
        unsafe fn write_marker(slot: *mut Self, marker: u8) {
            // SAFETY: Caller guarantees `slot` is valid for aligned writes of `PaddedNiche`.
            unsafe {
                (&raw mut (*slot).niche).write(NonZero::new(1).unwrap());
                (&raw mut (*slot).value).write(u32::from(marker));
            }
        }

        unsafe fn write_uninit(slot: *mut Self) {
            // SAFETY: Caller guarantees `slot` is valid for aligned writes of `PaddedNiche`.
            unsafe {
                (&raw mut (*slot).niche).cast::<MaybeUninit<u8>>().write(MaybeUninit::uninit());
            }
        }
    }

    #[derive(Clone, Copy)]
    struct NonPow2([u8; 3]);

    impl Shape for NonPow2 {
        fn with_marker(marker: u8) -> Self {
            Self([marker, 1, 1])
        }

        fn has_marker(&self, marker: u8) -> bool {
            // `marker >= 2` while every other byte in `allocated_parts` is `1`, so checking
            // byte 0 catches any stride/offset error without tripling stride-3 CBMC byte-extracts.
            self.0[0] == marker
        }

        // `allocated_parts` initializes the buffer with 1-bytes; update only byte 0 so CBMC
        // avoids multi-byte unaligned updates at non-power-of-two strides.
        unsafe fn write_marker(slot: *mut Self, marker: u8) {
            // SAFETY: Caller guarantees `slot` is valid for aligned writes of `NonPow2`.
            unsafe { (&raw mut (*slot).0[0]).write(marker) };
        }

        unsafe fn write_uninit(slot: *mut Self) {
            // SAFETY: Caller guarantees `slot` is valid for aligned writes of `NonPow2`.
            unsafe {
                (&raw mut (*slot).0[0]).cast::<MaybeUninit<u8>>().write(MaybeUninit::uninit());
            }
        }
    }

    #[derive(Clone, Copy)]
    #[repr(align(16))]
    struct OverAligned(u8);

    #[repr(align(2048))]
    #[derive(Clone, Copy)]
    struct LargeElem(u8);

    const _: () = {
        assert!(mem::size_of::<LargeElem>() == 2048);
        assert!(mem::align_of::<LargeElem>() == 2048);
    };

    impl_padded_u8_shape!(OverAligned, LargeElem);

    #[derive(Clone, Copy)]
    #[repr(align(16))]
    struct AlignedZst;

    impl_zst_shape!(() => (), AlignedZst => Self);

    struct DropTracker(u8);

    impl Clone for DropTracker {
        fn clone(&self) -> Self {
            Self(self.0)
        }
    }

    impl Drop for DropTracker {
        fn drop(&mut self) {
            bump_element_drops();
        }
    }

    impl Shape for DropTracker {
        fn with_marker(marker: u8) -> Self {
            Self(marker)
        }

        fn has_marker(&self, marker: u8) -> bool {
            self.0 == marker
        }
    }

    impl<T: Shape + Copy, const N: usize> Shape for [T; N] {
        fn with_marker(marker: u8) -> Self {
            [T::with_marker(marker); N]
        }

        fn has_marker(&self, marker: u8) -> bool {
            self.first().is_none_or(|item| item.has_marker(marker))
        }

        unsafe fn write_marker(slot: *mut Self, marker: u8) {
            let base = slot.cast::<T>();
            for i in 0..N {
                // SAFETY: `slot` points to `[T; N]`, so `base.add(i)` is valid for `i < N`.
                unsafe { T::write_marker(base.add(i), marker) };
            }
        }

        unsafe fn write_uninit(slot: *mut Self) {
            if N > 0 {
                // SAFETY: `slot` points to `[T; N]` with `N > 0`, so element 0 is valid for writes.
                unsafe { T::write_uninit(slot.cast::<T>()) };
            }
        }
    }

    // ---- Counters, tracking allocators, and contract predicates ----

    // Contract instrumentation can start these statics at arbitrary values.
    // Record changes with wrapping arithmetic so initial values can be any `usize`/`u32`.
    static mut ELEMENT_DROPS: usize = 41;
    static mut ALLOCATOR_DROPS: usize = 73;
    static mut DEALLOCATIONS: usize = 101;
    static mut DEALLOCATED_BYTES: usize = 127;
    static mut DROPPED_TAG: u32 = 137;
    static mut TRACKED_BASE: *mut u8 = ptr::without_provenance_mut(0x557);

    const OBSERVATION_OFF: *mut usize = ptr::without_provenance_mut(0x151);
    const OBSERVATION_ARMED: *mut usize = ptr::without_provenance_mut(0x253);
    static mut OBSERVED_LEN: *mut usize = OBSERVATION_OFF;
    static mut EXTENSION_WITNESS: usize = usize::MAX;

    #[derive(Clone, Copy)]
    struct CloneFrame {
        length: *mut usize,
        destination: *mut [MaybeUninit<DropTracker>],
        witness: usize,
        expected: u8,
    }

    static mut CLONE_FRAME: CloneFrame = CloneFrame {
        length: ptr::without_provenance_mut(0x357),
        destination: ptr::slice_from_raw_parts_mut(ptr::without_provenance_mut(0x459), 1),
        witness: 151,
        expected: 173,
    };

    fn drops() -> usize {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe { ELEMENT_DROPS }
    }

    fn bump_element_drops() {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe { ELEMENT_DROPS = ELEMENT_DROPS.wrapping_add(1) };
    }

    fn note_deallocation(layout: Layout) {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe {
            DEALLOCATIONS = DEALLOCATIONS.wrapping_add(1);
            DEALLOCATED_BYTES = layout.size();
        }
    }

    fn note_allocator_drop(tag: u32) {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe {
            ALLOCATOR_DROPS = ALLOCATOR_DROPS.wrapping_add(1);
            DROPPED_TAG = tag;
        }
    }

    fn set_tracked_base(ptr: *mut u8) {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe { TRACKED_BASE = ptr };
    }

    fn tracked_base<T>() -> *mut T {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe { TRACKED_BASE }.cast::<T>()
    }

    fn set_extension_witness(index: usize) {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe { EXTENSION_WITNESS = index };
    }

    fn set_clone_frame(frame: CloneFrame) {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe { CLONE_FRAME = frame };
    }

    fn clone_frame() -> CloneFrame {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe { CLONE_FRAME }
    }

    #[derive(Clone, Copy)]
    struct AllocSnapshot {
        allocator_drops: usize,
        deallocations: usize,
    }

    impl AllocSnapshot {
        fn capture() -> Self {
            // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
            unsafe { Self { allocator_drops: ALLOCATOR_DROPS, deallocations: DEALLOCATIONS } }
        }

        fn assert_allocator_unchanged(&self) {
            // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
            assert_eq!(unsafe { ALLOCATOR_DROPS }, self.allocator_drops);
        }

        fn assert_deallocated(&self, expected_bytes: usize) {
            // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
            unsafe {
                assert_eq!(
                    DEALLOCATIONS,
                    self.deallocations.wrapping_add(usize::from(expected_bytes > 0))
                );
                if expected_bytes > 0 {
                    assert_eq!(DEALLOCATED_BYTES, expected_bytes);
                }
            }
        }

        fn assert_allocator_dropped(&self, expected_tag: u32) {
            // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
            unsafe {
                assert_eq!(ALLOCATOR_DROPS, self.allocator_drops.wrapping_add(1));
                assert_eq!(DROPPED_TAG, expected_tag);
            }
        }

        fn assert_drop_alloc_released(&self, expected_tag: u32, expected_bytes: usize) {
            self.assert_allocator_dropped(expected_tag);
            self.assert_deallocated(expected_bytes);
        }
    }

    /// Documented `Vec` raw-parts layout and initialized-prefix preconditions expressible in Kani.
    /// Allocator provenance, fitting layout, and unique ownership transfer remain caller
    /// obligations verified separately by the VeriFast proof.
    pub(super) fn vec_parts_valid<T>(ptr: *mut T, length: usize, capacity: usize) -> bool {
        length <= capacity
            && mem::size_of::<T>()
                .checked_mul(capacity)
                .is_some_and(|size| size <= isize::MAX as usize)
            && ptr.is_aligned()
            && (T::IS_ZST
                || capacity == 0
                || (ub_checks::can_write(ptr::slice_from_raw_parts_mut(ptr, capacity)) && {
                    let bytes = ptr.cast::<u8>();
                    !ub_checks::same_allocation(bytes, bytes.wrapping_sub(1))
                }))
            && (length == 0
                || ub_checks::can_dereference(ptr::slice_from_raw_parts(ptr.cast_const(), length)))
    }

    pub(super) fn observe_set_len_on_drop(len: &mut usize) {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe {
            if OBSERVED_LEN == OBSERVATION_ARMED {
                OBSERVED_LEN = ptr::from_mut(len);
            }
        }
    }

    fn arm_len_observation() {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe { OBSERVED_LEN = OBSERVATION_ARMED };
    }

    fn finish_len_observation() -> *mut usize {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        let len = unsafe { OBSERVED_LEN };
        assert_ne!(len, OBSERVATION_ARMED);
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe { OBSERVED_LEN = OBSERVATION_OFF };
        len
    }

    // Capture the frame address without advancing the guard's length.
    pub(super) fn observe_guard(guard: &mut SetLenOnDrop<'_>) -> *mut usize {
        arm_len_observation();
        guard.increment_len(0);
        finish_len_observation()
    }

    pub(super) fn extension_witness() -> usize {
        // SAFETY: Kani verifies each harness single-threaded and takes no references to statics.
        unsafe { EXTENSION_WITNESS }
    }

    trait ObserveClone: Sized {
        unsafe fn matches(ptr: *const Self, item: &Self) -> bool;
    }

    impl<T> ObserveClone for T {
        default unsafe fn matches(_: *const T, _: &T) -> bool {
            true
        }
    }

    impl ObserveClone for u8 {
        unsafe fn matches(ptr: *const u8, item: &u8) -> bool {
            // SAFETY: Caller guarantees `ptr` points to an initialized `u8`.
            unsafe { *ptr == *item }
        }
    }

    impl ObserveClone for DropTracker {
        unsafe fn matches(ptr: *const DropTracker, item: &DropTracker) -> bool {
            // SAFETY: Caller guarantees `ptr` points to an initialized `DropTracker`.
            unsafe { (*ptr).0 == item.0 }
        }
    }

    pub(super) unsafe fn matches_extension<T>(ptr: *const T, item: &T) -> bool {
        // SAFETY: Preconditions are upheld by the caller.
        unsafe { T::matches(ptr, item) }
    }

    struct DropAlloc(u32);

    // SAFETY: `DropAlloc` delegates all allocation and deallocation directly to `Global`.
    unsafe impl Allocator for DropAlloc {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            Global.allocate(layout)
        }

        unsafe fn deallocate(&self, memory: NonNull<u8>, layout: Layout) {
            note_deallocation(layout);
            // SAFETY: Caller upholds the `Allocator::deallocate` contract for `Global`.
            unsafe { Global.deallocate(memory, layout) };
        }
    }

    impl Drop for DropAlloc {
        fn drop(&mut self) {
            note_allocator_drop(self.0);
        }
    }

    // Records the live allocation base across allocate/grow/shrink so `loop_modifies`
    // in `extend_trusted` can name the post-reserve destination slice without stubs.
    #[derive(Clone, Copy, Default)]
    struct TrackAlloc;

    // SAFETY: `TrackAlloc` delegates allocation, deallocation, growth, and shrinking to `Global`
    // while recording the latest non-empty base pointer.
    unsafe impl Allocator for TrackAlloc {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            let memory = Global.allocate(layout)?;
            if layout.size() > 0 {
                set_tracked_base(memory.cast::<u8>().as_ptr());
            }
            Ok(memory)
        }

        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            // SAFETY: Caller upholds the `Allocator::deallocate` contract for `Global`.
            unsafe { Global.deallocate(ptr, layout) };
        }

        unsafe fn grow(
            &self,
            ptr: NonNull<u8>,
            old_layout: Layout,
            new_layout: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            assert!(new_layout.size() >= old_layout.size());
            if old_layout.size() == 0 {
                return self.allocate(new_layout);
            }
            // Use `__CPROVER_array_copy` instead of `__rust_realloc`'s `memcpy` so CBMC
            // `--json-ui` does not expand partial `ARRAY_REPLACE` traces on symbolic multi-GB
            // reallocations into a concrete JSON array (`std::bad_alloc`).
            let memory = self.allocate(new_layout)?;
            // SAFETY: `memory` is freshly allocated with at least `old_layout.size()` bytes and
            // does not overlap `ptr`; `ptr` is valid for `old_layout` and freed immediately after.
            unsafe {
                __CPROVER_array_copy(memory.cast::<u8>().as_ptr(), ptr.as_ptr());
                self.deallocate(ptr, old_layout);
            }
            Ok(memory)
        }

        unsafe fn shrink(
            &self,
            ptr: NonNull<u8>,
            old_layout: Layout,
            new_layout: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            // SAFETY: Caller upholds the `Allocator::shrink` contract for `Global`.
            let memory = unsafe { Global.shrink(ptr, old_layout, new_layout)? };
            if new_layout.size() > 0 {
                set_tracked_base(memory.cast::<u8>().as_ptr());
            }
            Ok(memory)
        }
    }

    #[derive(Clone, Copy)]
    struct Block {
        ptr: NonNull<u8>,
        requested: Layout,
        actual: Layout,
    }

    // This allocator can own one nonempty block per instance.
    #[derive(Default)]
    struct OverAlloc(Cell<Option<Block>>);

    impl OverAlloc {
        fn with_padding(layout: Layout) -> Result<Layout, AllocError> {
            let size = layout.size().checked_add(layout.align()).ok_or(AllocError)?;
            Layout::from_size_align(size, layout.align()).map_err(|_| AllocError)
        }

        fn fitting(&self, ptr: NonNull<u8>, layout: Layout) -> Block {
            let block = self.0.get().unwrap();
            assert_eq!(block.ptr, ptr);
            assert_eq!(block.requested.align(), layout.align());
            assert!(block.requested.size() <= layout.size());
            assert!(layout.size() <= block.actual.size());
            block
        }
    }

    // SAFETY: `OverAlloc` allocates oversized blocks from `Global` with matching alignment and
    // validates fitting layouts on deallocation and shrinking before forwarding the actual layout.
    unsafe impl Allocator for OverAlloc {
        fn allocate(&self, requested: Layout) -> Result<NonNull<[u8]>, AllocError> {
            if requested.size() == 0 {
                return Global.allocate(requested);
            }
            if self.0.get().is_some() {
                return Err(AllocError);
            }
            let actual = Self::with_padding(requested)?;
            let memory = Global.allocate(actual)?;
            self.0.set(Some(Block { ptr: memory.cast(), requested, actual }));
            Ok(memory)
        }

        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            if layout.size() > 0 {
                let block = self.fitting(ptr, layout);
                self.0.set(None);
                note_deallocation(layout);
                // SAFETY: `ptr` was allocated from `Global` with `block.actual`.
                unsafe { Global.deallocate(ptr, block.actual) };
            }
        }

        unsafe fn shrink(
            &self,
            ptr: NonNull<u8>,
            old: Layout,
            requested: Layout,
        ) -> Result<NonNull<[u8]>, AllocError> {
            if old.size() == 0 {
                return self.allocate(requested);
            }
            let block = self.fitting(ptr, old);
            if requested.size() == 0 {
                // SAFETY: `ptr` and `old` fit the live block verified above.
                unsafe { self.deallocate(ptr, old) };
                return Global.allocate(requested);
            }
            let excess = Self::with_padding(requested)?.size();
            let size = cmp::min(excess, block.actual.size());
            let actual =
                Layout::from_size_align(size, requested.align()).map_err(|_| AllocError)?;
            // SAFETY: `ptr` was allocated with `block.actual` and `actual.size() <= block.actual.size()`.
            let memory = unsafe { Global.shrink(ptr, block.actual, actual)? };
            self.0.set(Some(Block { ptr: memory.cast(), requested, actual }));
            Ok(memory)
        }
    }

    // ---- Symbolic Vec builders, common assertions, and harness macros ----

    #[derive(Clone, Copy)]
    struct Marker {
        index: usize,
        value: u8,
    }

    impl Marker {
        fn into_subslice(self, range: Range<usize>) -> Option<Self> {
            (range.start <= self.index && self.index < range.end)
                .then(|| Self { index: self.index - range.start, value: self.value })
        }
    }

    fn symbolic_marker() -> u8 {
        kani::any_where(|value| *value >= 2)
    }

    fn slot(len: usize) -> usize {
        kani::any_where(|index| *index < len || (len == 0 && *index == 0))
    }

    fn capacity_limit<T>() -> usize {
        if T::IS_ZST { usize::MAX } else { MODEL_BYTES / mem::size_of::<T>() }
    }

    fn symbolic_capacity<T>() -> usize {
        kani::any_where(|cap| *cap <= capacity_limit::<T>())
    }

    // Keep CBMC's cover traces small while checking safety across the full model.
    fn small_witness<T>(cap: usize) -> bool {
        T::IS_ZST || cap <= 4 || (cap <= 256 && cap * mem::size_of::<T>() <= 4096)
    }

    fn check_reserve_size<T>(len: usize, additional: usize) {
        let limit = capacity_limit::<T>();
        kani::assume(additional <= limit - len);
    }

    fn allocated_parts<T: Shape, A: Allocator>(
        alloc: &A,
        cap: usize,
        len: usize,
    ) -> (NonNull<T>, Option<Marker>) {
        let storage: NonNull<T> = if T::IS_ZST || cap == 0 {
            NonNull::dangling()
        } else {
            let layout = Layout::array::<T>(cap).unwrap();
            alloc.allocate(layout).unwrap().cast()
        };
        // The all-1 representation is valid for every element shape used here.
        // Initialize the model allocation in one operation, then make a symbolic spare slot uninitialized.
        let ptr = storage.as_ptr();
        if !T::IS_ZST && len > 0 {
            // SAFETY: `storage` points to a live allocation of `cap >= len > 0` elements.
            unsafe { __CPROVER_array_set(ptr.cast::<u8>(), 1) };
        }
        if !T::IS_ZST && len < cap {
            let spare = len + slot(cap - len);
            // SAFETY: `spare < cap` is within the live allocation and aligned for `T`.
            unsafe { T::write_uninit(ptr.add(spare)) };
        }
        let marker = if len > 0 {
            let marker = Marker { index: slot(len), value: symbolic_marker() };
            // SAFETY: `marker.index < len <= cap`, so the target slot is in-bounds and aligned.
            unsafe { T::write_marker(ptr.add(marker.index), marker.value) };
            Some(marker)
        } else {
            None
        };
        (storage, marker)
    }

    fn vector<T: Shape, A: Allocator>(
        alloc: A,
        cap: usize,
        len: usize,
    ) -> (Vec<T, A>, Option<Marker>) {
        let (ptr, marker) = allocated_parts(&alloc, cap, len);
        // SAFETY: `ptr` was allocated from `alloc` with capacity `cap` (or dangling for ZST/empty).
        let buf = unsafe { RawVec::from_nonnull_in(ptr, cap, alloc) };
        (Vec { buf, len }, marker)
    }

    fn arbitrary_vec<T: Shape, A: Allocator>(alloc: A) -> (Vec<T, A>, Option<Marker>) {
        let cap = symbolic_capacity::<T>();
        let len = kani::any_where(|len| *len <= cap);
        vector(alloc, cap, len)
    }

    fn arbitrary_nonempty_vec<T: Shape>() -> (Vec<T>, Marker) {
        let cap = symbolic_capacity::<T>();
        let len = kani::any_where(|len| 0 < *len && *len <= cap);
        let (vec, marker) = vector::<T, _>(Global, cap, len);
        (vec, marker.unwrap())
    }

    fn assert_parts<T, A: Allocator>(vec: &Vec<T, A>, ptr: *const T, len: usize, cap: usize) {
        assert_eq!(vec.as_ptr(), ptr);
        assert_eq!(vec.len(), len);
        assert_eq!(vec.capacity(), if T::IS_ZST { usize::MAX } else { cap });
    }

    fn check_marker<T: Shape>(items: &[T], marker: Option<Marker>) {
        if let Some(Marker { index, value }) = marker {
            assert!(items[index].has_marker(value));
        }
    }

    fn free_parts<T, A: Allocator>(ptr: NonNull<T>, cap: usize, alloc: &A) {
        if cap > 0 && !T::IS_ZST {
            // SAFETY: Caller hands back a live allocation created with `Layout::array::<T>(cap)`.
            unsafe { alloc.deallocate(ptr.cast(), Layout::array::<T>(cap).unwrap()) };
        }
    }

    fn finish<T, A: Allocator>(vec: Vec<T, A>) {
        // Drop of an arbitrary-length slice of drop-bearing values is proved by VeriFast.
        if mem::needs_drop::<T>() {
            let (ptr, _, cap, alloc) = vec.into_parts_with_allocator();
            free_parts(ptr, cap, &alloc);
        } else {
            drop(vec);
        }
    }

    fn finish_drop_alloc<T>(vec: Vec<T, DropAlloc>) {
        let expected_bytes = vec.capacity() * mem::size_of::<T>();
        let expected_tag = vec.allocator().0;
        let before = AllocSnapshot::capture();
        finish(vec);
        before.assert_drop_alloc_released(expected_tag, expected_bytes);
    }

    fn finish_over_alloc<T>(vec: Vec<T, OverAlloc>) {
        let expected_bytes = vec.capacity() * mem::size_of::<T>();
        let before = AllocSnapshot::capture();
        if expected_bytes > 0 {
            let block = vec.allocator().0.get().unwrap();
            assert!(block.actual.size() > block.requested.size());
            assert!(expected_bytes <= block.actual.size());
        }
        finish(vec);
        before.assert_deallocated(expected_bytes);
    }

    macro_rules! for_shapes {
        ($check:ident; $($name:ident: $ty:ty),+ $(,)?) => {
            $(
                #[kani::proof]
                fn $name() {
                    $check::<$ty>();
                }
            )+
        };
        ($check:ident $args:tt; $($name:ident: $ty:ty),+ $(,)?) => {
            $(
                #[kani::proof]
                fn $name() {
                    $check::<$ty>$args;
                }
            )+
        };
    }

    // ---- Contract proofs: raw-parts construction, set_len, spare parts, append ----

    macro_rules! construct {
        (from_raw_parts, $ptr:expr, $len:expr, $cap:expr, $alloc:expr) => {
            Vec::from_raw_parts($ptr.as_ptr(), $len, $cap)
        };
        (from_parts, $ptr:expr, $len:expr, $cap:expr, $alloc:expr) => {
            Vec::from_parts($ptr, $len, $cap)
        };
        (from_raw_parts_in, $ptr:expr, $len:expr, $cap:expr, $alloc:expr) => {
            Vec::from_raw_parts_in($ptr.as_ptr(), $len, $cap, $alloc)
        };
        (from_parts_in, $ptr:expr, $len:expr, $cap:expr, $alloc:expr) => {
            Vec::from_parts_in($ptr, $len, $cap, $alloc)
        };
    }

    macro_rules! constructor_proof {
        ($name:ident, $method:ident, $ty:ty) => {
            constructor_proof!(@impl $name, $method, $ty, Global, Global, finish);
        };
        ($name:ident, $method:ident, $ty:ty, DropAlloc) => {
            constructor_proof!(
                @impl $name, $method, $ty, DropAlloc, DropAlloc(kani::any()), finish_drop_alloc
            );
        };
        ($name:ident, $method:ident, $ty:ty, OverAlloc) => {
            constructor_proof!(
                @impl $name, $method, $ty, OverAlloc, OverAlloc::default(), finish_over_alloc
            );
        };
        (@impl $name:ident, $method:ident, $ty:ty, $allocator:ty, $alloc:expr, $finish:ident) => {
            #[kani::proof_for_contract(Vec::<$ty, $allocator>::$method)]
            fn $name() {
                let alloc = $alloc;
                let cap = symbolic_capacity::<$ty>();
                let len = kani::any_where(|len| *len <= cap);
                let (ptr, marker) = allocated_parts::<$ty, _>(&alloc, cap, len);

                kani::cover(
                    small_witness::<$ty>(cap) && (len == 0 && cap > 0),
                    "empty value with reserved slots",
                );
                kani::cover(
                    small_witness::<$ty>(cap) && (len > 0 && len == cap),
                    "initialized through supplied capacity",
                );
                kani::cover(
                    small_witness::<$ty>(cap) && (len > 0 && len < cap),
                    "initialized prefix followed by spare slots",
                );

                let before = drops();
                // SAFETY: `allocated_parts` produces a valid allocation from `alloc` with `len`
                // initialized elements and capacity `cap <= isize::MAX / size_of::<T>()`.
                let vec = unsafe { construct!($method, ptr, len, cap, alloc) };
                assert_parts(&vec, ptr.as_ptr(), len, cap);
                check_marker(vec.as_slice(), marker);
                assert_eq!(drops(), before);
                $finish(vec);
            }
        };
    }

    constructor_proof!(verify_vec_from_raw_parts_u8, from_raw_parts, u8);
    constructor_proof!(verify_vec_from_raw_parts_niche, from_raw_parts, NonZero<u8>);
    constructor_proof!(verify_vec_from_raw_parts_aligned, from_raw_parts, OverAligned);
    constructor_proof!(verify_vec_from_parts_u32, from_parts, u32);
    constructor_proof!(verify_vec_from_parts_large, from_parts, LargeElem);
    constructor_proof!(verify_vec_from_parts_unit, from_parts, ());
    constructor_proof!(verify_vec_from_raw_parts_in_padded, from_raw_parts_in, PaddedNiche);
    constructor_proof!(verify_vec_from_raw_parts_in_fitting, from_raw_parts_in, u8, OverAlloc);
    constructor_proof!(verify_vec_from_parts_in_non_pow2, from_parts_in, NonPow2);
    constructor_proof!(verify_vec_from_parts_in_aligned_zst, from_parts_in, AlignedZst, DropAlloc);
    constructor_proof!(
        verify_vec_from_parts_in_drop_tracker,
        from_parts_in,
        DropTracker,
        DropAlloc
    );
    constructor_proof!(verify_vec_from_parts_in_fitting, from_parts_in, OverAligned, OverAlloc);

    #[kani::proof_for_contract(Vec::<u32>::set_len)]
    fn verify_vec_set_len_initialized() {
        let cap = symbolic_capacity::<u32>();
        let initialized = kani::any_where(|n| *n <= cap);
        let (mut vec, marker) = vector::<u32, _>(Global, cap, initialized);
        let old_len = kani::any_where(|n| *n <= initialized);
        let new_len = kani::any_where(|n| *n <= initialized);
        vec.len = old_len;
        let ptr = vec.as_ptr();
        kani::cover(
            small_witness::<u32>(cap) && new_len > old_len,
            "expose a previously initialized suffix",
        );
        kani::cover(
            small_witness::<u32>(cap) && new_len < old_len,
            "shorten the initialized prefix",
        );
        kani::cover(
            small_witness::<u32>(cap) && (new_len == old_len && new_len > 0),
            "retain a nonempty prefix",
        );
        // SAFETY: `new_len <= initialized <= cap`, so `old_len..new_len` is initialized.
        unsafe { vec.set_len(new_len) };
        assert_parts(&vec, ptr, new_len, cap);
        check_marker(&vec, marker.filter(|m| m.index < new_len));
    }

    #[kani::proof_for_contract(Vec::<NonPow2>::split_at_spare_mut_with_len)]
    fn verify_vec_split_at_spare_mut_with_len_parts() {
        let (mut vec, marker) = arbitrary_vec::<NonPow2, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let len_ptr = &raw const vec.len;

        kani::cover(
            small_witness::<NonPow2>(cap) && (len == 0 && cap > 0),
            "all reserved storage is spare",
        );
        kani::cover(
            small_witness::<NonPow2>(cap) && (len > 0 && cap == len),
            "the initialized slice reaches the allocation end",
        );
        kani::cover(
            small_witness::<NonPow2>(cap) && (0 < len && len < cap),
            "the two slices meet inside the allocation",
        );

        // SAFETY: The returned `&mut usize` length reference is only read and never mutated.
        let (prefix, spare, length) = unsafe { vec.split_at_spare_mut_with_len() };
        assert_eq!(&raw const *length, len_ptr);
        assert_eq!(*length, len);
        assert_eq!(prefix.as_ptr(), ptr);
        assert_eq!(prefix.len(), len);
        assert_eq!(spare.as_ptr(), ptr.wrapping_add(len).cast());
        assert_eq!(spare.len(), cap - len);
        check_marker(prefix, marker);
    }

    fn append_proof<A: Allocator + Copy, const RESERVE: bool>(
        alloc: A,
        call: impl FnOnce(&mut Vec<u8, A>, &Vec<u8, A>),
    ) {
        let (mut dst, old_marker) = arbitrary_vec::<u8, _>(alloc);
        let (mut src, new_marker) = arbitrary_vec::<u8, _>(alloc);
        let (ptr, len, cap) = (dst.as_ptr(), dst.len(), dst.capacity());
        let (count, source_cap) = (src.len(), src.capacity());
        if RESERVE {
            check_reserve_size::<u8>(len, count);
        } else {
            kani::assume(count <= cap - len);
        }
        kani::cover(
            small_witness::<u8>(cap) && small_witness::<u8>(source_cap) && count == 0,
            "empty source",
        );
        kani::cover(
            small_witness::<u8>(cap)
                && small_witness::<u8>(source_cap)
                && (count > 0 && count <= cap - len),
            "copy fits the original allocation",
        );

        call(&mut dst, &src);
        assert_eq!(dst.len(), len + count);
        assert!(dst.capacity() >= dst.len());
        if count <= cap - len {
            assert_parts(&dst, ptr, len + count, cap);
        }
        check_marker(&dst[..len], old_marker);
        check_marker(&dst[len..], new_marker);
        src.len = 0;
    }

    #[kani::proof]
    fn verify_vec_append_elements_copy() {
        append_proof::<_, true>(TrackAlloc, |dst, src| {
            let cap = dst.capacity();
            kani::cover(
                small_witness::<u8>(cap)
                    && small_witness::<u8>(src.capacity())
                    && (src.len() > cap - dst.len() && cap > 0),
                "nonempty allocation must grow",
            );
            // SAFETY: `src` is a distinct live allocation whose initialized slice is valid for reads.
            unsafe { dst.append_elements(src.as_slice()) };
        });
    }

    #[kani::proof_for_contract(Vec::<u8>::append_elements_unreserved)]
    fn verify_vec_append_elements_unreserved_copy() {
        append_proof::<_, false>(Global, |dst, src| {
            // SAFETY: `append_proof::<_, false>` guarantees `src.len() <= dst.capacity() - dst.len()`
            // and `src` is a distinct live allocation.
            unsafe { dst.append_elements_unreserved(src.as_slice()) };
        });
    }

    // ---- Deconstruction, slices, pointers, and leaking ----

    fn disassemble<T: Shape, A: Allocator>(
        alloc: A,
        take: impl FnOnce(Vec<T, A>) -> (NonNull<T>, usize, usize, A),
        release: impl FnOnce(NonNull<T>, usize, A),
    ) {
        let (vec, marker) = arbitrary_vec::<T, _>(alloc);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let before = drops();

        kani::cover(
            small_witness::<T>(cap) && (len == 0 && cap > 0),
            "transfer an allocation without elements",
        );
        kani::cover(
            small_witness::<T>(cap) && (len > 0 && len == cap),
            "transfer a full allocation",
        );
        kani::cover(
            small_witness::<T>(cap) && (0 < len && len < cap),
            "transfer elements and spare capacity",
        );

        let (returned_ptr, returned_len, returned_cap, alloc) = take(vec);
        assert_eq!(returned_ptr.as_ptr().cast_const(), ptr);
        assert_eq!(returned_len, len);
        assert_eq!(returned_cap, cap);
        // SAFETY: `returned_ptr` owns `len` initialized `T` elements transferred out of `vec`.
        check_marker(unsafe { slice::from_raw_parts(returned_ptr.as_ptr(), len) }, marker);
        assert_eq!(drops(), before);
        release(returned_ptr, cap, alloc);
    }

    #[kani::proof]
    fn verify_vec_into_raw_parts_global() {
        disassemble::<u8, _>(
            Global,
            |vec| {
                let (ptr, len, cap) = vec.into_raw_parts();
                (NonNull::new(ptr).unwrap(), len, cap, Global)
            },
            |ptr, cap, alloc| free_parts(ptr, cap, &alloc),
        );
    }

    #[kani::proof]
    fn verify_vec_into_parts_over_aligned() {
        disassemble::<OverAligned, _>(
            Global,
            |vec| {
                let (ptr, len, cap) = vec.into_parts();
                (ptr, len, cap, Global)
            },
            |ptr, cap, alloc| free_parts(ptr, cap, &alloc),
        );
    }

    #[kani::proof]
    fn verify_vec_into_raw_parts_with_allocator_owned() {
        let tag = kani::any();
        let before = AllocSnapshot::capture();
        disassemble::<DropTracker, _>(
            DropAlloc(tag),
            |vec| {
                let (ptr, len, cap, alloc) = vec.into_raw_parts_with_allocator();
                (NonNull::new(ptr).unwrap(), len, cap, alloc)
            },
            |ptr, cap, alloc| {
                assert_eq!(alloc.0, tag);
                before.assert_allocator_unchanged();
                free_parts(ptr, cap, &alloc);
                drop(alloc);
                before.assert_allocator_dropped(tag);
            },
        );
    }

    #[kani::proof]
    fn verify_vec_into_parts_with_allocator_fitting() {
        disassemble::<NonPow2, _>(
            OverAlloc::default(),
            Vec::into_parts_with_allocator,
            |ptr, cap, alloc| {
                let before = AllocSnapshot::capture();
                free_parts(ptr, cap, &alloc);
                before.assert_deallocated(cap * mem::size_of::<NonPow2>());
                assert!(alloc.0.get().is_none());
            },
        );
    }

    #[kani::proof]
    fn verify_vec_split_at_spare_mut_and_spare_capacity_mut() {
        let (mut vec, marker) = arbitrary_vec::<PaddedNiche, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let new_marker = symbolic_marker();
        let fill = slot(cap - len);

        kani::cover(
            small_witness::<PaddedNiche>(cap) && (len > 0 && cap == len),
            "initialized storage with no spare slots",
        );
        kani::cover(
            small_witness::<PaddedNiche>(cap) && (len == 0 && cap > 0),
            "spare storage with no initialized values",
        );
        kani::cover(
            small_witness::<PaddedNiche>(cap) && (0 < len && len < cap),
            "both views are nonempty",
        );

        let (prefix, spare) = vec.split_at_spare_mut();
        assert_eq!(prefix.as_ptr(), ptr);
        assert_eq!(prefix.len(), len);
        check_marker(prefix, marker);
        assert_eq!(spare.as_ptr(), ptr.wrapping_add(len).cast());
        assert_eq!(spare.len(), cap - len);
        if fill < spare.len() {
            // SAFETY: `spare[fill]` is a valid, aligned `MaybeUninit<PaddedNiche>` slot.
            unsafe { PaddedNiche::write_marker(spare[fill].as_mut_ptr(), new_marker) };
        }

        let spare = vec.spare_capacity_mut();
        assert_eq!(spare.as_ptr(), ptr.wrapping_add(len).cast());
        assert_eq!(spare.len(), cap - len);
        if fill < spare.len() {
            // SAFETY: Slot `fill` was initialized with `PaddedNiche::write_marker` above.
            assert!(unsafe { spare[fill].assume_init_ref() }.has_marker(new_marker));
        }
        assert_parts(&vec, ptr, len, cap);
        check_marker(&vec, marker);
    }

    #[kani::proof]
    fn verify_vec_as_slice_as_mut_slice_and_deref() {
        let (mut vec, marker) = arbitrary_vec::<PaddedNiche, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let replacement = symbolic_marker();

        kani::cover(
            small_witness::<PaddedNiche>(cap) && (len == 0 && cap > 0),
            "reserved vector exposes an empty slice",
        );
        kani::cover(
            small_witness::<PaddedNiche>(cap) && (0 < len && len < cap),
            "slice stops before uninitialized spare slots",
        );

        let read = vec.as_slice();
        assert_eq!(read.as_ptr(), ptr);
        assert_eq!(read.len(), len);
        let deref = ops::Deref::deref(&vec);
        assert_eq!(deref.as_ptr(), ptr);
        check_marker(deref, marker);

        let write = vec.as_mut_slice();
        assert_eq!(write.as_mut_ptr().cast_const(), ptr);
        assert_eq!(write.len(), len);
        if let Some(marker) = marker {
            write[marker.index].value = u32::from(replacement);
            let deref_mut = ops::DerefMut::deref_mut(&mut vec);
            assert_eq!(deref_mut.as_ptr(), ptr);
            assert_eq!(deref_mut.len(), len);
            assert!(deref_mut[marker.index].has_marker(replacement));
            deref_mut[marker.index].value = u32::from(marker.value);
        }
        assert_parts(&vec, ptr, len, cap);
        check_marker(&vec, marker);
    }

    #[kani::proof]
    fn verify_vec_as_ptr_and_as_mut_ptr() {
        let (mut vec, marker) = arbitrary_vec::<OverAligned, _>(Global);
        let (len, cap) = (vec.len(), vec.capacity());
        let shared = vec.as_ptr();
        let unique = vec.as_mut_ptr();

        kani::cover(small_witness::<OverAligned>(cap) && cap == 0, "aligned dangling pointer");
        kani::cover(
            small_witness::<OverAligned>(cap) && (0 < len && len < cap),
            "pointer to initialized data with spare capacity",
        );

        assert_eq!(unique.cast_const(), shared);
        assert!(!shared.is_null() && shared.is_aligned());
        if let Some(marker) = marker {
            // SAFETY: `marker.index < len`, so `shared.add(marker.index)` points to an initialized element.
            assert!(unsafe { &*shared.add(marker.index) }.has_marker(marker.value));
            let replacement = symbolic_marker();
            // SAFETY: `marker.index < len`, so `unique.add(marker.index)` is valid for aligned writes.
            unsafe { OverAligned::write_marker(unique.add(marker.index), replacement) };
            assert!(vec[marker.index].has_marker(replacement));
        }
        assert_parts(&vec, shared, len, cap);
    }

    #[kani::proof]
    fn verify_vec_leak_retains_elements() {
        let (vec, marker) = arbitrary_vec::<DropTracker, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let before = drops();
        kani::cover(
            small_witness::<DropTracker>(cap) && (len == 0 && cap > 0),
            "leak an empty allocated vector",
        );
        kani::cover(
            small_witness::<DropTracker>(cap) && (0 < len && len < cap),
            "leak leaves spare storage outside the slice",
        );

        let leaked = Vec::leak(vec);
        assert_eq!(leaked.as_ptr(), ptr);
        assert_eq!(leaked.len(), len);
        assert_eq!(drops(), before);
        check_marker(leaked, marker);

        // Reclaim the harness allocation after checking the leaking API.
        free_parts(NonNull::new(leaked.as_mut_ptr()).unwrap(), cap, &Global);
    }

    // ---- Iteration ----

    fn owned_iteration<T: Shape>() {
        let (vec, marker) = arbitrary_vec::<T, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        if T::IS_ZST {
            // CBMC --object-bits 12 leaves 52 offset bits. Leave room for the
            // aligned dangling address when adding the length to it.
            kani::assume(len <= (1 << 51) - mem::align_of::<T>());
        }
        kani::cover(small_witness::<T>(cap) && len == 0, "empty owning iterator");
        kani::cover(small_witness::<T>(cap) && len > 1, "own more than one value");

        let mut iter = IntoIterator::into_iter(vec);
        assert_eq!(iter.as_slice().as_ptr(), ptr);
        assert_eq!(iter.len(), len);
        if let Some(marker) = marker {
            let item = iter.nth(marker.index).unwrap();
            assert!(item.has_marker(marker.value));
            assert_eq!(iter.len(), len - marker.index - 1);
        } else {
            assert!(iter.next().is_none());
        }
    }

    for_shapes!(owned_iteration;
        verify_vec_into_iter_owned: u32,
        verify_vec_into_iter_owned_aligned_zst: AlignedZst,
    );

    #[kani::proof]
    fn verify_vec_into_iter_drop_tracker() {
        let (vec, marker) = arbitrary_vec::<DropTracker, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let before = drops();

        kani::cover(small_witness::<DropTracker>(cap) && (len == 0 && cap > 0), "empty drop iter");
        kani::cover(small_witness::<DropTracker>(cap) && len == 1, "single-element drop iter");
        kani::cover(small_witness::<DropTracker>(cap) && len > 1, "multi-element drop iter");

        let mut iter = vec.into_iter();
        assert_eq!(drops(), before);
        assert_eq!(iter.as_slice().as_ptr(), ptr);
        assert_eq!(iter.len(), len);
        check_marker(iter.as_slice(), marker);
        if len > 0 {
            let first = iter.next().unwrap();
            assert_eq!(drops(), before);
            if let Some(m) = marker
                && m.index == 0
            {
                assert!(first.has_marker(m.value));
            }
            drop(first);
            assert_eq!(drops(), before.wrapping_add(1));
            assert_eq!(iter.len(), len - 1);
        }
        // Reclaim storage without invoking the unbounded `IntoIter::drop` slice-drop loop.
        mem::forget(iter);
        free_parts(NonNull::new(ptr.cast_mut()).unwrap(), cap, &Global);
    }

    #[kani::proof_for_contract(<IntoIter<u32> as core::iter::Iterator>::__iterator_get_unchecked)]
    fn verify_vec_into_iter_get_unchecked() {
        let (vec, Marker { index, value }) = arbitrary_nonempty_vec::<u32>();
        let (len, cap) = (vec.len(), vec.capacity());
        let mut iter = vec.into_iter();
        kani::cover(small_witness::<u32>(cap) && index == 0, "read the first item");
        kani::cover(small_witness::<u32>(cap) && index > 0, "read a later item");

        // SAFETY: `index < len == iter.len()` and `u32` is `Copy`.
        let item = unsafe { iter.__iterator_get_unchecked(index) };
        assert!(item.has_marker(value));
        assert_eq!(iter.len(), len);
    }

    #[kani::proof]
    fn verify_vec_into_iter_shared_and_mutable() {
        let (mut vec, marker) = arbitrary_vec::<NonPow2, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        kani::cover(
            small_witness::<NonPow2>(cap) && (len == 0 && cap > 0),
            "borrow an empty reserved vector",
        );
        kani::cover(
            small_witness::<NonPow2>(cap) && len > 1,
            "borrow a vector with multiple elements",
        );

        let mut shared = IntoIterator::into_iter(&vec);
        assert_eq!(shared.as_slice().as_ptr(), ptr);
        assert_eq!(shared.len(), len);
        if let Some(marker) = marker {
            assert!(shared.nth(marker.index).unwrap().has_marker(marker.value));
        } else {
            assert!(shared.next().is_none());
        }

        let mut exclusive = IntoIterator::into_iter(&mut vec);
        assert_eq!(exclusive.as_slice().as_ptr(), ptr);
        assert_eq!(exclusive.len(), len);
        if let Some(marker) = marker {
            let replacement = symbolic_marker();
            exclusive.nth(marker.index).unwrap().0[0] = replacement;
            assert!(vec[marker.index].has_marker(replacement));
        } else {
            assert!(exclusive.next().is_none());
        }
        assert_parts(&vec, ptr, len, cap);
    }

    // ---- Element mutation ----

    #[kani::proof]
    fn verify_vec_pop_moves_without_dropping() {
        let (mut vec, marker) = arbitrary_vec::<DropTracker, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let before = drops();
        kani::cover(
            small_witness::<DropTracker>(cap) && (len == 0 && cap > 0),
            "pop from empty allocated storage",
        );
        kani::cover(small_witness::<DropTracker>(cap) && len > 0, "move out the last element");

        let result = vec.pop();
        assert_eq!(result.is_some(), len > 0);
        assert_eq!(drops(), before);
        let remaining = len.saturating_sub(1);
        assert_parts(&vec, ptr, remaining, cap);
        if let Some(marker) = marker {
            if marker.index == remaining {
                assert!(result.as_ref().unwrap().has_marker(marker.value));
            } else {
                check_marker(&vec, Some(marker));
            }
        }
        drop(result);
        assert_eq!(drops(), before.wrapping_add(usize::from(len > 0)));
        finish(vec);
    }

    #[kani::proof]
    fn verify_vec_push_within_capacity_moves_or_returns() {
        let (mut vec, marker) = arbitrary_vec::<DropTracker, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let inserted = symbolic_marker();
        let before = drops();
        kani::cover(
            small_witness::<DropTracker>(cap) && (len == cap && cap > 0),
            "full buffer returns ownership to the caller",
        );
        kani::cover(
            small_witness::<DropTracker>(cap) && (len == 0 && cap > 0),
            "write to the first spare slot",
        );
        kani::cover(
            small_witness::<DropTracker>(cap) && (0 < len && len < cap),
            "write after an initialized prefix",
        );

        match vec.push_within_capacity(DropTracker::with_marker(inserted)) {
            Ok(item) => {
                assert!(len < cap);
                assert_eq!(ptr::from_ref(item), ptr.wrapping_add(len));
                assert!(item.has_marker(inserted));
                assert_eq!(drops(), before);
                assert_parts(&vec, ptr, len + 1, cap);
            }
            Err(item) => {
                assert_eq!(len, cap);
                assert!(item.has_marker(inserted));
                assert_eq!(drops(), before);
                drop(item);
                assert_eq!(drops(), before.wrapping_add(1));
                assert_parts(&vec, ptr, len, cap);
            }
        }
        check_marker(&vec, marker);
        finish(vec);
    }

    fn push_proof<T: Shape>(push: impl FnOnce(&mut Vec<T>, T, usize)) {
        let (mut vec, _) = arbitrary_vec::<T, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let value = symbolic_marker();
        let before = drops();
        check_reserve_size::<T>(len, 1);

        kani::cover(small_witness::<T>(cap) && cap == 0, "first allocation");
        kani::cover(
            small_witness::<T>(cap) && (0 < cap && len == cap),
            "grow an existing allocation",
        );
        kani::cover(small_witness::<T>(cap) && len < cap, "reuse spare capacity");

        push(&mut vec, T::with_marker(value), len);
        assert_eq!(vec.len(), len + 1);
        assert!(vec.capacity() >= vec.len());
        assert!(vec.as_ptr().is_aligned());
        assert_eq!(drops(), before);
        if len < cap {
            assert_parts(&vec, ptr, len + 1, cap);
        }
        // Omit post-grow array reads on `Vec<T, Global>` so CBMC slices `__rust_realloc`'s
        // `ARRAY_REPLACE` (avoiding CBMC `--json-ui` `std::bad_alloc` on multi-GB traces).
        // `verify_vec_push_mut_preserves_values` and `verify_vec_reserve_preserves_marker`
        // verify value preservation across writes and reallocations separately.
        finish(vec);
    }

    for_shapes!(push_proof(|vec, item, _| vec.push(item));
        verify_vec_push_non_pow2: NonPow2,
        verify_vec_push_large: LargeElem,
    );

    #[kani::proof]
    fn verify_vec_push_mut_padded() {
        push_proof::<PaddedNiche>(|vec, item, len| {
            let item = ptr::from_mut(vec.push_mut(item));
            assert_eq!(item, vec.as_mut_ptr().wrapping_add(len));
        });
    }

    #[kani::proof]
    fn verify_vec_push_mut_preserves_values() {
        let cap = kani::any_where(|cap| 0 < *cap && *cap <= capacity_limit::<PaddedNiche>());
        let len = kani::any_where(|len| *len < cap);
        let (mut vec, marker) = vector::<PaddedNiche, _>(Global, cap, len);
        let ptr = vec.as_ptr();
        let value = symbolic_marker();

        kani::cover(small_witness::<PaddedNiche>(cap) && len == 0, "push into empty buffer");
        kani::cover(small_witness::<PaddedNiche>(cap) && len > 0, "push after initialized prefix");

        let pushed = ptr::from_mut(vec.push_mut(PaddedNiche::with_marker(value)));
        assert_eq!(pushed, ptr.cast_mut().wrapping_add(len));
        // SAFETY: `pushed` points to the element just initialized by `push_mut` and `vec` has not reallocated.
        assert!(unsafe { &*pushed }.has_marker(value));
        assert_parts(&vec, ptr, len + 1, cap);
        assert!(vec[len].has_marker(value));
        check_marker(&vec, marker);
        finish(vec);
    }

    #[kani::proof]
    fn verify_vec_reserve_preserves_marker() {
        let (mut vec, marker) = arbitrary_vec::<u32, _>(TrackAlloc);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let additional = kani::any::<usize>();
        check_reserve_size::<u32>(len, additional);

        kani::cover(
            small_witness::<u32>(cap) && (cap == 0 && additional > 0),
            "reserve allocates from empty storage",
        );
        kani::cover(
            small_witness::<u32>(cap) && (cap > 0 && additional > cap - len),
            "reserve grows existing storage",
        );
        kani::cover(
            small_witness::<u32>(cap) && (additional > 0 && additional <= cap - len),
            "reserve does not move ample storage",
        );

        vec.reserve(additional);
        assert_eq!(vec.len(), len);
        assert!(vec.capacity() >= len + additional);
        if additional <= cap - len {
            assert_parts(&vec, ptr, len, cap);
        }
        check_marker(&vec, marker);
    }

    fn append_moves_proof<T: Shape>() {
        let (mut dst, dst_marker) = arbitrary_vec::<T, _>(TrackAlloc);
        let (mut src, src_marker) = arbitrary_vec::<T, _>(TrackAlloc);
        let (ptr, len, cap) = (dst.as_ptr(), dst.len(), dst.capacity());
        let (source, count, source_cap) = (src.as_ptr(), src.len(), src.capacity());
        let before = drops();
        check_reserve_size::<T>(len, count);

        kani::cover(
            small_witness::<T>(cap) && small_witness::<T>(source_cap) && (count == 0 && len > 0),
            "empty source preserves nonempty destination",
        );
        kani::cover(
            small_witness::<T>(cap)
                && small_witness::<T>(source_cap)
                && (0 < count && count <= cap - len),
            "append into spare capacity",
        );
        kani::cover(
            small_witness::<T>(cap)
                && small_witness::<T>(source_cap)
                && (cap > 0 && count > cap - len),
            "append with relocation permitted",
        );

        dst.append(&mut src);
        assert_eq!(dst.len(), len + count);
        assert!(dst.capacity() >= dst.len());
        assert_parts(&src, source, 0, source_cap);
        if count <= cap - len {
            assert_parts(&dst, ptr, len + count, cap);
        }
        assert_eq!(drops(), before);
        check_marker(&dst[..len], dst_marker);
        check_marker(&dst[len..], src_marker);
        finish(dst);
    }

    for_shapes!(append_moves_proof;
        verify_vec_append_moves_both_markers: DropTracker,
        verify_vec_append_large: LargeElem,
    );

    fn remove_proof<T: Shape>(swap: bool, remove: impl FnOnce(&mut Vec<T>, usize) -> T) {
        let (mut vec, mut marker) = arbitrary_nonempty_vec::<T>();
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let index = slot(len);
        let before = drops();

        kani::cover(small_witness::<T>(cap) && index == len - 1, "remove the last value");
        kani::cover(small_witness::<T>(cap) && index < len - 1, "move values to fill the hole");
        kani::cover(
            small_witness::<T>(cap) && marker.index == index,
            "return the arbitrary marked value",
        );

        let removed = remove(&mut vec, index);
        assert_parts(&vec, ptr, len - 1, cap);
        assert_eq!(drops(), before);
        if marker.index == index {
            assert!(removed.has_marker(marker.value));
        } else if swap {
            if marker.index == len - 1 {
                marker.index = index;
            }
            check_marker(&vec, Some(marker));
        }
        // Omit post-copy array reads on `!swap`: reading post-copy SSA storage defeats CBMC slicing
        // of symbolic-count same-allocation `ptr::copy`.
        drop(removed);
        assert_eq!(drops(), before.wrapping_add(usize::from(mem::needs_drop::<T>())));
        finish(vec);
    }

    #[kani::proof]
    fn verify_vec_swap_remove_drop_tracker() {
        remove_proof::<DropTracker>(true, Vec::swap_remove);
    }

    for_shapes!(remove_proof(false, Vec::remove);
        verify_vec_remove_padded: PaddedNiche,
        verify_vec_remove_large: LargeElem,
    );

    #[kani::proof]
    fn verify_vec_try_remove_in_bounds() {
        remove_proof::<NonPow2>(false, |vec, index| vec.try_remove(index).unwrap());
    }

    #[kani::proof]
    fn verify_vec_try_remove_out_of_bounds() {
        let (mut vec, marker) = arbitrary_vec::<AlignedZst, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let index = kani::any_where(|index| *index >= len);
        kani::cover(small_witness::<AlignedZst>(cap) && index == len, "first invalid index");
        kani::cover(small_witness::<AlignedZst>(cap) && index > len, "index beyond the end");

        assert!(vec.try_remove(index).is_none());
        assert_parts(&vec, ptr, len, cap);
        check_marker(&vec, marker);
    }

    fn insert_proof<T: Shape>(insert: impl FnOnce(&mut Vec<T>, usize, T)) {
        let (mut vec, _) = arbitrary_vec::<T, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let index = kani::any_where(|index| *index <= len);
        let value = symbolic_marker();
        check_reserve_size::<T>(len, 1);
        let before = drops();

        kani::cover(small_witness::<T>(cap) && index == len, "insert at the end");
        kani::cover(
            small_witness::<T>(cap) && (index < len && len == cap),
            "grow and shift the tail",
        );
        kani::cover(
            small_witness::<T>(cap) && (index < len && len < cap),
            "shift into existing spare capacity",
        );

        insert(&mut vec, index, T::with_marker(value));
        assert_eq!(vec.len(), len + 1);
        assert!(vec.capacity() >= vec.len());
        if len < cap {
            assert_parts(&vec, ptr, len + 1, cap);
        }
        assert_eq!(drops(), before);
        // Omit post-copy array reads on `vec` so CBMC slices symbolic-count same-allocation `ptr::copy`;
        // `drops()` above catches missing `ptr::write` on `DropTracker`.
        finish(vec);
    }

    for_shapes!(insert_proof(Vec::insert);
        verify_vec_insert_drop_tracker: DropTracker,
        verify_vec_insert_large: LargeElem,
    );

    #[kani::proof]
    fn verify_vec_insert_mut_nonzero() {
        insert_proof::<NonZero<u8>>(|vec, index, item| {
            let inserted = ptr::from_mut(vec.insert_mut(index, item));
            assert_eq!(inserted, vec.as_mut_ptr().wrapping_add(index));
        });
    }

    fn split_off_proof<T: Shape>() {
        let (mut vec, marker) = arbitrary_vec::<T, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let at = kani::any_where(|at| *at <= len);
        let before = drops();

        kani::cover(
            small_witness::<T>(cap) && (at == 0 && len > 0),
            "split off the full initialized range",
        );
        kani::cover(
            small_witness::<T>(cap) && (0 < at && at < len),
            "both results contain elements",
        );
        kani::cover(small_witness::<T>(cap) && (at == len && len > 0), "split off an empty suffix");

        let tail = vec.split_off(at);
        assert_parts(&vec, ptr, at, cap);
        assert_eq!(tail.len(), len - at);
        assert_eq!(tail.capacity(), if T::IS_ZST { usize::MAX } else { len - at });
        assert_eq!(drops(), before);
        check_marker(&vec, marker.filter(|m| m.index < at));
        check_marker(&tail, marker.and_then(|m| m.into_subslice(at..len)));
        finish(vec);
        finish(tail);
    }

    for_shapes!(split_off_proof;
        verify_vec_split_off_u8: u8,
        verify_vec_split_off_u32: u32,
        verify_vec_split_off_nonzero: NonZero<u8>,
        verify_vec_split_off_padded: PaddedNiche,
        verify_vec_split_off_non_pow2: NonPow2,
        verify_vec_split_off_over_aligned: OverAligned,
        verify_vec_split_off_large: LargeElem,
        verify_vec_split_off_unit: (),
        verify_vec_split_off_aligned_zst: AlignedZst,
        verify_vec_split_off_drop_tracker: DropTracker,
    );

    fn bad_index_proof(inclusive: bool, call: impl FnOnce(&mut Vec<u8>, usize)) {
        let (mut vec, _) = arbitrary_vec::<u8, _>(Global);
        let len = vec.len();
        let cap = vec.capacity();
        let index: usize = if inclusive {
            kani::any_where(|index| *index >= len)
        } else {
            kani::any_where(|index| *index > len)
        };
        kani::cover(small_witness::<u8>(cap) && len == 0, "index past an empty vector");
        kani::cover(
            small_witness::<u8>(cap) && len > 0 && index > len,
            "index past a nonempty vector",
        );
        call(&mut vec, index);
        kani::assert(false, "invalid index must panic");
    }

    macro_rules! bad_index {
        ($name:ident, inclusive, |$vec:ident, $index:ident| $call:expr) => {
            #[kani::proof]
            #[kani::should_panic]
            fn $name() {
                bad_index_proof(true, |$vec, $index| {
                    kani::cover(
                        small_witness::<u8>($vec.capacity())
                            && $vec.len() > 0
                            && $index == $vec.len(),
                        "index at the vector length",
                    );
                    let _ = $call;
                });
            }
        };
        ($name:ident, |$vec:ident, $index:ident| $call:expr) => {
            #[kani::proof]
            #[kani::should_panic]
            fn $name() {
                bad_index_proof(false, |$vec, $index| {
                    let _ = $call;
                });
            }
        };
    }

    bad_index!(verify_vec_swap_remove_out_of_bounds, inclusive, |vec, index| vec
        .swap_remove(index));
    bad_index!(verify_vec_remove_out_of_bounds, inclusive, |vec, index| vec.remove(index));
    bad_index!(verify_vec_insert_out_of_bounds, |vec, index| vec.insert(index, 7));
    bad_index!(verify_vec_insert_mut_out_of_bounds, |vec, index| vec.insert_mut(index, 7));
    bad_index!(verify_vec_split_off_out_of_bounds, |vec, index| vec.split_off(index));
    bad_index!(verify_vec_extend_from_within_out_of_bounds, |vec, index| vec
        .extend_from_within(..index));

    // ---- Range extraction ----

    fn symbolic_range(len: usize) -> (u8, usize, usize) {
        let kind = kani::any_where(|kind| *kind < 6);
        let start =
            if matches!(kind, 1 | 2 | 3) { kani::any_where(|start| *start <= len) } else { 0 };
        let end = if matches!(kind, 1 | 2 | 4 | 5) {
            kani::any_where(|end| start <= *end && *end <= len)
        } else {
            len
        };
        kani::assume(!matches!(kind, 2 | 5) || end > 0);
        (kind, start, end)
    }

    macro_rules! call_range {
        ($vec:ident, $method:ident, $kind:ident, $start:ident, $end:ident $(, $predicate:expr)?) => {
            match $kind {
                0 => $vec.$method(.. $(, $predicate)?),
                1 => $vec.$method($start..$end $(, $predicate)?),
                2 => $vec.$method($start..=$end - 1 $(, $predicate)?),
                3 => $vec.$method($start.. $(, $predicate)?),
                4 => $vec.$method(..$end $(, $predicate)?),
                5 => $vec.$method(..=$end - 1 $(, $predicate)?),
                _ => unreachable!(),
            }
        };
    }

    fn assert_drain_slice<T: Shape, A: Allocator>(
        drain: &Drain<'_, T, A>,
        ptr: *const T,
        start: usize,
        end: usize,
        marker: Option<Marker>,
    ) {
        assert_eq!(drain.len(), end - start);
        assert_eq!(drain.as_slice().as_ptr(), ptr.wrapping_add(start));
        check_marker(drain.as_slice(), marker.and_then(|m| m.into_subslice(start..end)));
    }

    #[kani::proof]
    fn verify_vec_drain_range_and_forget() {
        let (mut vec, marker) = arbitrary_vec::<OverAligned, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let (kind, start, end) = symbolic_range(len);
        let forget: bool = kani::any();

        kani::cover(
            small_witness::<OverAligned>(cap) && (start == end && cap > 0),
            "empty drain with reserved storage",
        );
        kani::cover(
            small_witness::<OverAligned>(cap) && (kind == 0 && len > 0 && !forget),
            "drop a full-range drain",
        );
        kani::cover(
            small_witness::<OverAligned>(cap) && (start < end && end < len && !forget),
            "shift a surviving tail",
        );
        kani::cover(
            small_witness::<OverAligned>(cap) && (0 < start && start < end && forget),
            "forget a nonempty drain after a prefix",
        );

        let drain = call_range!(vec, drain, kind, start, end);
        assert_drain_slice(&drain, ptr, start, end, marker);

        if forget {
            mem::forget(drain);
            assert_parts(&vec, ptr, start, cap);
            check_marker(&vec, marker.filter(|m| m.index < start));
        } else {
            drop(drain);
            assert_parts(&vec, ptr, len - (end - start), cap);
            // Omit post-copy array reads on `vec` so CBMC slices symbolic-count `ptr::copy` in `Drain::drop`.
        }
    }

    #[kani::proof]
    fn verify_vec_drain_drop_tracker() {
        let (mut vec, marker) = arbitrary_vec::<DropTracker, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let (kind, start, end) = symbolic_range(len);
        let before = drops();

        kani::cover(
            small_witness::<DropTracker>(cap) && (start == end && cap > 0),
            "empty drain on drop-bearing vector",
        );
        kani::cover(
            small_witness::<DropTracker>(cap) && (0 < start && start < end),
            "nonempty interior drain on drop-bearing vector",
        );
        kani::cover(
            small_witness::<DropTracker>(cap) && (start < end && end < len),
            "nonempty drain leaving a surviving tail",
        );

        let mut drain = call_range!(vec, drain, kind, start, end);
        assert_eq!(drops(), before);
        assert_drain_slice(&drain, ptr, start, end, marker);
        if start < end {
            let first = drain.next().unwrap();
            assert_eq!(drops(), before);
            if let Some(m) = marker
                && m.index == start
            {
                assert!(first.has_marker(m.value));
            }
            drop(first);
            assert_eq!(drops(), before.wrapping_add(1));
            assert_eq!(drain.len(), end - start - 1);
        }
        // Forget `drain` to verify `Vec::drain` ownership transfer without
        // invoking the unbounded `Drain::drop` slice-drop loop.
        mem::forget(drain);
        assert_parts(&vec, ptr, start, cap);
        check_marker(&vec, marker.filter(|m| m.index < start));
        finish(vec);
    }

    #[kani::proof]
    fn verify_vec_extract_if_range_and_forget() {
        let (mut vec, marker) = arbitrary_vec::<u32, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let (kind, start, end) = symbolic_range(len);
        let forget = kani::any::<bool>();

        kani::cover(
            small_witness::<u32>(cap) && (start == end && cap > 0),
            "empty filtering range",
        );
        kani::cover(
            small_witness::<u32>(cap) && (kind == 2 && 0 < start && start < end && !forget),
            "remove from an inclusive interior range",
        );
        kani::cover(
            small_witness::<u32>(cap) && (start < end && end < len && !forget),
            "preserve the unvisited suffix",
        );
        kani::cover(
            small_witness::<u32>(cap) && (start < end && forget),
            "forget after yielding an element",
        );

        // An accepting predicate returns after one inspection. The range length is unrestricted.
        let accept = |_: &mut u32| true;
        let mut extract = call_range!(vec, extract_if, kind, start, end, accept);
        assert_eq!(extract.size_hint(), (0, Some(end - start)));
        let first = extract.next();
        let removed = usize::from(start < end);
        assert_eq!(first.is_some(), removed == 1);
        if let Some(marker) = marker
            && removed == 1
            && marker.index == start
        {
            assert!(first.as_ref().unwrap().has_marker(marker.value));
        }
        assert_eq!(extract.size_hint(), (0, Some(end - start - removed)));

        if forget {
            mem::forget(extract);
            assert_parts(&vec, ptr, 0, cap);
            if cap > 0 {
                let value = symbolic_marker();
                assert!(vec.push_within_capacity(u32::from(value)).is_ok());
                assert!(vec[0].has_marker(value));
            }
        } else {
            drop(extract);
            assert_parts(&vec, ptr, len - removed, cap);
        }
    }

    fn invalid_range(len: usize, cap: usize) -> Range<usize> {
        let inverted = kani::any::<bool>();
        kani::cover(
            small_witness::<u8>(cap) && (inverted && len > 0),
            "inverted range with both endpoints in bounds",
        );
        kani::cover(
            small_witness::<u8>(cap) && (!inverted && len > 0),
            "ordered range ending out of bounds",
        );
        if inverted {
            kani::assume(len > 0);
            let start = kani::any_where(|start| 0 < *start && *start <= len);
            let end = kani::any_where(|end| *end < start);
            start..end
        } else {
            let start = kani::any_where(|start| *start <= len);
            let end = kani::any_where(|end| *end > len);
            start..end
        }
    }

    fn assert_invalid_range_panics(call: impl FnOnce(&mut Vec<u8>, Range<usize>)) {
        let (mut vec, _) = arbitrary_vec::<u8, _>(Global);
        let range = invalid_range(vec.len(), vec.capacity());
        call(&mut vec, range);
        kani::assert(false, "invalid range must panic");
    }

    #[kani::proof]
    #[kani::should_panic]
    fn verify_vec_drain_invalid_range() {
        assert_invalid_range_panics(|vec, range| {
            let _ = vec.drain(range);
        });
    }

    #[kani::proof]
    #[kani::should_panic]
    fn verify_vec_extract_if_invalid_range() {
        assert_invalid_range_panics(|vec, range| {
            let _ = vec.extract_if(range, |_| true);
        });
    }

    // ---- Conversions ----

    fn flatten<T: Shape + Copy, const N: usize>() {
        let (vec, marker) = arbitrary_vec::<[T; N], _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        if T::IS_ZST && N > 0 {
            kani::assume(len <= usize::MAX / N);
        }

        kani::cover(
            small_witness::<[T; N]>(cap) && (len == 0 && cap > 0),
            "flatten empty reserved storage",
        );
        kani::cover(small_witness::<[T; N]>(cap) && len > 1, "flatten multiple input arrays");

        let flat = vec.into_flattened();
        let expected_cap = if T::IS_ZST { usize::MAX } else { cap * N };
        assert_parts(&flat, ptr.cast(), len * N, expected_cap);
        if N > 0 {
            let offset = slot(N);
            check_marker(
                &flat,
                marker.map(|m| Marker { index: m.index * N + offset, value: m.value }),
            );
        }
        finish(flat);
    }

    fn try_array<const N: usize>() {
        let (vec, marker) = arbitrary_vec::<DropTracker, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let before = drops();

        kani::cover(small_witness::<DropTracker>(cap) && len == N, "exact target length");
        kani::cover(
            small_witness::<DropTracker>(cap) && len > N,
            "mismatched length keeps the original vector",
        );

        match <[DropTracker; N]>::try_from(vec) {
            Ok(array) => {
                assert_eq!(len, N);
                assert_eq!(drops(), before);
                check_marker(&array, marker);
                drop(array);
                assert_eq!(drops(), before.wrapping_add(N));
            }
            Err(vec) => {
                assert_ne!(len, N);
                assert_eq!(drops(), before);
                assert_parts(&vec, ptr, len, cap);
                check_marker(&vec, marker);
                finish(vec);
            }
        }
    }

    macro_rules! array_proof {
        ($name:ident, flatten, $ty:ty, $n:literal) => {
            #[kani::proof]
            fn $name() {
                flatten::<$ty, $n>();
            }
        };
        ($name:ident, try_array, $n:literal) => {
            #[kani::proof]
            fn $name() {
                try_array::<$n>();
            }
        };
    }

    array_proof!(verify_vec_into_flattened_zero, flatten, NonPow2, 0);
    array_proof!(verify_vec_into_flattened_one, flatten, NonPow2, 1);
    array_proof!(verify_vec_into_flattened_three, flatten, NonPow2, 3);
    array_proof!(verify_vec_into_flattened_four, flatten, NonPow2, 4);
    array_proof!(verify_vec_into_flattened_zst, flatten, AlignedZst, 3);

    #[kani::proof]
    #[kani::should_panic]
    fn verify_vec_into_flattened_zst_overflow() {
        let (vec, _) = arbitrary_vec::<[AlignedZst; 3], _>(Global);
        kani::assume(vec.len() > usize::MAX / 3);
        let _ = vec.into_flattened();
        kani::assert(false, "ZST length product overflow must panic");
    }

    array_proof!(verify_vec_try_from_zero, try_array, 0);
    array_proof!(verify_vec_try_from_one, try_array, 1);
    array_proof!(verify_vec_try_from_three, try_array, 3);
    array_proof!(verify_vec_try_from_four, try_array, 4);

    fn boxed<T: Shape, A: Allocator>(allocator: A, reclaim: impl FnOnce(NonNull<T>, usize, A)) {
        let (vec, marker) = arbitrary_vec::<T, _>(allocator);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let before = drops();

        kani::cover(
            small_witness::<T>(cap) && (len == 0 && cap > 0),
            "box an empty vector with reserved capacity",
        );
        kani::cover(
            small_witness::<T>(cap) && (0 < len && len < cap),
            "box a nonempty prefix with spare capacity",
        );
        kani::cover(
            small_witness::<T>(cap) && (len == cap && len > 0),
            "box all accessible elements in place",
        );

        let slice = vec.into_boxed_slice();
        assert_eq!(slice.len(), len);
        if T::IS_ZST || len == cap {
            assert_eq!(slice.as_ptr(), ptr);
        }
        assert_eq!(drops(), before);
        check_marker(&slice, marker);
        let (raw, allocator) = Box::into_raw_with_allocator(slice);
        assert_eq!(raw.len(), len);
        // Reclaim at the exact slice layout; unbounded bulk dropping is verified by VeriFast.
        reclaim(NonNull::new(raw.cast()).unwrap(), len, allocator);
        assert_eq!(drops(), before);
    }

    fn boxed_global<T: Shape>() {
        boxed::<T, _>(Global, |ptr, len, alloc| free_parts(ptr, len, &alloc));
    }

    for_shapes!(boxed_global;
        verify_vec_into_boxed_slice_u8: u8,
        verify_vec_into_boxed_slice_u32: u32,
        verify_vec_into_boxed_slice_nonzero: NonZero<u8>,
        verify_vec_into_boxed_slice_padded: PaddedNiche,
        verify_vec_into_boxed_slice_non_pow2: NonPow2,
        verify_vec_into_boxed_slice_over_aligned: OverAligned,
        verify_vec_into_boxed_slice_large: LargeElem,
        verify_vec_into_boxed_slice_unit: (),
        verify_vec_into_boxed_slice_aligned_zst: AlignedZst,
        verify_vec_into_boxed_slice_drop_tracker: DropTracker,
    );

    #[kani::proof]
    fn verify_vec_into_boxed_slice_drop_alloc() {
        let tag = kani::any();
        let before_box = AllocSnapshot::capture();
        boxed::<DropTracker, _>(DropAlloc(tag), |ptr, len, alloc| {
            assert_eq!(alloc.0, tag);
            before_box.assert_allocator_unchanged();
            let before_free = AllocSnapshot::capture();
            free_parts(ptr, len, &alloc);
            before_free.assert_deallocated(len * mem::size_of::<DropTracker>());
            drop(alloc);
            before_box.assert_allocator_dropped(tag);
        });
    }

    #[kani::proof]
    fn verify_vec_into_boxed_slice_fitting() {
        boxed::<OverAligned, _>(OverAlloc::default(), |ptr, len, alloc| {
            let before = AllocSnapshot::capture();
            if len > 0 {
                assert!(alloc.0.get().unwrap().actual.size() > len * mem::size_of::<OverAligned>());
            }
            free_parts(ptr, len, &alloc);
            before.assert_deallocated(len * mem::size_of::<OverAligned>());
        });
    }

    // ---- Retention, truncation, clearing, and destruction ----

    #[kani::proof]
    #[kani::should_panic]
    fn verify_vec_retain_forwards_first_predicate() {
        let (mut vec, _) = arbitrary_nonempty_vec::<u32>();
        let (len, cap) = (vec.len(), vec.capacity());
        let value = symbolic_marker();
        vec[0] = u32::from(value);
        let ptr = vec.as_ptr();

        vec.retain(|item| {
            kani::cover(
                small_witness::<u32>(cap) && (len == 1 && ptr::eq(item, ptr)),
                "forward on a singleton",
            );
            kani::cover(
                small_witness::<u32>(cap) && (len > 1 && ptr::eq(item, ptr)),
                "forward before visiting a longer tail",
            );
            assert_eq!(ptr::from_ref(item), ptr);
            assert!(item.has_marker(value));
            panic!("end the forwarding check on its first invocation");
        });
        kani::assert(false, "retain must forward the predicate on a nonempty vector");
    }

    #[kani::proof]
    fn verify_vec_truncate_preserves_prefix() {
        let (mut vec, marker) = arbitrary_vec::<u32, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let limit = kani::any::<usize>();
        kani::cover(
            small_witness::<u32>(cap) && (0 < limit && limit < len),
            "keep a nonempty prefix",
        );
        kani::cover(
            small_witness::<u32>(cap) && (limit == 0 && len > 0),
            "discard the entire initialized range",
        );
        kani::cover(
            small_witness::<u32>(cap) && (len > 0 && len < limit),
            "larger limit leaves the contents alone",
        );

        vec.truncate(limit);
        let retained = cmp::min(len, limit);
        assert_parts(&vec, ptr, retained, cap);
        check_marker(&vec, marker.filter(|m| m.index < retained));
    }

    #[kani::proof]
    fn verify_vec_clear_keeps_allocation() {
        let (mut vec, marker) = arbitrary_vec::<NonPow2, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        check_marker(&vec, marker);
        kani::cover(
            small_witness::<NonPow2>(cap) && (len == 0 && cap > 0),
            "clear an already empty reservation",
        );
        kani::cover(small_witness::<NonPow2>(cap) && len > 0, "clear initialized elements");

        vec.clear();
        assert_parts(&vec, ptr, 0, cap);
        if cap > 0 {
            let value = symbolic_marker();
            assert!(vec.push_within_capacity(NonPow2::with_marker(value)).is_ok());
            assert!(vec[0].has_marker(value));
        }
    }

    #[kani::proof]
    fn verify_vec_drop_non_drop_elements() {
        let tag = kani::any();
        let (vec, marker) = arbitrary_vec::<OverAligned, _>(DropAlloc(tag));
        let (len, cap) = (vec.len(), vec.capacity());
        check_marker(&vec, marker);
        let before = AllocSnapshot::capture();
        kani::cover(
            small_witness::<OverAligned>(cap) && (len == 0 && cap > 0),
            "free an allocated empty vector",
        );
        kani::cover(
            small_witness::<OverAligned>(cap) && len > 0,
            "free a vector with initialized values",
        );

        drop(vec);
        before.assert_drop_alloc_released(tag, cap * mem::size_of::<OverAligned>());
    }

    // ---- Unbounded extension ----

    fn extend_with_proof<
        T: Shape + Clone,
        A: Allocator,
        const RESERVE: bool,
        const CHECK_VALUES: bool,
    >(
        alloc: A,
        extend: impl FnOnce(&mut Vec<T, A>, usize, T),
    ) {
        let (mut vec, marker) = arbitrary_vec::<T, _>(alloc);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let count = if RESERVE {
            let count = kani::any();
            check_reserve_size::<T>(len, count);
            count
        } else {
            kani::any_where(|count| *count <= cap - len)
        };
        let inserted = symbolic_marker();
        let index = slot(count);
        set_extension_witness(index);
        let before = drops();

        kani::cover(small_witness::<T>(cap) && count == 0, "consume the argument without writing");
        kani::cover(small_witness::<T>(cap) && count == 1, "write a single element");
        kani::cover(small_witness::<T>(cap) && count > 1, "take the loop back edge");

        extend(&mut vec, count, T::with_marker(inserted));
        assert_eq!(vec.len(), len + count);
        assert!(vec.capacity() >= vec.len());
        assert!(vec.as_ptr().is_aligned());
        if count <= cap - len {
            assert_parts(&vec, ptr, len + count, cap);
        }
        assert_eq!(drops(), before.wrapping_add(usize::from(mem::needs_drop::<T>() && count == 0)));
        if CHECK_VALUES {
            check_marker(&vec[..len], marker);
            if count > 0 {
                assert!(vec[len + index].has_marker(inserted));
            }
        }
        finish(vec);
    }

    fn extend_with_reserve_proof<T: Shape + Clone, A: Allocator, const CHECK_VALUES: bool>(
        alloc: A,
    ) {
        extend_with_proof::<T, _, true, CHECK_VALUES>(alloc, |vec, count, value| {
            let cap = vec.capacity();
            kani::cover(
                small_witness::<T>(cap) && count > cap - vec.len(),
                "reserve additional capacity before extending",
            );
            vec.extend_with(count, value);
        });
    }

    #[kani::proof]
    fn verify_vec_extend_with_trivial_clone() {
        extend_with_reserve_proof::<u8, _, true>(TrackAlloc);
    }

    #[kani::proof]
    fn verify_vec_extend_with_large() {
        extend_with_reserve_proof::<LargeElem, _, false>(Global);
    }

    #[kani::proof]
    fn verify_vec_spec_extend_with_drop_tracker() {
        extend_with_proof::<DropTracker, _, false, true>(
            Global,
            <Vec<DropTracker> as spec_extend_with::SpecExtendWith<DropTracker>>::spec_extend_with,
        );
    }

    fn extend_from_within_proof<const RESERVE: bool>(
        extend: impl FnOnce(&mut Vec<NonZero<u8>>, Range<usize>),
    ) {
        let (mut vec, _) = arbitrary_vec::<NonZero<u8>, _>(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let start = kani::any_where(|start| *start <= len);
        let end = kani::any_where(|end| start <= *end && *end <= len);
        let count = end - start;
        if RESERVE {
            check_reserve_size::<NonZero<u8>>(len, count);
        } else {
            kani::assume(count <= cap - len);
        }

        kani::cover(small_witness::<NonZero<u8>>(cap) && count == 0, "empty source range");
        kani::cover(
            small_witness::<NonZero<u8>>(cap) && (0 < count && count <= cap - len),
            "copy within existing capacity",
        );
        extend(&mut vec, start..end);
        assert_eq!(vec.len(), len + count);
        assert!(vec.capacity() >= vec.len());
        if count <= cap - len {
            assert_parts(&vec, ptr, len + count, cap);
        }
        // Omit post-copy array reads on `vec` for `TrivialClone` CBMC SSA slicing;
        // `DropTracker` checks element-wise clone preservation separately.
    }

    #[kani::proof]
    fn verify_vec_spec_extend_from_within_trivial_clone() {
        extend_from_within_proof::<false>(|vec, range| {
            // SAFETY: `extend_from_within_proof::<false>` guarantees `range.len() <= vec.capacity() - vec.len()`.
            unsafe { vec.spec_extend_from_within(range) };
        });
    }

    #[kani::proof]
    fn verify_vec_extend_from_within_trivial_clone() {
        extend_from_within_proof::<true>(|vec, range| {
            let cap = vec.capacity();
            kani::cover(
                small_witness::<NonZero<u8>>(cap) && range.len() > cap - vec.len(),
                "reserve before creating the spare slice",
            );
            vec.extend_from_within(range);
        });
    }

    struct DropTrackerFold<A, B>(PhantomData<(A, B)>);

    impl<A, B> DropTrackerFold<A, B>
    where
        A: Iterator + iter::TrustedRandomAccessNoCoerce,
        B: Iterator + iter::TrustedRandomAccessNoCoerce,
    {
        fn fold<Acc, F>(mut zip: iter::Zip<A, B>, mut acc: Acc, mut f: F) -> Acc
        where
            F: FnMut(Acc, (A::Item, B::Item)) -> Acc,
        {
            let count = zip.size_hint().0;
            let CloneFrame { length, destination, witness, expected } = clone_frame();
            // SAFETY: `length` points to the active `Vec::len` (or stack `len_stub`) set by the harness.
            let start = unsafe { *length };
            let marked = destination.cast::<DropTracker>().wrapping_add(witness);
            assert!(count <= destination.len());

            let mut index = 0;
            #[kani::loop_invariant(
                index <= count
                    && start <= usize::MAX - count
                    // SAFETY: `length` remains valid across the loop in the active harness frame.
                    && unsafe { *length == start + index }
                    // SAFETY: When `witness < index <= count`, `marked` has already been initialized.
                    && (index <= witness || unsafe { (*marked).0 == expected })
            )]
            #[kani::loop_modifies(&raw mut index, length, destination)]
            while index < count {
                // Zip's random-access fold visits exactly these pairs in this order.
                // The accumulator function contains the original map and for_each closures.
                // SAFETY: `index < count == zip.size_hint().0` and `A`, `B` implement `TrustedRandomAccessNoCoerce`.
                acc = f(acc, unsafe { zip.__iterator_get_unchecked(index) });
                index += 1;
            }
            acc
        }
    }

    #[kani::proof]
    #[kani::stub(
        <core::iter::Zip<
            core::slice::Iter<DropTracker>,
            core::slice::IterMut<core::mem::MaybeUninit<DropTracker>>,
        > as core::iter::adapters::zip::ZipImpl<
            core::slice::Iter<DropTracker>,
            core::slice::IterMut<core::mem::MaybeUninit<DropTracker>>,
        >>::fold,
        DropTrackerFold::fold
    )]
    fn verify_vec_spec_extend_from_within_drop_tracker() {
        let (mut vec, marker): (Vec<DropTracker>, _) = arbitrary_vec(Global);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let start: usize = kani::any_where(|start| *start <= len);
        let end: usize = kani::any_where(|end| start <= *end && *end <= len);
        let count = end - start;
        kani::assume(count <= cap - len);
        let direct = kani::any::<bool>();
        let witness = slot(count);
        let expected = if count > 0 { vec[start + witness].0 } else { 1 };
        let before = drops();

        kani::cover(
            small_witness::<DropTracker>(cap) && count == 0,
            "empty source with no cloning",
        );
        kani::cover(
            small_witness::<DropTracker>(cap) && (count > 1 && direct),
            "invoke multiple clones through the default implementation",
        );
        kani::cover(
            small_witness::<DropTracker>(cap) && (count > 1 && !direct),
            "invoke multiple clones through the public method",
        );
        kani::cover(
            small_witness::<DropTracker>(cap)
                && (marker.is_some_and(|m| count > 0 && m.index == start + witness)),
            "clone the marked source slot",
        );

        // SAFETY: `len <= cap`, so `vec.as_mut_ptr().add(len)` is in bounds of `vec`'s allocation.
        let dst = unsafe { vec.as_mut_ptr().add(len).cast() };
        set_clone_frame(CloneFrame {
            length: &raw mut vec.len,
            destination: ptr::slice_from_raw_parts_mut(dst, count),
            witness,
            expected,
        });
        if direct {
            // SAFETY: `count <= cap - len` and `start..end` is within `0..len`.
            unsafe { vec.spec_extend_from_within(start..end) };
        } else {
            vec.extend_from_within(start..end);
        }
        assert_parts(&vec, ptr, len + count, cap);
        assert_eq!(drops(), before);
        check_marker(&vec[..len], marker);
        if count > 0 {
            assert!(vec[len + witness].has_marker(expected));
        }
        finish(vec);
    }

    fn run_real_zip_fold<const N: usize>(
        src: &[DropTracker; 3],
        dst_real: &mut [MaybeUninit<DropTracker>; 3],
        len_real: &mut usize,
    ) {
        // Execute real `ZipImpl::fold` on `Range<usize>` (`TrustedRandomAccessNoCoerce`, constant
        // trip count `N`, no pointer subtraction) so CBMC unrolls it without unwind bounds.
        iter::zip(0..N, 0..N)
            .map(|(i, j)| {
                assert_eq!(i, j);
                dst_real[j].write(src[i].clone());
            })
            .for_each(|_| *len_real += 1);
    }

    // Supplementary bounded refinement check comparing `DropTrackerFold::fold` against the
    // real `Zip::fold` on constant lengths 0..=3 without unwind bounds.
    #[kani::proof]
    fn verify_vec_zip_fold_stub_refinement() {
        let count: usize = kani::any_where(|n| *n <= 3);
        let src = [
            DropTracker::with_marker(symbolic_marker()),
            DropTracker::with_marker(symbolic_marker()),
            DropTracker::with_marker(symbolic_marker()),
        ];
        let mut dst_real: [MaybeUninit<DropTracker>; 3] = [const { MaybeUninit::uninit() }; 3];
        let mut dst_stub: [MaybeUninit<DropTracker>; 3] = [const { MaybeUninit::uninit() }; 3];
        let mut len_real = 0usize;
        let mut len_stub = 0usize;
        let witness = slot(count);
        let expected = if count > 0 { src[witness].0 } else { 1 };
        let before = drops();

        kani::cover(count == 0, "empty zip fold equivalence");
        kani::cover(count == 1, "single-element zip fold equivalence");
        kani::cover(count == 3, "multi-element zip fold equivalence");

        match count {
            0 => run_real_zip_fold::<0>(&src, &mut dst_real, &mut len_real),
            1 => run_real_zip_fold::<1>(&src, &mut dst_real, &mut len_real),
            2 => run_real_zip_fold::<2>(&src, &mut dst_real, &mut len_real),
            3 => run_real_zip_fold::<3>(&src, &mut dst_real, &mut len_real),
            _ => unreachable!(),
        }

        set_clone_frame(CloneFrame {
            length: &raw mut len_stub,
            destination: ptr::slice_from_raw_parts_mut(dst_stub.as_mut_ptr(), count),
            witness,
            expected,
        });
        DropTrackerFold::fold(iter::zip(0..count, 0..count), (), |(), (i, j)| {
            assert_eq!(i, j);
            dst_stub[j].write(src[i].clone());
            len_stub += 1;
        });

        assert_eq!(len_real, count);
        assert_eq!(len_stub, count);
        assert_eq!(drops(), before);
        if count > 0 {
            // SAFETY: Both folds initialized slots `0..count` and `witness < count`.
            let (real_item, stub_item) = unsafe {
                (dst_real[witness].assume_init_ref(), dst_stub[witness].assume_init_ref())
            };
            assert!(real_item.has_marker(expected));
            assert!(stub_item.has_marker(expected));
        }
        for i in 0..3 {
            if i < count {
                // SAFETY: Both folds initialized slots `0..count`; each slot is dropped once here.
                unsafe {
                    dst_real[i].assume_init_drop();
                    dst_stub[i].assume_init_drop();
                }
            }
        }
        drop(src);
        assert_eq!(drops(), before.wrapping_add(3 + 2 * count));
    }

    struct SymbolicTrustedIter<T, const CHECK_VALUES: bool> {
        remaining: usize,
        value: u8,
        start: usize,
        witness: usize,
        _marker: PhantomData<T>,
    }

    impl<T: Shape + Copy, const CHECK_VALUES: bool> Iterator for SymbolicTrustedIter<T, CHECK_VALUES> {
        type Item = T;

        fn next(&mut self) -> Option<T> {
            if self.remaining == 0 {
                return None;
            }
            self.remaining -= 1;
            Some(T::with_marker(self.value))
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            (self.remaining, Some(self.remaining))
        }

        fn for_each<F: FnMut(T)>(mut self, mut f: F) {
            let count = self.remaining;
            let Some(first) = self.next() else { return };
            arm_len_observation();
            f(first);
            let length = finish_len_observation();

            let Self { value, start, witness, .. } = self;
            let base = tracked_base::<T>();
            let destination = ptr::slice_from_raw_parts_mut(base.wrapping_add(start), count);
            let marked = destination.cast::<T>().wrapping_add(witness);
            let mut index = 1;
            #[kani::loop_invariant(
                1 <= index && index <= count
                    && start <= usize::MAX - count
                    // SAFETY: `length` points to `SetLenOnDrop::local_len` in `extend_trusted`.
                    && unsafe { *length == start + index }
                    // SAFETY: When `witness < index <= count`, `marked` has already been written.
                    && (!CHECK_VALUES || witness >= index || unsafe { (*marked).has_marker(value) })
            )]
            #[kani::loop_modifies(&raw mut index, length, destination)]
            while index < count {
                f(T::with_marker(value));
                index += 1;
            }
        }
    }

    // SAFETY: `next` and `for_each` yield exactly `self.remaining` items, matching `size_hint`.
    unsafe impl<T: Shape + Copy, const CHECK_VALUES: bool> iter::TrustedLen
        for SymbolicTrustedIter<T, CHECK_VALUES>
    {
    }

    fn extend_trusted_proof<T: Shape + Copy, const CHECK_VALUES: bool>() {
        let (mut vec, marker) = arbitrary_vec::<T, _>(TrackAlloc);
        let (ptr, len, cap) = (vec.as_ptr(), vec.len(), vec.capacity());
        let count: usize = kani::any();
        check_reserve_size::<T>(len, count);
        let value = symbolic_marker();
        let witness = slot(count);

        kani::cover(small_witness::<T>(cap) && count == 0, "empty trusted iterator");
        kani::cover(small_witness::<T>(cap) && count == 1, "execute the peeled iteration");
        kani::cover(
            small_witness::<T>(cap) && (count > 1 && count <= cap - len),
            "continue past the peeled iteration without growing",
        );
        kani::cover(
            small_witness::<T>(cap) && (count > 1 && count > cap - len),
            "grow capacity before extending via trusted iterator",
        );
        kani::cover(
            small_witness::<T>(cap) && (0 < witness && witness < count),
            "observe an element written by the loop",
        );

        set_tracked_base(vec.as_mut_ptr().cast());
        vec.extend_trusted(SymbolicTrustedIter::<T, CHECK_VALUES> {
            remaining: count,
            value,
            start: len,
            witness,
            _marker: PhantomData,
        });
        assert_eq!(vec.len(), len + count);
        assert!(vec.capacity() >= vec.len());
        assert!(vec.as_ptr().is_aligned());
        if count <= cap - len {
            assert_parts(&vec, ptr, len + count, cap);
        }
        if CHECK_VALUES {
            check_marker(&vec[..len], marker);
            if count > 0 {
                assert!(vec[len + witness].has_marker(value));
            }
        }
        finish(vec);
    }

    #[kani::proof]
    fn verify_vec_extend_trusted_symbolic_iteration() {
        extend_trusted_proof::<u8, true>();
    }

    #[kani::proof]
    fn verify_vec_extend_trusted_large() {
        // Omit post-write reads on `LargeElem` (2,048B) so CBMC slices its 2,047 padding bytes.
        extend_trusted_proof::<LargeElem, false>();
    }

    struct OversizedTrustedIter;

    impl Iterator for OversizedTrustedIter {
        type Item = u8;

        fn next(&mut self) -> Option<u8> {
            Some(1)
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            (usize::MAX, None)
        }
    }

    // SAFETY: An infinite iterator always has more remaining items than `usize` can represent.
    unsafe impl iter::TrustedLen for OversizedTrustedIter {}

    #[kani::proof]
    #[kani::should_panic]
    fn verify_vec_extend_trusted_unknown_upper_bound() {
        let (mut vec, _) = arbitrary_vec::<u8, _>(Global);
        let cap = vec.capacity();
        kani::cover(
            small_witness::<u8>(cap) && vec.len() == 0,
            "reject an infinite iterator for an empty vector",
        );
        kani::cover(
            small_witness::<u8>(cap) && vec.len() > 0,
            "reject an infinite iterator before touching existing values",
        );
        vec.extend_trusted(OversizedTrustedIter);
        kani::assert(false, "an oversized trusted iterator must panic before iteration");
    }
}
