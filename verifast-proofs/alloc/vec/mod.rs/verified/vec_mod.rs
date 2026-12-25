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

#[stable(feature = "extract_if", since = "1.87.0")]
pub use self::extract_if::ExtractIf;
use crate::alloc::{Allocator, AllocatorNightly, Global};
use crate::borrow::{Cow, ToOwned};
use crate::boxed::Box;
use crate::collections::TryReserveError;
use crate::raw_vec::RawVec;

//@ use std::alloc::{alloc_id_t, Allocator, Layout, alloc_block_in};
//@ use raw_vec::RawVec;
//@ use std::option::Option;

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

#[cfg(all(kani, not(no_global_oom_handling)))]
#[unstable(feature = "kani", issue = "none")]
mod verify_ch23;

/// Kani-only: check of expressible documented `Vec` raw-parts layout invariants
/// (see module docs). Checks `length <= capacity`, non-null and alignment of `ptr`,
/// `Layout::array::<T>(capacity)` fitting within `isize::MAX` bytes,
/// `ub_checks::can_write` across `0..capacity`, `ub_checks::can_dereference`
/// across `0..length` (pointer validity, alignment, and in-bounds readability only;
/// does not prove initialization or value validity), and in-bounds byte extent of
/// at least `capacity * size_of::<T>()` (permitting legal over-allocated and
/// non-zero-offset arena custom-allocator blocks). Remaining caller safety
/// obligations NOT checked by this predicate remain documented caller obligations:
/// (1) the first `length` elements are initialized to valid values of `T`,
/// (2) `ptr` was allocated via the matching `Allocator` instance, and (3) `ptr`
/// was allocated with `T`'s exact alignment and a fitting layout
/// (`requested_size <= capacity * size_of::<T>() <= actual_size`).
#[cfg(kani)]
fn vec_parts_valid<T>(ptr: *mut T, length: usize, capacity: usize) -> bool {
    length <= capacity
        && !ptr.is_null()
        && ptr.is_aligned()
        && (T::IS_ZST || crate::alloc::Layout::array::<T>(capacity).is_ok())
        && ub_checks::can_write(ptr::slice_from_raw_parts_mut(ptr, capacity))
        && ub_checks::can_dereference(ptr::slice_from_raw_parts(ptr as *const T, length))
        && (T::IS_ZST
            || capacity == 0
            || kani::mem::is_inbounds(ptr::slice_from_raw_parts(
                ptr as *const u8,
                capacity * mem::size_of::<T>(),
            )))
}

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
/*@

fix Vec::alloc<T, A>(v: Vec<T, A>) -> A { v.buf.alloc() }

pred Vec<T, A>(t: thread_id_t, self: Vec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize, length: usize) =
    RawVec(t, self.buf, alloc_id, ptr, capacity) &*& length == self.len &*& 0 <= length &*& length <= capacity;

lem Vec_inv2<T, A>()
    req Vec::<T, A>(?t, ?self_, ?alloc_id, ?ptr, ?capacity, ?length);
    ens Vec::<T, A>(t, self_, alloc_id, ptr, capacity, length) &*&
        lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
        ptr != 0 &*& 0 <= length &*& length <= capacity &*&
        length <= std::mem::MAX_SLICE_LEN::<T>() &*&
        if std::mem::size_of::<T>() == 0 { capacity == usize::MAX } else { capacity <= isize::MAX &*& length <= isize::MAX / std::mem::size_of::<T>() };
{
    open Vec(t, self_, alloc_id, ptr, capacity, length);
    raw_vec::RawVec_inv2();
    if std::mem::size_of::<T>() != 0 {
        assert Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride));
        std::alloc::Layout_repeat_some(Layout::new::<T>(), capacity);
        std::alloc::Layout_inv(Layout::new::<T>());
        std::alloc::Layout_inv(allocLayout);
        div_rem_nonneg(isize::MAX, std::mem::size_of::<T>());
        let len = length;
        if len > isize::MAX / std::mem::size_of::<T>() {
            mul_mono_l(isize::MAX / std::mem::size_of::<T>() + 1, len, std::mem::size_of::<T>());
            assert (isize::MAX / std::mem::size_of::<T>() + 1) * std::mem::size_of::<T>() <= len * std::mem::size_of::<T>();
            assert isize::MAX < (isize::MAX / std::mem::size_of::<T>() + 1) * std::mem::size_of::<T>();
            mul_mono_l(std::mem::size_of::<T>(), stride, capacity);
            assert capacity * std::mem::size_of::<T>() <= allocLayout.size();
            mul_mono_l(len, capacity, std::mem::size_of::<T>());
            assert len * std::mem::size_of::<T>() <= allocLayout.size();
            div_rem_nonneg(isize::MAX, allocLayout.align());
            //assert allocLayout.size() <= isize::MAX;
            assert false;
        }
    }
    close Vec(t, self_, alloc_id, ptr, capacity, length);
    std::mem::MAX_SLICE_LEN_def::<T>();
}

lem Vec_inv<T, A>()
    req Vec::<T, A>(?t, ?self_, ?alloc_id, ?ptr, ?capacity, ?length);
    ens Vec::<T, A>(t, self_, alloc_id, ptr, capacity, length) &*&
        lifetime_inclusion(lft_of_type::<A>(), alloc_id.lft) == true &*&
        length <= std::mem::MAX_SLICE_LEN::<T>() &*&
        ptr != 0 &*& 0 <= length &*& length <= capacity &*& capacity <= usize::MAX;
{
    Vec_inv2();
}

lem Vec_send_<T, A>(t1: thread_id_t)
    req type_interp::<A>() &*& is_Send(typeid(A)) == true &*& Vec::<T, A>(?t0, ?v, ?alloc_id, ?ptr, ?capacity, ?length);
    ens type_interp::<A>() &*& Vec::<T, A>(t1, v, alloc_id, ptr, capacity, length);
{
    open Vec(t0, v, alloc_id, ptr, capacity, length);
    raw_vec::RawVec_send_(t1);
    close Vec(t1, v, alloc_id, ptr, capacity, length);
}

pred<T, A> <Vec<T, A>>.own(t, v) =
    Vec(t, v, ?alloc_id, ?ptr, ?capacity, ?len) &*&
    array_at_lft(alloc_id.lft, ptr, len, ?elems) &*& foreach(elems, own(t)) &*&
    array_at_lft_(alloc_id.lft, ptr + len, capacity - len, _);

lem array_at_lft_own_mono<T0, T1>(k: lifetime_t, t: thread_id_t, p: *T0, n: usize)
    req array_at_lft::<T0>(k, p, n, ?elems) &*& foreach(elems, own::<T0>(t)) &*&
        type_interp::<T0>() &*& type_interp::<T1>() &*&
        is_subtype_of::<T0, T1>() == true &*&
        std::mem::size_of::<T0>() == std::mem::size_of::<T1>() &*&
        std::mem::align_of::<T0>() == std::mem::align_of::<T1>();
    ens array_at_lft::<T1>(k, p as *T1, n, ?elems1) &*& foreach(elems1, own::<T1>(t)) &*&
        type_interp::<T0>() &*& type_interp::<T1>();
{
    open array_at_lft::<T0>(k, p, n, elems);
    open foreach(elems, own::<T0>(t));
    if n == 0 {
        close foreach::<T1>([], own::<T1>(t));
        close array_at_lft::<T1>(k, p as *T1, 0, []);
    } else {
        assert elems == cons(?x, ?xs);
        open own::<T0>(t)(x);
        own_mono::<T0, T1>(t, x);
        open points_to_at_lft::<T0>(k, p, x);
        to_u8s__at_lft::<T0>(p);
        assert array_at_lft_(k, p as *u8, std::mem::size_of::<T0>(), ?bs);
        from_u8s__at_lft::<T1>(p as *T1);
        // Rust subtyping preserves value bit representation (verifast#610).
        assume(of_u8s_::<T1>(bs) == some(upcast::<T0, T1>(x)));
        close points_to_at_lft::<T1>(k, p as *T1, upcast::<T0, T1>(x));
        array_at_lft_own_mono::<T0, T1>(k, t, p + 1, n - 1);
        assert array_at_lft::<T1>(k, (p + 1) as *T1, n - 1, ?elems1_tail);
        close own::<T1>(t)(upcast::<T0, T1>(x));
        close foreach::<T1>(cons(upcast::<T0, T1>(x), elems1_tail), own::<T1>(t));
        close array_at_lft::<T1>(k, p as *T1, n, cons(upcast::<T0, T1>(x), elems1_tail));
    }
}

lem Vec_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& vec::Vec_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*& vec::Vec_own::<T1, A1>(t, vec::Vec::<T1, A1> { buf: upcast(v.buf), len: upcast(v.len) });
{
    open <Vec<T0, A0>>.own(t, v);
    open Vec::<T0, A0>(t, v, ?alloc_id, ?ptr, ?capacity, ?len);
    raw_vec::RawVec_mono::<T0, T1, A0, A1>(t, v.buf);
    // upcast on usize and RawVec<T, A> (verifast#610).
    assume(upcast::<usize, usize>(v.len) == v.len);
    assume(upcast::<RawVec<T0, A0>, RawVec<T1, A1>>(v.buf) == raw_vec::RawVec::<T1, A1> { inner: upcast(v.buf.inner) });
    array_at_lft_own_mono::<T0, T1>(alloc_id.lft, t, ptr, len);
    array_at_lft__to_u8s_at_lft_::<T0>(ptr + len, capacity - len);
    u8s_at_lft__to_array_at_lft_::<T1>((ptr as *T1) + len, capacity - len);
    let v1 = vec::Vec::<T1, A1> { buf: upcast(v.buf), len: upcast(v.len) };
    close Vec::<T1, A1>(t, v1, alloc_id, ptr as *T1, capacity, len);
    close <Vec<T1, A1>>.own(t, v1);
}

lem Vec_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(Vec<T, A>)) == true &*& Vec_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& Vec_own::<T, A>(t1, v);
{
    open <Vec<T, A>>.own(t0, v);
    Vec_send_(t1);
    {
        lem iter()
            req foreach::<T>(?elems, own(t0)) &*& type_interp::<T>();
            ens foreach(elems, own(t1)) &*& type_interp::<T>();
        {
            open foreach(elems, own(t0));
            match elems {
                nil => {}
                cons(elem, elems0) => {
                    open own::<T>(t0)(elem);
                    Send::send(t0, t1, elem);
                    close own::<T>(t1)(elem);
                    iter();
                }
            }
            close foreach(elems, own(t1));
        }
        iter();
    }
    close <Vec<T, A>>.own(t1, v);
}

pred_ctor Vec_frac_borrow_content<T, A>(l: *Vec<T, A>, length: usize)(;) = (*l).len |-> length &*& struct_Vec_padding(l);

pred Vec_share_<T, A>(k: lifetime_t, t: thread_id_t, l: *Vec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize, length: usize) =
    pointer_within_limits(&(*l).buf) == true &*&
    [_]raw_vec::RawVec_share_(k, t, &(*l).buf, alloc_id, ptr, capacity) &*& length <= capacity &*&
    [_]frac_borrow(k, Vec_frac_borrow_content(l, length));

lem Vec_share__inv<T, A>()
    req [_]Vec_share_::<T, A>(?k, ?t, ?l, ?alloc_id, ?ptr, ?capacity, ?length);
    ens length <= std::mem::MAX_SLICE_LEN::<T>() &*&
        if std::mem::size_of::<T>() == 0 { true } else { length <= isize::MAX / std::mem::size_of::<T>() };
{
    open Vec_share_(k, t, l, alloc_id, ptr, capacity, length);
    raw_vec::RawVec_share__inv();
    if std::mem::size_of::<T>() != 0 {
        assert Layout::new::<T>().repeat(capacity) == some(pair(?allocLayout, ?stride));
        std::alloc::Layout_repeat_some(Layout::new::<T>(), capacity);
        std::alloc::Layout_inv(Layout::new::<T>());
        std::alloc::Layout_inv(allocLayout);
        div_rem_nonneg(isize::MAX, std::mem::size_of::<T>());
        let len = length;
        if len > isize::MAX / std::mem::size_of::<T>() {
            mul_mono_l(isize::MAX / std::mem::size_of::<T>() + 1, len, std::mem::size_of::<T>());
            assert (isize::MAX / std::mem::size_of::<T>() + 1) * std::mem::size_of::<T>() <= len * std::mem::size_of::<T>();
            assert isize::MAX < (isize::MAX / std::mem::size_of::<T>() + 1) * std::mem::size_of::<T>();
            mul_mono_l(std::mem::size_of::<T>(), stride, capacity);
            assert capacity * std::mem::size_of::<T>() <= allocLayout.size();
            mul_mono_l(len, capacity, std::mem::size_of::<T>());
            assert len * std::mem::size_of::<T>() <= allocLayout.size();
            div_rem_nonneg(isize::MAX, allocLayout.align());
            //assert allocLayout.size() <= isize::MAX;
            assert false;
        }
    }
    std::mem::MAX_SLICE_LEN_def::<T>();
}

pred Vec_share_end_token<T, A>(k: lifetime_t, t: thread_id_t, l: *Vec<T, A>, alloc_id: alloc_id_t, ptr: *T, capacity: usize, length: usize) =
    raw_vec::RawVec_share_end_token(k, t, &(*l).buf, alloc_id, ptr, capacity) &*& length <= capacity &*&
    borrow_end_token(k, Vec_frac_borrow_content(l, length));

lem Vec_share__mono<T, A>(k: lifetime_t, k1: lifetime_t, l: *Vec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& [_]Vec_share_::<T, A>(k, ?t, l, ?alloc_id, ?ptr, ?capacity, ?length) &*& lifetime_inclusion(k1, k) == true;
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Vec_share_::<T, A>(k1, t, l, alloc_id, ptr, capacity, length);
{
    open Vec_share_(k, t, l, alloc_id, ptr, capacity, length);
    raw_vec::RawVec_share__mono(k, k1, t, &(*l).buf);
    frac_borrow_mono(k, k1, Vec_frac_borrow_content(l, length));
    close Vec_share_(k1, t, l, alloc_id, ptr, capacity, length);
    leak Vec_share_(k1, t, l, alloc_id, ptr, capacity, length);
}

lem Vec_sync_<T, A>(t1: thread_id_t)
    req type_interp::<A>() &*& [_]Vec_share_::<T, A>(?k, ?t, ?l, ?alloc_id, ?ptr, ?capacity, ?length) &*& is_Sync(typeid(Vec<T, A>)) == true;
    ens type_interp::<A>() &*& [_]Vec_share_(k, t1, l, alloc_id, ptr, capacity, length);
{
    open Vec_share_(k, t, l, alloc_id, ptr, capacity, length);
    raw_vec::RawVec_sync_(t1);
    close Vec_share_(k, t1, l, alloc_id, ptr, capacity, length);
    leak Vec_share_(k, t1, l, alloc_id, ptr, capacity, length);
}

lem share_Vec<T, A>(k: lifetime_t, l: *Vec<T, A>)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& *l |-> ?self_ &*& Vec(?t, self_, ?alloc_id, ?ptr, ?capacity, ?length);
    ens [q]lifetime_token(k) &*& [_]Vec_share_(k, t, l, alloc_id, ptr, capacity, length) &*& Vec_share_end_token(k, t, l, alloc_id, ptr, capacity, length);
{
    open Vec(t, self_, alloc_id, ptr, capacity, length);
    open_points_to(l);
    close_points_to(&(*l).buf);
    raw_vec::share_RawVec(k, &(*l).buf);
    close Vec_frac_borrow_content::<T, A>(l, length)();
    borrow(k, Vec_frac_borrow_content(l, length));
    full_borrow_into_frac(k, Vec_frac_borrow_content(l, length));
    close Vec_share_(k, t, l, alloc_id, ptr, capacity, length);
    leak Vec_share_(k, t, l, alloc_id, ptr, capacity, length);
    close Vec_share_end_token(k, t, l, alloc_id, ptr, capacity, length);
}

lem end_share_Vec<T, A>(l: *Vec<T, A>)
    nonghost_callers_only
    req Vec_share_end_token(?k, ?t, l, ?alloc_id, ?ptr, ?capacity, ?length) &*& [_]lifetime_dead_token(k);
    ens *l |-> ?self_ &*& Vec(t, self_, alloc_id, ptr, capacity, length);
{
    open Vec_share_end_token(k, t, l, alloc_id, ptr, capacity, length);
    raw_vec::end_share_RawVec(&(*l).buf);
    borrow_end(k, Vec_frac_borrow_content(l, length));
    open Vec_frac_borrow_content::<T, A>(l, length)();
    assert *l |-> ?self_;
    close Vec(t, self_, alloc_id, ptr, capacity, length);
}

lem init_ref_Vec_<T, A>(l: *Vec<T, A>)
    nonghost_callers_only
    req ref_init_perm(l, ?l0) &*& [_]Vec_share_(?k, ?t, l0, ?alloc_id, ?ptr, ?capacity, ?length) &*& [?q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& [_]Vec_share_(k, t, l, alloc_id, ptr, capacity, length) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open Vec_share_::<T, A>(k, t, l0, alloc_id, ptr, capacity, length);
    open_ref_init_perm_Vec(l);
    raw_vec::init_ref_RawVec_(&(*l).buf);
    frac_borrow_sep(k, ref_initialized_(&(*l).buf), Vec_frac_borrow_content(l0, length));
    open_frac_borrow_strong_(k, sep_(ref_initialized_(&(*l).buf), Vec_frac_borrow_content(l0, length)), q);
    open [?f]sep_(ref_initialized_(&(*l).buf), Vec_frac_borrow_content(l0, length))();
    open [f]ref_initialized_::<RawVec<T, A>>(&(*l).buf)();
    open [f]Vec_frac_borrow_content::<T, A>(l0, length)();
    init_ref_readonly(&(*l).len, 1/2);
    init_ref_padding_Vec(l, 1/2);
    {
        pred P() = ref_padding_initialized(l);
        close [1 - f]P();
        close_ref_initialized_Vec(l);
        open [1 - f]P();
    }
    close [f]ref_initialized_::<Vec<T, A>>(l)();
    close scaledp(f, ref_initialized_(l))();
    close [f/2]Vec_frac_borrow_content::<T, A>(l, length)();
    close scaledp(f/2, Vec_frac_borrow_content(l, length))();
    close sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, Vec_frac_borrow_content(l, length)))();
    {
        pred Ctx() =
            [f/2](*l0).len |-> length &*& ref_readonly_end_token(&(*l).len, &(*l0).len, f/2) &*& [1 - f]ref_initialized(&(*l).len) &*&
            [f/2]struct_Vec_padding(l0) &*& ref_padding_end_token(l, l0, f/2) &*& [1 - f]ref_padding_initialized(l);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(
            Ctx,
            sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, Vec_frac_borrow_content(l, length))),
            f,
            sep_(ref_initialized_(&(*l).buf), Vec_frac_borrow_content(l0, length))
        )() {
            open Ctx();
            open sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, Vec_frac_borrow_content(l, length)))();
            open scaledp(f, ref_initialized_(l))();
            open [f]ref_initialized_::<Vec<T, A>>(l)();
            open scaledp(f/2, Vec_frac_borrow_content(l, length))();
            open [f/2]Vec_frac_borrow_content::<T, A>(l, length)();
            open_ref_initialized_Vec(l);
            end_ref_readonly(&(*l).len);
            end_ref_padding_Vec(l);
            close [f]ref_initialized_::<RawVec<T, A>>(&(*l).buf)();
            close [f]Vec_frac_borrow_content::<T, A>(l0, length)();
            close [f]sep_(ref_initialized_(&(*l).buf), Vec_frac_borrow_content(l0, length))();
        } {
            close_frac_borrow_strong_();
        }
    }
    full_borrow_into_frac(k, sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, Vec_frac_borrow_content(l, length))));
    frac_borrow_split(k, scaledp(f, ref_initialized_(l)), scaledp(f/2, Vec_frac_borrow_content(l, length)));
    frac_borrow_implies_scaled(k, f, ref_initialized_(l));
    frac_borrow_implies_scaled(k, f/2, Vec_frac_borrow_content(l, length));
    ref_origin_min_addr((l as pointer).provenance);
    ref_origin_max_addr((l as pointer).provenance);
    close Vec_share_::<T, A>(k, t, l, alloc_id, ptr, capacity, length);
    leak Vec_share_(k, t, l, alloc_id, ptr, capacity, length);
}

lem init_ref_Vec_m<T, A>(l: *Vec<T, A>)
    req type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(l, ?l0) &*& [_]Vec_share_(?k, ?t, l0, ?alloc_id, ?ptr, ?capacity, ?length) &*& [?q]lifetime_token(k);
    ens type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Vec_share_(k, t, l, alloc_id, ptr, capacity, length) &*& [_]frac_borrow(k, ref_initialized_(l));
{
    open Vec_share_::<T, A>(k, t, l0, alloc_id, ptr, capacity, length);
    open_ref_init_perm_Vec(l);
    raw_vec::init_ref_RawVec_m(&(*l).buf);
    frac_borrow_sep(k, ref_initialized_(&(*l).buf), Vec_frac_borrow_content(l0, length));
    open_frac_borrow_strong__m(k, sep_(ref_initialized_(&(*l).buf), Vec_frac_borrow_content(l0, length)), q);
    open [?f]sep_(ref_initialized_(&(*l).buf), Vec_frac_borrow_content(l0, length))();
    open [f]ref_initialized_::<RawVec<T, A>>(&(*l).buf)();
    open [f]Vec_frac_borrow_content::<T, A>(l0, length)();
    init_ref_readonly(&(*l).len, 1/2);
    init_ref_padding_Vec(l, 1/2);
    {
        pred P() = ref_padding_initialized(l);
        close [1 - f]P();
        close_ref_initialized_Vec(l);
        open [1 - f]P();
    }
    close [f]ref_initialized_::<Vec<T, A>>(l)();
    close scaledp(f, ref_initialized_(l))();
    close [f/2]Vec_frac_borrow_content::<T, A>(l, length)();
    close scaledp(f/2, Vec_frac_borrow_content(l, length))();
    close sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, Vec_frac_borrow_content(l, length)))();
    {
        pred Ctx() =
            [f/2](*l0).len |-> length &*& ref_readonly_end_token(&(*l).len, &(*l0).len, f/2) &*& [1 - f]ref_initialized(&(*l).len) &*&
            [f/2]struct_Vec_padding(l0) &*& ref_padding_end_token(l, l0, f/2) &*& [1 - f]ref_padding_initialized(l);
        close Ctx();
        produce_lem_ptr_chunk restore_frac_borrow(
            Ctx,
            sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, Vec_frac_borrow_content(l, length))),
            f,
            sep_(ref_initialized_(&(*l).buf), Vec_frac_borrow_content(l0, length))
        )() {
            open Ctx();
            open sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, Vec_frac_borrow_content(l, length)))();
            open scaledp(f, ref_initialized_(l))();
            open [f]ref_initialized_::<Vec<T, A>>(l)();
            open scaledp(f/2, Vec_frac_borrow_content(l, length))();
            open [f/2]Vec_frac_borrow_content::<T, A>(l, length)();
            open_ref_initialized_Vec(l);
            end_ref_readonly(&(*l).len);
            end_ref_padding_Vec(l);
            close [f]ref_initialized_::<RawVec<T, A>>(&(*l).buf)();
            close [f]Vec_frac_borrow_content::<T, A>(l0, length)();
            close [f]sep_(ref_initialized_(&(*l).buf), Vec_frac_borrow_content(l0, length))();
        } {
            close_frac_borrow_strong__m();
        }
    }
    full_borrow_into_frac_m(k, sep_(scaledp(f, ref_initialized_(l)), scaledp(f/2, Vec_frac_borrow_content(l, length))));
    frac_borrow_split(k, scaledp(f, ref_initialized_(l)), scaledp(f/2, Vec_frac_borrow_content(l, length)));
    frac_borrow_implies_scaled(k, f, ref_initialized_(l));
    frac_borrow_implies_scaled(k, f/2, Vec_frac_borrow_content(l, length));
    ref_origin_min_addr((l as pointer).provenance);
    ref_origin_max_addr((l as pointer).provenance);
    close Vec_share_::<T, A>(k, t, l, alloc_id, ptr, capacity, length);
    leak Vec_share_(k, t, l, alloc_id, ptr, capacity, length);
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

pred<T, A> <Vec<T, A>>.share(k, t, l) =
    [_]Vec_share_(k, t, l, ?alloc_id, ?ptr, ?capacity, ?length) &*& [_]array_share::<T>(k, t, ptr, length);

pred_ctor array_at_lft_fbc<T>(k: lifetime_t, t: thread_id_t, p: *T, length: usize)() =
    array_at_lft(k, p, length, ?elems) &*& foreach(elems, own(t));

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

lem Vec_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *Vec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, Vec_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k) &*&
        ref_origin(l) == l;
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [_]Vec_share::<T, A>(k, t, l) &*& [q]lifetime_token(k);
{
    assume(lifetime_inclusion(k, lft_of_type::<T>()) && lifetime_inclusion(k, lft_of_type::<A>())); // TODO: Make this a precondition
    let klong = open_full_borrow_strong_m(k, Vec_full_borrow_content::<T, A>(t, l), q);
    open Vec_full_borrow_content::<T, A>(t, l)();
    open_points_to(l);
    open <Vec<T, A>>.own(t, ?self_);
    open Vec(t, self_, ?alloc_id, ?ptr, ?capacity, ?length);
    raw_vec::RawVec_inv();
    close_points_to(&(*l).buf);
    raw_vec::close_RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, capacity);
    close Vec_frac_borrow_content::<T, A>(l, length)();
    close array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, length)();
    close sep(Vec_frac_borrow_content(l, length), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, length))();
    close sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, capacity), sep(Vec_frac_borrow_content(l, length), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, length)))();
    {
        pred Ctx() = array_at_lft_(alloc_id.lft, ptr + length, capacity - length, _);
        close Ctx();

        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, capacity), sep(Vec_frac_borrow_content(l, length), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, length))),
            klong,
            Vec_full_borrow_content::<T, A>(t, l)
        )() {
            open Ctx();
            open sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, capacity), sep(Vec_frac_borrow_content(l, length), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, length)))();
            raw_vec::open_RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, capacity);
            open sep(Vec_frac_borrow_content(l, length), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, length))();
            open Vec_frac_borrow_content::<T, A>(l, length)();
            open array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, length)();
            open_points_to(l);
            let self1 = *l;
            close Vec(t, self1, alloc_id, ptr, capacity, length);
            close <Vec<T, A>>.own(t, self1);
            close_points_to(&(*l).buf);
            close Vec_full_borrow_content::<T, A>(t, l)();
        } {
            close_full_borrow_strong_m(klong, Vec_full_borrow_content::<T, A>(t, l), sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, capacity), sep(Vec_frac_borrow_content(l, length), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, length))));
            full_borrow_mono(klong, k, sep(raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, capacity), sep(Vec_frac_borrow_content(l, length), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, length))));
        }
    }
    full_borrow_split_m(k, raw_vec::RawVec_full_borrow_content_::<T, A>(t, &(*l).buf, alloc_id, ptr, capacity), sep(Vec_frac_borrow_content(l, length), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, length)));
    full_borrow_split_m(k, Vec_frac_borrow_content(l, length), array_at_lft_fbc::<T>(alloc_id.lft, t, ptr, length));
    raw_vec::close_RawVec_full_borrow(k, t, &(*l).buf, alloc_id, ptr, capacity);
    raw_vec::RawVec_share_full_(k, &(*l).buf);
    full_borrow_into_frac_m(k, Vec_frac_borrow_content(l, length));
    close Vec_share_(k, t, l, alloc_id, ptr, capacity, length);
    leak Vec_share_(k, t, l, alloc_id, ptr, capacity, length);
    lifetime_inclusion_trans(k, lft_of_type::<A>(), alloc_id.lft);
    array_at_lft_share_full(k, alloc_id.lft, t, ptr, length);
    close <Vec<T, A>>.share(k, t, l);
    leak <Vec<T, A>>.share(k, t, l);
}

lem Vec_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *_)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]Vec_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Vec_share::<T, A>(k1, t, l);
{
    open Vec_share::<T, A>(k, t, l);
    assert [_]Vec_share_(k, t, l, ?alloc_id, ?ptr, ?capacity, ?length);
    Vec_share__mono::<T, A>(k, k1, l);
    array_share_mono(k, k1, ptr);
    close Vec_share::<T, A>(k1, t, l);
    leak Vec_share::<T, A>(k1, t, l);
}

lem init_ref_Vec<T, A>(p: *Vec<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*& [_]Vec_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*& [_]Vec_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open <Vec<T, A>>.share(k, t, x);
    init_ref_Vec_m(p);
    close <Vec<T, A>>.share(k, t, p);
    leak <Vec<T, A>>.share(k, t, p);
}

lem Vec_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Sync(typeid(Vec<T, A>)) == true &*& [_]Vec_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Vec_share::<T, A>(k, t1, l);
{
    open <Vec<T, A>>.share(k, t0, l);
    assert [_]Vec_share_(k, t0, l, ?alloc_id, ?ptr, ?capacity, ?length);
    Vec_sync_(t1);
    array_sync(t1, ptr);
    close <Vec<T, A>>.share(k, t1, l);
    leak <Vec<T, A>>.share(k, t1, l);
}

lem array_at_lft_snoc<T>(k: lifetime_t, p: *T, n: usize)
    req array_at_lft::<T>(k, p, n, ?elems) &*& points_to_at_lft::<T>(k, p + n, ?x) &*& pointer_within_limits(p + n + 1) == true;
    ens array_at_lft::<T>(k, p, n + 1, append(elems, [x]));
{
    open array_at_lft::<T>(k, p, n, elems);
    if n == 0 {
        close array_at_lft::<T>(k, p + 1, 0, []);
        close array_at_lft::<T>(k, p, 1, [x]);
    } else {
        array_at_lft_snoc::<T>(k, p + 1, n - 1);
        close array_at_lft::<T>(k, p, n + 1, append(elems, [x]));
    }
}

lem foreach_take_own<T>(t: thread_id_t, xs: list<T>, m: usize)
    req foreach(xs, own::<T>(t)) &*& 0 <= m &*& m <= length(xs);
    ens foreach(take(m, xs), own::<T>(t));
{
    open foreach(xs, own::<T>(t));
    if m == 0 {
        close foreach([], own::<T>(t));
        close foreach(xs, own::<T>(t));
        leak foreach(xs, own::<T>(t));
    } else {
        match xs {
            nil => {}
            cons(h, tl) => {
                foreach_take_own::<T>(t, tl, m - 1);
                close foreach(cons(h, take(m - 1, tl)), own::<T>(t));
            }
        }
    }
}

lem array_at_lft_uncons<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize)
    req array_at_lft::<T>(k, p, n, ?xs) &*& foreach(xs, own::<T>(t)) &*& 0 < n;
    ens points_to_at_lft::<T>(k, p, ?v) &*& <T>.own(t, v) &*&
        array_at_lft::<T>(k, p + 1, n - 1, ?rest) &*& foreach(rest, own::<T>(t)) &*&
        xs == cons(v, rest);
{
    open array_at_lft::<T>(k, p, n, xs);
    assert points_to_at_lft::<T>(k, p, ?v);
    open foreach(xs, own::<T>(t));
    open own::<T>(t)(v);
}

lem array_at_lft_cons<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize)
    req points_to_at_lft::<T>(k, p, ?v) &*& <T>.own(t, v) &*&
        array_at_lft::<T>(k, p + 1, n, ?rest) &*& foreach(rest, own::<T>(t)) &*&
        pointer_within_limits(p) == true;
    ens array_at_lft::<T>(k, p, n + 1, cons(v, rest)) &*& foreach(cons(v, rest), own::<T>(t));
{
    close own::<T>(t)(v);
    close foreach(cons(v, rest), own::<T>(t));
    close array_at_lft::<T>(k, p, n + 1, cons(v, rest));
}

lem array_at_lft_unsnoc<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize)
    req array_at_lft::<T>(k, p, n, ?xs) &*& foreach(xs, own::<T>(t)) &*& 0 < n;
    ens array_at_lft::<T>(k, p, n - 1, ?pre) &*& foreach(pre, own::<T>(t)) &*&
        points_to_at_lft::<T>(k, p + (n - 1), ?v) &*& <T>.own(t, v);
{
    array_at_lft_split(p, n - 1);
    foreach_split(xs, own::<T>(t), n - 1);
    open array_at_lft::<T>(k, p + (n - 1), 1, ?last_ls);
    open array_at_lft::<T>(k, p + (n - 1) + 1, 0, _);
    assert points_to_at_lft::<T>(k, p + (n - 1), ?v);
    open foreach(last_ls, own::<T>(t));
    open foreach([], own::<T>(t));
    open own::<T>(t)(v);
}

lem array_at_lft_snoc_own<T>(k: lifetime_t, t: thread_id_t, p: *T, n: usize)
    req array_at_lft::<T>(k, p, n, ?pre) &*& foreach(pre, own::<T>(t)) &*&
        points_to_at_lft::<T>(k, p + n, ?v) &*& <T>.own(t, v) &*&
        pointer_within_limits(p + n + 1) == true;
    ens array_at_lft::<T>(k, p, n + 1, append(pre, [v])) &*& foreach(append(pre, [v]), own::<T>(t));
{
    array_at_lft_snoc::<T>(k, p, n);
    close own::<T>(t)(v);
    close foreach([], own::<T>(t));
    close foreach([v], own::<T>(t));
    foreach_append(pre, [v]);
}

lem array_at_lft_join_len<T>(k: lifetime_t, p: *T, n1: usize, n2: usize)
    req array_at_lft::<T>(k, p, n1, ?xs1) &*& array_at_lft::<T>(k, p + n1, n2, ?xs2);
    ens array_at_lft::<T>(k, p, n1 + n2, append(xs1, xs2));
{
    open array_at_lft::<T>(k, p, n1, xs1);
    match xs1 {
        nil => {}
        cons(x, xs1_tail) => {
            array_at_lft_join_len::<T>(k, p + 1, n1 - 1, n2);
            close array_at_lft::<T>(k, p, n1 + n2, cons(x, append(xs1_tail, xs2)));
        }
    }
}

@*/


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
    #[requires(vec_parts_valid(ptr, length, capacity))]
    #[ensures(|result| result.len() == length && result.as_ptr() == ptr as *const T && result.capacity() == if T::IS_ZST { usize::MAX } else { capacity })]
    pub const unsafe fn from_raw_parts(ptr: *mut T, length: usize, capacity: usize) -> Self {
        // SAFETY: Upheld by caller.
        unsafe { Self::from_raw_parts_in(ptr, length, capacity, Global) }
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
    #[requires(vec_parts_valid(ptr.as_ptr(), length, capacity))]
    #[ensures(|result| result.len() == length && result.as_ptr() == ptr.as_ptr() as *const T && result.capacity() == if T::IS_ZST { usize::MAX } else { capacity })]
    pub const unsafe fn from_parts(ptr: NonNull<T>, length: usize, capacity: usize) -> Self {
        // SAFETY: Upheld by caller.
        unsafe { Self::from_parts_in(ptr, length, capacity, Global) }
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
    pub const fn new_in(alloc: A) -> Self
    //@ req thread_token(?t) &*& Allocator(t, alloc, ?alloc_id);
    //@ ens thread_token(t) &*& Vec(t, result, alloc_id, ?ptr, ?cap, 0) &*& array_at_lft_(alloc_id.lft, ptr, cap, _);
    /*@
    safety_proof {
        std::alloc::open_Allocator_own(alloc);
        let r = call();
        assert Vec(_t, r, ?alloc_id, ?ptr, ?cap, 0);
        close array_at_lft::<T>(alloc_id.lft, ptr, 0, []);
        close foreach::<T>([], own::<T>(_t));
        close <Vec<T, A>>.own(_t, r);
    }
    @*/
    {
        let r = Vec { buf: RawVec::new_in(alloc), len: 0 };
        //@ assert RawVec::<T, A>(t, ?buf, alloc_id, ?ptr, ?cap);
        //@ close Vec(t, r, alloc_id, ptr, cap, 0);
        r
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
    pub const unsafe fn from_raw_parts_in(
        ptr: *mut T,
        length: usize,
        capacity: usize,
        alloc: A,
    ) -> Self {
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
    #[requires(vec_parts_valid(ptr.as_ptr(), length, capacity))]
    #[ensures(|result| result.len() == length && result.as_ptr() == ptr.as_ptr() as *const T && result.capacity() == if T::IS_ZST { usize::MAX } else { capacity })]
    pub const unsafe fn from_parts_in(
        ptr: NonNull<T>,
        length: usize,
        capacity: usize,
        alloc: A,
    ) -> Self {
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
    pub const fn into_raw_parts_with_allocator(self) -> (*mut T, usize, usize, A) {
        let mut me = ManuallyDrop::new(self);
        let len = me.len();
        let capacity = me.capacity();
        let ptr = me.as_mut_ptr();
        // ignore-tidy-undocumented-unsafe
        let alloc = unsafe { ptr::read(me.allocator()) };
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
    //@ req [_]Vec_share_(?k, currentThread, self, ?alloc_id, ?ptr, ?capacity, ?length) &*& [?q]lifetime_token(k);
    //@ ens [q]lifetime_token(k) &*& result == capacity;
    /*@
    safety_proof {
        open <Vec<T, A>>.share(?k, _t, self);
        call();
    }
    @*/
    {
        //@ open Vec_share_(k, currentThread, self, alloc_id, ptr, capacity, length);
        //@ let buf_ref = precreate_ref(&(*self).buf);
        //@ raw_vec::init_ref_RawVec_(buf_ref);
        //@ open_frac_borrow(k, ref_initialized_(buf_ref), q/2);
        //@ open [?f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        let r = self.buf.capacity();
        //@ close [f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        //@ close_frac_borrow(f, ref_initialized_(buf_ref));
        r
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
    /*@
    req thread_token(?t) &*& t == currentThread &*& *self |-> ?self0 &*&
        Vec(t, self0, ?alloc_id0, ?ptr0, ?cap0, ?len0) &*&
        array_at_lft(alloc_id0.lft, ptr0, len0, ?elems) &*&
        array_at_lft_(alloc_id0.lft, ptr0 + len0, cap0 - len0, _);
    @*/
    /*@
    ens thread_token(t) &*& *self |-> ?self1 &*&
        Vec(t, self1, alloc_id0, ?ptr1, ?cap1, len0) &*&
        len0 + additional <= cap1 &*&
        array_at_lft(alloc_id0.lft, ptr1, len0, elems) &*&
        array_at_lft_(alloc_id0.lft, ptr1 + len0, cap1 - len0, _);
    @*/
    /*@
    safety_proof {
        open <Vec<T, A>>.own(_t, ?self0);
        call();
        close <Vec<T, A>>.own(_t, *self);
    }
    @*/
    {
        //@ open Vec(t, self0, alloc_id0, ptr0, cap0, len0);
        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf);
        //@ assert array_at_lft_(alloc_id0.lft, ptr0 + len0, cap0 - len0, ?spare0);
        //@ array_at_lft_to_array_at_lft_(ptr0);
        //@ array_at_lft__join(ptr0);
        //@ take_append(len0, map(some, elems), spare0);
        self.buf.reserve(self.len, additional);
        //@ open_points_to(&(*self).buf);
        //@ close_points_to(self);
        //@ assert *self |-> ?self1 &*& raw_vec::RawVec(t, self1.buf, alloc_id0, ?ptr1, ?cap1);
        //@ array_at_lft__split(ptr1, len0);
        //@ array_at_lft__to_array_at_lft::<T>(ptr1, elems);
        //@ close Vec(t, self1, alloc_id0, ptr1, cap1, len0);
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
    pub fn shrink_to_fit(&mut self) {
        // The capacity is never less than the length, and there's nothing to do when
        // they are equal, so we can avoid the panic case in `RawVec::shrink_to_fit`
        // by only calling it with a greater capacity.
        if self.capacity() > self.len {
            self.buf.shrink_to_fit(self.len);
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
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*& Vec(t, self0, ?alloc_id, ?ptr, ?capacity, ?length) &*&
        if len >= length {
            ens thread_token(t) &*& *self |-> self0 &*& Vec(t, self0, alloc_id, ptr, capacity, length)
        } else {
            array_at_lft(alloc_id.lft, ptr + len, length - len, ?vs) &*& foreach(vs, own(t)) &*&
            ens thread_token(t) &*& *self |-> ?self1 &*& Vec(t, self1, alloc_id, ptr, capacity, len) &*&
                array_at_lft_(alloc_id.lft, ptr + len, length - len, _)
        };
    @*/
    //@ ens true;
    /*@
    safety_proof {
        open <Vec<T, A>>.own(_t, ?self0);
        assert Vec(_t, self0, ?alloc_id, ?ptr, ?capacity, ?length);
        if len < length {
            array_at_lft_split(ptr, len);
            assert foreach(?vs, _);
            foreach_split(vs, own(_t), len);
        }
        call();
        if len < length {
            array_at_lft__join(ptr + len);
        }
        assert Vec(_, ?self1, _, _, _, _);
        close <Vec<T, A>>.own(_t, self1);
    }
    @*/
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
            //@ open Vec(t, self0, alloc_id, ptr, capacity, length);
            //@ close Vec(t, self0, alloc_id, ptr, capacity, length);
            //@ Vec_inv2();
            if len >= self.len {
                return;
            }
            //@ assert array_at_lft(_, ptr + len, length - len, ?vs);
            let remaining_len = self.len - len;
            //@ Vec_inv2();
            //@ if std::mem::size_of::<T>() == 0 { } else { }
            let s = self.as_mut_ptr().add(len).cast_slice(remaining_len);
            //@ open_points_to(self);
            self.len = len;
            //@ let self2 = *self;
            //@ close_points_to(self);
            //@ open Vec(t, ?self1, alloc_id, ptr, capacity, length);
            //@ close Vec(t, self2, alloc_id, ptr, capacity, len);
            //@ close_points_to_slice_at_lft(s);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
            //@ open_points_to_at_lft(s, q);
            //@ close <[T]>.own(t, slice_of_elems(vs));
            ptr::drop_in_place(s);
            //@ close_points_to_at_lft_(s);
            //@ lifetime_token_trade_back(q, alloc_id.lft);
            //@ open_points_to_slice_at_lft_(s);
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
    pub const fn as_ptr(&self) -> *const T {
        // We shadow the slice method of the same name to avoid going through
        // `deref`, which creates an intermediate reference.
        self.buf.ptr()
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
    //@ req *self |-> ?self0 &*& Vec(currentThread, self0, ?alloc_id, ?ptr, ?capacity, ?length);
    //@ ens *self |-> ?self1 &*& Vec(currentThread, self1, alloc_id, ptr, capacity, length) &*& result == ptr;
    /*@
    safety_proof {
        open <Vec<T, A>>.own(_t, ?self0);
        call();
        close <Vec<T, A>>.own(_t, *self);
    }
    @*/
    {
        // We shadow the slice method of the same name to avoid going through
        // `deref_mut`, which creates an intermediate reference.
        //@ open Vec(currentThread, self0, alloc_id, ptr, capacity, length);
        //@ let k = begin_lifetime();
        //@ open_points_to(self);
        //@ close_points_to(&(*self).buf);
        //@ raw_vec::share_RawVec(k, &(*self).buf);
        //@ let buf_ref = precreate_ref(&(*self).buf);
        //@ raw_vec::init_ref_RawVec_(buf_ref);
        //@ open_frac_borrow(k, ref_initialized_(buf_ref), 1/2);
        //@ open [?f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        let r = self.buf.ptr();
        //@ close [f]ref_initialized_::<RawVec<T, A>>(buf_ref)();
        //@ close_frac_borrow(f, ref_initialized_(buf_ref));
        //@ end_lifetime(k);
        //@ raw_vec::end_share_RawVec(&(*self).buf);
        //@ close Vec(currentThread, *self, alloc_id, ptr, capacity, length);
        r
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
    pub const fn allocator(&self) -> &A {
        self.buf.allocator()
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
    #[cfg_attr(kani, kani::modifies(&self.len))]
    #[ensures(|_| self.len() == new_len)]
    #[ensures(|_| self.capacity() == old(self.capacity()) && self.as_ptr() == old(self.as_ptr()))]
    pub const unsafe fn set_len(&mut self, new_len: usize)
    //@ req *self |-> ?self0 &*& Vec(?t, self0, ?alloc_id, ?ptr, ?capacity, ?length) &*& new_len <= capacity;
    //@ ens *self |-> ?self1 &*& Vec(t, self1, alloc_id, ptr, capacity, new_len);
    {
        const fn precondition_check(new_len: usize, capacity: usize) {
            if !(new_len <= capacity) {
                let msg = concat!("unsafe precondition(s) violated: ", "Vec::set_len requires that new_len <= capacity()",
                    "

This indicates a bug in the program. This Undefined Behavior check is optional, and cannot be relied on for safety.");
                ::core::panicking::panic_nounwind_fmt(::core::fmt::Arguments::from_str(msg), false);
            }
        }
        if ::core::ub_checks::check_library_ub() { //~allow_dead_code
            precondition_check(new_len, self.capacity()); //~allow_dead_code
        }

        //@ open_points_to(self);
        self.len = new_len;
        //@ open Vec(t, self0, alloc_id, ptr, capacity, length);
        //@ let self1 = *self;
        //@ close Vec(t, self1, alloc_id, ptr, capacity, new_len);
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
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*& Vec(t, self0, ?alloc_id, ?base, ?cap, ?len0) &*&
        array_at_lft(alloc_id.lft, base, len0, ?elems0) &*&
        foreach(elems0, own::<T>(t)) &*&
        array_at_lft_(alloc_id.lft, base + len0, cap - len0, _) &*&
        <F>.own(t, f);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& Vec(t, self1, alloc_id, base, cap, ?len1) &*&
        len1 <= len0 &*&
        array_at_lft(alloc_id.lft, base, len1, ?elems1) &*&
        foreach(elems1, own::<T>(t)) &*&
        array_at_lft_(alloc_id.lft, base + len1, cap - len1, _);
    @*/
    /*@
    safety_proof {
        open <Vec<T, A>>.own(_t, ?self0);
        call();
        close <Vec<T, A>>.own(_t, *self);
    }
    @*/
    {
        //@ assert lifetime_token(?flft);
        //@ Vec_inv2();
        //@ let k_len = begin_lifetime();
        //@ share_Vec(k_len, self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_Vec_(self_ref);
        //@ open_frac_borrow(k_len, ref_initialized_(self_ref), 1/4);
        //@ open [?f1]ref_initialized_::<Vec<T, A>>(self_ref)();
        //@ Vec_share__inv();
        //@ open Vec_share_(k_len, t, self_ref, alloc_id, base, cap, len0);
        //@ open_frac_borrow(k_len, Vec_frac_borrow_content(self_ref, len0), 1/8);
        //@ open [?flen]Vec_frac_borrow_content::<T, A>(self_ref, len0)();
        let original_len = self.len();
        //@ close [flen]Vec_frac_borrow_content::<T, A>(self_ref, len0)();
        //@ close_frac_borrow(flen, Vec_frac_borrow_content(self_ref, len0));
        //@ close [f1]ref_initialized_::<Vec<T, A>>(self_ref)();
        //@ close_frac_borrow(f1, ref_initialized_(self_ref));
        //@ end_lifetime(k_len);
        //@ end_share_Vec(self);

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
            inv thread_token(t) &*& lifetime_token(flft) &*&
                0 <= read &*& read < original_len &*&
                *self |-> ?self_cur &*& Vec(t, self_cur, alloc_id, base, cap, original_len) &*&
                array_at_lft(alloc_id.lft, base, original_len, ?elems_cur) &*&
                foreach(elems_cur, own::<T>(t)) &*&
                array_at_lft_(alloc_id.lft, base + original_len, cap - original_len, _) &*&
                f |-> ?f_cur &*& <F>.own(t, f_cur);
            @*/
            //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q_lft = lifetime_token_trade(flft, 1/2, alloc_id.lft);
            // SAFETY: read < original_len
            let cur = unsafe { vec_get_unchecked_mut__VeriFast_wrapper(self, read) };
            //@ assert array_at_lft(alloc_id.lft, base, read, ?pre_e);
            let f_ref = &mut f;
            let cur_ref = &mut *cur;
            let keep = call_fn_mut1__VeriFast_wrapper(f_ref, cur_ref);
            //@ close_points_to_at_lft(cur);
            //@ lifetime_token_trade_back(q_lft, alloc_id.lft);
            //@ array_at_lft_cons::<T>(alloc_id.lft, t, cur, original_len - read - 1);
            //@ assert array_at_lft(alloc_id.lft, cur, original_len - read, ?suf1);
            //@ array_at_lft_join_len::<T>(alloc_id.lft, base, read, original_len - read);
            //@ foreach_append(pre_e, suf1);
            if hint_unlikely__VeriFast_wrapper(!keep) {
                break;
            }
            read += 1;
            if read == original_len {
                // All elements are kept, return early.
                return;
            }
        }

        //@ assert array_at_lft(alloc_id.lft, base, original_len, ?elems_break);
        //@ array_at_lft_split::<T>(base, read);
        //@ foreach_split(elems_break, own::<T>(t), read);
        //@ array_at_lft_uncons::<T>(alloc_id.lft, t, base + read, original_len - read);
        //@ size_align::<T>();
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        //@ array_at_lft_inv::<T>();
        //@ mul_mono_l(read, original_len, std::mem::size_of::<T>());
        //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_drop0 = lifetime_token_trade(flft, 1/2, alloc_id.lft);
        //@ open_points_to_at_lft(base + read, q_drop0);
        // Critical section starts here and at least one element is going to be removed.
        // Advance `g.read` early to avoid double drop if `drop_in_place` panicked.
        let mut g = PanicGuard { v: self, read: read + 1, write: read, original_len };
        //@ open_points_to(&g);
        // SAFETY: previous `read` is always less than original_len.
        unsafe { ptr::drop_in_place(&mut *g.v.as_mut_ptr().add(read)) };
        //@ close_points_to_at_lft_(base + read);
        //@ lifetime_token_trade_back(q_drop0, alloc_id.lft);
        //@ close array_at_lft_(alloc_id.lft, base + read + 1, 0, []);
        //@ close array_at_lft_(alloc_id.lft, base + read, 1, _);
        //@ close_points_to(&g);

        loop {
            /*@
            inv thread_token(t) &*& lifetime_token(flft) &*&
                g |-> ?g_cur &*& g_cur.v == self &*& g_cur.original_len == original_len &*&
                0 <= g_cur.write &*& g_cur.write < g_cur.read &*& g_cur.read <= original_len &*&
                *self |-> ?self_cur2 &*& Vec(t, self_cur2, alloc_id, base, cap, original_len) &*&
                array_at_lft(alloc_id.lft, base, g_cur.write, ?kept) &*&
                foreach(kept, own::<T>(t)) &*&
                array_at_lft_(alloc_id.lft, base + g_cur.write, g_cur.read - g_cur.write, _) &*&
                array_at_lft(alloc_id.lft, base + g_cur.read, original_len - g_cur.read, ?rem) &*&
                foreach(rem, own::<T>(t)) &*&
                array_at_lft_(alloc_id.lft, base + original_len, cap - original_len, _) &*&
                f |-> ?f_cur2 &*& <F>.own(t, f_cur2);
            @*/
            //@ open_points_to(&g);
            if !(g.read < g.original_len) {
                //@ close_points_to(&g);
                break;
            }
            //@ let r_idx = g_cur.read;
            //@ let w_idx = g_cur.write;
            //@ size_align::<T>();
            //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
            //@ array_at_lft_inv::<T>();
            //@ array_at_lft_uncons::<T>(alloc_id.lft, t, base + r_idx, original_len - r_idx);
            //@ array_at_lft_inv::<T>();
            //@ array_at_lft__inv::<T>();
            //@ mul_mono_l(r_idx, original_len, std::mem::size_of::<T>());
            //@ mul_mono_l(w_idx, original_len, std::mem::size_of::<T>());
            //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q_call = lifetime_token_trade(flft, 1/2, alloc_id.lft);
            //@ open_points_to_at_lft(base + r_idx, q_call / 2);
            // SAFETY: `read` is always less than original_len.
            let cur = unsafe { &mut *g.v.as_mut_ptr().add(g.read) };
            let f_ref = &mut f;
            let cur_ref = &mut *cur;
            let keep = call_fn_mut1__VeriFast_wrapper(f_ref, cur_ref);
            //@ assert *(base + r_idx) |-> ?v_cur1;
            if !keep {
                // Advance `read` early to avoid double drop if `drop_in_place` panicked.
                g.read += 1;
                // SAFETY: We never touch this element again after dropped.
                unsafe { ptr::drop_in_place(cur) };
                //@ close_points_to_at_lft_(base + r_idx);
                //@ lifetime_token_trade_back(q_call, alloc_id.lft);
                //@ close array_at_lft_(alloc_id.lft, base + r_idx + 1, 0, []);
                //@ close array_at_lft_(alloc_id.lft, base + r_idx, 1, _);
                //@ array_at_lft__join(base + w_idx);
                //@ close_points_to(&g);
            } else {
                // SAFETY: `read` > `write`, so the slots don't overlap.
                // We use copy for move, and never touch the source element again.
                unsafe {
                    let hole = g.v.as_mut_ptr().add(g.write);
                    //@ open array_at_lft_(alloc_id.lft, hole, r_idx - w_idx, _);
                    //@ open_points_to_at_lft_(hole, q_call / 2);
                    //@ close array(base + r_idx + 1, 0, []);
                    //@ close array(base + r_idx, 1, [v_cur1]);
                    //@ close array_(hole + 1, 0, []);
                    //@ close array_(hole, 1, _);
                    ptr::copy_nonoverlapping(cur, hole, 1);
                    //@ open array(base + r_idx, 1, _);
                    //@ open array(base + r_idx + 1, 0, _);
                    //@ open array(hole, 1, _);
                    //@ open array(hole + 1, 0, _);
                    //@ close_points_to_at_lft_(base + r_idx);
                    //@ close_points_to_at_lft(hole);
                    //@ lifetime_token_trade_back(q_call, alloc_id.lft);
                    //@ array_at_lft_snoc_own::<T>(alloc_id.lft, t, base, w_idx);
                    //@ close array_at_lft_(alloc_id.lft, base + r_idx + 1, 0, []);
                    //@ close array_at_lft_(alloc_id.lft, base + r_idx, 1, _);
                    //@ array_at_lft__join(hole + 1);
                }
                g.write += 1;
                g.read += 1;
                //@ close_points_to(&g);
            }
        }

        //@ array_at_lft__join(base + g_cur.write);
        //@ open array_at_lft(alloc_id.lft, base + original_len, 0, _);
        //@ open foreach([], own::<T>(t));
        //@ open_points_to(&g);
        // We are leaving the critical section and no panic happened,
        // Commit the length change and forget the guard.
        // SAFETY: `write` is always less than or equal to original_len.
        unsafe { g.v.set_len(g.write) };
        //@ let final_len = g_cur.write;
        //@ close_points_to(&g);
        //@ assert g_cur.v == self &*& g_cur.write == final_len &*& 0 <= g_cur.write &*& g_cur.write <= g_cur.read &*& g_cur.read <= g_cur.original_len;
        //@ let k_g = begin_lifetime();
        //@ close Vec_exact_fbc::<T, A>(t, self, alloc_id, base, cap, final_len)();
        //@ borrow(k_g, Vec_exact_fbc::<T, A>(t, self, alloc_id, base, cap, final_len));
        //@ close exists::<pair<lifetime_t, *Vec<T, A>>>(pair(k_g, g_cur.v));
        //@ close exists::<pair<std::alloc::alloc_id_t, pair<*T, usize>>>(pair(alloc_id, pair(base, cap)));
        //@ close exists::<pair<usize, pair<usize, usize>>>(pair(g_cur.write, pair(g_cur.read, g_cur.original_len)));
        unsafe { forget_vec_guard__VeriFast_wrapper::<T, A, _>(g) };
        //@ end_lifetime(k_g);
        //@ borrow_end(k_g, Vec_exact_fbc::<T, A>(t, self, alloc_id, base, cap, final_len));
        //@ open Vec_exact_fbc::<T, A>(t, self, alloc_id, base, cap, final_len)();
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
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*& Vec(t, self0, ?alloc_id, ?base, ?cap, ?len0) &*&
        array_at_lft(alloc_id.lft, base, len0, ?elems0) &*&
        foreach(elems0, own::<T>(t)) &*&
        array_at_lft_(alloc_id.lft, base + len0, cap - len0, _) &*&
        <F>.own(t, same_bucket);
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& Vec(t, self1, alloc_id, base, cap, ?len1) &*&
        len1 <= len0 &*& (len0 == 0 || len1 >= 1) &*&
        array_at_lft(alloc_id.lft, base, len1, ?elems1) &*&
        foreach(elems1, own::<T>(t)) &*&
        array_at_lft_(alloc_id.lft, base + len1, cap - len1, _);
    @*/
    /*@
    safety_proof {
        open <Vec<T, A>>.own(_t, ?self0);
        call();
        close <Vec<T, A>>.own(_t, *self);
    }
    @*/
    {
        //@ assert lifetime_token(?flft);
        //@ Vec_inv2();
        //@ let k_len = begin_lifetime();
        //@ share_Vec(k_len, self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_Vec_(self_ref);
        //@ open_frac_borrow(k_len, ref_initialized_(self_ref), 1/4);
        //@ open [?f1]ref_initialized_::<Vec<T, A>>(self_ref)();
        //@ Vec_share__inv();
        //@ open Vec_share_(k_len, t, self_ref, alloc_id, base, cap, len0);
        //@ open_frac_borrow(k_len, Vec_frac_borrow_content(self_ref, len0), 1/8);
        //@ open [?flen]Vec_frac_borrow_content::<T, A>(self_ref, len0)();
        let len = self.len();
        //@ close [flen]Vec_frac_borrow_content::<T, A>(self_ref, len0)();
        //@ close_frac_borrow(flen, Vec_frac_borrow_content(self_ref, len0));
        //@ close [f1]ref_initialized_::<Vec<T, A>>(self_ref)();
        //@ close_frac_borrow(f1, ref_initialized_(self_ref));
        //@ end_lifetime(k_len);
        //@ end_share_Vec(self);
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
            inv thread_token(t) &*& lifetime_token(flft) &*&
                1 <= first_duplicate_idx &*& first_duplicate_idx <= len &*&
                *self |-> ?self_cur &*& Vec(t, self_cur, alloc_id, start, cap, len) &*&
                array_at_lft(alloc_id.lft, start, len, ?elems_cur) &*&
                foreach(elems_cur, own::<T>(t)) &*&
                array_at_lft_(alloc_id.lft, start + len, cap - len, _) &*&
                same_bucket |-> ?sb_cur &*& <F>.own(t, sb_cur);
            @*/
            if !(first_duplicate_idx != len) {
                break;
            }
            let found_duplicate = {
                //@ size_align::<T>();
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ array_at_lft_inv();
                //@ array_at_lft_split(start, first_duplicate_idx);
                //@ foreach_split(elems_cur, own::<T>(t), first_duplicate_idx);
                //@ array_at_lft_unsnoc::<T>(alloc_id.lft, t, start, first_duplicate_idx);
                //@ array_at_lft_uncons::<T>(alloc_id.lft, t, start + first_duplicate_idx, len - first_duplicate_idx);
                //@ array_at_lft_inv::<T>();
                //@ mul_mono_l(first_duplicate_idx - 1, len, std::mem::size_of::<T>());
                //@ mul_mono_l(first_duplicate_idx, len, std::mem::size_of::<T>());
                // SAFETY: first_duplicate always in range [1..len).
                // Note that we start iteration from 1 so we never overflow.
                let prev = unsafe { start.add(first_duplicate_idx.wrapping_sub(1)) };
                // ignore-tidy-undocumented-unsafe
                let current = unsafe { start.add(first_duplicate_idx) };
                //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
                //@ let q_lft = lifetime_token_trade(flft, 1/2, alloc_id.lft);
                //@ open_points_to_at_lft(prev, q_lft / 2);
                //@ open_points_to_at_lft(current, q_lft / 2);
                // We explicitly say in docs that references are reversed.
                // ignore-tidy-undocumented-unsafe
                let f = &mut same_bucket;
                let a = unsafe { &mut *current };
                let b = unsafe { &mut *prev };
                let r = call_fn_mut2__VeriFast_wrapper(f, a, b);
                //@ close_points_to_at_lft(current);
                //@ close_points_to_at_lft(prev);
                //@ lifetime_token_trade_back(q_lft, alloc_id.lft);
                //@ array_at_lft_cons::<T>(alloc_id.lft, t, current, len - first_duplicate_idx - 1);
                //@ array_at_lft_snoc_own::<T>(alloc_id.lft, t, start, first_duplicate_idx - 1);
                //@ assert array_at_lft(alloc_id.lft, start, first_duplicate_idx, ?pre1);
                //@ assert array_at_lft(alloc_id.lft, current, len - first_duplicate_idx, ?suf1);
                //@ array_at_lft_join(start);
                //@ foreach_append(pre1, suf1);
                r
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
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*& Vec(t, self0, ?alloc_id, ?base, ?cap, ?len0) &*&
        array_at_lft(alloc_id.lft, base, len0, ?elems0) &*&
        foreach(elems0, own::<T>(t)) &*&
        array_at_lft_(alloc_id.lft, base + len0, cap - len0, _) &*&
        <F>.own(t, same_bucket) &*&
        1 <= first_duplicate &*& first_duplicate < len0;
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& Vec(t, self1, alloc_id, base, cap, ?len1) &*&
        1 <= len1 &*& len1 <= len0 &*&
        array_at_lft(alloc_id.lft, base, len1, ?elems1) &*&
        foreach(elems1, own::<T>(t)) &*&
        array_at_lft_(alloc_id.lft, base + len1, cap - len1, _);
    @*/
    {
        //@ assert lifetime_token(?flft);
        //@ Vec_inv2();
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
        //@ let k_len = begin_lifetime();
        //@ share_Vec(k_len, self);
        //@ let self_ref = precreate_ref(self);
        //@ init_ref_Vec_(self_ref);
        //@ open_frac_borrow(k_len, ref_initialized_(self_ref), 1/4);
        //@ open [?f1]ref_initialized_::<Vec<T, A>>(self_ref)();
        //@ Vec_share__inv();
        //@ open Vec_share_(k_len, t, self_ref, alloc_id, start, cap, len0);
        //@ open_frac_borrow(k_len, Vec_frac_borrow_content(self_ref, len0), 1/8);
        //@ open [?flen]Vec_frac_borrow_content::<T, A>(self_ref, len0)();
        let len = self.len();
        //@ close [flen]Vec_frac_borrow_content::<T, A>(self_ref, len0)();
        //@ close_frac_borrow(flen, Vec_frac_borrow_content(self_ref, len0));
        //@ close [f1]ref_initialized_::<Vec<T, A>>(self_ref)();
        //@ close_frac_borrow(f1, ref_initialized_(self_ref));
        //@ end_lifetime(k_len);
        //@ end_share_Vec(self);

        /* Drop items while going through Vec, it should be more efficient than
         * doing slice partition_dedup + truncate */

        // Construct gap first and then drop item to avoid memory corruption if `T::drop` panics.
        let mut gap =
            FillGapOnDrop { read: first_duplicate + 1, write: first_duplicate, vec: self };

        //@ size_align::<T>();
        //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
        //@ array_at_lft_inv();
        //@ array_at_lft_split(start, first_duplicate);
        //@ foreach_split(elems0, own::<T>(t), first_duplicate);
        //@ array_at_lft_uncons::<T>(alloc_id.lft, t, start + first_duplicate, len - first_duplicate);
        //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q_drop0 = lifetime_token_trade(flft, 1/2, alloc_id.lft);
        //@ open_points_to_at_lft(start + first_duplicate, q_drop0);
        //@ mul_mono_l(first_duplicate, len, std::mem::size_of::<T>());
        // SAFETY: By this function's safety contract, `first_duplicate < self.len()`.
        // If drop panics, `gap` would remove this item without drop.
        unsafe {
            ptr::drop_in_place(start.add(first_duplicate));
        }
        //@ close_points_to_at_lft_(start + first_duplicate);
        //@ lifetime_token_trade_back(q_drop0, alloc_id.lft);
        //@ close array_at_lft_(alloc_id.lft, start + first_duplicate + 1, 0, []);
        //@ close array_at_lft_(alloc_id.lft, start + first_duplicate, 1, _);

        // SAFETY: Because of the invariant, read_ptr, prev_ptr and write_ptr
        // are always in-bounds and read_ptr never aliases prev_ptr
        unsafe {
            loop {
                /*@
                inv thread_token(t) &*& lifetime_token(flft) &*&
                    gap |-> ?gap_cur &*& gap_cur.vec == self &*&
                    1 <= gap_cur.write &*& gap_cur.write < gap_cur.read &*& gap_cur.read <= len &*&
                    *self |-> ?self_cur &*& Vec(t, self_cur, alloc_id, start, cap, len) &*&
                    array_at_lft(alloc_id.lft, start, gap_cur.write, ?kept) &*&
                    foreach(kept, own::<T>(t)) &*&
                    array_at_lft_(alloc_id.lft, start + gap_cur.write, gap_cur.read - gap_cur.write, _) &*&
                    array_at_lft(alloc_id.lft, start + gap_cur.read, len - gap_cur.read, ?rem) &*&
                    foreach(rem, own::<T>(t)) &*&
                    array_at_lft_(alloc_id.lft, start + len, cap - len, _) &*&
                    same_bucket |-> ?sb_cur &*& <F>.own(t, sb_cur);
                @*/
                //@ open_points_to(&gap);
                if !(gap.read < len) {
                    //@ close_points_to(&gap);
                    break;
                }
                //@ let r_idx = gap_cur.read;
                //@ let w_idx = gap_cur.write;
                //@ size_align::<T>();
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ array_at_lft_inv::<T>();
                //@ array_at_lft_unsnoc::<T>(alloc_id.lft, t, start, w_idx);
                //@ array_at_lft_uncons::<T>(alloc_id.lft, t, start + r_idx, len - r_idx);
                //@ array_at_lft_inv::<T>();
                //@ array_at_lft__inv::<T>();
                //@ mul_mono_l(r_idx, len, std::mem::size_of::<T>());
                //@ mul_mono_l(w_idx - 1, len, std::mem::size_of::<T>());
                //@ mul_mono_l(w_idx, len, std::mem::size_of::<T>());
                let read_ptr = start.add(gap.read);
                let prev_ptr = start.add(gap.write.wrapping_sub(1));

                //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id.lft);
                //@ let q_call = lifetime_token_trade(flft, 1/2, alloc_id.lft);
                //@ open_points_to_at_lft(prev_ptr, q_call / 2);
                //@ open_points_to_at_lft(read_ptr, q_call / 2);
                // We explicitly say in docs that references are reversed.
                let f = &mut same_bucket;
                let a = unsafe { &mut *read_ptr };
                let b = unsafe { &mut *prev_ptr };
                let found_duplicate = call_fn_mut2__VeriFast_wrapper(f, a, b);
                //@ assert *read_ptr |-> ?v_read1;
                //@ close_points_to_at_lft(prev_ptr);
                //@ array_at_lft_snoc_own::<T>(alloc_id.lft, t, start, w_idx - 1);
                //@ assert array_at_lft(alloc_id.lft, start, w_idx, ?kept1);
                if found_duplicate {
                    // Increase `gap.read` now since the drop may panic.
                    gap.read += 1;
                    /* We have found duplicate, drop it in-place */
                    ptr::drop_in_place(read_ptr);
                    //@ close_points_to_at_lft_(read_ptr);
                    //@ lifetime_token_trade_back(q_call, alloc_id.lft);
                    //@ close array_at_lft_(alloc_id.lft, read_ptr + 1, 0, []);
                    //@ close array_at_lft_(alloc_id.lft, read_ptr, 1, _);
                    //@ array_at_lft__join(start + w_idx);
                    //@ close_points_to(&gap);
                } else {
                    let write_ptr = start.add(gap.write);
                    //@ open array_at_lft_(alloc_id.lft, write_ptr, r_idx - w_idx, _);
                    //@ open_points_to_at_lft_(write_ptr, q_call / 2);
                    //@ close array(read_ptr + 1, 0, []);
                    //@ close array(read_ptr, 1, [v_read1]);
                    //@ close array_(write_ptr + 1, 0, []);
                    //@ close array_(write_ptr, 1, _);
                    /* read_ptr cannot be equal to write_ptr because at this point
                     * we guaranteed to skip at least one element (before loop starts).
                     */
                    ptr::copy_nonoverlapping(read_ptr, write_ptr, 1);
                    //@ open array(read_ptr, 1, _);
                    //@ open array(read_ptr + 1, 0, _);
                    //@ open array(write_ptr, 1, _);
                    //@ open array(write_ptr + 1, 0, _);
                    //@ close_points_to_at_lft_(read_ptr);
                    //@ close_points_to_at_lft(write_ptr);
                    //@ lifetime_token_trade_back(q_call, alloc_id.lft);
                    //@ array_at_lft_snoc_own::<T>(alloc_id.lft, t, start, w_idx);
                    //@ close array_at_lft_(alloc_id.lft, read_ptr + 1, 0, []);
                    //@ close array_at_lft_(alloc_id.lft, read_ptr, 1, _);
                    //@ array_at_lft__join(write_ptr + 1);

                    /* We have filled that place, so go further */
                    gap.write += 1;
                    gap.read += 1;
                    //@ close_points_to(&gap);
                }
            }

            //@ array_at_lft__join(start + gap_cur.write);
            //@ open array_at_lft(alloc_id.lft, start + len, 0, _);
            //@ open foreach([], own::<T>(t));
            //@ open_points_to(&gap);
            /* Technically we could let `gap` clean up with its Drop, but
             * when `same_bucket` is guaranteed to not panic, this bloats a little
             * the codegen, so we just do it manually */
            gap.vec.set_len(gap.write);
            //@ let final_len = gap_cur.write;
            //@ close_points_to(&gap);
            //@ assert gap_cur.vec == self &*& gap_cur.write == final_len &*& 1 <= gap_cur.write &*& gap_cur.write <= gap_cur.read &*& gap_cur.read <= len;
            //@ let k_gap = begin_lifetime();
            //@ close Vec_exact_fbc::<T, A>(t, self, alloc_id, start, cap, final_len)();
            //@ borrow(k_gap, Vec_exact_fbc::<T, A>(t, self, alloc_id, start, cap, final_len));
            //@ close exists::<pair<lifetime_t, *Vec<T, A>>>(pair(k_gap, gap_cur.vec));
            //@ close exists::<pair<std::alloc::alloc_id_t, pair<*T, usize>>>(pair(alloc_id, pair(start, cap)));
            //@ close exists::<pair<usize, pair<usize, usize>>>(pair(gap_cur.write, pair(gap_cur.read, len)));
            forget_vec_guard__VeriFast_wrapper::<T, A, _>(gap);
            //@ end_lifetime(k_gap);
            //@ borrow_end(k_gap, Vec_exact_fbc::<T, A>(t, self, alloc_id, start, cap, final_len));
            //@ open Vec_exact_fbc::<T, A>(t, self, alloc_id, start, cap, final_len)();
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
    pub fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            None
        } else {
            self.len -= 1;
            // ignore-tidy-undocumented-unsafe
            unsafe {
                core::hint::assert_unchecked(self.len < self.capacity());
                Some(ptr::read(self.as_ptr().add(self.len())))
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
    pub fn append(&mut self, other: &mut Self) {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.append_elements(other.as_slice() as _);
            other.set_len(0);
        }
    }

    /// Appends elements to `self` from other buffer.
    // Note: this contract checks pointer non-nullness, alignment, in-bounds byte
    // extent, and non-overlap with `self`'s buffer (allowing disjoint blocks
    // within the same arena allocation); initializing `other`'s elements and
    // ensuring the caller does not double-drop them after the bitwise move
    // remain caller obligations.
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[requires(
        !(other as *const T).is_null()
            && (other as *const T).is_aligned()
            && (T::IS_ZST
                || (crate::alloc::Layout::array::<T>(other.len()).is_ok()
                    && kani::mem::is_inbounds(ptr::slice_from_raw_parts(
                        other as *const u8,
                        other.len() * mem::size_of::<T>(),
                    ))))
    )]
    #[requires(
        T::IS_ZST
            || other.len() == 0
            || self.capacity() == 0
            || !kani::mem::same_allocation(other as *const T, self.as_ptr())
            || (other as *const u8)
                .addr()
                .saturating_add(other.len() * mem::size_of::<T>())
                <= (self.as_ptr() as *const u8).addr()
            || (self.as_ptr() as *const u8)
                .addr()
                .saturating_add(self.capacity() * mem::size_of::<T>())
                <= (other as *const u8).addr()
    )]
    #[ensures(|_| self.len() == old(self.len()) + old(other.len()) && self.capacity() >= self.len())]
    #[ensures(|_| {
        old(other.len()) > old(self.capacity()) - old(self.len())
            || (self.capacity() == old(self.capacity()) && self.as_ptr() == old(self.as_ptr()))
    })]
    #[cfg_attr(kani, kani::modifies(self, ptr::slice_from_raw_parts(self.as_ptr(), self.capacity())))]
    unsafe fn append_elements(&mut self, other: *const [T]) {
        self.reserve(other.len());
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.append_elements_unreserved(other);
        }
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
    unsafe fn append_elements_unreserved(&mut self, other: *const [T]) {
        let count = other.len();
        let len = self.len();
        if count > 0 {
            // ignore-tidy-undocumented-unsafe
            unsafe {
                ptr::copy_nonoverlapping(other as *const T, self.as_mut_ptr().add(len), count)
            };
        }
        self.len += count;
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
    /*@
    req thread_token(?t) &*& t == currentThread &*&
        *self |-> ?self0 &*& Vec(t, self0, ?alloc_id, ?ptr, ?capacity, ?length) &*&
        array_at_lft(alloc_id.lft, ptr, length, ?vs) &*& foreach(vs, own(t));
    @*/
    /*@
    ens thread_token(t) &*&
        *self |-> ?self1 &*& Vec(t, self1, alloc_id, ptr, capacity, 0) &*&
        array_at_lft_(alloc_id.lft, ptr, length, _);
    @*/
    /*@
    safety_proof {
        open <Vec<T, A>>.own(_t, ?self0);
        assert Vec(_t, self0, ?alloc_id, ?ptr, ?capacity, ?length);
        call();
        array_at_lft__join(ptr);
        assert Vec(_, ?self1, _, _, _, _);
        close array_at_lft::<T>(alloc_id.lft, ptr, 0, []);
        close foreach::<T>([], own(_t));
        close <Vec<T, A>>.own(_t, self1);
    }
    @*/
    {
        // Though this is equivalent to `truncate(0)`, the manual version
        // optimizes better, justifying the additional complexity
        // (see #96002 and #154095 for context).

        //@ Vec_inv2();
        //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
        //@ let q = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
        let elems: *mut [T] = unsafe { vec_as_mut_slice__VeriFast_wrapper(self) };

        // SAFETY:
        // - `elems` comes directly from `as_mut_slice` and is therefore valid.
        // - Setting `self.len` before calling `drop_in_place` means that,
        //   if an element's `Drop` impl panics, the vector's `Drop` impl will
        //   do nothing (leaking the rest of the elements) instead of dropping
        //   some twice.
        unsafe {
            //@ open_points_to(self);
            self.len = 0;
            //@ let self2 = *self;
            //@ close_points_to(self);
            //@ open Vec(t, self0, alloc_id, ptr, capacity, length);
            //@ close Vec(t, self2, alloc_id, ptr, capacity, 0);
            //@ close_points_to_slice_at_lft(elems);
            //@ open_points_to_at_lft(elems, q);
            //@ close <[T]>.own(t, slice_of_elems(vs));
            ptr::drop_in_place(elems);
            //@ close_points_to_at_lft_(elems);
            //@ lifetime_token_trade_back(q, alloc_id.lft);
            //@ open_points_to_slice_at_lft_(elems);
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
    pub const fn len<'a>(&'a self) -> usize
    //@ req [?f](*self).len |-> ?length &*& length <= std::mem::MAX_SLICE_LEN::<T>();
    //@ ens [f](*self).len |-> length &*& result == length;
    /*@
    safety_proof {
        open <Vec<T, A>>.share('a, _t, self);
        Vec_share__inv();
        open Vec_share_('a, currentThread, self, ?alloc_id, ?ptr, ?capacity, ?length);
        open_frac_borrow('a, Vec_frac_borrow_content(self, length), _q_a);
        open [?f]Vec_frac_borrow_content::<T, A>(self, length)();
        let result = call();
        close [f]Vec_frac_borrow_content::<T, A>(self, length)();
        close_frac_borrow(f, Vec_frac_borrow_content(self, length));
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
    #[requires(self.len <= self.buf.capacity())]
    #[requires(ub_checks::can_dereference(ptr::slice_from_raw_parts(self.as_ptr(), self.len)))]
    #[requires(ub_checks::can_write(ptr::slice_from_raw_parts_mut(
        self.as_ptr().cast_mut(),
        self.buf.capacity(),
    )))]
    #[ensures(|result| result.0.len() == *result.2 && result.0.len() + result.1.len() == old(self.capacity()))]
    #[ensures(|result| result.0.as_ptr() == old(self.as_ptr()) && result.1.as_ptr() as *const T == old(self.as_ptr()).wrapping_add(old(self.len())))]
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
    // Uses `kani::{requires, ensures}` directly because `safety::kani::rewrite_attr`
    // (`library/contracts/safety/src/kani.rs:30`) parses `syn::ItemFn`, which does not
    // accept the `default` specialization keyword (`kani_macros` parses `syn::ImplItemFn`).
    // `kani::modifies` covers `&self.len` and the entire `0..capacity` buffer so legal
    // `T::clone(&self)` impls that mutate interior `Cell` state in the source slice pass
    // `proof_for_contract` (pinned Kani 0.68 `contract.rs:186-233` requires explicit
    // closed-world `modifies` targets and cannot express writes to arbitrary external
    // `Cell`s outside `self`; external-`Cell` `Clone` is verified by a plain `#[kani::proof]`).
    #[cfg_attr(kani, kani::requires(src.start <= src.end && src.end <= self.len()))]
    #[cfg_attr(kani, kani::requires(src.end - src.start <= self.capacity() - self.len()))]
    #[cfg_attr(kani, kani::ensures(|_| self.len() == old(self.len()) + old(src.end - src.start)))]
    #[cfg_attr(kani, kani::ensures(|_| self.capacity() == old(self.capacity())))]
    #[cfg_attr(kani, kani::ensures(|_| self.as_ptr() == old(self.as_ptr())))]
    #[cfg_attr(
        kani,
        kani::modifies(&self.len, ptr::slice_from_raw_parts(self.as_ptr(), self.capacity()))
    )]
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
    #[requires(src.start <= src.end && src.end <= self.len())]
    #[requires(src.end - src.start <= self.capacity() - self.len())]
    #[ensures(|_| self.len() == old(self.len()) + old(src.end - src.start))]
    #[ensures(|_| self.capacity() == old(self.capacity()))]
    #[ensures(|_| self.as_ptr() == old(self.as_ptr()))]
    #[cfg_attr(
        kani,
        kani::modifies(
            &self.len,
            ptr::slice_from_raw_parts(self.as_ptr().wrapping_add(self.len()), src.end - src.start),
        )
    )]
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


fn size_hint_lower__VeriFast_wrapper<I: Iterator>(it: &I) -> usize
//@ req thread_token(?t) &*& [_](<I>.share(?k, t, it)) &*& [?q]lifetime_token(k);
//@ ens thread_token(t) &*& [q]lifetime_token(k);
//@ assume_correct
{
    let (lower, _) = it.size_hint();
    lower
}

fn saturating_add_one_usize__VeriFast_wrapper(a: usize) -> usize
//@ req true;
//@ ens result == if a + 1 <= usize::MAX { a + 1 } else { usize::MAX };
//@ on_unwind_ens false;
//@ assume_correct
{
    a.saturating_add(1)
}

fn call_fn_mut1__VeriFast_wrapper<T, F: FnMut(&mut T) -> bool>(f: &mut F, a: &mut T) -> bool
//@ req thread_token(?t) &*& *f |-> ?f0 &*& <F>.own(t, f0) &*& *a |-> ?a0 &*& <T>.own(t, a0);
//@ ens thread_token(t) &*& *f |-> ?f1 &*& <F>.own(t, f1) &*& *a |-> ?a1 &*& <T>.own(t, a1);
//@ assume_correct
{
    f(a)
}

fn call_fn_mut2__VeriFast_wrapper<T, F: FnMut(&mut T, &mut T) -> bool>(
    f: &mut F,
    a: &mut T,
    b: &mut T,
) -> bool
//@ req thread_token(?t) &*& *f |-> ?f0 &*& <F>.own(t, f0) &*& *a |-> ?a0 &*& <T>.own(t, a0) &*& *b |-> ?b0 &*& <T>.own(t, b0);
//@ ens thread_token(t) &*& *f |-> ?f1 &*& <F>.own(t, f1) &*& *a |-> ?a1 &*& <T>.own(t, a1) &*& *b |-> ?b1 &*& <T>.own(t, b1);
//@ assume_correct
{
    f(a, b)
}

fn hint_unlikely__VeriFast_wrapper(b: bool) -> bool
//@ req true;
//@ ens result == b;
//@ on_unwind_ens false;
//@ assume_correct
{
    hint::unlikely(b)
}

/*@
pred_ctor Vec_exact_fbc<T, A>(
    t: thread_id_t,
    vp: *Vec<T, A>,
    alloc_id: std::alloc::alloc_id_t,
    base: *T,
    cap: usize,
    len: usize
)() =
    *vp |-> ?v &*&
    Vec(t, v, alloc_id, base, cap, len) &*&
    array_at_lft(alloc_id.lft, base, len, ?elems) &*&
    foreach(elems, own::<T>(t)) &*&
    array_at_lft_(alloc_id.lft, base + len, cap - len, _);
@*/

// Bridges `Vec::get_unchecked_mut(index)` (which traverses `DerefMut` to form a
// mutable slice over all `0..len` elements and then projects `&mut [T]::get_unchecked_mut`)
// by requiring full initialized-prefix ownership (`array_at_lft` + `foreach(elems, own)`)
// and an exclusive lifetime token `[q]lifetime_token(alloc_id.lft)` in addition to
// `index < len`, and handing out a scoped exclusive borrow `*result |-> nth(index, elems)`
// paired with `close_points_to_at_lft_token(1, alloc_id.lft, result, q)` to be restored
// after the caller finishes using `&mut T`.
unsafe fn vec_get_unchecked_mut__VeriFast_wrapper<'a, T, A: Allocator>(
    v: &'a mut Vec<T, A>,
    index: usize,
) -> &'a mut T
/*@
req thread_token(?t) &*&
    *v |-> ?v0 &*& Vec(t, v0, ?alloc_id, ?base, ?cap, ?len) &*&
    [?q]lifetime_token(alloc_id.lft) &*&
    array_at_lft(alloc_id.lft, base, len, ?elems) &*&
    foreach(elems, own::<T>(t)) &*&
    index < len;
@*/
/*@
ens thread_token(t) &*&
    *v |-> v0 &*& Vec(t, v0, alloc_id, base, cap, len) &*&
    result == base + index &*&
    pointer_within_limits(result) == true &*&
    array_at_lft(alloc_id.lft, base, index, take(index, elems)) &*&
    foreach(take(index, elems), own::<T>(t)) &*&
    *result |-> nth(index, elems) &*& <T>.own(t, nth(index, elems)) &*&
    close_points_to_at_lft_token(1, alloc_id.lft, result, q) &*&
    array_at_lft(alloc_id.lft, base + index + 1, len - index - 1, drop(index + 1, elems)) &*&
    foreach(drop(index + 1, elems), own::<T>(t));
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { v.get_unchecked_mut(index) }
}

// Bridges `Vec::as_mut_slice(&mut self)` (1-line `aggregate_raw_ptr(self.as_mut_ptr(), self.len)`)
// for `Vec::clear`, because VeriFast 26.10's MIR translator and refinement-checker do not yet
// support `AggregateKind::RawPtr` (`vf_mir_translator.ml:3095`, `refinement_checker.ml:2064`).
// Matching `vec_get_unchecked_mut__VeriFast_wrapper`, requires full initialized-prefix ownership
// (`array_at_lft` + `foreach(vs, own(currentThread))`) and an exclusive lifetime token
// `[?q]lifetime_token(alloc_id.lft)`, restoring them along with `*v |-> v0` and returning the
// exact slice pointer `(ptr, length)` without modifying `self`.
unsafe fn vec_as_mut_slice__VeriFast_wrapper<'a, T, A: Allocator>(
    v: &'a mut Vec<T, A>,
) -> &'a mut [T]
/*@
req *v |-> ?v0 &*& Vec(currentThread, v0, ?alloc_id, ?ptr, ?capacity, ?length) &*&
    array_at_lft(alloc_id.lft, ptr, length, ?vs) &*& foreach(vs, own(currentThread)) &*&
    [?q]lifetime_token(alloc_id.lft);
@*/
/*@
ens *v |-> v0 &*& Vec(currentThread, v0, alloc_id, ptr, capacity, length) &*&
    array_at_lft(alloc_id.lft, ptr, length, vs) &*& foreach(vs, own(currentThread)) &*&
    [q]lifetime_token(alloc_id.lft) &*&
    result as *T == ptr &*& result.len() == length;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    v.as_mut_slice()
}

// Bridges `(*mut T)::drop_in_place` (`std::ptr::mut_ptr::<impl *mut T>::drop_in_place`),
// which in `core` is a 1-line forwarder to `ptr::drop_in_place(self)`. VeriFast 26.10's
// `std/lib.rsspec:597` specifies `std::ptr::drop_in_place<T: ?Sized>` with this exact
// contract, while `refinement-checker` requires the exact method call in `Vec::drop`.
const unsafe fn ptr_drop_in_place_mut__VeriFast_wrapper<T: [const] Destruct + ?Sized>(
    to_drop: *mut T,
)
//@ req thread_token(?t) &*& *to_drop |-> ?v &*& <T>.own(t, v);
//@ ens thread_token(t) &*& *to_drop |-> _;
//@ on_unwind_ens thread_token(t) &*& *to_drop |-> _;
//@ assume_correct
{
    #![rustc_const_unstable(feature = "const_heap", issue = "79597")]
    unsafe { to_drop.drop_in_place() }
}

// Bridges `core::mem::forget(guard)` for function-local `Vec` drop guards (`PanicGuard`,
// `FillGapOnDrop`) whose `impl Drop` suppresses default `<G>.own` synthesis and whose
// impl-method-scoped type path (`vec::Vec<T, A>::fn::Guard`) cannot be parsed in a
// module-level VeriFast `pred` declaration (while `refinement-checker` rejects moving the
// struct out of the method). Unlike a `req true` stub, this contract requires a thread
// token, a live exclusive `full_borrow(k, Vec_exact_fbc(...))` proving the guard's `&mut Vec`
// reference points to a valid owned `Vec`, and valid cursor bounds (`0 <= write <= read <= orig_len`).
unsafe fn forget_vec_guard__VeriFast_wrapper<T, A: Allocator, G>(g: G)
/*@
req thread_token(?t) &*&
    exists::<pair<lifetime_t, *Vec<T, A>>>(?kv) &*&
    exists::<pair<std::alloc::alloc_id_t, pair<*T, usize>>>(?abc) &*&
    exists::<pair<usize, pair<usize, usize>>>(?wro) &*&
    full_borrow(fst(kv), Vec_exact_fbc::<T, A>(t, snd(kv), fst(abc), fst(snd(abc)), snd(snd(abc)), fst(wro))) &*&
    0 <= fst(wro) &*& fst(wro) <= fst(snd(wro)) &*& fst(snd(wro)) <= snd(snd(wro));
@*/
//@ ens thread_token(t);
//@ on_unwind_ens false;
//@ assume_correct
{
    mem::forget(g);
}

impl<T, A: Allocator> Vec<T, A> {
    // leaf method to which various SpecFrom/SpecExtend implementations delegate when
    // they have no further optimizations to apply
    #[cfg(not(no_global_oom_handling))]
    fn extend_desugared<I: Iterator<Item = T>>(&mut self, mut iterator: I)
    //@ req thread_token(?t) &*& t == currentThread &*& *self |-> ?self0 &*& <Vec<T, A>>.own(t, self0) &*& <I>.own(t, iterator);
    //@ ens thread_token(t) &*& *self |-> ?self1 &*& <Vec<T, A>>.own(t, self1);
    {
        //@ assert lifetime_token(?flft);
        loop {
            //@ inv thread_token(t) &*& lifetime_token(flft) &*& *self |-> ?self_cur &*& <Vec<T, A>>.own(t, self_cur) &*& iterator |-> ?it_cur &*& <I>.own(t, it_cur);
            let next_opt = iterator.next();
            let Some(element) = next_opt else {
                //@ open <std::option::Option<T>>.own(t, next_opt);
                break;
            };
            //@ open <std::option::Option<T>>.own(t, next_opt);
            //@ open <Vec<T, A>>.own(t, self_cur);
            //@ Vec_inv2();
            //@ assert Vec(t, self_cur, ?alloc_id, ?ptr, ?cap, ?length);
            //@ let k_len = begin_lifetime();
            //@ share_Vec(k_len, self);
            //@ let self_ref1 = precreate_ref(self);
            //@ init_ref_Vec_(self_ref1);
            //@ open_frac_borrow(k_len, ref_initialized_(self_ref1), 1/4);
            //@ open [?f1]ref_initialized_::<Vec<T, A>>(self_ref1)();
            //@ Vec_share__inv();
            //@ open Vec_share_(k_len, t, self_ref1, alloc_id, ptr, cap, length);
            //@ open_frac_borrow(k_len, Vec_frac_borrow_content(self_ref1, length), 1/8);
            //@ open [?flen]Vec_frac_borrow_content::<T, A>(self_ref1, length)();
            let len = self.len();
            //@ close [flen]Vec_frac_borrow_content::<T, A>(self_ref1, length)();
            //@ close_frac_borrow(flen, Vec_frac_borrow_content(self_ref1, length));
            //@ close [f1]ref_initialized_::<Vec<T, A>>(self_ref1)();
            //@ close_frac_borrow(f1, ref_initialized_(self_ref1));
            //@ let self_ref2 = precreate_ref(self);
            //@ init_ref_Vec_(self_ref2);
            //@ open_frac_borrow(k_len, ref_initialized_(self_ref2), 1/4);
            //@ open [?f2]ref_initialized_::<Vec<T, A>>(self_ref2)();
            let cur_cap = self.capacity();
            //@ close [f2]ref_initialized_::<Vec<T, A>>(self_ref2)();
            //@ close_frac_borrow(f2, ref_initialized_(self_ref2));
            //@ end_lifetime(k_len);
            //@ end_share_Vec(self);
            if len == cur_cap {
                //@ let k_it = begin_lifetime();
                //@ close_full_borrow_content::<I>(t, &iterator);
                //@ borrow(k_it, <I>.full_borrow_content(t, &iterator));
                //@ produce_type_interp::<I>();
                //@ share_full_borrow::<I>(k_it, t, &iterator);
                //@ let it_ref = precreate_ref(&iterator);
                //@ init_ref_share::<I>(k_it, t, it_ref);
                //@ leak type_interp::<I>();
                //@ open_frac_borrow(k_it, ref_initialized_(it_ref), 1/2);
                //@ open [?fit]ref_initialized_::<I>(it_ref)();
                let lower = size_hint_lower__VeriFast_wrapper(&iterator);
                //@ close [fit]ref_initialized_::<I>(it_ref)();
                //@ close_frac_borrow(fit, ref_initialized_(it_ref));
                //@ end_lifetime(k_it);
                //@ borrow_end(k_it, <I>.full_borrow_content(t, &iterator));
                //@ open_full_borrow_content::<I>(t, &iterator);
                self.reserve(saturating_add_one_usize__VeriFast_wrapper(lower));
            }
            //@ Vec_inv2();
            //@ assert Vec(t, ?self_res, ?alloc_id1, ?ptr1, ?cap1, len);
            //@ assert array_at_lft(alloc_id1.lft, ptr1, len, ?elems1);
            // ignore-tidy-undocumented-unsafe
            unsafe {
                let base_ptr = self.as_mut_ptr();
                //@ open array_at_lft_(alloc_id1.lft, ptr1 + len, cap1 - len, _);
                let dst = base_ptr.add(len);
                //@ lifetime_inclusion_trans(flft, lft_of_type::<A>(), alloc_id1.lft);
                //@ let q_lft = lifetime_token_trade(flft, 1/2, alloc_id1.lft);
                //@ open_points_to_at_lft_(dst, q_lft);
                ptr::write(dst, element);
                //@ close_points_to_at_lft(dst);
                //@ lifetime_token_trade_back(q_lft, alloc_id1.lft);
                //@ array_at_lft_snoc::<T>(alloc_id1.lft, ptr1, len);
                //@ close own::<T>(t)(element);
                //@ close foreach([], own::<T>(t));
                //@ close foreach([element], own::<T>(t));
                //@ foreach_append(elems1, [element]);
                // Since next() executes user code which can panic we have to bump the length
                // after each step.
                // NB can't overflow since we would have had to alloc the address space
                self.set_len(len + 1);
            }
            //@ close <Vec<T, A>>.own(t, *self);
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
    fn drop(&mut self)
    //@ req thread_token(?t) &*& t == currentThread &*& <Vec<T, A>>.full_borrow_content(t, self)();
    //@ ens thread_token(t) &*& (*self).buf |-> ?buf &*& <raw_vec::RawVec<T, A>>.own(t, buf) &*& (*self).len |-> ?len &*& usize_own(t, len) &*& struct_Vec_padding::<T, A>(self);
    {
        //@ open <Vec<T, A>>.full_borrow_content(t, self)();
        //@ open <Vec<T, A>>.own(t, *self);
        //@ assert Vec(t, ?self0, ?alloc_id, ?ptr, ?capacity, ?length);
        //@ assert array_at_lft(_, ptr, length, ?vs);
        //@ Vec_inv2();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            // use drop for [T]
            // use a raw slice to refer to the elements of the vector as weakest necessary type;
            // could avoid questions of validity in certain cases
            let p = self.as_mut_ptr();
            //@ assert *self |-> ?self1;
            //@ open Vec(t, self1, alloc_id, ptr, capacity, length);
            //@ open_points_to(self);
            //@ close_points_to(&(*self).buf);
            let l = self.len;
            let s = p.cast_slice(l);
            //@ close_points_to_slice_at_lft(s);
            //@ lifetime_inclusion_trans(func_lft, lft_of_type::<A>(), alloc_id.lft);
            //@ let q = lifetime_token_trade(func_lft, 1/2, alloc_id.lft);
            //@ open_points_to_at_lft(s, q);
            //@ close <[T]>.own(t, slice_of_elems(vs));
            let r = ptr_drop_in_place_mut__VeriFast_wrapper(s);
            //@ close_points_to_at_lft_(s);
            //@ lifetime_token_trade_back(q, alloc_id.lft);
            //@ open_points_to_slice_at_lft_(s);
            //@ array_at_lft__join(ptr);
            //@ close <raw_vec::RawVec<T, A>>.own(t, self1.buf);
            //@ close usize_own(t, self1.len);
            r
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
    use core::kani;

    use crate::vec::Vec;

    // Size chosen for testing the empty vector (0), middle element removal (1)
    // and last element removal (2) cases while keeping verification tractable
    const ARRAY_LEN: usize = 3;

    #[kani::proof]
    pub fn verify_swap_remove() {
        // Creating a vector directly from a fixed length arbitrary array
        let mut arr: [i32; ARRAY_LEN] = kani::Arbitrary::any_array();
        let mut vect = Vec::from(&arr);

        // Recording the original length and a copy of the vector for validation
        let original_len = vect.len();
        let original_vec = vect.clone();

        // Generating a nondeterministic index which is guaranteed to be within bounds
        let index: usize = kani::any_where(|x| *x < original_len);

        let removed = vect.swap_remove(index);

        // Verifying that the length of the vector decreases by one after the operation is performed
        assert!(vect.len() == original_len - 1, "Length should decrease by 1");

        // Verifying that the removed element matches the original element at the index
        assert!(removed == original_vec[index], "Removed element should match original");

        // Verifying that the removed index now contains the element originally at the vector's last index if applicable
        if index < original_len - 1 {
            assert!(
                vect[index] == original_vec[original_len - 1],
                "Index should contain last element"
            );
        }

        // Check that all other unaffected elements remain unchanged
        let k = kani::any_where(|&x: &usize| x < original_len - 1);
        if k != index {
            assert!(vect[k] == arr[k]);
        }
    }
}
