use core::any::Any;
use core::cell::CloneFromCell;
#[cfg(not(no_global_oom_handling))]
use core::clone::TrivialClone;
use core::clone::{CloneToUninit, Share, UseCloned};
use core::cmp::Ordering;
use core::hash::{Hash, Hasher};
#[cfg(not(no_global_oom_handling))]
use core::iter;
use core::marker::{PhantomData, Unsize};
use core::mem::{self, Alignment, ManuallyDrop};
use core::num::NonZeroUsize;
use core::ops::{CoerceUnsized, Deref, DerefMut, DerefPure, DispatchFromDyn, LegacyReceiver};
#[cfg(not(no_global_oom_handling))]
use core::ops::{Residual, Try};
use core::panic::{RefUnwindSafe, UnwindSafe};
use core::pin::{Pin, PinSafePointer};
use core::ptr::{self, NonNull};
#[cfg(not(no_global_oom_handling))]
use core::slice::from_raw_parts_mut;
use core::sync::atomic::Ordering::{Acquire, Relaxed, Release};
use core::sync::atomic::{self, Atomic};
use core::{borrow, fmt, hint, intrinsics};
#[cfg(kani)]
use core::{kani, ub_checks};

#[cfg(kani)]
use safety::{ensures, requires};

#[cfg(not(no_global_oom_handling))]
use crate::alloc::handle_alloc_error;
use crate::alloc::{
    AllocError, Allocator, AllocatorClone, AllocatorNightly, Global, Layout, StaticAllocator,
};
use crate::borrow::{Cow, ToOwned};
use crate::boxed::Box;
use crate::rc::is_dangling;
#[cfg(not(no_global_oom_handling))]
use crate::string::String;
#[cfg(not(no_global_oom_handling))]
use crate::vec::Vec;

/// A soft limit on the amount of references that may be made to an `Arc`.
///
/// Going above this limit will abort your program (although not
/// necessarily) at _exactly_ `MAX_REFCOUNT + 1` references.
/// Trying to go above it might call a `panic` (if not actually going above it).
///
/// This is a global invariant, and also applies when using a compare-exchange loop.
///
/// See comment in `Arc::clone`.
const MAX_REFCOUNT: usize = (isize::MAX) as usize;

#[cold]
#[cfg_attr(not(panic = "immediate-abort"), inline(never))]
#[cfg_attr(panic = "immediate-abort", inline)]
#[track_caller]
fn panic_arc_overflow() -> !
//@ req thread_token(?t);
//@ ens false;
//@ on_unwind_ens thread_token(t);
{
    panic!("Arc counter overflow");
}

#[cfg(not(sanitize = "thread"))]
macro_rules! acquire {
    ($x:expr) => {
        atomic::fence(Acquire)
    };
}

// ThreadSanitizer does not support memory fences. To avoid false positive
// reports in Arc / Weak implementation use atomic loads for synchronization
// instead.
#[cfg(sanitize = "thread")]
macro_rules! acquire {
    ($x:expr) => {
        $x.load(Acquire)
    };
}

/// A thread-safe reference-counting pointer. 'Arc' stands for 'Atomically
/// Reference Counted'.
///
/// The type `Arc<T>` provides shared ownership of a value of type `T`,
/// allocated in the heap. Invoking [`clone`][clone] on `Arc` produces
/// a new `Arc` instance, which points to the same allocation on the heap as the
/// source `Arc`, while increasing a reference count. When the last `Arc`
/// pointer to a given allocation is destroyed, the value stored in that allocation (often
/// referred to as "inner value") is also dropped.
///
/// Shared references in Rust disallow mutation by default, and `Arc` is no
/// exception: you cannot generally obtain a mutable reference to something
/// inside an `Arc`. If you do need to mutate through an `Arc`, you have several options:
///
/// 1. Use interior mutability with synchronization primitives like [`Mutex`][mutex],
///    [`RwLock`][rwlock], or one of the [`Atomic`][atomic] types.
///
/// 2. Use clone-on-write semantics with [`Arc::make_mut`] which provides efficient mutation
///    without requiring interior mutability. This approach clones the data only when
///    needed (when there are multiple references) and can be more efficient when mutations
///    are infrequent.
///
/// 3. Use [`Arc::get_mut`] when you know your `Arc` is not shared (has a reference count of 1),
///    which provides direct mutable access to the inner value without any cloning.
///
/// ```
/// use std::sync::Arc;
///
/// let mut data = Arc::new(vec![1, 2, 3]);
///
/// // This will clone the vector only if there are other references to it
/// Arc::make_mut(&mut data).push(4);
///
/// assert_eq!(*data, vec![1, 2, 3, 4]);
/// ```
///
/// **Note**: This type is only available on platforms that support atomic
/// loads and stores of pointers, which includes all platforms that support
/// the `std` crate but not all those which only support [`alloc`](crate).
/// This may be detected at compile time using `#[cfg(target_has_atomic = "ptr")]`.
///
/// ## Thread Safety
///
/// Unlike [`Rc<T>`], `Arc<T>` uses atomic operations for its reference
/// counting. This means that it is thread-safe. The disadvantage is that
/// atomic operations are more expensive than ordinary memory accesses. If you
/// are not sharing reference-counted allocations between threads, consider using
/// [`Rc<T>`] for lower overhead. [`Rc<T>`] is a safe default, because the
/// compiler will catch any attempt to send an [`Rc<T>`] between threads.
/// However, a library might choose `Arc<T>` in order to give library consumers
/// more flexibility.
///
/// `Arc<T>` will implement [`Send`] and [`Sync`] as long as the `T` implements
/// [`Send`] and [`Sync`]. Why can't you put a non-thread-safe type `T` in an
/// `Arc<T>` to make it thread-safe? This may be a bit counter-intuitive at
/// first: after all, isn't the point of `Arc<T>` thread safety? The key is
/// this: `Arc<T>` makes it thread safe to have multiple ownership of the same
/// data, but it  doesn't add thread safety to its data. Consider
/// <code>Arc<[RefCell\<T>]></code>. [`RefCell<T>`] isn't [`Sync`], and if `Arc<T>` was always
/// [`Send`], <code>Arc<[RefCell\<T>]></code> would be as well. But then we'd have a problem:
/// [`RefCell<T>`] is not thread safe; it keeps track of the borrowing count using
/// non-atomic operations.
///
/// In the end, this means that you may need to pair `Arc<T>` with some sort of
/// [`std::sync`] type, usually [`Mutex<T>`][mutex].
///
/// ## Breaking cycles with `Weak`
///
/// The [`downgrade`][downgrade] method can be used to create a non-owning
/// [`Weak`] pointer. A [`Weak`] pointer can be [`upgrade`][upgrade]d
/// to an `Arc`, but this will return [`None`] if the value stored in the allocation has
/// already been dropped. In other words, `Weak` pointers do not keep the value
/// inside the allocation alive; however, they *do* keep the allocation
/// (the backing store for the value) alive.
///
/// A cycle between `Arc` pointers will never be deallocated. For this reason,
/// [`Weak`] is used to break cycles. For example, a tree could have
/// strong `Arc` pointers from parent nodes to children, and [`Weak`]
/// pointers from children back to their parents.
///
/// # Cloning references
///
/// Creating a new reference from an existing reference-counted pointer is done using the
/// `Clone` trait implemented for [`Arc<T>`][Arc] and [`Weak<T>`][Weak].
///
/// ```
/// use std::sync::Arc;
/// let foo = Arc::new(vec![1.0, 2.0, 3.0]);
/// // The two syntaxes below are equivalent.
/// let a = foo.clone();
/// let b = Arc::clone(&foo);
/// // a, b, and foo are all Arcs that point to the same memory location
/// ```
///
/// ## `Deref` behavior
///
/// `Arc<T>` automatically dereferences to `T` (via the [`Deref`] trait),
/// so you can call `T`'s methods on a value of type `Arc<T>`. To avoid name
/// clashes with `T`'s methods, the methods of `Arc<T>` itself are associated
/// functions, called using [fully qualified syntax]:
///
/// ```
/// use std::sync::Arc;
///
/// let my_arc = Arc::new(());
/// let my_weak = Arc::downgrade(&my_arc);
/// ```
///
/// `Arc<T>`'s implementations of traits like `Clone` may also be called using
/// fully qualified syntax. Some people prefer to use fully qualified syntax,
/// while others prefer using method-call syntax.
///
/// ```
/// use std::sync::Arc;
///
/// let arc = Arc::new(());
/// // Method-call syntax
/// let arc2 = arc.clone();
/// // Fully qualified syntax
/// let arc3 = Arc::clone(&arc);
/// ```
///
/// [`Weak<T>`][Weak] does not auto-dereference to `T`, because the inner value may have
/// already been dropped.
///
/// [`Rc<T>`]: crate::rc::Rc
/// [clone]: Clone::clone
/// [mutex]: ../../std/sync/struct.Mutex.html
/// [rwlock]: ../../std/sync/struct.RwLock.html
/// [atomic]: core::sync::atomic
/// [downgrade]: Arc::downgrade
/// [upgrade]: Weak::upgrade
/// [RefCell\<T>]: core::cell::RefCell
/// [`RefCell<T>`]: core::cell::RefCell
/// [`std::sync`]: ../../std/sync/index.html
/// [`Arc::clone(&from)`]: Arc::clone
/// [fully qualified syntax]: https://doc.rust-lang.org/book/ch19-03-advanced-traits.html#fully-qualified-syntax-for-disambiguation-calling-methods-with-the-same-name
///
/// # Examples
///
/// Sharing some immutable data between threads:
///
/// ```ignore-wasm
/// use std::sync::Arc;
/// use std::thread;
///
/// let five = Arc::new(5);
///
/// for _ in 0..10 {
///     let five = Arc::clone(&five);
///
///     thread::spawn(move || {
///         println!("{five:?}");
///     });
/// }
/// ```
///
/// Sharing a mutable [`AtomicUsize`]:
///
/// [`AtomicUsize`]: core::sync::atomic::AtomicUsize "sync::atomic::AtomicUsize"
///
/// ```ignore-wasm
/// use std::sync::Arc;
/// use std::sync::atomic::{AtomicUsize, Ordering};
/// use std::thread;
///
/// let val = Arc::new(AtomicUsize::new(5));
///
/// for _ in 0..10 {
///     let val = Arc::clone(&val);
///
///     thread::spawn(move || {
///         let v = val.fetch_add(1, Ordering::Relaxed);
///         println!("{v:?}");
///     });
/// }
/// ```
///
/// See the [`rc` documentation][rc_examples] for more examples of reference
/// counting in general.
///
/// [rc_examples]: crate::rc#examples
#[doc(search_unbox)]
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_insignificant_dtor]
#[diagnostic::on_move(
    message = "the type `{Self}` does not implement `Copy`",
    label = "this move could be avoided by cloning the original `{Self}`, which is inexpensive",
    note = "consider using `Arc::clone`"
)]
pub struct Arc<
    T: ?Sized,
    // FIXME: When stabilizing this parameter, the `AllocatorNightly`
    // bound on the `From<Box>` impl *must* be weaked to `Allocator`,
    // as `Box` is fundamental!
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")] A: Allocator = Global,
> {
    ptr: NonNull<ArcInner<T>>,
    phantom: PhantomData<ArcInner<T>>,
    alloc: A,
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: ?Sized + Sync + Send, A: Allocator + Send + Sync> Send for Arc<T, A> {}
#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<T: ?Sized + Sync + Send, A: Allocator + Send + Sync> Sync for Arc<T, A> {}

/*@
// =============================================================================
// Phase 2 Concurrent 6-State Separation-Logic Model for Arc<T, A>, Weak<T, A>,
// and UniqueArc<T, A> (integrated from `atomic_model/` with `arc_atomic_cas`).
// Supports generic `T: ?Sized` (including `!Send`/`!Sync` via `owner_tid`),
// generic `A: Allocator` (via `alloc_id`), `usize::MAX` weak-lock sentinel,
// and `Weak::new()` dangling `usize::MAX` sentinel.
// =============================================================================

fix Narc() -> *u8 { 42 as *u8 }
fix Marc() -> mask_t { MaskSingle(Narc) }

inductive arc_mode =
    | ModeShared(dk: lifetime_t)
    | ModeExclusive
    | ModeExclusiveLocked
    | ModeDataOut
    | ModeDataDropped
    | ModeDealloced;

// Strong-reference counting predicate anchored at fixed ghost cell `sgid`.
pred dlft_pred(sgid: i32; dk_opt: option<lifetime_t>) =
    ghost_cell(sgid, dk_opt) &*&
    match dk_opt {
        some(dk) => lifetime_token(dk),
        none => true,
    };

// Explicit weak-reference counting predicate anchored at fixed ghost cell `wgid`.
pred weak_pred(wgid: i32; dealloced: bool) =
    ghost_cell(wgid, dealloced);

inductive weak_lock_state =
    | LockFree
    | LockExcl
    | LockShared(lf: real);

pred shared_weak_lock(lock_gid: i32, sgid: i32, dk: lifetime_t, locked: bool) =
    [1/2]ghost_cell::<weak_lock_state>(lock_gid, ?ls) &*&
    match ls {
        LockShared(lf) => locked == true &*& 0 < lf &*& [lf]ghost_cell(sgid, some(dk)),
        LockFree => locked == false &*& [1/2]ghost_cell::<weak_lock_state>(lock_gid, LockFree),
        LockExcl => false,
    };

// Polymorphic backing-memory reassembly for `T: ?Sized`: given reclaimed
// `strong`, `weak`, and dropped `data` bytes, reassembles the full allocation
// block + byte array at `alloc_id.lft` for `Allocator::deallocate`.
// Padding + lifetime-token outside `strong`, `weak`, `data` for polymorphic `ArcInner<T: ?Sized>`.
pred ArcInner_padding_at_lft<T>(k: lifetime_t, layout: std::alloc::Layout, ptr: *ArcInner<T>);

pred ArcInner_backing<T>(alloc_id: std::alloc::alloc_id_t, layout: std::alloc::Layout, ptr: *ArcInner<T>) =
    std::alloc::alloc_block_in(alloc_id, ptr as *u8, layout) &*&
    ArcInner_padding_at_lft::<T>(alloc_id.lft, layout, ptr);

lem ArcInner_sized_to_padding_at_lft<T>(k: lifetime_t, ptr: *ArcInner<T>, q: real)
    req close_points_to_at_lft_token(1, k, ptr, q) &*& struct_ArcInner_padding::<T>(ptr);
    ens ArcInner_padding_at_lft::<T>(k, std::alloc::Layout::new::<ArcInner<T>>(), ptr);
{
    assume(false); // VeriFast lacks open_struct on `?Sized`-generic structs (`struct ArcInner<T: ?Sized>`)
}

lem ArcInner_reassemble_to_array_at_lft<T: ?Sized>(alloc_id: std::alloc::alloc_id_t, layout: std::alloc::Layout, ptr: *ArcInner<T>)
    req ArcInner_backing::<T>(alloc_id, layout, ptr) &*&
        arc_atomic_cas::AtomicUsize(&(*ptr).strong, _) &*&
        arc_atomic_cas::AtomicUsize(&(*ptr).weak, _) &*&
        (*ptr).data |-> _;
    ens std::alloc::alloc_block_in(alloc_id, ptr as *u8, layout) &*&
        array_at_lft_(alloc_id.lft, ptr as *u8, layout.size(), _);
{
    assume(false); // Inverse of `ArcInner_sized_to_padding_at_lft` / raw layout split for `T: ?Sized`
}

lem ArcInner_reassemble_uninit_to_array_at_lft<T: ?Sized>(alloc_id: std::alloc::alloc_id_t, layout: std::alloc::Layout, ptr: *ArcInner<T>)
    req ArcInner_backing::<T>(alloc_id, layout, ptr) &*&
        arc_atomic_cas::AtomicUsize(&(*ptr).strong, _) &*&
        arc_atomic_cas::AtomicUsize(&(*ptr).weak, _) &*&
        (*ptr).data |-?-> _;
    ens std::alloc::alloc_block_in(alloc_id, ptr as *u8, layout) &*&
        array_at_lft_(alloc_id.lft, ptr as *u8, layout.size(), _);
{
    assume(false); // Same as `ArcInner_reassemble_to_array_at_lft` when `data` is uninitialized (`UniqueArcUninit`)
}

lem ArcInner_split_from_array_at_lft<T: ?Sized>(alloc_id: std::alloc::alloc_id_t, layout: std::alloc::Layout, ptr: *ArcInner<T>)
    req std::alloc::alloc_block_in(alloc_id, ptr as *u8, layout) &*&
        array_at_lft_(alloc_id.lft, ptr as *u8, layout.size(), _) &*&
        layout == std::alloc::Layout::for_value(ptr) &*&
        (ptr as usize) != 0 &*& (ptr as usize) != usize::MAX;
    ens ArcInner_backing::<T>(alloc_id, layout, ptr) &*&
        (*ptr).strong |-?-> _ &*&
        (*ptr).weak |-?-> _ &*&
        (*ptr).data |-?-> _ &*&
        pointer_within_limits(&(*ptr).strong) == true &*&
        pointer_within_limits(&(*ptr).weak) == true &*&
        pointer_within_limits(&(*ptr).data) == true &*&
        ptr_within_limits(ptr as pointer) == true &*&
        ptr_within_limits(&(*ptr).data as pointer) == true;
{
    assume(false); // Inverse of `ArcInner_reassemble_to_array_at_lft`: raw layout split for `#[repr(C)] ArcInner<T: ?Sized>`
}

lem MaybeUninit_uninit_to_fbc<T>(t: thread_id_t, p: *std::mem::MaybeUninit<T>)
    req *p |-?-> _;
    ens (<std::mem::MaybeUninit<T>>.full_borrow_content)(t, p)();
{
    std::mem::MaybeUninit__to_MaybeUninit::<T>(p);
    assert *p |-> ?v;
    assume(false); // VeriFast prelude omits `close_MaybeUninit_own` (`MaybeUninit<T>` has trivial validity invariant `true`)
}

lem Slice_MaybeUninit_uninit_to_fbc<T>(t: thread_id_t, p: *[std::mem::MaybeUninit<T>])
    req *p |-?-> _;
    ens (<[std::mem::MaybeUninit<T>]>.full_borrow_content)(t, p)();
{
    assume(false); // Unsized slice equivalent of `array__MaybeUninit_to_array_MaybeUninit` (`[MaybeUninit<T>]` has trivial validity)
}

// 6-state concurrent separation-logic invariant for `ArcInner<T>`.
pred_ctor Arc_inv<T>(
    inv_gid: i32,
    sgid: i32,
    wgid: i32,
    lock_gid: i32,
    imp_gid: i32,
    alloc_id: std::alloc::alloc_id_t,
    layout: std::alloc::Layout,
    owner_tid: thread_id_t,
    ptr: *ArcInner<T>
)() =
    counting(dlft_pred, sgid, ?s_cnt, ?dk_opt) &*&
    counting(weak_pred, wgid, ?w_cnt, ?dealloced) &*&
    [1/2]ghost_cell::<arc_mode>(inv_gid, ?mode) &*&
    s_cnt >= 0 &*& w_cnt >= 0 &*&
    match mode {
        ModeShared(dk) =>
            [1/2]ghost_cell(inv_gid, ModeShared(dk)) &*&
            dk_opt == some(dk) &*&
            dealloced == false &*&
            s_cnt >= 1 &*& s_cnt <= usize::MAX &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).strong, s_cnt) &*&
            shared_weak_lock(lock_gid, sgid, dk, ?locked) &*&
            if locked { w_cnt == 0 &*& arc_atomic_cas::AtomicUsize(&(*ptr).weak, usize::MAX) }
            else { w_cnt + 1 < usize::MAX &*& arc_atomic_cas::AtomicUsize(&(*ptr).weak, w_cnt + 1) } &*&
            ghost_cell(imp_gid, 0) &*&
            borrow_end_token(dk, <T>.full_borrow_content(owner_tid, &(*ptr).data)) &*&
            [_](<T>.share)(dk, owner_tid, &(*ptr).data) &*&
            ArcInner_backing::<T>(alloc_id, layout, ptr),
        ModeExclusive =>
            dk_opt == none &*&
            dealloced == false &*&
            s_cnt == 0 &*&
            w_cnt == 0 &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).strong, 1) &*&
            ghost_cell::<weak_lock_state>(lock_gid, LockFree) &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).weak, 1) &*&
            ghost_cell(imp_gid, 0) &*&
            ArcInner_backing::<T>(alloc_id, layout, ptr),
        ModeExclusiveLocked =>
            dk_opt == none &*&
            dealloced == false &*&
            s_cnt == 0 &*&
            w_cnt == 0 &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).strong, 1) &*&
            [1/2]ghost_cell::<weak_lock_state>(lock_gid, LockExcl) &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).weak, usize::MAX) &*&
            ghost_cell(imp_gid, 0) &*&
            ArcInner_backing::<T>(alloc_id, layout, ptr),
        ModeDataOut =>
            // `strong == 0`, `weak == w_cnt + 1`, and the holder of `[1/2]ghost_cell(imp_gid, 1)`
            // exclusively owns `(*ptr).data` (used by `Arc::drop` / `try_unwrap` / `UniqueArc` / `new_cyclic`).
            [1/2]ghost_cell(inv_gid, ModeDataOut) &*&
            dk_opt == none &*&
            dealloced == false &*&
            s_cnt == 0 &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).strong, 0) &*&
            ghost_cell::<weak_lock_state>(lock_gid, LockFree) &*&
            w_cnt + 1 < usize::MAX &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).weak, w_cnt + 1) &*&
            [1/2]ghost_cell(imp_gid, 1) &*&
            ArcInner_backing::<T>(alloc_id, layout, ptr),
        ModeDataDropped =>
            [1/2]ghost_cell(inv_gid, ModeDataDropped) &*&
            dk_opt == none &*&
            dealloced == false &*&
            s_cnt == 0 &*&
            w_cnt >= 1 &*& w_cnt < usize::MAX &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).strong, 0) &*&
            ghost_cell::<weak_lock_state>(lock_gid, LockFree) &*&
            arc_atomic_cas::AtomicUsize(&(*ptr).weak, w_cnt) &*&
            ghost_cell(imp_gid, 2) &*&
            (*ptr).data |-> _ &*&
            ArcInner_backing::<T>(alloc_id, layout, ptr),
        ModeDealloced =>
            [1/2]ghost_cell(inv_gid, ModeDealloced) &*&
            dk_opt == none &*&
            dealloced == true &*&
            s_cnt == 0 &*&
            w_cnt == 0 &*&
            ghost_cell::<weak_lock_state>(lock_gid, LockFree) &*&
            ghost_cell(imp_gid, 2),
    };

// Persistent metadata shared by all `Arc`, `Weak`, and `UniqueArc` handles to the same `ArcInner<T>`.
pred ArcInner_meta<T>(
    inv_gid: i32,
    sgid: i32,
    wgid: i32,
    lock_gid: i32,
    imp_gid: i32,
    alloc_id: std::alloc::alloc_id_t,
    layout: std::alloc::Layout,
    owner_tid: thread_id_t,
    ptr: *ArcInner<T>;
) =
    [_]atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr)) &*&
    pointer_within_limits(&(*ptr).strong) == true &*&
    pointer_within_limits(&(*ptr).weak) == true &*&
    pointer_within_limits(&(*ptr).data) == true &*&
    ptr_within_limits(ptr as pointer) == true &*&
    ptr_within_limits(&(*ptr).data as pointer) == true &*&
    (ptr as usize) != 0 &*& (ptr as usize) != usize::MAX &*&
    layout == std::alloc::Layout::for_value(ptr);

pred<T, A> <Arc<T, A>>.own(t, arc) =
    [_]std::ptr::NonNull_own(default_tid, arc.ptr) &*&
    [_]exists(?ptr) &*& arc.ptr.as_ptr() == ptr &*&
    std::alloc::Allocator(t, arc.alloc, ?alloc_id) &*&
    [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ptr) &*&
    (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
    exists::<bool>(?exclusive) &*&
    if exclusive {
        [1/2]ghost_cell(inv_gid, ModeExclusive) &*&
        ((<T>.full_borrow_content)(owner_tid, &(*ptr).data))()
    } else {
        ticket(dlft_pred, sgid, ?frac) &*&
        [frac]dlft_pred(sgid, some(?dk)) &*&
        [_](<T>.share)(dk, owner_tid, &(*ptr).data)
    };

pred Arc_own_in<T, A>(t: thread_id_t, arc: Arc<T, A>, alloc_id: std::alloc::alloc_id_t) =
    [_]std::ptr::NonNull_own(default_tid, arc.ptr) &*&
    [_]exists(?ptr) &*& arc.ptr.as_ptr() == ptr &*&
    std::alloc::Allocator(t, arc.alloc, alloc_id) &*&
    [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ptr) &*&
    (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
    exists::<bool>(?exclusive) &*&
    if exclusive {
        [1/2]ghost_cell(inv_gid, ModeExclusive) &*&
        ((<T>.full_borrow_content)(owner_tid, &(*ptr).data))()
    } else {
        ticket(dlft_pred, sgid, ?frac) &*&
        [frac]dlft_pred(sgid, some(?dk)) &*&
        [_](<T>.share)(dk, owner_tid, &(*ptr).data)
    };

lem Arc_own_in_to_own<T: ?Sized, A>(t: thread_id_t, arc: Arc<T, A>, alloc_id: std::alloc::alloc_id_t)
    req Arc_own_in::<T, A>(t, arc, alloc_id);
    ens Arc_own::<T, A>(t, arc);
{
    open Arc_own_in::<T, A>(t, arc, alloc_id);
    close Arc_own::<T, A>(t, arc);
}

pred_ctor Arc_ptr_bc<T, A>(l: *Arc<T, A>, nnp: std::ptr::NonNull<ArcInner<T>>)(;) =
    (*l).ptr |-> nnp &*& struct_Arc_padding(l);

pred_ctor strong_ticket_(sgid: i32, dk: lifetime_t, frac: real)(;) =
    ticket(dlft_pred, sgid, frac) &*& [frac]ghost_cell(sgid, some(dk));

pred<T, A> <Arc<T, A>>.share(k, t, l) =
    [_]exists(?nnp) &*&
    [_]frac_borrow(k, Arc_ptr_bc(l, nnp)) &*&
    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
    [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
    [_]std::alloc::Allocator_share(k, t, &(*l).alloc, ?alloc_id) &*&
    pointer_within_limits(&(*l).alloc) == true &*&
    [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ptr) &*&
    (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
    [_]exists(?dk) &*& [_]exists(?frac) &*&
    [_]frac_borrow(k, strong_ticket_(sgid, dk, frac)) &*&
    [_]frac_borrow(k, lifetime_token_(frac, dk)) &*&
    [_](<T>.share)(dk, owner_tid, &(*ptr).data);

// --- Helper arithmetic & concurrent lifetime lemmas ---

lem mod_eq_minus_one(x: i32, m: i32)
    req 1 <= x &*& x <= m;
    ens (x + m) % (m + 1) == x - 1;
{
    div_rem_nonneg(x + m, m + 1);
    assert x + m == (x + m) / (m + 1) * (m + 1) + (x + m) % (m + 1);
    if ((x + m) / (m + 1) < 1) {} else {
        if ((x + m) / (m + 1) > 1) {
            assert 2 <= (x + m) / (m + 1);
            mul_mono_l(2, (x + m) / (m + 1), m + 1);
        } else {}
    }
    assert (x + m) / (m + 1) == 1;
}

lem mod_eq_plus_one(x: i32, m: i32)
    req 0 <= x &*& x < m;
    ens (x + 1) % (m + 1) == x + 1;
{
    div_rem_nonneg(x + 1, m + 1);
    assert x + 1 == (x + 1) / (m + 1) * (m + 1) + (x + 1) % (m + 1);
    if ((x + 1) / (m + 1) >= 1) {
        mul_mono_l(1, (x + 1) / (m + 1), m + 1);
    } else {}
    assert (x + 1) / (m + 1) == 0;
}

lem close_dlft_pred_some(sgid: i32, dk: lifetime_t) -> real
    req [?q]ghost_cell(sgid, some(dk)) &*& [?q1]lifetime_token(dk);
    ens [result]dlft_pred(sgid, some(dk)) &*& [q - result]ghost_cell(sgid, some(dk)) &*& [q1 - result]lifetime_token(dk) &*& 0 < result;
{
    lifetime_token_inv(dk);
    ghost_cell_fraction_info(sgid);
    let r = if q < q1 { q / 2 } else { q1 / 2 };
    close [r]dlft_pred(sgid, some(dk));
    return r;
}

fix raw_to_arc_inner<T: ?Sized>(ptr: *const T, offset: usize) -> *ArcInner<T> {
    (ptr_add(ptr as pointer, -offset) as *T) as *ArcInner<T>
}

// Concurrent separation-logic ownership of a raw `*const T` pointer obtained from
// `Arc::into_raw` / `Arc::into_raw_with_allocator`, tied to `alloc_id`.
pred Arc_raw_own<T>(t: thread_id_t, ptr: *const T, alloc_id: std::alloc::alloc_id_t) =
    is_power_of_2(std::mem::align_of_val(ptr)) == true &*&
    std::mem::align_of_val(ptr) <= isize::MAX as usize &*&
    arc_data_offset(std::mem::align_of_val(ptr)) <= isize::MAX as usize &*&
    arc_data_offset(std::mem::align_of_val(ptr)) < (ptr as usize) &*&
    ptr_within_limits(ptr as pointer) == true &*&
    ptr_within_limits(ptr_add(ptr as pointer, -arc_data_offset(std::mem::align_of_val(ptr)))) == true &*&
    [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ?arc_ptr) &*&
    arc_ptr == raw_to_arc_inner::<T>(ptr, arc_data_offset(std::mem::align_of_val(ptr))) &*&
    (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
    exists::<bool>(?exclusive) &*&
    if exclusive {
        [1/2]ghost_cell(inv_gid, ModeExclusive) &*&
        ((<T>.full_borrow_content)(owner_tid, &(*arc_ptr).data))()
    } else {
        ticket(dlft_pred, sgid, ?frac) &*&
        [frac]dlft_pred(sgid, some(?dk)) &*&
        [_](<T>.share)(dk, owner_tid, &(*arc_ptr).data)
    };

lem Arc_raw_own_facts<T: ?Sized>(t: thread_id_t, ptr: *const T, alloc_id: std::alloc::alloc_id_t)
    req Arc_raw_own::<T>(t, ptr, alloc_id);
    ens Arc_raw_own::<T>(t, ptr, alloc_id) &*&
        is_power_of_2(std::mem::align_of_val(ptr)) == true &*&
        std::mem::align_of_val(ptr) <= isize::MAX as usize &*&
        arc_data_offset(std::mem::align_of_val(ptr)) <= isize::MAX as usize &*&
        arc_data_offset(std::mem::align_of_val(ptr)) < (ptr as usize) &*&
        ptr_within_limits(ptr as pointer) == true &*&
        ptr_within_limits(ptr_add(ptr as pointer, -arc_data_offset(std::mem::align_of_val(ptr)))) == true;
{
    open Arc_raw_own::<T>(t, ptr, alloc_id);
    close Arc_raw_own::<T>(t, ptr, alloc_id);
}

// Concurrent separation-logic ownership of a raw `*const T` pointer obtained from
// `Weak::into_raw` / `Weak::into_raw_with_allocator` (including dangling `usize::MAX`), tied to `alloc_id`.
pred Weak_raw_own<T>(t: thread_id_t, ptr: *const T, alloc_id: std::alloc::alloc_id_t) =
    ((ptr as usize) == usize::MAX || (
        is_power_of_2(std::mem::align_of_val(ptr)) == true &&
        std::mem::align_of_val(ptr) <= isize::MAX as usize &&
        arc_data_offset(std::mem::align_of_val(ptr)) <= isize::MAX as usize &&
        arc_data_offset(std::mem::align_of_val(ptr)) < (ptr as usize) &&
        ptr_within_limits(ptr as pointer) == true &&
        ptr_within_limits(ptr_add(ptr as pointer, -arc_data_offset(std::mem::align_of_val(ptr)))) == true
    )) &*&
    if (ptr as usize) == usize::MAX {
        true
    } else {
        [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ?arc_ptr) &*&
        arc_ptr == raw_to_arc_inner::<T>(ptr, arc_data_offset(std::mem::align_of_val(ptr))) &*&
        (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
        exists::<bool>(?is_implicit) &*&
        if is_implicit {
            [1/2]ghost_cell(imp_gid, 1) &*& (*arc_ptr).data |-> _
        } else {
            ticket(weak_pred, wgid, ?wfrac) &*& [wfrac]weak_pred(wgid, false)
        }
    };

// Helper predicates for `Arc::is_unique` and `Arc::get_mut` (matching `atomic_model/arc_weak_test.rs`).
pred UniqueState<T>(inv_gid: i32, sgid: i32, lock_gid: i32, owner_tid: thread_id_t, ptr: *ArcInner<T>, locked: bool, excl: bool) =
    if locked {
        if excl {
            [1/2]ghost_cell(inv_gid, ModeExclusiveLocked) &*&
            [1/2]ghost_cell::<weak_lock_state>(lock_gid, LockExcl) &*&
            ((<T>.full_borrow_content)(owner_tid, &(*ptr).data))()
        } else {
            ticket(dlft_pred, sgid, ?frac) &*&
            [frac]lifetime_token(?dk) &*&
            [frac/2]ghost_cell(sgid, some(dk)) &*&
            [1/2]ghost_cell::<weak_lock_state>(lock_gid, LockShared(frac/2)) &*&
            [_](<T>.share)(dk, owner_tid, &(*ptr).data)
        }
    } else {
        if excl {
            [1/2]ghost_cell(inv_gid, ModeExclusive) &*&
            ((<T>.full_borrow_content)(owner_tid, &(*ptr).data))()
        } else {
            ticket(dlft_pred, sgid, ?frac) &*&
            [frac]dlft_pred(sgid, some(?dk)) &*&
            [_](<T>.share)(dk, owner_tid, &(*ptr).data)
        }
    };

pred ArcPtrFrac(qnnp: real) = true;

pred SharedLockState(k: lifetime_t, sgid: i32, lock_gid: i32, dk: lifetime_t, frac: real, qs: real, locked: bool) =
    [_]frac_borrow(k, strong_ticket_(sgid, dk, frac)) &*&
    if locked {
        close_frac_borrow_token(?qf, strong_ticket_(sgid, dk, frac), qs, k) &*&
        [qf]ticket(dlft_pred, sgid, frac) &*&
        [qf * frac / 2]ghost_cell(sgid, some(dk)) &*&
        [1/2]ghost_cell::<weak_lock_state>(lock_gid, LockShared(qf * frac / 2))
    } else {
        [qs]lifetime_token(k)
    };

pred Arc_is_unique_req<T, A>(k: lifetime_t, t: thread_id_t, this: *Arc<T, A>, owned: bool, qa: real) =
    if owned {
        (*this).ptr |-> ?nnp &*&
        (*this).alloc |-> ?alloc &*&
        struct_Arc_padding(this) &*&
        Arc_own::<T, A>(t, Arc::<T, A> { ptr: nnp, alloc })
    } else {
        [qa]lifetime_token(k) &*& [_]Arc_share::<T, A>(k, t, this)
    };

pred Arc_is_unique_ens<T, A>(k: lifetime_t, t: thread_id_t, this: *Arc<T, A>, owned: bool, qa: real, res: bool) =
    if owned {
        (*this).ptr |-> ?nnp &*&
        (*this).alloc |-> ?alloc &*&
        struct_Arc_padding(this) &*&
        if res {
            [_]std::ptr::NonNull_own(default_tid, nnp) &*&
            [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
            std::alloc::Allocator(t, alloc, ?aid) &*&
            [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr) &*&
            (ot == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
            [1/2]ghost_cell(ig, ModeExclusive) &*&
            ((<T>.full_borrow_content)(ot, &(*ptr).data))()
        } else {
            Arc_own::<T, A>(t, Arc::<T, A> { ptr: nnp, alloc })
        }
    } else {
        [qa]lifetime_token(k)
    };

lem Arc_is_shared_from_borrow(sgid: i32, dk: lifetime_t, frac: real)
    req atomic_mask(?mask) &*& mask_le(Nlft, mask) == true &*&
        counting(dlft_pred, sgid, ?s_cnt, ?dk_opt) &*&
        [_]frac_borrow(?k, strong_ticket_(sgid, dk, frac)) &*&
        [_]frac_borrow(k, lifetime_token_(frac, dk)) &*&
        [?q]lifetime_token(k);
    ens atomic_mask(mask) &*& counting(dlft_pred, sgid, s_cnt, dk_opt) &*&
        [q]lifetime_token(k) &*& dk_opt == some(dk);
{
    open_frac_borrow_m(k, strong_ticket_(sgid, dk, frac), q / 2);
    open_frac_borrow_m(k, lifetime_token_(frac, dk), q / 2);
    open [?qt]strong_ticket_(sgid, dk, frac)();
    open [?qdk]lifetime_token_(frac, dk)();
    let qp = close_dlft_pred_some(sgid, dk);
    counting_match_fraction(dlft_pred, sgid);
    open [qp]dlft_pred(sgid, some(dk));
    close [qdk]lifetime_token_(frac, dk)();
    close [qt]strong_ticket_(sgid, dk, frac)();
    close_frac_borrow_m(qdk, lifetime_token_(frac, dk));
    close_frac_borrow_m(qt, strong_ticket_(sgid, dk, frac));
}

// VeriFast's `rust_belt/general.rsspec` omits `: ?Sized` on `share_full_borrow_m<T>`.
lem share_full_borrow_m_unsized<T: ?Sized>(k: lifetime_t, t: thread_id_t, l: *_)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, (<T>.full_borrow_content)(t, l)) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [_](<T>.share)(k, t, l) &*& [q]lifetime_token(k);
{
    assume(false);
}

lem Arc_exclusive_to_shared<T: ?Sized>(
    inv_gid: i32, sgid: i32, wgid: i32, lock_gid: i32, imp_gid: i32,
    alloc_id: std::alloc::alloc_id_t, layout: std::alloc::Layout, owner_tid: thread_id_t, ptr: *ArcInner<T>
)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*&
        [_]ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr) &*&
        [1/2]ghost_cell(inv_gid, ModeExclusive) &*&
        ((<T>.full_borrow_content)(owner_tid, &(*ptr).data))();
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*&
        [_]exists(?dk) &*&
        ticket(dlft_pred, sgid, ?frac) &*&
        [frac]dlft_pred(sgid, some(dk)) &*&
        [_](<T>.share)(dk, owner_tid, &(*ptr).data);
{
    open ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr);
    let dk = begin_lifetime_m();
    borrow_m(dk, (<T>.full_borrow_content)(owner_tid, &(*ptr).data));
    share_full_borrow_m_unsized::<T>(dk, owner_tid, &(*ptr).data);
    open_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr));
    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr)();
    ghost_cell_mutate(inv_gid, ModeShared(dk));
    stop_counting(dlft_pred, sgid);
    open dlft_pred(sgid, none);
    ghost_cell_mutate(sgid, some(dk));
    close dlft_pred(sgid, some(dk));
    start_counting(dlft_pred, sgid);
    let frac = create_ticket(dlft_pred, sgid);
    close shared_weak_lock(lock_gid, sgid, dk, false);
    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr)();
    close_atomic_space(Marc);
    leak exists(dk);
}

lem Arc_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Arc_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Arc_own::<T1, A1>(t, Arc::<T1, A1> { ptr: upcast(v.ptr), alloc: upcast(v.alloc) });
{
    assume(false); // VeriFast issue #610 (same as raw_vec.rs and tests/rust/safe_abstraction/arc.rs)
}

lem Arc_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Send(typeid(Arc<T, A>)) == true &*&
        Arc_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& Arc_own::<T, A>(t1, v);
{
    open Arc_own::<T, A>(t0, v);
    std::alloc::Allocator_send::<A>(t1, v.alloc);
    close Arc_own::<T, A>(t1, v);
}

lem Arc_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Arc<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]Arc_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Arc_share::<T, A>(k1, t, l);
{
    open Arc_share::<T, A>(k, t, l);
    assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr) &*&
        [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ?alloc_id, ?layout, ?owner_tid, ptr) &*&
        [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
    frac_borrow_mono(k, k1, Arc_ptr_bc(l, nnp));
    std::alloc::Allocator_share_mono::<A>(k, k1, t, &(*l).alloc);
    frac_borrow_mono(k, k1, strong_ticket_(sgid, dk, frac));
    frac_borrow_mono(k, k1, lifetime_token_(frac, dk));
    close Arc_share::<T, A>(k1, t, l);
    leak Arc_share::<T, A>(k1, t, l);
}

// VeriFast 26.10 omits cross-trait `Send` bounds from auto-generated `is_Sync` axioms on
// `unsafe impl<T: ?Sized + Sync + Send, A: Allocator + Send + Sync> Sync for Arc<T, A>`.
lem Arc_Sync_implies_T_Send_Sync<T, A>()
    req is_Sync(typeid(Arc<T, A>)) == true;
    ens is_Send(typeid(T)) == true &*& is_Sync(typeid(T)) == true &*& is_Send(typeid(A)) == true &*& is_Sync(typeid(A)) == true;
{
    assume(false);
}

lem Arc_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Sync(typeid(Arc<T, A>)) == true &*&
        [_]Arc_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Arc_share::<T, A>(k, t1, l);
{
    Arc_Sync_implies_T_Send_Sync::<T, A>();
    open Arc_share::<T, A>(k, t0, l);
    std::alloc::Allocator_sync::<A>(t1);
    close Arc_share::<T, A>(k, t1, l);
    leak Arc_share::<T, A>(k, t1, l);
}

lem Arc_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *Arc<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*&
        full_borrow(k, Arc_full_borrow_content::<T, A>(t, l));
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*&
        [_]Arc_share::<T, A>(k, t, l);
{
    let klong = open_full_borrow_strong_m(k, Arc_full_borrow_content::<T, A>(t, l), q);
    open Arc_full_borrow_content::<T, A>(t, l)();
    open Arc_own::<T, A>(t, ?arc);
    let nnp = arc.ptr;
    assert [_]exists::<*ArcInner<T>>(?ptr) &*&
        std::alloc::Allocator(t, arc.alloc, ?alloc_id) &*&
        [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ptr);
    open exists::<bool>(?exclusive);
    if exclusive {
        Arc_exclusive_to_shared::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr);
    } else {}
    assert ticket(dlft_pred, sgid, ?frac) &*& [frac]dlft_pred(sgid, some(?dk));
    leak exists(dk);
    open [frac]dlft_pred(sgid, some(dk));
    points_to_limits(&(*l).alloc);
    close Arc_ptr_bc::<T, A>(l, nnp)();
    std::alloc::close_Allocator_full_borrow_content_::<A>(t, &(*l).alloc);
    close strong_ticket_(sgid, dk, frac)();
    close lifetime_token_(frac, dk)();
    close sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk))();
    close sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk)))();
    close sep(Arc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk))))();
    {
        pred Ctx() =
            [_]std::ptr::NonNull_own(default_tid, nnp) &*&
            [_]exists(ptr) &*& nnp.as_ptr() == ptr &*&
            [_]ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr) &*&
            (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
            [_]exists(dk) &*&
            [_](<T>.share)(dk, owner_tid, &(*ptr).data);
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            sep(Arc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk)))),
            klong,
            Arc_full_borrow_content::<T, A>(t, l)
        )() {
            open Ctx();
            open sep(Arc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk))))();
            open Arc_ptr_bc::<T, A>(l, nnp)();
            open sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk)))();
            std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
            open sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk))();
            open strong_ticket_(sgid, dk, frac)();
            open lifetime_token_(frac, dk)();
            close [frac]dlft_pred(sgid, some(dk));
            close exists(false);
            close Arc_own::<T, A>(t, *l);
            close Arc_full_borrow_content::<T, A>(t, l)();
        } {
            close_full_borrow_strong_m(
                klong,
                Arc_full_borrow_content::<T, A>(t, l),
                sep(Arc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk))))
            );
        }
    }
    full_borrow_mono(klong, k, sep(Arc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk)))));
    full_borrow_split_m(k, Arc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk))));
    full_borrow_split_m(k, std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk)));
    full_borrow_split_m(k, strong_ticket_(sgid, dk, frac), lifetime_token_(frac, dk));
    full_borrow_into_frac_m(k, Arc_ptr_bc::<T, A>(l, nnp));
    std::alloc::share_Allocator_full_borrow_content_m::<A>(k, t, &(*l).alloc, alloc_id);
    full_borrow_into_frac_m(k, strong_ticket_(sgid, dk, frac));
    full_borrow_into_frac_m(k, lifetime_token_(frac, dk));
    leak exists(nnp);
    leak exists(frac);
    close Arc_share::<T, A>(k, t, l);
    leak Arc_share::<T, A>(k, t, l);
}

lem init_ref_Arc<T, A>(p: *Arc<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*&
        [_]Arc_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_]Arc_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false); // same as tests/rust/safe_abstraction/arc.rs:121
}
@*/

#[stable(feature = "catch_unwind", since = "1.9.0")]
impl<T: RefUnwindSafe + ?Sized, A: Allocator + UnwindSafe + RefUnwindSafe> UnwindSafe
    for Arc<T, A>
{
}

#[unstable(feature = "coerce_unsized", issue = "18598")]
impl<T: ?Sized + Unsize<U>, U: ?Sized, A: Allocator> CoerceUnsized<Arc<U, A>> for Arc<T, A> {}

#[unstable(feature = "dispatch_from_dyn", issue = "none")]
impl<T: ?Sized + Unsize<U>, U: ?Sized> DispatchFromDyn<Arc<U>> for Arc<T> {}

// SAFETY: `Arc::clone` doesn't access any `Cell`s which could contain the `Arc` being cloned.
#[unstable(feature = "cell_get_cloned", issue = "145329")]
unsafe impl<T: ?Sized> CloneFromCell for Arc<T> {}

impl<T: ?Sized> Arc<T> {
    unsafe fn from_inner(ptr: NonNull<ArcInner<T>>) -> Self
    //@ req true;
    //@ ens result.ptr == ptr && result.alloc == std::alloc::Global {};
    //@ on_unwind_ens false;
    {
        // SAFETY: Upheld by caller.
        unsafe { Self::from_inner_in(ptr, Global) }
    }

    unsafe fn from_ptr(ptr: *mut ArcInner<T>) -> Self
    //@ req ptr as usize != 0;
    //@ ens [_]std::ptr::NonNull_own(default_tid, result.ptr) &*& result.ptr == std::ptr::NonNull::new(ptr) && result.ptr.as_ptr() == ptr && result.alloc == std::alloc::Global {};
    //@ on_unwind_ens false;
    {
        // SAFETY: Upheld by caller.
        unsafe { Self::from_ptr_in(ptr, Global) }
    }
}

impl<T: ?Sized, A: Allocator> Arc<T, A> {
    #[inline]
    fn into_inner_with_allocator(this: Self) -> (NonNull<ArcInner<T>>, A)
    //@ req true;
    //@ ens result.0 == this.ptr && result.1 == this.alloc;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <Arc<T, A>>.own(_t, this);
        assert [_]exists::<*ArcInner<T>>(?ptr) &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        open exists::<bool>(?ex);
        if ex { leak [1/2]ghost_cell(ig, ModeExclusive) &*& ((<T>.full_borrow_content)(ot, &(*ptr).data))(); }
        else { leak ticket(dlft_pred, sg, ?f) &*& [f]dlft_pred(sg, some(_)); }
        let result = call();
        std::alloc::Allocator_to_own(result.1);
        close_NonNull_own_unsized(_t, result.0);
        close_tuple_2_own::<std::ptr::NonNull<ArcInner<T>>, A>(_t, result);
    }
    @*/
    {
        let me = mem::ManuallyDrop::new(this);
        //@ let alloc_ref = precreate_ref(&me.alloc);
        //@ init_ref_readonly(alloc_ref, 1/2);
        // SAFETY: Pointer is valid for reads.
        let r = (me.ptr, unsafe { ptr::read(&me.alloc) });
        //@ end_ref_readonly(alloc_ref);
        //@ close [1/2]Arc_alloc(&me, _);
        r
    }

    #[inline]
    unsafe fn from_inner_in(ptr: NonNull<ArcInner<T>>, alloc: A) -> Self
    //@ req true;
    //@ ens result.ptr == ptr && result.alloc == alloc;
    //@ on_unwind_ens false;
    {
        Self { ptr, phantom: PhantomData, alloc }
    }

    #[inline]
    unsafe fn from_ptr_in(ptr: *mut ArcInner<T>, alloc: A) -> Self
    //@ req ptr as usize != 0;
    //@ ens [_]std::ptr::NonNull_own(default_tid, result.ptr) &*& result.ptr == std::ptr::NonNull::new(ptr) && result.ptr.as_ptr() == ptr && result.alloc == alloc;
    //@ on_unwind_ens false;
    {
        // SAFETY: Upheld by caller.
        unsafe { Self::from_inner_in(NonNull_new_unchecked__VeriFast_wrapper(ptr), alloc) }
    }
}

unsafe fn NonNull_new_unchecked__VeriFast_wrapper<T: ?Sized>(ptr: *mut T) -> NonNull<T>
//@ req ptr as usize != 0;
//@ ens [_]std::ptr::NonNull_own(default_tid, result) &*& result == std::ptr::NonNull::new(ptr) && result.as_ptr() == ptr;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { NonNull::new_unchecked(ptr) }
}

fn NonNull_as_ptr__VeriFast_wrapper<T: ?Sized>(nn: NonNull<T>) -> *mut T
//@ req true;
//@ ens result == nn.as_ptr();
//@ on_unwind_ens false;
//@ safety_proof { leak <std::ptr::NonNull<T>>.own(_t, nn); call(); }
//@ assume_correct
{
    NonNull::as_ptr(nn)
}

unsafe fn NonNull_ArcInner_data_ref__VeriFast_wrapper<'a, 'b, T: ?Sized>(nn: &'b NonNull<ArcInner<T>>) -> &'a T
//@ req [?q](*nn) |-> ?v &*& pointer_within_limits(&(*v.as_ptr()).data) == true &*& [_](<T>.share)(?k, ?t, &(*v.as_ptr()).data) &*& [?qk]lifetime_token(k);
//@ ens [q](*nn) |-> v &*& [qk]lifetime_token(k) &*& result == &(*v.as_ptr()).data &*& [_](<T>.share)(k, t, result) &*& [_]ref_initialized(result);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { &nn.as_ref().data }
}

/*@
// std/lib.rsspec:612 declares `close_NonNull_own<T>(t, v)` without `: ?Sized`;
// NonNull_own holds unconditionally for every NonNull<T> regardless of whether T is Sized.
lem close_NonNull_own_unsized<T: ?Sized>(t: thread_id_t, v: std::ptr::NonNull<T>)
    req true;
    ens (std::ptr::NonNull_own::<T>())(t, v);
{
    assume(false);
}

// rust_belt/general.rsspec omits `: ?Sized` on close/open_full_borrow_content.
lem close_full_borrow_content_unsized<T: ?Sized>(t: thread_id_t, l: *T)
    req *l |-> ?v &*& (<T>.own)(t, v);
    ens (<T>.full_borrow_content)(t, l)();
{
    assume(false);
}

lem open_full_borrow_content_unsized<T: ?Sized>(t: thread_id_t, l: *T)
    req (<T>.full_borrow_content)(t, l)();
    ens *l |-> ?v &*& (<T>.own)(t, v);
{
    assume(false);
}

// rust_belt/general.rsspec omits `: ?Sized` on Send::send / Sync::sync / share_mono.
lem Send_send_unsized<T: ?Sized>(t0: thread_id_t, t1: thread_id_t, v: T)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*& (<T>.own)(t0, v);
    ens type_interp::<T>() &*& (<T>.own)(t1, v);
{
    assume(false);
}

lem Sync_sync_unsized<T: ?Sized>(k: lifetime_t, t0: thread_id_t, t1: thread_id_t, l: *T)
    req type_interp::<T>() &*& is_Sync(typeid(T)) == true &*& [_]((<T>.share)(k, t0, l));
    ens type_interp::<T>() &*& [_]((<T>.share)(k, t1, l));
{
    assume(false);
}

lem share_mono_unsized<T: ?Sized>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *T)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]((<T>.share)(k, t, l));
    ens type_interp::<T>() &*& [_]((<T>.share)(k1, t, l));
{
    assume(false);
}

lem close_ref_mut_own_unsized<'a, T: ?Sized>(t: thread_id_t, l: *T)
    req full_borrow('a, (<T>.full_borrow_content)(t, l));
    ens <&'a mut T>.own(t, l);
{
    assume(false);
}

// prelude.rsspec:40 provides close_tuple_0_own and close_tuple_4_own, omitting 2-tuples.
lem close_tuple_2_own<T1, T2>(t: thread_id_t, v: (T1, T2))
    req <T1>.own(t, v.0) &*& <T2>.own(t, v.1);
    ens <(T1, T2)>.own(t, v);
{
    assume(false);
}

fix arc_data_offset(align: usize) -> usize {
    if std::alloc::Layout::new::<ArcInner<()>>().size() % align == 0 {
        std::alloc::Layout::new::<ArcInner<()>>().size()
    } else {
        std::alloc::Layout::new::<ArcInner<()>>().size() + (align - std::alloc::Layout::new::<ArcInner<()>>().size() % align)
    }
}
@*/

unsafe fn Layout_padding_needed_for__VeriFast_wrapper<'a>(layout: &'a Layout, align: Alignment) -> usize
//@ req [?f](*layout |-> ?l) &*& std::alloc::is_valid_layout(l.size(), l.align()) == true &*& is_power_of_2(align.as_nonzero_usize().get()) == true;
/*@
ens [f](*layout |-> l) &*&
    result == if l.size() % align.as_nonzero_usize().get() == 0 {
        0
    } else {
        align.as_nonzero_usize().get() - l.size() % align.as_nonzero_usize().get()
    } &*&
    l.size() + result <= usize::MAX;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    layout.padding_needed_for(align)
}

unsafe fn Alignment_of_val_raw__VeriFast_wrapper<T: ?Sized>(ptr: *const T) -> Alignment
//@ req is_power_of_2(std::mem::align_of_val(ptr)) == true &*& std::mem::align_of_val(ptr) <= isize::MAX as usize;
//@ ens result == std::mem::Alignment::new(std::mem::align_of_val(ptr)) &*& result.as_nonzero_usize().get() == std::mem::align_of_val(ptr);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { Alignment::of_val_raw(ptr) }
}

unsafe fn ptr_byte_sub__VeriFast_wrapper<T: ?Sized>(ptr: *const T, count: usize) -> *const T
//@ req count <= isize::MAX as usize &*& count <= (ptr as usize) &*& ptr_within_limits(ptr as pointer) == true &*& ptr_within_limits(ptr_add(ptr as pointer, -count)) == true;
//@ ens result == ptr_add(ptr as pointer, -count) as *T &*& (result as usize) == (ptr as usize) - count;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr.byte_sub(count) }
}

unsafe fn ptr_byte_add__VeriFast_wrapper<T: ?Sized>(ptr: *mut T, count: usize) -> *mut T
//@ req count <= isize::MAX as usize &*& (ptr as usize) + count <= usize::MAX &*& ptr_within_limits(ptr as pointer) == true &*& ptr_within_limits(ptr_add(ptr as pointer, count)) == true;
//@ ens result == ptr_add(ptr as pointer, count) as *T &*& (result as usize) == (ptr as usize) + count;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr.byte_add(count) }
}

fn ptr_addr_eq__VeriFast_wrapper<T: ?Sized, U: ?Sized>(p: *const T, q: *const U) -> bool
//@ req true;
//@ ens result == ((p as usize) == (q as usize));
//@ on_unwind_ens false;
//@ assume_correct
{
    ptr::addr_eq(p, q)
}

/*@
fix arcinner_layout_for(layout: std::alloc::Layout) -> std::alloc::Layout;
fix arcinner_padded_layout(layout: std::alloc::Layout) -> std::alloc::Layout;

lem_auto(arcinner_padded_layout(layout).size()) arcinner_padded_layout_size(layout: std::alloc::Layout)
    req true;
    ens arcinner_padded_layout(layout).size() >= 2 * std::mem::size_of::<usize>();
{
    assume(false); // ArcInner starts with two AtomicUsize fields (`strong` and `weak`)
}

lem pad_to_align_unique(l: std::alloc::Layout, r: std::alloc::Layout)
    req r.align() == l.align() &*& if l.size() % l.align() == 0 { r.size() == l.size() } else { l.size() < r.size() };
    ens r == std::alloc::Layout::from_size_align(r.size(), r.align());
{
    std::alloc::Layout_inv(r);
}
@*/

unsafe fn Layout_pad_to_align_arcinner__VeriFast_wrapper<'a>(layout: &'a Layout) -> Layout
//@ req [?f](*layout |-> ?l) &*& exists::<std::alloc::Layout>(?vlayout) &*& l == arcinner_layout_for(vlayout);
//@ ens [f](*layout |-> l) &*& result == arcinner_padded_layout(vlayout);
//@ on_unwind_ens false;
//@ assume_correct
{
    layout.pad_to_align()
}

unsafe fn Layout_array_unwrap__VeriFast_wrapper<T>(n: usize) -> Layout
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == std::alloc::Layout::from_size_align(n * std::mem::size_of::<T>(), std::mem::align_of::<T>()) &*& std::alloc::is_valid_layout(result.size(), result.align()) == true;
//@ on_unwind_ens thread_token(t);
//@ assume_correct
{
    Layout::array::<T>(n).unwrap()
}

unsafe fn ptr_cast_sized_arcinner__VeriFast_wrapper<T>(mem: *mut u8) -> *mut ArcInner<mem::MaybeUninit<T>>
//@ req (mem as usize) != 0 && (mem as usize) != usize::MAX;
//@ ens result as *u8 == mem &*& (result as usize) != 0 && (result as usize) != usize::MAX &*& std::alloc::Layout::for_value(result) == arcinner_padded_layout(std::alloc::Layout::new::<T>());
//@ on_unwind_ens false;
//@ assume_correct
{
    mem.cast()
}

unsafe fn ptr_cast_slice_arcinner__VeriFast_wrapper<T>(mem: *mut u8, len: usize) -> *mut ArcInner<[T]>
//@ req (mem as usize) != 0 && (mem as usize) != usize::MAX;
//@ ens result as *u8 == mem &*& (result as usize) != 0 && (result as usize) != usize::MAX &*& std::alloc::Layout::for_value(result) == arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<T>(), std::mem::align_of::<T>()));
//@ on_unwind_ens false;
//@ assume_correct
{
    mem.cast::<T>().cast_slice(len) as *mut ArcInner<[T]>
}

unsafe fn ptr_write_atomic__VeriFast_wrapper(dst: *mut atomic::AtomicUsize, val: atomic::AtomicUsize)
//@ req *dst |-?-> _;
//@ ens *dst |-> val;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { dst.write(val) }
}

unsafe fn NonNull_slice_as_mut_ptr__VeriFast_wrapper(ptr: NonNull<[u8]>) -> *mut u8
//@ req true;
//@ ens result == ptr.as_ptr() as *u8 &*& (result as usize) != 0;
//@ on_unwind_ens false;
//@ assume_correct
{
    ptr.as_non_null_ptr().as_ptr()
}

unsafe fn Allocator_allocate__VeriFast_wrapper<A: Allocator>(
    alloc: A,
    layout: Layout,
) -> Result<NonNull<[u8]>, AllocError>
//@ req thread_token(?t) &*& std::alloc::Allocator::<A>(t, alloc, ?alloc_id);
/*@
ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, alloc_id) &*&
    match result {
        Result::Ok(ptr) =>
            std::alloc::alloc_block_in(alloc_id, ptr.as_ptr() as *u8, layout) &*&
            array_at_lft_(alloc_id.lft, ptr.as_ptr() as *u8, layout.size(), _) &*&
            layout.size() <= ptr.len() &*&
            std::alloc::is_valid_layout(ptr.len(), layout.align()) == true,
        Result::Err(e) => <std::alloc::AllocError>.own(t, e),
    };
@*/
//@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, alloc_id);
//@ assume_correct
{
    alloc.allocate(layout)
}

unsafe fn Allocator_allocate_zeroed__VeriFast_wrapper<A: Allocator>(
    alloc: A,
    layout: Layout,
) -> Result<NonNull<[u8]>, AllocError>
//@ req thread_token(?t) &*& std::alloc::Allocator::<A>(t, alloc, ?alloc_id);
/*@
ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, alloc_id) &*&
    match result {
        Result::Ok(ptr) =>
            std::alloc::alloc_block_in(alloc_id, ptr.as_ptr() as *u8, layout) &*&
            array_at_lft(alloc_id.lft, ptr.as_ptr() as *u8, layout.size(), ?bs) &*& forall(bs, (eq)(0)) == true &*&
            layout.size() <= ptr.len() &*&
            std::alloc::is_valid_layout(ptr.len(), layout.align()) == true,
        Result::Err(e) => <std::alloc::AllocError>.own(t, e),
    };
@*/
//@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, alloc_id);
//@ assume_correct
{
    alloc.allocate_zeroed(layout)
}

unsafe fn Arc_try_alloc_uninit_in__VeriFast_wrapper<T, A: Allocator>(
    alloc: A,
    zeroed: bool,
) -> Result<*mut ArcInner<mem::MaybeUninit<T>>, AllocError>
//@ req thread_token(?t) &*& std::alloc::Allocator::<A>(t, alloc, ?aid);
/*@
ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid) &*&
    match result {
        Result::Ok(inner) =>
            ArcInner_backing::<std::mem::MaybeUninit<T>>(aid, arcinner_padded_layout(std::alloc::Layout::new::<T>()), inner) &*&
            arc_atomic_cas::AtomicUsize(&(*inner).strong, 1) &*&
            arc_atomic_cas::AtomicUsize(&(*inner).weak, 1) &*&
            (*inner).data |-?-> _ &*&
            pointer_within_limits(&(*inner).strong) == true &*&
            pointer_within_limits(&(*inner).weak) == true &*&
            pointer_within_limits(&(*inner).data) == true &*&
            ptr_within_limits(inner as pointer) == true &*&
            ptr_within_limits(&(*inner).data as pointer) == true &*&
            (inner as usize) != 0 &*& (inner as usize) != usize::MAX &*&
            arcinner_padded_layout(std::alloc::Layout::new::<T>()) == std::alloc::Layout::for_value(inner),
        Result::Err(e) => <std::alloc::AllocError>.own(t, e),
    };
@*/
//@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid);
{
    let layout = arcinner_layout_for_value_layout(Layout::new::<T>());
    let ptr = if zeroed {
        match unsafe { Allocator_allocate_zeroed__VeriFast_wrapper(alloc, layout) } {
            Ok(p) => {
                //@ array_at_lft_to_array_at_lft_::<u8>(p.as_ptr() as *u8);
                p
            }
            Err(e) => return Err(e),
        }
    } else {
        match unsafe { Allocator_allocate__VeriFast_wrapper(alloc, layout) } {
            Ok(p) => p,
            Err(e) => return Err(e),
        }
    };
    let mem_ptr = unsafe { NonNull_slice_as_mut_ptr__VeriFast_wrapper(ptr) };
    let inner = unsafe { ptr_cast_sized_arcinner__VeriFast_wrapper::<T>(mem_ptr) };
    //@ ArcInner_split_from_array_at_lft::<std::mem::MaybeUninit<T>>(aid, layout, inner);
    unsafe {
        ptr_write_atomic__VeriFast_wrapper(&raw mut (*inner).strong, atomic::AtomicUsize::new(1));
        ptr_write_atomic__VeriFast_wrapper(&raw mut (*inner).weak, atomic::AtomicUsize::new(1));
    }
    //@ close arc_atomic_cas::AtomicUsize(&(*inner).strong, 1);
    //@ close arc_atomic_cas::AtomicUsize(&(*inner).weak, 1);
    Ok(inner)
}

unsafe fn Arc_alloc_uninit_in__VeriFast_wrapper<T, A: Allocator>(
    alloc: A,
    zeroed: bool,
) -> *mut ArcInner<mem::MaybeUninit<T>>
//@ req thread_token(?t) &*& std::alloc::Allocator::<A>(t, alloc, ?aid);
/*@
ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid) &*&
    ArcInner_backing::<std::mem::MaybeUninit<T>>(aid, arcinner_padded_layout(std::alloc::Layout::new::<T>()), result) &*&
    arc_atomic_cas::AtomicUsize(&(*result).strong, 1) &*&
    arc_atomic_cas::AtomicUsize(&(*result).weak, 1) &*&
    (*result).data |-?-> _ &*&
    pointer_within_limits(&(*result).strong) == true &*&
    pointer_within_limits(&(*result).weak) == true &*&
    pointer_within_limits(&(*result).data) == true &*&
    ptr_within_limits(result as pointer) == true &*&
    ptr_within_limits(&(*result).data as pointer) == true &*&
    (result as usize) != 0 &*& (result as usize) != usize::MAX &*&
    arcinner_padded_layout(std::alloc::Layout::new::<T>()) == std::alloc::Layout::for_value(result);
@*/
//@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid);
{
    let layout = arcinner_layout_for_value_layout(Layout::new::<T>());
    let ptr = if zeroed {
        match unsafe { Allocator_allocate_zeroed__VeriFast_wrapper(alloc, layout) } {
            Ok(p) => {
                //@ array_at_lft_to_array_at_lft_::<u8>(p.as_ptr() as *u8);
                p
            }
            Err(_) => handle_alloc_error(layout),
        }
    } else {
        match unsafe { Allocator_allocate__VeriFast_wrapper(alloc, layout) } {
            Ok(p) => p,
            Err(_) => handle_alloc_error(layout),
        }
    };
    let mem_ptr = unsafe { NonNull_slice_as_mut_ptr__VeriFast_wrapper(ptr) };
    let inner = unsafe { ptr_cast_sized_arcinner__VeriFast_wrapper::<T>(mem_ptr) };
    //@ ArcInner_split_from_array_at_lft::<std::mem::MaybeUninit<T>>(aid, layout, inner);
    unsafe {
        ptr_write_atomic__VeriFast_wrapper(&raw mut (*inner).strong, atomic::AtomicUsize::new(1));
        ptr_write_atomic__VeriFast_wrapper(&raw mut (*inner).weak, atomic::AtomicUsize::new(1));
    }
    //@ close arc_atomic_cas::AtomicUsize(&(*inner).strong, 1);
    //@ close arc_atomic_cas::AtomicUsize(&(*inner).weak, 1);
    inner
}

unsafe fn Arc_alloc_slice_in__VeriFast_wrapper<T, A: Allocator>(
    len: usize,
    alloc: A,
    zeroed: bool,
) -> *mut ArcInner<[T]>
//@ req thread_token(?t) &*& std::alloc::Allocator::<A>(t, alloc, ?aid);
/*@
ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid) &*&
    ArcInner_backing::<[T]>(aid, arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<T>(), std::mem::align_of::<T>())), result) &*&
    arc_atomic_cas::AtomicUsize(&(*result).strong, 1) &*&
    arc_atomic_cas::AtomicUsize(&(*result).weak, 1) &*&
    (*result).data |-?-> _ &*&
    pointer_within_limits(&(*result).strong) == true &*&
    pointer_within_limits(&(*result).weak) == true &*&
    pointer_within_limits(&(*result).data) == true &*&
    ptr_within_limits(result as pointer) == true &*&
    ptr_within_limits(&(*result).data as pointer) == true &*&
    (result as usize) != 0 &*& (result as usize) != usize::MAX &*&
    arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<T>(), std::mem::align_of::<T>())) == std::alloc::Layout::for_value(result);
@*/
//@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid);
{
    let val_layout = unsafe { Layout_array_unwrap__VeriFast_wrapper::<T>(len) };
    let layout = arcinner_layout_for_value_layout(val_layout);
    let ptr = if zeroed {
        match unsafe { Allocator_allocate_zeroed__VeriFast_wrapper(alloc, layout) } {
            Ok(p) => {
                //@ array_at_lft_to_array_at_lft_::<u8>(p.as_ptr() as *u8);
                p
            }
            Err(_) => handle_alloc_error(layout),
        }
    } else {
        match unsafe { Allocator_allocate__VeriFast_wrapper(alloc, layout) } {
            Ok(p) => p,
            Err(_) => handle_alloc_error(layout),
        }
    };
    let mem_ptr = unsafe { NonNull_slice_as_mut_ptr__VeriFast_wrapper(ptr) };
    let inner = unsafe { ptr_cast_slice_arcinner__VeriFast_wrapper::<T>(mem_ptr, len) };
    //@ ArcInner_split_from_array_at_lft::<[T]>(aid, layout, inner);
    unsafe {
        ptr_write_atomic__VeriFast_wrapper(&raw mut (*inner).strong, atomic::AtomicUsize::new(1));
        ptr_write_atomic__VeriFast_wrapper(&raw mut (*inner).weak, atomic::AtomicUsize::new(1));
    }
    //@ close arc_atomic_cas::AtomicUsize(&(*inner).strong, 1);
    //@ close arc_atomic_cas::AtomicUsize(&(*inner).weak, 1);
    inner
}

/*@
// Unforgeable witness that `ptr` carries valid metadata for an existing value of type `T`
// whose layout is `lay == Layout::for_value(ptr)`. Only produced from a live `&T` or `Box<T, A>`.
pred ValidValueMetadata<T>(ptr: *T, lay: std::alloc::Layout);
@*/

unsafe fn Layout_for_value_ref__VeriFast_wrapper<'a, T: ?Sized>(val: &'a T) -> Layout
//@ req [_](<T>.share)(?k, ?t, val) &*& [?qa]lifetime_token(k);
//@ ens [qa]lifetime_token(k) &*& result == std::alloc::Layout::for_value(val) &*& [_]ValidValueMetadata::<T>(val, result);
//@ on_unwind_ens false;
//@ assume_correct
{
    Layout::for_value(val)
}

unsafe fn Layout_for_value_ptr__VeriFast_wrapper<T: ?Sized>(ptr: *const T) -> Layout
//@ req [_]ValidValueMetadata::<T>(ptr, ?vlay);
//@ ens result == vlay &*& result == std::alloc::Layout::for_value(ptr);
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { Layout::for_value_raw(ptr) }
}

unsafe fn NonNull_new_unwrap__VeriFast_wrapper<T: ?Sized>(ptr: *mut T) -> NonNull<T>
//@ req (ptr as usize) != 0;
//@ ens [_]std::ptr::NonNull_own(default_tid, result) &*& result == std::ptr::NonNull::new(ptr) && result.as_ptr() == ptr;
//@ on_unwind_ens false;
//@ assume_correct
{
    NonNull::new(ptr).unwrap()
}

unsafe fn ptr_with_metadata_of_arcinner__VeriFast_wrapper<T: ?Sized>(
    mem: *mut u8,
    meta: *const ArcInner<T>,
) -> *mut ArcInner<T>
/*@
req (mem as usize) != 0 && (mem as usize) != usize::MAX &*&
    [_]ValidValueMetadata::<T>(?for_val, ?vlay) &*&
    meta == for_val as *ArcInner<T> &*&
    std::alloc::alloc_block_in(?aid, mem, arcinner_padded_layout(vlay)) &*&
    array_at_lft_(aid.lft, mem, arcinner_padded_layout(vlay).size(), ?bs);
@*/
/*@
ens std::alloc::alloc_block_in(aid, mem, arcinner_padded_layout(vlay)) &*&
    array_at_lft_(aid.lft, mem, arcinner_padded_layout(vlay).size(), bs) &*&
    result as *u8 == mem &*&
    (result as usize) != 0 && (result as usize) != usize::MAX &*&
    std::alloc::Layout::for_value(result) == arcinner_padded_layout(vlay) &*&
    arc_data_offset(vlay.align()) <= isize::MAX as usize &*&
    (result as usize) + arc_data_offset(vlay.align()) <= usize::MAX &*&
    ptr_within_limits(result as pointer) == true &*&
    ptr_within_limits(ptr_add(result as pointer, arc_data_offset(vlay.align()))) == true;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    mem.with_metadata_of(meta)
}

unsafe fn Arc_alloc_for_val_in__VeriFast_wrapper<T: ?Sized, A: Allocator>(
    for_value: *const T,
    val_layout: Layout,
    alloc: A,
) -> *mut ArcInner<T>
//@ req thread_token(?t) &*& std::alloc::Allocator::<A>(t, alloc, ?aid) &*& [_]ValidValueMetadata::<T>(for_value, val_layout);
/*@
ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid) &*&
    ArcInner_backing::<T>(aid, arcinner_padded_layout(val_layout), result) &*&
    arc_atomic_cas::AtomicUsize(&(*result).strong, 1) &*&
    arc_atomic_cas::AtomicUsize(&(*result).weak, 1) &*&
    (*result).data |-?-> _ &*&
    pointer_within_limits(&(*result).strong) == true &*&
    pointer_within_limits(&(*result).weak) == true &*&
    pointer_within_limits(&(*result).data) == true &*&
    ptr_within_limits(result as pointer) == true &*&
    ptr_within_limits(&(*result).data as pointer) == true &*&
    (result as usize) != 0 &*& (result as usize) != usize::MAX &*&
    arcinner_padded_layout(val_layout) == std::alloc::Layout::for_value(result) &*&
    arc_data_offset(val_layout.align()) <= isize::MAX as usize &*&
    (result as usize) + arc_data_offset(val_layout.align()) <= usize::MAX &*&
    ptr_within_limits(ptr_add(result as pointer, arc_data_offset(val_layout.align()))) == true;
@*/
//@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid);
{
    let layout = arcinner_layout_for_value_layout(val_layout);
    let ptr = match unsafe { Allocator_allocate__VeriFast_wrapper(alloc, layout) } {
        Ok(p) => p,
        Err(_) => handle_alloc_error(layout),
    };
    let mem_ptr = unsafe { NonNull_slice_as_mut_ptr__VeriFast_wrapper(ptr) };
    let inner = unsafe { ptr_with_metadata_of_arcinner__VeriFast_wrapper::<T>(mem_ptr, for_value as *const ArcInner<T>) };
    //@ ArcInner_split_from_array_at_lft::<T>(aid, layout, inner);
    unsafe {
        ptr_write_atomic__VeriFast_wrapper(&raw mut (*inner).strong, atomic::AtomicUsize::new(1));
        ptr_write_atomic__VeriFast_wrapper(&raw mut (*inner).weak, atomic::AtomicUsize::new(1));
    }
    //@ close arc_atomic_cas::AtomicUsize(&(*inner).strong, 1);
    //@ close arc_atomic_cas::AtomicUsize(&(*inner).weak, 1);
    inner
}

unsafe fn Arc_try_alloc_for_val_in__VeriFast_wrapper<T: ?Sized, A: Allocator>(
    for_value: *const T,
    val_layout: Layout,
    alloc: A,
) -> Result<*mut ArcInner<T>, AllocError>
//@ req thread_token(?t) &*& std::alloc::Allocator::<A>(t, alloc, ?aid) &*& [_]ValidValueMetadata::<T>(for_value, val_layout);
/*@
ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid) &*&
    match result {
        Result::Ok(inner) =>
            ArcInner_backing::<T>(aid, arcinner_padded_layout(val_layout), inner) &*&
            arc_atomic_cas::AtomicUsize(&(*inner).strong, 1) &*&
            arc_atomic_cas::AtomicUsize(&(*inner).weak, 1) &*&
            (*inner).data |-?-> _ &*&
            pointer_within_limits(&(*inner).strong) == true &*&
            pointer_within_limits(&(*inner).weak) == true &*&
            pointer_within_limits(&(*inner).data) == true &*&
            ptr_within_limits(inner as pointer) == true &*&
            ptr_within_limits(&(*inner).data as pointer) == true &*&
            (inner as usize) != 0 &*& (inner as usize) != usize::MAX &*&
            arcinner_padded_layout(val_layout) == std::alloc::Layout::for_value(inner) &*&
            arc_data_offset(val_layout.align()) <= isize::MAX as usize &*&
            (inner as usize) + arc_data_offset(val_layout.align()) <= usize::MAX &*&
            ptr_within_limits(ptr_add(inner as pointer, arc_data_offset(val_layout.align()))) == true,
        Result::Err(e) => <std::alloc::AllocError>.own(t, e),
    };
@*/
//@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid);
{
    let layout = arcinner_layout_for_value_layout(val_layout);
    let ptr = match unsafe { Allocator_allocate__VeriFast_wrapper(alloc, layout) } {
        Ok(p) => p,
        Err(e) => return Err(e),
    };
    let mem_ptr = unsafe { NonNull_slice_as_mut_ptr__VeriFast_wrapper(ptr) };
    let inner = unsafe { ptr_with_metadata_of_arcinner__VeriFast_wrapper::<T>(mem_ptr, for_value as *const ArcInner<T>) };
    //@ ArcInner_split_from_array_at_lft::<T>(aid, layout, inner);
    unsafe {
        ptr_write_atomic__VeriFast_wrapper(&raw mut (*inner).strong, atomic::AtomicUsize::new(1));
        ptr_write_atomic__VeriFast_wrapper(&raw mut (*inner).weak, atomic::AtomicUsize::new(1));
    }
    //@ close arc_atomic_cas::AtomicUsize(&(*inner).strong, 1);
    //@ close arc_atomic_cas::AtomicUsize(&(*inner).weak, 1);
    Ok(inner)
}

/*@
pred Vec_shell<T>(aid: std::alloc::alloc_id_t, ptr: *T, cap: usize);
pred Box_shell<T>(aid: std::alloc::alloc_id_t, ptr: *T);
@*/

unsafe fn Vec_into_raw_parts_with_allocator__VeriFast_wrapper<T, A: Allocator>(
    v: Vec<T, A>,
) -> (*mut T, usize, usize, A)
//@ req thread_token(?t) &*& <std::vec::Vec<T, A>>.own(t, v);
/*@
ens thread_token(t) &*&
    std::alloc::Allocator(t, result.3, ?aid) &*&
    Vec_shell::<T>(aid, result.0, result.2) &*&
    result.0[..result.1] |-> ?elems &*&
    foreach(elems, own::<T>(t));
@*/
//@ on_unwind_ens thread_token(t);
//@ assume_correct
{
    v.into_raw_parts_with_allocator()
}

unsafe fn ptr_copy_elems_to_arcinner_slice__VeriFast_wrapper<T>(
    src: *const T,
    dst: *mut T,
    len: usize,
)
//@ req exists::<thread_id_t>(?t) &*& exists::<*[T]>(?dst_slice) &*& dst_slice as *T == dst &*& src[..len] |-> ?elems &*& foreach(elems, own::<T>(t)) &*& *dst_slice |-?-> _;
//@ ens src[..len] |-?-> _ &*& (<[T]>.full_borrow_content)(t, dst_slice)();
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::copy_nonoverlapping(src, dst, len) }
}

unsafe fn Vec_drop_empty_in__VeriFast_wrapper<T, A: Allocator>(
    ptr: *mut T,
    cap: usize,
    alloc: A,
)
//@ req thread_token(?t) &*& std::alloc::Allocator::<A>(t, alloc, ?aid) &*& Vec_shell::<T>(aid, ptr, cap) &*& ptr[.._] |-?-> _;
//@ ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid);
//@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<A>(t, alloc, aid);
//@ assume_correct
{
    let _ = unsafe { Vec::from_raw_parts_in(ptr, 0, cap, alloc) };
}

/*@
// Unforgeable witness that `T: TrivialClone`. Only produced by the Rust-type-checked
// `TrivialClone_slice_identity__VeriFast_wrapper<T: TrivialClone>`.
pred TrivialClone_witness<T>();
@*/

unsafe fn TrivialClone_slice_identity__VeriFast_wrapper<'a, T: TrivialClone>(v: &'a [T]) -> &'a [T]
//@ req true;
//@ ens result == v &*& TrivialClone_witness::<T>();
//@ on_unwind_ens false;
//@ assume_correct
{
    v
}

unsafe fn ptr_copy_shared_slice_to_arcinner__VeriFast_wrapper<T>(
    src: *const T,
    dst: *mut T,
    len: usize,
)
//@ req TrivialClone_witness::<T>() &*& exists::<*[T]>(?src_slice) &*& src == src_slice as *T &*& [_](<[T]>.share)(?k, ?t, src_slice) &*& [?qa]lifetime_token(k) &*& exists::<*[T]>(?dst_slice) &*& dst_slice as *T == dst &*& len == src_slice.len() &*& *dst_slice |-?-> _;
//@ ens [qa]lifetime_token(k) &*& (<[T]>.full_borrow_content)(t, dst_slice)();
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::copy_nonoverlapping(src, dst, len) }
}

/*@
pred Box_unpacked<T>(t: thread_id_t, bptr: *T, aid: std::alloc::alloc_id_t);
@*/

unsafe fn Box_size_of_val__VeriFast_wrapper<'a, T: ?Sized, A: Allocator>(
    src: &'a Box<T, A>,
) -> usize
//@ req thread_token(?t) &*& *src |-> ?b &*& <std::boxed::Box<T, A>>.own(t, b);
//@ ens thread_token(t) &*& *src |-> b &*& Box_unpacked::<T>(t, ?bptr, ?aid) &*& [_]ValidValueMetadata::<T>(bptr, std::alloc::Layout::for_value(bptr)) &*& result == std::mem::size_of_val(bptr);
//@ on_unwind_ens thread_token(t);
//@ assume_correct
{
    size_of_val(&**src)
}

unsafe fn Box_deref_const__VeriFast_wrapper<'a, T: ?Sized, A: Allocator>(
    src: &'a Box<T, A>,
) -> &'a T
//@ req *src |-> ?b &*& Box_unpacked::<T>(?t, ?bptr, ?aid);
//@ ens *src |-> b &*& Box_unpacked::<T>(t, bptr, aid) &*& result == bptr;
//@ on_unwind_ens false;
//@ assume_correct
{
    &**src
}

unsafe fn Box_allocator_ref__VeriFast_wrapper<'a, T: ?Sized, A: Allocator>(
    src: &'a Box<T, A>,
) -> &'a A
//@ req *src |-> ?b &*& Box_unpacked::<T>(?t, ?bptr, ?aid);
//@ ens *src |-> b &*& Box_shell::<T>(aid, bptr) &*& ((<T>.full_borrow_content)(t, bptr))() &*& std::alloc::Allocator::<&'a A>(t, result, aid);
//@ on_unwind_ens false;
//@ assume_correct
{
    Box::allocator(src)
}

unsafe fn Box_data_ptr_u8__VeriFast_wrapper<'a, T: ?Sized, A: Allocator>(
    src: &'a Box<T, A>,
) -> *const u8
//@ req *src |-> ?b &*& Box_shell::<T>(?aid, ?bptr);
//@ ens *src |-> b &*& Box_shell::<T>(aid, bptr) &*& result == bptr as *u8;
//@ on_unwind_ens false;
//@ assume_correct
{
    (&raw const **src) as *const u8
}

unsafe fn ptr_copy_unsized_data__VeriFast_wrapper<T: ?Sized>(
    src: *const u8,
    dst: *mut u8,
    size: usize,
)
//@ req exists::<thread_id_t>(?t) &*& exists::<*T>(?src_t) &*& exists::<*T>(?dst_t) &*& src == src_t as *u8 &*& dst == dst_t as *u8 &*& size == std::mem::size_of_val(src_t) &*& ((<T>.full_borrow_content)(t, src_t))() &*& *dst_t |-?-> _;
//@ ens *src_t |-?-> _ &*& ((<T>.full_borrow_content)(t, dst_t))();
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { ptr::copy_nonoverlapping(src, dst, size) }
}

unsafe fn Box_free_moved_unsized__VeriFast_wrapper<T: ?Sized, A: Allocator>(
    src: Box<T, A>,
) -> A
//@ req thread_token(?t) &*& Box_shell::<T>(?aid, ?bptr) &*& *bptr |-?-> _;
//@ ens thread_token(t) &*& std::alloc::Allocator(t, result, aid);
//@ on_unwind_ens thread_token(t);
//@ assume_correct
{
    let (bptr, alloc) = Box::into_raw_with_allocator(src);
    let src = unsafe { Box::from_raw_in(bptr as *mut mem::ManuallyDrop<T>, &alloc) };
    drop(src);
    alloc
}

unsafe fn Layout_extend__VeriFast_wrapper<'a>(layout: &'a Layout, next: Layout) -> Result<(Layout, usize), core::alloc::LayoutError>
//@ req [?f](*layout |-> ?l);
/*@
ens [f](*layout |-> l) &*&
    match result {
        Result::Ok(p) => if l == std::alloc::Layout::new::<ArcInner<()>>() { p.0 == arcinner_layout_for(next) } else { true },
        Result::Err(e) => true
    };
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    layout.extend(next)
}

const unsafe fn NonNull_without_provenance_MAX__VeriFast_wrapper<T>() -> NonNull<T>
//@ req true;
//@ ens result.as_ptr() as usize == usize::MAX;
//@ on_unwind_ens false;
//@ assume_correct
{
    NonNull::without_provenance(NonZeroUsize::MAX)
}

unsafe fn Allocator_deallocate_owned__VeriFast_wrapper<A: Allocator>(
    alloc: A,
    ptr: NonNull<u8>,
    layout: Layout,
)
//@ req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*& std::alloc::alloc_block_in(alloc_id, ptr.as_ptr(), layout) &*& array_at_lft_(alloc_id.lft, ptr.as_ptr(), layout.size(), _);
//@ ens thread_token(t);
//@ on_unwind_ens thread_token(t);
//@ assume_correct
{
    alloc.deallocate(ptr, layout)
}

unsafe fn Box_into_non_null__VeriFast_wrapper<T>(b: Box<T>) -> NonNull<T>
//@ req std::boxed::Box::<T>(b, ?value);
/*@
ens points_to_at_lft(std::alloc::Global_alloc_id.lft, result.as_ptr(), value) &*&
    std::alloc::alloc_block_in(std::alloc::Global_alloc_id, result.as_ptr() as *u8, std::alloc::Layout::new::<T>()) &*&
    result.as_ptr() as usize != 0;
@*/
//@ on_unwind_ens false;
//@ assume_correct
{
    Box::into_non_null(b)
}

unsafe fn Box_try_new__VeriFast_wrapper<T>(x: ArcInner<T>) -> Result<Box<ArcInner<T>>, AllocError>
//@ req thread_token(?t) &*& <T>.own(t, x.data);
/*@
ens thread_token(t) &*&
    match result {
        Result::Ok(b) => std::boxed::Box::<ArcInner<T>>(b, x) &*& <T>.own(t, x.data),
        Result::Err(e) => <std::alloc::AllocError>.own(t, e),
    };
@*/
//@ on_unwind_ens thread_token(t);
//@ assume_correct
{
    Box::try_new(x)
}

unsafe fn Box_try_new_in__VeriFast_wrapper<T, A: Allocator>(x: ArcInner<T>, alloc: A) -> Result<Box<ArcInner<T>, A>, AllocError>
//@ req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?alloc_id) &*& <T>.own(t, x.data);
/*@
ens thread_token(t) &*&
    match result {
        Result::Ok(b) => std::boxed::Box_in::<ArcInner<T>, A>(t, b, alloc_id, x) &*& <T>.own(t, x.data),
        Result::Err(e) => <std::alloc::AllocError>.own(t, e),
    };
@*/
//@ on_unwind_ens thread_token(t);
//@ assume_correct
{
    Box::try_new_in(x, alloc)
}

unsafe fn Box_new_uninit__VeriFast_wrapper<T>() -> Box<mem::MaybeUninit<T>>
//@ req thread_token(?t);
//@ ens thread_token(t) &*& std::boxed::Box::<std::mem::MaybeUninit<T>>(result, _);
//@ on_unwind_ens thread_token(t);
//@ assume_correct
{
    Box::new_uninit()
}

unsafe fn Box_write__VeriFast_wrapper<T>(boxed: Box<mem::MaybeUninit<T>>, value: T) -> Box<T>
//@ req std::boxed::Box::<std::mem::MaybeUninit<T>>(boxed, _);
//@ ens std::boxed::Box::<T>(result, value);
//@ on_unwind_ens false;
//@ assume_correct
{
    Box::write(boxed, value)
}

fn Default_default__VeriFast_wrapper<T: Default>() -> T
//@ req thread_token(?t);
//@ ens thread_token(t) &*& <T>.own(t, result);
//@ on_unwind_ens thread_token(t);
//@ assume_correct
{
    T::default()
}

unsafe fn NonNull_as_ref_ArcInner__VeriFast_wrapper<'a, 'b, T: ?Sized>(nn: &'b NonNull<ArcInner<T>>) -> &'a ArcInner<T>
//@ req [?q](*nn) |-> ?v &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, v.as_ptr());
//@ ens [q](*nn) |-> v &*& result == v.as_ptr();
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { nn.as_ref() }
}

unsafe fn Layout_for_value_raw__VeriFast_wrapper<T: ?Sized>(ptr: *const T) -> Layout
//@ req std::alloc::alloc_block_in(?aid, ptr as *u8, ?lay) &*& lay == std::alloc::Layout::for_value(ptr);
//@ ens std::alloc::alloc_block_in(aid, ptr as *u8, lay) &*& result == lay;
//@ on_unwind_ens false;
//@ assume_correct
{
    unsafe { Layout::for_value_raw(ptr) }
}

unsafe fn ManuallyDrop_clone_Arc__VeriFast_wrapper<'a, T: ?Sized, A: AllocatorClone>(arc: &'a ManuallyDrop<Arc<T, A>>) -> ManuallyDrop<Arc<T, A>>
//@ req thread_token(?t) &*& exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]Arc_share::<T, A>(?k, t, arc as *Arc<T, A>) &*& [?qa]lifetime_token(k) &*& [_]frac_borrow(k, Arc_ptr_bc(arc as *Arc<T, A>, nnp)) &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, nnp.as_ptr()) &*& (ot == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true));
//@ ens thread_token(t) &*& [qa]lifetime_token(k) &*& ticket(dlft_pred, sg, ?frac) &*& [frac]dlft_pred(sg, some(?dk)) &*& [_](<T>.share)(dk, ot, &(*nnp.as_ptr()).data);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(k);
//@ assume_correct
{
    arc.clone()
}

unsafe fn Allocator_clone_from_share__VeriFast_wrapper<'a, A: AllocatorClone>(alloc: &'a A) -> A
//@ req thread_token(?t) &*& [_]std::alloc::Allocator_share(?k, t, alloc, ?alloc_id) &*& [?qa]lifetime_token(k);
//@ ens thread_token(t) &*& [qa]lifetime_token(k) &*& std::alloc::Allocator(t, result, alloc_id);
//@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token(k);
//@ assume_correct
{
    alloc.clone()
}

/*@
fix load_any(r: usize) -> bool { true }
fix load_ge_one(r: usize) -> bool { r >= 1 }
@*/

/*@
// Helper lemma: builds polymorphic `ArcInner_backing` + `Arc_inv` + `ArcInner_meta`
// and produces `Arc_own<T, A>` from a freshly allocated `Box<ArcInner<T>, A>` (`strong == 1, weak == 1`).
lem init_Arc_from_box_in<T, A>(
    t: thread_id_t,
    nnp: std::ptr::NonNull<ArcInner<T>>,
    alloc: A,
    alloc_id: std::alloc::alloc_id_t
)
    req points_to_at_lft(alloc_id.lft, nnp.as_ptr(), ?inner) &*&
        inner.strong.inner() == 1 &*& inner.weak.inner() == 1 &*&
        <T>.own(t, inner.data) &*&
        std::alloc::alloc_block_in(alloc_id, nnp.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<T>>()) &*&
        std::alloc::Allocator(t, alloc, alloc_id) &*&
        nnp.as_ptr() as usize != 0;
    ens Arc_own::<T, A>(t, Arc::<T, A> { ptr: nnp, alloc: alloc });
{
    assume(alloc_id.lft == 'static); // same as linked_list.rs:2212 (Global/System allocators are 'static)
    produce_lifetime_token_static();
    assert [?qstatic]lifetime_token('static);
    let ptr = nnp.as_ptr();
    open_points_to_at_lft(ptr, qstatic);
    points_to_limits(ptr);
    open_points_to(ptr);
    points_to_limits(&(*ptr).strong);
    points_to_limits(&(*ptr).weak);
    points_to_limits(&(*ptr).data);
    close arc_atomic_cas::AtomicUsize(&(*ptr).strong, 1);
    close arc_atomic_cas::AtomicUsize(&(*ptr).weak, 1);
    close_full_borrow_content::<T>(t, &(*ptr).data);
    let layout = std::alloc::Layout::new::<ArcInner<T>>();
    ArcInner_sized_to_padding_at_lft::<T>(alloc_id.lft, ptr, qstatic);
    close ArcInner_backing::<T>(alloc_id, layout, ptr);
    let inv_gid = create_ghost_cell(ModeExclusive);
    let sgid = create_ghost_cell(none);
    close dlft_pred(sgid, none);
    start_counting(dlft_pred, sgid);
    let wgid = create_ghost_cell(false);
    close weak_pred(wgid, false);
    start_counting(weak_pred, wgid);
    let lock_gid = create_ghost_cell::<weak_lock_state>(LockFree);
    let imp_gid = create_ghost_cell(0);
    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr)();
    create_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr));
    leak atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr));
    std::ptr::NonNull_Sized_as_ptr(nnp);
    std::alloc::Layout_inv(layout);
    close ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr);
    leak ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr);
    leak exists(ptr);
    std::ptr::close_NonNull_own::<ArcInner<T>>()(default_tid, nnp);
    leak std::ptr::NonNull_own::<ArcInner<T>>()(default_tid, nnp);
    close exists(true);
    close Arc_own::<T, A>(t, Arc::<T, A> { ptr: nnp, alloc: alloc });
}

lem init_Arc_from_raw_parts_in<T: ?Sized, A>(
    t: thread_id_t,
    nnp: std::ptr::NonNull<ArcInner<T>>,
    alloc: A,
    alloc_id: std::alloc::alloc_id_t,
    layout: std::alloc::Layout
)
    req [_]std::ptr::NonNull_own(default_tid, nnp) &*&
        ArcInner_backing::<T>(alloc_id, layout, nnp.as_ptr()) &*&
        arc_atomic_cas::AtomicUsize(&(*nnp.as_ptr()).strong, 1) &*&
        arc_atomic_cas::AtomicUsize(&(*nnp.as_ptr()).weak, 1) &*&
        ((<T>.full_borrow_content)(t, &(*nnp.as_ptr()).data))() &*&
        std::alloc::Allocator(t, alloc, alloc_id) &*&
        pointer_within_limits(&(*nnp.as_ptr()).strong) == true &*&
        pointer_within_limits(&(*nnp.as_ptr()).weak) == true &*&
        pointer_within_limits(&(*nnp.as_ptr()).data) == true &*&
        ptr_within_limits(nnp.as_ptr() as pointer) == true &*&
        ptr_within_limits(&(*nnp.as_ptr()).data as pointer) == true &*&
        (nnp.as_ptr() as usize) != 0 &*& (nnp.as_ptr() as usize) != usize::MAX &*&
        layout == std::alloc::Layout::for_value(nnp.as_ptr());
    ens Arc_own::<T, A>(t, Arc::<T, A> { ptr: nnp, alloc: alloc });
{
    let ptr = nnp.as_ptr();
    let inv_gid = create_ghost_cell(ModeExclusive);
    let sgid = create_ghost_cell(none);
    close dlft_pred(sgid, none);
    start_counting(dlft_pred, sgid);
    let wgid = create_ghost_cell(false);
    close weak_pred(wgid, false);
    start_counting(weak_pred, wgid);
    let lock_gid = create_ghost_cell::<weak_lock_state>(LockFree);
    let imp_gid = create_ghost_cell(0);
    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr)();
    create_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr));
    leak atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr));
    close ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr);
    leak ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr);
    close exists(ptr);
    leak exists(ptr);
    close exists(true);
    close Arc_own::<T, A>(t, Arc::<T, A> { ptr: nnp, alloc: alloc });
}

lem init_UniqueArc_from_box_in<T, A>(
    t: thread_id_t,
    nnp: std::ptr::NonNull<ArcInner<T>>,
    alloc: A,
    alloc_id: std::alloc::alloc_id_t
)
    req points_to_at_lft(alloc_id.lft, nnp.as_ptr(), ?inner) &*&
        inner.strong.inner() == 0 &*& inner.weak.inner() == 1 &*&
        <T>.own(t, inner.data) &*&
        std::alloc::alloc_block_in(alloc_id, nnp.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<T>>()) &*&
        std::alloc::Allocator(t, alloc, alloc_id) &*&
        nnp.as_ptr() as usize != 0;
    ens UniqueArc_own::<T, A>(t, UniqueArc::<T, A> { ptr: nnp, alloc: alloc });
{
    assume(alloc_id.lft == 'static); // same as linked_list.rs:2212 (Global/System allocators are 'static)
    produce_lifetime_token_static();
    assert [?qstatic]lifetime_token('static);
    let ptr = nnp.as_ptr();
    open_points_to_at_lft(ptr, qstatic);
    points_to_limits(ptr);
    open_points_to(ptr);
    points_to_limits(&(*ptr).strong);
    points_to_limits(&(*ptr).weak);
    points_to_limits(&(*ptr).data);
    close arc_atomic_cas::AtomicUsize(&(*ptr).strong, 0);
    close arc_atomic_cas::AtomicUsize(&(*ptr).weak, 1);
    close_full_borrow_content::<T>(t, &(*ptr).data);
    let layout = std::alloc::Layout::new::<ArcInner<T>>();
    ArcInner_sized_to_padding_at_lft::<T>(alloc_id.lft, ptr, qstatic);
    close ArcInner_backing::<T>(alloc_id, layout, ptr);
    let inv_gid = create_ghost_cell(ModeDataOut);
    let sgid = create_ghost_cell(none);
    close dlft_pred(sgid, none);
    start_counting(dlft_pred, sgid);
    let wgid = create_ghost_cell(false);
    close weak_pred(wgid, false);
    start_counting(weak_pred, wgid);
    let lock_gid = create_ghost_cell::<weak_lock_state>(LockFree);
    let imp_gid = create_ghost_cell(1);
    close Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr)();
    create_atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr));
    leak atomic_space(Marc, Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr));
    std::ptr::NonNull_Sized_as_ptr(nnp);
    std::alloc::Layout_inv(layout);
    close ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr);
    leak ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, t, ptr);
    leak exists(ptr);
    std::ptr::close_NonNull_own::<ArcInner<T>>()(default_tid, nnp);
    leak std::ptr::NonNull_own::<ArcInner<T>>()(default_tid, nnp);
    close UniqueArc_own::<T, A>(t, UniqueArc::<T, A> { ptr: nnp, alloc: alloc });
}
@*/

/// `Weak` is a version of [`Arc`] that holds a non-owning reference to the
/// managed allocation.
///
/// The allocation is accessed by calling [`upgrade`] on the `Weak`
/// pointer, which returns an <code>[Option]<[Arc]\<T>></code>.
///
/// Since a `Weak` reference does not count towards ownership, it will not
/// prevent the value stored in the allocation from being dropped, and `Weak` itself makes no
/// guarantees about the value still being present. Thus it may return [`None`]
/// when [`upgrade`]d. Note however that a `Weak` reference *does* prevent the allocation
/// itself (the backing store) from being deallocated.
///
/// A `Weak` pointer is useful for keeping a temporary reference to the allocation
/// managed by [`Arc`] without preventing its inner value from being dropped. It is also used to
/// prevent circular references between [`Arc`] pointers, since mutual owning references
/// would never allow either [`Arc`] to be dropped. For example, a tree could
/// have strong [`Arc`] pointers from parent nodes to children, and `Weak`
/// pointers from children back to their parents.
///
/// The typical way to obtain a `Weak` pointer is to call [`Arc::downgrade`].
///
/// [`upgrade`]: Weak::upgrade
#[stable(feature = "arc_weak", since = "1.4.0")]
pub struct Weak<
    T: ?Sized,
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")] A: Allocator = Global,
> {
    // This is a `NonNull` to allow optimizing the size of this type in enums,
    // but it is not necessarily a valid pointer.
    // `Weak::new` sets this to `usize::MAX` so that it doesn’t need
    // to allocate space on the heap. That's not a value a real pointer
    // will ever have because ArcInner has alignment at least 2.
    ptr: NonNull<ArcInner<T>>,
    alloc: A,
}

#[stable(feature = "arc_weak", since = "1.4.0")]
unsafe impl<T: ?Sized + Sync + Send, A: Allocator + Send + Sync> Send for Weak<T, A> {}
#[stable(feature = "arc_weak", since = "1.4.0")]
unsafe impl<T: ?Sized + Sync + Send, A: Allocator + Send + Sync> Sync for Weak<T, A> {}

/*@
// Phase 2 Concurrent predicates for Weak<T, A> (integrated with Arc_inv).
// Supports dangling (ptr == usize::MAX), explicit live weak refs (is_implicit == false),
// and the single implicit weak ref held collectively by strong refs / UniqueArc (is_implicit == true).
pred<T, A> <Weak<T, A>>.own(t, weak) =
    [_]std::ptr::NonNull_own(default_tid, weak.ptr) &*&
    [_]exists(?ptr) &*& weak.ptr.as_ptr() == ptr &*&
    std::alloc::Allocator(t, weak.alloc, ?alloc_id) &*&
    if (ptr as usize) == usize::MAX {
        true
    } else {
        [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ptr) &*&
        (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
        exists::<bool>(?is_implicit) &*&
        if is_implicit {
            [1/2]ghost_cell(imp_gid, 1) &*& (*ptr).data |-> _
        } else {
            ticket(weak_pred, wgid, ?wfrac) &*& [wfrac]weak_pred(wgid, false)
        }
    };

pred_ctor Weak_ptr_bc<T, A>(l: *Weak<T, A>, nnp: std::ptr::NonNull<ArcInner<T>>)(;) =
    (*l).ptr |-> nnp &*& struct_Weak_padding(l);

pred_ctor weak_ticket_(wgid: i32, wfrac: real)(;) =
    ticket(weak_pred, wgid, wfrac) &*& [wfrac]weak_pred(wgid, false);

pred_ctor imp_weak_cell_<T>(imp_gid: i32, ptr: *ArcInner<T>)(;) =
    [1/2]ghost_cell(imp_gid, 1) &*& (*ptr).data |-> _;

pred<T, A> <Weak<T, A>>.share(k, t, l) =
    [_]exists(?nnp) &*&
    [_]frac_borrow(k, Weak_ptr_bc(l, nnp)) &*&
    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
    [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
    [_]std::alloc::Allocator_share(k, t, &(*l).alloc, ?alloc_id) &*&
    pointer_within_limits(&(*l).alloc) == true &*&
    if (ptr as usize) == usize::MAX {
        true
    } else {
        [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ptr) &*&
        (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
        [_]exists::<bool>(?is_implicit) &*&
        if is_implicit {
            [_]frac_borrow(k, imp_weak_cell_::<T>(imp_gid, ptr))
        } else {
            [_]exists(?wfrac) &*& [_]frac_borrow(k, weak_ticket_(wgid, wfrac))
        }
    };

lem Weak_is_live_from_borrow(wgid: i32, wfrac: real)
    req atomic_mask(?mask) &*& mask_le(Nlft, mask) == true &*&
        counting(weak_pred, wgid, ?w_cnt, ?dealloced) &*& w_cnt >= 0 &*&
        [_]frac_borrow(?k, weak_ticket_(wgid, wfrac)) &*&
        [?q]lifetime_token(k);
    ens atomic_mask(mask) &*& counting(weak_pred, wgid, w_cnt, dealloced) &*&
        [q]lifetime_token(k) &*& dealloced == false &*& w_cnt >= 1;
{
    open_frac_borrow_m(k, weak_ticket_(wgid, wfrac), q);
    open [?qw]weak_ticket_(wgid, wfrac)();
    counting_match_fraction(weak_pred, wgid);
    if w_cnt == 0 {
        open [qw * wfrac]weak_pred(wgid, false);
        ghost_cell_fraction_info(wgid);
        stop_counting(weak_pred, wgid);
        open weak_pred(wgid, false);
        merge_fractions ghost_cell::<bool>(wgid, _);
        ghost_cell_fraction_info(wgid);
    } else {}
    close [qw]weak_ticket_(wgid, wfrac)();
    close_frac_borrow_m(qw, weak_ticket_(wgid, wfrac));
}

lem Weak_implicit_is_data_out<T: ?Sized>(inv_gid: i32, sgid: i32, wgid: i32, lock_gid: i32, imp_gid: i32, alloc_id: std::alloc::alloc_id_t, layout: std::alloc::Layout, owner_tid: thread_id_t, ptr: *ArcInner<T>)
    req atomic_mask(?mask) &*& mask_le(Nlft, mask) == true &*&
        Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr)() &*&
        [_]frac_borrow(?k, imp_weak_cell_::<T>(imp_gid, ptr)) &*&
        [?q]lifetime_token(k);
    ens atomic_mask(mask) &*&
        [q]lifetime_token(k) &*&
        [1/2]ghost_cell(inv_gid, ModeDataOut) &*&
        [1/2]ghost_cell(inv_gid, ModeDataOut) &*&
        counting(dlft_pred, sgid, 0, none) &*&
        counting(weak_pred, wgid, ?w_cnt, false) &*& w_cnt >= 0 &*& w_cnt + 1 < usize::MAX &*&
        ghost_cell::<weak_lock_state>(lock_gid, LockFree) &*&
        [1/2]ghost_cell(imp_gid, 1) &*&
        arc_atomic_cas::AtomicUsize(&(*ptr).strong, 0) &*&
        arc_atomic_cas::AtomicUsize(&(*ptr).weak, w_cnt + 1) &*&
        ArcInner_backing::<T>(alloc_id, layout, ptr);
{
    open Arc_inv::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr)();
    open_frac_borrow_m(k, imp_weak_cell_::<T>(imp_gid, ptr), q);
    open [?qi]imp_weak_cell_::<T>(imp_gid, ptr)();
    assert [1/2]ghost_cell::<arc_mode>(inv_gid, ?mode);
    match mode {
        ModeDataOut => {}
        ModeShared(dk) => {
            merge_fractions ghost_cell(imp_gid, _);
            ghost_cell_fraction_info(imp_gid);
        }
        ModeExclusive => {
            merge_fractions ghost_cell(imp_gid, _);
            ghost_cell_fraction_info(imp_gid);
        }
        ModeExclusiveLocked => {
            merge_fractions ghost_cell(imp_gid, _);
            ghost_cell_fraction_info(imp_gid);
        }
        ModeDataDropped => {
            merge_fractions ghost_cell(imp_gid, _);
            ghost_cell_fraction_info(imp_gid);
        }
        ModeDealloced => {
            merge_fractions ghost_cell(imp_gid, _);
            ghost_cell_fraction_info(imp_gid);
        }
    }
    close [qi]imp_weak_cell_::<T>(imp_gid, ptr)();
    close_frac_borrow_m(qi, imp_weak_cell_::<T>(imp_gid, ptr));
}

lem Weak_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Weak_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        Weak_own::<T1, A1>(t, Weak::<T1, A1> { ptr: upcast(v.ptr), alloc: upcast(v.alloc) });
{
    assume(false); // VeriFast issue #610 (same as raw_vec.rs and tests/rust/safe_abstraction/arc.rs)
}

lem Weak_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Send(typeid(Weak<T, A>)) == true &*&
        Weak_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& Weak_own::<T, A>(t1, v);
{
    open Weak_own::<T, A>(t0, v);
    std::alloc::Allocator_send::<A>(t1, v.alloc);
    close Weak_own::<T, A>(t1, v);
}

lem Weak_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Weak<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]Weak_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Weak_share::<T, A>(k1, t, l);
{
    open Weak_share::<T, A>(k, t, l);
    assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
    frac_borrow_mono(k, k1, Weak_ptr_bc(l, nnp));
    std::alloc::Allocator_share_mono::<A>(k, k1, t, &(*l).alloc);
    if (ptr as usize) == usize::MAX {
    } else {
        assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ?alloc_id, ?layout, ?owner_tid, ptr) &*&
            [_]exists::<bool>(?is_implicit);
        if is_implicit {
            frac_borrow_mono(k, k1, imp_weak_cell_::<T>(imp_gid, ptr));
        } else {
            assert [_]exists::<real>(?wfrac);
            frac_borrow_mono(k, k1, weak_ticket_(wgid, wfrac));
        }
    }
    close Weak_share::<T, A>(k1, t, l);
    leak Weak_share::<T, A>(k1, t, l);
}

lem Weak_Sync_implies_T_Send_Sync<T, A>()
    req is_Sync(typeid(Weak<T, A>)) == true;
    ens is_Send(typeid(T)) == true &*& is_Sync(typeid(T)) == true &*& is_Send(typeid(A)) == true &*& is_Sync(typeid(A)) == true;
{
    assume(false);
}

lem Weak_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Sync(typeid(Weak<T, A>)) == true &*&
        [_]Weak_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]Weak_share::<T, A>(k, t1, l);
{
    Weak_Sync_implies_T_Send_Sync::<T, A>();
    open Weak_share::<T, A>(k, t0, l);
    std::alloc::Allocator_sync::<A>(t1);
    close Weak_share::<T, A>(k, t1, l);
    leak Weak_share::<T, A>(k, t1, l);
}

lem Weak_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *Weak<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*&
        full_borrow(k, Weak_full_borrow_content::<T, A>(t, l));
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*&
        [_]Weak_share::<T, A>(k, t, l);
{
    let klong = open_full_borrow_strong_m(k, Weak_full_borrow_content::<T, A>(t, l), q);
    open Weak_full_borrow_content::<T, A>(t, l)();
    open Weak_own::<T, A>(t, ?weak);
    let nnp = weak.ptr;
    assert [_]exists::<*ArcInner<T>>(?ptr) &*& std::alloc::Allocator(t, weak.alloc, ?alloc_id);
    points_to_limits(&(*l).alloc);
    close Weak_ptr_bc::<T, A>(l, nnp)();
    std::alloc::close_Allocator_full_borrow_content_::<A>(t, &(*l).alloc);
    if (ptr as usize) == usize::MAX {
        close sep(Weak_ptr_bc::<T, A>(l, nnp), std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id))();
        {
            pred Ctx() =
                [_]std::ptr::NonNull_own(default_tid, nnp) &*&
                [_]exists(ptr) &*& nnp.as_ptr() == ptr &*&
                (ptr as usize) == usize::MAX;
            close Ctx();
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                sep(Weak_ptr_bc::<T, A>(l, nnp), std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id)),
                klong,
                Weak_full_borrow_content::<T, A>(t, l)
            )() {
                open Ctx();
                open sep(Weak_ptr_bc::<T, A>(l, nnp), std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id))();
                open Weak_ptr_bc::<T, A>(l, nnp)();
                std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
                close Weak_own::<T, A>(t, *l);
                close Weak_full_borrow_content::<T, A>(t, l)();
            } {
                close_full_borrow_strong_m(
                    klong,
                    Weak_full_borrow_content::<T, A>(t, l),
                    sep(Weak_ptr_bc::<T, A>(l, nnp), std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id))
                );
            }
        }
        full_borrow_mono(klong, k, sep(Weak_ptr_bc::<T, A>(l, nnp), std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id)));
        full_borrow_split_m(k, Weak_ptr_bc::<T, A>(l, nnp), std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id));
        full_borrow_into_frac_m(k, Weak_ptr_bc::<T, A>(l, nnp));
        std::alloc::share_Allocator_full_borrow_content_m::<A>(k, t, &(*l).alloc, alloc_id);
        leak exists(nnp);
        close Weak_share::<T, A>(k, t, l);
        leak Weak_share::<T, A>(k, t, l);
    } else {
        assert [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ptr);
        open exists::<bool>(?is_implicit);
        if is_implicit {
            close imp_weak_cell_::<T>(imp_gid, ptr)();
            close sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), imp_weak_cell_::<T>(imp_gid, ptr))();
            close sep(Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), imp_weak_cell_::<T>(imp_gid, ptr)))();
            {
                pred Ctx() =
                    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
                    [_]exists(ptr) &*& nnp.as_ptr() == ptr &*&
                    (ptr as usize) != usize::MAX &*&
                    [_]ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr) &*&
                    (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true));
                close Ctx();
                produce_lem_ptr_chunk full_borrow_convert_strong(
                    Ctx,
                    sep(Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), imp_weak_cell_::<T>(imp_gid, ptr))),
                    klong,
                    Weak_full_borrow_content::<T, A>(t, l)
                )() {
                    open Ctx();
                    open sep(Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), imp_weak_cell_::<T>(imp_gid, ptr)))();
                    open Weak_ptr_bc::<T, A>(l, nnp)();
                    open sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), imp_weak_cell_::<T>(imp_gid, ptr))();
                    std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
                    open imp_weak_cell_::<T>(imp_gid, ptr)();
                    close exists(true);
                    close Weak_own::<T, A>(t, *l);
                    close Weak_full_borrow_content::<T, A>(t, l)();
                } {
                    close_full_borrow_strong_m(
                        klong,
                        Weak_full_borrow_content::<T, A>(t, l),
                        sep(Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), imp_weak_cell_::<T>(imp_gid, ptr)))
                    );
                }
            }
            full_borrow_mono(klong, k, sep(Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), imp_weak_cell_::<T>(imp_gid, ptr))));
            full_borrow_split_m(k, Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), imp_weak_cell_::<T>(imp_gid, ptr)));
            full_borrow_split_m(k, std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), imp_weak_cell_::<T>(imp_gid, ptr));
            full_borrow_into_frac_m(k, Weak_ptr_bc::<T, A>(l, nnp));
            std::alloc::share_Allocator_full_borrow_content_m::<A>(k, t, &(*l).alloc, alloc_id);
            full_borrow_into_frac_m(k, imp_weak_cell_::<T>(imp_gid, ptr));
            leak exists(nnp);
            leak exists(true);
            close Weak_share::<T, A>(k, t, l);
            leak Weak_share::<T, A>(k, t, l);
        } else {
            assert ticket(weak_pred, wgid, ?wfrac);
            close weak_ticket_(wgid, wfrac)();
            close sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), weak_ticket_(wgid, wfrac))();
            close sep(Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), weak_ticket_(wgid, wfrac)))();
            {
                pred Ctx() =
                    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
                    [_]exists(ptr) &*& nnp.as_ptr() == ptr &*&
                    (ptr as usize) != usize::MAX &*&
                    [_]ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr) &*&
                    (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true));
                close Ctx();
                produce_lem_ptr_chunk full_borrow_convert_strong(
                    Ctx,
                    sep(Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), weak_ticket_(wgid, wfrac))),
                    klong,
                    Weak_full_borrow_content::<T, A>(t, l)
                )() {
                    open Ctx();
                    open sep(Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), weak_ticket_(wgid, wfrac)))();
                    open Weak_ptr_bc::<T, A>(l, nnp)();
                    open sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), weak_ticket_(wgid, wfrac))();
                    std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
                    open weak_ticket_(wgid, wfrac)();
                    close exists(false);
                    close Weak_own::<T, A>(t, *l);
                    close Weak_full_borrow_content::<T, A>(t, l)();
                } {
                    close_full_borrow_strong_m(
                        klong,
                        Weak_full_borrow_content::<T, A>(t, l),
                        sep(Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), weak_ticket_(wgid, wfrac)))
                    );
                }
            }
            full_borrow_mono(klong, k, sep(Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), weak_ticket_(wgid, wfrac))));
            full_borrow_split_m(k, Weak_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), weak_ticket_(wgid, wfrac)));
            full_borrow_split_m(k, std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), weak_ticket_(wgid, wfrac));
            full_borrow_into_frac_m(k, Weak_ptr_bc::<T, A>(l, nnp));
            std::alloc::share_Allocator_full_borrow_content_m::<A>(k, t, &(*l).alloc, alloc_id);
            full_borrow_into_frac_m(k, weak_ticket_(wgid, wfrac));
            leak exists(nnp);
            leak exists(false);
            leak exists(wfrac);
            close Weak_share::<T, A>(k, t, l);
            leak Weak_share::<T, A>(k, t, l);
        }
    }
}

lem init_ref_Weak<T, A>(p: *Weak<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*&
        [_]Weak_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_]Weak_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false); // same as tests/rust/safe_abstraction/arc.rs:121
}
@*/

#[unstable(feature = "coerce_unsized", issue = "18598")]
impl<T: ?Sized + Unsize<U>, U: ?Sized, A: Allocator> CoerceUnsized<Weak<U, A>> for Weak<T, A> {}
#[unstable(feature = "dispatch_from_dyn", issue = "none")]
impl<T: ?Sized + Unsize<U>, U: ?Sized> DispatchFromDyn<Weak<U>> for Weak<T> {}

// SAFETY: `Weak::clone` doesn't access any `Cell`s which could contain the `Weak` being cloned.
#[unstable(feature = "cell_get_cloned", issue = "145329")]
unsafe impl<T: ?Sized> CloneFromCell for Weak<T> {}

#[stable(feature = "arc_weak", since = "1.4.0")]
impl<T: ?Sized, A: Allocator> fmt::Debug for Weak<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(Weak)")
    }
}

// This is repr(C) to future-proof against possible field-reordering, which
// would interfere with otherwise safe [into|from]_raw() of transmutable
// inner types.
// Unlike RcInner, repr(align(2)) is not strictly required because atomic types
// have the alignment same as its size, but we use it for consistency and clarity.
#[repr(C, align(2))]
struct ArcInner<T: ?Sized> {
    strong: Atomic<usize>,

    // the value usize::MAX acts as a sentinel for temporarily "locking" the
    // weak count, preventing `Arc::downgrade` from racing to create new
    // `Weak` references. `Arc::is_unique` (which backs `Arc::get_mut`)
    // needs to observe both the strong and weak counts as indicating
    // uniqueness in one logical atomic step; since they live in separate
    // atomic words, it locks the weak count while reading the strong
    // count to keep the two reads consistent.
    weak: Atomic<usize>,

    data: T,
}

/// Calculate layout for `ArcInner<T>` using the inner value's layout
fn arcinner_layout_for_value_layout(layout: Layout) -> Layout
//@ req thread_token(?t);
//@ ens thread_token(t) &*& result == arcinner_padded_layout(layout);
//@ on_unwind_ens thread_token(t);
/*@
safety_proof {
    leak <std::alloc::Layout>.own(_t, layout);
    let r = call();
    std::alloc::close_Layout_own(_t, r);
}
@*/
{
    // Calculate layout using the given value layout.
    // Previously, layout was calculated on the expression
    // `&*(ptr as *const ArcInner<T>)`, but this created a misaligned
    // reference (see #54908).
    let base = Layout::new::<ArcInner<()>>();
    let ext = unsafe { Layout_extend__VeriFast_wrapper(&base, layout) }; //~ignore_ref_creation
    let p = match ext {
        Ok(p) => p,
        Err(_) => panic!("capacity overflow"),
    };
    //@ close exists(layout);
    let r = unsafe { Layout_pad_to_align_arcinner__VeriFast_wrapper(&p.0) }; //~ignore_ref_creation
    r
}

unsafe impl<T: ?Sized + Sync + Send> Send for ArcInner<T> {}
unsafe impl<T: ?Sized + Sync + Send> Sync for ArcInner<T> {}

/*@
pred<T> <ArcInner<T>>.own(t, v) =
    <arc_atomic_cas::Atomic<usize>>.own(t, v.strong) &*&
    <arc_atomic_cas::Atomic<usize>>.own(t, v.weak) &*&
    (<T>.own)(t, v.data);

pred<T> <ArcInner<T>>.share(k, t, l) =
    [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, l) &*&
    (ot == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true));

lem ArcInner_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& ArcInner_own::<T0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& ArcInner_own::<T1>(t, ArcInner::<T1> { strong: upcast(v.strong), weak: upcast(v.weak), data: upcast(v.data) });
{
    assume(false);
}

lem ArcInner_drop<T>()
    req ArcInner_own::<T>(?t, ?v);
    ens (<T>.own)(t, v.data) &*& <arc_atomic_cas::Atomic<usize>>.own(t, v.strong) &*& <arc_atomic_cas::Atomic<usize>>.own(t, v.weak);
{
    open ArcInner_own::<T>(t, v);
}

lem ArcInner_send<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(ArcInner<T>)) == true &*& ArcInner_own::<T>(?t0, ?v);
    ens type_interp::<T>() &*& ArcInner_own::<T>(t1, v);
{
    assume(false); // ArcInner is private and Atomic<usize> is trivially Send (opaque in extern_spec)
}

lem ArcInner_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *ArcInner<T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_]ArcInner_share::<T>(k, t, l);
    ens type_interp::<T>() &*& [_]ArcInner_share::<T>(k1, t, l);
{
    open ArcInner_share::<T>(k, t, l);
    close ArcInner_share::<T>(k1, t, l);
    leak ArcInner_share::<T>(k1, t, l);
}

lem ArcInner_Sync_implies_T_Send_Sync<T>()
    req is_Sync(typeid(ArcInner<T>)) == true;
    ens is_Send(typeid(T)) == true &*& is_Sync(typeid(T)) == true;
{
    assume(false);
}

lem ArcInner_sync<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Sync(typeid(ArcInner<T>)) == true &*& [_]ArcInner_share::<T>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& [_]ArcInner_share::<T>(k, t1, l);
{
    ArcInner_Sync_implies_T_Send_Sync::<T>();
    open ArcInner_share::<T>(k, t0, l);
    close ArcInner_share::<T>(k, t1, l);
    leak ArcInner_share::<T>(k, t1, l);
}

lem ArcInner_share_full<T>(k: lifetime_t, t: thread_id_t, l: *ArcInner<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*&
        full_borrow(k, ArcInner_full_borrow_content::<T>(t, l));
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*&
        [_]ArcInner_share::<T>(k, t, l);
{
    assume(false); // ArcInner is private and only shared via Arc::inner / UniqueArc::inner
}

lem init_ref_ArcInner<T>(p: *ArcInner<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*&
        [_]ArcInner_share::<T>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_]ArcInner_share::<T>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false);
}
@*/

impl<T> Arc<T> {
    /// Constructs a new `Arc<T>`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "rust1", since = "1.0.0")]
    pub fn new(data: T) -> Arc<T>
    //@ req thread_token(?t) &*& <T>.own(t, data);
    //@ ens thread_token(t) &*& Arc_own::<T, std::alloc::Global>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        // Start the weak pointer count as 1 which is the weak pointer that's
        // held by all the strong pointers (kinda), see std/rc.rs for more info
        let inner = ArcInner {
            strong: atomic::AtomicUsize::new(1),
            weak: atomic::AtomicUsize::new(1),
            data,
        };
        //@ close drop_perm::<ArcInner<T>>(false, True, t, inner);
        let x: Box<_> = Box::new(inner);
        //@ open drop_perm::<ArcInner<T>>(false, True, t, inner);
        let ptr = unsafe { Box_into_non_null__VeriFast_wrapper(x) };
        // SAFETY: Pointer is valid.
        let r = unsafe { Self::from_inner(ptr) };
        //@ std::alloc::produce_Allocator_Global(t);
        //@ init_Arc_from_box_in::<T, std::alloc::Global>(t, ptr, std::alloc::Global {}, std::alloc::Global_alloc_id);
        r
    }

    /// Constructs a new `Arc<T>` while giving you a `Weak<T>` to the allocation,
    /// to allow you to construct a `T` which holds a weak pointer to itself.
    ///
    /// Generally, a structure circularly referencing itself, either directly or
    /// indirectly, should not hold a strong reference to itself to prevent a memory leak.
    /// Using this function, you get access to the weak pointer during the
    /// initialization of `T`, before the `Arc<T>` is created, such that you can
    /// clone and store it inside the `T`.
    ///
    /// `new_cyclic` first allocates the managed allocation for the `Arc<T>`,
    /// then calls your closure, giving it a `Weak<T>` to this allocation,
    /// and only afterwards completes the construction of the `Arc<T>` by placing
    /// the `T` returned from your closure into the allocation.
    ///
    /// Since the new `Arc<T>` is not fully-constructed until `Arc<T>::new_cyclic`
    /// returns, calling [`upgrade`] on the weak reference inside your closure will
    /// fail and result in a `None` value.
    ///
    /// # Panics
    ///
    /// If `data_fn` panics, the panic is propagated to the caller, and the
    /// temporary [`Weak<T>`] is dropped normally.
    ///
    /// # Example
    ///
    /// ```
    /// # #![allow(dead_code)]
    /// use std::sync::{Arc, Weak};
    ///
    /// struct Gadget {
    ///     me: Weak<Gadget>,
    /// }
    ///
    /// impl Gadget {
    ///     /// Constructs a reference counted Gadget.
    ///     fn new() -> Arc<Self> {
    ///         // `me` is a `Weak<Gadget>` pointing at the new allocation of the
    ///         // `Arc` we're constructing.
    ///         Arc::new_cyclic(|me| {
    ///             // Create the actual struct here.
    ///             Gadget { me: me.clone() }
    ///         })
    ///     }
    ///
    ///     /// Returns a reference counted pointer to Self.
    ///     fn me(&self) -> Arc<Self> {
    ///         self.me.upgrade().unwrap()
    ///     }
    /// }
    /// ```
    /// [`upgrade`]: Weak::upgrade
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "arc_new_cyclic", since = "1.60.0")]
    pub fn new_cyclic<F>(data_fn: F) -> Arc<T>
    where
        F: FnOnce(&Weak<T>) -> T,
    {
        Self::new_cyclic_in(data_fn, Global)
    }

    /// Constructs a new `Arc` with uninitialized contents.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let mut five = Arc::<u32>::new_uninit();
    ///
    /// // Deferred initialization:
    /// Arc::get_mut(&mut five).unwrap().write(5);
    ///
    /// let five = unsafe { five.assume_init() };
    ///
    /// assert_eq!(*five, 5)
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "new_uninit", since = "1.82.0")]
    #[must_use]
    pub fn new_uninit() -> Arc<mem::MaybeUninit<T>>
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& Arc_own::<std::mem::MaybeUninit<T>, std::alloc::Global>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let inner = Arc_alloc_uninit_in__VeriFast_wrapper::<T, Global>(Global, false);
            let a = Arc::from_ptr(inner);
            //@ MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<std::mem::MaybeUninit<T>, std::alloc::Global>(t, a.ptr, a.alloc, std::alloc::Global_alloc_id, arcinner_padded_layout(std::alloc::Layout::new::<T>()));
            a
        }
    }

    /// Constructs a new `Arc` with uninitialized contents, with the memory
    /// being filled with `0` bytes.
    ///
    /// See [`MaybeUninit::zeroed`][zeroed] for examples of correct and incorrect usage
    /// of this method.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let zero = Arc::<u32>::new_zeroed();
    /// let zero = unsafe { zero.assume_init() };
    ///
    /// assert_eq!(*zero, 0)
    /// ```
    ///
    /// [zeroed]: mem::MaybeUninit::zeroed
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "new_zeroed_alloc", since = "1.92.0")]
    #[must_use]
    pub fn new_zeroed() -> Arc<mem::MaybeUninit<T>>
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& Arc_own::<std::mem::MaybeUninit<T>, std::alloc::Global>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let inner = Arc_alloc_uninit_in__VeriFast_wrapper::<T, Global>(Global, true);
            let a = Arc::from_ptr(inner);
            //@ MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<std::mem::MaybeUninit<T>, std::alloc::Global>(t, a.ptr, a.alloc, std::alloc::Global_alloc_id, arcinner_padded_layout(std::alloc::Layout::new::<T>()));
            a
        }
    }

    /// Constructs a new `Pin<Arc<T>>`. If `T` does not implement `Unpin`, then
    /// `data` will be pinned in memory and unable to be moved.
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "pin", since = "1.33.0")]
    #[must_use]
    pub fn pin(data: T) -> Pin<Arc<T>>
    //@ req thread_token(?t) &*& <T>.own(t, data);
    //@ ens thread_token(t) &*& <arc_pin::Pin<Arc<T, std::alloc::Global>>>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        // SAFETY: We own and create the pinned pointer.
        unsafe { Pin::new_unchecked(Arc::new(data)) }
    }

    /// Constructs a new `Pin<Arc<T>>`, return an error if allocation fails.
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn try_pin(data: T) -> Result<Pin<Arc<T>>, AllocError>
    //@ req thread_token(?t) &*& <T>.own(t, data);
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(p) => arc_pin::Pin_own::<Arc<T, std::alloc::Global>>(t, p),
            Result::Err(e) => <std::alloc::AllocError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<arc_pin::Pin<Arc<T, std::alloc::Global>>, std::alloc::AllocError>(_t, r);
    }
    @*/
    {
        // SAFETY: We own and create the pinned pointer.
        unsafe { Ok(Pin::new_unchecked(Arc::try_new(data)?)) }
    }

    /// Constructs a new `Arc<T>`, returning an error if allocation fails.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    /// use std::sync::Arc;
    ///
    /// let five = Arc::try_new(5)?;
    /// # Ok::<(), std::alloc::AllocError>(())
    /// ```
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn try_new(data: T) -> Result<Arc<T>, AllocError>
    //@ req thread_token(?t) &*& <T>.own(t, data);
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(a) => Arc_own::<T, std::alloc::Global>(t, a),
            Result::Err(e) => <std::alloc::AllocError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<Arc<T, std::alloc::Global>, std::alloc::AllocError>(_t, r);
    }
    @*/
    {
        // Start the weak pointer count as 1 which is the weak pointer that's
        // held by all the strong pointers (kinda), see std/rc.rs for more info
        let x: Box<_> = unsafe {
            Box_try_new__VeriFast_wrapper(ArcInner {
                strong: atomic::AtomicUsize::new(1),
                weak: atomic::AtomicUsize::new(1),
                data,
            })
        }?;
        // SAFETY: Pointer is valid.
        let ptr = unsafe { Box_into_non_null__VeriFast_wrapper(x) };
        let a = unsafe { Self::from_inner(ptr) };
        //@ std::alloc::produce_Allocator_Global(t);
        //@ init_Arc_from_box_in::<T, std::alloc::Global>(t, ptr, std::alloc::Global {}, std::alloc::Global_alloc_id);
        Ok(a)
    }

    /// Constructs a new `Arc` with uninitialized contents, returning an error
    /// if allocation fails.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    ///
    /// let mut five = Arc::<u32>::try_new_uninit()?;
    ///
    /// // Deferred initialization:
    /// Arc::get_mut(&mut five).unwrap().write(5);
    ///
    /// let five = unsafe { five.assume_init() };
    ///
    /// assert_eq!(*five, 5);
    /// # Ok::<(), std::alloc::AllocError>(())
    /// ```
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn try_new_uninit() -> Result<Arc<mem::MaybeUninit<T>>, AllocError>
    //@ req thread_token(?t);
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(a) => Arc_own::<std::mem::MaybeUninit<T>, std::alloc::Global>(t, a),
            Result::Err(e) => <std::alloc::AllocError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<Arc<std::mem::MaybeUninit<T>, std::alloc::Global>, std::alloc::AllocError>(_t, r);
    }
    @*/
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let inner = match Arc_try_alloc_uninit_in__VeriFast_wrapper::<T, Global>(Global, false) {
                Ok(p) => p,
                Err(e) => {
                    //@ leak std::alloc::Allocator(t, std::alloc::Global {}, std::alloc::Global_alloc_id);
                    return Err(e);
                }
            };
            let a = Arc::from_ptr(inner);
            //@ MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<std::mem::MaybeUninit<T>, std::alloc::Global>(t, a.ptr, a.alloc, std::alloc::Global_alloc_id, arcinner_padded_layout(std::alloc::Layout::new::<T>()));
            Ok(a)
        }
    }

    /// Constructs a new `Arc` with uninitialized contents, with the memory
    /// being filled with `0` bytes, returning an error if allocation fails.
    ///
    /// See [`MaybeUninit::zeroed`][zeroed] for examples of correct and incorrect usage
    /// of this method.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature( allocator_ext)]
    ///
    /// use std::sync::Arc;
    ///
    /// let zero = Arc::<u32>::try_new_zeroed()?;
    /// let zero = unsafe { zero.assume_init() };
    ///
    /// assert_eq!(*zero, 0);
    /// # Ok::<(), std::alloc::AllocError>(())
    /// ```
    ///
    /// [zeroed]: mem::MaybeUninit::zeroed
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn try_new_zeroed() -> Result<Arc<mem::MaybeUninit<T>>, AllocError>
    //@ req thread_token(?t);
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(a) => Arc_own::<std::mem::MaybeUninit<T>, std::alloc::Global>(t, a),
            Result::Err(e) => <std::alloc::AllocError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<Arc<std::mem::MaybeUninit<T>, std::alloc::Global>, std::alloc::AllocError>(_t, r);
    }
    @*/
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let inner = match Arc_try_alloc_uninit_in__VeriFast_wrapper::<T, Global>(Global, true) {
                Ok(p) => p,
                Err(e) => {
                    //@ leak std::alloc::Allocator(t, std::alloc::Global {}, std::alloc::Global_alloc_id);
                    return Err(e);
                }
            };
            let a = Arc::from_ptr(inner);
            //@ MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<std::mem::MaybeUninit<T>, std::alloc::Global>(t, a.ptr, a.alloc, std::alloc::Global_alloc_id, arcinner_padded_layout(std::alloc::Layout::new::<T>()));
            Ok(a)
        }
    }
}

impl<T, A: Allocator> Arc<T, A> {
    /// Constructs a new `Arc<T>` in the provided allocator.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let five = Arc::new_in(5, System);
    /// ```
    #[inline]
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn new_in(data: T, alloc: A) -> Arc<T, A>
    //@ req thread_token(?t) &*& <T>.own(t, data) &*& <A>.own(t, alloc);
    //@ ens thread_token(t) &*& Arc_own::<T, A>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::open_Allocator_own(alloc);
        //@ assert std::alloc::Allocator(t, alloc, ?aid);
        // Start the weak pointer count as 1 which is the weak pointer that's
        // held by all the strong pointers (kinda), see std/rc.rs for more info
        let inner = ArcInner {
            strong: atomic::AtomicUsize::new(1),
            weak: atomic::AtomicUsize::new(1),
            data,
        };
        //@ close drop_perm::<ArcInner<T>>(false, True, t, inner);
        let x = Box::new_in(inner, alloc);
        //@ open drop_perm::<ArcInner<T>>(false, True, t, inner);
        let (ptr, alloc) = Box::into_non_null_with_allocator(x);
        // SAFETY: Pointer is valid.
        let r = unsafe { Self::from_inner_in(ptr, alloc) };
        //@ init_Arc_from_box_in::<T, A>(t, ptr, r.alloc, aid);
        r
    }

    /// Constructs a new `Arc` with uninitialized contents in the provided allocator.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(get_mut_unchecked)]
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let mut five = Arc::<u32, _>::new_uninit_in(System);
    ///
    /// let five = unsafe {
    ///     // Deferred initialization:
    ///     Arc::get_mut_unchecked(&mut five).as_mut_ptr().write(5);
    ///
    ///     five.assume_init()
    /// };
    ///
    /// assert_eq!(*five, 5)
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn new_uninit_in(mut alloc: A) -> Arc<mem::MaybeUninit<T>, A>
    //@ req thread_token(?t) &*& <A>.own(t, alloc);
    //@ ens thread_token(t) &*& Arc_own::<std::mem::MaybeUninit<T>, A>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ assert *(&alloc) |-> ?alloc_val;
        //@ std::alloc::open_Allocator_own(alloc_val);
        //@ assert std::alloc::Allocator(t, alloc_val, ?aid);
        //@ let alloc_ref = precreate_ref(&alloc);
        //@ let k_alloc = begin_lifetime();
        let inner;
        {
            //@ let_lft 'a = k_alloc;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
            // ignore-tidy-undocumented-unsafe
            inner = unsafe { Arc_alloc_uninit_in__VeriFast_wrapper::<T, &A>(&alloc, false) };
        }
        //@ end_lifetime(k_alloc);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let a = Arc::from_ptr_in(inner, alloc);
            //@ MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<std::mem::MaybeUninit<T>, A>(t, a.ptr, a.alloc, aid, arcinner_padded_layout(std::alloc::Layout::new::<T>()));
            a
        }
    }

    /// Constructs a new `Arc` with uninitialized contents, with the memory
    /// being filled with `0` bytes, in the provided allocator.
    ///
    /// See [`MaybeUninit::zeroed`][zeroed] for examples of correct and incorrect usage
    /// of this method.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let zero = Arc::<u32, _>::new_zeroed_in(System);
    /// let zero = unsafe { zero.assume_init() };
    ///
    /// assert_eq!(*zero, 0)
    /// ```
    ///
    /// [zeroed]: mem::MaybeUninit::zeroed
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn new_zeroed_in(mut alloc: A) -> Arc<mem::MaybeUninit<T>, A>
    //@ req thread_token(?t) &*& <A>.own(t, alloc);
    //@ ens thread_token(t) &*& Arc_own::<std::mem::MaybeUninit<T>, A>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ assert *(&alloc) |-> ?alloc_val;
        //@ std::alloc::open_Allocator_own(alloc_val);
        //@ assert std::alloc::Allocator(t, alloc_val, ?aid);
        //@ let alloc_ref = precreate_ref(&alloc);
        //@ let k_alloc = begin_lifetime();
        let inner;
        {
            //@ let_lft 'a = k_alloc;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
            // ignore-tidy-undocumented-unsafe
            inner = unsafe { Arc_alloc_uninit_in__VeriFast_wrapper::<T, &A>(&alloc, true) };
        }
        //@ end_lifetime(k_alloc);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let a = Arc::from_ptr_in(inner, alloc);
            //@ MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<std::mem::MaybeUninit<T>, A>(t, a.ptr, a.alloc, aid, arcinner_padded_layout(std::alloc::Layout::new::<T>()));
            a
        }
    }

    /// Constructs a new `Arc<T, A>` in the given allocator while giving you a `Weak<T, A>` to the allocation,
    /// to allow you to construct a `T` which holds a weak pointer to itself.
    ///
    /// Generally, a structure circularly referencing itself, either directly or
    /// indirectly, should not hold a strong reference to itself to prevent a memory leak.
    /// Using this function, you get access to the weak pointer during the
    /// initialization of `T`, before the `Arc<T, A>` is created, such that you can
    /// clone and store it inside the `T`.
    ///
    /// `new_cyclic_in` first allocates the managed allocation for the `Arc<T, A>`,
    /// then calls your closure, giving it a `Weak<T, A>` to this allocation,
    /// and only afterwards completes the construction of the `Arc<T, A>` by placing
    /// the `T` returned from your closure into the allocation.
    ///
    /// Since the new `Arc<T, A>` is not fully-constructed until `Arc<T, A>::new_cyclic_in`
    /// returns, calling [`upgrade`] on the weak reference inside your closure will
    /// fail and result in a `None` value.
    ///
    /// # Panics
    ///
    /// If `data_fn` panics, the panic is propagated to the caller, and the
    /// temporary [`Weak<T>`] is dropped normally.
    ///
    /// # Example
    ///
    /// See [`new_cyclic`]
    ///
    /// [`new_cyclic`]: Arc::new_cyclic
    /// [`upgrade`]: Weak::upgrade
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn new_cyclic_in<F>(data_fn: F, alloc: A) -> Arc<T, A>
    where
        F: FnOnce(&Weak<T, A>) -> T,
    {
        // Construct the inner in the "uninitialized" state with a single
        // weak reference.
        let (uninit_ptr, alloc) = Box::into_non_null_with_allocator(Box::new_in(
            ArcInner {
                strong: atomic::AtomicUsize::new(0),
                weak: atomic::AtomicUsize::new(1),
                data: mem::MaybeUninit::<T>::uninit(),
            },
            alloc,
        ));
        let init_ptr: NonNull<ArcInner<T>> = uninit_ptr.cast();

        let weak = Weak { ptr: init_ptr, alloc };

        // It's important we don't give up ownership of the weak pointer, or
        // else the memory might be freed by the time `data_fn` returns. If
        // we really wanted to pass ownership, we could create an additional
        // weak pointer for ourselves, but this would result in additional
        // updates to the weak reference count which might not be necessary
        // otherwise.
        let data = data_fn(&weak);

        // Now we can properly initialize the inner value and turn our weak
        // reference into a strong reference.
        let inner = init_ptr.as_ptr();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            ptr::write(&raw mut (*inner).data, data);

            // The above write to the data field must be visible to any threads which
            // observe a non-zero strong count. Therefore we need at least "Release" ordering
            // in order to synchronize with the `compare_exchange_weak` in `Weak::upgrade`.
            //
            // "Acquire" ordering is not required. When considering the possible behaviors
            // of `data_fn` we only need to look at what it could do with a reference to a
            // non-upgradeable `Weak`:
            // - It can *clone* the `Weak`, increasing the weak reference count.
            // - It can drop those clones, decreasing the weak reference count (but never to zero).
            //
            // These side effects do not impact us in any way, and no other side effects are
            // possible with safe code alone.
            let prev_value = (*inner).strong.fetch_add(1, Release);
            debug_assert_eq!(prev_value, 0, "No prior strong references should exist");

            // Strong references should collectively own a shared weak reference,
            // so don't run the destructor for our old weak reference.
            // Calling into_raw_with_allocator has the double effect of giving us back the allocator,
            // and forgetting the weak reference.
            let alloc = weak.into_raw_with_allocator().1;

            Arc::from_inner_in(init_ptr, alloc)
        }
    }

    /// Constructs a new `Pin<Arc<T, A>>` in the provided allocator. If `T` does not implement `Unpin`,
    /// then `data` will be pinned in memory and unable to be moved.
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn pin_in(data: T, alloc: A) -> Pin<Arc<T, A>>
    where
        A: StaticAllocator,
    //@ req thread_token(?t) &*& <T>.own(t, data) &*& <A>.own(t, alloc);
    //@ ens thread_token(t) &*& <arc_pin::Pin<Arc<T, A>>>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        // SAFETY: We own and create the pinned pointer.
        unsafe { Pin::new_unchecked(Arc::new_in(data, alloc)) }
    }

    /// Constructs a new `Pin<Arc<T, A>>` in the provided allocator, return an error if allocation
    /// fails.
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn try_pin_in(data: T, alloc: A) -> Result<Pin<Arc<T, A>>, AllocError>
    where
        A: StaticAllocator,
    //@ req thread_token(?t) &*& <T>.own(t, data) &*& <A>.own(t, alloc);
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(p) => arc_pin::Pin_own::<Arc<T, A>>(t, p),
            Result::Err(e) => <std::alloc::AllocError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<arc_pin::Pin<Arc<T, A>>, std::alloc::AllocError>(_t, r);
    }
    @*/
    {
        // SAFETY: We own and create the pinned pointer.
        unsafe { Ok(Pin::new_unchecked(Arc::try_new_in(data, alloc)?)) }
    }

    /// Constructs a new `Arc<T, A>` in the provided allocator, returning an error if allocation fails.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let five = Arc::try_new_in(5, System)?;
    /// # Ok::<(), std::alloc::AllocError>(())
    /// ```
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn try_new_in(data: T, alloc: A) -> Result<Arc<T, A>, AllocError>
    //@ req thread_token(?t) &*& <T>.own(t, data) &*& <A>.own(t, alloc);
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(a) => Arc_own::<T, A>(t, a),
            Result::Err(e) => <std::alloc::AllocError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<Arc<T, A>, std::alloc::AllocError>(_t, r);
    }
    @*/
    {
        //@ std::alloc::open_Allocator_own(alloc);
        //@ assert std::alloc::Allocator(t, alloc, ?aid);
        // Start the weak pointer count as 1 which is the weak pointer that's
        // held by all the strong pointers (kinda), see std/rc.rs for more info
        let x = unsafe {
            Box_try_new_in__VeriFast_wrapper(
                ArcInner {
                    strong: atomic::AtomicUsize::new(1),
                    weak: atomic::AtomicUsize::new(1),
                    data,
                },
                alloc,
            )
        }?;
        let (ptr, alloc) = Box::into_non_null_with_allocator(x);
        // SAFETY: Pointer is valid since we created it.
        let a = unsafe { Self::from_inner_in(ptr, alloc) };
        //@ init_Arc_from_box_in::<T, A>(t, ptr, a.alloc, aid);
        Ok(a)
    }

    /// Constructs a new `Arc` with uninitialized contents, in the provided allocator, returning an
    /// error if allocation fails.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    /// #![feature(get_mut_unchecked)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let mut five = Arc::<u32, _>::try_new_uninit_in(System)?;
    ///
    /// let five = unsafe {
    ///     // Deferred initialization:
    ///     Arc::get_mut_unchecked(&mut five).as_mut_ptr().write(5);
    ///
    ///     five.assume_init()
    /// };
    ///
    /// assert_eq!(*five, 5);
    /// # Ok::<(), std::alloc::AllocError>(())
    /// ```
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn try_new_uninit_in(mut alloc: A) -> Result<Arc<mem::MaybeUninit<T>, A>, AllocError>
    //@ req thread_token(?t) &*& <A>.own(t, alloc);
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(a) => Arc_own::<std::mem::MaybeUninit<T>, A>(t, a),
            Result::Err(e) => <std::alloc::AllocError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<Arc<std::mem::MaybeUninit<T>, A>, std::alloc::AllocError>(_t, r);
    }
    @*/
    {
        //@ assert *(&alloc) |-> ?alloc_val;
        //@ std::alloc::open_Allocator_own(alloc_val);
        //@ assert std::alloc::Allocator(t, alloc_val, ?aid);
        //@ let alloc_ref = precreate_ref(&alloc);
        //@ let k_alloc = begin_lifetime();
        let inner_res;
        {
            //@ let_lft 'a = k_alloc;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
            // ignore-tidy-undocumented-unsafe
            inner_res = unsafe { Arc_try_alloc_uninit_in__VeriFast_wrapper::<T, &A>(&alloc, false) };
        }
        //@ end_lifetime(k_alloc);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        let inner = match inner_res {
            Ok(p) => p,
            Err(e) => {
                //@ assert *(&alloc) |-> ?alloc_val2;
                //@ std::alloc::Allocator_to_own(alloc_val2);
                return Err(e);
            }
        };
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let a = Arc::from_ptr_in(inner, alloc);
            //@ MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<std::mem::MaybeUninit<T>, A>(t, a.ptr, a.alloc, aid, arcinner_padded_layout(std::alloc::Layout::new::<T>()));
            Ok(a)
        }
    }

    /// Constructs a new `Arc` with uninitialized contents, with the memory
    /// being filled with `0` bytes, in the provided allocator, returning an error if allocation
    /// fails.
    ///
    /// See [`MaybeUninit::zeroed`][zeroed] for examples of correct and incorrect usage
    /// of this method.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let zero = Arc::<u32, _>::try_new_zeroed_in(System)?;
    /// let zero = unsafe { zero.assume_init() };
    ///
    /// assert_eq!(*zero, 0);
    /// # Ok::<(), std::alloc::AllocError>(())
    /// ```
    ///
    /// [zeroed]: mem::MaybeUninit::zeroed
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn try_new_zeroed_in(mut alloc: A) -> Result<Arc<mem::MaybeUninit<T>, A>, AllocError>
    //@ req thread_token(?t) &*& <A>.own(t, alloc);
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(a) => Arc_own::<std::mem::MaybeUninit<T>, A>(t, a),
            Result::Err(e) => <std::alloc::AllocError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<Arc<std::mem::MaybeUninit<T>, A>, std::alloc::AllocError>(_t, r);
    }
    @*/
    {
        //@ assert *(&alloc) |-> ?alloc_val;
        //@ std::alloc::open_Allocator_own(alloc_val);
        //@ assert std::alloc::Allocator(t, alloc_val, ?aid);
        //@ let alloc_ref = precreate_ref(&alloc);
        //@ let k_alloc = begin_lifetime();
        let inner_res;
        {
            //@ let_lft 'a = k_alloc;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
            // ignore-tidy-undocumented-unsafe
            inner_res = unsafe { Arc_try_alloc_uninit_in__VeriFast_wrapper::<T, &A>(&alloc, true) };
        }
        //@ end_lifetime(k_alloc);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        let inner = match inner_res {
            Ok(p) => p,
            Err(e) => {
                //@ assert *(&alloc) |-> ?alloc_val2;
                //@ std::alloc::Allocator_to_own(alloc_val2);
                return Err(e);
            }
        };
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let a = Arc::from_ptr_in(inner, alloc);
            //@ MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<std::mem::MaybeUninit<T>, A>(t, a.ptr, a.alloc, aid, arcinner_padded_layout(std::alloc::Layout::new::<T>()));
            Ok(a)
        }
    }
    /// Returns the inner value, if the `Arc` has exactly one strong reference.
    ///
    /// Otherwise, an [`Err`] is returned with the same `Arc` that was
    /// passed in.
    ///
    /// This will succeed even if there are outstanding weak references.
    ///
    /// It is strongly recommended to use [`Arc::into_inner`] instead if you don't
    /// keep the `Arc` in the [`Err`] case.
    /// Immediately dropping the [`Err`]-value, as the expression
    /// `Arc::try_unwrap(this).ok()` does, can cause the strong count to
    /// drop to zero and the inner value of the `Arc` to be dropped.
    /// For instance, if two threads execute such an expression in parallel,
    /// there is a race condition without the possibility of unsafety:
    /// The threads could first both check whether they own the last instance
    /// in `Arc::try_unwrap`, determine that they both do not, and then both
    /// discard and drop their instance in the call to [`ok`][`Result::ok`].
    /// In this scenario, the value inside the `Arc` is safely destroyed
    /// by exactly one of the threads, but neither thread will ever be able
    /// to use the value.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let x = Arc::new(3);
    /// assert_eq!(Arc::try_unwrap(x), Ok(3));
    ///
    /// let x = Arc::new(4);
    /// let _y = Arc::clone(&x);
    /// assert_eq!(*Arc::try_unwrap(x).unwrap_err(), 4);
    /// ```
    #[inline]
    #[stable(feature = "arc_unique", since = "1.4.0")]
    pub fn try_unwrap(mut this: Self) -> Result<T, Self>
    //@ req thread_token(?t) &*& Arc_own::<T, A>(t, this);
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(v) => <T>.own(t, v),
            Result::Err(a) => Arc_own::<T, A>(t, a),
        };
    @*/
    //@ on_unwind_ens thread_token(t);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<T, Arc<T, A>>(_t, r);
    }
    @*/
    {
        //@ open Arc_own::<T, A>(t, ?this_val);
        //@ assert [_]exists::<*ArcInner<T>>(?ptr) &*& std::alloc::Allocator(t, ?alloc_val, ?aid);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
        //@ open exists::<bool>(?exclusive);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        {
            /*@
            pred Pre() = [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                if exclusive {
                    [1/2]ghost_cell(ig, ModeExclusive) &*&
                    ((<T>.full_borrow_content)(ot, &(*ptr).data))()
                } else {
                    ticket(dlft_pred, sg, ?frac) &*& [frac]dlft_pred(sg, some(?dk)) &*&
                    [_](<T>.share)(dk, ot, &(*ptr).data)
                };
            pred PostOk(rv: usize) =
                [1/2]ghost_cell(img, 1) &*&
                ((<T>.full_borrow_content)(ot, &(*ptr).data))();
            pred PostErrAcq(rv: usize) = true;
            @*/
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_compare_exchange_ghop(&(*ptr).strong, 1, 0, Pre, PostOk, PostErrAcq)() {
                open Pre();
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                assert arc_atomic_cas::is_AtomicUsize_compare_exchange_op(?op, _, _, _, _, ?Q);
                if exclusive {
                    op();
                    assert Q(?rv);
                    match rv {
                        Result::Ok(v_ok) => {
                            merge_fractions ghost_cell::<arc_mode>(ig, _);
                            ghost_cell_mutate(ig, ModeDataOut);
                            ghost_cell_mutate(img, 1);
                            close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                            close_atomic_space(Marc);
                            close PostOk(v_ok);
                        }
                        Result::Err(v_err) => {}
                    }
                } else {
                    assert ticket(dlft_pred, sg, ?frac) &*& [frac]dlft_pred(sg, some(?dk_val));
                    counting_match_fraction(dlft_pred, sg);
                    op();
                    assert Q(?rv);
                    match rv {
                        Result::Ok(v_ok) => {
                            destroy_ticket(dlft_pred, sg);
                            stop_counting(dlft_pred, sg);
                            open dlft_pred(sg, some(dk_val));
                            assert shared_weak_lock(lg, sg, dk_val, ?locked);
                            open shared_weak_lock(lg, sg, dk_val, locked);
                            if locked {
                                merge_fractions ghost_cell::<option<lifetime_t>>(sg, _);
                                ghost_cell_fraction_info(sg);
                            } else {}
                            end_lifetime_m(dk_val);
                            borrow_end_m(dk_val, (<T>.full_borrow_content)(ot, &(*ptr).data));
                            ghost_cell_mutate(sg, none);
                            close dlft_pred(sg, none);
                            start_counting(dlft_pred, sg);
                            merge_fractions ghost_cell::<arc_mode>(ig, _);
                            ghost_cell_mutate(ig, ModeDataOut);
                            ghost_cell_mutate(img, 1);
                            close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                            close_atomic_space(Marc);
                            close PostOk(v_ok);
                        }
                        Result::Err(v_err) => {
                            close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                            close_atomic_space(Marc);
                            close Pre();
                            close PostErrAcq(v_err);
                        }
                    }
                }
            };
            @*/
            //@ close Pre();
            //@ let this_ref = precreate_ref(&this);
            //@ init_ref_readonly(this_ref, 1/2);
            //@ assert [?f_tr](*this_ref |-> _);
            //@ open_points_to(this_ref);
            let inner_ref = this.inner();
            //@ close_points_to(this_ref, f_tr);
            //@ end_ref_readonly(this_ref);
            //@ open_points_to(&this);
            let cas_res = inner_ref.strong.compare_exchange(1, 0, Relaxed, Relaxed); //~ignore_ref_creation
            let is_err = cas_res.is_err(); //~ignore_ref_creation
            /*@
            match cas_res {
                Result::Ok(v_res) => {}
                Result::Err(v_err_res) => {
                    open Pre();
                    arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostErrAcq, v_err_res));
                }
            }
            @*/
            if is_err {
                //@ close exists(exclusive);
                //@ close Arc_own::<T, A>(t, this_val);
                let err_res = Err(this);
                //@ close Arc_ptr_(&this, _);
                return err_res;
            }
            acquire!(this.inner().strong);
            /*@
            match cas_res {
                Result::Ok(v_res) => {
                    open arc_atomic_cas::app_usize(PostOk, v_res)();
                    open PostOk(v_res);
                }
                Result::Err(v_err_res) => {}
            }
            @*/
        }

        //@ open_full_borrow_content::<T>(ot, &(*ptr).data);
        //@ assert (*ptr).data |-> ?val;
        //@ if ot != t { produce_type_interp::<T>(); Send::send::<T>(ot, t, val); leak type_interp::<T>(); } else {}
        let md = ManuallyDrop::new(this);
        //@ close Arc_ptr_(&this, _);
        // SAFETY: Pointer is valid for reads, contains initialised memory,
        // and not dropped multiple times (we return it).
        //@ let ptr_ref = precreate_ref(&md.ptr);
        //@ init_ref_readonly(ptr_ref, 1/2);
        let inner_p = unsafe { NonNull_as_ref_ArcInner__VeriFast_wrapper(&md.ptr) };
        let elem: T = unsafe { ptr::read(&inner_p.data) }; //~ignore_ref_creation
        //@ close ArcInner_data(ptr, val);
        //@ end_ref_readonly(ptr_ref);
        //@ close [1/2]Arc_ptr(&md, _);
        // SAFETY: As above, but we explicitly drop the allocator only once
        // upon creating and dropping a weak pointer.
        //@ let alloc_ref = precreate_ref(&md.alloc);
        //@ init_ref_readonly(alloc_ref, 1/2);
        let alloc: A = unsafe { ptr::read(&md.alloc) }; // copy the allocator
        //@ end_ref_readonly(alloc_ref);
        //@ close [1/2]Arc_alloc(&md, _);

        // Make a weak pointer to clean up the implicit strong-weak reference
        let _weak = Weak { ptr: md.ptr, alloc };
        //@ close exists(true);
        //@ close Weak_own::<T, A>(t, _weak);

        Ok(elem)
    }

    /// Returns the inner value, if the `Arc` has exactly one strong reference.
    ///
    /// Otherwise, [`None`] is returned and the `Arc` is dropped.
    ///
    /// This will succeed even if there are outstanding weak references.
    ///
    /// If `Arc::into_inner` is called on every clone of this `Arc`,
    /// it is guaranteed that exactly one of the calls returns the inner value.
    /// This means in particular that the inner value is not dropped.
    ///
    /// [`Arc::try_unwrap`] is conceptually similar to `Arc::into_inner`, but it
    /// is meant for different use-cases. If used as a direct replacement
    /// for `Arc::into_inner` anyway, such as with the expression
    /// <code>[Arc::try_unwrap]\(this).[ok][Result::ok]()</code>, then it does
    /// **not** give the same guarantee as described in the previous paragraph.
    /// For more information, see the examples below and read the documentation
    /// of [`Arc::try_unwrap`].
    ///
    /// # Examples
    ///
    /// Minimal example demonstrating the guarantee that `Arc::into_inner` gives.
    /// ```ignore-wasm
    /// use std::sync::Arc;
    ///
    /// let x = Arc::new(3);
    /// let y = Arc::clone(&x);
    ///
    /// // Two threads calling `Arc::into_inner` on both clones of an `Arc`:
    /// let x_thread = std::thread::spawn(|| Arc::into_inner(x));
    /// let y_thread = std::thread::spawn(|| Arc::into_inner(y));
    ///
    /// let x_inner_value = x_thread.join().unwrap();
    /// let y_inner_value = y_thread.join().unwrap();
    ///
    /// // One of the threads is guaranteed to receive the inner value:
    /// assert!(matches!(
    ///     (x_inner_value, y_inner_value),
    ///     (None, Some(3)) | (Some(3), None)
    /// ));
    /// // The result could also be `(None, None)` if the threads called
    /// // `Arc::try_unwrap(x).ok()` and `Arc::try_unwrap(y).ok()` instead.
    /// ```
    ///
    /// A more practical example demonstrating the need for `Arc::into_inner`:
    /// ```ignore-wasm
    /// use std::sync::Arc;
    ///
    /// // Definition of a simple singly linked list using `Arc`:
    /// #[derive(Clone)]
    /// struct LinkedList<T>(Option<Arc<Node<T>>>);
    /// struct Node<T>(T, Option<Arc<Node<T>>>);
    ///
    /// // Dropping a long `LinkedList<T>` relying on the destructor of `Arc`
    /// // can cause a stack overflow. To prevent this, we can provide a
    /// // manual `Drop` implementation that does the destruction in a loop:
    /// impl<T> Drop for LinkedList<T> {
    ///     fn drop(&mut self) {
    ///         let mut link = self.0.take();
    ///         while let Some(arc_node) = link.take() {
    ///             if let Some(Node(_value, next)) = Arc::into_inner(arc_node) {
    ///                 link = next;
    ///             }
    ///         }
    ///     }
    /// }
    ///
    /// // Implementation of `new` and `push` omitted
    /// impl<T> LinkedList<T> {
    ///     /* ... */
    /// #   fn new() -> Self {
    /// #       LinkedList(None)
    /// #   }
    /// #   fn push(&mut self, x: T) {
    /// #       self.0 = Some(Arc::new(Node(x, self.0.take())));
    /// #   }
    /// }
    ///
    /// // The following code could have still caused a stack overflow
    /// // despite the manual `Drop` impl if that `Drop` impl had used
    /// // `Arc::try_unwrap(arc).ok()` instead of `Arc::into_inner(arc)`.
    ///
    /// // Create a long list and clone it
    /// let mut x = LinkedList::new();
    /// let size = 100000;
    /// # let size = if cfg!(miri) { 100 } else { size };
    /// for i in 0..size {
    ///     x.push(i); // Adds i to the front of x
    /// }
    /// let y = x.clone();
    ///
    /// // Drop the clones in parallel
    /// let x_thread = std::thread::spawn(|| drop(x));
    /// let y_thread = std::thread::spawn(|| drop(y));
    /// x_thread.join().unwrap();
    /// y_thread.join().unwrap();
    /// ```
    #[inline]
    #[stable(feature = "arc_into_inner", since = "1.70.0")]
    pub fn into_inner(this: Self) -> Option<T>
    //@ req thread_token(?t) &*& Arc_own::<T, A>(t, this);
    //@ ens thread_token(t) &*& <std::option::Option<T>>.own(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ open Arc_own::<T, A>(t, ?this_val);
        //@ assert [_]exists::<*ArcInner<T>>(?ptr) &*& std::alloc::Allocator(t, ?alloc_val, ?aid);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
        //@ open exists::<bool>(?exclusive);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        // Make sure that the ordinary `Drop` implementation isn’t called as well
        let mut md = mem::ManuallyDrop::new(this);

        // Following the implementation of `drop` and `drop_slow`
        {
            /*@
            pred Pre() = [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                if exclusive {
                    [1/2]ghost_cell(ig, ModeExclusive) &*&
                    ((<T>.full_borrow_content)(ot, &(*ptr).data))()
                } else {
                    ticket(dlft_pred, sg, ?frac) &*& [frac]dlft_pred(sg, some(?dk))
                };
            pred Post(rv: usize) = if rv == 1 {
                    [1/2]ghost_cell(img, 1) &*&
                    ((<T>.full_borrow_content)(ot, &(*ptr).data))()
                } else { true };
            @*/
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_fetch_sub_ghop(&(*ptr).strong, 1, Pre, Post)() {
                open Pre();
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                assert arc_atomic_cas::is_AtomicUsize_fetch_sub_op(?op, _, _, _, ?Q);
                if exclusive {
                    mod_eq_minus_one(1, usize::MAX);
                    op();
                    assert Q(?rv);
                    merge_fractions ghost_cell::<arc_mode>(ig, _);
                    ghost_cell_mutate(ig, ModeDataOut);
                    ghost_cell_mutate(img, 1);
                } else {
                    assert ticket(dlft_pred, sg, ?frac) &*& [frac]dlft_pred(sg, some(?dk));
                    counting_match_fraction(dlft_pred, sg);
                    assert arc_atomic_cas::AtomicUsize(&(*ptr).strong, ?v0);
                    destroy_ticket(dlft_pred, sg);
                    mod_eq_minus_one(v0, usize::MAX);
                    op();
                    assert Q(?rv);
                    if rv == 1 {
                        stop_counting(dlft_pred, sg);
                        open dlft_pred(sg, some(dk));
                        assert shared_weak_lock(lg, sg, dk, ?locked);
                        open shared_weak_lock(lg, sg, dk, locked);
                        if locked {
                            merge_fractions ghost_cell::<option<lifetime_t>>(sg, _);
                            ghost_cell_fraction_info(sg);
                        } else {}
                        end_lifetime_m(dk);
                        borrow_end_m(dk, (<T>.full_borrow_content)(ot, &(*ptr).data));
                        ghost_cell_mutate(sg, none);
                        close dlft_pred(sg, none);
                        start_counting(dlft_pred, sg);
                        merge_fractions ghost_cell::<arc_mode>(ig, _);
                        ghost_cell_mutate(ig, ModeDataOut);
                        ghost_cell_mutate(img, 1);
                    } else {}
                }
                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                close_atomic_space(Marc);
                assert Q(?res_r);
                close Post(res_r);
            };
            @*/
            //@ close Pre();
            //@ close_points_to(&md);
            //@ let md_ref = precreate_ref(&md as *Arc<T, A>);
            //@ init_ref_readonly(md_ref, 1/2);
            //@ open_points_to(md_ref);
            let inner_ref = Self::inner(&*md);
            //@ close_points_to(md_ref, 1/2);
            //@ end_ref_readonly(md_ref);
            //@ open_points_to(&md);
            let old_strong = inner_ref.strong.fetch_sub(1, Release); //~ignore_ref_creation
            if old_strong != 1 {
                //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(Post, old_strong));
                // Note: upstream `into_inner` wraps `this` in `ManuallyDrop` and returns early here
                // without dropping `this.alloc` (memory-safe leak in Rust).
                //@ leak std::alloc::Allocator(t, _, aid);
                //@ close std::option::Option_own::<T>(t, std::option::Option::None);
                return None;
            }
            acquire!(md.inner().strong);
            //@ open arc_atomic_cas::app_usize(Post, old_strong)();
            //@ open Post(old_strong);
        }

        //@ if ot != t { open_full_borrow_content::<T>(ot, &(*ptr).data); assert (*ptr).data |-> ?v0; produce_type_interp::<T>(); Send::send::<T>(ot, t, v0); leak type_interp::<T>(); close_full_borrow_content::<T>(t, &(*ptr).data); } else {}
        // SAFETY: This mirrors the line
        //
        //     unsafe { ptr::drop_in_place(Self::get_mut_unchecked(self)) };
        //
        // in `drop_slow`. Instead of dropping the value behind the pointer,
        // it is read and eventually returned; `ptr::read` has the same
        // safety conditions as `ptr::drop_in_place`.
        //@ close exists(t);
        let data_ref = unsafe { Self::get_mut_unchecked(&mut md) }; //~ignore_ref_creation
        //@ open_full_borrow_content::<T>(t, data_ref);
        //@ assert (*ptr).data |-> ?val;
        let inner = unsafe { ptr::read(data_ref) };
        //@ close ArcInner_data(ptr, val);
        // SAFETY: Pointer is valid for reads.
        //@ close_points_to(&md);
        //@ let md_ref2 = precreate_ref(&md as *Arc<T, A>);
        //@ init_ref_readonly(md_ref2, 1/2);
        //@ open_points_to(md_ref2);
        //@ let alloc_ref = precreate_ref(&(*md_ref2).alloc);
        //@ init_ref_readonly(alloc_ref, 1/2);
        let alloc = unsafe { ptr::read(&md.alloc) };
        //@ end_ref_readonly(alloc_ref);
        //@ close_points_to(md_ref2, 1/2);
        //@ end_ref_readonly(md_ref2);
        //@ let md_ref3 = precreate_ref(&md as *Arc<T, A>);
        //@ init_ref_readonly(md_ref3, 1/2);
        //@ open_points_to(md_ref3);
        let w = Weak { ptr: md.ptr, alloc };
        //@ close_points_to(md_ref3, 1/2);
        //@ end_ref_readonly(md_ref3);
        //@ open_points_to(&md);
        //@ close exists(true);
        //@ close Weak_own::<T, A>(t, w);
        drop(w);

        let ret = Some(inner);
        //@ close std::option::Option_own::<T>(t, ret);
        ret
    }

    /// Maps the value in an `Arc`, reusing the allocation if possible.
    ///
    /// `f` is called on a reference to the value in the `Arc`, and the result is returned, also in
    /// an `Arc`.
    ///
    /// Note: this is an associated function, which means that you have
    /// to call it as `Arc::map(a, f)` instead of `r.map(a)`. This
    /// is so that there is no conflict with a method on the inner type.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let r = Arc::new(7);
    /// let new = Arc::map(r, |i| i + 7);
    /// assert_eq!(*new, 14);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "smart_pointer_map", since = "1.100.0")]
    pub fn map<U>(this: Self, f: impl FnOnce(&T) -> U) -> Arc<U, A> {
        if size_of::<T>() == size_of::<U>()
            && align_of::<T>() == align_of::<U>()
            && Arc::is_unique(&this)
        {
            // ignore-tidy-undocumented-unsafe
            unsafe {
                let (ptr, alloc) = Arc::into_raw_with_allocator(this);
                let value = ptr.read();
                let mut allocation = Arc::from_raw_in(ptr.cast::<mem::MaybeUninit<U>>(), alloc);

                Arc::get_mut_unchecked(&mut allocation).write(f(&value));
                allocation.assume_init()
            }
        } else {
            let output = f(&*this);
            let (ptr, alloc) = Arc::into_raw_with_allocator(this);
            // ignore-tidy-undocumented-unsafe
            unsafe { Arc::decrement_strong_count_in(ptr, &alloc) }

            Arc::new_in(output, alloc)
        }
    }

    /// Attempts to map the value in an `Arc`, reusing the allocation if possible.
    ///
    /// `f` is called on a reference to the value in the `Arc`, and if the operation succeeds, the
    /// result is returned, also in an `Arc`.
    ///
    /// Note: this is an associated function, which means that you have
    /// to call it as `Arc::try_map(a, f)` instead of `a.try_map(f)`. This
    /// is so that there is no conflict with a method on the inner type.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(smart_pointer_try_map)]
    ///
    /// use std::sync::Arc;
    ///
    /// let b = Arc::new(7);
    /// let new = Arc::try_map(b, |&i| u32::try_from(i)).unwrap();
    /// assert_eq!(*new, 7);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "smart_pointer_try_map", issue = "144419")]
    pub fn try_map<R>(
        this: Self,
        f: impl FnOnce(&T) -> R,
    ) -> <R::Residual as Residual<Arc<R::Output, A>>>::TryType
    where
        R: Try,
        R::Residual: Residual<Arc<R::Output, A>>,
    {
        if size_of::<T>() == size_of::<R::Output>()
            && align_of::<T>() == align_of::<R::Output>()
            && Arc::is_unique(&this)
        {
            // ignore-tidy-undocumented-unsafe
            unsafe {
                let (ptr, alloc) = Arc::into_raw_with_allocator(this);
                let value = ptr.read();
                let mut allocation =
                    Arc::from_raw_in(ptr.cast::<mem::MaybeUninit<R::Output>>(), alloc);

                Arc::get_mut_unchecked(&mut allocation).write(f(&value)?);
                try { allocation.assume_init() }
            }
        } else {
            let output = f(&*this)?;
            let (ptr, alloc) = Arc::into_raw_with_allocator(this);
            // ignore-tidy-undocumented-unsafe
            unsafe { Arc::decrement_strong_count_in(ptr, &alloc) }

            try { Arc::new_in(output, alloc) }
        }
    }
}

impl<T> Arc<[T]> {
    /// Constructs a new atomically reference-counted slice with uninitialized contents.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let mut values = Arc::<[u32]>::new_uninit_slice(3);
    ///
    /// // Deferred initialization:
    /// let data = Arc::get_mut(&mut values).unwrap();
    /// data[0].write(1);
    /// data[1].write(2);
    /// data[2].write(3);
    ///
    /// let values = unsafe { values.assume_init() };
    ///
    /// assert_eq!(*values, [1, 2, 3])
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "new_uninit", since = "1.82.0")]
    #[must_use]
    pub fn new_uninit_slice(len: usize) -> Arc<[mem::MaybeUninit<T>]>
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& Arc_own::<[std::mem::MaybeUninit<T>], std::alloc::Global>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let a = Arc::from_ptr(Arc::allocate_for_slice(len));
            //@ Slice_MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<[std::mem::MaybeUninit<T>], std::alloc::Global>(t, a.ptr, a.alloc, std::alloc::Global_alloc_id, arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<std::mem::MaybeUninit<T>>(), std::mem::align_of::<std::mem::MaybeUninit<T>>())));
            a
        }
    }

    /// Constructs a new atomically reference-counted slice with uninitialized contents, with the memory being
    /// filled with `0` bytes.
    ///
    /// See [`MaybeUninit::zeroed`][zeroed] for examples of correct and
    /// incorrect usage of this method.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let values = Arc::<[u32]>::new_zeroed_slice(3);
    /// let values = unsafe { values.assume_init() };
    ///
    /// assert_eq!(*values, [0, 0, 0])
    /// ```
    ///
    /// [zeroed]: mem::MaybeUninit::zeroed
    #[cfg(not(no_global_oom_handling))]
    #[inline]
    #[stable(feature = "new_zeroed_alloc", since = "1.92.0")]
    #[must_use]
    pub fn new_zeroed_slice(len: usize) -> Arc<[mem::MaybeUninit<T>]>
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& Arc_own::<[std::mem::MaybeUninit<T>], std::alloc::Global>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let inner = Arc_alloc_slice_in__VeriFast_wrapper::<mem::MaybeUninit<T>, Global>(len, Global, true);
            let a = Arc::from_ptr(inner);
            //@ Slice_MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<[std::mem::MaybeUninit<T>], std::alloc::Global>(t, a.ptr, a.alloc, std::alloc::Global_alloc_id, arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<std::mem::MaybeUninit<T>>(), std::mem::align_of::<std::mem::MaybeUninit<T>>())));
            a
        }
    }
}

impl<T, A: Allocator> Arc<[T], A> {
    /// Constructs a new atomically reference-counted slice with uninitialized contents in the
    /// provided allocator.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(get_mut_unchecked)]
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let mut values = Arc::<[u32], _>::new_uninit_slice_in(3, System);
    ///
    /// let values = unsafe {
    ///     // Deferred initialization:
    ///     Arc::get_mut_unchecked(&mut values)[0].as_mut_ptr().write(1);
    ///     Arc::get_mut_unchecked(&mut values)[1].as_mut_ptr().write(2);
    ///     Arc::get_mut_unchecked(&mut values)[2].as_mut_ptr().write(3);
    ///
    ///     values.assume_init()
    /// };
    ///
    /// assert_eq!(*values, [1, 2, 3])
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn new_uninit_slice_in(len: usize, mut alloc: A) -> Arc<[mem::MaybeUninit<T>], A>
    //@ req thread_token(?t) &*& <A>.own(t, alloc);
    //@ ens thread_token(t) &*& Arc_own::<[std::mem::MaybeUninit<T>], A>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ assert *(&alloc) |-> ?alloc_val;
        //@ std::alloc::open_Allocator_own(alloc_val);
        //@ assert std::alloc::Allocator(t, alloc_val, ?aid);
        //@ let alloc_ref = precreate_ref(&alloc);
        //@ let k_alloc = begin_lifetime();
        let inner;
        {
            //@ let_lft 'a = k_alloc;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
            // ignore-tidy-undocumented-unsafe
            inner = unsafe { Arc::allocate_for_slice_in/*@::<std::mem::MaybeUninit<T>, A, 'a>@*/(len, &alloc) };
        }
        //@ end_lifetime(k_alloc);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let a = Arc::from_ptr_in(inner, alloc);
            //@ Slice_MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<[std::mem::MaybeUninit<T>], A>(t, a.ptr, a.alloc, aid, arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<std::mem::MaybeUninit<T>>(), std::mem::align_of::<std::mem::MaybeUninit<T>>())));
            a
        }
    }

    /// Constructs a new atomically reference-counted slice with uninitialized contents, with the memory being
    /// filled with `0` bytes, in the provided allocator.
    ///
    /// See [`MaybeUninit::zeroed`][zeroed] for examples of correct and
    /// incorrect usage of this method.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let values = Arc::<[u32], _>::new_zeroed_slice_in(3, System);
    /// let values = unsafe { values.assume_init() };
    ///
    /// assert_eq!(*values, [0, 0, 0])
    /// ```
    ///
    /// [zeroed]: mem::MaybeUninit::zeroed
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn new_zeroed_slice_in(len: usize, mut alloc: A) -> Arc<[mem::MaybeUninit<T>], A>
    //@ req thread_token(?t) &*& <A>.own(t, alloc);
    //@ ens thread_token(t) &*& Arc_own::<[std::mem::MaybeUninit<T>], A>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ assert *(&alloc) |-> ?alloc_val;
        //@ std::alloc::open_Allocator_own(alloc_val);
        //@ assert std::alloc::Allocator(t, alloc_val, ?aid);
        //@ let alloc_ref = precreate_ref(&alloc);
        //@ let k_alloc = begin_lifetime();
        let inner;
        {
            //@ let_lft 'a = k_alloc;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
            // ignore-tidy-undocumented-unsafe
            inner = unsafe { Arc_alloc_slice_in__VeriFast_wrapper::<mem::MaybeUninit<T>, &A>(len, &alloc, true) };
        }
        //@ end_lifetime(k_alloc);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let a = Arc::from_ptr_in(inner, alloc);
            //@ Slice_MaybeUninit_uninit_to_fbc::<T>(t, &(*a.ptr.as_ptr()).data);
            //@ init_Arc_from_raw_parts_in::<[std::mem::MaybeUninit<T>], A>(t, a.ptr, a.alloc, aid, arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<std::mem::MaybeUninit<T>>(), std::mem::align_of::<std::mem::MaybeUninit<T>>())));
            a
        }
    }

    /// Converts the reference-counted slice into a reference-counted array.
    ///
    /// This operation does not reallocate; the underlying array of the slice is simply reinterpreted as an array type.
    ///
    /// # Errors
    ///
    /// Returns the original `Arc<[T]>` in the `Err` variant if `self.len()` does not equal `N`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(alloc_slice_into_array)]
    /// use std::sync::Arc;
    ///
    /// let arc_slice: Arc<[i32]> = Arc::new([1, 2, 3]);
    ///
    /// let arc_array: Arc<[i32; 3]> = arc_slice.into_array().unwrap();
    /// ```
    #[unstable(feature = "alloc_slice_into_array", issue = "148082")]
    #[inline]
    pub fn into_array<const N: usize>(self) -> Result<Arc<[T; N], A>, Self> {
        if self.len() == N {
            let (ptr, alloc) = Self::into_raw_with_allocator(self);
            let ptr = ptr as *const [T; N];

            // SAFETY: The underlying array of a slice has the exact same layout as an actual array `[T; N]` if `N` is equal to the slice's length.
            let me = unsafe { Arc::from_raw_in(ptr, alloc) };
            Ok(me)
        } else {
            Err(self)
        }
    }
}

impl<T, A: Allocator> Arc<mem::MaybeUninit<T>, A> {
    /// Converts to `Arc<T>`.
    ///
    /// # Safety
    ///
    /// As with [`MaybeUninit::assume_init`],
    /// it is up to the caller to guarantee that the inner value
    /// really is in an initialized state.
    /// Calling this when the content is not yet fully initialized
    /// causes immediate undefined behavior.
    ///
    /// [`MaybeUninit::assume_init`]: mem::MaybeUninit::assume_init
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let mut five = Arc::<u32>::new_uninit();
    ///
    /// // Deferred initialization:
    /// Arc::get_mut(&mut five).unwrap().write(5);
    ///
    /// let five = unsafe { five.assume_init() };
    ///
    /// assert_eq!(*five, 5)
    /// ```
    #[stable(feature = "new_uninit", since = "1.82.0")]
    #[must_use = "`self` will be dropped if the result is not used"]
    #[inline]
    pub unsafe fn assume_init(self) -> Arc<T, A>
    //@ req Arc_own::<T, A>(?t, Arc::<T, A> { ptr: std::ptr::NonNull::new(self.ptr.as_ptr() as *ArcInner<T>), alloc: self.alloc });
    //@ ens Arc_own::<T, A>(t, result) &*& result.ptr.as_ptr() == self.ptr.as_ptr() as *ArcInner<T> && result.alloc == self.alloc;
    //@ on_unwind_ens false;
    {
        let (ptr, alloc) = Arc::into_inner_with_allocator(self);
        //@ std::ptr::NonNull_Sized_as_ptr(ptr);
        // ignore-tidy-undocumented-unsafe
        unsafe { Arc::from_inner_in(ptr.cast(), alloc) }
    }
}

impl<T: ?Sized + CloneToUninit> Arc<T> {
    /// Constructs a new `Arc<T>` with a clone of `value`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(clone_from_ref)]
    /// use std::sync::Arc;
    ///
    /// let hello: Arc<str> = Arc::clone_from_ref("hello");
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "clone_from_ref", issue = "149075")]
    pub fn clone_from_ref(value: &T) -> Arc<T> {
        Arc::clone_from_ref_in(value, Global)
    }

    /// Constructs a new `Arc<T>` with a clone of `value`, returning an error if allocation fails
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(clone_from_ref)]
    /// use std::sync::Arc;
    ///
    /// let hello: Arc<str> = Arc::try_clone_from_ref("hello")?;
    /// # Ok::<(), std::alloc::AllocError>(())
    /// ```
    #[unstable(feature = "clone_from_ref", issue = "149075")]
    //#[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn try_clone_from_ref(value: &T) -> Result<Arc<T>, AllocError> {
        Arc::try_clone_from_ref_in(value, Global)
    }
}

impl<T: ?Sized + CloneToUninit, A: Allocator> Arc<T, A> {
    /// Constructs a new `Arc<T>` with a clone of `value` in the provided allocator.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(clone_from_ref)]
    /// #![feature(allocator_ext)]
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let hello: Arc<str, System> = Arc::clone_from_ref_in("hello", System);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "clone_from_ref", issue = "149075")]
    //#[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn clone_from_ref_in(value: &T, alloc: A) -> Arc<T, A> {
        // `in_progress` drops the allocation if we panic before finishing initializing it.
        let mut in_progress: UniqueArcUninit<T, A> = UniqueArcUninit::new(value, alloc);

        // Initialize with clone of value.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            // Clone. If the clone panics, `in_progress` will be dropped and clean up.
            value.clone_to_uninit(in_progress.data_ptr().cast());
            // Cast type of pointer, now that it is initialized.
            in_progress.into_arc()
        }
    }

    /// Constructs a new `Arc<T>` with a clone of `value` in the provided allocator, returning an error if allocation fails
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(clone_from_ref)]
    /// #![feature(allocator_ext)]
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let hello: Arc<str, System> = Arc::try_clone_from_ref_in("hello", System)?;
    /// # Ok::<(), std::alloc::AllocError>(())
    /// ```
    #[unstable(feature = "clone_from_ref", issue = "149075")]
    //#[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn try_clone_from_ref_in(value: &T, alloc: A) -> Result<Arc<T, A>, AllocError> {
        // `in_progress` drops the allocation if we panic before finishing initializing it.
        let mut in_progress: UniqueArcUninit<T, A> = UniqueArcUninit::try_new(value, alloc)?;

        // Initialize with clone of value.
        // ignore-tidy-undocumented-unsafe
        let initialized_clone = unsafe {
            // Clone. If the clone panics, `in_progress` will be dropped and clean up.
            value.clone_to_uninit(in_progress.data_ptr().cast());
            // Cast type of pointer, now that it is initialized.
            in_progress.into_arc()
        };

        Ok(initialized_clone)
    }
}

impl<T, A: Allocator> Arc<[mem::MaybeUninit<T>], A> {
    /// Converts to `Arc<[T]>`.
    ///
    /// # Safety
    ///
    /// As with [`MaybeUninit::assume_init`],
    /// it is up to the caller to guarantee that the inner value
    /// really is in an initialized state.
    /// Calling this when the content is not yet fully initialized
    /// causes immediate undefined behavior.
    ///
    /// [`MaybeUninit::assume_init`]: mem::MaybeUninit::assume_init
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let mut values = Arc::<[u32]>::new_uninit_slice(3);
    ///
    /// // Deferred initialization:
    /// let data = Arc::get_mut(&mut values).unwrap();
    /// data[0].write(1);
    /// data[1].write(2);
    /// data[2].write(3);
    ///
    /// let values = unsafe { values.assume_init() };
    ///
    /// assert_eq!(*values, [1, 2, 3])
    /// ```
    #[stable(feature = "new_uninit", since = "1.82.0")]
    #[must_use = "`self` will be dropped if the result is not used"]
    #[inline]
    pub unsafe fn assume_init(self) -> Arc<[T], A>
    //@ req Arc_own::<[T], A>(?t, Arc::<[T], A> { ptr: std::ptr::NonNull::new(self.ptr.as_ptr() as *ArcInner<[T]>), alloc: self.alloc });
    //@ ens Arc_own::<[T], A>(t, result) &*& result.ptr.as_ptr() == self.ptr.as_ptr() as *ArcInner<[T]> && result.alloc == self.alloc;
    //@ on_unwind_ens false;
    {
        let (ptr, alloc) = Arc::into_inner_with_allocator(self);
        // SAFETY: Upheld by caller.
        unsafe { Arc::from_ptr_in(NonNull_as_ptr__VeriFast_wrapper(ptr) as _, alloc) }
    }
}

impl<T: ?Sized> Arc<T> {
    /// Constructs an `Arc<T>` from a raw pointer.
    ///
    /// The raw pointer must have been previously returned by a call to
    /// [`Arc<U>::into_raw`][into_raw] or [`Arc<U>::into_raw_with_allocator`][into_raw_with_allocator].
    ///
    /// # Safety
    ///
    /// * Creating a `Arc<T>` from a pointer other than one returned from
    ///   [`Arc<U>::into_raw`][into_raw] or [`Arc<U>::into_raw_with_allocator`][into_raw_with_allocator]
    ///   is undefined behavior.
    /// * If `U` is sized, it must have the same size and alignment as `T`. This
    ///   is trivially true if `U` is `T`.
    /// * If `U` is unsized, its data pointer must have the same size and
    ///   alignment as `T`. This is trivially true if `Arc<U>` was constructed
    ///   through `Arc<T>` and then converted to `Arc<U>` through an [unsized
    ///   coercion].
    /// * Note that if `U` or `U`'s data pointer is not `T` but has the same size
    ///   and alignment, this is basically like transmuting references of
    ///   different types. See [`mem::transmute`][transmute] for more information
    ///   on what restrictions apply in this case.
    /// * The raw pointer must point to a block of memory allocated by the global allocator.
    /// * The user of `from_raw` has to make sure a specific value of `T` is only
    ///   dropped once.
    ///
    /// This function is unsafe because improper use may lead to memory unsafety,
    /// even if the returned `Arc<T>` is never accessed.
    ///
    /// [into_raw]: Arc::into_raw
    /// [into_raw_with_allocator]: Arc::into_raw_with_allocator
    /// [transmute]: core::mem::transmute
    /// [unsized coercion]: https://doc.rust-lang.org/reference/type-coercions.html#unsized-coercions
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let x = Arc::new("hello".to_owned());
    /// let x_ptr = Arc::into_raw(x);
    ///
    /// unsafe {
    ///     // Convert back to an `Arc` to prevent leak.
    ///     let x = Arc::from_raw(x_ptr);
    ///     assert_eq!(&*x, "hello");
    ///
    ///     // Further calls to `Arc::from_raw(x_ptr)` would be memory-unsafe.
    /// }
    ///
    /// // The memory was freed when `x` went out of scope above, so `x_ptr` is now dangling!
    /// ```
    ///
    /// Convert a slice back into its original array:
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let x: Arc<[u32]> = Arc::new([1, 2, 3]);
    /// let x_ptr: *const [u32] = Arc::into_raw(x);
    ///
    /// unsafe {
    ///     let x: Arc<[u32; 3]> = Arc::from_raw(x_ptr.cast::<[u32; 3]>());
    ///     assert_eq!(&*x, &[1, 2, 3]);
    /// }
    /// ```
    #[inline]
    #[stable(feature = "rc_raw", since = "1.17.0")]
    pub unsafe fn from_raw(ptr: *const T) -> Self
    //@ req Arc_raw_own::<T>(?t, ptr, std::alloc::Global_alloc_id);
    //@ ens Arc_own::<T, std::alloc::Global>(t, result) &*& result.ptr.as_ptr() == (ptr_add(ptr as pointer, -arc_data_offset(std::mem::align_of_val(ptr))) as *T) as *ArcInner<T> && result.alloc == std::alloc::Global {};
    //@ on_unwind_ens false;
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // SAFETY: Upheld by caller.
        let r = unsafe { Arc::from_raw_in(ptr, Global) };
        //@ Arc_own_in_to_own::<T, std::alloc::Global>(t, r, std::alloc::Global_alloc_id);
        r
    }

    /// Consumes the `Arc`, returning the wrapped pointer.
    ///
    /// To avoid a memory leak the pointer must be converted back to an `Arc` using
    /// [`Arc::from_raw`].
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let x = Arc::new("hello".to_owned());
    /// let x_ptr = Arc::into_raw(x);
    /// assert_eq!(unsafe { &*x_ptr }, "hello");
    /// # // Prevent leaks for Miri.
    /// # drop(unsafe { Arc::from_raw(x_ptr) });
    /// ```
    #[must_use = "losing the pointer will leak memory"]
    #[stable(feature = "rc_raw", since = "1.17.0")]
    #[lint::never_returns_null_ptr]
    pub fn into_raw(this: Self) -> *const T
    //@ req pointer_within_limits(&(*this.ptr.as_ptr()).data) == true;
    //@ ens result == &(*this.ptr.as_ptr()).data;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <Arc<T, std::alloc::Global>>.own(_t, this);
        assert [_]exists::<*ArcInner<T>>(?ptr) &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        open exists::<bool>(?ex);
        if ex { leak [1/2]ghost_cell(ig, ModeExclusive) &*& ((<T>.full_borrow_content)(ot, &(*ptr).data))(); }
        else { leak ticket(dlft_pred, sg, ?f) &*& [f]dlft_pred(sg, some(_)); }
        leak std::alloc::Allocator(_t, this.alloc, aid);
        call();
    }
    @*/
    {
        let mut me = ManuallyDrop::new(this);
        //@ close_points_to(&me.alloc);
        //@ close Arc_alloc(&me, std::alloc::Global {});
        //@ close_points_to(&me);
        //@ let me_ref = precreate_ref(&me as *Arc<T, std::alloc::Global>);
        //@ init_ref_readonly(me_ref, 1/2);
        //@ open_points_to(me_ref);
        let r = Self::as_ptr(&*me);
        //@ close_points_to(me_ref, 1/2);
        //@ end_ref_readonly(me_ref);
        //@ open_points_to(&me);
        //@ open Arc_alloc(&me, _);
        //@ open_points_to(&me.alloc);
        r
    }

    /// Increments the strong reference count on the `Arc<T>` associated with the
    /// provided pointer by one.
    ///
    /// # Safety
    ///
    /// The pointer must have been obtained through `Arc::into_raw` and must satisfy the
    /// same layout requirements specified in [`Arc::from_raw_in`][from_raw_in].
    /// The associated `Arc` instance must be valid (i.e. the strong count must be at
    /// least 1) for the duration of this method, and `ptr` must point to a block of memory
    /// allocated by the global allocator.
    ///
    /// [from_raw_in]: Arc::from_raw_in
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    ///
    /// unsafe {
    ///     let ptr = Arc::into_raw(five);
    ///     Arc::increment_strong_count(ptr);
    ///
    ///     // This assertion is deterministic because we haven't shared
    ///     // the `Arc` between threads.
    ///     let five = Arc::from_raw(ptr);
    ///     assert_eq!(2, Arc::strong_count(&five));
    /// #   // Prevent leaks for Miri.
    /// #   Arc::decrement_strong_count(ptr);
    /// }
    /// ```
    #[inline]
    #[stable(feature = "arc_mutate_strong_count", since = "1.51.0")]
    pub unsafe fn increment_strong_count(ptr: *const T)
    //@ req thread_token(?t) &*& Arc_raw_own::<T>(t, ptr, std::alloc::Global_alloc_id);
    //@ ens thread_token(t) &*& Arc_raw_own::<T>(t, ptr, std::alloc::Global_alloc_id) &*& Arc_raw_own::<T>(t, ptr, std::alloc::Global_alloc_id);
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // SAFETY: Upheld by caller.
        unsafe { Arc::increment_strong_count_in(ptr, Global) }
    }

    /// Decrements the strong reference count on the `Arc<T>` associated with the
    /// provided pointer by one.
    ///
    /// # Safety
    ///
    /// The pointer must have been obtained through `Arc::into_raw` and must satisfy the
    /// same layout requirements specified in [`Arc::from_raw_in`][from_raw_in].
    /// The associated `Arc` instance must be valid (i.e. the strong count must be at
    /// least 1) when invoking this method, and `ptr` must point to a block of memory
    /// allocated by the global allocator. This method can be used to release the final
    /// `Arc` and backing storage, but **should not** be called after the final `Arc` has been
    /// released.
    ///
    /// [from_raw_in]: Arc::from_raw_in
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    ///
    /// unsafe {
    ///     let ptr = Arc::into_raw(five);
    ///     Arc::increment_strong_count(ptr);
    ///
    ///     // Those assertions are deterministic because we haven't shared
    ///     // the `Arc` between threads.
    ///     let five = Arc::from_raw(ptr);
    ///     assert_eq!(2, Arc::strong_count(&five));
    ///     Arc::decrement_strong_count(ptr);
    ///     assert_eq!(1, Arc::strong_count(&five));
    /// }
    /// ```
    #[inline]
    #[stable(feature = "arc_mutate_strong_count", since = "1.51.0")]
    pub unsafe fn decrement_strong_count(ptr: *const T)
    //@ req thread_token(?t) &*& Arc_raw_own::<T>(t, ptr, std::alloc::Global_alloc_id);
    //@ ens thread_token(t);
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // SAFETY: Upheld by caller.
        unsafe { Arc::decrement_strong_count_in(ptr, Global) }
    }

    /// Gets the number of strong (`Arc`) pointers to the allocation behind the given raw
    /// pointer.
    ///
    /// This method does not consume or drop the `Arc` behind this pointer.
    ///
    /// # Safety
    ///
    /// The pointer must point to (and have valid metadata for) the value inside a live `Arc`
    /// allocation, such as a pointer returned by [`Arc::into_raw`],
    /// [`Arc::into_raw_with_allocator`], or [`Arc::as_ptr`].
    /// `T` must have the same alignment as that value.
    /// The associated `Arc` instance must be valid (i.e. the strong count must be at
    /// least 1) for the duration of this method.
    ///
    /// Using this method correctly also requires extra care: another thread can change the
    /// strong count at any time, including between calling this method and acting on the
    /// result.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(arc_raw_get_strong)]
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    /// let _also_five = Arc::clone(&five);
    /// let ptr = Arc::into_raw(five);
    ///
    /// unsafe {
    ///     // This assertion is deterministic because we haven't shared
    ///     // the `Arc` between threads.
    ///     assert_eq!(2, Arc::strong_count_from_raw(ptr));
    ///
    ///     // Convert back to an `Arc` to avoid leaking memory.
    ///     let five = Arc::from_raw(ptr);
    ///     assert_eq!(2, Arc::strong_count(&five));
    /// }
    /// ```
    #[inline]
    #[must_use]
    #[unstable(feature = "arc_raw_get_strong", issue = "157021")]
    pub unsafe fn strong_count_from_raw(ptr: *const T) -> usize {
        // SAFETY: Upheld by caller.
        let offset = unsafe { data_offset(ptr) };
        // Reverse the offset to find the original ArcInner.
        // SAFETY: Caller ensures this pointer was to an `Arc` allocation,
        // so offsetting must be inbounds.
        let arc_ptr = unsafe { ptr.byte_sub(offset) as *mut ArcInner<T> };
        // SAFETY: Per the above, an `ArcInner` is stored here.
        unsafe { (*arc_ptr).strong.load(Relaxed) }
    }
}

impl<T: ?Sized, A: Allocator> Arc<T, A> {
    /// Returns a reference to the underlying allocator.
    ///
    /// Note: this is an associated function, which means that you have
    /// to call it as `Arc::allocator(&a)` instead of `a.allocator()`. This
    /// is so that there is no conflict with a method on the inner type.
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn allocator<'a>(this: &'a Self) -> &'a A
    //@ req [?qa]lifetime_token('a) &*& [_]Arc_share::<T, A>('a, ?t, this);
    //@ ens [qa]lifetime_token('a) &*& [_](<A>.share)('a, t, result);
    //@ on_unwind_ens false;
    {
        //@ open Arc_share::<T, A>('a, t, this);
        //@ std::alloc::close_Allocator_share::<A>('a, t, &(*this).alloc);
        //@ let alloc_ref = precreate_ref(&(*this).alloc);
        //@ produce_type_interp::<A>();
        //@ init_ref_share::<A>('a, t, alloc_ref);
        //@ leak type_interp::<A>();
        //@ open_frac_borrow('a, ref_initialized_(alloc_ref), qa);
        //@ open [?f]ref_initialized_::<A>(alloc_ref)();
        let r = &this.alloc;
        //@ close [f]ref_initialized_::<A>(alloc_ref)();
        //@ close_frac_borrow(f, ref_initialized_(alloc_ref));
        r
    }

    /// Consumes the `Arc`, returning the wrapped pointer and allocator.
    ///
    /// To avoid a memory leak the pointer must be converted back to an `Arc` using
    /// [`Arc::from_raw_in`].
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let x = Arc::new_in("hello".to_owned(), System);
    /// let (ptr, alloc) = Arc::into_raw_with_allocator(x);
    /// assert_eq!(unsafe { &*ptr }, "hello");
    /// let x = unsafe { Arc::from_raw_in(ptr, alloc) };
    /// assert_eq!(&*x, "hello");
    /// ```
    #[must_use = "losing the pointer will leak memory"]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn into_raw_with_allocator(this: Self) -> (*const T, A)
    //@ req pointer_within_limits(&(*this.ptr.as_ptr()).data) == true;
    //@ ens result.0 == &(*this.ptr.as_ptr()).data && result.1 == this.alloc;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <Arc<T, A>>.own(_t, this);
        assert [_]exists::<*ArcInner<T>>(?ptr) &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        open exists::<bool>(?ex);
        if ex { leak [1/2]ghost_cell(ig, ModeExclusive) &*& ((<T>.full_borrow_content)(ot, &(*ptr).data))(); }
        else { leak ticket(dlft_pred, sg, ?f) &*& [f]dlft_pred(sg, some(_)); }
        let r = call();
        std::alloc::Allocator_to_own(r.1);
        close raw_ptr_own::<T>()(_t, r.0);
        close_tuple_2_own::<*const T, A>(_t, r);
    }
    @*/
    {
        let mut me = mem::ManuallyDrop::new(this);
        //@ close_points_to(&me);
        //@ let me_ref = precreate_ref(&me as *Arc<T, A>);
        //@ init_ref_readonly(me_ref, 1/2);
        //@ open_points_to(me_ref);
        let ptr = Self::as_ptr(&me);
        //@ close_points_to(me_ref, 1/2);
        //@ end_ref_readonly(me_ref);
        //@ let me_ref2 = precreate_ref(&me as *Arc<T, A>);
        //@ init_ref_readonly(me_ref2, 1/2);
        //@ open_points_to(me_ref2);
        //@ let alloc_ref = precreate_ref(&(*me_ref2).alloc);
        //@ init_ref_readonly(alloc_ref, 1/2);
        // SAFETY: `this` is ManuallyDrop so the allocator will not be double-dropped
        let alloc = unsafe { ptr::read(&me.alloc) };
        //@ end_ref_readonly(alloc_ref);
        //@ close_points_to(me_ref2, 1/2);
        //@ end_ref_readonly(me_ref2);
        //@ open_points_to(&me);
        (ptr, alloc)
    }

    /// Provides a raw pointer to the data.
    ///
    /// The counts are not affected in any way and the `Arc` is not consumed. The pointer is valid for
    /// as long as there are strong counts in the `Arc`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let x = Arc::new("hello".to_owned());
    /// let y = Arc::clone(&x);
    /// let x_ptr = Arc::as_ptr(&x);
    /// assert_eq!(x_ptr, Arc::as_ptr(&y));
    /// assert_eq!(unsafe { &*x_ptr }, "hello");
    /// ```
    #[must_use]
    #[stable(feature = "rc_as_ptr", since = "1.45.0")]
    #[lint::never_returns_null_ptr]
    pub fn as_ptr<'a>(this: &'a Self) -> *const T
    //@ req [?f](*this).ptr |-> ?nnp &*& pointer_within_limits(&(*nnp.as_ptr()).data) == true;
    //@ ens [f](*this).ptr |-> nnp &*& result == &(*nnp.as_ptr()).data;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open Arc_share::<T, A>('a, _t, this);
        assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr) &*&
            [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        open_frac_borrow('a, Arc_ptr_bc(this, nnp), _q_a);
        open [?f]Arc_ptr_bc::<T, A>(this, nnp)();
        let r = call();
        close [f]Arc_ptr_bc::<T, A>(this, nnp)();
        close_frac_borrow(f, Arc_ptr_bc(this, nnp));
    }
    @*/
    {
        let ptr: *mut ArcInner<T> = NonNull_as_ptr__VeriFast_wrapper(this.ptr);

        // SAFETY: This cannot go through Deref::deref or ArcInnerPtr::inner because
        // this is required to retain raw/mut provenance such that e.g. `get_mut` can
        // write through the pointer after the Arc is recovered through `from_raw`.
        unsafe { &raw mut (*ptr).data }
    }

    /// Constructs an `Arc<T, A>` from a raw pointer.
    ///
    /// The raw pointer must have been previously returned by a call to [`Arc<U,
    /// A>::into_raw`][into_raw] or [`Arc<U, A>::into_raw_with_allocator`][into_raw_with_allocator].
    ///
    /// # Safety
    ///
    /// * Creating a `Arc<T, A>` from a pointer other than one returned from
    ///   [`Arc<U, A>::into_raw`][into_raw] or [`Arc<U, A>::into_raw_with_allocator`][into_raw_with_allocator]
    ///   is undefined behavior.
    /// * If `U` is sized, it must have the same size and alignment as `T`. This
    ///   is trivially true if `U` is `T`.
    /// * If `U` is unsized, its data pointer must have the same size and
    ///   alignment as `T`. This is trivially true if `Arc<U, A>` was constructed
    ///   through `Arc<T, A>` and then converted to `Arc<U, A>` through an [unsized
    ///   coercion].
    /// * Note that if `U` or `U`'s data pointer is not `T` but has the same size
    ///   and alignment, this is basically like transmuting references of
    ///   different types. See [`mem::transmute`][transmute] for more information
    ///   on what restrictions apply in this case.
    /// * The raw pointer must point to a block of memory allocated by `alloc`
    /// * The user of `from_raw` has to make sure a specific value of `T` is only
    ///   dropped once.
    ///
    /// This function is unsafe because improper use may lead to memory unsafety,
    /// even if the returned `Arc<T>` is never accessed.
    ///
    /// [into_raw]: Arc::into_raw
    /// [into_raw_with_allocator]: Arc::into_raw_with_allocator
    /// [transmute]: core::mem::transmute
    /// [unsized coercion]: https://doc.rust-lang.org/reference/type-coercions.html#unsized-coercions
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let x = Arc::new_in("hello".to_owned(), System);
    /// let (x_ptr, alloc) = Arc::into_raw_with_allocator(x);
    ///
    /// unsafe {
    ///     // Convert back to an `Arc` to prevent leak.
    ///     let x = Arc::from_raw_in(x_ptr, System);
    ///     assert_eq!(&*x, "hello");
    ///
    ///     // Further calls to `Arc::from_raw(x_ptr)` would be memory-unsafe.
    /// }
    ///
    /// // The memory was freed when `x` went out of scope above, so `x_ptr` is now dangling!
    /// ```
    ///
    /// Convert a slice back into its original array:
    ///
    /// ```
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let x: Arc<[u32], _> = Arc::new_in([1, 2, 3], System);
    /// let x_ptr: *const [u32] = Arc::into_raw_with_allocator(x).0;
    ///
    /// unsafe {
    ///     let x: Arc<[u32; 3], _> = Arc::from_raw_in(x_ptr.cast::<[u32; 3]>(), System);
    ///     assert_eq!(&*x, &[1, 2, 3]);
    /// }
    /// ```
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub unsafe fn from_raw_in(ptr: *const T, alloc: A) -> Self
    //@ req Arc_raw_own::<T>(?t, ptr, ?aid) &*& std::alloc::Allocator(t, alloc, aid);
    //@ ens Arc_own_in::<T, A>(t, result, aid) &*& result.ptr.as_ptr() == (ptr_add(ptr as pointer, -arc_data_offset(std::mem::align_of_val(ptr))) as *T) as *ArcInner<T> && result.alloc == alloc;
    //@ on_unwind_ens false;
    {
        //@ open Arc_raw_own::<T>(t, ptr, aid);
        // SAFETY: Upheld by caller.
        unsafe {
            let offset = data_offset(ptr);

            // Reverse the offset to find the original ArcInner.
            let arc_ptr = ptr_byte_sub__VeriFast_wrapper(ptr, offset) as *mut ArcInner<T>;

            let r = Self::from_ptr_in(arc_ptr, alloc);
            //@ close exists::<*ArcInner<T>>(arc_ptr);
            //@ leak exists::<*ArcInner<T>>(arc_ptr);
            //@ close Arc_own_in::<T, A>(t, r, aid);
            r
        }
    }

    /// Creates a new [`Weak`] pointer to this allocation.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    ///
    /// let weak_five = Arc::downgrade(&five);
    /// ```
    #[must_use = "this returns a new `Weak` pointer, \
                  without modifying the original `Arc`"]
    #[stable(feature = "arc_weak", since = "1.4.0")]
    pub fn downgrade<'a>(this: &'a Self) -> Weak<T, A>
    where
        A: AllocatorClone,
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]Arc_share::<T, A>('a, t, this);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& Weak_own::<T, A>(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        //@ open Arc_share::<T, A>('a, t, this);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]std::alloc::Allocator_share('a, t, &(*this).alloc, ?aid);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
        //@ assert [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ open_frac_borrow('a, Arc_ptr_bc(this, nnp), qa / 2);
        //@ open [?qnnp]Arc_ptr_bc::<T, A>(this, nnp)();
        // This Relaxed is OK because we're checking the value in the CAS
        // below.
        let mut cur;
        {
            /*@
            pred Frame() = [qa / 2]lifetime_token('a) &*&
                [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                [_]frac_borrow('a, strong_ticket_(sg, dk, frac)) &*&
                [_]frac_borrow('a, lifetime_token_(frac, dk));
            pred PostAcq(r: usize) = true;
            @*/
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).weak, Frame, load_any, PostAcq)() {
                open Frame();
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                Arc_is_shared_from_borrow(sg, dk, frac);
                assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                op();
                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                close_atomic_space(Marc);
                assert Q(?r);
                close Frame();
                close PostAcq(r);
            };
            @*/
            //@ close Frame();
            cur = this.inner().weak.load(Relaxed); //~ignore_ref_creation
            //@ open Frame();
            //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq, cur));
        }

        loop {
            /*@
            inv thread_token(t) &*&
                [qa / 2]lifetime_token('a) &*&
                [qnnp]((*this).ptr |-> nnp) &*&
                [qnnp]struct_Arc_padding(this) &*&
                close_frac_borrow_token(qnnp, Arc_ptr_bc(this, nnp), qa / 2, 'a) &*&
                [_]std::ptr::NonNull_own(default_tid, nnp) &*&
                [_]exists(ptr) &*&
                [_]std::alloc::Allocator_share('a, t, &(*this).alloc, aid) &*&
                pointer_within_limits(&(*this).alloc) == true &*&
                [_]ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr) &*&
                [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                [_]frac_borrow('a, strong_ticket_(sg, dk, frac)) &*&
                [_]frac_borrow('a, lifetime_token_(frac, dk));
            @*/
            // check if the weak counter is currently "locked"; if so, spin.
            if cur == usize::MAX {
                hint::spin_loop();
                {
                    /*@
                    pred Frame2() = [qa / 2]lifetime_token('a) &*&
                        [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                        [_]frac_borrow('a, strong_ticket_(sg, dk, frac)) &*&
                        [_]frac_borrow('a, lifetime_token_(frac, dk));
                    pred PostAcq2(r: usize) = true;
                    @*/
                    /*@
                    produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).weak, Frame2, load_any, PostAcq2)() {
                        open Frame2();
                        open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                        open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                        Arc_is_shared_from_borrow(sg, dk, frac);
                        assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                        op();
                        close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                        close_atomic_space(Marc);
                        assert Q(?r);
                        close Frame2();
                        close PostAcq2(r);
                    };
                    @*/
                    //@ close Frame2();
                    cur = this.inner().weak.load(Relaxed); //~ignore_ref_creation
                    //@ open Frame2();
                    //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq2, cur));
                }
                continue;
            }

            // We can't allow the refcount to increase much past `MAX_REFCOUNT`.
            if cur > MAX_REFCOUNT {
                //@ close [qnnp]Arc_ptr_bc::<T, A>(this, nnp)();
                //@ close_frac_borrow(qnnp, Arc_ptr_bc(this, nnp));
                panic_arc_overflow();
            }

            // Unlike with Clone(), we need this to be an Acquire read to
            // synchronize with the write coming from `is_unique`, so that the
            // events prior to that write happen before this read.
            let cas_res;
            {
                /*@
                pred Pre() = [qa / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                    [_]frac_borrow('a, strong_ticket_(sg, dk, frac)) &*&
                    [_]frac_borrow('a, lifetime_token_(frac, dk));
                pred PostOk(pv: usize) = [qa / 2]lifetime_token('a) &*&
                    ticket(weak_pred, wg, ?wfrac) &*& [wfrac]weak_pred(wg, false);
                pred PostErrAcq(pv: usize) = true;
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_compare_exchange_weak_ghop(&(*ptr).weak, cur, cur + 1, Pre, PostOk, PostErrAcq)() {
                    open Pre();
                    open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                    open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                    Arc_is_shared_from_borrow(sg, dk, frac);
                    assert arc_atomic_cas::is_AtomicUsize_compare_exchange_weak_op(?op, _, _, _, ?spurious, _, ?Q);
                    op();
                    assert Q(?r);
                    match r {
                        Result::Ok(v_ok) => {
                            create_ticket(weak_pred, wg);
                            close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                            close_atomic_space(Marc);
                            close PostOk(v_ok);
                        }
                        Result::Err(v_err) => {
                            close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                            close_atomic_space(Marc);
                            close Pre();
                            close PostErrAcq(v_err);
                        }
                    }
                };
                @*/
                //@ close Pre();
                cas_res = this.inner().weak.compare_exchange_weak(cur, cur + 1, Acquire, Relaxed); //~ignore_ref_creation
                /*@
                match cas_res {
                    Result::Ok(v_res) => { open PostOk(v_res); }
                    Result::Err(v_err) => {
                        open Pre();
                        arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostErrAcq, v_err));
                    }
                }
                @*/
                match cas_res {
                    Ok(_) => {
                        // Make sure we do not create a dangling Weak
                        if cfg!(debug_assertions) {
                            if !(!is_dangling(NonNull_as_ptr__VeriFast_wrapper(this.ptr))) {
                                core::panicking::panic("assertion failed: !is_dangling(this.ptr.as_ptr())");
                            }
                        }
                        let ptr_val = this.ptr;
                        //@ close [qnnp]Arc_ptr_bc::<T, A>(this, nnp)();
                        //@ close_frac_borrow(qnnp, Arc_ptr_bc(this, nnp));
                        let a_clone = unsafe { Allocator_clone_from_share__VeriFast_wrapper(&this.alloc) }; //~ignore_ref_creation
                        let w = Weak { ptr: ptr_val, alloc: a_clone };
                        //@ close exists(false);
                        //@ close Weak_own::<T, A>(t, w);
                        return w;
                    }
                    Err(old) => {
                        cur = old;
                    }
                }
            }
        }
    }

    /// Gets the number of [`Weak`] pointers to this allocation.
    ///
    /// # Safety
    ///
    /// This method by itself is safe, but using it correctly requires extra care.
    /// Another thread can change the weak count at any time,
    /// including potentially between calling this method and acting on the result.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    /// let _weak_five = Arc::downgrade(&five);
    ///
    /// // This assertion is deterministic because we haven't shared
    /// // the `Arc` or `Weak` between threads.
    /// assert_eq!(1, Arc::weak_count(&five));
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "arc_counts", since = "1.15.0")]
    pub fn weak_count<'a>(this: &'a Self) -> usize
    //@ req [?qa]lifetime_token('a) &*& [_]Arc_share::<T, A>('a, ?t, this);
    //@ ens [qa]lifetime_token('a);
    //@ on_unwind_ens false;
    {
        //@ open Arc_share::<T, A>('a, t, this);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        //@ assert [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ open_frac_borrow('a, Arc_ptr_bc(this, nnp), qa / 2);
        //@ open [?qnnp]Arc_ptr_bc::<T, A>(this, nnp)();
        let cnt;
        {
            /*@
            pred Frame() = [qa / 2]lifetime_token('a) &*&
                [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                [_]frac_borrow('a, strong_ticket_(sg, dk, frac)) &*&
                [_]frac_borrow('a, lifetime_token_(frac, dk));
            pred PostAcq(r: usize) = true;
            @*/
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).weak, Frame, load_ge_one, PostAcq)() {
                open Frame();
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                Arc_is_shared_from_borrow(sg, dk, frac);
                assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                op();
                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                close_atomic_space(Marc);
                assert Q(?r);
                close Frame();
                close PostAcq(r);
            };
            @*/
            //@ close Frame();
            cnt = this.inner().weak.load(Relaxed); //~ignore_ref_creation
            //@ open Frame();
            //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq, cnt));
        }
        //@ close [qnnp]Arc_ptr_bc::<T, A>(this, nnp)();
        //@ close_frac_borrow(qnnp, Arc_ptr_bc(this, nnp));
        // If the weak count is currently locked, the value of the
        // count was 0 just before taking the lock.
        if cnt == usize::MAX { 0 } else { cnt - 1 }
    }

    /// Gets the number of strong (`Arc`) pointers to this allocation.
    ///
    /// # Safety
    ///
    /// This method by itself is safe, but using it correctly requires extra care.
    /// Another thread can change the strong count at any time,
    /// including potentially between calling this method and acting on the result.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    /// let _also_five = Arc::clone(&five);
    ///
    /// // This assertion is deterministic because we haven't shared
    /// // the `Arc` between threads.
    /// assert_eq!(2, Arc::strong_count(&five));
    /// ```
    #[inline]
    #[must_use]
    #[stable(feature = "arc_counts", since = "1.15.0")]
    pub fn strong_count<'a>(this: &'a Self) -> usize
    //@ req [?qa]lifetime_token('a) &*& [_]Arc_share::<T, A>('a, ?t, this);
    //@ ens [qa]lifetime_token('a);
    //@ on_unwind_ens false;
    {
        //@ open Arc_share::<T, A>('a, t, this);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        //@ assert [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ open_frac_borrow('a, Arc_ptr_bc(this, nnp), qa / 2);
        //@ open [?qnnp]Arc_ptr_bc::<T, A>(this, nnp)();
        let r;
        {
            /*@
            pred Frame() = [qa / 2]lifetime_token('a) &*&
                [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                [_]frac_borrow('a, strong_ticket_(sg, dk, frac)) &*&
                [_]frac_borrow('a, lifetime_token_(frac, dk));
            pred PostAcq(v: usize) = true;
            @*/
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).strong, Frame, load_any, PostAcq)() {
                open Frame();
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                Arc_is_shared_from_borrow(sg, dk, frac);
                assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                op();
                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                close_atomic_space(Marc);
                assert Q(?v);
                close Frame();
                close PostAcq(v);
            };
            @*/
            //@ close Frame();
            r = this.inner().strong.load(Relaxed); //~ignore_ref_creation
            //@ open Frame();
            //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq, r));
        }
        //@ close [qnnp]Arc_ptr_bc::<T, A>(this, nnp)();
        //@ close_frac_borrow(qnnp, Arc_ptr_bc(this, nnp));
        r
    }

    /// Increments the strong reference count on the `Arc<T>` associated with the
    /// provided pointer by one.
    ///
    /// # Safety
    ///
    /// The pointer must have been obtained through `Arc::into_raw` and must satisfy the
    /// same layout requirements specified in [`Arc::from_raw_in`][from_raw_in].
    /// The associated `Arc` instance must be valid (i.e. the strong count must be at
    /// least 1) for the duration of this method, and `ptr` must point to a block of memory
    /// allocated by `alloc`.
    ///
    /// [from_raw_in]: Arc::from_raw_in
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let five = Arc::new_in(5, System);
    ///
    /// unsafe {
    ///     let (ptr, _alloc) = Arc::into_raw_with_allocator(five);
    ///     Arc::increment_strong_count_in(ptr, System);
    ///
    ///     // This assertion is deterministic because we haven't shared
    ///     // the `Arc` between threads.
    ///     let five = Arc::from_raw_in(ptr, System);
    ///     assert_eq!(2, Arc::strong_count(&five));
    /// #   // Prevent leaks for Miri.
    /// #   Arc::decrement_strong_count_in(ptr, System);
    /// }
    /// ```
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub unsafe fn increment_strong_count_in(ptr: *const T, alloc: A)
    where
        A: AllocatorClone,
    //@ req thread_token(?t) &*& Arc_raw_own::<T>(t, ptr, ?aid) &*& std::alloc::Allocator(t, alloc, aid);
    //@ ens thread_token(t) &*& Arc_raw_own::<T>(t, ptr, aid) &*& Arc_raw_own::<T>(t, ptr, aid);
    //@ on_unwind_ens thread_token(t);
    {
        //@ Arc_raw_own_facts::<T>(t, ptr, aid);
        // Retain Arc, but don't touch refcount by wrapping in ManuallyDrop
        // SAFETY: Upheld by caller.
        let mut arc = unsafe { mem::ManuallyDrop::new(Arc::from_raw_in(ptr, alloc)) };
        //@ open Arc_own_in::<T, A>(t, ?r_orig, aid);
        //@ let nnp = r_orig.ptr;
        //@ assert [_]exists::<*ArcInner<T>>(?arc_p) &*& std::alloc::Allocator(t, r_orig.alloc, aid) &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, arc_p);
        //@ open exists::<bool>(?exclusive);
        //@ let k = begin_lifetime();
        //@ let arc_addr = &arc as *Arc<T, A>;
        //@ points_to_limits(&(*arc_addr).alloc);
        //@ close Arc_ptr_bc::<T, A>(arc_addr, nnp)();
        //@ borrow(k, Arc_ptr_bc::<T, A>(arc_addr, nnp));
        //@ std::alloc::close_Allocator_full_borrow_content_::<A>(t, &(*arc_addr).alloc);
        //@ borrow(k, std::alloc::Allocator_full_borrow_content_::<A>(t, &(*arc_addr).alloc, aid));
        {
            /*@
            pred Pre() =
                type_interp::<T>() &*& type_interp::<A>() &*&
                [_]ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, arc_p) &*&
                [1/2]lifetime_token(k) &*&
                full_borrow(k, Arc_ptr_bc::<T, A>(arc_addr, nnp)) &*&
                full_borrow(k, std::alloc::Allocator_full_borrow_content_::<A>(t, &(*arc_addr).alloc, aid)) &*&
                if exclusive {
                    [1/2]ghost_cell(ig, ModeExclusive) &*&
                    ((<T>.full_borrow_content)(ot, &(*arc_p).data))()
                } else {
                    ticket(dlft_pred, sg, ?f0) &*& [f0]dlft_pred(sg, some(?dk0)) &*&
                    [_](<T>.share)(dk0, ot, &(*arc_p).data)
                };
            pred Post() =
                [1/2]lifetime_token(k) &*&
                [_]frac_borrow(k, Arc_ptr_bc::<T, A>(arc_addr, nnp)) &*&
                [_]std::alloc::Allocator_share(k, t, &(*arc_addr).alloc, aid) &*&
                [_]exists::<lifetime_t>(?dk1) &*& [_]exists::<real>(?f1) &*&
                [_]frac_borrow(k, strong_ticket_(sg, dk1, f1)) &*&
                [_]frac_borrow(k, lifetime_token_(f1, dk1)) &*&
                [_](<T>.share)(dk1, ot, &(*arc_p).data) &*&
                borrow_end_token(k, strong_ticket_(sg, dk1, f1)) &*&
                borrow_end_token(k, lifetime_token_(f1, dk1));
            @*/
            //@ produce_type_interp::<T>();
            //@ produce_type_interp::<A>();
            //@ close Pre();
            /*@
            produce_lem_ptr_chunk atomic_block(Pre, Post)() {
                open Pre();
                if exclusive {
                    Arc_exclusive_to_shared::<T>(ig, sg, wg, lg, img, aid, lay, ot, arc_p);
                } else {}
                assert ticket(dlft_pred, sg, ?f1) &*& [f1]dlft_pred(sg, some(?dk1));
                open [f1]dlft_pred(sg, some(dk1));
                full_borrow_into_frac_m(k, Arc_ptr_bc::<T, A>(arc_addr, nnp));
                std::alloc::share_Allocator_full_borrow_content_m::<A>(k, t, &(*arc_addr).alloc, aid);
                close strong_ticket_(sg, dk1, f1)();
                borrow_m(k, strong_ticket_(sg, dk1, f1));
                full_borrow_into_frac_m(k, strong_ticket_(sg, dk1, f1));
                close lifetime_token_(f1, dk1)();
                borrow_m(k, lifetime_token_(f1, dk1));
                full_borrow_into_frac_m(k, lifetime_token_(f1, dk1));
                close exists(dk1);
                leak exists(dk1);
                close exists(f1);
                leak exists(f1);
                leak type_interp::<T>();
                leak type_interp::<A>();
                close Post();
            } {
                perform_atomically();
            }
            @*/
            //@ open Post();
        }
        //@ assert [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
        //@ close exists(nnp);
        //@ leak exists(nnp);
        //@ close Arc_share::<T, A>(k, t, arc_addr);
        //@ leak Arc_share::<T, A>(k, t, arc_addr);
        //@ close exists::<std::ptr::NonNull<ArcInner<T>>>(nnp);
        // Now increase refcount, but don't drop new refcount either
        let _arc_clone: mem::ManuallyDrop<_> = unsafe { ManuallyDrop_clone_Arc__VeriFast_wrapper(&arc) }; //~ignore_ref_creation
        //@ close exists::<bool>(false);
        //@ close Arc_raw_own::<T>(t, ptr, aid);
        //@ end_lifetime(k);
        //@ borrow_end(k, Arc_ptr_bc::<T, A>(arc_addr, nnp));
        //@ open Arc_ptr_bc::<T, A>(arc_addr, nnp)();
        //@ borrow_end(k, std::alloc::Allocator_full_borrow_content_::<A>(t, &(*arc_addr).alloc, aid));
        //@ std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*arc_addr).alloc, aid);
        //@ close Arc_alloc(arc_addr, _);
        //@ borrow_end(k, strong_ticket_(sg, dk, frac));
        //@ open strong_ticket_(sg, dk, frac)();
        //@ borrow_end(k, lifetime_token_(frac, dk));
        //@ open lifetime_token_(frac, dk)();
        //@ close [frac]dlft_pred(sg, some(dk));
        //@ leak std::alloc::Allocator(t, _, aid);
        //@ close exists::<bool>(false);
        //@ close Arc_raw_own::<T>(t, ptr, aid);
    }

    /// Decrements the strong reference count on the `Arc<T>` associated with the
    /// provided pointer by one.
    ///
    /// # Safety
    ///
    /// The pointer must have been obtained through `Arc::into_raw` and must satisfy the
    /// same layout requirements specified in [`Arc::from_raw_in`][from_raw_in].
    /// The associated `Arc` instance must be valid (i.e. the strong count must be at
    /// least 1) when invoking this method, and `ptr` must point to a block of memory
    /// allocated by `alloc`. This method can be used to release the final
    /// `Arc` and backing storage, but **should not** be called after the final `Arc` has been
    /// released.
    ///
    /// [from_raw_in]: Arc::from_raw_in
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Arc;
    /// use std::alloc::System;
    ///
    /// let five = Arc::new_in(5, System);
    ///
    /// unsafe {
    ///     let (ptr, _alloc) = Arc::into_raw_with_allocator(five);
    ///     Arc::increment_strong_count_in(ptr, System);
    ///
    ///     // Those assertions are deterministic because we haven't shared
    ///     // the `Arc` between threads.
    ///     let five = Arc::from_raw_in(ptr, System);
    ///     assert_eq!(2, Arc::strong_count(&five));
    ///     Arc::decrement_strong_count_in(ptr, System);
    ///     assert_eq!(1, Arc::strong_count(&five));
    /// }
    /// ```
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub unsafe fn decrement_strong_count_in(ptr: *const T, alloc: A)
    //@ req thread_token(?t) &*& Arc_raw_own::<T>(t, ptr, ?aid) &*& std::alloc::Allocator(t, alloc, aid);
    //@ ens thread_token(t);
    //@ on_unwind_ens thread_token(t);
    {
        // SAFETY: Upheld by caller.
        unsafe {
            let a = Arc::from_raw_in(ptr, alloc);
            //@ Arc_own_in_to_own::<T, A>(t, a, aid);
            drop(a)
        };
    }

    #[inline]
    fn inner<'a>(&'a self) -> &'a ArcInner<T>
    //@ req [?f](*self).ptr |-> ?nnp &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, nnp.as_ptr());
    //@ ens [f](*self).ptr |-> nnp &*& result == nnp.as_ptr();
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open Arc_share::<T, A>('a, _t, self);
        assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        open_frac_borrow('a, Arc_ptr_bc(self, nnp), _q_a);
        open [?f]Arc_ptr_bc::<T, A>(self, nnp)();
        let r = call();
        close [f]Arc_ptr_bc::<T, A>(self, nnp)();
        close_frac_borrow(f, Arc_ptr_bc(self, nnp));
        close ArcInner_share::<T>('a, _t, r);
        leak ArcInner_share::<T>('a, _t, r);
    }
    @*/
    {
        //@ points_to_limits(&(*self).ptr);
        // SAFETY: While this arc is alive we're guaranteed
        // that the inner pointer is valid. Furthermore, we know that the
        // `ArcInner` structure itself is `Sync` if the inner data is
        // `Sync` as well, so we're ok loaning out an immutable pointer to these
        // contents.
        unsafe { NonNull_as_ref_ArcInner__VeriFast_wrapper(&self.ptr) } //~ignore_ref_creation
    }

    // Non-inlined part of `drop`.
    #[inline(never)]
    unsafe fn drop_slow(&mut self)
    /*@
    req thread_token(?t) &*&
        (*self).ptr |-> ?nnp &*&
        (*self).alloc |-> ?alloc &*&
        std::alloc::Allocator(t, alloc, ?aid) &*&
        [_]std::ptr::NonNull_own(default_tid, nnp) &*&
        [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
        [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr) &*&
        (ot == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
        [1/2]ghost_cell(img, 1) &*&
        ((<T>.full_borrow_content)(ot, &(*ptr).data))();
    @*/
    //@ ens thread_token(t) &*& (*self).ptr |-> nnp &*& (*self).alloc |-> ?alloc1 &*& std::alloc::Allocator(t, alloc1, aid);
    //@ on_unwind_ens thread_token(t);
    {
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ points_to_limits(&(*self).alloc);
        //@ let alloc_ref = precreate_ref(&(*self).alloc);
        //@ let k_alloc = begin_lifetime();
        {
            //@ let_lft 'a = k_alloc;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
            // Drop the weak ref collectively held by all strong references when this
            // variable goes out of scope. This ensures that the memory is deallocated
            // even if the destructor of `T` panics.
            // Take a reference to `self.alloc` instead of cloning because 1. it'll last long
            // enough, and 2. you should be able to drop `Arc`s with unclonable allocators
            let _weak = Weak { ptr: self.ptr, alloc: &self.alloc };

            // Destroy the data at this time, even though we must not free the box
            // allocation itself (there might still be weak pointers lying around).
            // We cannot use `get_mut_unchecked` here, because `self.alloc` is borrowed.
            // ignore-tidy-undocumented-unsafe
            //@ open_full_borrow_content_unsized::<T>(ot, &(*ptr).data);
            //@ assert (*ptr).data |-> ?val;
            //@ if ot != t { produce_type_interp::<T>(); Send_send_unsized::<T>(ot, t, val); leak type_interp::<T>(); } else {}
            unsafe { ptr::drop_in_place(&mut (*NonNull_as_ptr__VeriFast_wrapper(self.ptr)).data) };
            //@ close exists(true);
            //@ close Weak_own::<T, &'a A>(t, _weak);
            drop/*@::<Weak<T, &'a A>>@*/(_weak);
        }
        //@ end_lifetime(k_alloc);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
    }

    /// Returns `true` if the two `Arc`s point to the same allocation in a vein similar to
    /// [`ptr::eq`]. This function ignores the metadata of  `dyn Trait` pointers.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    /// let same_five = Arc::clone(&five);
    /// let other_five = Arc::new(5);
    ///
    /// assert!(Arc::ptr_eq(&five, &same_five));
    /// assert!(!Arc::ptr_eq(&five, &other_five));
    /// ```
    ///
    /// [`ptr::eq`]: core::ptr::eq "ptr::eq"
    #[inline]
    #[must_use]
    #[stable(feature = "ptr_eq", since = "1.17.0")]
    pub fn ptr_eq<'a, 'b>(this: &'a Self, other: &'b Self) -> bool
    //@ req [?f1](*this).ptr |-> ?nnp1 &*& [?f2](*other).ptr |-> ?nnp2;
    //@ ens [f1](*this).ptr |-> nnp1 &*& [f2](*other).ptr |-> nnp2 &*& result == ((nnp1.as_ptr() as usize) == (nnp2.as_ptr() as usize));
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open Arc_share::<T, A>('a, _t, this);
        assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp1);
        open_frac_borrow('a, Arc_ptr_bc(this, nnp1), _q_a);
        open [?f1]Arc_ptr_bc::<T, A>(this, nnp1)();
        open Arc_share::<T, A>('b, _t, other);
        assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp2);
        open_frac_borrow('b, Arc_ptr_bc(other, nnp2), _q_b);
        open [?f2]Arc_ptr_bc::<T, A>(other, nnp2)();
        let r = call();
        close [f2]Arc_ptr_bc::<T, A>(other, nnp2)();
        close_frac_borrow(f2, Arc_ptr_bc(other, nnp2));
        close [f1]Arc_ptr_bc::<T, A>(this, nnp1)();
        close_frac_borrow(f1, Arc_ptr_bc(this, nnp1));
    }
    @*/
    {
        ptr_addr_eq__VeriFast_wrapper(NonNull_as_ptr__VeriFast_wrapper(this.ptr), NonNull_as_ptr__VeriFast_wrapper(other.ptr))
    }
}

impl<T: ?Sized> Arc<T> {
    /// Allocates an `ArcInner<T>` with sufficient space for
    /// a possibly-unsized inner value where the value has the layout provided.
    ///
    /// The function `mem_to_arcinner` is called with the data pointer
    /// and must return back a (potentially fat)-pointer for the `ArcInner<T>`.
    #[cfg(not(no_global_oom_handling))]
    unsafe fn allocate_for_layout(
        value_layout: Layout,
        allocate: impl FnOnce(Layout) -> Result<NonNull<[u8]>, AllocError>,
        mem_to_arcinner: impl FnOnce(*mut u8) -> *mut ArcInner<T>,
    ) -> *mut ArcInner<T> {
        let layout = arcinner_layout_for_value_layout(value_layout);

        let ptr = allocate(layout).unwrap_or_else(|_| handle_alloc_error(layout));

        // ignore-tidy-undocumented-unsafe
        unsafe { Self::initialize_arcinner(ptr, layout, mem_to_arcinner) }
    }

    /// Allocates an `ArcInner<T>` with sufficient space for
    /// a possibly-unsized inner value where the value has the layout provided,
    /// returning an error if allocation fails.
    ///
    /// The function `mem_to_arcinner` is called with the data pointer
    /// and must return back a (potentially fat)-pointer for the `ArcInner<T>`.
    unsafe fn try_allocate_for_layout(
        value_layout: Layout,
        allocate: impl FnOnce(Layout) -> Result<NonNull<[u8]>, AllocError>,
        mem_to_arcinner: impl FnOnce(*mut u8) -> *mut ArcInner<T>,
    ) -> Result<*mut ArcInner<T>, AllocError> {
        let layout = arcinner_layout_for_value_layout(value_layout);

        let ptr = allocate(layout)?;

        // ignore-tidy-undocumented-unsafe
        let inner = unsafe { Self::initialize_arcinner(ptr, layout, mem_to_arcinner) };

        Ok(inner)
    }

    unsafe fn initialize_arcinner(
        ptr: NonNull<[u8]>,
        layout: Layout,
        mem_to_arcinner: impl FnOnce(*mut u8) -> *mut ArcInner<T>,
    ) -> *mut ArcInner<T> {
        let inner = mem_to_arcinner(ptr.as_non_null_ptr().as_ptr());
        // SAFETY: Upheld by caller.
        debug_assert_eq!(unsafe { Layout::for_value_raw(inner) }, layout);

        // ignore-tidy-undocumented-unsafe
        unsafe {
            (&raw mut (*inner).strong).write(atomic::AtomicUsize::new(1));
            (&raw mut (*inner).weak).write(atomic::AtomicUsize::new(1));
        }

        inner
    }
}

impl<T: ?Sized, A: Allocator> Arc<T, A> {
    /// Allocates an `ArcInner<T>` with sufficient space for an unsized inner value.
    #[inline]
    #[cfg(not(no_global_oom_handling))]
    unsafe fn allocate_for_ptr_in<'a>(ptr: *const T, alloc: &'a A) -> *mut ArcInner<T>
    //@ req thread_token(?t) &*& std::alloc::Allocator::<&'a A>(t, alloc, ?aid) &*& [_]ValidValueMetadata::<T>(ptr, std::alloc::Layout::for_value(ptr));
    /*@
    ens thread_token(t) &*& std::alloc::Allocator::<&'a A>(t, alloc, aid) &*&
        ArcInner_backing::<T>(aid, arcinner_padded_layout(std::alloc::Layout::for_value(ptr)), result) &*&
        arc_atomic_cas::AtomicUsize(&(*result).strong, 1) &*&
        arc_atomic_cas::AtomicUsize(&(*result).weak, 1) &*&
        (*result).data |-?-> _ &*&
        pointer_within_limits(&(*result).strong) == true &*&
        pointer_within_limits(&(*result).weak) == true &*&
        pointer_within_limits(&(*result).data) == true &*&
        ptr_within_limits(result as pointer) == true &*&
        ptr_within_limits(&(*result).data as pointer) == true &*&
        (result as usize) != 0 &*& (result as usize) != usize::MAX &*&
        arcinner_padded_layout(std::alloc::Layout::for_value(ptr)) == std::alloc::Layout::for_value(result);
    @*/
    //@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<&'a A>(t, alloc, aid);
    {
        // Allocate for the `ArcInner<T>` using the given value.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let layout = Layout_for_value_ptr__VeriFast_wrapper(ptr);
            Arc_alloc_for_val_in__VeriFast_wrapper::<T, &'a A>(ptr, layout, alloc) //~ignore_ref_creation
        }
    }

    #[cfg(not(no_global_oom_handling))]
    fn from_box_in(mut src: Box<T, A>) -> Arc<T, A>
    //@ req thread_token(?t) &*& <std::boxed::Box<T, A>>.own(t, src);
    //@ ens thread_token(t) &*& Arc_own::<T, A>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let value_size = Box_size_of_val__VeriFast_wrapper(&src); //~ignore_ref_creation
            //@ assert Box_unpacked::<T>(t, ?val_ptr, ?aid);
            let ptr;
            //@ let k_box = begin_lifetime();
            {
                //@ let_lft 'a = k_box;
                ptr = Self::allocate_for_ptr_in/*@::<T, A, 'a>@*/(
                    Box_deref_const__VeriFast_wrapper(&src), //~ignore_ref_creation
                    Box_allocator_ref__VeriFast_wrapper/*@::<T, A, 'a>@*/(&src), //~ignore_ref_creation
                ); //~ignore_ref_creation
                //@ leak std::alloc::Allocator::<&'a A>(t, _, aid);
            }
            //@ end_lifetime(k_box);
            //@ close exists::<thread_id_t>(t);
            //@ close exists::<*T>(val_ptr);
            //@ close exists::<*T>(&(*ptr).data);
            // Copy value as bytes
            ptr_copy_unsized_data__VeriFast_wrapper::<T>(
                Box_data_ptr_u8__VeriFast_wrapper(&src), //~ignore_ref_creation
                (&raw mut (*ptr).data) as *mut u8,
                value_size,
            );

            // Free the allocation without dropping its contents
            let alloc = Box_free_moved_unsized__VeriFast_wrapper(src);
            let a = Self::from_ptr_in(ptr, alloc);
            //@ init_Arc_from_raw_parts_in::<T, A>(t, a.ptr, a.alloc, aid, arcinner_padded_layout(std::alloc::Layout::for_value(val_ptr)));
            a
        }
    }
}

impl<T> Arc<[T]> {
    /// Allocates an `ArcInner<[T]>` with the given length.
    #[cfg(not(no_global_oom_handling))]
    unsafe fn allocate_for_slice(len: usize) -> *mut ArcInner<[T]>
    //@ req thread_token(?t);
    /*@
    ens thread_token(t) &*&
        ArcInner_backing::<[T]>(std::alloc::Global_alloc_id, arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<T>(), std::mem::align_of::<T>())), result) &*&
        arc_atomic_cas::AtomicUsize(&(*result).strong, 1) &*&
        arc_atomic_cas::AtomicUsize(&(*result).weak, 1) &*&
        (*result).data |-?-> _ &*&
        pointer_within_limits(&(*result).strong) == true &*&
        pointer_within_limits(&(*result).weak) == true &*&
        pointer_within_limits(&(*result).data) == true &*&
        ptr_within_limits(result as pointer) == true &*&
        ptr_within_limits(&(*result).data as pointer) == true &*&
        (result as usize) != 0 &*& (result as usize) != usize::MAX &*&
        arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<T>(), std::mem::align_of::<T>())) == std::alloc::Layout::for_value(result);
    @*/
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // ignore-tidy-undocumented-unsafe
        let r = unsafe { Arc_alloc_slice_in__VeriFast_wrapper::<T, Global>(len, Global, false) };
        //@ leak std::alloc::Allocator(t, std::alloc::Global {}, std::alloc::Global_alloc_id);
        r
    }

    /// Copy elements from slice into newly allocated `Arc<[T]>`
    ///
    /// Unsafe because the caller must either take ownership, bind `T: Copy` or
    /// bind `T: TrivialClone`.
    #[cfg(not(no_global_oom_handling))]
    unsafe fn copy_from_slice<'a>(v: &'a [T]) -> Arc<[T]>
    //@ req thread_token(?t) &*& TrivialClone_witness::<T>() &*& [?qa]lifetime_token('a) &*& [_](<[T]>.share)('a, t, v);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& Arc_own::<[T], std::alloc::Global>(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let ptr = Self::allocate_for_slice(v.len());
            //@ close exists::<*[T]>(v);
            //@ close exists::<*[T]>(&(*ptr).data);
            ptr_copy_shared_slice_to_arcinner__VeriFast_wrapper(v.as_ptr(), (&raw mut (*ptr).data) as *mut T, v.len());

            let a = Self::from_ptr(ptr);
            //@ init_Arc_from_raw_parts_in::<[T], std::alloc::Global>(t, a.ptr, a.alloc, std::alloc::Global_alloc_id, arcinner_padded_layout(std::alloc::Layout::from_size_align(v.len() * std::mem::size_of::<T>(), std::mem::align_of::<T>())));
            a
        }
    }

    /// Constructs an `Arc<[T]>` from an iterator known to be of a certain size.
    ///
    /// Behavior is undefined should the size be wrong.
    #[cfg(not(no_global_oom_handling))]
    unsafe fn from_iter_exact(iter: impl Iterator<Item = T>, len: usize) -> Arc<[T]> {
        // Panic guard while cloning T elements.
        // In the event of a panic, elements that have been written
        // into the new ArcInner will be dropped, then the memory freed.
        struct Guard<T> {
            mem: NonNull<u8>,
            elems: *mut T,
            layout: Layout,
            n_elems: usize,
        }

        impl<T> Drop for Guard<T> {
            fn drop(&mut self) {
                // ignore-tidy-undocumented-unsafe
                unsafe {
                    let slice = from_raw_parts_mut(self.elems, self.n_elems);
                    ptr::drop_in_place(slice);

                    Global.deallocate(self.mem, self.layout);
                }
            }
        }

        // ignore-tidy-undocumented-unsafe
        unsafe {
            let ptr = Self::allocate_for_slice(len);

            let mem = ptr as *mut _ as *mut u8;
            let layout = Layout::for_value_raw(ptr);

            // Pointer to first element
            let elems = (&raw mut (*ptr).data) as *mut T;

            let mut guard = Guard { mem: NonNull::new_unchecked(mem), elems, layout, n_elems: 0 };

            for (i, item) in iter.enumerate() {
                ptr::write(elems.add(i), item);
                guard.n_elems += 1;
            }

            // All clear. Forget the guard so it doesn't free the new ArcInner.
            mem::forget(guard);

            Self::from_ptr(ptr)
        }
    }
}

impl<T, A: Allocator> Arc<[T], A> {
    /// Allocates an `ArcInner<[T]>` with the given length.
    #[inline]
    #[cfg(not(no_global_oom_handling))]
    unsafe fn allocate_for_slice_in<'a>(len: usize, alloc: &'a A) -> *mut ArcInner<[T]>
    //@ req thread_token(?t) &*& std::alloc::Allocator::<&'a A>(t, alloc, ?aid);
    /*@
    ens thread_token(t) &*& std::alloc::Allocator::<&'a A>(t, alloc, aid) &*&
        ArcInner_backing::<[T]>(aid, arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<T>(), std::mem::align_of::<T>())), result) &*&
        arc_atomic_cas::AtomicUsize(&(*result).strong, 1) &*&
        arc_atomic_cas::AtomicUsize(&(*result).weak, 1) &*&
        (*result).data |-?-> _ &*&
        pointer_within_limits(&(*result).strong) == true &*&
        pointer_within_limits(&(*result).weak) == true &*&
        pointer_within_limits(&(*result).data) == true &*&
        ptr_within_limits(result as pointer) == true &*&
        ptr_within_limits(&(*result).data as pointer) == true &*&
        (result as usize) != 0 &*& (result as usize) != usize::MAX &*&
        arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<T>(), std::mem::align_of::<T>())) == std::alloc::Layout::for_value(result);
    @*/
    //@ on_unwind_ens thread_token(t) &*& std::alloc::Allocator::<&'a A>(t, alloc, aid);
    {
        // ignore-tidy-undocumented-unsafe
        unsafe { Arc_alloc_slice_in__VeriFast_wrapper::<T, &'a A>(len, alloc, false) } //~ignore_ref_creation
    }
}

/// Specialization trait used for `From<&[T]>`.
#[cfg(not(no_global_oom_handling))]
trait ArcFromSlice<T> {
    fn from_slice(slice: &[T]) -> Self;
}

#[cfg(not(no_global_oom_handling))]
impl<T: Clone> ArcFromSlice<T> for Arc<[T]> {
    #[inline]
    default fn from_slice(v: &[T]) -> Self {
        // ignore-tidy-undocumented-unsafe
        unsafe { Self::from_iter_exact(v.iter().cloned(), v.len()) }
    }
}

#[cfg(not(no_global_oom_handling))]
impl<T: TrivialClone> ArcFromSlice<T> for Arc<[T]> {
    #[inline]
    fn from_slice<'a>(v: &'a [T]) -> Self
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<[T]>.share)('a, t, v);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& Arc_own::<[T], std::alloc::Global>(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        // SAFETY: `T` implements `TrivialClone`, so this is sound and equivalent
        // to the above.
        unsafe { Arc::copy_from_slice/*@::<T, 'a>@*/(TrivialClone_slice_identity__VeriFast_wrapper(v)) } //~ignore_ref_creation
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized, A: AllocatorClone> Clone for Arc<T, A> {
    /// Makes a clone of the `Arc` pointer.
    ///
    /// This creates another pointer to the same allocation, increasing the
    /// strong reference count.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    ///
    /// let _ = Arc::clone(&five);
    /// ```
    #[inline]
    fn clone<'a>(&'a self) -> Arc<T, A>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]Arc_share::<T, A>('a, t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& Arc_own::<T, A>(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        //@ open Arc_share::<T, A>('a, t, self);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]std::alloc::Allocator_share('a, t, &(*self).alloc, ?aid);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
        //@ assert [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ open_frac_borrow('a, Arc_ptr_bc(self, nnp), qa / 2);
        //@ open [?qnnp]Arc_ptr_bc::<T, A>(self, nnp)();
        // Using a relaxed ordering is alright here, as knowledge of the
        // original reference prevents other threads from erroneously deleting
        // the object.
        let old_size;
        {
            /*@
            pred Frame() = [qa / 2]lifetime_token('a) &*&
                [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                [_]frac_borrow('a, strong_ticket_(sg, dk, frac)) &*&
                [_]frac_borrow('a, lifetime_token_(frac, dk));
            pred GhostPost(rv: usize) =
                ticket(dlft_pred, sg, ?frac1) &*& [frac1]dlft_pred(sg, some(dk));
            @*/
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_fetch_add_relaxed_ghop(&(*ptr).strong, 1, Frame, GhostPost)() {
                open Frame();
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                Arc_is_shared_from_borrow(sg, dk, frac);
                assert arc_atomic_cas::AtomicUsize(&(*ptr).strong, ?v0);
                if v0 > isize::MAX as usize {
                    // Documented Rust Arc overflow assumption (arc.rs L2536, TRUSTED-MODEL.md §3.3):
                    // fewer than isize::MAX concurrent threads execute fetch_add before hitting abort().
                    assume(v0 < usize::MAX);
                } else {}
                mod_eq_plus_one(v0, usize::MAX);
                assert arc_atomic_cas::is_AtomicUsize_fetch_add_op(?op, _, _, _, ?Q);
                op();
                assert Q(?rv);
                create_ticket(dlft_pred, sg);
                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                close_atomic_space(Marc);
                close Frame();
                close GhostPost(rv);
            };
            @*/
            //@ close Frame();
            old_size = self.inner().strong.fetch_add(1, Relaxed); //~ignore_ref_creation
            //@ open Frame();
            //@ open GhostPost(old_size);
        }

        if old_size > MAX_REFCOUNT {
            intrinsics::abort();
        }

        let ptr_val = self.ptr;
        //@ close [qnnp]Arc_ptr_bc::<T, A>(self, nnp)();
        //@ close_frac_borrow(qnnp, Arc_ptr_bc(self, nnp));
        let a_clone = unsafe { Allocator_clone_from_share__VeriFast_wrapper(&self.alloc) }; //~ignore_ref_creation
        // SAFETY: Pointer is valid & allocator corresponds to the one used to allocate it.
        let r = unsafe { Self::from_inner_in(ptr_val, a_clone) };
        //@ close exists(false);
        //@ close Arc_own::<T, A>(t, r);
        r
    }
}

#[unstable(feature = "ergonomic_clones", issue = "132290")]
impl<T: ?Sized, A: AllocatorClone> UseCloned for Arc<T, A> {}

#[unstable(feature = "share_trait", issue = "156756")]
impl<T: ?Sized, A: AllocatorClone> Share for Arc<T, A> {}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized, A: Allocator> Deref for Arc<T, A> {
    type Target = T;

    #[inline]
    fn deref<'a>(&'a self) -> &'a T
    //@ req [?qa]lifetime_token('a) &*& [_]Arc_share::<T, A>('a, ?t, self);
    //@ ens [qa]lifetime_token('a) &*& [_](<T>.share)('a, t, result);
    //@ on_unwind_ens false;
    {
        //@ open Arc_share::<T, A>('a, t, self);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        //@ assert [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ open_frac_borrow('a, Arc_ptr_bc(self, nnp), qa / 2);
        //@ open [?qnnp]Arc_ptr_bc::<T, A>(self, nnp)();
        //@ frac_borrow_lft_incl('a, frac, dk);
        //@ produce_type_interp::<T>();
        //@ share_mono_unsized::<T>(dk, 'a, ot, &(*ptr).data);
        //@ if ot != t { Sync_sync_unsized::<T>('a, ot, t, &(*ptr).data); } else {}
        //@ leak type_interp::<T>();
        let r = &self.inner().data; //~ignore_ref_creation
        //@ close [qnnp]Arc_ptr_bc::<T, A>(self, nnp)();
        //@ close_frac_borrow(qnnp, Arc_ptr_bc(self, nnp));
        r //~ignore_ref_creation
    }
}

// The API of this pointer type enforces that if the `T` is pinned, then *all*
// clones of this `Arc<T>` are wrapped as `Pin<Arc<T>>`. Since an `&Arc<T>`
// could be used to obtain an `Arc<T>` that is not wrapped in `Pin` (and later
// used with `Arc::get_mut`), this means that this type treats `&Arc<T>` as
// evidence that the `T` is not pinned. The implementations of various traits
// are written accordingly. Since this type is not fundamental, downstream
// crates cannot provide malicious implementations of any of the traits relevant
// for `Pin`.
#[unstable(feature = "pin_coerce_unsized_trait", issue = "150112")]
unsafe impl<T: ?Sized, A: StaticAllocator> PinSafePointer for Arc<T, A> {}

#[unstable(feature = "deref_pure_trait", issue = "87121")]
unsafe impl<T: ?Sized, A: Allocator> DerefPure for Arc<T, A> {}

#[unstable(feature = "legacy_receiver_trait", issue = "none")]
impl<T: ?Sized> LegacyReceiver for Arc<T> {}

#[cfg(not(no_global_oom_handling))]
impl<T: ?Sized + CloneToUninit, A: AllocatorClone> Arc<T, A> {
    /// Makes a mutable reference into the given `Arc`.
    ///
    /// If there are other `Arc` pointers to the same allocation, then `make_mut` will
    /// [`clone`] the inner value to a new allocation to ensure unique ownership.  This is also
    /// referred to as clone-on-write.
    ///
    /// However, if there are no other `Arc` pointers to this allocation, but some [`Weak`]
    /// pointers, then the [`Weak`] pointers will be dissociated and the inner value will not
    /// be cloned.
    ///
    /// See also [`get_mut`], which will fail rather than cloning the inner value
    /// or dissociating [`Weak`] pointers.
    ///
    /// [`clone`]: Clone::clone
    /// [`get_mut`]: Arc::get_mut
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let mut data = Arc::new(5);
    ///
    /// *Arc::make_mut(&mut data) += 1;         // Won't clone anything
    /// let mut other_data = Arc::clone(&data); // Won't clone inner data
    /// *Arc::make_mut(&mut data) += 1;         // Clones inner data
    /// *Arc::make_mut(&mut data) += 1;         // Won't clone anything
    /// *Arc::make_mut(&mut other_data) *= 2;   // Won't clone anything
    ///
    /// // Now `data` and `other_data` point to different allocations.
    /// assert_eq!(*data, 8);
    /// assert_eq!(*other_data, 12);
    /// ```
    ///
    /// [`Weak`] pointers will be dissociated:
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let mut data = Arc::new(75);
    /// let weak = Arc::downgrade(&data);
    ///
    /// assert!(75 == *data);
    /// assert!(75 == *weak.upgrade().unwrap());
    ///
    /// *Arc::make_mut(&mut data) += 1;
    ///
    /// assert!(76 == *data);
    /// assert!(weak.upgrade().is_none());
    /// ```
    #[inline]
    #[stable(feature = "arc_unique", since = "1.4.0")]
    pub fn make_mut(this: &mut Self) -> &mut T {
        let size_of_val = size_of_val::<T>(&**this);

        // Note that we hold both a strong reference and a weak reference.
        // Thus, releasing our strong reference only will not, by itself, cause
        // the memory to be deallocated.
        //
        // Use Acquire to ensure that we see any writes to `weak` that happen
        // before release writes (i.e., decrements) to `strong`. Since we hold a
        // weak count, there's no chance the ArcInner itself could be
        // deallocated.
        if this.inner().strong.compare_exchange(1, 0, Acquire, Relaxed).is_err() {
            // Another strong pointer exists, so we must clone.
            *this = Arc::clone_from_ref_in(&**this, this.alloc.clone());
        } else if this.inner().weak.load(Relaxed) != 1 {
            // Relaxed suffices in the above because this is fundamentally an
            // optimization: we are always racing with weak pointers being
            // dropped. Worst case, we end up allocated a new Arc unnecessarily.

            // We removed the last strong ref, but there are additional weak
            // refs remaining. We'll move the contents to a new Arc, and
            // invalidate the other weak refs.

            // Note that it is not possible for the read of `weak` to yield
            // usize::MAX (i.e., locked), since the weak count can only be
            // locked by a thread with a strong reference.

            // Guard against panics while using the allocator.
            // If we unwind before the Arc is overwritten, we expose a strong
            // count of 0, resulting in a UAF (#155746, #157203).
            // Until the new Arc is written, the old Arc must remain valid
            struct Guard<'a, T: ?Sized> {
                inner: &'a ArcInner<T>,
            }
            impl<'a, T: ?Sized> Drop for Guard<'a, T> {
                fn drop(&mut self) {
                    self.inner.strong.store(1, Release);
                }
            }
            let guard = Guard { inner: this.inner() };

            // Can just steal the data, all that's left is Weaks
            // Note that this can panic in two ways:
            // - The allocation can fail
            // - The allocator clone can fail
            let mut in_progress: UniqueArcUninit<T, A> =
                UniqueArcUninit::new(&**this, this.alloc.clone());

            // ignore-tidy-undocumented-unsafe
            unsafe {
                // Initialize `in_progress` with move of **this.
                // We have to express this in terms of bytes because `T: ?Sized`; there is no
                // operation that just copies a value based on its `size_of_val()`.
                ptr::copy_nonoverlapping(
                    ptr::from_ref(&**this).cast::<u8>(),
                    in_progress.data_ptr().cast::<u8>(),
                    size_of_val,
                );

                // We are now safe from panics.
                mem::forget(guard);

                // Materialize our own implicit weak pointer, so that it can clean
                // up the ArcInner as needed.
                // Make sure the allocator is not leaked when the Arc is overwritten.
                // Only drop at the end of the scope to avoid panics.
                let _weak = Weak { ptr: this.ptr, alloc: ptr::read(&this.alloc) };

                ptr::write(this, in_progress.into_arc());
            }
        } else {
            // We were the sole reference of either kind; bump back up the
            // strong ref count.
            this.inner().strong.store(1, Release);
        }

        // SAFETY: As with `get_mut()`, our reference was
        // either unique to begin with, or became one upon cloning the contents.
        unsafe { Self::get_mut_unchecked(this) }
    }
}

impl<T: Clone, A: Allocator> Arc<T, A> {
    /// If we have the only reference to `T` then unwrap it. Otherwise, clone `T` and return the
    /// clone.
    ///
    /// Assuming `arc_t` is of type `Arc<T>`, this function is functionally equivalent to
    /// `(*arc_t).clone()`, but will avoid cloning the inner value where possible.
    ///
    /// # Examples
    ///
    /// ```
    /// # use std::{ptr, sync::Arc};
    /// let inner = String::from("test");
    /// let ptr = inner.as_ptr();
    ///
    /// let arc = Arc::new(inner);
    /// let inner = Arc::unwrap_or_clone(arc);
    /// // The inner value was not cloned
    /// assert!(ptr::eq(ptr, inner.as_ptr()));
    ///
    /// let arc = Arc::new(inner);
    /// let arc2 = arc.clone();
    /// let inner = Arc::unwrap_or_clone(arc);
    /// // Because there were 2 references, we had to clone the inner value.
    /// assert!(!ptr::eq(ptr, inner.as_ptr()));
    /// // `arc2` is the last reference, so when we unwrap it we get back
    /// // the original `String`.
    /// let inner = Arc::unwrap_or_clone(arc2);
    /// assert!(ptr::eq(ptr, inner.as_ptr()));
    /// ```
    #[inline]
    #[stable(feature = "arc_unwrap_or_clone", since = "1.76.0")]
    pub fn unwrap_or_clone(this: Self) -> T {
        Arc::try_unwrap(this).unwrap_or_else(|arc| (*arc).clone())
    }
}

impl<T: ?Sized, A: Allocator> Arc<T, A> {
    /// Returns a mutable reference into the given `Arc`, if there are
    /// no other `Arc` or [`Weak`] pointers to the same allocation.
    ///
    /// Returns [`None`] otherwise, because it is not safe to
    /// mutate a shared value.
    ///
    /// See also [`make_mut`][make_mut], which will [`clone`][clone]
    /// the inner value when there are other `Arc` pointers.
    ///
    /// [make_mut]: Arc::make_mut
    /// [clone]: Clone::clone
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let mut x = Arc::new(3);
    /// *Arc::get_mut(&mut x).unwrap() = 4;
    /// assert_eq!(*x, 4);
    ///
    /// let _y = Arc::clone(&x);
    /// assert!(Arc::get_mut(&mut x).is_none());
    /// ```
    #[inline]
    #[stable(feature = "arc_unique", since = "1.4.0")]
    pub fn get_mut<'a>(this: &'a mut Self) -> Option<&'a mut T>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& full_borrow('a, Arc_full_borrow_content::<T, A>(t, this));
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& <std::option::Option<&'a mut T>>.own(t, result);
    //@ on_unwind_ens false;
    {
        //@ let klong = open_full_borrow_strong('a, Arc_full_borrow_content::<T, A>(t, this), qa);
        //@ open Arc_full_borrow_content::<T, A>(t, this)();
        //@ close Arc_is_unique_req::<T, A>('a, t, this, true, 0);
        if Self::is_unique(this) { //~ignore_ref_creation
            //@ open Arc_is_unique_ens::<T, A>('a, t, this, true, 0, true);
            //@ assert (*this).ptr |-> ?nnp &*& (*this).alloc |-> ?alloc &*& [_]exists::<*ArcInner<T>>(?ptr);
            //@ assert std::alloc::Allocator(t, alloc, ?aid);
            //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
            //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
            //@ produce_type_interp::<T>();
            //@ if ot != t { open_full_borrow_content_unsized::<T>(ot, &(*ptr).data); assert (*ptr).data |-> ?v0; Send_send_unsized::<T>(ot, t, v0); close_full_borrow_content_unsized::<T>(t, &(*ptr).data); } else {}
            // SAFETY: We're guaranteed that the pointer
            // returned is the *only* pointer that will ever be returned to T. Our
            // reference count is guaranteed to be 1 at this point, and we required
            // the Arc itself to be `mut`, so we're returning the only possible
            // reference to the inner data.
            //@ close exists(t);
            let data_ref = unsafe { Arc::get_mut_unchecked(this) }; //~ignore_ref_creation
            /*@
            {
                pred Ctx() =
                    type_interp::<T>() &*&
                    (*this).ptr |-> nnp &*&
                    (*this).alloc |-> alloc &*&
                    struct_Arc_padding::<T, A>(this) &*&
                    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
                    [_]exists(ptr) &*&
                    std::alloc::Allocator(t, alloc, aid) &*&
                    [_]ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr) &*&
                    (ot == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
                    [1/2]ghost_cell(ig, ModeExclusive);
                close Ctx();
                produce_lem_ptr_chunk full_borrow_convert_strong(
                    Ctx,
                    (<T>.full_borrow_content)(t, data_ref),
                    klong,
                    Arc_full_borrow_content::<T, A>(t, this)
                )() {
                    open Ctx();
                    if ot != t {
                        open_full_borrow_content_unsized::<T>(t, data_ref);
                        assert *data_ref |-> ?v1;
                        Send_send_unsized::<T>(t, ot, v1);
                        close_full_borrow_content_unsized::<T>(ot, &(*ptr).data);
                    } else {}
                    leak type_interp::<T>();
                    close exists(true);
                    close Arc_own::<T, A>(t, Arc::<T, A> { ptr: nnp, alloc });
                    close Arc_full_borrow_content::<T, A>(t, this)();
                } {
                    close_full_borrow_strong(klong, Arc_full_borrow_content::<T, A>(t, this), (<T>.full_borrow_content)(t, data_ref));
                }
            }
            @*/
            //@ full_borrow_mono(klong, 'a, (<T>.full_borrow_content)(t, data_ref));
            //@ close_ref_mut_own_unsized::<'a, T>(t, data_ref);
            let ret = Some(data_ref);
            //@ close std::option::Option_own::<&'a mut T>(t, ret);
            ret
        } else {
            //@ open Arc_is_unique_ens::<T, A>('a, t, this, true, 0, false);
            //@ close Arc_full_borrow_content::<T, A>(t, this)();
            /*@
            {
                pred Ctx() = true;
                close Ctx();
                produce_lem_ptr_chunk full_borrow_convert_strong(
                    Ctx,
                    Arc_full_borrow_content::<T, A>(t, this),
                    klong,
                    Arc_full_borrow_content::<T, A>(t, this)
                )() {
                    open Ctx();
                } {
                    close_full_borrow_strong(klong, Arc_full_borrow_content::<T, A>(t, this), Arc_full_borrow_content::<T, A>(t, this));
                }
            }
            @*/
            //@ leak full_borrow(klong, Arc_full_borrow_content::<T, A>(t, this));
            //@ close std::option::Option_own::<&'a mut T>(t, std::option::Option::None);
            None
        }
    }

    /// Returns a mutable reference into the given `Arc`,
    /// without any check.
    ///
    /// See also [`get_mut`], which is safe and does appropriate checks.
    ///
    /// [`get_mut`]: Arc::get_mut
    ///
    /// # Safety
    ///
    /// If any other `Arc` or [`Weak`] pointers to the same allocation exist, then
    /// they must not be dereferenced or have active borrows for the duration
    /// of the returned borrow, and their inner type must be exactly the same as the
    /// inner type of this Arc (including lifetimes). This is trivially the case if no
    /// such pointers exist, for example immediately after `Arc::new`.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(get_mut_unchecked)]
    ///
    /// use std::sync::Arc;
    ///
    /// let mut x = Arc::new(String::new());
    /// unsafe {
    ///     Arc::get_mut_unchecked(&mut x).push_str("foo")
    /// }
    /// assert_eq!(*x, "foo");
    /// ```
    /// Other `Arc` pointers to the same allocation must be to the same type.
    /// ```no_run
    /// #![feature(get_mut_unchecked)]
    ///
    /// use std::sync::Arc;
    ///
    /// let x: Arc<str> = Arc::from("Hello, world!");
    /// let mut y: Arc<[u8]> = x.clone().into();
    /// unsafe {
    ///     // this is Undefined Behavior, because x's inner type is str, not [u8]
    ///     Arc::get_mut_unchecked(&mut y).fill(0xff); // 0xff is invalid in UTF-8
    /// }
    /// println!("{}", &*x); // Invalid UTF-8 in a str
    /// ```
    /// Other `Arc` pointers to the same allocation must be to the exact same type, including lifetimes.
    /// ```no_run
    /// #![feature(get_mut_unchecked)]
    ///
    /// use std::sync::Arc;
    ///
    /// let x: Arc<&str> = Arc::new("Hello, world!");
    /// {
    ///     let s = String::from("Oh, no!");
    ///     let mut y: Arc<&str> = x.clone();
    ///     unsafe {
    ///         // this is Undefined Behavior, because x's inner type
    ///         // is &'long str, not &'short str
    ///         *Arc::get_mut_unchecked(&mut y) = &s;
    ///     }
    /// }
    /// println!("{}", &*x); // Use-after-free
    /// ```
    #[inline]
    #[unstable(feature = "get_mut_unchecked", issue = "63292")]
    pub unsafe fn get_mut_unchecked<'a>(this: &'a mut Self) -> &'a mut T
    //@ req [?f](*this).ptr |-> ?nnp &*& pointer_within_limits(&(*nnp.as_ptr()).data) == true &*& exists::<thread_id_t>(?t) &*& ((<T>.full_borrow_content)(t, &(*nnp.as_ptr()).data))();
    //@ ens [f](*this).ptr |-> nnp &*& result == &(*nnp.as_ptr()).data &*& ((<T>.full_borrow_content)(t, result))();
    //@ on_unwind_ens false;
    {
        // We are careful to *not* create a reference covering the "count" fields, as
        // this would alias with concurrent access to the reference counts (e.g. by `Weak`).
        // ignore-tidy-undocumented-unsafe
        unsafe { &mut (*NonNull_as_ptr__VeriFast_wrapper(this.ptr)).data } //~ignore_ref_creation
    }

    /// Determine whether this is the unique reference to the underlying data.
    ///
    /// Returns `true` if there are no other `Arc` or [`Weak`] pointers to the same allocation;
    /// returns `false` otherwise.
    ///
    /// If this function returns `true`, then it is guaranteed to be safe to call [`get_mut_unchecked`]
    /// on this `Arc`, as long as no clones occur in between.
    ///
    /// The result can become stale if another thread can call `clone` or
    /// `downgrade` through a shared reference. Make sure you have exclusive
    /// access to the `Arc`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let x = Arc::new(3);
    /// assert!(Arc::is_unique(&x));
    ///
    /// let y = Arc::clone(&x);
    /// assert!(!Arc::is_unique(&x));
    /// drop(y);
    ///
    /// // Weak references also count, because they could be upgraded at any time.
    /// let z = Arc::downgrade(&x);
    /// assert!(!Arc::is_unique(&x));
    /// ```
    ///
    /// # Pointer invalidation
    ///
    /// This function will always return the same value as `Arc::get_mut(arc).is_some()`. However,
    /// unlike that operation it does not produce any mutable references to the underlying data,
    /// meaning no pointers to the data inside the `Arc` are invalidated by the call. Thus, the
    /// following code is valid:
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let arc = Arc::new(5);
    /// let pointer: *const i32 = &*arc;
    /// assert!(Arc::is_unique(&arc));
    /// assert_eq!(unsafe { *pointer }, 5);
    /// ```
    ///
    /// The following changes would make the example unsound:
    ///
    /// - Using `Arc::get_mut` to create a mutable reference while also accessing the value
    ///   through `pointer`.
    /// - Dropping `arc` before dereferencing `pointer`, leaving it dangling.
    ///
    /// # Atomic orderings
    ///
    /// Concurrent drops to other `Arc` pointers to the same allocation will synchronize with this
    /// call - that is, this call performs an `Acquire` operation on the underlying strong and weak
    /// ref counts. This ensures that calling `get_mut_unchecked` is safe.
    ///
    /// Note that this operation requires locking the weak ref count, so concurrent calls to
    /// `downgrade` may spin-loop for a short period of time.
    ///
    /// [`get_mut_unchecked`]: Self::get_mut_unchecked
    #[inline]
    #[stable(feature = "arc_is_unique", since = "1.101.0")]
    pub fn is_unique<'a>(this: &'a Self) -> bool
    //@ req Arc_is_unique_req::<T, A>(?k, ?t, this, ?owned, ?qa);
    //@ ens Arc_is_unique_ens::<T, A>(k, t, this, owned, qa, result);
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        close Arc_is_unique_req::<T, A>('a, _t, this, false, _q_a);
        let r = call();
        open Arc_is_unique_ens::<T, A>('a, _t, this, false, _q_a, r);
    }
    @*/
    {
        //@ open Arc_is_unique_req::<T, A>(k, t, this, owned, qa);
        /*@
        if owned {
            open Arc_own::<T, A>(t, _);
            assert (*this).ptr |-> ?nnp &*& (*this).alloc |-> ?alloc &*& [_]exists::<*ArcInner<T>>(?ptr);
            assert std::alloc::Allocator(t, alloc, ?aid);
            assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
            open exists::<bool>(?exclusive);
            open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
            close UniqueState::<T>(ig, sg, lg, ot, ptr, false, exclusive);
            close exists(exclusive);
            close exists(nnp);
            close exists(ptr);
            close exists(aid);
            close exists(ig);
            close exists(sg);
            close exists(wg);
            close exists(lg);
            close exists(img);
            close exists(lay);
            close exists(ot);
        } else {
            open Arc_share::<T, A>(k, t, this);
            assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
            assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
            assert [_]exists::<lifetime_t>(?dk) &*& [_]exists::<real>(?frac);
            open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
            open_frac_borrow(k, Arc_ptr_bc(this, nnp), qa / 2);
            open [?qnnp]Arc_ptr_bc::<T, A>(this, nnp)();
            close SharedLockState(k, sg, lg, dk, frac, qa / 2, false);
            close ArcPtrFrac(qnnp);
            close exists(dk);
            close exists(frac);
            close exists(nnp);
            close exists(ptr);
            close exists(aid);
            close exists(ig);
            close exists(sg);
            close exists(wg);
            close exists(lg);
            close exists(img);
            close exists(lay);
            close exists(ot);
        }
        @*/
        //@ open exists::<thread_id_t>(?ot);
        //@ open exists::<std::alloc::Layout>(?lay);
        //@ open exists::<i32>(?img);
        //@ open exists::<i32>(?lg);
        //@ open exists::<i32>(?wg);
        //@ open exists::<i32>(?sg);
        //@ open exists::<i32>(?ig);
        //@ open exists::<std::alloc::alloc_id_t>(?aid);
        //@ open exists::<*ArcInner<T>>(?ptr);
        //@ open exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp);
        // lock the weak pointer count if we appear to be the sole weak pointer
        // holder.
        //
        // The acquire label here ensures a happens-before relationship with any
        // writes to `strong` (in particular in `Weak::upgrade`) prior to decrements
        // of the `weak` count (via `Weak::drop`, which uses release). If the upgraded
        // weak ref was never dropped, the CAS here will fail so we do not care to synchronize.
        let locked_ok;
        {
            /*@
            pred Pre() = [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                if owned {
                    exists::<bool>(?excl) &*& UniqueState::<T>(ig, sg, lg, ot, ptr, false, excl)
                } else {
                    exists::<real>(?frac) &*& exists::<lifetime_t>(?dk) &*&
                    SharedLockState(k, sg, lg, dk, frac, qa / 2, false) &*&
                    [_]frac_borrow(k, lifetime_token_(frac, dk))
                };
            pred PostOk(rv: usize) =
                if owned {
                    exists::<bool>(?excl) &*& UniqueState::<T>(ig, sg, lg, ot, ptr, true, excl)
                } else {
                    exists::<real>(?frac) &*& exists::<lifetime_t>(?dk) &*&
                    SharedLockState(k, sg, lg, dk, frac, qa / 2, true) &*&
                    [_]frac_borrow(k, lifetime_token_(frac, dk))
                };
            pred PostErrAcq(rv: usize) = true;
            @*/
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_compare_exchange_ghop(&(*ptr).weak, 1, usize::MAX, Pre, PostOk, PostErrAcq)() {
                open Pre();
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                assert arc_atomic_cas::is_AtomicUsize_compare_exchange_op(?op, _, _, _, _, ?Q);
                if owned {
                    open exists::<bool>(?excl);
                    open UniqueState::<T>(ig, sg, lg, ot, ptr, false, excl);
                    if excl {
                        op();
                        assert Q(?rv);
                        match rv {
                            Result::Ok(v_ok) => {
                                merge_fractions ghost_cell::<arc_mode>(ig, _);
                                ghost_cell_mutate(ig, ModeExclusiveLocked);
                                ghost_cell_mutate::<weak_lock_state>(lg, LockExcl);
                                close UniqueState::<T>(ig, sg, lg, ot, ptr, true, true);
                                close exists(true);
                                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                                close_atomic_space(Marc);
                                close PostOk(v_ok);
                            }
                            Result::Err(v_err) => {}
                        }
                    } else {
                        assert ticket(dlft_pred, sg, ?frac) &*& [frac]dlft_pred(sg, some(?dk));
                        counting_match_fraction(dlft_pred, sg);
                        assert shared_weak_lock(lg, sg, dk, ?locked);
                        open shared_weak_lock(lg, sg, dk, locked);
                        op();
                        assert Q(?rv);
                        match rv {
                            Result::Ok(v_ok) => {
                                open [frac]dlft_pred(sg, some(dk));
                                ghost_cell_fraction_info(sg);
                                ghost_cell_mutate::<weak_lock_state>(lg, LockShared(frac / 2));
                                close shared_weak_lock(lg, sg, dk, true);
                                close UniqueState::<T>(ig, sg, lg, ot, ptr, true, false);
                                close exists(false);
                                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                                close_atomic_space(Marc);
                                close PostOk(v_ok);
                            }
                            Result::Err(v_err) => {
                                close shared_weak_lock(lg, sg, dk, locked);
                                close UniqueState::<T>(ig, sg, lg, ot, ptr, false, false);
                                close exists(false);
                                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                                close_atomic_space(Marc);
                                close Pre();
                                close PostErrAcq(v_err);
                            }
                        }
                    }
                } else {
                    open exists::<real>(?frac);
                    open exists::<lifetime_t>(?dk);
                    open SharedLockState(k, sg, lg, dk, frac, qa / 2, false);
                    Arc_is_shared_from_borrow(sg, dk, frac);
                    assert shared_weak_lock(lg, sg, dk, ?locked);
                    open shared_weak_lock(lg, sg, dk, locked);
                    op();
                    assert Q(?rv);
                    match rv {
                        Result::Ok(v_ok) => {
                            open_frac_borrow_m(k, strong_ticket_(sg, dk, frac), qa / 2);
                            open [?qf]strong_ticket_(sg, dk, frac)();
                            ghost_cell_fraction_info(sg);
                            ghost_cell_mutate::<weak_lock_state>(lg, LockShared(qf * frac / 2));
                            close shared_weak_lock(lg, sg, dk, true);
                            close SharedLockState(k, sg, lg, dk, frac, qa / 2, true);
                            close exists(dk);
                            close exists(frac);
                            close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                            close_atomic_space(Marc);
                            close PostOk(v_ok);
                        }
                        Result::Err(v_err) => {
                            close shared_weak_lock(lg, sg, dk, locked);
                            close SharedLockState(k, sg, lg, dk, frac, qa / 2, false);
                            close exists(dk);
                            close exists(frac);
                            close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                            close_atomic_space(Marc);
                            close Pre();
                            close PostErrAcq(v_err);
                        }
                    }
                }
            };
            @*/
            //@ close Pre();
            let lock_res = this.inner().weak.compare_exchange(1, usize::MAX, Acquire, Relaxed); //~ignore_ref_creation
            locked_ok = lock_res.is_ok(); //~ignore_ref_creation
            /*@
            match lock_res {
                Result::Ok(v_res) => { open PostOk(v_res); }
                Result::Err(v_res) => {
                    open Pre();
                    arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostErrAcq, v_res));
                }
            }
            @*/
        }

        if locked_ok {
            // This needs to be an `Acquire` to synchronize with the decrement of the `strong`
            // counter in `drop` -- the only access that happens when any but the last reference
            // is being dropped.
            let s_val;
            {
                /*@
                pred Pre2() = [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                    if owned {
                        exists::<bool>(?excl) &*& UniqueState::<T>(ig, sg, lg, ot, ptr, true, excl)
                    } else {
                        exists::<real>(?frac) &*& exists::<lifetime_t>(?dk) &*&
                        SharedLockState(k, sg, lg, dk, frac, qa / 2, true) &*&
                        [_]frac_borrow(k, lifetime_token_(frac, dk))
                    };
                pred Post2(rv: usize) =
                    if owned {
                        UniqueState::<T>(ig, sg, lg, ot, ptr, true, rv == 1)
                    } else {
                        exists::<real>(?frac) &*& exists::<lifetime_t>(?dk) &*&
                        SharedLockState(k, sg, lg, dk, frac, qa / 2, true) &*&
                        [_]frac_borrow(k, lifetime_token_(frac, dk))
                    };
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_ghop(&(*ptr).strong, Pre2, Post2)() {
                    open Pre2();
                    open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                    open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                    assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                    if owned {
                        open exists::<bool>(?excl);
                        open UniqueState::<T>(ig, sg, lg, ot, ptr, true, excl);
                        if excl {
                            op();
                            assert Q(?rv);
                            close UniqueState::<T>(ig, sg, lg, ot, ptr, true, true);
                        } else {
                            assert ticket(dlft_pred, sg, ?frac) &*& [frac]lifetime_token(?dk);
                            let qp = close_dlft_pred_some(sg, dk);
                            counting_match_fraction(dlft_pred, sg);
                            open [qp]dlft_pred(sg, some(dk));
                            assert shared_weak_lock(lg, sg, dk, ?locked);
                            open shared_weak_lock(lg, sg, dk, locked);
                            op();
                            assert Q(?rv);
                            if rv == 1 {
                                close [frac]dlft_pred(sg, some(dk));
                                destroy_ticket(dlft_pred, sg);
                                stop_counting(dlft_pred, sg);
                                open dlft_pred(sg, some(dk));
                                end_lifetime_m(dk);
                                borrow_end_m(dk, (<T>.full_borrow_content)(ot, &(*ptr).data));
                                ghost_cell_mutate(sg, none);
                                close dlft_pred(sg, none);
                                start_counting(dlft_pred, sg);
                                ghost_cell_mutate::<weak_lock_state>(lg, LockExcl);
                                merge_fractions ghost_cell::<arc_mode>(ig, _);
                                ghost_cell_mutate(ig, ModeExclusiveLocked);
                                close UniqueState::<T>(ig, sg, lg, ot, ptr, true, true);
                            } else {
                                close shared_weak_lock(lg, sg, dk, true);
                                close UniqueState::<T>(ig, sg, lg, ot, ptr, true, false);
                            }
                        }
                        close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                        close_atomic_space(Marc);
                        assert Q(?res_r);
                        close Post2(res_r);
                    } else {
                        open exists::<real>(?frac);
                        open exists::<lifetime_t>(?dk);
                        open SharedLockState(k, sg, lg, dk, frac, qa / 2, true);
                        assert [?qf]ticket(dlft_pred, sg, frac);
                        assert [1/2]ghost_cell::<arc_mode>(ig, ?mode);
                        match mode {
                            ModeShared(dk0) => {
                                assert shared_weak_lock(lg, sg, dk0, ?locked);
                                open shared_weak_lock(lg, sg, dk0, locked);
                                merge_fractions ghost_cell::<option<lifetime_t>>(sg, _);
                                op();
                                assert Q(?rv);
                                close shared_weak_lock(lg, sg, dk, true);
                                close SharedLockState(k, sg, lg, dk, frac, qa / 2, true);
                                close exists(dk);
                                close exists(frac);
                                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                                close_atomic_space(Marc);
                                close Post2(rv);
                            }
                            ModeExclusive => { merge_fractions ghost_cell::<weak_lock_state>(lg, _); ghost_cell_fraction_info(lg); }
                            ModeExclusiveLocked => { merge_fractions ghost_cell::<weak_lock_state>(lg, _); ghost_cell_fraction_info(lg); }
                            ModeDataOut => { merge_fractions ghost_cell::<weak_lock_state>(lg, _); ghost_cell_fraction_info(lg); }
                            ModeDataDropped => { merge_fractions ghost_cell::<weak_lock_state>(lg, _); ghost_cell_fraction_info(lg); }
                            ModeDealloced => { merge_fractions ghost_cell::<weak_lock_state>(lg, _); ghost_cell_fraction_info(lg); }
                        }
                    }
                };
                @*/
                //@ close Pre2();
                s_val = this.inner().strong.load(Acquire); //~ignore_ref_creation
                //@ open Post2(s_val);
            }
            let unique = s_val == 1;

            // The release write here synchronizes with a read in `downgrade`,
            // effectively preventing the above read of `strong` from happening
            // after the write.
            {
                /*@
                pred Pre3() = [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                    if owned {
                        UniqueState::<T>(ig, sg, lg, ot, ptr, true, unique)
                    } else {
                        exists::<real>(?frac) &*& exists::<lifetime_t>(?dk) &*&
                        SharedLockState(k, sg, lg, dk, frac, qa / 2, true) &*&
                        [_]frac_borrow(k, lifetime_token_(frac, dk))
                    };
                pred Post3() =
                    if owned {
                        UniqueState::<T>(ig, sg, lg, ot, ptr, false, unique)
                    } else {
                        exists::<real>(?frac) &*& exists::<lifetime_t>(?dk) &*&
                        SharedLockState(k, sg, lg, dk, frac, qa / 2, false) &*&
                        [_]frac_borrow(k, lifetime_token_(frac, dk))
                    };
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_store_ghop(&(*ptr).weak, 1, Pre3, Post3)() {
                    open Pre3();
                    open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                    open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                    assert arc_atomic_cas::is_AtomicUsize_store_op(?op, _, _, _, ?Q);
                    if owned {
                        open UniqueState::<T>(ig, sg, lg, ot, ptr, true, unique);
                        if unique {
                            merge_fractions ghost_cell::<arc_mode>(ig, _);
                            ghost_cell_mutate(ig, ModeExclusive);
                            ghost_cell_mutate::<weak_lock_state>(lg, LockFree);
                            op();
                            close UniqueState::<T>(ig, sg, lg, ot, ptr, false, true);
                        } else {
                            assert ticket(dlft_pred, sg, ?frac) &*& [frac]lifetime_token(?dk);
                            let qp = close_dlft_pred_some(sg, dk);
                            counting_match_fraction(dlft_pred, sg);
                            open [qp]dlft_pred(sg, some(dk));
                            assert shared_weak_lock(lg, sg, dk, ?locked);
                            open shared_weak_lock(lg, sg, dk, locked);
                            ghost_cell_mutate::<weak_lock_state>(lg, LockFree);
                            close shared_weak_lock(lg, sg, dk, false);
                            close [frac]dlft_pred(sg, some(dk));
                            op();
                            close UniqueState::<T>(ig, sg, lg, ot, ptr, false, false);
                        }
                        close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                        close_atomic_space(Marc);
                        close Post3();
                    } else {
                        open exists::<real>(?frac);
                        open exists::<lifetime_t>(?dk);
                        open SharedLockState(k, sg, lg, dk, frac, qa / 2, true);
                        assert [?qf]ticket(dlft_pred, sg, frac);
                        assert [1/2]ghost_cell::<arc_mode>(ig, ?mode);
                        match mode {
                            ModeShared(dk0) => {
                                assert shared_weak_lock(lg, sg, dk0, ?locked);
                                open shared_weak_lock(lg, sg, dk0, locked);
                                merge_fractions ghost_cell::<option<lifetime_t>>(sg, _);
                                ghost_cell_mutate::<weak_lock_state>(lg, LockFree);
                                close shared_weak_lock(lg, sg, dk, false);
                                close [qf]strong_ticket_(sg, dk, frac)();
                                close_frac_borrow_m(qf, strong_ticket_(sg, dk, frac));
                                op();
                                close SharedLockState(k, sg, lg, dk, frac, qa / 2, false);
                                close exists(dk);
                                close exists(frac);
                                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                                close_atomic_space(Marc);
                                close Post3();
                            }
                            ModeExclusive => { merge_fractions ghost_cell::<weak_lock_state>(lg, _); ghost_cell_fraction_info(lg); }
                            ModeExclusiveLocked => { merge_fractions ghost_cell::<weak_lock_state>(lg, _); ghost_cell_fraction_info(lg); }
                            ModeDataOut => { merge_fractions ghost_cell::<weak_lock_state>(lg, _); ghost_cell_fraction_info(lg); }
                            ModeDataDropped => { merge_fractions ghost_cell::<weak_lock_state>(lg, _); ghost_cell_fraction_info(lg); }
                            ModeDealloced => { merge_fractions ghost_cell::<weak_lock_state>(lg, _); ghost_cell_fraction_info(lg); }
                        }
                    }
                };
                @*/
                //@ close Pre3();
                this.inner().weak.store(1, Release); //~ignore_ref_creation
                //@ open Post3();
            }
            /*@
            if owned {
                open UniqueState::<T>(ig, sg, lg, ot, ptr, false, unique);
                if unique {
                    close Arc_is_unique_ens::<T, A>(k, t, this, true, qa, true);
                } else {
                    close exists(false);
                    close Arc_own::<T, A>(t, Arc::<T, A> { ptr: nnp, alloc: (*this).alloc });
                    close Arc_is_unique_ens::<T, A>(k, t, this, true, qa, false);
                }
            } else {
                open SharedLockState(k, sg, lg, ?dk, ?frac, qa / 2, false);
                open ArcPtrFrac(?qnnp);
                close [qnnp]Arc_ptr_bc::<T, A>(this, nnp)();
                close_frac_borrow(qnnp, Arc_ptr_bc(this, nnp));
                close Arc_is_unique_ens::<T, A>(k, t, this, false, qa, unique);
            }
            @*/
            unique
        } else {
            /*@
            if owned {
                open UniqueState::<T>(ig, sg, lg, ot, ptr, false, ?excl);
                close exists(excl);
                close Arc_own::<T, A>(t, Arc::<T, A> { ptr: nnp, alloc: (*this).alloc });
                close Arc_is_unique_ens::<T, A>(k, t, this, true, qa, false);
            } else {
                open SharedLockState(k, sg, lg, ?dk, ?frac, qa / 2, false);
                open ArcPtrFrac(?qnnp);
                close [qnnp]Arc_ptr_bc::<T, A>(this, nnp)();
                close_frac_borrow(qnnp, Arc_ptr_bc(this, nnp));
                close Arc_is_unique_ens::<T, A>(k, t, this, false, qa, false);
            }
            @*/
            false
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
unsafe impl<#[may_dangle] T: ?Sized, A: Allocator> Drop for Arc<T, A> {
    /// Drops the `Arc`.
    ///
    /// This will decrement the strong reference count. If the strong reference
    /// count reaches zero then the only other references (if any) are
    /// [`Weak`], so we `drop` the inner value.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// struct Foo;
    ///
    /// impl Drop for Foo {
    ///     fn drop(&mut self) {
    ///         println!("dropped!");
    ///     }
    /// }
    ///
    /// let foo  = Arc::new(Foo);
    /// let foo2 = Arc::clone(&foo);
    ///
    /// drop(foo);    // Doesn't print anything
    /// drop(foo2);   // Prints "dropped!"
    /// ```
    #[inline]
    fn drop(&mut self)
    //@ req thread_token(?t) &*& Arc_full_borrow_content::<T, A>(t, self)();
    //@ ens thread_token(t) &*& (*self).ptr |-> ?p &*& std::ptr::NonNull_own(t, p) &*& (*self).alloc |-> ?a &*& <A>.own(t, a) &*& struct_Arc_padding(self);
    //@ on_unwind_ens thread_token(t);
    {
        //@ open Arc_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(self);
        //@ open Arc_own::<T, A>(t, ?arc);
        //@ assert [_]exists::<*ArcInner<T>>(?ptr) &*& std::alloc::Allocator(t, arc.alloc, ?aid);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
        //@ open exists::<bool>(?exclusive);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        // Because `fetch_sub` is already atomic, we do not need to synchronize
        // with other threads unless we are going to delete the object. This
        // same logic applies to the below `fetch_sub` to the `weak` count.
        {
            /*@
            pred Pre() = [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                if exclusive {
                    [1/2]ghost_cell(ig, ModeExclusive) &*&
                    ((<T>.full_borrow_content)(ot, &(*ptr).data))()
                } else {
                    ticket(dlft_pred, sg, ?frac) &*& [frac]dlft_pred(sg, some(?dk))
                };
            pred Post(rv: usize) = if rv == 1 {
                    [1/2]ghost_cell(img, 1) &*&
                    ((<T>.full_borrow_content)(ot, &(*ptr).data))()
                } else { true };
            @*/
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_fetch_sub_ghop(&(*ptr).strong, 1, Pre, Post)() {
                open Pre();
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                assert arc_atomic_cas::is_AtomicUsize_fetch_sub_op(?op, _, _, _, ?Q);
                if exclusive {
                    mod_eq_minus_one(1, usize::MAX);
                    op();
                    assert Q(?rv);
                    merge_fractions ghost_cell::<arc_mode>(ig, _);
                    ghost_cell_mutate(ig, ModeDataOut);
                    ghost_cell_mutate(img, 1);
                } else {
                    assert ticket(dlft_pred, sg, ?frac) &*& [frac]dlft_pred(sg, some(?dk));
                    counting_match_fraction(dlft_pred, sg);
                    assert arc_atomic_cas::AtomicUsize(&(*ptr).strong, ?v0);
                    destroy_ticket(dlft_pred, sg);
                    mod_eq_minus_one(v0, usize::MAX);
                    op();
                    assert Q(?rv);
                    if rv == 1 {
                        stop_counting(dlft_pred, sg);
                        open dlft_pred(sg, some(dk));
                        assert shared_weak_lock(lg, sg, dk, ?locked);
                        open shared_weak_lock(lg, sg, dk, locked);
                        if locked {
                            merge_fractions ghost_cell::<option<lifetime_t>>(sg, _);
                            ghost_cell_fraction_info(sg);
                        } else {}
                        end_lifetime_m(dk);
                        borrow_end_m(dk, (<T>.full_borrow_content)(ot, &(*ptr).data));
                        ghost_cell_mutate(sg, none);
                        close dlft_pred(sg, none);
                        start_counting(dlft_pred, sg);
                        merge_fractions ghost_cell::<arc_mode>(ig, _);
                        ghost_cell_mutate(ig, ModeDataOut);
                        ghost_cell_mutate(img, 1);
                    } else {}
                }
                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                close_atomic_space(Marc);
                assert Q(?res_r);
                close Post(res_r);
            };
            @*/
            //@ close Pre();
            let old_strong = self.inner().strong.fetch_sub(1, Release); //~ignore_ref_creation
            if old_strong != 1 {
                //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(Post, old_strong));
                //@ close_NonNull_own_unsized(t, (*self).ptr);
                //@ std::alloc::Allocator_to_own((*self).alloc);
                return;
            }

            acquire!(self.inner().strong);
            //@ open arc_atomic_cas::app_usize(Post, old_strong)();
            //@ open Post(old_strong);
        }

        // Make sure we aren't trying to "drop" the shared static for empty slices
        // used by Default::default.
        debug_assert!(
            !ptr_addr_eq__VeriFast_wrapper(NonNull_as_ptr__VeriFast_wrapper(self.ptr), &STATIC_INNER_SLICE.inner), //~ignore_ref_creation
            "Arcs backed by a static should never reach a strong count of 0. \
            Likely decrement_strong_count or from_raw were called too many times.",
        );
        //@ leak <&'static SliceArcInnerForStatic>.own(t, _);

        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.drop_slow();
        }
        //@ close_NonNull_own_unsized(t, (*self).ptr);
        //@ std::alloc::Allocator_to_own((*self).alloc);
    }
}

impl<A: Allocator> Arc<dyn Any + Send + Sync, A> {
    /// Attempts to downcast the `Arc<dyn Any + Send + Sync>` to a concrete type.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::any::Any;
    /// use std::sync::Arc;
    ///
    /// fn print_if_string(value: Arc<dyn Any + Send + Sync>) {
    ///     if let Ok(string) = value.downcast::<String>() {
    ///         println!("String ({}): {}", string.len(), string);
    ///     }
    /// }
    ///
    /// let my_string = "Hello World".to_string();
    /// print_if_string(Arc::new(my_string));
    /// print_if_string(Arc::new(0i8));
    /// ```
    #[inline]
    #[stable(feature = "rc_downcast", since = "1.29.0")]
    pub fn downcast<T>(self) -> Result<Arc<T, A>, Self>
    where
        T: Any + Send + Sync,
    {
        if (*self).is::<T>() {
            // SAFETY: Check ensures the typecast is okay.
            unsafe {
                let (ptr, alloc) = Arc::into_inner_with_allocator(self);
                Ok(Arc::from_inner_in(ptr.cast(), alloc))
            }
        } else {
            Err(self)
        }
    }

    /// Downcasts the `Arc<dyn Any + Send + Sync>` to a concrete type.
    ///
    /// For a safe alternative see [`downcast`].
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(downcast_unchecked)]
    ///
    /// use std::any::Any;
    /// use std::sync::Arc;
    ///
    /// let x: Arc<dyn Any + Send + Sync> = Arc::new(1_usize);
    ///
    /// unsafe {
    ///     assert_eq!(*x.downcast_unchecked::<usize>(), 1);
    /// }
    /// ```
    ///
    /// # Safety
    ///
    /// The contained value must be of type `T`. Calling this method
    /// with the incorrect type is *undefined behavior*.
    ///
    ///
    /// [`downcast`]: Self::downcast
    #[inline]
    #[unstable(feature = "downcast_unchecked", issue = "90850")]
    #[cfg_attr(kani, requires((*self).is::<T>()))]
    #[cfg_attr(kani, ensures(|result| ub_checks::can_dereference(&**result as *const T)))]
    pub unsafe fn downcast_unchecked<T>(self) -> Arc<T, A>
    where
        T: Any + Send + Sync,
    {
        // SAFETY: Upheld by caller.
        unsafe {
            let (ptr, alloc) = Arc::into_inner_with_allocator(self);
            Arc::from_inner_in(ptr.cast(), alloc)
        }
    }
}

impl<T> Weak<T> {
    /// Constructs a new `Weak<T>`, without allocating any memory.
    /// Calling [`upgrade`] on the return value always gives [`None`].
    ///
    /// [`upgrade`]: Weak::upgrade
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Weak;
    ///
    /// let empty: Weak<i64> = Weak::new();
    /// assert!(empty.upgrade().is_none());
    /// ```
    #[inline]
    #[stable(feature = "downgraded_weak", since = "1.10.0")]
    #[rustc_const_stable(feature = "const_weak_new", since = "1.73.0")]
    #[must_use]
    pub const fn new() -> Weak<T>
    //@ req true;
    //@ ens result.ptr.as_ptr() as usize == usize::MAX && result.alloc == std::alloc::Global {};
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        let r = call();
        std::ptr::close_NonNull_own(default_tid, r.ptr);
        leak std::ptr::NonNull_own(default_tid, r.ptr);
        leak exists(r.ptr.as_ptr());
        std::alloc::produce_Allocator_Global(_t);
        close <Weak<T, std::alloc::Global>>.own(_t, r);
    }
    @*/
    {
        Weak { ptr: unsafe { NonNull_without_provenance_MAX__VeriFast_wrapper() }, alloc: Global }
    }
}

impl<T, A: Allocator> Weak<T, A> {
    /// Constructs a new `Weak<T, A>`, without allocating any memory, technically in the provided
    /// allocator.
    /// Calling [`upgrade`] on the return value always gives [`None`].
    ///
    /// [`upgrade`]: Weak::upgrade
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    ///
    /// use std::sync::Weak;
    /// use std::alloc::System;
    ///
    /// let empty: Weak<i64, _> = Weak::new_in(System);
    /// assert!(empty.upgrade().is_none());
    /// ```
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn new_in(alloc: A) -> Weak<T, A>
    //@ req true;
    //@ ens result.ptr.as_ptr() as usize == usize::MAX && result.alloc == alloc;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        let r = call();
        std::ptr::close_NonNull_own(default_tid, r.ptr);
        leak std::ptr::NonNull_own(default_tid, r.ptr);
        leak exists(r.ptr.as_ptr());
        std::alloc::open_Allocator_own(r.alloc);
        close <Weak<T, A>>.own(_t, r);
    }
    @*/
    {
        Weak { ptr: unsafe { NonNull_without_provenance_MAX__VeriFast_wrapper() }, alloc }
    }
}

/// Helper type to allow accessing the reference counts without
/// making any assertions about the data field.
struct WeakInner<'a> {
    weak: &'a Atomic<usize>,
    strong: &'a Atomic<usize>,
}

/*@
pred<'a> <WeakInner<'a>>.own(t, wi) = true;

lem WeakInner_own_mono<'a0, 'a1>()
    req WeakInner_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens WeakInner_own::<'a1>(t, WeakInner::<'a1> { weak: v.weak, strong: v.strong });
{
    open WeakInner_own::<'a0>(t, v);
    close WeakInner_own::<'a1>(t, WeakInner::<'a1> { weak: v.weak, strong: v.strong });
}
@*/

impl<T: ?Sized> Weak<T> {
    /// Converts a raw pointer previously created by [`into_raw`] back into `Weak<T>`.
    ///
    /// This can be used to safely get a strong reference (by calling [`upgrade`]
    /// later) or to deallocate the weak count by dropping the `Weak<T>`.
    ///
    /// It takes ownership of one weak reference (with the exception of pointers created by [`new`],
    /// as these don't own anything; the method still works on them).
    ///
    /// # Safety
    ///
    /// The pointer must have originated from the [`into_raw`] and must still own its potential
    /// weak reference, and must point to a block of memory allocated by global allocator.
    ///
    /// It is allowed for the strong count to be 0 at the time of calling this. Nevertheless, this
    /// takes ownership of one weak reference currently represented as a raw pointer (the weak
    /// count is not modified by this operation) and therefore it must be paired with a previous
    /// call to [`into_raw`].
    /// # Examples
    ///
    /// ```
    /// use std::sync::{Arc, Weak};
    ///
    /// let strong = Arc::new("hello".to_owned());
    ///
    /// let raw_1 = Arc::downgrade(&strong).into_raw();
    /// let raw_2 = Arc::downgrade(&strong).into_raw();
    ///
    /// assert_eq!(2, Arc::weak_count(&strong));
    ///
    /// assert_eq!("hello", &*unsafe { Weak::from_raw(raw_1) }.upgrade().unwrap());
    /// assert_eq!(1, Arc::weak_count(&strong));
    ///
    /// drop(strong);
    ///
    /// // Decrement the last weak count.
    /// assert!(unsafe { Weak::from_raw(raw_2) }.upgrade().is_none());
    /// ```
    ///
    /// [`new`]: Weak::new
    /// [`into_raw`]: Weak::into_raw
    /// [`upgrade`]: Weak::upgrade
    #[inline]
    #[stable(feature = "weak_into_raw", since = "1.45.0")]
    pub unsafe fn from_raw(ptr: *const T) -> Self
    //@ req Weak_raw_own::<T>(?t, ptr, std::alloc::Global_alloc_id);
    /*@
    ens Weak_own::<T, std::alloc::Global>(t, result) &*&
        result.ptr.as_ptr() == (if (ptr as usize) == usize::MAX {
            ptr as *ArcInner<T>
        } else {
            (ptr_add(ptr as pointer, -arc_data_offset(std::mem::align_of_val(ptr))) as *T) as *ArcInner<T>
        }) && result.alloc == std::alloc::Global {};
    @*/
    //@ on_unwind_ens false;
    {
        //@ std::alloc::produce_Allocator_Global(t);
        // SAFETY: Upheld by caller.
        unsafe { Weak::from_raw_in(ptr, Global) }
    }

    /// Consumes the `Weak<T>` and turns it into a raw pointer.
    ///
    /// This converts the weak pointer into a raw pointer, while still preserving the ownership of
    /// one weak reference (the weak count is not modified by this operation). It can be turned
    /// back into the `Weak<T>` with [`from_raw`].
    ///
    /// The same restrictions of accessing the target of the pointer as with
    /// [`as_ptr`] apply.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::{Arc, Weak};
    ///
    /// let strong = Arc::new("hello".to_owned());
    /// let weak = Arc::downgrade(&strong);
    /// let raw = weak.into_raw();
    ///
    /// assert_eq!(1, Arc::weak_count(&strong));
    /// assert_eq!("hello", unsafe { &*raw });
    ///
    /// drop(unsafe { Weak::from_raw(raw) });
    /// assert_eq!(0, Arc::weak_count(&strong));
    /// ```
    ///
    /// [`from_raw`]: Weak::from_raw
    /// [`as_ptr`]: Weak::as_ptr
    #[must_use = "losing the pointer will leak memory"]
    #[stable(feature = "weak_into_raw", since = "1.45.0")]
    pub fn into_raw(self) -> *const T
    //@ req self.ptr.as_ptr() as usize == usize::MAX || pointer_within_limits(&(*self.ptr.as_ptr()).data) == true;
    //@ ens result == (if self.ptr.as_ptr() as usize == usize::MAX { self.ptr.as_ptr() as *T } else { &(*self.ptr.as_ptr()).data });
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <Weak<T, std::alloc::Global>>.own(_t, self);
        assert [_]exists::<*ArcInner<T>>(?ptr);
        if (ptr as usize) != usize::MAX {
            assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
            open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
            open exists::<bool>(?is_imp);
            if is_imp {
                leak [1/2]ghost_cell(img, 1) &*& (*ptr).data |-> _;
            } else {
                leak ticket(weak_pred, wg, ?wf) &*& [wf]weak_pred(wg, false);
            }
        } else {}
        leak std::alloc::Allocator(_t, self.alloc, _);
        call();
    }
    @*/
    {
        let me = ManuallyDrop::new(self);
        Self::as_ptr(&*me) //~ignore_ref_creation
    }
}

impl<T: ?Sized, A: Allocator> Weak<T, A> {
    /// Returns a reference to the underlying allocator.
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn allocator<'a>(&'a self) -> &'a A
    //@ req [?qa]lifetime_token('a) &*& [_]Weak_share::<T, A>('a, ?t, self);
    //@ ens [qa]lifetime_token('a) &*& [_](<A>.share)('a, t, result);
    //@ on_unwind_ens false;
    {
        //@ open Weak_share::<T, A>('a, t, self);
        //@ std::alloc::close_Allocator_share::<A>('a, t, &(*self).alloc);
        //@ let alloc_ref = precreate_ref(&(*self).alloc);
        //@ produce_type_interp::<A>();
        //@ init_ref_share::<A>('a, t, alloc_ref);
        //@ leak type_interp::<A>();
        //@ open_frac_borrow('a, ref_initialized_(alloc_ref), qa);
        //@ open [?f]ref_initialized_::<A>(alloc_ref)();
        let r = &self.alloc;
        //@ close [f]ref_initialized_::<A>(alloc_ref)();
        //@ close_frac_borrow(f, ref_initialized_(alloc_ref));
        r
    }

    /// Returns a raw pointer to the object `T` pointed to by this `Weak<T>`.
    ///
    /// The pointer is valid only if there are some strong references. The pointer may be dangling,
    /// unaligned or even [`null`] otherwise.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    /// use std::ptr;
    ///
    /// let strong = Arc::new("hello".to_owned());
    /// let weak = Arc::downgrade(&strong);
    /// // Both point to the same object
    /// assert!(ptr::eq(&*strong, weak.as_ptr()));
    /// // The strong here keeps it alive, so we can still access the object.
    /// assert_eq!("hello", unsafe { &*weak.as_ptr() });
    ///
    /// drop(strong);
    /// // But not any more. We can do weak.as_ptr(), but accessing the pointer would lead to
    /// // undefined behavior.
    /// // assert_eq!("hello", unsafe { &*weak.as_ptr() });
    /// ```
    ///
    /// [`null`]: core::ptr::null "ptr::null"
    #[must_use]
    #[stable(feature = "weak_into_raw", since = "1.45.0")]
    pub fn as_ptr<'a>(&'a self) -> *const T
    //@ req [?f](*self).ptr |-> ?nnp &*& (nnp.as_ptr() as usize == usize::MAX || pointer_within_limits(&(*nnp.as_ptr()).data) == true);
    //@ ens [f](*self).ptr |-> nnp &*& result == (if nnp.as_ptr() as usize == usize::MAX { nnp.as_ptr() as *T } else { &(*nnp.as_ptr()).data });
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open Weak_share::<T, A>('a, _t, self);
        assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        if (ptr as usize) != usize::MAX {
            assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
            open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        } else {}
        open_frac_borrow('a, Weak_ptr_bc(self, nnp), _q_a);
        open [?f]Weak_ptr_bc::<T, A>(self, nnp)();
        let r = call();
        close [f]Weak_ptr_bc::<T, A>(self, nnp)();
        close_frac_borrow(f, Weak_ptr_bc(self, nnp));
    }
    @*/
    {
        let ptr: *mut ArcInner<T> = NonNull_as_ptr__VeriFast_wrapper(self.ptr);

        if is_dangling(ptr) {
            // If the pointer is dangling, we return the sentinel directly. This cannot be
            // a valid payload address, as the payload is at least as aligned as ArcInner (usize).
            ptr as *const T
        } else {
            // SAFETY: if is_dangling returns false, then the pointer is dereferenceable.
            // The payload may be dropped at this point, and we have to maintain provenance,
            // so use raw pointer manipulation.
            unsafe { &raw mut (*ptr).data }
        }
    }

    /// Consumes the `Weak<T>`, returning the wrapped pointer and allocator.
    ///
    /// This converts the weak pointer into a raw pointer, while still preserving the ownership of
    /// one weak reference (the weak count is not modified by this operation). It can be turned
    /// back into the `Weak<T>` with [`from_raw_in`].
    ///
    /// The same restrictions of accessing the target of the pointer as with
    /// [`as_ptr`] apply.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(allocator_ext)]
    /// use std::sync::{Arc, Weak};
    /// use std::alloc::System;
    ///
    /// let strong = Arc::new_in("hello".to_owned(), System);
    /// let weak = Arc::downgrade(&strong);
    /// let (raw, alloc) = weak.into_raw_with_allocator();
    ///
    /// assert_eq!(1, Arc::weak_count(&strong));
    /// assert_eq!("hello", unsafe { &*raw });
    ///
    /// drop(unsafe { Weak::from_raw_in(raw, alloc) });
    /// assert_eq!(0, Arc::weak_count(&strong));
    /// ```
    ///
    /// [`from_raw_in`]: Weak::from_raw_in
    /// [`as_ptr`]: Weak::as_ptr
    #[must_use = "losing the pointer will leak memory"]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn into_raw_with_allocator(self) -> (*const T, A)
    //@ req self.ptr.as_ptr() as usize == usize::MAX || pointer_within_limits(&(*self.ptr.as_ptr()).data) == true;
    //@ ens result.0 == (if self.ptr.as_ptr() as usize == usize::MAX { self.ptr.as_ptr() as *T } else { &(*self.ptr.as_ptr()).data }) && result.1 == self.alloc;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <Weak<T, A>>.own(_t, self);
        assert [_]exists::<*ArcInner<T>>(?ptr);
        if (ptr as usize) != usize::MAX {
            assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
            open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
            open exists::<bool>(?is_imp);
            if is_imp {
                leak [1/2]ghost_cell(img, 1) &*& (*ptr).data |-> _;
            } else {
                leak ticket(weak_pred, wg, ?wf) &*& [wf]weak_pred(wg, false);
            }
        } else {}
        let r = call();
        std::alloc::Allocator_to_own(r.1);
        close raw_ptr_own::<T>()(_t, r.0);
        close_tuple_2_own::<*const T, A>(_t, r);
    }
    @*/
    {
        let mut me = mem::ManuallyDrop::new(self);
        //@ close_points_to(&me);
        //@ let me_ref = precreate_ref(&me as *Weak<T, A>);
        //@ init_ref_readonly(me_ref, 1/2);
        //@ open_points_to(me_ref);
        let result = Self::as_ptr(&me);
        //@ close_points_to(me_ref, 1/2);
        //@ end_ref_readonly(me_ref);
        //@ let me_ref2 = precreate_ref(&me as *Weak<T, A>);
        //@ init_ref_readonly(me_ref2, 1/2);
        //@ open_points_to(me_ref2);
        //@ let alloc_ref = precreate_ref(&(*me_ref2).alloc);
        //@ init_ref_readonly(alloc_ref, 1/2);
        // SAFETY: `this` is ManuallyDrop so the allocator will not be double-dropped
        let alloc = unsafe { ptr::read(&me.alloc) };
        //@ end_ref_readonly(alloc_ref);
        //@ close_points_to(me_ref2, 1/2);
        //@ end_ref_readonly(me_ref2);
        //@ open_points_to(&me);
        (result, alloc)
    }

    /// Converts a raw pointer previously created by [`into_raw`] back into `Weak<T>` in the provided
    /// allocator.
    ///
    /// This can be used to safely get a strong reference (by calling [`upgrade`]
    /// later) or to deallocate the weak count by dropping the `Weak<T>`.
    ///
    /// It takes ownership of one weak reference (with the exception of pointers created by [`new`],
    /// as these don't own anything; the method still works on them).
    ///
    /// # Safety
    ///
    /// The pointer must have originated from the [`into_raw`] and must still own its potential
    /// weak reference, and must point to a block of memory allocated by `alloc`.
    ///
    /// It is allowed for the strong count to be 0 at the time of calling this. Nevertheless, this
    /// takes ownership of one weak reference currently represented as a raw pointer (the weak
    /// count is not modified by this operation) and therefore it must be paired with a previous
    /// call to [`into_raw`].
    /// # Examples
    ///
    /// ```
    /// use std::sync::{Arc, Weak};
    ///
    /// let strong = Arc::new("hello".to_owned());
    ///
    /// let raw_1 = Arc::downgrade(&strong).into_raw();
    /// let raw_2 = Arc::downgrade(&strong).into_raw();
    ///
    /// assert_eq!(2, Arc::weak_count(&strong));
    ///
    /// assert_eq!("hello", &*unsafe { Weak::from_raw(raw_1) }.upgrade().unwrap());
    /// assert_eq!(1, Arc::weak_count(&strong));
    ///
    /// drop(strong);
    ///
    /// // Decrement the last weak count.
    /// assert!(unsafe { Weak::from_raw(raw_2) }.upgrade().is_none());
    /// ```
    ///
    /// [`new`]: Weak::new
    /// [`into_raw`]: Weak::into_raw
    /// [`upgrade`]: Weak::upgrade
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub unsafe fn from_raw_in(ptr: *const T, alloc: A) -> Self
    //@ req Weak_raw_own::<T>(?t, ptr, ?aid) &*& std::alloc::Allocator(t, alloc, aid);
    /*@
    ens Weak_own::<T, A>(t, result) &*&
        result.ptr.as_ptr() == (if (ptr as usize) == usize::MAX {
            ptr as *ArcInner<T>
        } else {
            (ptr_add(ptr as pointer, -arc_data_offset(std::mem::align_of_val(ptr))) as *T) as *ArcInner<T>
        }) && result.alloc == alloc;
    @*/
    //@ on_unwind_ens false;
    {
        //@ open Weak_raw_own::<T>(t, ptr, aid);
        // See Weak::as_ptr for context on how the input pointer is derived.

        let ptr = if is_dangling(ptr) {
            // This is a dangling Weak.
            ptr as *mut ArcInner<T>
        } else {
            // Otherwise, we're guaranteed the pointer came from a nondangling Weak.
            // SAFETY: data_offset is safe to call, as ptr references a real (potentially dropped) T.
            let offset = unsafe { data_offset(ptr) };
            // Thus, we reverse the offset to get the whole ArcInner.
            // SAFETY: the pointer originated from a Weak, so this offset is safe.
            unsafe { ptr_byte_sub__VeriFast_wrapper(ptr, offset) as *mut ArcInner<T> }
        };

        // SAFETY: we now have recovered the original Weak pointer, so can create the Weak.
        let r = Weak { ptr: unsafe { NonNull_new_unchecked__VeriFast_wrapper(ptr) }, alloc };
        //@ let inner_p = if (ptr as usize) == usize::MAX { ptr as *ArcInner<T> } else { raw_to_arc_inner::<T>(ptr, arc_data_offset(std::mem::align_of_val(ptr))) };
        //@ close exists::<*ArcInner<T>>(inner_p);
        //@ leak exists::<*ArcInner<T>>(inner_p);
        //@ close Weak_own::<T, A>(t, r);
        r
    }
}

impl<T: ?Sized, A: Allocator> Weak<T, A> {
    /// Attempts to upgrade the `Weak` pointer to an [`Arc`], delaying
    /// dropping of the inner value if successful.
    ///
    /// Returns [`None`] in the following cases:
    ///
    /// 1. The inner value has since been dropped or moved out.
    ///
    /// 2. This `Weak` does not point to an allocation.
    ///
    /// 3. The owning reference this `Weak` is associated with is either not fully-constructed or does not allow an upgrade.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    ///
    /// let weak_five = Arc::downgrade(&five);
    ///
    /// let strong_five: Option<Arc<_>> = weak_five.upgrade();
    /// assert!(strong_five.is_some());
    ///
    /// // Destroy all strong pointers.
    /// drop(strong_five);
    /// drop(five);
    ///
    /// assert!(weak_five.upgrade().is_none());
    /// ```
    #[must_use = "this returns a new `Arc`, \
                  without modifying the original weak pointer"]
    #[stable(feature = "arc_weak", since = "1.4.0")]
    pub fn upgrade<'a>(&'a self) -> Option<Arc<T, A>>
    where
        A: AllocatorClone,
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]Weak_share::<T, A>('a, t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& <std::option::Option<Arc<T, A>>>.own(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        //@ open Weak_share::<T, A>('a, t, self);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]std::alloc::Allocator_share('a, t, &(*self).alloc, ?aid);
        //@ open_frac_borrow('a, Weak_ptr_bc(self, nnp), qa / 2);
        //@ open [?qnnp]Weak_ptr_bc::<T, A>(self, nnp)();
        //@ if (ptr as usize) != usize::MAX { open ArcInner_meta::<T>(_, _, _, _, _, _, _, _, ptr); } else {}
        let inner = match self.inner() { //~ignore_ref_creation
            Some(inner) => inner,
            None => {
                //@ close [qnnp]Weak_ptr_bc::<T, A>(self, nnp)();
                //@ close_frac_borrow(qnnp, Weak_ptr_bc(self, nnp));
                //@ close std::option::Option_own::<Arc<T, A>>(t, std::option::Option::None);
                return None;
            }
        };
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ assert [_]exists::<bool>(?is_implicit);
        // Inline `inner.strong.try_update(Acquire, Relaxed, checked_increment)` as its exact
        // `load(Relaxed)` + `compare_exchange_weak(Acquire, Relaxed)` CAS loop (VeriFast 26.10
        // does not support `fn`-item operands in rvalues).
        let strong = inner.strong;
        let mut n;
        {
            /*@
            pred Frame() = [qa / 2]lifetime_token('a) &*&
                [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                if is_implicit {
                    [_]frac_borrow('a, imp_weak_cell_::<T>(img, ptr))
                } else {
                    [_]exists::<real>(?wfrac) &*& [_]frac_borrow('a, weak_ticket_(wg, wfrac))
                };
            pred PostAcq(v: usize) = true;
            @*/
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).strong, Frame, load_any, PostAcq)() {
                open Frame();
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                if is_implicit {
                    Weak_implicit_is_data_out::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
                } else {
                    open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                    assert [_]exists::<real>(?wfrac);
                    Weak_is_live_from_borrow(wg, wfrac);
                }
                assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                op();
                assert Q(?v);
                close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                close_atomic_space(Marc);
                close Frame();
                close PostAcq(v);
            };
            @*/
            //@ close Frame();
            n = strong.load(Relaxed); //~ignore_ref_creation
            //@ open Frame();
            //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq, n));
        }
        //@ close [qnnp]Weak_ptr_bc::<T, A>(self, nnp)();
        loop {
            /*@
            inv thread_token(t) &*&
                [qa / 2]lifetime_token('a) &*&
                [qnnp]Weak_ptr_bc::<T, A>(self, nnp)() &*&
                close_frac_borrow_token(qnnp, Weak_ptr_bc(self, nnp), qa / 2, 'a) &*&
                [_]std::ptr::NonNull_own(default_tid, nnp) &*&
                [_]exists(ptr) &*&
                [_]std::alloc::Allocator_share('a, t, &(*self).alloc, aid) &*&
                [_]ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr) &*&
                [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                (ot == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
                if is_implicit {
                    [_]frac_borrow('a, imp_weak_cell_::<T>(img, ptr))
                } else {
                    [_]exists::<real>(?wfrac) &*& [_]frac_borrow('a, weak_ticket_(wg, wfrac))
                };
            @*/
            if n == 0 {
                //@ close_frac_borrow(qnnp, Weak_ptr_bc(self, nnp));
                //@ close std::option::Option_own::<Arc<T, A>>(t, std::option::Option::None);
                return None;
            }
            if n > MAX_REFCOUNT {
                panic_arc_overflow();
            }
            let cas_res;
            {
                /*@
                pred Pre() = [qa / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                    if is_implicit {
                        [_]frac_borrow('a, imp_weak_cell_::<T>(img, ptr))
                    } else {
                        [_]exists::<real>(?wfrac) &*& [_]frac_borrow('a, weak_ticket_(wg, wfrac))
                    };
                pred PostOk(v: usize) = [qa / 2]lifetime_token('a) &*&
                    [_]exists(?dk) &*&
                    ticket(dlft_pred, sg, ?sfrac) &*&
                    [sfrac]dlft_pred(sg, some(dk)) &*&
                    [_](<T>.share)(dk, ot, &(*ptr).data);
                pred PostErrAcq(v: usize) = true;
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_compare_exchange_weak_ghop(&(*ptr).strong, n, n + 1, Pre, PostOk, PostErrAcq)() {
                    open Pre();
                    open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                    if is_implicit {
                        Weak_implicit_is_data_out::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
                    } else {
                        open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                        assert [_]exists::<real>(?wfrac);
                        Weak_is_live_from_borrow(wg, wfrac);
                    }
                    assert arc_atomic_cas::is_AtomicUsize_compare_exchange_weak_op(?op, _, _, _, ?spurious, _, ?Q);
                    op();
                    assert Q(?rv);
                    match rv {
                        Result::Ok(v_ok) => {
                            assert [1/2]ghost_cell(ig, ModeShared(?dk));
                            create_ticket(dlft_pred, sg);
                            leak exists(dk);
                            close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                            close_atomic_space(Marc);
                            close PostOk(v_ok);
                        }
                        Result::Err(v_err) => {
                            close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                            close_atomic_space(Marc);
                            close Pre();
                            close PostErrAcq(v_err);
                        }
                    }
                };
                @*/
                //@ close Pre();
                cas_res = strong.compare_exchange_weak(n, n + 1, Acquire, Relaxed); //~ignore_ref_creation
                /*@
                match cas_res {
                    Result::Ok(v_res) => { open PostOk(v_res); }
                    Result::Err(v_err_res) => {
                        open Pre();
                        arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostErrAcq, v_err_res));
                    }
                }
                @*/
                match cas_res {
                    Ok(_) => {
                        //@ open [qnnp]Weak_ptr_bc::<T, A>(self, nnp)();
                        let ptr_val = self.ptr;
                        //@ close [qnnp]Weak_ptr_bc::<T, A>(self, nnp)();
                        //@ close_frac_borrow(qnnp, Weak_ptr_bc(self, nnp));
                        let a_clone = unsafe { Allocator_clone_from_share__VeriFast_wrapper(&self.alloc) }; //~ignore_ref_creation
                        // SAFETY: pointer is not null, verified in checked_increment
                        let a = unsafe { Arc::from_inner_in(ptr_val, a_clone) };
                        //@ close exists(false);
                        //@ close Arc_own::<T, A>(t, a);
                        let ret = Some(a);
                        //@ close std::option::Option_own::<Arc<T, A>>(t, ret);
                        return ret;
                    }
                    Err(prev) => {
                        n = prev;
                    }
                }
            }
        }
    }

    /// Gets the number of strong (`Arc`) pointers pointing to this allocation.
    ///
    /// If `self` was created using [`Weak::new`], this will return 0.
    #[must_use]
    #[stable(feature = "weak_counts", since = "1.41.0")]
    pub fn strong_count<'a>(&'a self) -> usize
    //@ req [?qa]lifetime_token('a) &*& [_]Weak_share::<T, A>('a, ?t, self);
    //@ ens [qa]lifetime_token('a);
    //@ on_unwind_ens false;
    {
        //@ open Weak_share::<T, A>('a, t, self);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        //@ open_frac_borrow('a, Weak_ptr_bc(self, nnp), qa / 2);
        //@ open [?qnnp]Weak_ptr_bc::<T, A>(self, nnp)();
        //@ if (ptr as usize) != usize::MAX { open ArcInner_meta::<T>(_, _, _, _, _, _, _, _, ptr); } else {}
        let r = if let Some(inner) = self.inner() { //~ignore_ref_creation
            //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
            //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
            //@ assert [_]exists::<bool>(?is_implicit);
            let cnt;
            {
                /*@
                pred Frame() = [qa / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                    if is_implicit {
                        [_]frac_borrow('a, imp_weak_cell_::<T>(img, ptr))
                    } else {
                        [_]exists::<real>(?wfrac) &*& [_]frac_borrow('a, weak_ticket_(wg, wfrac))
                    };
                pred PostAcq(v: usize) = true;
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).strong, Frame, load_any, PostAcq)() {
                    open Frame();
                    open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                    if is_implicit {
                        Weak_implicit_is_data_out::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
                    } else {
                        open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                        assert [_]exists::<real>(?wfrac);
                        Weak_is_live_from_borrow(wg, wfrac);
                    }
                    assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                    op();
                    assert Q(?v);
                    close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                    close_atomic_space(Marc);
                    close Frame();
                    close PostAcq(v);
                };
                @*/
                //@ close Frame();
                cnt = inner.strong.load(Relaxed); //~ignore_ref_creation
                //@ open Frame();
                //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq, cnt));
            }
            cnt
        } else {
            0
        };
        //@ close [qnnp]Weak_ptr_bc::<T, A>(self, nnp)();
        //@ close_frac_borrow(qnnp, Weak_ptr_bc(self, nnp));
        r
    }

    /// Gets an approximation of the number of `Weak` pointers pointing to this
    /// allocation.
    ///
    /// If `self` was created using [`Weak::new`], or if there are no remaining
    /// strong pointers, this will return 0.
    ///
    /// # Accuracy
    ///
    /// Due to implementation details, the returned value can be off by 1 in
    /// either direction when other threads are manipulating any `Arc`s or
    /// `Weak`s pointing to the same allocation.
    #[must_use]
    #[stable(feature = "weak_counts", since = "1.41.0")]
    pub fn weak_count<'a>(&'a self) -> usize
    //@ req [?qa]lifetime_token('a) &*& [_]Weak_share::<T, A>('a, ?t, self);
    //@ ens [qa]lifetime_token('a);
    //@ on_unwind_ens false;
    {
        //@ open Weak_share::<T, A>('a, t, self);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        //@ open_frac_borrow('a, Weak_ptr_bc(self, nnp), qa / 2);
        //@ open [?qnnp]Weak_ptr_bc::<T, A>(self, nnp)();
        //@ if (ptr as usize) != usize::MAX { open ArcInner_meta::<T>(_, _, _, _, _, _, _, _, ptr); } else {}
        let r = if let Some(inner) = self.inner() { //~ignore_ref_creation
            //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
            //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
            //@ assert [_]exists::<bool>(?is_implicit);
            let weak;
            {
                /*@
                pred Pre() = [qa / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                    if is_implicit {
                        [_]frac_borrow('a, imp_weak_cell_::<T>(img, ptr))
                    } else {
                        [_]exists::<real>(?wfrac) &*& [_]frac_borrow('a, weak_ticket_(wg, wfrac))
                    };
                pred Post(v: usize) = [qa / 2]lifetime_token('a) &*& v >= 1;
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_ghop(&(*ptr).weak, Pre, Post)() {
                    open Pre();
                    open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                    if is_implicit {
                        Weak_implicit_is_data_out::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
                    } else {
                        open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                        assert [_]exists::<real>(?wfrac);
                        Weak_is_live_from_borrow(wg, wfrac);
                    }
                    assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                    op();
                    assert Q(?v);
                    close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                    close_atomic_space(Marc);
                    close Post(v);
                };
                @*/
                //@ close Pre();
                weak = inner.weak.load(Acquire); //~ignore_ref_creation
                //@ open Post(weak);
            }
            let strong;
            {
                /*@
                pred Frame() = [qa / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                    if is_implicit {
                        [_]frac_borrow('a, imp_weak_cell_::<T>(img, ptr))
                    } else {
                        [_]exists::<real>(?wfrac) &*& [_]frac_borrow('a, weak_ticket_(wg, wfrac))
                    };
                pred PostAcq(v: usize) = true;
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_relaxed_ghop(&(*ptr).strong, Frame, load_any, PostAcq)() {
                    open Frame();
                    open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                    if is_implicit {
                        Weak_implicit_is_data_out::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
                    } else {
                        open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                        assert [_]exists::<real>(?wfrac);
                        Weak_is_live_from_borrow(wg, wfrac);
                    }
                    assert arc_atomic_cas::is_AtomicUsize_load_op(?op, _, _, ?Q);
                    op();
                    assert Q(?v);
                    close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                    close_atomic_space(Marc);
                    close Frame();
                    close PostAcq(v);
                };
                @*/
                //@ close Frame();
                strong = inner.strong.load(Relaxed); //~ignore_ref_creation
                //@ open Frame();
                //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(PostAcq, strong));
            }
            if strong == 0 {
                0
            } else {
                // Since we observed that there was at least one strong pointer
                // after reading the weak count, we know that the implicit weak
                // reference (present whenever any strong references are alive)
                // was still around when we observed the weak count, and can
                // therefore safely subtract it.
                weak - 1
            }
        } else {
            0
        };
        //@ close [qnnp]Weak_ptr_bc::<T, A>(self, nnp)();
        //@ close_frac_borrow(qnnp, Weak_ptr_bc(self, nnp));
        r
    }

    /// Returns `None` when the pointer is dangling and there is no allocated `ArcInner`,
    /// (i.e., when this `Weak` was created by `Weak::new`).
    #[inline]
    fn inner<'a>(&'a self) -> Option<WeakInner<'a>>
    //@ req [?f](*self).ptr |-> ?nnp &*& (nnp.as_ptr() as usize == usize::MAX || (pointer_within_limits(&(*nnp.as_ptr()).strong) == true && pointer_within_limits(&(*nnp.as_ptr()).weak) == true));
    /*@
    ens [f](*self).ptr |-> nnp &*&
        if nnp.as_ptr() as usize == usize::MAX {
            result == std::option::Option::None
        } else {
            result == std::option::Option::Some(WeakInner::<'a> {
                strong: &(*nnp.as_ptr()).strong,
                weak: &(*nnp.as_ptr()).weak
            })
        };
    @*/
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open Weak_share::<T, A>('a, _t, self);
        assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        open_frac_borrow('a, Weak_ptr_bc(self, nnp), _q_a);
        open [?f]Weak_ptr_bc::<T, A>(self, nnp)();
        if (ptr as usize) != usize::MAX {
            open ArcInner_meta::<T>(_, _, _, _, _, _, _, _, ptr);
        } else {}
        let r = call();
        close [f]Weak_ptr_bc::<T, A>(self, nnp)();
        close_frac_borrow(f, Weak_ptr_bc(self, nnp));
        match r {
            Option::None => {}
            Option::Some(wi) => { close <WeakInner<'a>>.own(_t, wi); }
        }
        close std::option::Option_own::<WeakInner<'a>>(_t, r);
    }
    @*/
    {
        let ptr = NonNull_as_ptr__VeriFast_wrapper(self.ptr);
        if is_dangling(ptr) {
            None
        } else {
            // We are careful to *not* create a reference covering the "data" field, as
            // the field may be mutated concurrently (for example, if the last `Arc`
            // is dropped, the data field will be dropped in-place).
            // ignore-tidy-undocumented-unsafe
            Some(unsafe { WeakInner { strong: &(*ptr).strong, weak: &(*ptr).weak } }) //~ignore_ref_creation
        }
    }

    /// Returns `true` if the two `Weak`s point to the same allocation similar to [`ptr::eq`], or if
    /// both don't point to any allocation (because they were created with `Weak::new()`). However,
    /// this function ignores the metadata of  `dyn Trait` pointers.
    ///
    /// # Notes
    ///
    /// Since this compares pointers it means that `Weak::new()` will equal each
    /// other, even though they don't point to any allocation.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let first_rc = Arc::new(5);
    /// let first = Arc::downgrade(&first_rc);
    /// let second = Arc::downgrade(&first_rc);
    ///
    /// assert!(first.ptr_eq(&second));
    ///
    /// let third_rc = Arc::new(5);
    /// let third = Arc::downgrade(&third_rc);
    ///
    /// assert!(!first.ptr_eq(&third));
    /// ```
    ///
    /// Comparing `Weak::new`.
    ///
    /// ```
    /// use std::sync::{Arc, Weak};
    ///
    /// let first = Weak::new();
    /// let second = Weak::new();
    /// assert!(first.ptr_eq(&second));
    ///
    /// let third_rc = Arc::new(());
    /// let third = Arc::downgrade(&third_rc);
    /// assert!(!first.ptr_eq(&third));
    /// ```
    ///
    /// [`ptr::eq`]: core::ptr::eq "ptr::eq"
    #[inline]
    #[must_use]
    #[stable(feature = "weak_ptr_eq", since = "1.39.0")]
    pub fn ptr_eq<'a, 'b>(&'a self, other: &'b Self) -> bool
    //@ req [?f1](*self).ptr |-> ?nnp1 &*& [?f2](*other).ptr |-> ?nnp2;
    //@ ens [f1](*self).ptr |-> nnp1 &*& [f2](*other).ptr |-> nnp2 &*& result == ((nnp1.as_ptr() as usize) == (nnp2.as_ptr() as usize));
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open Weak_share::<T, A>('a, _t, self);
        assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp1);
        open_frac_borrow('a, Weak_ptr_bc(self, nnp1), _q_a);
        open [?f1]Weak_ptr_bc::<T, A>(self, nnp1)();
        open Weak_share::<T, A>('b, _t, other);
        assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp2);
        open_frac_borrow('b, Weak_ptr_bc(other, nnp2), _q_b);
        open [?f2]Weak_ptr_bc::<T, A>(other, nnp2)();
        let r = call();
        close [f2]Weak_ptr_bc::<T, A>(other, nnp2)();
        close_frac_borrow(f2, Weak_ptr_bc(other, nnp2));
        close [f1]Weak_ptr_bc::<T, A>(self, nnp1)();
        close_frac_borrow(f1, Weak_ptr_bc(self, nnp1));
    }
    @*/
    {
        ptr_addr_eq__VeriFast_wrapper(NonNull_as_ptr__VeriFast_wrapper(self.ptr), NonNull_as_ptr__VeriFast_wrapper(other.ptr))
    }
}

#[stable(feature = "arc_weak", since = "1.4.0")]
impl<T: ?Sized, A: AllocatorClone> Clone for Weak<T, A> {
    /// Makes a clone of the `Weak` pointer that points to the same allocation.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::{Arc, Weak};
    ///
    /// let weak_five = Arc::downgrade(&Arc::new(5));
    ///
    /// let _ = Weak::clone(&weak_five);
    /// ```
    #[inline]
    fn clone<'a>(&'a self) -> Weak<T, A>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]Weak_share::<T, A>('a, t, self);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& Weak_own::<T, A>(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        //@ open Weak_share::<T, A>('a, t, self);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]std::alloc::Allocator_share('a, t, &(*self).alloc, ?aid);
        //@ open_frac_borrow('a, Weak_ptr_bc(self, nnp), qa / 2);
        //@ open [?qnnp]Weak_ptr_bc::<T, A>(self, nnp)();
        //@ if (ptr as usize) != usize::MAX { open ArcInner_meta::<T>(_, _, _, _, _, _, _, _, ptr); } else {}
        if let Some(inner) = self.inner() { //~ignore_ref_creation
            //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
            //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
            //@ assert [_]exists::<bool>(?is_implicit);
            // See comments in Arc::clone() for why this is relaxed. This can use a
            // fetch_add (ignoring the lock) because the weak count is only locked
            // where are *no other* weak pointers in existence. (So we can't be
            // running this code in that case).
            let old_size;
            {
                /*@
                pred Frame() = [qa / 2]lifetime_token('a) &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                    if is_implicit {
                        [_]frac_borrow('a, imp_weak_cell_::<T>(img, ptr))
                    } else {
                        [_]exists::<real>(?wfrac) &*& [_]frac_borrow('a, weak_ticket_(wg, wfrac))
                    };
                pred GhostPost(rv: usize) =
                    ticket(weak_pred, wg, ?wfrac1) &*& [wfrac1]weak_pred(wg, false);
                @*/
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_fetch_add_relaxed_ghop(&(*ptr).weak, 1, Frame, GhostPost)() {
                    open Frame();
                    open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                    if is_implicit {
                        Weak_implicit_is_data_out::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
                    } else {
                        open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                        assert [_]exists::<real>(?wfrac);
                        Weak_is_live_from_borrow(wg, wfrac);
                    }
                    assert arc_atomic_cas::AtomicUsize(&(*ptr).weak, ?v0);
                    if v0 > isize::MAX as usize {
                        // Documented Rust Arc/Weak overflow assumption (arc.rs L3529, TRUSTED-MODEL.md §3.3):
                        // fewer than isize::MAX - 1 concurrent threads pause between fetch_add and abort().
                        assume(v0 < usize::MAX - 1);
                    } else {}
                    mod_eq_plus_one(v0, usize::MAX);
                    assert arc_atomic_cas::is_AtomicUsize_fetch_add_op(?op, _, _, _, ?Q);
                    op();
                    assert Q(?rv);
                    create_ticket(weak_pred, wg);
                    close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                    close_atomic_space(Marc);
                    close Frame();
                    close GhostPost(rv);
                };
                @*/
                //@ close Frame();
                old_size = inner.weak.fetch_add(1, Relaxed); //~ignore_ref_creation
                //@ open Frame();
                //@ open GhostPost(old_size);
            }

            // See comments in Arc::clone() for why we do this (for mem::forget).
            if old_size > MAX_REFCOUNT {
                intrinsics::abort();
            }
        }

        let ptr_val = self.ptr;
        //@ close [qnnp]Weak_ptr_bc::<T, A>(self, nnp)();
        //@ close_frac_borrow(qnnp, Weak_ptr_bc(self, nnp));
        let a_clone = unsafe { Allocator_clone_from_share__VeriFast_wrapper(&self.alloc) }; //~ignore_ref_creation
        let w = Weak { ptr: ptr_val, alloc: a_clone };
        //@ if (ptr as usize) != usize::MAX { close exists(false); } else {}
        //@ close Weak_own::<T, A>(t, w);
        w
    }
}

#[unstable(feature = "ergonomic_clones", issue = "132290")]
impl<T: ?Sized, A: AllocatorClone> UseCloned for Weak<T, A> {}

#[stable(feature = "downgraded_weak", since = "1.10.0")]
impl<T> Default for Weak<T> {
    /// Constructs a new `Weak<T>`, without allocating memory.
    /// Calling [`upgrade`] on the return value always
    /// gives [`None`].
    ///
    /// [`upgrade`]: Weak::upgrade
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Weak;
    ///
    /// let empty: Weak<i64> = Default::default();
    /// assert!(empty.upgrade().is_none());
    /// ```
    fn default() -> Weak<T>
    //@ req true;
    //@ ens result.ptr.as_ptr() as usize == usize::MAX && result.alloc == std::alloc::Global {};
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        let r = call();
        std::ptr::close_NonNull_own(default_tid, r.ptr);
        leak std::ptr::NonNull_own(default_tid, r.ptr);
        leak exists(r.ptr.as_ptr());
        std::alloc::produce_Allocator_Global(_t);
        close <Weak<T, std::alloc::Global>>.own(_t, r);
    }
    @*/
    {
        Weak::new()
    }
}

#[stable(feature = "arc_weak", since = "1.4.0")]
unsafe impl<#[may_dangle] T: ?Sized, A: Allocator> Drop for Weak<T, A> {
    /// Drops the `Weak` pointer.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::{Arc, Weak};
    ///
    /// struct Foo;
    ///
    /// impl Drop for Foo {
    ///     fn drop(&mut self) {
    ///         println!("dropped!");
    ///     }
    /// }
    ///
    /// let foo = Arc::new(Foo);
    /// let weak_foo = Arc::downgrade(&foo);
    /// let other_weak_foo = Weak::clone(&weak_foo);
    ///
    /// drop(weak_foo);   // Doesn't print anything
    /// drop(foo);        // Prints "dropped!"
    ///
    /// assert!(other_weak_foo.upgrade().is_none());
    /// ```
    fn drop(&mut self)
    //@ req thread_token(?t) &*& Weak_full_borrow_content::<T, A>(t, self)();
    //@ ens thread_token(t) &*& (*self).ptr |-> ?p &*& std::ptr::NonNull_own(t, p) &*& (*self).alloc |-> ?a &*& <A>.own(t, a) &*& struct_Weak_padding(self);
    //@ on_unwind_ens thread_token(t);
    {
        //@ open Weak_full_borrow_content::<T, A>(t, self)();
        //@ open_points_to(self);
        //@ open Weak_own::<T, A>(t, ?weak);
        //@ assert [_]exists::<*ArcInner<T>>(?ptr) &*& std::alloc::Allocator(t, weak.alloc, ?aid);
        //@ if (ptr as usize) != usize::MAX { open ArcInner_meta::<T>(_, _, _, _, _, _, _, _, ptr); } else {}
        // If we find out that we were the last weak pointer, then its time to
        // deallocate the data entirely. See the discussion in Arc::drop() about
        // the memory orderings
        //
        // It's not necessary to check for the locked state here, because the
        // weak count can only be locked if there was precisely one weak ref,
        // meaning that drop could only subsequently run ON that remaining weak
        // ref, which can only happen after the lock is released.
        let inner = if let Some(inner) = self.inner() { inner } else { //~ignore_ref_creation
            //@ close_NonNull_own_unsized(t, weak.ptr);
            //@ std::alloc::Allocator_to_own(weak.alloc);
            return;
        };
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ open exists::<bool>(?is_implicit);

        let old_weak;
        let drop_res;
        {
            /*@
            pred Pre() = [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                if is_implicit {
                    [1/2]ghost_cell(img, 1) &*& (*ptr).data |-> _
                } else {
                    ticket(weak_pred, wg, ?wfrac) &*& [wfrac]weak_pred(wg, false)
                };
            pred Post(rv: usize) = if rv == 1 {
                    arc_atomic_cas::AtomicUsize(&(*ptr).strong, 0) &*&
                    arc_atomic_cas::AtomicUsize(&(*ptr).weak, 0) &*&
                    (*ptr).data |-> _ &*&
                    ArcInner_backing::<T>(aid, lay, ptr)
                } else { true };
            @*/
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_fetch_sub_ghop(&(*ptr).weak, 1, Pre, Post)() {
                open Pre();
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                assert arc_atomic_cas::is_AtomicUsize_fetch_sub_op(?op, _, _, _, ?Q);
                if is_implicit {
                    assert [1/2]ghost_cell::<arc_mode>(ig, ?mode);
                    match mode {
                        ModeDataOut => {}
                        ModeShared(dk) => { merge_fractions ghost_cell(img, _); ghost_cell_fraction_info(img); }
                        ModeExclusive => { merge_fractions ghost_cell(img, _); ghost_cell_fraction_info(img); }
                        ModeExclusiveLocked => { merge_fractions ghost_cell(img, _); ghost_cell_fraction_info(img); }
                        ModeDataDropped => { merge_fractions ghost_cell(img, _); ghost_cell_fraction_info(img); }
                        ModeDealloced => { merge_fractions ghost_cell(img, _); ghost_cell_fraction_info(img); }
                    }
                    assert arc_atomic_cas::AtomicUsize(&(*ptr).weak, ?v0);
                    mod_eq_minus_one(v0, usize::MAX);
                    op();
                    assert Q(?rv);
                    merge_fractions ghost_cell(img, _);
                    ghost_cell_mutate(img, 2);
                    merge_fractions ghost_cell::<arc_mode>(ig, _);
                    if rv == 1 {
                        stop_counting(weak_pred, wg);
                        open weak_pred(wg, false);
                        ghost_cell_mutate(wg, true);
                        close weak_pred(wg, true);
                        start_counting(weak_pred, wg);
                        ghost_cell_mutate(ig, ModeDealloced);
                    } else {
                        ghost_cell_mutate(ig, ModeDataDropped);
                    }
                    close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                    close_atomic_space(Marc);
                    close Post(rv);
                } else {
                    counting_match_fraction(weak_pred, wg);
                    assert counting(weak_pred, wg, ?w_cnt, false);
                    if w_cnt == 0 {
                        assert [?wf]weak_pred(wg, false);
                        open [wf]weak_pred(wg, false);
                        ghost_cell_fraction_info(wg);
                        stop_counting(weak_pred, wg);
                        open weak_pred(wg, false);
                        merge_fractions ghost_cell::<bool>(wg, _);
                        ghost_cell_fraction_info(wg);
                    } else {}
                    destroy_ticket(weak_pred, wg);
                    assert arc_atomic_cas::AtomicUsize(&(*ptr).weak, ?v0);
                    mod_eq_minus_one(v0, usize::MAX);
                    op();
                    assert Q(?rv);
                    if rv == 1 {
                        stop_counting(weak_pred, wg);
                        open weak_pred(wg, false);
                        ghost_cell_mutate(wg, true);
                        close weak_pred(wg, true);
                        start_counting(weak_pred, wg);
                        merge_fractions ghost_cell::<arc_mode>(ig, _);
                        ghost_cell_mutate(ig, ModeDealloced);
                    } else {}
                    close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                    close_atomic_space(Marc);
                    close Post(rv);
                }
            };
            @*/
            //@ close Pre();
            old_weak = inner.weak.fetch_sub(1, Release); //~ignore_ref_creation
            drop_res = if old_weak == 1 {
                acquire!(inner.weak);
                //@ open arc_atomic_cas::app_usize(Post, old_weak)();
                //@ open Post(old_weak);
                //@ ArcInner_reassemble_to_array_at_lft::<T>(aid, lay, ptr);

                // Make sure we aren't trying to "deallocate" the shared static for empty slices
                // used by Default::default.
                debug_assert!(
                    !ptr_addr_eq__VeriFast_wrapper(NonNull_as_ptr__VeriFast_wrapper(self.ptr), &STATIC_INNER_SLICE.inner), //~ignore_ref_creation
                    "Arc/Weaks backed by a static should never be deallocated. \
                Likely decrement_strong_count or from_raw were called too many times.",
                );
                //@ leak <&'static SliceArcInnerForStatic>.own(t, _);

                // ignore-tidy-undocumented-unsafe
                //@ points_to_limits(&(*self).alloc);
                //@ let alloc_ref = precreate_ref(&(*self).alloc);
                //@ let k1 = begin_lifetime();
                let r;
                unsafe {
                    //@ let_lft 'a = k1;
                    //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
                    r = self.alloc.deallocate/*@::<A, 'a>@*/(self.ptr.cast(), Layout_for_value_raw__VeriFast_wrapper(NonNull_as_ptr__VeriFast_wrapper(self.ptr)));
                }
                //@ end_lifetime(k1);
                //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
                r
            } else {
                //@ arc_atomic_cas::discard_pending_acquire(arc_atomic_cas::app_usize(Post, old_weak));
            };
        }
        //@ close_NonNull_own_unsized(t, (*self).ptr);
        //@ std::alloc::Allocator_to_own((*self).alloc);
        drop_res
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
trait ArcEqIdent<T: ?Sized + PartialEq, A: Allocator> {
    fn eq(&self, other: &Arc<T, A>) -> bool;
    fn ne(&self, other: &Arc<T, A>) -> bool;
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized + PartialEq, A: Allocator> ArcEqIdent<T, A> for Arc<T, A> {
    #[inline]
    default fn eq(&self, other: &Arc<T, A>) -> bool {
        **self == **other
    }
    #[inline]
    default fn ne(&self, other: &Arc<T, A>) -> bool {
        **self != **other
    }
}

/// We're doing this specialization here, and not as a more general optimization on `&T`, because it
/// would otherwise add a cost to all equality checks on refs. We assume that `Arc`s are used to
/// store large values, that are slow to clone, but also heavy to check for equality, causing this
/// cost to pay off more easily. It's also more likely to have two `Arc` clones, that point to
/// the same value, than two `&T`s.
///
/// We can only do this when `T: Eq` as a `PartialEq` might be deliberately irreflexive.
#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized + crate::rc::MarkerEq, A: Allocator> ArcEqIdent<T, A> for Arc<T, A> {
    #[inline]
    fn eq(&self, other: &Arc<T, A>) -> bool {
        ptr::eq(self.ptr.as_ptr(), other.ptr.as_ptr()) || **self == **other
    }

    #[inline]
    fn ne(&self, other: &Arc<T, A>) -> bool {
        !ptr::eq(self.ptr.as_ptr(), other.ptr.as_ptr()) && **self != **other
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized + PartialEq, A: Allocator> PartialEq for Arc<T, A> {
    /// Equality for two `Arc`s.
    ///
    /// Two `Arc`s are equal if their inner values are equal, even if they are
    /// stored in different allocation.
    ///
    /// If `T` also implements `Eq` (implying reflexivity of equality),
    /// two `Arc`s that point to the same allocation are always equal.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    ///
    /// assert!(five == Arc::new(5));
    /// ```
    #[inline]
    fn eq(&self, other: &Arc<T, A>) -> bool {
        ArcEqIdent::eq(self, other)
    }

    /// Inequality for two `Arc`s.
    ///
    /// Two `Arc`s are not equal if their inner values are not equal.
    ///
    /// If `T` also implements `Eq` (implying reflexivity of equality),
    /// two `Arc`s that point to the same value are always equal.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    ///
    /// assert!(five != Arc::new(6));
    /// ```
    #[inline]
    fn ne(&self, other: &Arc<T, A>) -> bool {
        ArcEqIdent::ne(self, other)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized + PartialOrd, A: Allocator> PartialOrd for Arc<T, A> {
    /// Partial comparison for two `Arc`s.
    ///
    /// The two are compared by calling `partial_cmp()` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    /// use std::cmp::Ordering;
    ///
    /// let five = Arc::new(5);
    ///
    /// assert_eq!(Some(Ordering::Less), five.partial_cmp(&Arc::new(6)));
    /// ```
    fn partial_cmp(&self, other: &Arc<T, A>) -> Option<Ordering> {
        (**self).partial_cmp(&**other)
    }

    /// Less-than comparison for two `Arc`s.
    ///
    /// The two are compared by calling `<` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    ///
    /// assert!(five < Arc::new(6));
    /// ```
    fn lt(&self, other: &Arc<T, A>) -> bool {
        *(*self) < *(*other)
    }

    /// 'Less than or equal to' comparison for two `Arc`s.
    ///
    /// The two are compared by calling `<=` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    ///
    /// assert!(five <= Arc::new(5));
    /// ```
    fn le(&self, other: &Arc<T, A>) -> bool {
        *(*self) <= *(*other)
    }

    /// Greater-than comparison for two `Arc`s.
    ///
    /// The two are compared by calling `>` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    ///
    /// assert!(five > Arc::new(4));
    /// ```
    fn gt(&self, other: &Arc<T, A>) -> bool {
        *(*self) > *(*other)
    }

    /// 'Greater than or equal to' comparison for two `Arc`s.
    ///
    /// The two are compared by calling `>=` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let five = Arc::new(5);
    ///
    /// assert!(five >= Arc::new(5));
    /// ```
    fn ge(&self, other: &Arc<T, A>) -> bool {
        *(*self) >= *(*other)
    }
}
#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized + Ord, A: Allocator> Ord for Arc<T, A> {
    /// Comparison for two `Arc`s.
    ///
    /// The two are compared by calling `cmp()` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    /// use std::cmp::Ordering;
    ///
    /// let five = Arc::new(5);
    ///
    /// assert_eq!(Ordering::Less, five.cmp(&Arc::new(6)));
    /// ```
    fn cmp(&self, other: &Arc<T, A>) -> Ordering {
        (**self).cmp(&**other)
    }
}
#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized + Eq, A: Allocator> Eq for Arc<T, A> {}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized + fmt::Display, A: Allocator> fmt::Display for Arc<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&**self, f)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized + fmt::Debug, A: Allocator> fmt::Debug for Arc<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized, A: Allocator> fmt::Pointer for Arc<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Pointer::fmt(&(&raw const **self), f)
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "rust1", since = "1.0.0")]
impl<T: Default> Default for Arc<T> {
    /// Creates a new `Arc<T>`, with the `Default` value for `T`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// let x: Arc<i32> = Default::default();
    /// assert_eq!(*x, 0);
    /// ```
    fn default() -> Arc<T>
    //@ req thread_token(?t);
    //@ ens thread_token(t) &*& Arc_own::<T, std::alloc::Global>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let b = Box_new_uninit__VeriFast_wrapper();
            let bx = Box_write__VeriFast_wrapper(
                b,
                ArcInner {
                    strong: atomic::AtomicUsize::new(1),
                    weak: atomic::AtomicUsize::new(1),
                    data: Default_default__VeriFast_wrapper(),
                },
            );
            let ptr = Box_into_non_null__VeriFast_wrapper(bx);
            let r = Self::from_inner(ptr);
            //@ std::alloc::produce_Allocator_Global(t);
            //@ init_Arc_from_box_in::<T, std::alloc::Global>(t, ptr, std::alloc::Global {}, std::alloc::Global_alloc_id);
            r
        }
    }
}

/// Struct to hold the static `ArcInner` used for empty `Arc<str/CStr/[T]>` as
/// returned by `Default::default`.
///
/// Layout notes:
/// * `repr(align(16))` so we can use it for `[T]` with `align_of::<T>() <= 16`.
/// * `repr(C)` so `inner` is at offset 0 (and thus guaranteed to actually be aligned to 16).
/// * `[u8; 1]` (to be initialized with 0) so it can be used for `Arc<CStr>`.
#[repr(C, align(16))]
struct SliceArcInnerForStatic {
    inner: ArcInner<[u8; 1]>,
}
#[cfg(not(no_global_oom_handling))]
const MAX_STATIC_INNER_SLICE_ALIGNMENT: usize = 16;

static STATIC_INNER_SLICE: SliceArcInnerForStatic = SliceArcInnerForStatic {
    inner: ArcInner {
        strong: atomic::AtomicUsize::new(1),
        weak: atomic::AtomicUsize::new(1),
        data: [0],
    },
};

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "more_rc_default_impls", since = "1.80.0")]
impl Default for Arc<str> {
    /// Creates an empty str inside an Arc
    ///
    /// This may or may not share an allocation with other Arcs.
    #[inline]
    fn default() -> Self {
        let arc: Arc<[u8]> = Default::default();
        debug_assert!(core::str::from_utf8(&arc).is_ok());
        let (ptr, alloc) = Arc::into_inner_with_allocator(arc);
        // ignore-tidy-undocumented-unsafe
        unsafe { Arc::from_ptr_in(ptr.as_ptr() as *mut ArcInner<str>, alloc) }
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "more_rc_default_impls", since = "1.80.0")]
impl Default for Arc<core::ffi::CStr> {
    /// Creates an empty CStr inside an Arc
    ///
    /// This may or may not share an allocation with other Arcs.
    #[inline]
    fn default() -> Self {
        use core::ffi::CStr;
        let inner: NonNull<ArcInner<[u8]>> = NonNull::from(&STATIC_INNER_SLICE.inner);
        let inner: NonNull<ArcInner<CStr>> =
            NonNull::new(inner.as_ptr() as *mut ArcInner<CStr>).unwrap();
        // `this` semantically is the Arc "owned" by the static, so make sure not to drop it.
        let this: mem::ManuallyDrop<Arc<CStr>> =
            // ignore-tidy-undocumented-unsafe
            unsafe { mem::ManuallyDrop::new(Arc::from_inner(inner)) };
        (*this).clone()
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "more_rc_default_impls", since = "1.80.0")]
impl<T> Default for Arc<[T]> {
    /// Creates an empty `[T]` inside an Arc
    ///
    /// This may or may not share an allocation with other Arcs.
    #[inline]
    fn default() -> Self {
        if align_of::<T>() <= MAX_STATIC_INNER_SLICE_ALIGNMENT {
            // We take a reference to the whole struct instead of the ArcInner<[u8; 1]> inside it so
            // we don't shrink the range of bytes the ptr is allowed to access under Stacked Borrows.
            // (Miri complains on 32-bit targets with Arc<[Align16]> otherwise.)
            // (Note that NonNull::from(&STATIC_INNER_SLICE.inner) is fine under Tree Borrows.)
            let inner: NonNull<SliceArcInnerForStatic> = NonNull::from(&STATIC_INNER_SLICE);
            let inner: NonNull<ArcInner<[T; 0]>> = inner.cast();
            // `this` semantically is the Arc "owned" by the static, so make sure not to drop it.
            let this: mem::ManuallyDrop<Arc<[T; 0]>> =
                // ignore-tidy-undocumented-unsafe
                unsafe { mem::ManuallyDrop::new(Arc::from_inner(inner)) };
            return (*this).clone();
        }

        // If T's alignment is too large for the static, make a new unique allocation.
        let arr: [T; 0] = [];
        Arc::from(arr)
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "pin_default_impls", since = "1.91.0")]
impl<T> Default for Pin<Arc<T>>
where
    T: ?Sized,
    Arc<T>: Default,
{
    #[inline]
    fn default() -> Self {
        // SAFETY: We own and create the pinned pointer.
        unsafe { Pin::new_unchecked(Arc::<T>::default()) }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized + Hash, A: Allocator> Hash for Arc<T, A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (**self).hash(state)
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "from_for_ptrs", since = "1.6.0")]
impl<T> From<T> for Arc<T> {
    /// Converts a `T` into an `Arc<T>`
    ///
    /// The conversion moves the value into a
    /// newly allocated `Arc`. It is equivalent to
    /// calling `Arc::new(t)`.
    ///
    /// # Example
    /// ```rust
    /// # use std::sync::Arc;
    /// let x = 5;
    /// let arc = Arc::new(5);
    ///
    /// assert_eq!(Arc::from(x), arc);
    /// ```
    fn from(t: T) -> Self {
        Arc::new(t)
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "shared_from_array", since = "1.74.0")]
impl<T, const N: usize> From<[T; N]> for Arc<[T]> {
    /// Converts a [`[T; N]`](prim@array) into an `Arc<[T]>`.
    ///
    /// The conversion moves the array into a newly allocated `Arc`.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::sync::Arc;
    /// let original: [i32; 3] = [1, 2, 3];
    /// let shared: Arc<[i32]> = Arc::from(original);
    /// assert_eq!(&[1, 2, 3], &shared[..]);
    /// ```
    #[inline]
    fn from(v: [T; N]) -> Arc<[T]> {
        Arc::<[T; N]>::from(v)
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "shared_from_slice", since = "1.21.0")]
impl<T: Clone> From<&[T]> for Arc<[T]> {
    /// Allocates a reference-counted slice and fills it by cloning `v`'s items.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::sync::Arc;
    /// let original: &[i32] = &[1, 2, 3];
    /// let shared: Arc<[i32]> = Arc::from(original);
    /// assert_eq!(&[1, 2, 3], &shared[..]);
    /// ```
    #[inline]
    fn from(v: &[T]) -> Arc<[T]> {
        <Self as ArcFromSlice<T>>::from_slice(v)
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "shared_from_mut_slice", since = "1.84.0")]
impl<T: Clone> From<&mut [T]> for Arc<[T]> {
    /// Allocates a reference-counted slice and fills it by cloning `v`'s items.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::sync::Arc;
    /// let mut original = [1, 2, 3];
    /// let original: &mut [i32] = &mut original;
    /// let shared: Arc<[i32]> = Arc::from(original);
    /// assert_eq!(&[1, 2, 3], &shared[..]);
    /// ```
    #[inline]
    fn from(v: &mut [T]) -> Arc<[T]> {
        Arc::from(&*v)
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "shared_from_slice", since = "1.21.0")]
impl From<&str> for Arc<str> {
    /// Allocates a reference-counted `str` and copies `v` into it.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::sync::Arc;
    /// let shared: Arc<str> = Arc::from("eggplant");
    /// assert_eq!("eggplant", &shared[..]);
    /// ```
    #[inline]
    fn from(v: &str) -> Arc<str> {
        let arc = Arc::<[u8]>::from(v.as_bytes());
        // ignore-tidy-undocumented-unsafe
        unsafe { Arc::from_raw(Arc::into_raw(arc) as *const str) }
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "shared_from_mut_slice", since = "1.84.0")]
impl From<&mut str> for Arc<str> {
    /// Allocates a reference-counted `str` and copies `v` into it.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::sync::Arc;
    /// let mut original = String::from("eggplant");
    /// let original: &mut str = &mut original;
    /// let shared: Arc<str> = Arc::from(original);
    /// assert_eq!("eggplant", &shared[..]);
    /// ```
    #[inline]
    fn from(v: &mut str) -> Arc<str> {
        Arc::from(&*v)
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "shared_from_slice", since = "1.21.0")]
impl From<String> for Arc<str> {
    /// Allocates a reference-counted `str` and copies `v` into it.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::sync::Arc;
    /// let unique: String = "eggplant".to_owned();
    /// let shared: Arc<str> = Arc::from(unique);
    /// assert_eq!("eggplant", &shared[..]);
    /// ```
    #[inline]
    fn from(v: String) -> Arc<str> {
        Arc::from(&v[..])
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "shared_from_slice", since = "1.21.0")]
impl<T: ?Sized, A: AllocatorNightly> From<Box<T, A>> for Arc<T, A> {
    /// Move a boxed object to a new, reference-counted allocation.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::sync::Arc;
    /// let unique: Box<str> = Box::from("eggplant");
    /// let shared: Arc<str> = Arc::from(unique);
    /// assert_eq!("eggplant", &shared[..]);
    /// ```
    #[inline]
    fn from(v: Box<T, A>) -> Arc<T, A> {
        Arc::from_box_in(v)
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "shared_from_slice", since = "1.21.0")]
impl<T, A: AllocatorNightly> From<Vec<T, A>> for Arc<[T], A> {
    /// Allocates a reference-counted slice and moves `v`'s items into it.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::sync::Arc;
    /// let unique: Vec<i32> = vec![1, 2, 3];
    /// let shared: Arc<[i32]> = Arc::from(unique);
    /// assert_eq!(&[1, 2, 3], &shared[..]);
    /// ```
    #[inline]
    fn from(v: Vec<T, A>) -> Arc<[T], A>
    //@ req thread_token(?t) &*& <std::vec::Vec<T, A>>.own(t, v);
    //@ ens thread_token(t) &*& Arc_own::<[T], A>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let (vec_ptr, len, cap, mut alloc) = Vec_into_raw_parts_with_allocator__VeriFast_wrapper(v);
            //@ assert *(&alloc) |-> ?alloc_val &*& std::alloc::Allocator(t, alloc_val, ?aid);
            //@ let alloc_ref = precreate_ref(&alloc);
            //@ let k_alloc = begin_lifetime();
            let rc_ptr;
            {
                //@ let_lft 'a = k_alloc;
                //@ std::alloc::init_ref_Allocator_at_lifetime::<'a, A>(alloc_ref);
                let alloc_borrow = &alloc;
                rc_ptr = Self::allocate_for_slice_in/*@::<T, A, 'a>@*/(len, alloc_borrow); //~ignore_ref_creation
                //@ close exists::<thread_id_t>(t);
                //@ close exists::<*[T]>(&(*rc_ptr).data);
                ptr_copy_elems_to_arcinner_slice__VeriFast_wrapper(vec_ptr, (&raw mut (*rc_ptr).data) as *mut T, len);

                // Create a `Vec<T, &A>` with length 0, to deallocate the buffer
                // without dropping its contents or the allocator
                Vec_drop_empty_in__VeriFast_wrapper(vec_ptr, cap, alloc_borrow); //~ignore_ref_creation
            }
            //@ end_lifetime(k_alloc);
            //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();

            let a = Self::from_ptr_in(rc_ptr, alloc);
            //@ init_Arc_from_raw_parts_in::<[T], A>(t, a.ptr, a.alloc, aid, arcinner_padded_layout(std::alloc::Layout::from_size_align(len * std::mem::size_of::<T>(), std::mem::align_of::<T>())));
            a
        }
    }
}

#[stable(feature = "shared_from_cow", since = "1.45.0")]
impl<'a, B> From<Cow<'a, B>> for Arc<B>
where
    B: ToOwned + ?Sized,
    Arc<B>: From<&'a B> + From<B::Owned>,
{
    /// Creates an atomically reference-counted pointer from a clone-on-write
    /// pointer by copying its content.
    ///
    /// # Example
    ///
    /// ```rust
    /// # use std::sync::Arc;
    /// # use std::borrow::Cow;
    /// let cow: Cow<'_, str> = Cow::Borrowed("eggplant");
    /// let shared: Arc<str> = Arc::from(cow);
    /// assert_eq!("eggplant", &shared[..]);
    /// ```
    #[inline]
    fn from(cow: Cow<'a, B>) -> Arc<B> {
        match cow {
            Cow::Borrowed(s) => Arc::from(s),
            Cow::Owned(s) => Arc::from(s),
        }
    }
}

#[stable(feature = "shared_from_str", since = "1.62.0")]
impl From<Arc<str>> for Arc<[u8]> {
    /// Converts an atomically reference-counted string slice into a byte slice.
    ///
    /// # Example
    ///
    /// ```
    /// # use std::sync::Arc;
    /// let string: Arc<str> = Arc::from("eggplant");
    /// let bytes: Arc<[u8]> = Arc::from(string);
    /// assert_eq!("eggplant".as_bytes(), bytes.as_ref());
    /// ```
    #[inline]
    fn from(rc: Arc<str>) -> Self {
        // SAFETY: `str` has the same layout as `[u8]`.
        unsafe { Arc::from_raw(Arc::into_raw(rc) as *const [u8]) }
    }
}

#[stable(feature = "boxed_slice_try_from", since = "1.43.0")]
impl<T, A: Allocator, const N: usize> TryFrom<Arc<[T], A>> for Arc<[T; N], A> {
    type Error = Arc<[T], A>;

    fn try_from(boxed_slice: Arc<[T], A>) -> Result<Self, Self::Error> {
        if boxed_slice.len() == N {
            let (ptr, alloc) = Arc::into_inner_with_allocator(boxed_slice);
            // ignore-tidy-undocumented-unsafe
            Ok(unsafe { Arc::from_inner_in(ptr.cast(), alloc) })
        } else {
            Err(boxed_slice)
        }
    }
}

#[cfg(not(no_global_oom_handling))]
#[stable(feature = "shared_from_iter", since = "1.37.0")]
impl<T> FromIterator<T> for Arc<[T]> {
    /// Takes each element in the `Iterator` and collects it into an `Arc<[T]>`.
    ///
    /// # Performance characteristics
    ///
    /// ## The general case
    ///
    /// In the general case, collecting into `Arc<[T]>` is done by first
    /// collecting into a `Vec<T>`. That is, when writing the following:
    ///
    /// ```rust
    /// # use std::sync::Arc;
    /// let evens: Arc<[u8]> = (0..10).filter(|&x| x % 2 == 0).collect();
    /// # assert_eq!(&*evens, &[0, 2, 4, 6, 8]);
    /// ```
    ///
    /// this behaves as if we wrote:
    ///
    /// ```rust
    /// # use std::sync::Arc;
    /// let evens: Arc<[u8]> = (0..10).filter(|&x| x % 2 == 0)
    ///     .collect::<Vec<_>>() // The first set of allocations happens here.
    ///     .into(); // A second allocation for `Arc<[T]>` happens here.
    /// # assert_eq!(&*evens, &[0, 2, 4, 6, 8]);
    /// ```
    ///
    /// This will allocate as many times as needed for constructing the `Vec<T>`
    /// and then it will allocate once for turning the `Vec<T>` into the `Arc<[T]>`.
    ///
    /// ## Iterators of known length
    ///
    /// When your `Iterator` implements `TrustedLen` and is of an exact size,
    /// a single allocation will be made for the `Arc<[T]>`. For example:
    ///
    /// ```rust
    /// # use std::sync::Arc;
    /// let evens: Arc<[u8]> = (0..10).collect(); // Just a single allocation happens here.
    /// # assert_eq!(&*evens, &*(0..10).collect::<Vec<_>>());
    /// ```
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        ToArcSlice::to_arc_slice(iter.into_iter())
    }
}

#[cfg(not(no_global_oom_handling))]
/// Specialization trait used for collecting into `Arc<[T]>`.
trait ToArcSlice<T>: Iterator<Item = T> + Sized {
    fn to_arc_slice(self) -> Arc<[T]>;
}

#[cfg(not(no_global_oom_handling))]
impl<T, I: Iterator<Item = T>> ToArcSlice<T> for I {
    default fn to_arc_slice(self) -> Arc<[T]> {
        self.collect::<Vec<T>>().into()
    }
}

#[cfg(not(no_global_oom_handling))]
impl<T, I: iter::TrustedLen<Item = T>> ToArcSlice<T> for I {
    fn to_arc_slice(self) -> Arc<[T]> {
        // This is the case for a `TrustedLen` iterator.
        let (low, high) = self.size_hint();
        if let Some(high) = high {
            debug_assert_eq!(
                low,
                high,
                "TrustedLen iterator's size hint is not exact: {:?}",
                (low, high)
            );

            // SAFETY: We need to ensure that the iterator has an exact length and we have.
            unsafe { Arc::from_iter_exact(self, low) }
        } else {
            // TrustedLen contract guarantees that `upper_bound == None` implies an iterator
            // length exceeding `usize::MAX`.
            // The default implementation would collect into a vec which would panic.
            // Thus we panic here immediately without invoking `Vec` code.
            panic!("capacity overflow");
        }
    }
}

#[stable(feature = "rust1", since = "1.0.0")]
impl<T: ?Sized, A: Allocator> borrow::Borrow<T> for Arc<T, A> {
    fn borrow(&self) -> &T {
        self
    }
}

#[stable(since = "1.5.0", feature = "smart_ptr_as_ref")]
impl<T: ?Sized, A: Allocator> AsRef<T> for Arc<T, A> {
    fn as_ref(&self) -> &T {
        self
    }
}

#[stable(feature = "pin", since = "1.33.0")]
impl<T: ?Sized, A: Allocator> Unpin for Arc<T, A> {}

/// Gets the offset within an `ArcInner` for the payload behind a pointer.
///
/// # Safety
///
/// The pointer must point to (and have valid metadata for) a previously
/// valid instance of T, but the T is allowed to be dropped.
unsafe fn data_offset<T: ?Sized>(ptr: *const T) -> usize
//@ req is_power_of_2(std::mem::align_of_val(ptr)) == true &*& std::mem::align_of_val(ptr) <= isize::MAX as usize;
//@ ens result == arc_data_offset(std::mem::align_of_val(ptr));
//@ on_unwind_ens false;
{
    // Align the unsized value to the end of the ArcInner.
    // Because ArcInner is repr(C), it will always be the last field in memory.
    // SAFETY: since the only unsized types possible are slices, trait objects,
    // and extern types, the input safety requirement is currently enough to
    // satisfy the requirements of Alignment::of_val_raw; this is an implementation
    // detail of the language that must not be relied upon outside of std.
    unsafe { data_offset_alignment(Alignment_of_val_raw__VeriFast_wrapper(ptr)) }
}

#[inline]
fn data_offset_alignment(alignment: Alignment) -> usize
//@ req true;
//@ ens result == arc_data_offset(alignment.as_nonzero_usize().get());
//@ on_unwind_ens false;
//@ safety_proof { leak <std::mem::Alignment>.own(_t, alignment); call(); }
{
    let mut layout = Layout::new::<ArcInner<()>>();
    //@ std::alloc::Layout_inv(layout);
    //@ std::mem::Alignment_is_power_of_2(alignment);
    //@ let l_ref1 = precreate_ref(&layout);
    //@ init_ref_readonly(l_ref1, 1/2);
    let sz = layout.size();
    //@ end_ref_readonly(l_ref1);
    //@ let l_ref2 = precreate_ref(&layout);
    //@ init_ref_readonly(l_ref2, 1/2);
    let pad = unsafe { Layout_padding_needed_for__VeriFast_wrapper(&layout, alignment) };
    //@ end_ref_readonly(l_ref2);
    sz + pad
}

/// A unique owning pointer to an [`ArcInner`] **that does not imply the contents are initialized,**
/// but will deallocate it (without dropping the value) when dropped.
///
/// This is a helper for [`Arc::make_mut()`] to ensure correct cleanup on panic.
struct UniqueArcUninit<T: ?Sized, A: Allocator> {
    ptr: NonNull<ArcInner<T>>,
    layout_for_value: Layout,
    alloc: Option<A>,
}

/*@
pred<T, A> <UniqueArcUninit<T, A>>.own(t, u) =
    [_]std::ptr::NonNull_own(default_tid, u.ptr) &*&
    arc_data_offset(u.layout_for_value.align()) <= isize::MAX as usize &*&
    (u.ptr.as_ptr() as usize) + arc_data_offset(u.layout_for_value.align()) <= usize::MAX &*&
    ptr_within_limits(u.ptr.as_ptr() as pointer) == true &*&
    ptr_within_limits(ptr_add(u.ptr.as_ptr() as pointer, arc_data_offset(u.layout_for_value.align()))) == true &*&
    match u.alloc {
        Option::Some(a) =>
            std::alloc::Allocator(t, a, ?alloc_id) &*&
            std::alloc::alloc_block_in(alloc_id, u.ptr.as_ptr() as *u8, arcinner_padded_layout(u.layout_for_value)) &*&
            array_at_lft_(alloc_id.lft, u.ptr.as_ptr() as *u8, arcinner_padded_layout(u.layout_for_value).size(), _),
        Option::None => false
    };

lem UniqueArcUninit_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        UniqueArcUninit_own::<T0, A0>(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        UniqueArcUninit_own::<T1, A1>(t, UniqueArcUninit::<T1, A1> { ptr: upcast(v.ptr), layout_for_value: upcast(v.layout_for_value), alloc: upcast(v.alloc) });
{
    assume(false); // VeriFast issue #610
}
@*/

impl<T: ?Sized, A: Allocator> UniqueArcUninit<T, A> {
    /// Allocates an ArcInner with layout suitable to contain `for_value` or a clone of it.
    #[cfg(not(no_global_oom_handling))]
    fn new<'a>(for_value: &'a T, mut alloc: A) -> UniqueArcUninit<T, A>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<T>.share)('a, t, for_value) &*& <A>.own(t, alloc);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& UniqueArcUninit_own::<T, A>(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        //@ assert *(&alloc) |-> ?alloc_val;
        //@ std::alloc::open_Allocator_own(alloc_val);
        //@ assert std::alloc::Allocator(t, alloc_val, ?aid);
        let layout = unsafe { Layout_for_value_ref__VeriFast_wrapper(for_value) }; //~ignore_ref_creation
        //@ let alloc_ref = precreate_ref(&alloc);
        //@ let k_alloc = begin_lifetime();
        let ptr;
        {
            //@ let_lft 'b = k_alloc;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'b, A>(alloc_ref);
            // ignore-tidy-undocumented-unsafe
            ptr = unsafe { Arc_alloc_for_val_in__VeriFast_wrapper::<T, &A>(for_value, layout, &alloc) };
        }
        //@ end_lifetime(k_alloc);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        //@ ArcInner_reassemble_uninit_to_array_at_lft::<T>(aid, arcinner_padded_layout(layout), ptr);
        let nnp = unsafe { NonNull_new_unwrap__VeriFast_wrapper(ptr) };
        let r = Self { ptr: nnp, layout_for_value: layout, alloc: Some(alloc) };
        //@ close UniqueArcUninit_own::<T, A>(t, r);
        r
    }

    /// Allocates an ArcInner with layout suitable to contain `for_value` or a clone of it,
    /// returning an error if allocation fails.
    fn try_new<'a>(for_value: &'a T, mut alloc: A) -> Result<UniqueArcUninit<T, A>, AllocError>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_](<T>.share)('a, t, for_value) &*& <A>.own(t, alloc);
    /*@
    ens thread_token(t) &*& [qa]lifetime_token('a) &*&
        match result {
            Result::Ok(u) => UniqueArcUninit_own::<T, A>(t, u),
            Result::Err(e) => <std::alloc::AllocError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<UniqueArcUninit<T, A>, std::alloc::AllocError>(_t, r);
    }
    @*/
    {
        //@ assert *(&alloc) |-> ?alloc_val;
        //@ std::alloc::open_Allocator_own(alloc_val);
        //@ assert std::alloc::Allocator(t, alloc_val, ?aid);
        let layout = unsafe { Layout_for_value_ref__VeriFast_wrapper(for_value) }; //~ignore_ref_creation
        //@ let alloc_ref = precreate_ref(&alloc);
        //@ let k_alloc = begin_lifetime();
        let ptr_res;
        {
            //@ let_lft 'b = k_alloc;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'b, A>(alloc_ref);
            // ignore-tidy-undocumented-unsafe
            ptr_res = unsafe { Arc_try_alloc_for_val_in__VeriFast_wrapper::<T, &A>(for_value, layout, &alloc) };
        }
        //@ end_lifetime(k_alloc);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        let ptr = match ptr_res {
            Ok(p) => p,
            Err(e) => {
                //@ assert *(&alloc) |-> ?alloc_val2;
                //@ std::alloc::Allocator_to_own(alloc_val2);
                return Err(e);
            }
        };
        //@ ArcInner_reassemble_uninit_to_array_at_lft::<T>(aid, arcinner_padded_layout(layout), ptr);
        let nnp = unsafe { NonNull_new_unwrap__VeriFast_wrapper(ptr) };
        let r = Self { ptr: nnp, layout_for_value: layout, alloc: Some(alloc) };
        //@ close UniqueArcUninit_own::<T, A>(t, r);
        Ok(r)
    }

    /// Returns the pointer to be written into to initialize the [`Arc`].
    fn data_ptr<'a>(&'a mut self) -> *mut T
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& full_borrow('a, UniqueArcUninit_full_borrow_content::<T, A>(t, self));
    //@ ens thread_token(t) &*& [qa]lifetime_token('a);
    //@ on_unwind_ens false;
    {
        //@ let klong = open_full_borrow_strong('a, UniqueArcUninit_full_borrow_content::<T, A>(t, self), qa);
        //@ open UniqueArcUninit_full_borrow_content::<T, A>(t, self)();
        //@ open UniqueArcUninit_own::<T, A>(t, ?u);
        //@ points_to_limits(&(*self).layout_for_value);
        //@ let l_ref = precreate_ref(&(*self).layout_for_value);
        //@ init_ref_readonly(l_ref, 1/2);
        let align = self.layout_for_value.alignment();
        //@ end_ref_readonly(l_ref);
        let offset = data_offset_alignment(align);
        // ignore-tidy-undocumented-unsafe
        let r = unsafe { ptr_byte_add__VeriFast_wrapper(NonNull_as_ptr__VeriFast_wrapper(self.ptr), offset) as *mut T };
        //@ close [1/2]UniqueArcUninit_layout_for_value(self, _);
        //@ close UniqueArcUninit_own::<T, A>(t, u);
        //@ close UniqueArcUninit_full_borrow_content::<T, A>(t, self)();
        /*@
        {
            pred Ctx() = true;
            close Ctx();
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                UniqueArcUninit_full_borrow_content::<T, A>(t, self),
                klong,
                UniqueArcUninit_full_borrow_content::<T, A>(t, self)
            )() {
                open Ctx();
            } {
                close_full_borrow_strong(klong, UniqueArcUninit_full_borrow_content::<T, A>(t, self), UniqueArcUninit_full_borrow_content::<T, A>(t, self));
            }
        }
        @*/
        //@ leak full_borrow(klong, UniqueArcUninit_full_borrow_content::<T, A>(t, self));
        r
    }

    /// Upgrade this into a normal [`Arc`].
    ///
    /// # Safety
    ///
    /// The data must have been initialized (by writing to [`Self::data_ptr()`]).
    unsafe fn into_arc(self) -> Arc<T, A>
    //@ req self.alloc == std::option::Option::Some(?a);
    //@ ens result.ptr.as_ptr() == self.ptr.as_ptr() && result.alloc == a;
    //@ on_unwind_ens false;
    {
        let mut me = ManuallyDrop::new(self);
        //@ close_points_to(&me);
        //@ let me_ref = precreate_ref(&me as *UniqueArcUninit<T, A>);
        //@ init_ref_readonly(me_ref, 1/2);
        //@ open_points_to(me_ref);
        let ptr = NonNull_as_ptr__VeriFast_wrapper(me.ptr);
        //@ close_points_to(me_ref, 1/2);
        //@ end_ref_readonly(me_ref);
        //@ open_points_to(&me);
        let alloc = me.alloc.take().unwrap();
        //@ close UniqueArcUninit_alloc(&me, _);

        // SAFETY: The pointer is valid as per `UniqueArcUninit::new`, and the caller is responsible
        // for having initialized the data.
        unsafe { Arc::from_ptr_in(ptr, alloc) }
    }
}

impl<T: ?Sized, A: Allocator> Drop for UniqueArcUninit<T, A> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& UniqueArcUninit_full_borrow_content::<T, A>(t, self)();
    //@ ens thread_token(t) &*& (*self).ptr |-> ?p &*& std::ptr::NonNull_own(t, p) &*& (*self).layout_for_value |-> ?l &*& std::alloc::Layout_own(t, l) &*& (*self).alloc |-> ?a &*& <std::option::Option<A>>.own(t, a) &*& struct_UniqueArcUninit_padding(self);
    //@ on_unwind_ens thread_token(t);
    {
        //@ open UniqueArcUninit_full_borrow_content::<T, A>(t, self)();
        //@ open UniqueArcUninit_own::<T, A>(t, ?u);
        //@ assert u.alloc == std::option::Option::Some(?alloc_val);
        // SAFETY:
        // * new() produced a pointer safe to deallocate.
        // * We own the pointer unless into_arc() was called, which forgets us.
        unsafe {
            Allocator_deallocate_owned__VeriFast_wrapper(
                self.alloc.take().unwrap(),
                self.ptr.cast(),
                arcinner_layout_for_value_layout(self.layout_for_value),
            );
        }
        //@ close_NonNull_own_unsized(t, (*self).ptr);
        //@ std::alloc::close_Layout_own(t, (*self).layout_for_value);
        //@ close <std::option::Option<A>>.own(t, std::option::Option::None);
    }
}

#[stable(feature = "arc_error", since = "1.52.0")]
impl<T: core::error::Error + ?Sized> core::error::Error for Arc<T> {
    #[allow(deprecated)]
    fn cause(&self) -> Option<&dyn core::error::Error> {
        core::error::Error::cause(&**self)
    }

    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        core::error::Error::source(&**self)
    }

    fn provide<'a>(&'a self, req: &mut core::error::Request<'a>) {
        core::error::Error::provide(&**self, req);
    }
}

/// A uniquely owned [`Arc`].
///
/// This represents an `Arc` that is known to be uniquely owned -- that is, have exactly one strong
/// reference. Multiple weak pointers can be created, but attempts to upgrade those to strong
/// references will fail unless the `UniqueArc` they point to has been converted into a regular `Arc`.
///
/// Because it is uniquely owned, the contents of a `UniqueArc` can be freely mutated. A common
/// use case is to have an object be mutable during its initialization phase but then have it become
/// immutable and converted to a normal `Arc`.
///
/// This can be used as a flexible way to create cyclic data structures, as in the example below.
///
/// ```
/// #![feature(unique_rc_arc)]
/// use std::sync::{Arc, Weak, UniqueArc};
///
/// struct Gadget {
///     me: Weak<Gadget>,
/// }
///
/// fn create_gadget() -> Option<Arc<Gadget>> {
///     let mut rc = UniqueArc::new(Gadget {
///         me: Weak::new(),
///     });
///     rc.me = UniqueArc::downgrade(&rc);
///     Some(UniqueArc::into_arc(rc))
/// }
///
/// create_gadget().unwrap();
/// ```
///
/// An advantage of using `UniqueArc` over [`Arc::new_cyclic`] to build cyclic data structures is that
/// [`Arc::new_cyclic`]'s `data_fn` parameter cannot be async or return a [`Result`]. As shown in the
/// previous example, `UniqueArc` allows for more flexibility in the construction of cyclic data,
/// including fallible or async constructors.
#[unstable(feature = "unique_rc_arc", issue = "112566")]
pub struct UniqueArc<
    T: ?Sized,
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")] A: Allocator = Global,
> {
    ptr: NonNull<ArcInner<T>>,
    // Define the ownership of `ArcInner<T>` for drop-check
    _marker: PhantomData<ArcInner<T>>,
    // Invariance is necessary for soundness: once other `Weak`
    // references exist, we already have a form of shared mutability!
    _marker2: PhantomData<*mut T>,
    alloc: A,
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
unsafe impl<T: ?Sized + Sync + Send, A: Allocator + Send + Sync> Send for UniqueArc<T, A> {}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
unsafe impl<T: ?Sized + Sync + Send, A: Allocator + Send + Sync> Sync for UniqueArc<T, A> {}

/*@
// Phase 2 Concurrent predicates for UniqueArc<T, A>:
// Shares `ArcInner_meta` with `Arc_inv` in `ModeDataOut` (`strong == 0`, `weak == w_cnt + 1`),
// holding `[1/2]ghost_cell(imp_gid, 1)` + exclusive ownership of `(*ptr).data`.
pred<T, A> <UniqueArc<T, A>>.own(t, ua) =
    [_]std::ptr::NonNull_own(default_tid, ua.ptr) &*&
    [_]exists(?ptr) &*& ua.ptr.as_ptr() == ptr &*&
    std::alloc::Allocator(t, ua.alloc, ?alloc_id) &*&
    [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ptr) &*&
    (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
    [1/2]ghost_cell(imp_gid, 1) &*&
    ((<T>.full_borrow_content)(owner_tid, &(*ptr).data))();

pred_ctor UniqueArc_ptr_bc<T, A>(l: *UniqueArc<T, A>, nnp: std::ptr::NonNull<ArcInner<T>>)(;) =
    (*l).ptr |-> nnp &*& struct_UniqueArc_padding(l);

pred_ctor imp_token_(imp_gid: i32)(;) = [1/2]ghost_cell(imp_gid, 1);

pred<T, A> <UniqueArc<T, A>>.share(k, t, l) =
    [_]exists(?nnp) &*&
    [_]frac_borrow(k, UniqueArc_ptr_bc(l, nnp)) &*&
    [_]std::ptr::NonNull_own(default_tid, nnp) &*&
    [_]exists(?ptr) &*& nnp.as_ptr() == ptr &*&
    [_]std::alloc::Allocator_share(k, t, &(*l).alloc, ?alloc_id) &*&
    pointer_within_limits(&(*l).alloc) == true &*&
    [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ptr) &*&
    (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
    [_]frac_borrow(k, imp_token_(imp_gid)) &*&
    [_](<T>.share)(k, owner_tid, &(*ptr).data);

lem UniqueArc_own_mono<T, A0, A1>()
    req type_interp::<T>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        UniqueArc_own::<T, A0>(?t, ?v) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        UniqueArc_own::<T, A1>(t, UniqueArc::<T, A1> { ptr: upcast(v.ptr), alloc: upcast(v.alloc) });
{
    assume(false); // VeriFast issue #610
}

lem UniqueArc_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Send(typeid(UniqueArc<T, A>)) == true &*&
        UniqueArc_own::<T, A>(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& UniqueArc_own::<T, A>(t1, v);
{
    open UniqueArc_own::<T, A>(t0, v);
    std::alloc::Allocator_send::<A>(t1, v.alloc);
    close UniqueArc_own::<T, A>(t1, v);
}

lem UniqueArc_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *UniqueArc<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_]UniqueArc_share::<T, A>(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]UniqueArc_share::<T, A>(k1, t, l);
{
    open UniqueArc_share::<T, A>(k, t, l);
    assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr) &*&
        [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, ?alloc_id, ?layout, ?owner_tid, ptr);
    frac_borrow_mono(k, k1, UniqueArc_ptr_bc(l, nnp));
    std::alloc::Allocator_share_mono::<A>(k, k1, t, &(*l).alloc);
    frac_borrow_mono(k, k1, imp_token_(imp_gid));
    share_mono::<T>(k, k1, owner_tid, &(*ptr).data);
    close UniqueArc_share::<T, A>(k1, t, l);
    leak UniqueArc_share::<T, A>(k1, t, l);
}

lem UniqueArc_Sync_implies_T_Send_Sync<T, A>()
    req is_Sync(typeid(UniqueArc<T, A>)) == true;
    ens is_Send(typeid(T)) == true &*& is_Sync(typeid(T)) == true &*& is_Send(typeid(A)) == true &*& is_Sync(typeid(A)) == true;
{
    assume(false);
}

lem UniqueArc_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Sync(typeid(UniqueArc<T, A>)) == true &*&
        [_]UniqueArc_share::<T, A>(?k, ?t0, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_]UniqueArc_share::<T, A>(k, t1, l);
{
    UniqueArc_Sync_implies_T_Send_Sync::<T, A>();
    open UniqueArc_share::<T, A>(k, t0, l);
    std::alloc::Allocator_sync::<A>(t1);
    close UniqueArc_share::<T, A>(k, t1, l);
    leak UniqueArc_share::<T, A>(k, t1, l);
}

lem UniqueArc_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *UniqueArc<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*&
        full_borrow(k, UniqueArc_full_borrow_content::<T, A>(t, l));
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*&
        [_]UniqueArc_share::<T, A>(k, t, l);
{
    let klong = open_full_borrow_strong_m(k, UniqueArc_full_borrow_content::<T, A>(t, l), q);
    open UniqueArc_full_borrow_content::<T, A>(t, l)();
    open UniqueArc_own::<T, A>(t, ?ua);
    let nnp = ua.ptr;
    assert [_]exists::<*ArcInner<T>>(?ptr) &*&
        std::alloc::Allocator(t, ua.alloc, ?alloc_id) &*&
        [_]ArcInner_meta::<T>(?inv_gid, ?sgid, ?wgid, ?lock_gid, ?imp_gid, alloc_id, ?layout, ?owner_tid, ptr);
    points_to_limits(&(*l).alloc);
    close UniqueArc_ptr_bc::<T, A>(l, nnp)();
    std::alloc::close_Allocator_full_borrow_content_::<A>(t, &(*l).alloc);
    close imp_token_(imp_gid)();
    close sep(imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data))();
    close sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data)))();
    close sep(UniqueArc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data))))();
    {
        pred Ctx() =
            [_]std::ptr::NonNull_own(default_tid, nnp) &*&
            [_]exists(ptr) &*& nnp.as_ptr() == ptr &*&
            [_]ArcInner_meta::<T>(inv_gid, sgid, wgid, lock_gid, imp_gid, alloc_id, layout, owner_tid, ptr) &*&
            (owner_tid == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true));
        close Ctx();
        produce_lem_ptr_chunk full_borrow_convert_strong(
            Ctx,
            sep(UniqueArc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data)))),
            klong,
            UniqueArc_full_borrow_content::<T, A>(t, l)
        )() {
            open Ctx();
            open sep(UniqueArc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data))))();
            open UniqueArc_ptr_bc::<T, A>(l, nnp)();
            open sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data)))();
            std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
            open sep(imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data))();
            open imp_token_(imp_gid)();
            close UniqueArc_own::<T, A>(t, *l);
            close UniqueArc_full_borrow_content::<T, A>(t, l)();
        } {
            close_full_borrow_strong_m(
                klong,
                UniqueArc_full_borrow_content::<T, A>(t, l),
                sep(UniqueArc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data))))
            );
        }
    }
    full_borrow_mono(klong, k, sep(UniqueArc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data)))));
    full_borrow_split_m(k, UniqueArc_ptr_bc::<T, A>(l, nnp), sep(std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data))));
    full_borrow_split_m(k, std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id), sep(imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data)));
    full_borrow_split_m(k, imp_token_(imp_gid), <T>.full_borrow_content(owner_tid, &(*ptr).data));
    full_borrow_into_frac_m(k, UniqueArc_ptr_bc::<T, A>(l, nnp));
    std::alloc::share_Allocator_full_borrow_content_m::<A>(k, t, &(*l).alloc, alloc_id);
    full_borrow_into_frac_m(k, imp_token_(imp_gid));
    share_full_borrow_m::<T>(k, owner_tid, &(*ptr).data);
    leak exists(nnp);
    close UniqueArc_share::<T, A>(k, t, l);
    leak UniqueArc_share::<T, A>(k, t, l);
}

lem init_ref_UniqueArc<T, A>(p: *UniqueArc<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*&
        [_]UniqueArc_share::<T, A>(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_]UniqueArc_share::<T, A>(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    assume(false);
}
@*/

#[unstable(feature = "unique_rc_arc", issue = "112566")]
// #[unstable(feature = "coerce_unsized", issue = "18598")]
impl<T: ?Sized + Unsize<U>, U: ?Sized, A: Allocator> CoerceUnsized<UniqueArc<U, A>>
    for UniqueArc<T, A>
{
}

//#[unstable(feature = "unique_rc_arc", issue = "112566")]
#[unstable(feature = "dispatch_from_dyn", issue = "none")]
impl<T: ?Sized + Unsize<U>, U: ?Sized> DispatchFromDyn<UniqueArc<U>> for UniqueArc<T> {}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized + fmt::Display, A: Allocator> fmt::Display for UniqueArc<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&**self, f)
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized + fmt::Debug, A: Allocator> fmt::Debug for UniqueArc<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized, A: Allocator> fmt::Pointer for UniqueArc<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Pointer::fmt(&(&raw const **self), f)
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized, A: Allocator> borrow::Borrow<T> for UniqueArc<T, A> {
    fn borrow(&self) -> &T {
        self
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized, A: Allocator> borrow::BorrowMut<T> for UniqueArc<T, A> {
    fn borrow_mut(&mut self) -> &mut T {
        self
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized, A: Allocator> AsRef<T> for UniqueArc<T, A> {
    fn as_ref(&self) -> &T {
        self
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized, A: Allocator> AsMut<T> for UniqueArc<T, A> {
    fn as_mut(&mut self) -> &mut T {
        self
    }
}

#[cfg(not(no_global_oom_handling))]
#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T> From<T> for UniqueArc<T> {
    #[inline(always)]
    fn from(value: T) -> Self {
        Self::new(value)
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized, A: Allocator> Unpin for UniqueArc<T, A> {}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized + PartialEq, A: Allocator> PartialEq for UniqueArc<T, A> {
    /// Equality for two `UniqueArc`s.
    ///
    /// Two `UniqueArc`s are equal if their inner values are equal.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(unique_rc_arc)]
    /// use std::sync::UniqueArc;
    ///
    /// let five = UniqueArc::new(5);
    ///
    /// assert!(five == UniqueArc::new(5));
    /// ```
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        PartialEq::eq(&**self, &**other)
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized + PartialOrd, A: Allocator> PartialOrd for UniqueArc<T, A> {
    /// Partial comparison for two `UniqueArc`s.
    ///
    /// The two are compared by calling `partial_cmp()` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(unique_rc_arc)]
    /// use std::sync::UniqueArc;
    /// use std::cmp::Ordering;
    ///
    /// let five = UniqueArc::new(5);
    ///
    /// assert_eq!(Some(Ordering::Less), five.partial_cmp(&UniqueArc::new(6)));
    /// ```
    #[inline(always)]
    fn partial_cmp(&self, other: &UniqueArc<T, A>) -> Option<Ordering> {
        (**self).partial_cmp(&**other)
    }

    /// Less-than comparison for two `UniqueArc`s.
    ///
    /// The two are compared by calling `<` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(unique_rc_arc)]
    /// use std::sync::UniqueArc;
    ///
    /// let five = UniqueArc::new(5);
    ///
    /// assert!(five < UniqueArc::new(6));
    /// ```
    #[inline(always)]
    fn lt(&self, other: &UniqueArc<T, A>) -> bool {
        **self < **other
    }

    /// 'Less than or equal to' comparison for two `UniqueArc`s.
    ///
    /// The two are compared by calling `<=` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(unique_rc_arc)]
    /// use std::sync::UniqueArc;
    ///
    /// let five = UniqueArc::new(5);
    ///
    /// assert!(five <= UniqueArc::new(5));
    /// ```
    #[inline(always)]
    fn le(&self, other: &UniqueArc<T, A>) -> bool {
        **self <= **other
    }

    /// Greater-than comparison for two `UniqueArc`s.
    ///
    /// The two are compared by calling `>` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(unique_rc_arc)]
    /// use std::sync::UniqueArc;
    ///
    /// let five = UniqueArc::new(5);
    ///
    /// assert!(five > UniqueArc::new(4));
    /// ```
    #[inline(always)]
    fn gt(&self, other: &UniqueArc<T, A>) -> bool {
        **self > **other
    }

    /// 'Greater than or equal to' comparison for two `UniqueArc`s.
    ///
    /// The two are compared by calling `>=` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(unique_rc_arc)]
    /// use std::sync::UniqueArc;
    ///
    /// let five = UniqueArc::new(5);
    ///
    /// assert!(five >= UniqueArc::new(5));
    /// ```
    #[inline(always)]
    fn ge(&self, other: &UniqueArc<T, A>) -> bool {
        **self >= **other
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized + Ord, A: Allocator> Ord for UniqueArc<T, A> {
    /// Comparison for two `UniqueArc`s.
    ///
    /// The two are compared by calling `cmp()` on their inner values.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(unique_rc_arc)]
    /// use std::sync::UniqueArc;
    /// use std::cmp::Ordering;
    ///
    /// let five = UniqueArc::new(5);
    ///
    /// assert_eq!(Ordering::Less, five.cmp(&UniqueArc::new(6)));
    /// ```
    #[inline]
    fn cmp(&self, other: &UniqueArc<T, A>) -> Ordering {
        (**self).cmp(&**other)
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized + Eq, A: Allocator> Eq for UniqueArc<T, A> {}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized + Hash, A: Allocator> Hash for UniqueArc<T, A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (**self).hash(state);
    }
}

impl<T> UniqueArc<T, Global> {
    /// Creates a new `UniqueArc`.
    ///
    /// Weak references to this `UniqueArc` can be created with [`UniqueArc::downgrade`]. Upgrading
    /// these weak references will fail before the `UniqueArc` has been converted into an [`Arc`].
    /// After converting the `UniqueArc` into an [`Arc`], any weak references created beforehand will
    /// point to the new [`Arc`].
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    #[must_use]
    pub fn new(value: T) -> Self
    //@ req thread_token(?t) &*& <T>.own(t, value);
    //@ ens thread_token(t) &*& UniqueArc_own::<T, std::alloc::Global>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::produce_Allocator_Global(t);
        //@ std::alloc::Allocator_to_own(std::alloc::Global {});
        Self::new_in(value, Global)
    }

    /// Like [`new`](Self::new), but returns an error if the allocation
    /// fails, instead of calling [`handle_alloc_error`].
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    pub fn try_new(value: T) -> Result<Self, AllocError>
    //@ req thread_token(?t) &*& <T>.own(t, value);
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(u) => UniqueArc_own::<T, std::alloc::Global>(t, u),
            Result::Err(e) => <std::alloc::AllocError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<UniqueArc<T, std::alloc::Global>, std::alloc::AllocError>(_t, r);
    }
    @*/
    {
        //@ std::alloc::produce_Allocator_Global(t);
        //@ std::alloc::Allocator_to_own(std::alloc::Global {});
        Self::try_new_in(value, Global)
    }
}

impl<T, A: Allocator> UniqueArc<T, A> {
    /// Creates a new `UniqueArc` in the provided allocator.
    ///
    /// Weak references to this `UniqueArc` can be created with [`UniqueArc::downgrade`]. Upgrading
    /// these weak references will fail before the `UniqueArc` has been converted into an [`Arc`].
    /// After converting the `UniqueArc` into an [`Arc`], any weak references created beforehand will
    /// point to the new [`Arc`].
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    // #[unstable(feature = "allocator_api", issue = "163177")]
    #[must_use]
    pub fn new_in(data: T, alloc: A) -> Self
    //@ req thread_token(?t) &*& <T>.own(t, data) &*& <A>.own(t, alloc);
    //@ ens thread_token(t) &*& UniqueArc_own::<T, A>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ std::alloc::open_Allocator_own(alloc);
        //@ assert std::alloc::Allocator(t, alloc, ?aid);
        let inner = ArcInner {
            strong: atomic::AtomicUsize::new(0),
            // keep one weak reference so if all the weak pointers that are created are dropped
            // the UniqueArc still stays valid.
            weak: atomic::AtomicUsize::new(1),
            data,
        };
        //@ close drop_perm::<ArcInner<T>>(false, True, t, inner);
        let b = Box::new_in(inner, alloc);
        //@ open drop_perm::<ArcInner<T>>(false, True, t, inner);
        let (ptr, alloc) = Box::into_non_null_with_allocator(b);
        let r = Self { ptr, _marker: PhantomData, _marker2: PhantomData, alloc };
        //@ init_UniqueArc_from_box_in::<T, A>(t, ptr, r.alloc, aid);
        r
    }

    /// Like [`new_in`](Self::new_in), but returns an error if the allocation
    /// fails, instead of calling [`handle_alloc_error`].
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    // #[unstable(feature = "allocator_api", issue = "163177")]
    pub fn try_new_in(data: T, alloc: A) -> Result<Self, AllocError>
    //@ req thread_token(?t) &*& <T>.own(t, data) &*& <A>.own(t, alloc);
    /*@
    ens thread_token(t) &*&
        match result {
            Result::Ok(u) => UniqueArc_own::<T, A>(t, u),
            Result::Err(e) => <std::alloc::AllocError>.own(t, e),
        };
    @*/
    //@ on_unwind_ens thread_token(t);
    /*@
    safety_proof {
        let r = call();
        close arc_atomic_cas::Result_own::<UniqueArc<T, A>, std::alloc::AllocError>(_t, r);
    }
    @*/
    {
        //@ std::alloc::open_Allocator_own(alloc);
        //@ assert std::alloc::Allocator(t, alloc, ?aid);
        let (ptr, alloc) = Box::into_non_null_with_allocator(unsafe {
            Box_try_new_in__VeriFast_wrapper(
                ArcInner {
                    strong: atomic::AtomicUsize::new(0),
                    // keep one weak reference so if all the weak pointers that are created are dropped
                    // the UniqueArc still stays valid.
                    weak: atomic::AtomicUsize::new(1),
                    data,
                },
                alloc,
            )
        }?);
        let ua = Self { ptr, _marker: PhantomData, _marker2: PhantomData, alloc };
        //@ init_UniqueArc_from_box_in::<T, A>(t, ptr, ua.alloc, aid);
        Ok(ua)
    }

    /// Consumes the `UniqueArc`, returning its wrapped value and allocator.
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    // #[unstable(feature = "allocator_api", issue = "163177")]
    #[must_use]
    pub fn unwrap_with_allocator(this: Self) -> (T, A) {
        let inner_ptr = this.ptr;
        let (data_ptr, alloc) = Self::into_raw_with_allocator(this);

        // SAFETY: Conceptually moves out of the `UniqueRc`.
        // We do not use the data inside ever again.
        let val = unsafe { data_ptr.read() };

        // Drop the strong-weak ref
        drop(Weak { ptr: inner_ptr, alloc: &alloc });

        (val, alloc)
    }

    /// Consumes the `UniqueArc`, returning its wrapped value.
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    #[must_use]
    pub fn unwrap(this: Self) -> T {
        Self::unwrap_with_allocator(this).0
    }

    /// Maps the value in a `UniqueArc`, reusing the allocation if possible.
    ///
    /// `f` is called on a reference to the value in the `UniqueArc`, and the result is returned,
    /// also in a `UniqueArc`.
    ///
    /// Note: this is an associated function, which means that you have
    /// to call it as `UniqueArc::map(u, f)` instead of `u.map(f)`. This
    /// is so that there is no conflict with a method on the inner type.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(unique_rc_arc)]
    ///
    /// use std::sync::UniqueArc;
    ///
    /// let r = UniqueArc::new(7);
    /// let new = UniqueArc::map(r, |i| i + 7);
    /// assert_eq!(*new, 14);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    pub fn map<U>(this: Self, f: impl FnOnce(T) -> U) -> UniqueArc<U, A> {
        if size_of::<T>() == size_of::<U>()
            && align_of::<T>() == align_of::<U>()
            && UniqueArc::weak_count(&this) == 0
        {
            // ignore-tidy-undocumented-unsafe
            unsafe {
                let (ptr, alloc) = UniqueArc::into_raw_with_allocator(this);
                let value = ptr.read();
                let allocation =
                    UniqueArc::from_raw_with_allocator(ptr.cast::<mem::MaybeUninit<U>>(), alloc);

                UniqueArc::write(allocation, f(value))
            }
        } else {
            let (val, alloc) = UniqueArc::unwrap_with_allocator(this);
            UniqueArc::new_in(f(val), alloc)
        }
    }

    /// Attempts to map the value in a `UniqueArc`, reusing the allocation if possible.
    ///
    /// `f` is called on a reference to the value in the `UniqueArc`, and if the operation succeeds,
    /// the result is returned, also in a `UniqueArc`.
    ///
    /// Note: this is an associated function, which means that you have
    /// to call it as `UniqueArc::try_map(u, f)` instead of `u.try_map(f)`. This
    /// is so that there is no conflict with a method on the inner type.
    ///
    /// # Examples
    ///
    /// ```
    /// #![feature(smart_pointer_try_map)]
    /// #![feature(unique_rc_arc)]
    ///
    /// use std::sync::UniqueArc;
    ///
    /// let b = UniqueArc::new(7);
    /// let new = UniqueArc::try_map(b, u32::try_from).unwrap();
    /// assert_eq!(*new, 7);
    /// ```
    #[cfg(not(no_global_oom_handling))]
    #[unstable(feature = "smart_pointer_try_map", issue = "144419")]
    pub fn try_map<R>(
        this: Self,
        f: impl FnOnce(T) -> R,
    ) -> <R::Residual as Residual<UniqueArc<R::Output, A>>>::TryType
    where
        R: Try,
        R::Residual: Residual<UniqueArc<R::Output, A>>,
    {
        if size_of::<T>() == size_of::<R::Output>()
            && align_of::<T>() == align_of::<R::Output>()
            && UniqueArc::weak_count(&this) == 0
        {
            // ignore-tidy-undocumented-unsafe
            unsafe {
                let (ptr, alloc) = UniqueArc::into_raw_with_allocator(this);
                let value = ptr.read();
                let allocation = UniqueArc::from_raw_with_allocator(
                    ptr.cast::<mem::MaybeUninit<R::Output>>(),
                    alloc,
                );

                try { UniqueArc::write(allocation, f(value)?) }
            }
        } else {
            let (val, alloc) = UniqueArc::unwrap_with_allocator(this);
            try { UniqueArc::new_in(f(val)?, alloc) }
        }
    }
}

impl<T: ?Sized, A: Allocator> UniqueArc<T, A> {
    #[cfg(not(no_global_oom_handling))]
    unsafe fn from_raw_with_allocator(ptr: *const T, alloc: A) -> Self
    //@ req is_power_of_2(std::mem::align_of_val(ptr)) == true &*& std::mem::align_of_val(ptr) <= isize::MAX as usize &*& arc_data_offset(std::mem::align_of_val(ptr)) <= isize::MAX as usize &*& arc_data_offset(std::mem::align_of_val(ptr)) < (ptr as usize) &*& ptr_within_limits(ptr as pointer) == true &*& ptr_within_limits(ptr_add(ptr as pointer, -arc_data_offset(std::mem::align_of_val(ptr)))) == true;
    //@ ens result.ptr.as_ptr() == (ptr_add(ptr as pointer, -arc_data_offset(std::mem::align_of_val(ptr))) as *T) as *ArcInner<T> && result.alloc == alloc;
    //@ on_unwind_ens false;
    {
        // SAFETY: Upheld by caller.
        let offset = unsafe { data_offset(ptr) };

        // Reverse the offset to find the original ArcInner.
        // SAFETY: Upheld by caller.
        let rc_ptr = unsafe { ptr_byte_sub__VeriFast_wrapper(ptr, offset) as *mut ArcInner<T> };

        Self {
            // SAFETY: Upheld by caller.
            ptr: unsafe { NonNull_new_unchecked__VeriFast_wrapper(rc_ptr) },
            _marker: PhantomData,
            _marker2: PhantomData,
            alloc,
        }
    }

    fn into_raw_with_allocator(this: Self) -> (*const T, A)
    //@ req pointer_within_limits(&(*this.ptr.as_ptr()).data) == true;
    //@ ens result.0 == &(*this.ptr.as_ptr()).data && result.1 == this.alloc;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <UniqueArc<T, A>>.own(_t, this);
        assert [_]exists::<*ArcInner<T>>(?ptr) &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        leak [1/2]ghost_cell(img, 1) &*& ((<T>.full_borrow_content)(ot, &(*ptr).data))();
        let r = call();
        std::alloc::Allocator_to_own(r.1);
        close raw_ptr_own::<T>()(_t, r.0);
        close_tuple_2_own::<*const T, A>(_t, r);
    }
    @*/
    {
        let mut me = ManuallyDrop::new(this);
        //@ close_points_to(&me);
        //@ let me_ref = precreate_ref(&me as *UniqueArc<T, A>);
        //@ init_ref_readonly(me_ref, 1/2);
        //@ open_points_to(me_ref);
        let ptr = Self::as_ptr(&*me);
        //@ close_points_to(me_ref, 1/2);
        //@ end_ref_readonly(me_ref);
        //@ let me_ref2 = precreate_ref(&me as *UniqueArc<T, A>);
        //@ init_ref_readonly(me_ref2, 1/2);
        //@ open_points_to(me_ref2);
        //@ let alloc_ref = precreate_ref(&(*me_ref2).alloc);
        //@ init_ref_readonly(alloc_ref, 1/2);
        // SAFETY: The copy of the allocator stored in `this` is forgotten
        let alloc = unsafe { ptr::read(&me.alloc) };
        //@ end_ref_readonly(alloc_ref);
        //@ close_points_to(me_ref2, 1/2);
        //@ end_ref_readonly(me_ref2);
        //@ open_points_to(&me);
        (ptr, alloc)
    }

    /// Converts the `UniqueArc` into a regular [`Arc`].
    ///
    /// This consumes the `UniqueArc` and returns a regular [`Arc`] that contains the `value` that
    /// is passed to `into_arc`.
    ///
    /// Any weak references created before this method is called can now be upgraded to strong
    /// references.
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    #[must_use]
    pub fn into_arc(this: Self) -> Arc<T, A>
    //@ req thread_token(?t) &*& UniqueArc_own::<T, A>(t, this);
    //@ ens thread_token(t) &*& Arc_own::<T, A>(t, result);
    //@ on_unwind_ens thread_token(t);
    {
        //@ open UniqueArc_own::<T, A>(t, ?this_val);
        //@ let nnp = this_val.ptr;
        //@ assert [_]exists::<*ArcInner<T>>(?ptr) &*& std::alloc::Allocator(t, this_val.alloc, ?aid);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        let md = ManuallyDrop::new(this);

        // Move the allocator out.
        // SAFETY: `this.alloc` will not be accessed again, nor dropped because it is in
        // a `ManuallyDrop`.
        //@ let alloc_ref = precreate_ref(&md.alloc);
        //@ init_ref_readonly(alloc_ref, 1/2);
        let alloc: A = unsafe { ptr::read(&md.alloc) };
        //@ end_ref_readonly(alloc_ref);
        //@ close [1/2]UniqueArc_alloc(&md, _);

        // SAFETY: This pointer was allocated at creation time so we know it is valid.
        unsafe {
            // Convert our weak reference into a strong reference
            {
                /*@
                pred Pre() =
                    type_interp::<T>() &*&
                    [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)) &*&
                    [1/2]ghost_cell(img, 1) &*&
                    ((<T>.full_borrow_content)(ot, &(*ptr).data))();
                pred Post() =
                    ticket(dlft_pred, sg, ?frac) &*&
                    [frac]dlft_pred(sg, some(?dk)) &*&
                    [_](<T>.share)(dk, ot, &(*ptr).data);
                @*/
                //@ produce_type_interp::<T>();
                //@ close Pre();
                /*@
                produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_store_ghop(&(*ptr).strong, 1, Pre, Post)() {
                    open Pre();
                    let dk = begin_lifetime_m();
                    borrow_m(dk, (<T>.full_borrow_content)(ot, &(*ptr).data));
                    share_full_borrow_m_unsized::<T>(dk, ot, &(*ptr).data);
                    open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                    open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                    assert [1/2]ghost_cell::<arc_mode>(ig, ?mode);
                    match mode {
                        ModeShared(dk0) => { merge_fractions ghost_cell(img, _); }
                        ModeExclusive => { merge_fractions ghost_cell(img, _); }
                        ModeExclusiveLocked => { merge_fractions ghost_cell(img, _); }
                        ModeDataOut => {
                            assert arc_atomic_cas::is_AtomicUsize_store_op(?op, &(*ptr).strong, 1, ?P, ?Q);
                            op();
                            merge_fractions ghost_cell(img, _);
                            ghost_cell_mutate(img, 0);
                            merge_fractions ghost_cell::<arc_mode>(ig, _);
                            ghost_cell_mutate(ig, ModeShared(dk));
                            stop_counting(dlft_pred, sg);
                            open dlft_pred(sg, none);
                            ghost_cell_mutate(sg, some(dk));
                            close dlft_pred(sg, some(dk));
                            start_counting(dlft_pred, sg);
                            let frac = create_ticket(dlft_pred, sg);
                            close shared_weak_lock(lg, sg, dk, false);
                            close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                            close_atomic_space(Marc);
                            leak type_interp::<T>();
                            close Post();
                        }
                        ModeDataDropped => { merge_fractions ghost_cell(img, _); }
                        ModeDealloced => { merge_fractions ghost_cell(img, _); }
                    }
                };
                @*/
                (*NonNull_as_ptr__VeriFast_wrapper(md.ptr)).strong.store(1, Release); //~ignore_ref_creation
                //@ open Post();
            }
            let r = Arc::from_inner_in(md.ptr, alloc);
            //@ close exists::<bool>(false);
            //@ close Arc_own::<T, A>(t, r);
            r
        }
    }

    #[cfg(not(no_global_oom_handling))]
    fn weak_count<'a>(this: &'a Self) -> usize
    //@ req [?qa]lifetime_token('a) &*& [_]UniqueArc_share::<T, A>('a, ?t, this);
    //@ ens [qa]lifetime_token('a);
    //@ on_unwind_ens false;
    {
        //@ open UniqueArc_share::<T, A>('a, t, this);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ open_frac_borrow('a, UniqueArc_ptr_bc(this, nnp), qa/2);
        //@ open [?fp]UniqueArc_ptr_bc::<T, A>(this, nnp)();
        //@ points_to_limits(&(*this).ptr);
        let inner_ref = this.inner(); //~ignore_ref_creation
        //@ close [fp]UniqueArc_ptr_bc::<T, A>(this, nnp)();
        //@ close_frac_borrow(fp, UniqueArc_ptr_bc(this, nnp));
        let wc: usize;
        {
            /*@
            pred Pre() =
                [qa/2]lifetime_token('a) &*&
                [_]frac_borrow('a, imp_token_(img)) &*&
                [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
            pred Post(rv: usize) = [qa/2]lifetime_token('a) &*& rv >= 1;
            @*/
            //@ close Pre();
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_load_ghop(&(*ptr).weak, Pre, Post)() {
                open Pre();
                open_frac_borrow_m('a, imp_token_(img), qa/2);
                open [?qi]imp_token_(img)();
                ghost_cell_fraction_info(img);
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                assert [1/2]ghost_cell::<arc_mode>(ig, ?mode);
                match mode {
                    ModeShared(dk0) => { merge_fractions ghost_cell(img, _); }
                    ModeExclusive => { merge_fractions ghost_cell(img, _); }
                    ModeExclusiveLocked => { merge_fractions ghost_cell(img, _); }
                    ModeDataOut => {
                        assert arc_atomic_cas::is_AtomicUsize_load_op(?op, &(*ptr).weak, ?P, ?Q);
                        op();
                        close [qi]imp_token_(img)();
                        close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                        close_atomic_space(Marc);
                        close_frac_borrow_m(qi, imp_token_(img));
                        assert Q(?rv);
                        close Post(rv);
                    }
                    ModeDataDropped => { merge_fractions ghost_cell(img, _); }
                    ModeDealloced => { merge_fractions ghost_cell(img, _); }
                }
            };
            @*/
            wc = inner_ref.weak.load(Acquire); //~ignore_ref_creation
            //@ open Post(wc);
        }
        wc - 1
    }

    #[cfg(not(no_global_oom_handling))]
    fn inner<'a>(&'a self) -> &'a ArcInner<T>
    //@ req [?f](*self).ptr |-> ?nnp &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, nnp.as_ptr());
    //@ ens [f](*self).ptr |-> nnp &*& result == nnp.as_ptr();
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open UniqueArc_share::<T, A>('a, _t, self);
        assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        open_frac_borrow('a, UniqueArc_ptr_bc(self, nnp), _q_a);
        open [?f]UniqueArc_ptr_bc::<T, A>(self, nnp)();
        let r = call();
        close [f]UniqueArc_ptr_bc::<T, A>(self, nnp)();
        close_frac_borrow(f, UniqueArc_ptr_bc(self, nnp));
        open ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        close ArcInner_share::<T>('a, _t, r);
        leak ArcInner_share::<T>('a, _t, r);
    }
    @*/
    {
        //@ points_to_limits(&(*self).ptr);
        // SAFETY: while this UniqueArc is alive we're guaranteed that the inner pointer is valid.
        unsafe { NonNull_as_ref_ArcInner__VeriFast_wrapper(&self.ptr) } //~ignore_ref_creation
    }

    fn as_ptr<'a>(this: &'a Self) -> *const T
    //@ req [?f](*this).ptr |-> ?nnp &*& pointer_within_limits(&(*nnp.as_ptr()).data) == true;
    //@ ens [f](*this).ptr |-> nnp &*& result == &(*nnp.as_ptr()).data;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open UniqueArc_share::<T, A>('a, _t, this);
        assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr) &*&
            [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        open_frac_borrow('a, UniqueArc_ptr_bc(this, nnp), _q_a);
        open [?f]UniqueArc_ptr_bc::<T, A>(this, nnp)();
        let r = call();
        close [f]UniqueArc_ptr_bc::<T, A>(this, nnp)();
        close_frac_borrow(f, UniqueArc_ptr_bc(this, nnp));
    }
    @*/
    {
        let ptr: *mut ArcInner<T> = NonNull_as_ptr__VeriFast_wrapper(this.ptr);

        // SAFETY: This cannot go through Deref::deref or UniqueArc::inner because
        // this is required to retain raw/mut provenance such that e.g. `get_mut` can
        // write through the pointer after the Rc is recovered through `from_raw`.
        unsafe { &raw mut (*ptr).data }
    }

    #[inline]
    fn into_inner_with_allocator(this: Self) -> (NonNull<ArcInner<T>>, A)
    //@ req true;
    //@ ens result.0 == this.ptr && result.1 == this.alloc;
    //@ on_unwind_ens false;
    /*@
    safety_proof {
        open <UniqueArc<T, A>>.own(_t, this);
        assert [_]exists::<*ArcInner<T>>(?ptr) &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        leak [1/2]ghost_cell(img, 1) &*& ((<T>.full_borrow_content)(ot, &(*ptr).data))();
        let r = call();
        std::alloc::Allocator_to_own(r.1);
        close_NonNull_own_unsized(_t, r.0);
        close_tuple_2_own::<std::ptr::NonNull<ArcInner<T>>, A>(_t, r);
    }
    @*/
    {
        let me = mem::ManuallyDrop::new(this);
        //@ let alloc_ref = precreate_ref(&me.alloc);
        //@ init_ref_readonly(alloc_ref, 1/2);
        // SAFETY: Pointer is valid for reads and only read once.
        let r = (me.ptr, unsafe { ptr::read(&me.alloc) });
        //@ end_ref_readonly(alloc_ref);
        //@ close [1/2]UniqueArc_alloc(&me, _);
        r
    }

    #[inline]
    unsafe fn from_inner_in(ptr: NonNull<ArcInner<T>>, alloc: A) -> Self
    //@ req true;
    //@ ens result.ptr == ptr && result.alloc == alloc;
    //@ on_unwind_ens false;
    {
        Self { ptr, _marker: PhantomData, _marker2: PhantomData, alloc }
    }
}

impl<T: ?Sized, A: AllocatorClone> UniqueArc<T, A> {
    /// Creates a new weak reference to the `UniqueArc`.
    ///
    /// Attempting to upgrade this weak reference will fail before the `UniqueArc` has been converted
    /// to a [`Arc`] using [`UniqueArc::into_arc`].
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    #[must_use]
    pub fn downgrade<'a>(this: &'a Self) -> Weak<T, A>
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& [_]UniqueArc_share::<T, A>('a, t, this);
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& Weak_own::<T, A>(t, result);
    //@ on_unwind_ens thread_token(t) &*& [qa]lifetime_token('a);
    {
        //@ open UniqueArc_share::<T, A>('a, t, this);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ open_frac_borrow('a, UniqueArc_ptr_bc(this, nnp), qa/2);
        //@ open [?fp]UniqueArc_ptr_bc::<T, A>(this, nnp)();
        // Using a relaxed ordering is alright here, as knowledge of the
        // original reference prevents other threads from erroneously deleting
        // the object or converting the object to a normal `Arc<T, A>`.
        //
        // Note that we don't need to test if the weak counter is locked because there
        // are no such operations like `Arc::get_mut` or `Arc::make_mut` that will lock
        // the weak counter.
        //
        // SAFETY: This pointer was allocated at creation time so we know it is valid.
        let old_size: usize;
        {
            /*@
            pred Frame() =
                [qa/2]lifetime_token('a) &*&
                [_]frac_borrow('a, imp_token_(img)) &*&
                [_]atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
            pred GhostPost(rv: usize) =
                ticket(weak_pred, wg, ?wf) &*& [wf]weak_pred(wg, false);
            @*/
            //@ close Frame();
            /*@
            produce_lem_ptr_chunk arc_atomic_cas::AtomicUsize_fetch_add_relaxed_ghop(&(*ptr).weak, 1, Frame, GhostPost)() {
                open Frame();
                open_frac_borrow_m('a, imp_token_(img), qa/2);
                open [?qi]imp_token_(img)();
                ghost_cell_fraction_info(img);
                open_atomic_space(Marc, Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr));
                open Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                assert [1/2]ghost_cell::<arc_mode>(ig, ?mode);
                match mode {
                    ModeShared(dk0) => { merge_fractions ghost_cell(img, _); }
                    ModeExclusive => { merge_fractions ghost_cell(img, _); }
                    ModeExclusiveLocked => { merge_fractions ghost_cell(img, _); }
                    ModeDataOut => {
                        assert counting(weak_pred, wg, ?w_cnt, false);
                        assert arc_atomic_cas::is_AtomicUsize_fetch_add_op(?op, &(*ptr).weak, 1, ?P, ?Q);
                        if w_cnt + 1 > isize::MAX as usize {
                            // Documented Rust Arc/Weak overflow assumption (arc.rs L2536, TRUSTED-MODEL.md §3.3):
                            // fewer than isize::MAX - 1 concurrent threads pause between fetch_add and abort().
                            assume(w_cnt + 1 < usize::MAX - 1);
                        } else {}
                        mod_eq_plus_one(w_cnt + 1, usize::MAX);
                        op();
                        let wf = create_ticket(weak_pred, wg);
                        close [qi]imp_token_(img)();
                        close Arc_inv::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr)();
                        close_atomic_space(Marc);
                        close_frac_borrow_m(qi, imp_token_(img));
                        close Frame();
                        close GhostPost(w_cnt + 1);
                    }
                    ModeDataDropped => { merge_fractions ghost_cell(img, _); }
                    ModeDealloced => { merge_fractions ghost_cell(img, _); }
                }
            };
            @*/
            old_size = unsafe { (*NonNull_as_ptr__VeriFast_wrapper(this.ptr)).weak.fetch_add(1, Relaxed) }; //~ignore_ref_creation
            //@ open Frame();
            //@ open GhostPost(old_size);
        }

        // See comments in Arc::clone() for why we do this (for mem::forget).
        if old_size > MAX_REFCOUNT {
            intrinsics::abort();
        }

        let ptr_v = this.ptr;
        //@ close [fp]UniqueArc_ptr_bc::<T, A>(this, nnp)();
        //@ close_frac_borrow(fp, UniqueArc_ptr_bc(this, nnp));
        let alloc_clone = unsafe { Allocator_clone_from_share__VeriFast_wrapper(&this.alloc) }; //~ignore_ref_creation
        let r = Weak { ptr: ptr_v, alloc: alloc_clone };
        //@ close exists::<bool>(false);
        //@ close Weak_own::<T, A>(t, r);
        r
    }
}

impl<T, A: Allocator> UniqueArc<mem::MaybeUninit<T>, A> {
    /// Writes the value and converts to `UniqueArc<T, A>`.
    ///
    /// This method converts similarly to [`assume_init`](Self::assume_init) but
    /// writes `value` into it before conversion, thus guaranteeing safety.
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    #[must_use]
    pub fn write(mut this: Self, value: T) -> UniqueArc<T, A> {
        // SAFETY: Writing initialises the wrapped value.
        unsafe {
            this.write(value);
            this.assume_init()
        }
    }

    /// Converts to `UniqueArc<T, A>`.
    ///
    /// # Safety
    ///
    /// As with [`MaybeUninit::assume_init`],
    /// it is up to the caller to guarantee that the value
    /// really is in an initialized state.
    /// Calling this when the content is not yet fully initialized
    /// causes immediate undefined behavior.
    ///
    /// [`MaybeUninit::assume_init`]: mem::MaybeUninit::assume_init
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    #[must_use]
    pub unsafe fn assume_init(self) -> UniqueArc<T, A>
    //@ req UniqueArc_own::<T, A>(?t, UniqueArc::<T, A> { ptr: std::ptr::NonNull::new(self.ptr.as_ptr() as *ArcInner<T>), alloc: self.alloc });
    //@ ens UniqueArc_own::<T, A>(t, result) &*& result.ptr.as_ptr() == self.ptr.as_ptr() as *ArcInner<T> && result.alloc == self.alloc;
    //@ on_unwind_ens false;
    {
        let (ptr, alloc) = UniqueArc::into_inner_with_allocator(self);
        //@ std::ptr::NonNull_Sized_as_ptr(ptr);
        // SAFETY: Upheld by caller.
        unsafe { UniqueArc::from_inner_in(ptr.cast(), alloc) }
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized, A: Allocator> Deref for UniqueArc<T, A> {
    type Target = T;

    fn deref<'a>(&'a self) -> &'a T
    //@ req [?qa]lifetime_token('a) &*& [_]UniqueArc_share::<T, A>('a, ?t, self);
    //@ ens [qa]lifetime_token('a) &*& [_](<T>.share)('a, t, result);
    //@ on_unwind_ens false;
    {
        //@ open UniqueArc_share::<T, A>('a, t, self);
        //@ assert [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?nnp) &*& [_]exists::<*ArcInner<T>>(?ptr) &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, ?aid, ?lay, ?ot, ptr);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ if ot != t { produce_type_interp::<T>(); Sync_sync_unsized::<T>('a, ot, t, &(*ptr).data); leak type_interp::<T>(); } else {}
        //@ open_frac_borrow('a, UniqueArc_ptr_bc(self, nnp), qa/2);
        //@ open [?f]UniqueArc_ptr_bc::<T, A>(self, nnp)();
        //@ points_to_limits(&(*self).ptr);
        // SAFETY: This pointer was allocated at creation time so we know it is valid.
        let r = unsafe { NonNull_ArcInner_data_ref__VeriFast_wrapper(&self.ptr) }; //~ignore_ref_creation
        //@ close [f]UniqueArc_ptr_bc::<T, A>(self, nnp)();
        //@ close_frac_borrow(f, UniqueArc_ptr_bc(self, nnp));
        r //~ignore_ref_creation
    }
}

// #[unstable(feature = "unique_rc_arc", issue = "112566")]
#[unstable(feature = "pin_coerce_unsized_trait", issue = "150112")]
unsafe impl<T: ?Sized, A: StaticAllocator> PinSafePointer for UniqueArc<T, A> {}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized, A: Allocator> DerefMut for UniqueArc<T, A> {
    fn deref_mut<'a>(&'a mut self) -> &'a mut T
    //@ req thread_token(?t) &*& [?qa]lifetime_token('a) &*& full_borrow('a, UniqueArc_full_borrow_content::<T, A>(t, self));
    //@ ens thread_token(t) &*& [qa]lifetime_token('a) &*& full_borrow('a, <T>.full_borrow_content(t, result));
    //@ on_unwind_ens false;
    {
        //@ let klong = open_full_borrow_strong('a, UniqueArc_full_borrow_content::<T, A>(t, self), qa);
        //@ open UniqueArc_full_borrow_content::<T, A>(t, self)();
        //@ open UniqueArc_own::<T, A>(t, ?ua);
        //@ let nnp = ua.ptr;
        //@ assert [_]exists::<*ArcInner<T>>(?ptr) &*& std::alloc::Allocator(t, ua.alloc, ?aid) &*& [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ open_full_borrow_content_unsized::<T>(ot, &(*ptr).data);
        //@ assert *(&(*ptr).data) |-> ?v0;
        //@ produce_type_interp::<T>();
        //@ if ot != t { Send_send_unsized::<T>(ot, t, v0); } else {}
        // SAFETY: This pointer was allocated at creation time so we know it is valid. We know we
        // have unique ownership and therefore it's safe to make a mutable reference because
        // `UniqueArc` owns the only strong reference to itself.
        // We also need to be careful to only create a mutable reference to the `data` field,
        // as a mutable reference to the entire `ArcInner` would assert uniqueness over the
        // ref count fields too, invalidating any attempt by `Weak`s to access the ref count.
        let r = unsafe { &mut (*NonNull_as_ptr__VeriFast_wrapper(self.ptr)).data };
        //@ close_full_borrow_content_unsized::<T>(t, r);
        /*@
        {
            pred Ctx() =
                type_interp::<T>() &*&
                (*self).ptr |-> nnp &*&
                (*self).alloc |-> ua.alloc &*&
                struct_UniqueArc_padding(self) &*&
                [_]std::ptr::NonNull_own(default_tid, nnp) &*&
                [_]exists(ptr) &*& nnp.as_ptr() == ptr &*&
                std::alloc::Allocator(t, ua.alloc, aid) &*&
                [_]ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr) &*&
                (ot == t || (is_Send(typeid(T)) == true && is_Sync(typeid(T)) == true)) &*&
                [1/2]ghost_cell(img, 1);
            close Ctx();
            produce_lem_ptr_chunk full_borrow_convert_strong(
                Ctx,
                <T>.full_borrow_content(t, r),
                klong,
                UniqueArc_full_borrow_content::<T, A>(t, self)
            )() {
                open Ctx();
                open_full_borrow_content_unsized::<T>(t, r);
                assert *r |-> ?v1;
                if ot != t { Send_send_unsized::<T>(t, ot, v1); } else {}
                leak type_interp::<T>();
                close_full_borrow_content_unsized::<T>(ot, &(*ptr).data);
                close UniqueArc_own::<T, A>(t, ua);
                close UniqueArc_full_borrow_content::<T, A>(t, self)();
            } {
                close_full_borrow_strong(klong, UniqueArc_full_borrow_content::<T, A>(t, self), <T>.full_borrow_content(t, r));
            }
        }
        @*/
        //@ full_borrow_mono(klong, 'a, <T>.full_borrow_content(t, r));
        r
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
// #[unstable(feature = "deref_pure_trait", issue = "87121")]
unsafe impl<T: ?Sized, A: Allocator> DerefPure for UniqueArc<T, A> {}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
unsafe impl<#[may_dangle] T: ?Sized, A: Allocator> Drop for UniqueArc<T, A> {
    fn drop(&mut self)
    //@ req thread_token(?t) &*& UniqueArc_full_borrow_content::<T, A>(t, self)();
    //@ ens thread_token(t) &*& (*self).ptr |-> ?p &*& std::ptr::NonNull_own(t, p) &*& (*self).alloc |-> ?a &*& <A>.own(t, a) &*& struct_UniqueArc_padding(self);
    //@ on_unwind_ens thread_token(t);
    {
        //@ open UniqueArc_full_borrow_content::<T, A>(t, self)();
        //@ open UniqueArc_own::<T, A>(t, ?ua);
        //@ assert [_]exists::<*ArcInner<T>>(?ptr) &*& std::alloc::Allocator(t, ua.alloc, ?aid);
        //@ assert [_]ArcInner_meta::<T>(?ig, ?sg, ?wg, ?lg, ?img, aid, ?lay, ?ot, ptr);
        //@ open ArcInner_meta::<T>(ig, sg, wg, lg, img, aid, lay, ot, ptr);
        //@ points_to_limits(&(*self).alloc);
        //@ let alloc_ref = precreate_ref(&(*self).alloc);
        //@ let k_alloc = begin_lifetime();
        {
            //@ let_lft 'b = k_alloc;
            //@ std::alloc::init_ref_Allocator_at_lifetime::<'b, A>(alloc_ref);
            // See `Arc::drop_slow` which drops an `Arc` with a strong count of 0.
            // SAFETY: This pointer was allocated at creation time so we know it is valid.
            let _weak = Weak { ptr: self.ptr, alloc: &self.alloc };

            // ignore-tidy-undocumented-unsafe
            //@ open_full_borrow_content_unsized::<T>(ot, &(*ptr).data);
            //@ assert (*ptr).data |-> ?val;
            //@ if ot != t { produce_type_interp::<T>(); Send_send_unsized::<T>(ot, t, val); leak type_interp::<T>(); } else {}
            unsafe { ptr::drop_in_place(&mut (*NonNull_as_ptr__VeriFast_wrapper(self.ptr)).data) };
            //@ close exists(true);
            //@ close Weak_own::<T, &'b A>(t, _weak);
            drop/*@::<Weak<T, &'b A>>@*/(_weak);
        }
        //@ end_lifetime(k_alloc);
        //@ std::alloc::end_ref_Allocator_at_lifetime::<A>();
        //@ assert (*self).alloc |-> ?a1;
        //@ std::alloc::Allocator_to_own(a1);
        //@ close_NonNull_own_unsized(t, ua.ptr);
    }
}

#[stable(feature = "allocator_api", since = "1.100.0")]
unsafe impl<T: ?Sized + Allocator, A: Allocator> Allocator for Arc<T, A> {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        (**self).allocate(layout)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        (**self).allocate_zeroed(layout)
    }

    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: the safety contract must be upheld by the caller
        unsafe { (**self).deallocate(ptr, layout) }
    }

    #[inline]
    unsafe fn grow(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the safety contract must be upheld by the caller
        unsafe { (**self).grow(ptr, old_layout, new_layout) }
    }

    #[inline]
    unsafe fn grow_zeroed(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the safety contract must be upheld by the caller
        unsafe { (**self).grow_zeroed(ptr, old_layout, new_layout) }
    }

    #[inline]
    unsafe fn shrink(
        &self,
        ptr: NonNull<u8>,
        old_layout: Layout,
        new_layout: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the safety contract must be upheld by the caller
        unsafe { (**self).shrink(ptr, old_layout, new_layout) }
    }
}

/// This trait impl is unstable and only usable on nightly with `feature(allocator_ext)`.
#[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
#[unstable_feature_bound(allocator_ext)]
impl<T: ?Sized + Allocator, A: Allocator> AllocatorNightly for Arc<T, A> {}

#[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
unsafe impl<T: Allocator + ?Sized, A: AllocatorClone> AllocatorClone for Arc<T, A> {}

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    #![allow(missing_docs)]

    use core::any::Any;
    use core::kani;

    use super::Arc;

    /// Shows that the assumed precondition does not rule out every execution.
    fn cover_reached() {
        kani::cover(true, "non-vacuity witness: reached with the precondition assumed");
    }

    #[kani::proof_for_contract(Arc::<dyn core::any::Any + core::marker::Send + core::marker::Sync + 'static, A>::downcast_unchecked::<i32>)]
    pub fn check_downcast_unchecked_i32() {
        let value: i32 = kani::any();
        let shared: bool = kani::any();
        let erased: Arc<dyn Any + Send + Sync> =
            if kani::any() { Arc::new(value) } else { Arc::new(0u16) };
        let extra = if shared { Some(Arc::clone(&erased)) } else { None };
        let expected_strong = if shared { 2 } else { 1 };
        let arc = unsafe { erased.downcast_unchecked::<i32>() };
        assert!(*arc == value);
        assert!(Arc::strong_count(&arc) == expected_strong);
        drop(extra);
        cover_reached();
    }

    #[kani::proof_for_contract(Arc::<dyn core::any::Any + core::marker::Send + core::marker::Sync + 'static, A>::downcast_unchecked::<bool>)]
    pub fn check_downcast_unchecked_bool() {
        let value: bool = kani::any();
        let erased: Arc<dyn Any + Send + Sync> =
            if kani::any() { Arc::new(value) } else { Arc::new(0u16) };
        let arc = unsafe { erased.downcast_unchecked::<bool>() };
        assert!(*arc == value);
        cover_reached();
    }

    #[kani::proof_for_contract(Arc::<dyn core::any::Any + core::marker::Send + core::marker::Sync + 'static, A>::downcast_unchecked::<()>)]
    pub fn check_downcast_unchecked_zst() {
        let erased: Arc<dyn Any + Send + Sync> =
            if kani::any() { Arc::new(()) } else { Arc::new(0u16) };
        let arc = unsafe { erased.downcast_unchecked::<()>() };
        assert!(*arc == ());
        cover_reached();
    }

    #[kani::proof]
    pub fn check_downcast() {
        let is_match: bool = kani::any();
        let shared: bool = kani::any();
        if is_match {
            let value: i32 = kani::any();
            let erased: Arc<dyn Any + Send + Sync> = Arc::new(value);
            let extra = if shared { Some(Arc::clone(&erased)) } else { None };
            let expected_strong = if shared { 2 } else { 1 };
            match erased.downcast::<i32>() {
                Ok(arc) => {
                    assert!(*arc == value);
                    assert!(Arc::strong_count(&arc) == expected_strong);
                    kani::cover(true, "downcast Ok branch reached");
                }
                Err(_) => unreachable!("matching concrete type must downcast to Ok"),
            }
            drop(extra);
        } else {
            let other: u16 = kani::any();
            let erased: Arc<dyn Any + Send + Sync> = Arc::new(other);
            let extra = if shared { Some(Arc::clone(&erased)) } else { None };
            let expected_strong = if shared { 2 } else { 1 };
            match erased.downcast::<i32>() {
                Ok(_) => unreachable!("mismatched concrete type must downcast to Err"),
                Err(orig) => {
                    assert!((*orig).is::<u16>());
                    assert!(Arc::strong_count(&orig) == expected_strong);
                    kani::cover(true, "downcast Err branch reached");
                }
            }
            drop(extra);
        }
    }
}
