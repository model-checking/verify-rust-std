use core::any::Any;
use core::cell::CloneFromCell;
#[cfg(not(no_global_oom_handling))]
use core::clone::TrivialClone;
use core::clone::{CloneToUninit, Share, UseCloned};
use core::cmp::Ordering;
use core::hash::{Hash, Hasher};
#[cfg(not(no_global_oom_handling))]
use core::iter;
#[cfg(kani)]
use core::kani;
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

/*@
inductive arc_phase = UninitOwned | PrePublish | ActiveShared | WeakLocked(bool)
                    | TransientZero | PayloadExtracted | Reclaimed | ImmortalStatic | WeakSentinel;

// s and w count recorded non-root references, including abandoned increments.
// In PayloadExtracted, w includes the implicit weak slot until its cleanup runs.
// A dangling Weak and a reclaimed allocation have no readable header.
fix observed_counts(phase: arc_phase, s: usize, w: usize) -> option<pair<usize, usize>> {
    match phase {
        UninitOwned => some(pair(1, 1)),
        PrePublish => some(pair(0, w + 1)),
        ActiveShared => some(pair(s, w + 1)),
        WeakLocked(root) => some(pair(s + (if root { 1 } else { 0 }), usize::MAX)),
        TransientZero => some(pair(0, w + 1)),
        PayloadExtracted => some(pair(0, w)),
        Reclaimed => none,
        ImmortalStatic => some(pair(s + 1, w + 1)),
        WeakSentinel => none
    }
}

fix prepublish_flag(phase: arc_phase) -> usize { if phase == PrePublish { 0 } else { 1 } }

pred phase_cell(id: i32, phase: arc_phase, lease_id: i32, fraction: real) =
    [_]ghost_cell(id, pair(lease_id, ?phase_id)) &*& (if phase == PrePublish { [1/2]ghost_cell(phase_id, prepublish_flag(phase)) } else { ghost_cell(phase_id, prepublish_flag(phase)) }) &*&
    (phase != WeakLocked(true) && phase != WeakLocked(false) || 0 < fraction);

pred lock_deposit(phase: arc_phase, lease: i32, q: real, resource: pred(i32; usize), id: i32, gen: usize) =
    if phase == WeakLocked(true) || phase == WeakLocked(false) {
        exists::<real>(?f) &*& 0 < f &*& 0 < q &*& [1/2]ghost_cell(lease, pair(f, q)) &*&
        [q]ticket(resource, id, f) &*& [q*f]resource(id, gen)
    } else { ghost_cell(lease, pair::<real, real>(0, 0)) };

// Patch 02 names each nongeneric item by its rustc definition path. The
// generated allocation predicate exposes that nominal type through inference.
fix nominal_item<F>(symbol: pred(*F)) -> *_ { typeid(F) }
fix increment_type() -> *_ { nominal_item(alloc_block_$fn_item$6172633a3a5765616b3a3a3c542c20413e3a3a757067726164653a3a636865636b65645f696e6372656d656e74) }
pred checked_item_id(id: *_) =
    id == increment_type();
type_pred_def <usize>.arc_checked_item = checked_item_id;

lem register_increment<F>(f: F, t: thread_id_t)
    req typeid(F) == increment_type() &*& std::mem::size_of::<F>() == 0;
    ens [_]std::sync::atomic::named_increment::<F>() &*& std::sync::atomic::update_callback(t, f);
{
    close checked_item_id(typeid(F));
    leak checked_item_id(typeid(F));
    close std::sync::atomic::named_increment::<F>();
    leak std::sync::atomic::named_increment::<F>();
    close exists::<bool>(true);
    close std::sync::atomic::update_callback(t, f);
}

pred_ctor permanent_strong(id: i32, generation: usize, f: real)(;) =
    0 < f &*& [1/2]ticket(std::sync::atomic::handle_cell, id, f) &*& [f/2]std::sync::atomic::handle_cell(id, generation);

pred root_ticket(id: i32, gen: usize) = exists::<real>(?f) &*& permanent_strong(id, gen, f)();

lem static_handle_has_peer(id: i32, generation: usize, base: real, user: real)
    req counting(std::sync::atomic::handle_cell, id, ?s, generation) &*& s >= 1 &*&
        permanent_strong(id, generation, base)() &*& ticket(std::sync::atomic::handle_cell, id, user) &*&
        [user]std::sync::atomic::handle_cell(id, generation);
    ens counting(std::sync::atomic::handle_cell, id, s, generation) &*& s >= 2 &*&
        permanent_strong(id, generation, base)() &*& ticket(std::sync::atomic::handle_cell, id, user) &*&
        [user]std::sync::atomic::handle_cell(id, generation);
{
    if s == 1 {
        destroy_ticket(std::sync::atomic::handle_cell, id);
        stop_counting(std::sync::atomic::handle_cell, id);
        open std::sync::atomic::handle_cell(id, generation);
        open permanent_strong(id, generation, base)();
        open [base/2]std::sync::atomic::handle_cell(id, generation);
        merge_fractions ghost_cell::<usize>(id, _);
        ghost_cell_fraction_info::<usize>(id);
    }
}

// The live shared field supplies the atomic tag. No permission to read or
// modify the counter word is obtained by creating this reference.
lem begin_atomic_projection(k: lifetime_t, t: thread_id_t, x: *std::sync::atomic::AtomicUsize) -> *std::sync::atomic::AtomicUsize
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& [_](<std::sync::atomic::AtomicUsize>.share)(k, t, x);
    ens [q/2]lifetime_token(k) &*& ref_precreated_token(x, result) &*& ref_origin(result) == ref_origin(x) &*&
        [_](<std::sync::atomic::AtomicUsize>.share)(k, t, result) &*& [_]frac_borrow(k, ref_initialized_(result)) &*&
        [?f]ref_initialized(result) &*& close_frac_borrow_token(f, ref_initialized_(result), q/2, k);
{
    let tag = precreate_ref(x);
    produce_type_interp::<std::sync::atomic::AtomicUsize>();
    init_ref_share::<std::sync::atomic::AtomicUsize>(k, t, tag);
    let f = open_frac_borrow(k, ref_initialized_(tag), q/2);
    open [f]ref_initialized_::<std::sync::atomic::AtomicUsize>(tag)();
    leak type_interp::<std::sync::atomic::AtomicUsize>();
    return tag;
}

lem end_atomic_projection(p: *std::sync::atomic::AtomicUsize)
    nonghost_callers_only
    req [?f]ref_initialized(p) &*& close_frac_borrow_token(f, ref_initialized_(p), ?q, ?k);
    ens [q]lifetime_token(k);
{
    close [f]ref_initialized_::<std::sync::atomic::AtomicUsize>(p)();
    close_frac_borrow(f, ref_initialized_(p));
}

lem borrow_atomic_tag(k: lifetime_t, p: *std::sync::atomic::AtomicUsize, q: real) -> real
    nonghost_callers_only
    req [q]lifetime_token(k) &*& [_]frac_borrow(k, ref_initialized_(p));
    ens [result]ref_initialized(p) &*& close_frac_borrow_token(result, ref_initialized_(p), q, k);
{
    let f = open_frac_borrow(k, ref_initialized_(p), q);
    open [f]ref_initialized_::<std::sync::atomic::AtomicUsize>(p)();
    return f;
}


inductive payload_borrow = PayloadBorrow(data: pointer, content: pred(), converter: pred(), vacant: pred(), padding: pred(), slot: i32, ready: pred());
inductive storage_state = Occupied | AwaitingBytes(real) | Vacant;
pred payload_storage_slot(dk: lifetime_t, loan: payload_borrow, phase: arc_phase, wid: i32, gen: i32) =
    [1/2]ghost_cell::<storage_state>(loan.slot, ?slot) &*& match slot {
        Occupied => phase != PayloadExtracted,
        AwaitingBytes(f) => phase == PayloadExtracted &*& 0 < f &*&
            [1/2]ticket(std::sync::atomic::handle_cell, wid, f) &*& [f/2]std::sync::atomic::handle_cell(wid, gen as usize),
        Vacant => phase == PayloadExtracted &*& [_]lifetime_dead_token(dk) &*& (loan.vacant)() &*& (loan.padding)()
    };
fix allocation_descriptor(p: pointer) -> pair<std::alloc::alloc_id_t, std::alloc::Layout> {
    std::alloc::arc_block_descriptor(strip_pointer_metadata(p) as *u8)
}
fix matching_allocator(p: pointer, aid: std::alloc::alloc_id_t) -> bool {
    p.address == usize::MAX || p.address == std::verifast::arc_static_constant().address || aid == fst(allocation_descriptor(p))
}
lem_type pack_header_bytes(p: pointer, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, vacant: pred(), padding: pred()) = lem();
    req std::sync::atomic::word(sp, 0, _) &*& std::sync::atomic::word(wp, 0, nil) &*& vacant() &*& padding();
    ens array_(strip_pointer_metadata(p) as *u8, snd(allocation_descriptor(p)).size(), _);
pred_ctor heap_storage(p: pointer, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, loan: payload_borrow)() =
    std::alloc::alloc_block_in(fst(allocation_descriptor(p)), strip_pointer_metadata(p) as *u8, snd(allocation_descriptor(p))) &*&
    is_pack_header_bytes(_, p, sp, wp, loan.vacant, loan.padding);
inductive arc_backing = StaticBacking | HeapBacking(lifetime_t, payload_borrow, pred(), pred());

pred_ctor payload_converter<T>(t: thread_id_t, data: pointer, protected: pred())() =
    [_]std::cell_box::<T>(t, data as *T, protected, _);

// The pointer argument selects the payload type before the function is stored
// in the registration shared by every handle in this generation.
fix select_payload_converter<T>(key: *T, t: thread_id_t, data: pointer, content: pred()) -> pred() {
    payload_converter::<T>(t, data, content)
}

fix select_payload_share<T>(key: *T, k: lifetime_t, t: thread_id_t, data: pointer) -> pred() {
    payload_share::<T>(k, t, data as *T)
}

inductive arc_fields_origin = ArcFieldsOrigin(registered_type: *_, origin: thread_id_t, base: pointer,
    strong: pointer, weak: pointer, data_origin: pointer, data: pointer,
    converter: fix(thread_id_t, pointer, pred(), pred()), sharing: fix(lifetime_t, thread_id_t, pointer, pred()), vacant: pred(), padding: pred());

fix raw_header_padding<T>(p: *ArcInner<T>) -> pred(;) {
    std::arc_gap_bytes(p as pointer, &(*p).data as pointer, std::mem::size_of_val(&(*p).data), std::mem::size_of_val(p))
}

fix registration_at<T>(t: thread_id_t, p: *ArcInner<T>) -> arc_fields_origin {
    ArcFieldsOrigin(typeid(T), t, p as pointer, ref_origin(&(*p).strong) as pointer, ref_origin(&(*p).weak) as pointer,
        ref_origin(&(*p).data) as pointer, &(*p).data as pointer, (select_payload_converter)(0 as *T), (select_payload_share)(0 as *T), std::cell_bytes::<T>(&(*p).data), raw_header_padding::<T>(p))
}

fix registered_payload(b: arc_backing, t: thread_id_t, data: pointer, convert: fix(thread_id_t, pointer, pred(), pred()),
                       sharing: fix(lifetime_t, thread_id_t, pointer, pred()), vacant: pred(), padding: pred()) -> bool {
    match b {
        HeapBacking(dk, loan, shared, storage) => loan.data == data && loan.converter == convert(t, data, loan.content) && shared == sharing(dk, t, data) && loan.vacant == vacant && loan.padding == padding,
        StaticBacking => true
    }
}

// The first three projected origins identify the registered fields. Keep
// the actual data pointer as well: the converter returns bytes at that pointer.
pred header_registration(gen: i32; fields: arc_fields_origin) =
    [_]ghost_cell::<pair<i32, i32>>(gen, pair(?id, ?epoch)) &*& [_]ghost_cell(id, fields);

pred registered_fields(gen: i32, t: thread_id_t, base: pointer, sp: *std::sync::atomic::AtomicUsize,
        wp: *std::sync::atomic::AtomicUsize, b: arc_backing) =
    [_]header_registration(gen, ArcFieldsOrigin(?registered_type, t, base, ref_origin(sp) as pointer, ref_origin(wp) as pointer,
        ?data_origin, ?data, ?convert, ?sharing, ?vacant, ?padding)) &*& registered_payload(b, t, data, convert, sharing, vacant, padding) == true;

fix registered_block(p: pointer, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, b: arc_backing) -> bool {
    match b {
        StaticBacking => true,
        HeapBacking(dk, loan, shared, storage) => storage == heap_storage(p, sp, wp, loan)
    }
}

fix counted_lifetime(b: arc_backing) -> option<lifetime_t> {
    match b {
        HeapBacking(dk, end, shared, storage) => some(dk),
        StaticBacking => none
    }
}

fix count_resource(b: arc_backing, strong: bool) -> pred(i32; usize) {
    std::sync::atomic::counted_resource(if strong { counted_lifetime(b) } else { none })
}

pred initial_payload_lifetime(b: arc_backing) = match b {
    HeapBacking(dk, end, shared, storage) => lifetime_token(dk),
    StaticBacking => true
};

pred published_payload(b: arc_backing) = match b {
    HeapBacking(dk, end, shared, storage) => [_]shared(),
    StaticBacking => true
};

// The heap allocation and its padding survive the payload. During shared
// use, the invariant also retains the typed payload or its borrow-end token.
pred backing_resources(b: arc_backing, phase: arc_phase, wid: i32, gen: i32) =
    match b {
        StaticBacking => true,
        HeapBacking(dk, loan, shared, storage) => storage() &*& payload_storage_slot(dk, loan, phase, wid, gen) &*&
            if phase == ActiveShared || phase == WeakLocked(false) || phase == TransientZero {
                [_](loan.ready)() &*& borrow_end_token(dk, loan.content) &*& borrow_end_token(dk, loan.padding) &*& (loan.converter)() &*& [1/2]ghost_cell(loan.slot, Occupied)
            } else { true }
    };

// The permanent strong ticket and heap allocations use the same two counter words.
// Ordinary handles account for at most MAX_REFCOUNT + 1 units in each word.
pred static_word(gen: i32, sp: *std::sync::atomic::AtomicUsize, s: usize) =
    [_]ghost_cell::<pair<i32, i32>>(gen, pair(?fields, ?epoch)) &*&
    counting(std::sync::atomic::epoch_floor, epoch, s - 1, ?first) &*&
    std::sync::atomic::word_at_era(some(gen), sp, s, ?messages, ?head, ?past) &*&
    first <= length(past) + 1 &*& (s != 1 || first == length(past) + 1) &*&
    std::sync::atomic::bounded_since(cons(std::sync::atomic::Publication(s, head), past), first, 2) == true;

pred counter_resources(b: arc_backing, gen: i32, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize,
                       s: usize, w: usize) =
    (if b == StaticBacking { static_word(gen, sp, s) } else { std::sync::atomic::word(sp, s, ?messages) &*& (s != 0 || messages == nil) }) &*& std::sync::atomic::abort_window(sp, ?pending_s) &*& 0 <= pending_s &*&
    s <= isize::MAX + 1 + pending_s &*&
    std::sync::atomic::abort_window(wp, ?pending_w) &*& 0 <= pending_w &*&
    if w == usize::MAX { std::sync::atomic::word(wp, w, nil) }
    else { w <= isize::MAX + 1 + pending_w &*& std::sync::atomic::word(wp, w, _) };

// The last strong operation detaches the count and the borrow-end token
// together. The remaining weak handles continue to protect the two words.
pred registered_strong(phase: arc_phase, b: arc_backing, id: i32, s: i32, generation: usize) =
    if phase == PayloadExtracted || phase == PrePublish { s == 0 &*& std::sync::atomic::handle_cell(id, generation) } else { counting(count_resource(b, true), id, s, generation) };

pred retired_backing(b: arc_backing) = match b {
    StaticBacking => false,
    HeapBacking(dk, loan, share, storage) => [_]lifetime_dead_token(dk) &*& [_]ghost_cell(loan.slot, Vacant)
};

pred_ctor ArcInv(p: pointer, strong: *std::sync::atomic::AtomicUsize, weak: *std::sync::atomic::AtomicUsize,
                    state: i32, strong_id: i32, weak_id: i32,
                    generation_id: i32, owner_tid: thread_id_t, root: bool, backing: arc_backing)() =
    [_]registered_fields(generation_id, owner_tid, p, strong, weak, backing) &*&
    phase_cell(state, ?phase, ?lease, ?frac) &*&
    registered_strong(phase, backing, strong_id, ?s, ?generation) &*&
    generation == generation_id as usize &*&
    counting(std::sync::atomic::handle_cell, weak_id, ?w, generation) &*& 0 <= s &*& 0 <= w &*&
    (if root {
        s >= 1 &*& exists::<real>(?base_fraction) &*& permanent_strong(strong_id, generation, base_fraction)()
    } else { true }) &*&
    lock_deposit(phase, lease, frac, count_resource(backing, true), strong_id, generation) &*&
    (phase != WeakLocked(true) && phase != WeakLocked(false) || w == 0 && s > 0) &*&
    root == (backing == StaticBacking) &*&
    (if phase == PayloadExtracted && w == 0 { retired_backing(backing) } else { backing_resources(backing, phase, weak_id, generation_id) }) &*&
    root == (phase == ImmortalStatic || phase == WeakLocked(true)) &*&
    phase != UninitOwned &*&
    (phase != PrePublish && phase != TransientZero || s == 0) &*&
    (phase != ActiveShared || s > 0) &*&
    match observed_counts(phase, if root { s - 1 } else { s }, w) {
        none => false,
        some(counts) =>
            0 <= fst(counts) &*& fst(counts) <= usize::MAX &*&
            0 <= snd(counts) &*& snd(counts) <= usize::MAX &*&
            (snd(counts) != usize::MAX || phase == WeakLocked(root)) &*&
            if snd(counts) == 0 { phase == PayloadExtracted && s == 0 && w == 0 }
            else { counter_resources(backing, generation_id, strong, weak, fst(counts), snd(counts)) }
    };

// Registered field addresses and the generation survive a covariance upcast.
// Each live handle has one count ticket. Sharing the handle lends that ticket
// for the borrow lifetime and leaves its thread binding with the owner.
inductive header_ticket = NoHeader | HeaderTicket(*std::sync::atomic::AtomicUsize, *std::sync::atomic::AtomicUsize,
    i32, i32, i32, i32, thread_id_t, bool, arc_backing, real);

fix heap_payload_site(h: header_ticket) -> option<pair<lifetime_t, payload_borrow>> {
    match h {
        NoHeader => none,
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => match b {
            StaticBacking => none,
            HeapBacking(k, loan, shared, storage) => some(pair(k, loan))
        }
    }
}

pred_ctor arc_tail<T>()(p: *ArcInner<T>, tail: *_, data: pointer) =
    tail == typeid(T) &*& data == &(*p).data as pointer;
pred_ctor header_padding<T>(p: *ArcInner<T>)(;) = struct_ArcInner_padding::<T>(p);
type_pred_def for<T> <ArcInner<T>>.arc_tail = arc_tail::<T>;
type_pred_def for<T> <ArcInner<T>>.arc_padding = header_padding::<T>;

fix payload_lifetime(site: option<pair<lifetime_t, payload_borrow>>) -> lifetime_t {
    match site { none => 'static, some(kp) => fst(kp) }
}

fix payload_field<T>(base: pointer) -> *T { &(*(base as *ArcInner<T>)).data }

pred_ctor sync_tail<T, A>()(tail: *_) = tail == typeid(T);
type_pred_def for<T, A> <Arc<T, A>>.arc_sync_tail = sync_tail::<T, A>;
type_pred_def for<T, A> <Weak<T, A>>.arc_sync_tail = sync_tail::<T, A>;
type_pred_def for<T, A> <UniqueArc<T, A>>.arc_sync_tail = sync_tail::<T, A>;

fix published_fields(site: option<pair<lifetime_t, payload_borrow>>) -> pred() {
    match site { none => True, some(kp) => snd(kp).ready }
}

pred heap_payload_view<T>(t: thread_id_t, base: pointer, site: option<pair<lifetime_t, payload_borrow>>) =
    if base.address == usize::MAX { site == none } else {
        (match site { none => true, some(kp) =>
            snd(kp).data == payload_field::<T>(base) as pointer &*& snd(kp).vacant == std::cell_bytes::<T>(payload_field::<T>(base)) &*&
            [_]std::alloc::arc_layout::<ArcInner<T>>(base as *ArcInner<T>, snd(allocation_descriptor(base))) &*&
            [_]std::cell_box::<T>(t, payload_field::<T>(base), snd(kp).content, snd(kp).vacant) &*&
            snd(kp).padding == raw_header_padding::<T>(base as *ArcInner<T>) }) &*&
        pointer_within_limits(payload_field::<T>(base)) == true &*&
        [_]std::conditional_share::<T>(published_fields(site), payload_lifetime(site), t, payload_field::<T>(base)) &*&
        [_]frac_borrow(payload_lifetime(site), header_padding::<T>(base as *ArcInner<T>))
    };

lem empty_heap_payload_view<T: ?Sized>(t: thread_id_t, base: pointer)
    req base.address == usize::MAX;
    ens [_]heap_payload_view::<T>(t, base, none);
{
    close heap_payload_view::<T>(t, base, none);
    leak heap_payload_view::<T>(t, base, none);
}

pred_ctor padding_initialized<T>(p: *ArcInner<T>)(;) = ref_padding_initialized(p);
pred_ctor padding_reborrow<T>(p: *ArcInner<T>, x: *ArcInner<T>, f: real)() =
    [f]header_padding::<T>(x)() &*& ref_padding_end_token(p, x, f);

// The bytes between the fields are borrowed from the allocation for k. End
// the padding retag when this borrow ends, before returning those bytes.
lem share_header_padding<T>(k: lifetime_t, p: *ArcInner<T>, x: *ArcInner<T>)
    req atomic_mask(Nlft) &*& ref_padding_init_perm(p, x) &*& [_]frac_borrow(k, header_padding::<T>(x)) &*& [?q]lifetime_token(k);
    ens atomic_mask(Nlft) &*& [_]frac_borrow(k, header_padding::<T>(p)) &*& [_]frac_borrow(k, padding_initialized::<T>(p)) &*& [q]lifetime_token(k);
{
    let old = header_padding::<T>(x);
    let tagged = header_padding::<T>(p);
    let initialized = padding_initialized::<T>(p);
    open_frac_borrow_strong__m(k, old, q);
    open [?f]header_padding::<T>(x)();
    init_ref_padding_ArcInner(p, 1/2);
    close [f/2]header_padding::<T>(x)();
    close [f/2]header_padding::<T>(p)();
    close padding_initialized::<T>(p)();
    close padding_reborrow::<T>(p, x, f/2)();
    let contents = sep_(scaledp(f/2, tagged), initialized);
    close scaledp(f/2, tagged)();
    close sep_(scaledp(f/2, tagged), initialized)();
    produce_lem_ptr_chunk restore_frac_borrow(padding_reborrow::<T>(p, x, f/2), contents, f, old)() {
        open padding_reborrow::<T>(p, x, f/2)();
        open sep_(scaledp(f/2, tagged), initialized)();
        open scaledp(f/2, tagged)();
        open [f/2]header_padding::<T>(x)();
        open [f/2]header_padding::<T>(p)();
        open padding_initialized::<T>(p)();
        end_ref_padding_ArcInner(p);
        close [f]header_padding::<T>(x)();
    } {
        close_frac_borrow_strong__m();
    }
    full_borrow_into_frac_m(k, contents);
    frac_borrow_split(k, scaledp(f/2, tagged), initialized);
    frac_borrow_implies_scaled(k, f/2, tagged);
}

pred<T> <ArcInner<T>>.share(k, t, p) =
    [_]frac_borrow(k, header_padding::<T>(p)) &*&
    pointer_within_limits(&(*p).data) == true &*& [_](<T>.share)(k, t, &(*p).data) &*&
    pointer_within_limits(&(*p).strong) == true &*& [_](<std::sync::atomic::AtomicUsize>.share)(k, t, &(*p).strong) &*&
    pointer_within_limits(&(*p).weak) == true &*& [_](<std::sync::atomic::AtomicUsize>.share)(k, t, &(*p).weak);

lem borrow_initialized_header<T>(k: lifetime_t, tag: *ArcInner<T>)
    req [_]frac_borrow(k, ref_initialized_(&(*tag).strong)) &*& [_]frac_borrow(k, ref_initialized_(&(*tag).weak)) &*&
        [_]frac_borrow(k, ref_initialized_(&(*tag).data)) &*& [_]frac_borrow(k, padding_initialized::<T>(tag));
    ens [_]frac_borrow(k, ref_initialized_(tag));
{
    let a = ref_initialized_(&(*tag).strong);
    let b = ref_initialized_(&(*tag).weak);
    let c = ref_initialized_(&(*tag).data);
    let d = padding_initialized::<T>(tag);
    frac_borrow_sep(k, c, d);
    frac_borrow_sep(k, b, sep_(c, d));
    frac_borrow_sep(k, a, sep_(b, sep_(c, d)));
    let fields = sep_(a, sep_(b, sep_(c, d)));
    produce_lem_ptr_chunk implies_frac(fields, ref_initialized_(tag))() {
        open [?f]sep_(a, sep_(b, sep_(c, d)))();
        open [f]sep_(b, sep_(c, d))();
        open [f]sep_(c, d)();
        open [f]ref_initialized_::<std::sync::atomic::AtomicUsize>(&(*tag).strong)();
        open [f]ref_initialized_::<std::sync::atomic::AtomicUsize>(&(*tag).weak)();
        open [f]ref_initialized_::<T>(&(*tag).data)();
        open [f]padding_initialized::<T>(tag)();
        close_ref_initialized_ArcInner(tag);
        close [f]ref_initialized_::<ArcInner<T>>(tag)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(tag), fields)() {
            open [?f]ref_initialized_::<ArcInner<T>>(tag)();
            open_ref_initialized_ArcInner(tag);
            close [f]ref_initialized_::<std::sync::atomic::AtomicUsize>(&(*tag).strong)();
            close [f]ref_initialized_::<std::sync::atomic::AtomicUsize>(&(*tag).weak)();
            close [f]ref_initialized_::<T>(&(*tag).data)();
            close [f]padding_initialized::<T>(tag)();
            close [f]sep_(c, d)();
            close [f]sep_(b, sep_(c, d))();
            close [f]sep_(a, sep_(b, sep_(c, d)))();
        } {
            frac_borrow_implies(k, fields, ref_initialized_(tag));
        }
    }
}

lem init_ref_ArcInner<T>(tag: *ArcInner<T>)
    req type_interp::<T>() &*& atomic_mask(Nlft) &*& ref_init_perm(tag, ?p) &*&
        [_](<ArcInner<T>>.share)(?k, ?t, p) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_](<ArcInner<T>>.share)(k, t, tag) &*& [_]frac_borrow(k, ref_initialized_(tag));
{
    open [_](<ArcInner<T>>.share)(k, t, p);
    std::sync::atomic::usize_type_interp();
    open_ref_init_perm_ArcInner(tag);
    assert ref_origin(&(*tag).data) == ref_origin(&(*p).data);
    assert pointer_within_limits(ref_origin(&(*p).data)) == true;
    assert pointer_within_limits(ref_origin(&(*p).strong)) == true;
    assert pointer_within_limits(ref_origin(&(*p).weak)) == true;
    share_header_padding(k, tag, p);
    init_ref_share_m::<T>(k, t, &(*tag).data);
    init_ref_share_m::<std::sync::atomic::AtomicUsize>(k, t, &(*tag).strong);
    init_ref_share_m::<std::sync::atomic::AtomicUsize>(k, t, &(*tag).weak);
    borrow_initialized_header::<T>(k, tag);
    close (<ArcInner<T>>.share)(k, t, tag);
    leak (<ArcInner<T>>.share)(k, t, tag);
    leak type_interp::<std::sync::atomic::AtomicUsize>();
}

lem ArcInner_share_mono<T>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, p: *ArcInner<T>)
    req type_interp::<T>() &*& lifetime_inclusion(k1, k) == true &*& [_](<ArcInner<T>>.share)(k, t, p);
    ens type_interp::<T>() &*& [_](<ArcInner<T>>.share)(k1, t, p);
{
    open [_](<ArcInner<T>>.share)(k, t, p);
    std::sync::atomic::usize_type_interp();
    share_mono::<std::sync::atomic::AtomicUsize>(k, k1, t, &(*p).strong);
    share_mono::<std::sync::atomic::AtomicUsize>(k, k1, t, &(*p).weak);
    share_mono::<T>(k, k1, t, &(*p).data);
    frac_borrow_mono(k, k1, header_padding::<T>(p));
    leak type_interp::<std::sync::atomic::AtomicUsize>();
    close (<ArcInner<T>>.share)(k1, t, p);
    leak (<ArcInner<T>>.share)(k1, t, p);
}

lem ArcInner_sync<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Sync(typeid(T)) == true &*& [_](<ArcInner<T>>.share)(?k, ?t, ?p);
    ens type_interp::<T>() &*& [_](<ArcInner<T>>.share)(k, t1, p);
{
    open [_](<ArcInner<T>>.share)(k, t, p);
    std::sync::atomic::usize_type_interp();
    Sync::sync::<std::sync::atomic::AtomicUsize>(k, t, t1, &(*p).strong);
    Sync::sync::<std::sync::atomic::AtomicUsize>(k, t, t1, &(*p).weak);
    Sync::sync::<T>(k, t, t1, &(*p).data);
    leak type_interp::<std::sync::atomic::AtomicUsize>();
    close (<ArcInner<T>>.share)(k, t1, p);
    leak (<ArcInner<T>>.share)(k, t1, p);
}

lem upcast_heap_payload_view<T0, T1>(t: thread_id_t, base: pointer, site: option<pair<lifetime_t, payload_borrow>>)
    req type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*&
        [_]heap_payload_view::<T0>(t, base, site);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& [_]heap_payload_view::<T1>(t, base, site);
{
    open [_]heap_payload_view::<T0>(t, base, site);
    if base.address != usize::MAX {
        let p0 = base as *ArcInner<T0>;
        let p1 = base as *ArcInner<T1>;
        let a = &(*p0).data;
        let b = &(*p1).data;
        let k = payload_lifetime(site);
        close arc_tail::<T0>()(p0, typeid(T0), a as pointer);
        close arc_tail::<T1>()(p1, typeid(T1), b as pointer);
        std::arc_tail_layout::<ArcInner<T0>, ArcInner<T1>, T0, T1>(p0, a, b);
        std::conditional_share_upcast::<T0, T1>(published_fields(site), k, t, a);
        match site {
            none => {}
            some(kp) => {
                std::upcast_cell_box::<T0, T1>(t, a);
                close arc_tail::<T0>()(p0, typeid(T0), a as pointer);
                close arc_tail::<T1>()(p1, typeid(T1), b as pointer);
                std::arc_tail_allocation_layout::<ArcInner<T0>, ArcInner<T1>, T0, T1>(p0, a, b);
            }
        }
        let old = header_padding::<T0>(p0);
        let new = header_padding::<T1>(p1);
        produce_lem_ptr_chunk implies_frac(old, new)() {
            assert [?f]old();
            close arc_tail::<T0>()(p0, typeid(T0), a as pointer);
            close arc_tail::<T1>()(p1, typeid(T1), b as pointer);
            std::arc_tail_padding::<ArcInner<T0>, ArcInner<T1>, T0, T1>(p0, a, b, true, f);
        } {
            produce_lem_ptr_chunk implies_frac(new, old)() {
                assert [?f]new();
                close arc_tail::<T0>()(p0, typeid(T0), a as pointer);
                close arc_tail::<T1>()(p1, typeid(T1), b as pointer);
                std::arc_tail_padding::<ArcInner<T0>, ArcInner<T1>, T0, T1>(p0, a, b, false, f);
            } {
                frac_borrow_implies(k, old, new);
            }
        }
    }
    close heap_payload_view::<T1>(t, base, site);
    leak heap_payload_view::<T1>(t, base, site);
}

lem sync_heap_payload_view<T>(t1: thread_id_t, base: pointer, site: option<pair<lifetime_t, payload_borrow>>)
    req type_interp::<T>() &*& is_Sync(typeid(T)) == true &*& is_Send(typeid(T)) == true &*& [_]heap_payload_view::<T>(?t0, base, site);
    ens type_interp::<T>() &*& [_]heap_payload_view::<T>(t1, base, site);
{
    open [_]heap_payload_view::<T>(t0, base, site);
    if base.address != usize::MAX {
        let p = base as *ArcInner<T>;
        std::conditional_share_sync::<T>(published_fields(site), payload_lifetime(site), t0, t1, &(*p).data);
        match site {
            none => {}
            some(kp) => { std::send_cell_box::<T>(t0, t1, &(*p).data); }
        }
    }
    close heap_payload_view::<T>(t1, base, site);
    leak heap_payload_view::<T>(t1, base, site);
}

pred_ctor arc_weak_projection<T>()(p: *ArcInner<T>, weak: *std::sync::atomic::AtomicUsize) =
    weak == &(*p).weak;
type_pred_def for<T> <ArcInner<T>>.arc_weak_field = arc_weak_projection::<T>;

fix weak_header_word(p: pointer) -> *std::sync::atomic::AtomicUsize {
    ptr_add_strip_metadata(p, std::mem::size_of::<std::sync::atomic::AtomicUsize>()) as *std::sync::atomic::AtomicUsize
}

lem weak_field_layout<T: ?Sized>(p: *ArcInner<T>)
    req true;
    ens ref_origin(&(*p).weak) == ref_origin(weak_header_word(p as pointer));
{
    close arc_weak_projection::<T>()(p, &(*p).weak);
    std::arc_weak_field_offset::<ArcInner<T>>(p, &(*p).weak);
}

pred header_at(p: pointer, h: header_ticket) =
    match h {
        NoHeader => p.address == usize::MAX,
        HeaderTicket(sp, wp, state, strong, weak, generation, origin, root, backing, frac) =>
            registered_block(p, sp, wp, backing) == true &*& 0 < frac &*& p.address != usize::MAX &*& ref_origin(sp) == ref_origin(strip_pointer_metadata(p) as *std::sync::atomic::AtomicUsize) &*&
            ref_origin(wp) == ref_origin(weak_header_word(p)) &*&
            pointer_within_limits(sp) == true &*& pointer_within_limits(wp) == true &*&
            (root || p.address != std::verifast::arc_static_constant().address) &*&
            root == (backing == StaticBacking) &*&
            [_]ghost_cell::<pair<i32, i32>>(state, _) &*& [_]registered_fields(generation, origin, p, sp, wp, backing) &*&
            [_]atomic_space(MaskSingle(sp), ArcInv(p, sp, wp, state, strong, weak, generation, origin, root, backing))
    };
// This receipt belongs to a single allocation generation. A type-changing
// upcast can retain the count ticket without acquiring a new payload view.
pred concrete_header<T>(p: *ArcInner<T>, h: header_ticket) =
    match h {
        NoHeader => false,
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
            [_]header_registration(gen, registration_at::<T>(origin, p))
    };

lem concrete_fields<T: ?Sized>(p: *ArcInner<T>, h: header_ticket)
    req [_]header_at(p as pointer, h) &*& [_]concrete_header(p, h);
    ens h != NoHeader &*& count_site(h, true, &(*p).strong) == true &*& count_site(h, false, &(*p).weak) == true &*&
        match h {
            NoHeader => false,
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
                [_]header_registration(gen, registration_at::<T>(origin, p)) &*&
                registered_payload(b, origin, &(*p).data as pointer, (select_payload_converter)(0 as *T), (select_payload_share)(0 as *T), std::cell_bytes::<T>(&(*p).data), raw_header_padding::<T>(p)) == true
        };
{
    open [_]header_at(p as pointer, h);
    open [_]concrete_header::<T>(p, h);
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            open [_]registered_fields(gen, origin, p as pointer, sp, wp, b);
            merge_fractions header_registration(gen, _);
        }
    }
}

lem registered_counter_sites<T: ?Sized>(p: *ArcInner<T>, h: header_ticket)
    req [_]header_at(p as pointer, h);
    ens h == NoHeader || count_site(h, true, &(*p).strong) && count_site(h, false, &(*p).weak);
{
    weak_field_layout(p);
    open [_]header_at(p as pointer, h);
    match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {} }
}

pred_ctor held_count(h: header_ticket, strong_handle: bool)(;) =
    match h {
        NoHeader => true,
        HeaderTicket(sp, wp, state, strong, weak, generation, origin, root, backing, frac) =>
            ticket(count_resource(backing, strong_handle), if strong_handle { strong } else { weak }, frac) &*&
            [frac](count_resource(backing, strong_handle))(if strong_handle { strong } else { weak }, generation as usize)
    };
pred_ctor owner_binding(h: header_ticket, t: thread_id_t)() =
    if h == NoHeader { true } else { ghost_cell(?slot, t) };

pred static_creation(h: header_ticket, owner: thread_id_t) = match h {
    NoHeader => true,
    HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
        if root { std::sync::atomic::handle_interval(gen, owner, ref_origin(sp), _) } else { true }
};
pred query_for(call: option<i32>, h: header_ticket) = match h {
    NoHeader => call == none,
    HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
        [_]std::sync::atomic::query_word(call, gen, ref_origin(sp), root)
};

pred query_remainder(h: header_ticket, id: i32, t: thread_id_t) =
    [_]std::sync::atomic::query_descriptor(id, _, ?window) &*& match window {
        none => static_creation(h, t) &*& heap_header(h) == true,
        some(w) => match h {
            NoHeader => false,
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
                root &*& w.observer == t &*& gen == w.gen &*& w.site == ref_origin(sp) &*&
                ticket(std::sync::atomic::epoch_floor, w.epoch, w.share) &*&
                w.first <= w.birth &*& w.value >= 2
        }
    };

lem transfer_static_creation(h: header_ticket, from: thread_id_t, to: thread_id_t)
    req static_creation(h, from) &*& owner_binding(h, from)();
    ens static_creation(h, to) &*& owner_binding(h, to)();
{
    open static_creation(h, from);
    open owner_binding(h, from)();
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            assert ghost_cell::<thread_id_t>(?slot, from);
            if root {
                let site = ref_origin(sp);
                assert std::sync::atomic::handle_interval(gen, from, site, ?birth);
                std::sync::atomic::send_handle_interval(gen, from, to, site, birth, slot);
            } else { ghost_cell_mutate(slot, to); }
        }
    }
    close owner_binding(h, to)();
    close static_creation(h, to);
}

pred_ctor owned_arc_base<T, A>()(v: Arc<T, A>, base: pointer) = base == v.ptr.as_ptr() as pointer;
type_pred_def for<T, A> <Arc<T, A>>.arc_query_base = owned_arc_base::<T, A>;

pred registered_query_count(p: pointer, heap: bool, gen: i32, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, count: pred(;)) =
    exists::<header_ticket>(?h) &*& [_]header_at(p, h) &*& heap == heap_header(h) &*& count == held_count(h, true) &*& match h {
        NoHeader => false, HeaderTicket(s, w, state, sid, wid, g, origin, root, b, f) => g == gen && ref_origin(s) == sp && ref_origin(w) == wp
    };
type_pred_def <usize>.arc_query_count = registered_query_count;

pred owner_query(h: header_ticket, t: thread_id_t, id: i32, restore: pred()) = match h {
    NoHeader => false, HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
        std::sync::atomic::owner_read(t, id, gen, ref_origin(sp), ref_origin(wp), held_count(h, true), restore)
};

lem name_owner_query<T: ?Sized, A>(h: header_ticket, t: thread_id_t, k: lifetime_t, l: *Arc<T, A>) -> i32
    req thread_token(t) &*& h != NoHeader &*& *l |-> ?v &*& [_]header_at(v.ptr.as_ptr() as pointer, h) &*& held_count(h, true)() &*& close_full_borrow_token_strong_(k, Arc_full_borrow_content::<T, A>(t, l), ?q);
    ens *l |-> v &*& held_count(h, true)() &*& owner_query(h, t, result, std::sync::atomic::restore_owner(k, Arc_full_borrow_content::<T, A>(t, l), q)) &*&
        ghost_cell(result, none::<pair<i32, option<std::sync::atomic::read_window>>>) &*&
        match h { NoHeader => false, HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
            std::sync::atomic::query_thread(t, result, ref_origin(sp), ref_origin(wp)) };
{
    match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
        close exists::<header_ticket>(h);
        close registered_query_count(v.ptr.as_ptr() as pointer, !root, gen, ref_origin(sp), ref_origin(wp), held_count(h, true));
        close owned_arc_base::<T, A>()(v, v.ptr.as_ptr() as pointer);
        let id = std::sync::atomic::begin_owner_read::<Arc<T, A>>(t, gen, ref_origin(sp), ref_origin(wp), held_count(h, true), k, l);
        close owner_query(h, t, id, std::sync::atomic::restore_owner(k, Arc_full_borrow_content::<T, A>(t, l), q));
        return id;
    } }
}

lem start_owner_query(h: header_ticket, reader: thread_id_t, id: i32)
    req h != NoHeader &*& static_creation(h, reader) &*& ghost_cell(id, none::<pair<i32, option<std::sync::atomic::read_window>>>);
    ens [_]query_for(some(id), h) &*& query_remainder(h, id, reader) &*& std::sync::atomic::query_start(some(id));
{
    let slot = create_ghost_cell(none::<std::sync::atomic::read_sample>);
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            if root {
                open static_creation(h, reader);
                let site = ref_origin(sp);
                open std::sync::atomic::handle_interval(gen, reader, site, ?birth);
                assert [_]ghost_cell::<pair<i32, i32>>(gen, pair(?fields, ?epoch));
                assert ticket(std::sync::atomic::epoch_floor, epoch, ?weight);
                open [weight]std::sync::atomic::epoch_floor(epoch, ?first);
                ghost_cell_fraction_info::<usize>(epoch);
                close [weight]std::sync::atomic::epoch_floor(epoch, first);
                assert [_]std::sync::atomic::rmw_event(gen, ?writer, ref_origin(sp), birth, ?value);
                let w = std::sync::atomic::ReadWindow(gen, epoch, first, weight, writer, reader, ref_origin(sp), birth, value);
                close std::sync::atomic::window_pin(some(w));
                close exists::<option<std::sync::atomic::read_window>>(some(w));
            } else {
                close std::sync::atomic::window_pin(none);
                close exists::<option<std::sync::atomic::read_window>>(none);
            }
            open exists::<option<std::sync::atomic::read_window>>(?window);
            ghost_cell_mutate(id, some(pair(slot, window)));
            leak ghost_cell(id, _);
            close std::sync::atomic::query_descriptor(id, slot, window);
            leak std::sync::atomic::query_descriptor(id, slot, window);
            close std::sync::atomic::query_pin(some(id));
            close std::sync::atomic::query_start(some(id));
            close std::sync::atomic::query_word(some(id), gen, ref_origin(sp), root);
            leak std::sync::atomic::query_word(some(id), gen, ref_origin(sp), root);
            close query_for(some(id), h);
            leak query_for(some(id), h);
            close query_remainder(h, id, reader);
        }
    }
}

lem return_query_pin(h: header_ticket, id: i32, reader: thread_id_t)
    req query_remainder(h, id, reader) &*& std::sync::atomic::query_pin(some(id));
    ens static_creation(h, reader);
{
    open query_remainder(h, id, reader);
    open std::sync::atomic::query_pin(some(id));
    merge_fractions std::sync::atomic::query_descriptor(id, _, _);
    assert [_]std::sync::atomic::query_descriptor(id, _, ?window);
    open std::sync::atomic::window_pin(window);
    match window {
        none => {}
        some(w) => {
            match h {
                NoHeader => {}
                HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                    close std::sync::atomic::handle_interval(gen, w.observer, ref_origin(sp), w.birth);
                    close static_creation(h, reader);
                }
            }
        }
    }
}

fix strong_payload_live(h: header_ticket, k: lifetime_t) -> bool {
    match h {
        NoHeader => true,
        HeaderTicket(sp, wp, state, strong, weak, generation, origin, root, backing, frac) =>
            match backing {
                HeapBacking(dk, end, shared, storage) => lifetime_inclusion(k, dk),
                StaticBacking => true
            }
    }
}

pred_ctor strong_count_receipt(dk: lifetime_t, id: i32, generation: usize, frac: real)(;) =
    ticket(std::sync::atomic::lifetime_handle(dk), id, frac) &*& [frac]std::sync::atomic::handle_cell(id, generation);

lem strong_borrow_lifetime(h: header_ticket, k: lifetime_t)
    req [_]frac_borrow(k, held_count(h, true));
    ens strong_payload_live(h, k) == true;
{
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, strong, weak, generation, origin, root, backing, frac) => {
            match backing {
                HeapBacking(dk, end, shared, storage) => {
                    let receipt = strong_count_receipt(dk, strong, generation as usize, frac);
                    let token = lifetime_token_(frac, dk);
                    let count = held_count(h, true);
                    let parts = sep_(receipt, token);
                    produce_lem_ptr_chunk implies_frac(count, parts)() {
                        open [?f]held_count(h, true)();
                        open [f*frac]std::sync::atomic::lifetime_handle(dk)(strong, generation as usize);
                        close [f]strong_count_receipt(dk, strong, generation as usize, frac)();
                        close [f]lifetime_token_(frac, dk)();
                        close [f]sep_(receipt, token)();
                    } {
                        produce_lem_ptr_chunk implies_frac(parts, count)() {
                            open [?f]sep_(receipt, token)();
                            open [f]lifetime_token_(frac, dk)();
                            open [f]strong_count_receipt(dk, strong, generation as usize, frac)();
                            close [f*frac]std::sync::atomic::lifetime_handle(dk)(strong, generation as usize);
                            close [f]held_count(h, true)();
                        } {
                            frac_borrow_implies(k, count, parts);
                        }
                    }
                    frac_borrow_split(k, receipt, token);
                    frac_borrow_lft_incl(k, frac, dk);
                }
                StaticBacking => {}
            }
        }
    }
}

pred<T, A> <Weak<T, A>>.own(t, v) =
    <std::ptr::NonNull<ArcInner<T>>>.own(t, v.ptr) &*&
    std::alloc::Allocator(t, v.alloc, ?alloc_id) &*& matching_allocator(v.ptr.as_ptr() as pointer, alloc_id) == true &*& exists::<header_ticket>(?h) &*&
    [_]header_at(v.ptr.as_ptr() as pointer, h) &*& [_]heap_payload_view::<T>(t, v.ptr.as_ptr() as pointer, heap_payload_site(h)) &*& held_count(h, false)() &*& owner_binding(h, t)();

lem Weak_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        <Weak<T0, A0>>.own(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        <Weak<T1, A1>>.own(t, Weak::<T1, A1> { ptr: upcast(v.ptr), alloc: upcast(v.alloc) });
{
    open <Weak<T0, A0>>.own(t, v);
    open exists::<header_ticket>(?h);
    std::ptr::NonNull_upcast::<ArcInner<T0>, ArcInner<T1>>(v.ptr);
    std::alloc::Allocator_upcast::<A0, A1>(v.alloc);
    close exists::<header_ticket>(h);
    leak <std::ptr::NonNull<ArcInner<T0>>>.own(t, v.ptr);
    std::ptr::close_NonNull_own::<ArcInner<T1>>(t, upcast(v.ptr));
    upcast_heap_payload_view::<T0, T1>(t, v.ptr.as_ptr() as pointer, heap_payload_site(h));
    close <Weak<T1, A1>>.own(t, Weak::<T1, A1> { ptr: upcast(v.ptr), alloc: upcast(v.alloc) });
}

lem Weak_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(T)) == true &*& is_Sync(typeid(T)) == true &*&
        is_Send(typeid(A)) == true &*& is_Sync(typeid(A)) == true &*& <Weak<T, A>>.own(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& <Weak<T, A>>.own(t1, v);
{
    open <Weak<T, A>>.own(t0, v);
    open exists::<header_ticket>(?h);
    std::alloc::Allocator_send(t1, v.alloc);
    open owner_binding(h, t0)();
    if h != NoHeader {
        assert ghost_cell::<thread_id_t>(?slot, t0);
        ghost_cell_mutate(slot, t1);
    }
    sync_heap_payload_view::<T>(t1, v.ptr.as_ptr() as pointer, heap_payload_site(h));
    close owner_binding(h, t1)();
    close exists::<header_ticket>(h);
    leak <std::ptr::NonNull<ArcInner<T>>>.own(t0, v.ptr);
    std::ptr::close_NonNull_own(t1, v.ptr);
    close <Weak<T, A>>.own(t1, v);
}

pred_ctor weak_fields<T, A>(l: *Weak<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>)(;) =
    (*l).ptr |-> ptr &*& struct_Weak_padding::<T, A>(l);

fix heap_header(h: header_ticket) -> bool {
    match h {
        NoHeader => false,
        HeaderTicket(sp, wp, state, strong, weak, generation, origin, root, backing, frac) => !root
    }
}
pred_ctor arc_pointer<T, A>(l: *Arc<T, A>, p: std::ptr::NonNull<ArcInner<T>>)(;) = (*l).ptr |-> p;
pred observed_one_after_weak_cas<T>(t: thread_id_t, ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket, query: option<i32>) =
    [_]header_at(ptr.as_ptr() as pointer, h) &*&
    pointer_within_limits(&(*ptr.as_ptr()).data) == true &*&
    [_]std::sync::atomic::read_after_cas(t, ref_origin(&(*ptr.as_ptr()).weak), 1, usize::MAX,
        ref_origin(&(*ptr.as_ptr()).strong), query, 1);

lem raise_history_floor(history: list<std::sync::atomic::publication>, first: usize, floor: usize, minimum: usize)
    req std::sync::atomic::bounded_since(history, first, minimum) == true &*& first <= floor;
    ens std::sync::atomic::bounded_since(history, floor, minimum) == true;
{
    match history {
        nil => {}
        cons(head, rest) => {
            if floor <= length(rest) { raise_history_floor(rest, first, floor, minimum); }
        }
    }
}

lem visible_count_lower_bound(event: std::sync::atomic::publication, history: list<std::sync::atomic::publication>, floor: usize, minimum: usize)
    req std::sync::atomic::visible_since(event, history, floor) == true &*& std::sync::atomic::bounded_since(history, floor, minimum) == true;
    ens std::sync::atomic::publication_value_at(event) >= minimum;
{
    match history {
        nil => {}
        cons(head, rest) => { if event != head { visible_count_lower_bound(event, rest, floor, minimum); } }
    }
}

lem static_one_predates_handle(history: list<std::sync::atomic::publication>, w: std::sync::atomic::read_window, reader: thread_id_t, view: pred())
    req w.first <= w.birth &*& std::sync::atomic::bounded_since(history, w.first, 2) == true &*&
        std::sync::atomic::visible_since(std::sync::atomic::Publication(1, view), history,
            std::sync::atomic::write_read_floor(reader, some(pair(w.observer, w.birth)))) == true;
    ens std::sync::atomic::write_read_floor(reader, some(pair(w.observer, w.birth))) < w.birth &*& reader != w.observer;
{
    let floor = std::sync::atomic::write_read_floor(reader, some(pair(w.observer, w.birth)));
    if w.birth <= floor {
        raise_history_floor(history, w.first, floor, 2);
        visible_count_lower_bound(std::sync::atomic::Publication(1, view), history, floor, 2);
    }
}

lem read_under_weak_lock(t: thread_id_t, strong: *std::sync::atomic::AtomicUsize, weak: *std::sync::atomic::AtomicUsize, query: option<i32>, n: usize)
    req std::sync::atomic::after(t, strong, std::sync::atomic::ObserveAfterCas(weak, 1, usize::MAX, t, query), std::sync::atomic::Read(n), ?out, ?claim);
    ens std::sync::atomic::after(t, strong, std::sync::atomic::ObserveAfterCas(weak, 1, usize::MAX, t, query), std::sync::atomic::Read(n), out, claim) &*&
        [_]std::sync::atomic::read_after_cas(t, weak, 1, usize::MAX, ref_origin(strong), query, n);
{
    open std::sync::atomic::after(_, _, _, _, _, _);
    open exists::<usize>(?previous);
    open exists::<list<pred()>>(?messages);
    match messages { nil => {} cons(view, rest) => {} }
    close exists::<list<pred()>>(messages);
    close exists::<usize>(previous);
    close std::sync::atomic::after(t, strong, std::sync::atomic::ObserveAfterCas(weak, 1, usize::MAX, t, query), std::sync::atomic::Read(n), out, claim);
}

pred weak_sentinel_at<T, A>(k: lifetime_t, l: *Weak<T, A>) =
    exists::<std::ptr::NonNull<ArcInner<T>>>(?p) &*& [_]frac_borrow(k, weak_fields::<T, A>(l, p)) &*&
    p.as_ptr() as usize == usize::MAX;
pred weak_inner_result<'a, T, A>(k: lifetime_t, t: thread_id_t, l: *Weak<T, A>, r: std::option::Option<WeakInner<'a>>, h: header_ticket) =
    if r == std::option::Option::None { [_]weak_sentinel_at(k, l) } else {
        exists::<std::ptr::NonNull<ArcInner<T>>>(?p) &*& [_]frac_borrow(k, weak_fields::<T, A>(l, p)) &*&
        p.as_ptr() as usize != usize::MAX &*& exists::<WeakInner<'a>>(?fields) &*& r == std::option::Option::Some(fields) &*&
        ref_origin(fields.strong) == ref_origin(&(*p.as_ptr()).strong) &*&
        ref_origin(fields.weak) == ref_origin(&(*p.as_ptr()).weak) &*&
        count_site(h, true, fields.strong) == true &*& count_site(h, false, fields.weak) == true &*&
        is_Sync(typeid(std::sync::atomic::AtomicUsize)) == true &*&
        [_](<std::sync::atomic::AtomicUsize>.share)(k, t, fields.strong) &*& [_]frac_borrow(k, ref_initialized_(fields.strong)) &*&
        [_](<std::sync::atomic::AtomicUsize>.share)(k, t, fields.weak) &*& [_]frac_borrow(k, ref_initialized_(fields.weak))
    };

lem weak_atomic_fields<'a, T: ?Sized, A>(k: lifetime_t, t: thread_id_t, l: *Weak<T, A>, fields: WeakInner<'a>)
    req [_]weak_inner_result(k, t, l, std::option::Option::Some(fields), ?h);
    ens count_site(h, true, fields.strong) == true &*& count_site(h, false, fields.weak) == true &*&
        [_]frac_borrow(k, ref_initialized_(fields.weak)) &*& [_]frac_borrow(k, ref_initialized_(fields.strong));
{
    open [_]weak_inner_result::<'a, T, A>(k, t, l, std::option::Option::Some(fields), h);
    open [_]exists::<WeakInner<'a>>(_);
}

lem weak_inner_none<T: ?Sized, A>(k: lifetime_t, l: *Weak<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>)
    req [_]frac_borrow(k, weak_fields::<T, A>(l, ptr)) &*& ptr.as_ptr() as usize == usize::MAX;
    ens [_]weak_sentinel_at(k, l);
{
    close exists::<std::ptr::NonNull<ArcInner<T>>>(ptr);
    close weak_sentinel_at(k, l);
    leak weak_sentinel_at(k, l);
}

pred<T, A> <Weak<T, A>>.share(k, t, l) =
    exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr) &*& exists::<header_ticket>(?h) &*&
    [_]header_at(ptr.as_ptr() as pointer, h) &*& [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)) &*& [_]frac_borrow(k, held_count(h, false)) &*&
    pointer_within_limits(&(*l).alloc) == true &*&
    [_]frac_borrow(k, weak_fields::<T, A>(l, ptr)) &*& [_]std::alloc::Allocator_share(k, t, &(*l).alloc, ?id) &*& matching_allocator(ptr.as_ptr() as pointer, id) == true;

pred weak_receiver<T, A>(k: lifetime_t, t: thread_id_t, l: *Weak<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket) =
    [_]header_at(ptr.as_ptr() as pointer, h) &*&
    [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)) &*& [_]frac_borrow(k, held_count(h, false)) &*& [_]frac_borrow(k, weak_fields::<T, A>(l, ptr));

pred weak_receiver_end<T, A>(k: lifetime_t, r: *Weak<T, A>, l: *Weak<T, A>, v: Weak<T, A>, h: header_ticket) =
    borrow_end_token(k, held_count(h, false)) &*& borrow_end_token(k, scaledp(1/2, weak_fields::<T, A>(r, v.ptr))) &*&
    [1/2](*l |-> v) &*& [1/2]((*r).alloc |-> v.alloc) &*& ref_readonly_end_token(r, l, 1/2);

lem init_owned_weak_receiver<T: ?Sized, A>(k: lifetime_t, t: thread_id_t, r: *Weak<T, A>)
    nonghost_callers_only
    req ref_init_perm(r, ?l) &*& *l |-> ?v &*& <Weak<T, A>>.own(t, v);
    ens ref_initialized(r) &*& [_]weak_receiver(k, t, r, v.ptr, ?h) &*& weak_receiver_end(k, r, l, v, h) &*&
        [_]header_at(v.ptr.as_ptr() as pointer, h) &*& owner_binding(h, t)() &*&
        <std::ptr::NonNull<ArcInner<T>>>.own(t, v.ptr) &*& std::alloc::Allocator(t, v.alloc, ?aid) &*& matching_allocator(v.ptr.as_ptr() as pointer, aid) == true;
{
    open <Weak<T, A>>.own(t, v);
    open exists::<header_ticket>(?h);
    init_ref_readonly(r, 1/2);
    open_points_to(r);
    close [1/2]weak_fields::<T, A>(r, v.ptr)();
    let fields = weak_fields::<T, A>(r, v.ptr);
    close scaledp(1/2, fields)();
    borrow(k, scaledp(1/2, fields));
    full_borrow_into_frac(k, scaledp(1/2, fields));
    frac_borrow_implies_scaled(k, 1/2, fields);
    borrow(k, held_count(h, false));
    full_borrow_into_frac(k, held_count(h, false));
    close weak_receiver(k, t, r, v.ptr, h);
    leak weak_receiver(k, t, r, v.ptr, h);
    close weak_receiver_end(k, r, l, v, h);
}

lem end_owned_weak_receiver<T: ?Sized, A>(k: lifetime_t, r: *Weak<T, A>)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& ref_initialized(r) &*& weak_receiver_end(k, r, ?l, ?v, ?h);
    ens *l |-> v &*& held_count(h, false)();
{
    open weak_receiver_end(k, r, l, v, h);
    borrow_end(k, held_count(h, false));
    let fields = weak_fields::<T, A>(r, v.ptr);
    borrow_end(k, scaledp(1/2, fields));
    open scaledp(1/2, fields)();
    open [1/2]weak_fields::<T, A>(r, v.ptr)();
    close_points_to(r, 1/2);
    end_ref_readonly(r);
}

lem weak_shared_receiver<T: ?Sized, A>(k: lifetime_t, t: thread_id_t, l: *Weak<T, A>)
    req [_](<Weak<T, A>>.share)(k, t, l);
    ens [_]weak_receiver(k, t, l, ?ptr, ?h);
{
    open [_](<Weak<T, A>>.share)(k, t, l);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr);
    open [_]exists::<header_ticket>(?h);
    close weak_receiver(k, t, l, ptr, h);
    leak weak_receiver(k, t, l, ptr, h);
}

lem weak_shared_allocator<T: ?Sized, A>(k: lifetime_t, t: thread_id_t, l: *Weak<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>, q: real)
    nonghost_callers_only
    req [_](<Weak<T, A>>.share)(k, t, l) &*& [_]frac_borrow(k, weak_fields::<T, A>(l, ptr)) &*& [q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& matching_allocator(ptr.as_ptr() as pointer, std::alloc::standard_allocator_id::<A>()) == true;
{
    open [_](<Weak<T, A>>.share)(k, t, l);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?other);
    std::alloc::arc_allocator_share_id::<A>(&(*l).alloc);
    if ptr != other {
        let a = open_frac_borrow(k, weak_fields::<T, A>(l, ptr), q/2);
        let b = open_frac_borrow(k, weak_fields::<T, A>(l, other), q/2);
        open [a]weak_fields::<T, A>(l, ptr)();
        open [b]weak_fields::<T, A>(l, other)();
    }
}

lem Weak_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Weak<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_](<Weak<T, A>>.share)(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_](<Weak<T, A>>.share)(k1, t, l);
{
    open [_](<Weak<T, A>>.share)(k, t, l);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr);
    open [_]exists::<header_ticket>(?h);
    frac_borrow_mono(k, k1, weak_fields::<T, A>(l, ptr));
    frac_borrow_mono(k, k1, held_count(h, false));
    std::alloc::Allocator_share_mono(k, k1, t, &(*l).alloc);
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(ptr);
    close (<Weak<T, A>>.share)(k1, t, l);
    leak (<Weak<T, A>>.share)(k1, t, l);
}

lem Weak_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Sync(typeid(Weak<T, A>)) == true &*& is_Sync(typeid(T)) == true &*& is_Sync(typeid(A)) == true &*& [_](<Weak<T, A>>.share)(?k, ?t, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_](<Weak<T, A>>.share)(k, t1, l);
{
    close sync_tail::<T, A>()(typeid(T));
    std::arc_sync_tail_send::<Weak<T, A>, T>();
    open [_](<Weak<T, A>>.share)(k, t, l);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr);
    open [_]exists::<header_ticket>(?h);
    std::alloc::Allocator_sync::<A>(t1);
    sync_heap_payload_view::<T>(t1, ptr.as_ptr() as pointer, heap_payload_site(h));
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(ptr);
    close (<Weak<T, A>>.share)(k, t1, l);
    leak (<Weak<T, A>>.share)(k, t1, l);
}

pred_ctor weak_owner_context<T>(ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket, t: thread_id_t)() =
    <std::ptr::NonNull<ArcInner<T>>>.own(t, ptr) &*& [_]header_at(ptr.as_ptr() as pointer, h) &*& [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)) &*& owner_binding(h, t)();

lem Weak_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *Weak<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, Weak_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        [q]lifetime_token(k) &*& [_](<Weak<T, A>>.share)(k, t, l);
{
    let whole = Weak_full_borrow_content::<T, A>(t, l);
    open_full_borrow_strong_m_(k, whole);
    open Weak_full_borrow_content::<T, A>(t, l)();
    assert *l |-> ?v;
    open <Weak<T, A>>.own(t, v);
    open exists::<header_ticket>(?h);
    assert std::alloc::Allocator(t, v.alloc, ?alloc_id);
    open_points_to(l);
    let layout = weak_fields::<T, A>(l, v.ptr);
    let counted = held_count(h, false);
    let allocator = std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
    points_to_limits(&(*l).alloc);
    close weak_fields::<T, A>(l, v.ptr)();
    std::alloc::close_Allocator_full_borrow_content_(t, &(*l).alloc);
    let parts = sep(allocator, sep(layout, counted));
    close sep(layout, counted)();
    close sep(allocator, sep(layout, counted))();
    close weak_owner_context::<T>(v.ptr, h, t)();
    produce_lem_ptr_chunk restore_full_borrow_(weak_owner_context::<T>(v.ptr, h, t), parts, whole)() {
        open weak_owner_context::<T>(v.ptr, h, t)();
        open sep(allocator, sep(layout, counted))();
        open sep(layout, counted)();
        open weak_fields::<T, A>(l, v.ptr)();
        std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
        assert (*l).alloc |-> ?new_alloc;
        close exists::<header_ticket>(h);
        close <Weak<T, A>>.own(t, Weak::<T, A> { ptr: v.ptr, alloc: new_alloc });
        close Weak_full_borrow_content::<T, A>(t, l)();
    } {
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, allocator, sep(layout, counted));
    full_borrow_split_m(k, layout, counted);
    full_borrow_into_frac_m(k, layout);
    full_borrow_into_frac_m(k, counted);
    std::alloc::share_Allocator_full_borrow_content_m(k, t, &(*l).alloc, alloc_id);
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(v.ptr);
    close (<Weak<T, A>>.share)(k, t, l);
    leak (<Weak<T, A>>.share)(k, t, l);
}

pred_ctor weak_header_initialized<T, A>(p: *Weak<T, A>)(;) =
    ref_initialized(&(*p).ptr) &*& ref_padding_initialized(p);
pred_ctor weak_retag_context<T, A>(p: *Weak<T, A>, x: *Weak<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>, f: real)() =
    [f]weak_fields::<T, A>(x, ptr)() &*& ref_end_token(&(*p).ptr, &(*x).ptr, f) &*& ref_padding_end_token(p, x, f);

lem init_ref_Weak<T, A>(p: *Weak<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*&
        [_](<Weak<T, A>>.share)(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_](<Weak<T, A>>.share)(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open [_](<Weak<T, A>>.share)(k, t, x);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr);
    open [_]exists::<header_ticket>(?h);
    open_ref_init_perm_Weak(p);
    ref_init_perm_inv::<A>();
    assert ref_origin(&(*p).alloc) == ref_origin(&(*x).alloc);
    assert pointer_within_limits(ref_origin(&(*x).alloc)) == true;
    assert pointer_within_limits(&(*p).alloc) == true;
    std::alloc::init_ref_Allocator_share_m(k, t, &(*p).alloc);
    let old = weak_fields::<T, A>(x, ptr);
    let tagged = weak_fields::<T, A>(p, ptr);
    let field_tags = weak_header_initialized::<T, A>(p);
    open_frac_borrow_strong__m(k, old, q);
    open [?f]weak_fields::<T, A>(x, ptr)();
    std::ptr::init_ref_NonNull(&(*p).ptr, 1/2);
    init_ref_padding_Weak(p, 1/2);
    close [f/2]weak_fields::<T, A>(x, ptr)();
    close [f/2]weak_fields::<T, A>(p, ptr)();
    close weak_header_initialized::<T, A>(p)();
    close weak_retag_context::<T, A>(p, x, ptr, f/2)();
    let contents = sep_(scaledp(f/2, tagged), field_tags);
    close scaledp(f/2, tagged)();
    close sep_(scaledp(f/2, tagged), field_tags)();
    produce_lem_ptr_chunk restore_frac_borrow(weak_retag_context::<T, A>(p, x, ptr, f/2), contents, f, old)() {
        open weak_retag_context::<T, A>(p, x, ptr, f/2)();
        open sep_(scaledp(f/2, tagged), field_tags)();
        open scaledp(f/2, tagged)();
        open weak_header_initialized::<T, A>(p)();
        open [f/2]weak_fields::<T, A>(p, ptr)();
        std::ptr::end_ref_NonNull(&(*p).ptr);
        end_ref_padding_Weak(p);
        open [f/2]weak_fields::<T, A>(x, ptr)();
        close [f]weak_fields::<T, A>(x, ptr)();
    } {
        close_frac_borrow_strong__m();
    }
    full_borrow_into_frac_m(k, contents);
    frac_borrow_split(k, scaledp(f/2, tagged), field_tags);
    frac_borrow_implies_scaled(k, f/2, tagged);
    let alloc_tag = ref_initialized_(&(*p).alloc);
    let joined = sep_(alloc_tag, field_tags);
    frac_borrow_sep(k, alloc_tag, field_tags);
    produce_lem_ptr_chunk implies_frac(joined, ref_initialized_(p))() {
        open [?g]sep_(alloc_tag, field_tags)();
        open [g]ref_initialized_::<A>(&(*p).alloc)();
        open [g]weak_header_initialized::<T, A>(p)();
        close_ref_initialized_Weak(p);
        close [g]ref_initialized_::<Weak<T, A>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), joined)() {
            open [?g]ref_initialized_::<Weak<T, A>>(p)();
            open_ref_initialized_Weak(p);
            close [g]weak_header_initialized::<T, A>(p)();
            close [g]ref_initialized_::<A>(&(*p).alloc)();
            close [g]sep_(alloc_tag, field_tags)();
        } {
            frac_borrow_implies(k, joined, ref_initialized_(p));
        }
    }
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(ptr);
    close (<Weak<T, A>>.share)(k, t, p);
    leak (<Weak<T, A>>.share)(k, t, p);
}

pred strong_handle<T>(p: pointer, t: thread_id_t) =
    exists::<header_ticket>(?h) &*& h != NoHeader &*& pointer_within_limits(p as *u8) == true &*& p.address != 0 &*&
    [_]header_at(p, h) &*& [_]heap_payload_view::<T>(t, p, heap_payload_site(h)) &*& held_count(h, true)() &*& owner_binding(h, t)() &*& static_creation(h, t);

lem start_strong_counter(b: arc_backing, id: i32)
    req initial_payload_lifetime(b) &*& std::sync::atomic::handle_cell(id, ?generation);
    ens counting(count_resource(b, true), id, 0, generation);
{
    open initial_payload_lifetime(b);
    match b {
        HeapBacking(dk, end, shared, storage) => {
            close std::sync::atomic::lifetime_handle(dk)(id, generation);
            start_counting(std::sync::atomic::lifetime_handle(dk), id);
        }
        StaticBacking => { start_counting(std::sync::atomic::handle_cell, id); }

    }
}

lem issue_static_interval(gen: i32, sp: *std::sync::atomic::AtomicUsize, writer: thread_id_t,
        s: usize, head: pred(), past: list<std::sync::atomic::publication>)
    req [_]ghost_cell::<pair<i32, i32>>(gen, pair(?fields, ?epoch)) &*&
        counting(std::sync::atomic::epoch_floor, epoch, s - 1, ?first) &*&
        first <= length(past) + 1 &*& s >= 1 &*&
        std::sync::atomic::bounded_since(cons(std::sync::atomic::Publication(s, head), past), first, 2) == true &*&
        std::sync::atomic::word_at_era(some(gen), sp, s + 1, ?ms, head, cons(std::sync::atomic::Publication(s, head), past)) &*&
        [_]std::sync::atomic::rmw_event(gen, writer, ref_origin(sp), length(past) + 1, s + 1);
    ens static_word(gen, sp, s + 1) &*& std::sync::atomic::handle_interval(gen, writer, ref_origin(sp), length(past) + 1);
{
    let share = create_ticket(std::sync::atomic::epoch_floor, epoch);
    close exists::<std::sync::atomic::write_witness>(std::sync::atomic::LocalWrite);
    close std::sync::atomic::known_write(gen, writer, ref_origin(sp), length(past) + 1);
    leak std::sync::atomic::known_write(gen, writer, ref_origin(sp), length(past) + 1);
    close std::sync::atomic::handle_interval(gen, writer, ref_origin(sp), length(past) + 1);
    close static_word(gen, sp, s + 1);
}

lem register_heap_header<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>, b: arc_backing,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize) -> header_ticket
    req p as usize != 0 &*& p as usize != usize::MAX &*& pointer_within_limits(p as *u8) == true &*&
        p as usize != std::verifast::arc_static_constant().address &*&
        pointer_within_limits(sp) == true &*& pointer_within_limits(wp) == true &*&
        ref_origin(sp) == ref_origin(&(*p).strong) &*& ref_origin(wp) == ref_origin(&(*p).weak) &*&
        ref_origin(&(*p).strong) == ref_origin(strip_pointer_metadata(p as pointer) as *std::sync::atomic::AtomicUsize) &*&
        registered_payload(b, t, &(*p).data as pointer, (select_payload_converter)(0 as *T), (select_payload_share)(0 as *T), std::cell_bytes::<T>(&(*p).data), raw_header_padding::<T>(p)) == true &*&
        registered_block(p as pointer, sp, wp, b) == true &*& b != StaticBacking &*& initial_payload_lifetime(b) &*& [_]published_payload(b) &*&
        counter_resources(b, 0, sp, wp, 1, 1) &*& backing_resources(b, ActiveShared, 0, 0);
    ens [_]header_at(p as pointer, result) &*& [_]concrete_header(p, result) &*& held_count(result, true)() &*& owner_binding(result, t)() &*& static_creation(result, t) &*&
        match result { NoHeader => false, HeaderTicket(actual_sp, actual_wp, state, sid, wid, gen, origin, root, backing, f) => actual_sp == sp && actual_wp == wp && origin == t && !root && backing == b };
{
    let fields = create_ghost_cell(registration_at(t, p));
    leak ghost_cell(fields, _);
    let generation = create_ghost_cell(pair::<i32, i32>(fields, 0));
    leak ghost_cell(generation, _);
    close header_registration(generation, registration_at(t, p));
    leak header_registration(generation, _);
    close registered_fields(generation, t, p as pointer, sp, wp, b);
    leak registered_fields(generation, t, p as pointer, sp, wp, b);
    let strong = create_ghost_cell::<usize>(generation as usize);
    let weak = create_ghost_cell::<usize>(generation as usize);
    close std::sync::atomic::handle_cell(strong, generation as usize);
    close std::sync::atomic::handle_cell(weak, generation as usize);
    start_strong_counter(b, strong);
    start_counting(std::sync::atomic::handle_cell, weak);
    let fraction = create_ticket(count_resource(b, true), strong);
    open backing_resources(b, ActiveShared, 0, 0);
    match b {
        StaticBacking => {}
        HeapBacking(dk, loan, shared, storage) => {
            open payload_storage_slot(dk, loan, ActiveShared, 0, 0);
            merge_fractions ghost_cell::<storage_state>(loan.slot, _);
            close payload_storage_slot(dk, loan, ActiveShared, weak, generation);
        }
    }
    close backing_resources(b, ActiveShared, weak, generation);
    let lease = create_ghost_cell(pair::<real, real>(0, 0));
    let phase_id = create_ghost_cell(prepublish_flag(ActiveShared));
    let state = create_ghost_cell(pair(lease, phase_id));
    leak ghost_cell(state, _);
    close phase_cell(state, ActiveShared, lease, 1);
    close lock_deposit(ActiveShared, lease, 1, count_resource(b, true), strong, generation as usize);
    open counter_resources(b, 0, sp, wp, 1, 1);
    close counter_resources(b, generation, sp, wp, 1, 1);
    close registered_strong(ActiveShared, b, strong, 1, generation as usize);
    close ArcInv(p as pointer, sp, wp, state, strong, weak, generation, t, false, b)();
    create_atomic_space(MaskSingle(sp), ArcInv(p as pointer, sp, wp, state, strong, weak, generation, t, false, b));
    leak atomic_space(_, _);
    let h = HeaderTicket(sp, wp, state, strong, weak, generation, t, false, b, fraction);
    weak_field_layout(p);
    close header_at(p as pointer, h);
    leak header_at(p as pointer, h);
    close held_count(h, true)();
    create_ghost_cell(t);
    close owner_binding(h, t)();
    close static_creation(h, t);
    close concrete_header::<T>(p, h);
    leak concrete_header::<T>(p, h);
    return h;
}

pred_ctor builder_stamp(h: header_ticket)(;) =
    match h {
        NoHeader => false,
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
            [_]ghost_cell::<pair<i32, i32>>(state, pair(?lease, ?phase_id)) &*& [1/2]ghost_cell(phase_id, prepublish_flag(PrePublish))
    };

pred builder_details<T>(t: thread_id_t, p: *ArcInner<T>, h: header_ticket) =
    p as usize != 0 &*& pointer_within_limits(p as *u8) == true &*& pointer_within_limits(&(*p).data) == true &*& [_]header_at(p as pointer, h) &*& [_]concrete_header(p, h) &*&
    [_]heap_payload_view::<T>(t, p as pointer, heap_payload_site(h)) &*&
    match h {
        NoHeader => false,
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
            !root &*& (t == origin || is_Send(typeid(T)) && is_Sync(typeid(T))) &*&
            match b {
                StaticBacking => false,
                HeapBacking(dk, loan, shared, storage) =>
                    loan.content == (<T>.full_borrow_content)(origin, &(*p).data) &*&
                    loan.ready == std::shared_at::<T>(dk, origin, &(*p).data) &*&
                    loan.padding == raw_header_padding::<T>(p) &*&
                    borrow_end_token(dk, loan.padding) &*&
                    [1/2]ghost_cell(loan.slot, Occupied) &*& (loan.converter)()
            }
    };

pred builder_context<T>(t: thread_id_t, p: *ArcInner<T>, h: header_ticket) =
    builder_details(t,p,h) &*& lifetime_token(payload_lifetime(heap_payload_site(h)));

pred<T, A> <UniqueArc<T, A>>.own(t, v) =
    std::alloc::Allocator(t, v.alloc, ?aid) &*& matching_allocator(v.ptr.as_ptr() as pointer, aid) == true &*&
    exists::<header_ticket>(?h) &*& builder_context(t, v.ptr.as_ptr(), h) &*& builder_stamp(h)() &*&
    ((<T>.full_borrow_content)(t, &(*v.ptr.as_ptr()).data))();

pred_ctor unique_fields<T, A>(l: *UniqueArc<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>)(;) =
    (*l).ptr |-> ptr &*& struct_UniqueArc_padding::<T,A>(l);

pred<T,A> <UniqueArc<T,A>>.share(k,t,l) =
    exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr) &*& exists::<header_ticket>(?h) &*& h != NoHeader &*& heap_header(h) == true &*&
    [_]header_at(ptr.as_ptr() as pointer, h) &*& [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)) &*&
    [_]frac_borrow(k, builder_stamp(h)) &*& lifetime_inclusion(k, payload_lifetime(heap_payload_site(h))) == true &*&
    [_](<T>.share)(k,t,&(*ptr.as_ptr()).data) &*& pointer_within_limits(&(*l).alloc) == true &*&
    [_]frac_borrow(k,unique_fields::<T,A>(l,ptr)) &*& [_]std::alloc::Allocator_share(k,t,&(*l).alloc,?aid) &*& matching_allocator(ptr.as_ptr() as pointer,aid) == true;

pred_ctor unique_share_context<T>(t: thread_id_t, p: *ArcInner<T>,h: header_ticket)() = builder_details(t,p,h);

lem UniqueArc_share_full<T,A>(k: lifetime_t, t: thread_id_t, l: *UniqueArc<T,A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& full_borrow(k, UniqueArc_full_borrow_content::<T,A>(t,l)) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_](<UniqueArc<T,A>>.share)(k,t,l);
{
    let whole = UniqueArc_full_borrow_content::<T,A>(t,l);
    open_full_borrow_strong_m_(k, whole);
    open UniqueArc_full_borrow_content::<T,A>(t,l)();
    assert *l |-> ?v;
    open <UniqueArc<T,A>>.own(t,v);
    open exists::<header_ticket>(?h);
    let p = v.ptr.as_ptr();
    open builder_context(t,p,h);
    open builder_details(t,p,h);
    match h { NoHeader => {} HeaderTicket(sp,wp,state,sid,wid,gen,origin,root,b,f) => {
        match b { StaticBacking => {} HeapBacking(dk,loan,shared,storage) => {} }
    } }
    close builder_details(t,p,h);
    close unique_share_context::<T>(t,p,h)();
    let dk = payload_lifetime(heap_payload_site(h));
    let token = lifetime_token_(1,dk);
    close lifetime_token_(1,dk)();
    let stamp = builder_stamp(h);
    let payload = (<T>.full_borrow_content)(t,&(*p).data);
    let fields = unique_fields::<T,A>(l,v.ptr);
    assert std::alloc::Allocator(t,v.alloc,?aid);
    let alloc = std::alloc::Allocator_full_borrow_content_::<A>(t,&(*l).alloc,aid);
    open_points_to(l);
    points_to_limits(&(*l).alloc);
    close unique_fields::<T,A>(l,v.ptr)();
    std::alloc::close_Allocator_full_borrow_content_(t,&(*l).alloc);
    let rest = sep(payload, sep(stamp, token));
    let parts = sep(alloc, sep(fields, rest));
    close sep(stamp, token)();
    close sep(payload, sep(stamp, token))();
    close sep(fields, rest)();
    close sep(alloc, sep(fields,rest))();
    produce_lem_ptr_chunk restore_full_borrow_(unique_share_context::<T>(t,p,h), parts, whole)() {
        open unique_share_context::<T>(t,p,h)();
        open sep(alloc, sep(fields,rest))();
        open sep(fields,rest)();
        open sep(payload,sep(stamp,token))();
        open sep(stamp,token)();
        open lifetime_token_(1,dk)();
        close builder_context(t,p,h);
        open unique_fields::<T,A>(l,v.ptr)();
        std::alloc::open_Allocator_full_borrow_content_::<A>(t,&(*l).alloc,aid);
        assert (*l).alloc |-> ?a;
        close exists::<header_ticket>(h);
        close <UniqueArc<T,A>>.own(t, UniqueArc::<T,A> { ptr: v.ptr, alloc: a });
        close UniqueArc_full_borrow_content::<T,A>(t,l)();
    } { close_full_borrow_strong_m_(); }
    full_borrow_split_m(k,alloc,sep(fields,rest));
    full_borrow_split_m(k,fields,rest);
    full_borrow_split_m(k,payload,sep(stamp,token));
    full_borrow_split_m(k,stamp,token);
    full_borrow_into_frac_m(k,stamp);
    full_borrow_into_frac_m(k,token);
    full_borrow_into_frac_m(k,fields);
    frac_borrow_lft_incl(k,1,dk);
    share_full_borrow_m::<T>(k,t,&(*p).data);
    std::alloc::share_Allocator_full_borrow_content_m(k,t,&(*l).alloc,aid);
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(v.ptr);
    close (<UniqueArc<T,A>>.share)(k,t,l);
    leak (<UniqueArc<T,A>>.share)(k,t,l);
}

lem UniqueArc_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *UniqueArc<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_](<UniqueArc<T, A>>.share)(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_](<UniqueArc<T, A>>.share)(k1, t, l);
{
    open [_](<UniqueArc<T, A>>.share)(k, t, l);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr);
    open [_]exists::<header_ticket>(?h);
    frac_borrow_mono(k, k1, unique_fields::<T, A>(l, ptr));
    frac_borrow_mono(k, k1, builder_stamp(h));
    lifetime_inclusion_trans(k1,k,payload_lifetime(heap_payload_site(h)));
    share_mono::<T>(k,k1,t,&(*ptr.as_ptr()).data);
    std::alloc::Allocator_share_mono(k, k1, t, &(*l).alloc);
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(ptr);
    close (<UniqueArc<T, A>>.share)(k1, t, l);
    leak (<UniqueArc<T, A>>.share)(k1, t, l);
}

lem UniqueArc_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Sync(typeid(UniqueArc<T, A>)) == true &*& is_Sync(typeid(T)) == true &*& is_Sync(typeid(A)) == true &*& [_](<UniqueArc<T, A>>.share)(?k, ?t, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_](<UniqueArc<T, A>>.share)(k, t1, l);
{
    close sync_tail::<T, A>()(typeid(T));
    std::arc_sync_tail_send::<UniqueArc<T, A>, T>();
    open [_](<UniqueArc<T, A>>.share)(k, t, l);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr);
    open [_]exists::<header_ticket>(?h);
    Sync::sync::<T>(k,t,t1,&(*ptr.as_ptr()).data);
    std::alloc::Allocator_sync::<A>(t1);
    sync_heap_payload_view::<T>(t1, ptr.as_ptr() as pointer, heap_payload_site(h));
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(ptr);
    close (<UniqueArc<T, A>>.share)(k, t1, l);
    leak (<UniqueArc<T, A>>.share)(k, t1, l);
}

pred_ctor unique_header_initialized<T, A>(p: *UniqueArc<T, A>)(;) =
    ref_initialized(&(*p).ptr) &*& ref_padding_initialized(p);
pred_ctor unique_retag_context<T, A>(p: *UniqueArc<T, A>, x: *UniqueArc<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>, f: real)() =
    [f]unique_fields::<T, A>(x, ptr)() &*& ref_end_token(&(*p).ptr, &(*x).ptr, f) &*& ref_padding_end_token(p, x, f);

lem init_ref_UniqueArc<T, A>(p: *UniqueArc<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*&
        [_](<UniqueArc<T, A>>.share)(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_](<UniqueArc<T, A>>.share)(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open [_](<UniqueArc<T, A>>.share)(k, t, x);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr);
    open [_]exists::<header_ticket>(?h);
    open_ref_init_perm_UniqueArc(p);
    ref_init_perm_inv::<A>();
    assert ref_origin(&(*p).alloc) == ref_origin(&(*x).alloc);
    assert pointer_within_limits(ref_origin(&(*x).alloc)) == true;
    assert pointer_within_limits(&(*p).alloc) == true;
    std::alloc::init_ref_Allocator_share_m(k, t, &(*p).alloc);
    let old = unique_fields::<T, A>(x, ptr);
    let tagged = unique_fields::<T, A>(p, ptr);
    let field_tags = unique_header_initialized::<T, A>(p);
    open_frac_borrow_strong__m(k, old, q);
    open [?f]unique_fields::<T, A>(x, ptr)();
    std::ptr::init_ref_NonNull(&(*p).ptr, 1/2);
    init_ref_padding_UniqueArc(p, 1/2);
    close [f/2]unique_fields::<T, A>(x, ptr)();
    close [f/2]unique_fields::<T, A>(p, ptr)();
    close unique_header_initialized::<T, A>(p)();
    close unique_retag_context::<T, A>(p, x, ptr, f/2)();
    let contents = sep_(scaledp(f/2, tagged), field_tags);
    close scaledp(f/2, tagged)();
    close sep_(scaledp(f/2, tagged), field_tags)();
    produce_lem_ptr_chunk restore_frac_borrow(unique_retag_context::<T, A>(p, x, ptr, f/2), contents, f, old)() {
        open unique_retag_context::<T, A>(p, x, ptr, f/2)();
        open sep_(scaledp(f/2, tagged), field_tags)();
        open scaledp(f/2, tagged)();
        open unique_header_initialized::<T, A>(p)();
        open [f/2]unique_fields::<T, A>(p, ptr)();
        std::ptr::end_ref_NonNull(&(*p).ptr);
        end_ref_padding_UniqueArc(p);
        open [f/2]unique_fields::<T, A>(x, ptr)();
        close [f]unique_fields::<T, A>(x, ptr)();
    } {
        close_frac_borrow_strong__m();
    }
    full_borrow_into_frac_m(k, contents);
    frac_borrow_split(k, scaledp(f/2, tagged), field_tags);
    frac_borrow_implies_scaled(k, f/2, tagged);
    let alloc_tag = ref_initialized_(&(*p).alloc);
    let joined = sep_(alloc_tag, field_tags);
    frac_borrow_sep(k, alloc_tag, field_tags);
    produce_lem_ptr_chunk implies_frac(joined, ref_initialized_(p))() {
        open [?g]sep_(alloc_tag, field_tags)();
        open [g]ref_initialized_::<A>(&(*p).alloc)();
        open [g]unique_header_initialized::<T, A>(p)();
        close_ref_initialized_UniqueArc(p);
        close [g]ref_initialized_::<UniqueArc<T, A>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), joined)() {
            open [?g]ref_initialized_::<UniqueArc<T, A>>(p)();
            open_ref_initialized_UniqueArc(p);
            close [g]unique_header_initialized::<T, A>(p)();
            close [g]ref_initialized_::<A>(&(*p).alloc)();
            close [g]sep_(alloc_tag, field_tags)();
        } {
            frac_borrow_implies(k, joined, ref_initialized_(p));
        }
    }
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(ptr);
    close (<UniqueArc<T, A>>.share)(k, t, p);
    leak (<UniqueArc<T, A>>.share)(k, t, p);
}

pred_ctor unique_pointer<T,A>(l: *UniqueArc<T,A>, ptr: std::ptr::NonNull<ArcInner<T>>)(;) =
    (*l).ptr |-> ptr;

pred_ctor unique_borrow_fields<T,A>(t: thread_id_t, l: *UniqueArc<T,A>, ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket)() =
    struct_UniqueArc_padding::<T,A>(l) &*& (*l).alloc |-> ?a &*& std::alloc::Allocator(t, a, ?aid) &*&
    matching_allocator(ptr.as_ptr() as pointer, aid) == true &*& builder_context(t, ptr.as_ptr(), h) &*& builder_stamp(h)();

lem lend_builder_payload<T: ?Sized,A>(k: lifetime_t, t: thread_id_t, l: *UniqueArc<T,A>) -> std::ptr::NonNull<ArcInner<T>>
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& full_borrow(k, UniqueArc_full_borrow_content::<T,A>(t, l));
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, unique_pointer::<T,A>(l, result)) &*&
        full_borrow(k, (<T>.full_borrow_content)(t, &(*result.as_ptr()).data)) &*& pointer_within_limits(&(*result.as_ptr()).data) == true;
{
    let whole = UniqueArc_full_borrow_content::<T,A>(t, l);
    open_full_borrow_strong_(k, whole);
    open UniqueArc_full_borrow_content::<T,A>(t, l)();
    assert *l |-> ?v;
    open <UniqueArc<T,A>>.own(t, v);
    open exists::<header_ticket>(?h);
    let field = unique_pointer::<T,A>(l, v.ptr);
    let tail = (<T>.full_borrow_content)(t, &(*v.ptr.as_ptr()).data);
    let fields = unique_borrow_fields::<T,A>(t, l, v.ptr, h);
    open builder_context(t, v.ptr.as_ptr(), h);
    open builder_details(t, v.ptr.as_ptr(), h);
    close builder_details(t, v.ptr.as_ptr(), h);
    close builder_context(t, v.ptr.as_ptr(), h);
    open_points_to(l);
    close unique_pointer::<T,A>(l, v.ptr)();
    close unique_borrow_fields::<T,A>(t, l, v.ptr, h)();
    close sep(field, tail)();
    produce_lem_ptr_chunk restore_full_borrow_(fields, sep(field, tail), whole)() {
        open unique_borrow_fields::<T,A>(t, l, v.ptr, h)();
        open sep(field, tail)();
        open unique_pointer::<T,A>(l, v.ptr)();
        assert (*l).alloc |-> ?a;
        close exists::<header_ticket>(h);
        close <UniqueArc<T,A>>.own(t, UniqueArc::<T,A> { ptr: v.ptr, alloc: a });
        close UniqueArc_full_borrow_content::<T,A>(t, l)();
    } { close_full_borrow_strong_(); }
    full_borrow_split(k, field, tail);
    full_borrow_into_frac(k, field);
    return v.ptr;
}

lem UniqueArc_own_mono<T, A0, A1>()
    req type_interp::<T>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        <UniqueArc<T, A0>>.own(?t, ?v) &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        <UniqueArc<T, A1>>.own(t, UniqueArc::<T, A1> { ptr: upcast(v.ptr), alloc: upcast(v.alloc) });
{
    open <UniqueArc<T, A0>>.own(t, v);
    std::alloc::Allocator_upcast::<A0, A1>(v.alloc);
    std::ptr::NonNull_upcast::<ArcInner<T>, ArcInner<T>>(v.ptr);
    close <UniqueArc<T, A1>>.own(t, UniqueArc::<T, A1> { ptr: upcast(v.ptr), alloc: upcast(v.alloc) });
}

lem UniqueArc_send<T,A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(T)) == true &*& is_Sync(typeid(T)) == true &*&
        is_Send(typeid(A)) == true &*& is_Sync(typeid(A)) == true &*& <UniqueArc<T, A>>.own(?t, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& <UniqueArc<T, A>>.own(t1, v);
{
    open <UniqueArc<T, A>>.own(t, v);
    open exists::<header_ticket>(?h);
    open builder_context(t, v.ptr.as_ptr(), h);
    open builder_details(t, v.ptr.as_ptr(), h);
    match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
        match b { StaticBacking => {} HeapBacking(dk, loan, shared, storage) => {} }
    } }
    std::alloc::Allocator_send(t1, v.alloc);
    let data = &(*v.ptr.as_ptr()).data;
    open_full_borrow_content::<T>(t, data);
    assert *data |-> ?value;
    Send::send::<T>(t, t1, value);
    close_full_borrow_content::<T>(t1, data);
    sync_heap_payload_view::<T>(t1, v.ptr.as_ptr() as pointer, heap_payload_site(h));
    close builder_details(t1, v.ptr.as_ptr(), h);
    close builder_context(t1, v.ptr.as_ptr(), h);
    close exists::<header_ticket>(h);
    close <UniqueArc<T, A>>.own(t1, v);
}

lem register_builder_header<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>, b: arc_backing,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize) -> header_ticket
    req p as usize != 0 &*& p as usize != usize::MAX &*& pointer_within_limits(p as *u8) == true &*&
        p as usize != std::verifast::arc_static_constant().address &*&
        pointer_within_limits(sp) == true &*& pointer_within_limits(wp) == true &*&
        ref_origin(sp) == ref_origin(&(*p).strong) &*& ref_origin(wp) == ref_origin(&(*p).weak) &*&
        ref_origin(&(*p).strong) == ref_origin(strip_pointer_metadata(p as pointer) as *std::sync::atomic::AtomicUsize) &*&
        registered_payload(b, t, &(*p).data as pointer, (select_payload_converter)(0 as *T), (select_payload_share)(0 as *T), std::cell_bytes::<T>(&(*p).data), raw_header_padding::<T>(p)) == true &*&
        registered_block(p as pointer, sp, wp, b) == true &*& b != StaticBacking &*&
        counter_resources(b, 0, sp, wp, 0, 1) &*& backing_resources(b, PrePublish, 0, 0);
    ens [_]header_at(p as pointer, result) &*& [_]concrete_header(p, result) &*& builder_stamp(result)() &*&
        match result { NoHeader => false, HeaderTicket(actual_sp, actual_wp, state, sid, wid, gen, origin, root, backing, f) => actual_sp == sp && actual_wp == wp && origin == t && !root && backing == b };
{
    let fields = create_ghost_cell(registration_at(t, p));
    leak ghost_cell(fields, _);
    let generation = create_ghost_cell(pair::<i32, i32>(fields, 0));
    leak ghost_cell(generation, _);
    close header_registration(generation, registration_at(t, p));
    leak header_registration(generation, _);
    close registered_fields(generation, t, p as pointer, sp, wp, b);
    leak registered_fields(generation, t, p as pointer, sp, wp, b);
    let strong = create_ghost_cell::<usize>(generation as usize);
    let weak = create_ghost_cell::<usize>(generation as usize);
    close std::sync::atomic::handle_cell(strong, generation as usize);
    close std::sync::atomic::handle_cell(weak, generation as usize);
    start_counting(std::sync::atomic::handle_cell, weak);
    open backing_resources(b, PrePublish, 0, 0);
    match b {
        StaticBacking => {}
        HeapBacking(dk, loan, shared, storage) => {
            open payload_storage_slot(dk, loan, PrePublish, 0, 0);
            close payload_storage_slot(dk, loan, PrePublish, weak, generation);
        }
    }
    close backing_resources(b, PrePublish, weak, generation);
    let lease = create_ghost_cell(pair::<real, real>(0, 0));
    let phase_id = create_ghost_cell(prepublish_flag(PrePublish));
    let state = create_ghost_cell(pair(lease, phase_id));
    leak ghost_cell(state, _);
    close phase_cell(state, PrePublish, lease, 1);
    close lock_deposit(PrePublish, lease, 1, count_resource(b, true), strong, generation as usize);
    open counter_resources(b, 0, sp, wp, 0, 1);
    close counter_resources(b, generation, sp, wp, 0, 1);
    close registered_strong(PrePublish, b, strong, 0, generation as usize);
    close ArcInv(p as pointer, sp, wp, state, strong, weak, generation, t, false, b)();
    create_atomic_space(MaskSingle(sp), ArcInv(p as pointer, sp, wp, state, strong, weak, generation, t, false, b));
    leak atomic_space(_, _);
    let h = HeaderTicket(sp, wp, state, strong, weak, generation, t, false, b, 1);
    weak_field_layout(p);
    close header_at(p as pointer, h);
    leak header_at(p as pointer, h);
    close builder_stamp(h)();
    close concrete_header::<T>(p, h);
    leak concrete_header::<T>(p, h);
    return h;
}

pred unique_heap_header<T>(p: *ArcInner<T>, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize) =
    p as usize != 0 &*& p as usize != usize::MAX &*& p as usize != std::verifast::arc_static_constant().address &*&
    pointer_within_limits(p as *u8) == true &*& pointer_within_limits(&(*p).data) == true &*&
    pointer_within_limits(sp) == true &*& pointer_within_limits(wp) == true &*&
    ref_origin(sp) == ref_origin(strip_pointer_metadata(p as pointer) as *std::sync::atomic::AtomicUsize) &*&
    ref_origin(wp) == ref_origin(weak_header_word(p as pointer)) &*&
    [_]std::alloc::arc_layout::<ArcInner<T>>(p, snd(allocation_descriptor(p as pointer))) &*&
    std::alloc::alloc_block_in(fst(allocation_descriptor(p as pointer)), strip_pointer_metadata(p as pointer) as *u8, snd(allocation_descriptor(p as pointer))) &*&
    is_pack_header_bytes(_, p as pointer, sp, wp, std::cell_bytes::<T>(&(*p).data), raw_header_padding::<T>(p)) &*&
    (raw_header_padding::<T>(p))() &*& std::sync::atomic::word(sp, 1, _) &*& std::sync::atomic::word(wp, 1, _) &*&
    std::sync::atomic::abort_window(sp, ?ps) &*& 0 <= ps &*& std::sync::atomic::abort_window(wp, ?pw) &*& 0 <= pw;

pred_ctor unpublished_payload<T>(t: thread_id_t, base: pointer, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize)() =
    unique_heap_header::<T>(base as *ArcInner<T>, sp, wp) &*& ((<T>.full_borrow_content)(t, payload_field::<T>(base)))();

lem send_unpublished_payload<T>(t: thread_id_t, to: thread_id_t, p: *ArcInner<T>, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*& unpublished_payload::<T>(t, p as pointer, sp, wp)();
    ens type_interp::<T>() &*& unpublished_payload::<T>(to, p as pointer, sp, wp)();
{
    open unpublished_payload::<T>(t, p as pointer, sp, wp)();
    open_full_borrow_content::<T>(t, &(*p).data);
    assert *(&(*p).data) |-> ?v;
    Send::send::<T>(t, to, v);
    close_full_borrow_content::<T>(to, &(*p).data);
    close unpublished_payload::<T>(to, p as pointer, sp, wp)();
}

lem upcast_unpublished_payload<T0, T1>(t: thread_id_t, p: *ArcInner<T0>, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize)
    req type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*& unpublished_payload::<T0>(t, p as pointer, sp, wp)();
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& unpublished_payload::<T1>(t, p as pointer, sp, wp)();
{
    open unpublished_payload::<T0>(t, p as pointer, sp, wp)();
    open unique_heap_header::<T0>(p, sp, wp);
    let p1 = p as *ArcInner<T1>;
    let a = &(*p).data;
    let b = &(*p1).data;
    close arc_tail::<T0>()(p, typeid(T0), a as pointer);
    close arc_tail::<T1>()(p1, typeid(T1), b as pointer);
    std::arc_tail_layout::<ArcInner<T0>, ArcInner<T1>, T0, T1>(p, a, b);
    close arc_tail::<T0>()(p, typeid(T0), a as pointer);
    close arc_tail::<T1>()(p1, typeid(T1), b as pointer);
    std::arc_tail_allocation_layout::<ArcInner<T0>, ArcInner<T1>, T0, T1>(p, a, b);
    open_full_borrow_content::<T0>(t, a);
    assert *a |-> ?v;
    std::points_to_upcast::<T0, T1>(a);
    own_mono::<T0, T1>(t, v);
    close_full_borrow_content::<T1>(t, b);
    close unique_heap_header::<T1>(p1, sp, wp);
    close unpublished_payload::<T1>(t, p1 as pointer, sp, wp)();
}

pred_ctor restore_unpublished_header<T>(p: *ArcInner<T>, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize)() =
    unique_heap_header::<T>(p, sp, wp);

lem lend_unpublished_payload<T: ?Sized>(k: lifetime_t, t: thread_id_t, p: *ArcInner<T>, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize)
    req atomic_mask(MaskTop) &*& [?q]lifetime_token(k) &*& full_borrow(k, unpublished_payload::<T>(t, p as pointer, sp, wp));
    ens atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& pointer_within_limits(&(*p).data) == true &*& full_borrow(k, (<T>.full_borrow_content)(t, &(*p).data));
{
    let owner = unpublished_payload::<T>(t, p as pointer, sp, wp);
    let tail = (<T>.full_borrow_content)(t, &(*p).data);
    let header = restore_unpublished_header::<T>(p, sp, wp);
    open_full_borrow_strong_m_(k, owner);
    open unpublished_payload::<T>(t, p as pointer, sp, wp)();
    open unique_heap_header::<T>(p, sp, wp);
    close unique_heap_header::<T>(p, sp, wp);
    close restore_unpublished_header::<T>(p, sp, wp)();
    produce_lem_ptr_chunk restore_full_borrow_(header, tail, owner)() {
        open restore_unpublished_header::<T>(p, sp, wp)();
        close unpublished_payload::<T>(t, p as pointer, sp, wp)();
    } {
        close_full_borrow_strong_m_();
    }
}

pred_ctor payload_share<T>(dk: lifetime_t, t: thread_id_t, p: *T)() =
    pointer_within_limits(p) == true &*& [_](<T>.share)(dk, t, p);
// The count words still occupy the header when the allocation ticket is
// deposited. Its bytes must be reassembled separately before deallocation.
pred_ctor arc_storage(a: std::alloc::alloc_id_t, base: *u8, layout: std::alloc::Layout)() =
    std::alloc::alloc_block_in(a, base, layout);

pred_ctor global_block<T>(p: *ArcInner<T>)() =
    std::alloc::alloc_block(p as *u8, std::alloc::Layout::new::<ArcInner<T>>());

lem publish_unique_heap_m<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize)
    req atomic_mask(MaskTop) &*& type_interp::<T>() &*& unpublished_payload::<T>(t, p as pointer, sp, wp)();
    ens atomic_mask(MaskTop) &*& type_interp::<T>() &*& strong_handle::<T>(p as pointer, t);
{
    open unpublished_payload::<T>(t, p as pointer, sp, wp)();
    open unique_heap_header::<T>(p, sp, wp);
    let data = &(*p).data;
    weak_field_layout(p);
    let dk = begin_lifetime_m();
    borrow_m(dk, (<T>.full_borrow_content)(t, data));
    share_full_borrow_m::<T>(dk, t, data);
    close payload_share::<T>(dk, t, data)();
    leak payload_share::<T>(dk, t, data)();
    std::make_cell_box::<T>(t, data);
    close payload_converter::<T>(t, data as pointer, (<T>.full_borrow_content)(t, data))();
    let protected = (<T>.full_borrow_content)(t, data);
    let raw_pad = raw_header_padding::<T>(p);
    borrow_m(dk, raw_pad);
    full_borrow_into_frac_m(dk, raw_pad);
    let pad = header_padding::<T>(p);
    produce_lem_ptr_chunk implies_frac(raw_pad, pad)() {
        assert [?f]raw_pad();
        close arc_tail::<T>()(p, typeid(T), data as pointer);
        std::arc_padding_bytes::<ArcInner<T>, T>(p, data, false, f);
    } {
        produce_lem_ptr_chunk implies_frac(pad, raw_pad)() {
            assert [?f]pad();
            close arc_tail::<T>()(p, typeid(T), data as pointer);
            std::arc_padding_bytes::<ArcInner<T>, T>(p, data, true, f);
        } {
            frac_borrow_implies(dk, raw_pad, pad);
        }
    }
    let slot = create_ghost_cell(Occupied);
    let loan = PayloadBorrow(data as pointer, protected, payload_converter::<T>(t, data as pointer, protected), std::cell_bytes::<T>(data), raw_pad, slot, std::shared_at::<T>(dk, t, data));
    std::conditional_share_identity::<T>(dk, t, data);
    close std::shared_at::<T>(dk, t, data)();
    leak std::shared_at::<T>(dk, t, data)();
    close payload_storage_slot(dk, loan, ActiveShared, 0, 0);
    let block = heap_storage(p as pointer, sp, wp, loan);
    close heap_storage(p as pointer, sp, wp, loan)();
    let backing = HeapBacking(dk, loan, payload_share::<T>(dk, t, data), block);
    close initial_payload_lifetime(backing);
    close published_payload(backing);
    leak published_payload(backing);
    close backing_resources(backing, ActiveShared, 0, 0);
    close counter_resources(backing, 0, sp, wp, 1, 1);
    let h = register_heap_header::<T>(t, p, backing, sp, wp);
    match h { NoHeader => {} HeaderTicket(registered_sp, registered_wp, state, sid, wid, gen, origin, root, b, f) => {} }
    open [_]payload_share::<T>(dk, t, data)();
    std::make_cell_box::<T>(t, data);
    close heap_payload_view::<T>(t, p as pointer, heap_payload_site(h));
    leak heap_payload_view::<T>(t, p as pointer, heap_payload_site(h));
    close exists::<header_ticket>(h);
    close strong_handle::<T>(p as pointer, t);
}

pred_ctor publish_unique_input<T>(t: thread_id_t, p: *ArcInner<T>, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize)() =
    type_interp::<T>() &*& unpublished_payload::<T>(t, p as pointer, sp, wp)();
pred_ctor shared_strong<T>(p: pointer, t: thread_id_t)() = strong_handle::<T>(p, t);

lem publish_unique_heap<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize)
    nonghost_callers_only
    req unpublished_payload::<T>(t, p as pointer, sp, wp)();
    ens strong_handle::<T>(p as pointer, t);
{
    let pre = publish_unique_input::<T>(t, p, sp, wp);
    let post = shared_strong::<T>(p as pointer, t);
    produce_lem_ptr_chunk atomic_block(pre, post)() {
        open publish_unique_input::<T>(t, p, sp, wp)();
        publish_unique_heap_m::<T>(t, p, sp, wp);
        leak type_interp::<T>();
        close shared_strong::<T>(p as pointer, t)();
    } {
        produce_type_interp::<T>();
        close publish_unique_input::<T>(t, p, sp, wp)();
        perform_atomically();
        open shared_strong::<T>(p as pointer, t)();
    }
}

inductive private_header = PrivateHeader(sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize);
pred owned_payload<T>(t: thread_id_t, p: *ArcInner<T>) =
    exists::<option<private_header>>(?state) &*& match state {
        none => strong_handle::<T>(p as pointer, t),
        some(words) => unpublished_payload::<T>(t, p as pointer, words.sp, words.wp)()
    };

lem published_owner<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>)
    req strong_handle::<T>(p as pointer, t);
    ens owned_payload::<T>(t, p);
{
    close exists::<option<private_header>>(none);
    close owned_payload::<T>(t, p);
}

lem publish_owner<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>)
    nonghost_callers_only
    req owned_payload::<T>(t, p);
    ens strong_handle::<T>(p as pointer, t);
{
    open owned_payload::<T>(t, p);
    open exists::<option<private_header>>(?state);
    match state {
        none => {}
        some(words) => { publish_unique_heap::<T>(t, p, words.sp, words.wp); }
    }
}

pred<T, A> <Arc<T, A>>.own(t, v) =
    std::alloc::Allocator(t, v.alloc, ?alloc_id) &*& matching_allocator(v.ptr.as_ptr() as pointer, alloc_id) == true &*& <std::ptr::NonNull<ArcInner<T>>>.own(t, v.ptr) &*&
    owned_payload::<T>(t, v.ptr.as_ptr());

fix raw_address<T>(base: *ArcInner<T>, strong: bool) -> *T {
    if !strong && base as usize == usize::MAX { pointer_cast(typeid(*ArcInner<T>), typeid(*T), base as pointer) as *T } else { &(*base).data }
}

pred_ctor raw_projection<T>()(base: *ArcInner<T>, ty: *_, data: pointer, prefix: std::alloc::Layout, pin: pred(;)) =
    ty == typeid(T) &*& data == &(*base).data as pointer &*& prefix == std::alloc::Layout::new::<ArcInner<()>>() &*&
    exists::<header_ticket>(?h) &*& h != NoHeader &*& [_]header_at(base as pointer, h) &*&
    exists::<thread_id_t>(?t) &*& [_]heap_payload_view::<T>(t, base as pointer, heap_payload_site(h)) &*&
    exists::<bool>(?strong) &*& pin == held_count(h, strong);
type_pred_def for<T> <ArcInner<T>>.arc_raw_projection = raw_projection::<T>;

pred raw_count<T>(t: thread_id_t, data: *T, strong: bool, aid: std::alloc::alloc_id_t) =
    exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr) &*& data == raw_address(ptr.as_ptr(), strong) &*&
    matching_allocator(ptr.as_ptr() as pointer, aid) == true &*& <std::ptr::NonNull<ArcInner<T>>>.own(t, ptr) &*&
    exists::<header_ticket>(?h) &*& [_]header_at(ptr.as_ptr() as pointer, h) &*&
    [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)) &*& held_count(h, strong)() &*& owner_binding(h, t)() &*&
    (if strong { h != NoHeader &*& static_creation(h, t) } else { true }) &*&
    if h == NoHeader { ptr.as_ptr() as usize == usize::MAX } else {
        ptr.as_ptr() as usize != usize::MAX &*& pointer_within_limits(data) == true &*& data as usize != usize::MAX &*&
        [_]std::mem::raw_tail_metadata(data) &*& [_]std::arc_tail_inverse(data, raw_offset::<T>(data), ptr.as_ptr() as pointer, held_count(h, strong))
    };

fix raw_offset<T>(data: *T) -> usize {
    std::alloc::Layout::new::<ArcInner<()>>().size() + std::alloc::arc_padding_for(std::alloc::Layout::new::<ArcInner<()>>(), std::mem::Alignment::new(std::mem::align_of_val(data)))
}

lem record_raw_tail<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>, h: header_ticket, strong: bool)
    req [_]header_at(p as pointer, h) &*& [_]heap_payload_view::<T>(t, p as pointer, heap_payload_site(h));
    ens if h == NoHeader { p as usize == usize::MAX } else {
        p as usize != usize::MAX &*& pointer_within_limits(&(*p).data) == true &*& &(*p).data as usize != usize::MAX &*&
        [_]std::mem::raw_tail_metadata(&(*p).data) &*& [_]std::arc_tail_inverse(&(*p).data, raw_offset(&(*p).data), p as pointer, held_count(h, strong)) };
{
    open [_]header_at(p as pointer, h);
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            close exists::<bool>(strong);
            close exists::<thread_id_t>(t);
            close exists::<header_ticket>(h);
            close raw_projection::<T>()(p, typeid(T), &(*p).data as pointer, std::alloc::Layout::new::<ArcInner<()>>(), held_count(h, strong));
            std::arc_record_tail::<ArcInner<T>, T>(p, &(*p).data, std::alloc::Layout::new::<ArcInner<()>>(), held_count(h, strong));
            open [_]heap_payload_view::<T>(t, p as pointer, heap_payload_site(h));
        }
    }
}

lem detach_raw_arc<T: ?Sized, A>(t: thread_id_t, v: Arc<T, A>)
    nonghost_callers_only
    req <Arc<T, A>>.own(t, v);
    ens std::alloc::Allocator(t, v.alloc, std::alloc::standard_allocator_id::<A>()) &*&
        raw_count::<T>(t, raw_address(v.ptr.as_ptr(), true), true, std::alloc::standard_allocator_id::<A>()) &*&
        pointer_within_limits(&(*v.ptr.as_ptr()).data) == true;
{
    open <Arc<T, A>>.own(t, v);
    std::alloc::arc_allocator_id(v.alloc);
    publish_owner::<T>(t, v.ptr.as_ptr());
    open strong_handle::<T>(v.ptr.as_ptr() as pointer, t);
    open exists::<header_ticket>(?h);
    record_raw_tail(t, v.ptr.as_ptr(), h, true);
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(v.ptr);
    close raw_count::<T>(t, raw_address(v.ptr.as_ptr(), true), true, std::alloc::standard_allocator_id::<A>());
}

lem detach_raw_weak<T: ?Sized, A>(t: thread_id_t, v: Weak<T, A>)
    nonghost_callers_only
    req <Weak<T, A>>.own(t, v);
    ens std::alloc::Allocator(t, v.alloc, std::alloc::standard_allocator_id::<A>()) &*&
        raw_count::<T>(t, raw_address(v.ptr.as_ptr(), false), false, std::alloc::standard_allocator_id::<A>()) &*&
        (v.ptr.as_ptr() as usize == usize::MAX || pointer_within_limits(&(*v.ptr.as_ptr()).data));
{
    open <Weak<T, A>>.own(t, v);
    std::alloc::arc_allocator_id(v.alloc);
    open exists::<header_ticket>(?h);
    record_raw_tail(t, v.ptr.as_ptr(), h, false);
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(v.ptr);
    close raw_count::<T>(t, raw_address(v.ptr.as_ptr(), false), false, std::alloc::standard_allocator_id::<A>());
}

pred initialized_slots<T>(t: thread_id_t, p: *std::mem::MaybeUninit<T>, vs: list<T>) =
    pointer_within_limits(p) == true &*& match vs {
        nil => true,
        cons(v, rest) => *p |-> ?slot &*& slot.inner() == some(v) &*& <T>.own(t, v) &*& initialized_slots(t, p + 1, rest)
    };

lem open_initialized_slots<T>(t: thread_id_t, p: *std::mem::MaybeUninit<T>, vs: list<T>)
    req initialized_slots(t, p, vs);
    ens array(p as *T, length(vs), vs) &*& foreach(vs, own::<T>(t));
{
    open initialized_slots(t, p, vs);
    match vs {
        nil => {}
        cons(v, rest) => {
            std::mem::open_MaybeUninit(p);
            open_initialized_slots(t, p + 1, rest);
            close own::<T>(t)(v);
        }
    }
    close array(p as *T, length(vs), vs);
    close foreach(vs, own::<T>(t));
}

lem init_slice_header<T>(p: *ArcInner<[std::mem::MaybeUninit<T>]>, sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize)
    req unique_heap_header::<[std::mem::MaybeUninit<T>]>(p, sp, wp);
    ens unique_heap_header::<[T]>(p as *ArcInner<[T]>, sp, wp) &*&
        pointer_cast(typeid(*ArcInner<[std::mem::MaybeUninit<T>]>), typeid(*ArcInner<[T]>), p as pointer) == p as pointer &*&
        &(*p).data as pointer == &(*(p as *ArcInner<[T]>)).data as pointer;
{
    open unique_heap_header::<[std::mem::MaybeUninit<T>]>(p, sp, wp);
    let q = pointer_cast(typeid(*ArcInner<[std::mem::MaybeUninit<T>]>), typeid(*ArcInner<[T]>), p as pointer) as *ArcInner<[T]>;
    close arc_tail::<[std::mem::MaybeUninit<T>]>()(p, typeid([std::mem::MaybeUninit<T>]), &(*p).data as pointer);
    close arc_tail::<[T]>()(q, typeid([T]), &(*q).data as pointer);
    std::arc_init_slice_layout::<ArcInner<[std::mem::MaybeUninit<T>]>, ArcInner<[T]>, T>(p, &(*p).data, &(*q).data);
    close unique_heap_header::<[T]>(q, sp, wp);
}

pred_ctor arc_words<T>()(p: *ArcInner<T>, s: *std::sync::atomic::AtomicUsize, w: *std::sync::atomic::AtomicUsize) =
    s == &(*p).strong &*& w == &(*p).weak;
type_pred_def for<T> <ArcInner<T>>.arc_words = arc_words::<T>;

lem init_header_layout<T>(p: *ArcInner<std::mem::MaybeUninit<T>>, q: *ArcInner<T>)
    req p as pointer == q as pointer &*& struct_ArcInner_padding::<std::mem::MaybeUninit<T>>(p);
    ens struct_ArcInner_padding::<T>(q) &*& &(*p).strong == &(*q).strong &*& &(*p).weak == &(*q).weak &*&
        &(*p).data as pointer == &(*q).data as pointer &*& std::alloc::Layout::new::<ArcInner<std::mem::MaybeUninit<T>>>() == std::alloc::Layout::new::<ArcInner<T>>();
{
    close arc_words::<std::mem::MaybeUninit<T>>()(p, &(*p).strong, &(*p).weak);
    close arc_words::<T>()(q, &(*q).strong, &(*q).weak);
    close arc_tail::<std::mem::MaybeUninit<T>>()(p, typeid(std::mem::MaybeUninit<T>), &(*p).data as pointer);
    close arc_tail::<T>()(q, typeid(T), &(*q).data as pointer);
    std::arc_init_layout::<ArcInner<std::mem::MaybeUninit<T>>, ArcInner<T>, T>(p, q, &(*p).data, &(*q).data, &(*p).strong, &(*p).weak, &(*q).strong, &(*q).weak);
    close header_padding::<std::mem::MaybeUninit<T>>(p)();
    close arc_tail::<std::mem::MaybeUninit<T>>()(p, typeid(std::mem::MaybeUninit<T>), &(*p).data as pointer);
    std::arc_padding_bytes::<ArcInner<std::mem::MaybeUninit<T>>, std::mem::MaybeUninit<T>>(p, &(*p).data, true, 1);
    close arc_tail::<T>()(q, typeid(T), &(*q).data as pointer);
    std::arc_padding_bytes::<ArcInner<T>, T>(q, &(*q).data, false, 1);
    open header_padding::<T>(q)();
}

pred_ctor arc_exclusive_fields<T, A>(t: thread_id_t, l: *Arc<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>)() =
    struct_Arc_padding::<T, A>(l) &*& (*l).alloc |-> ?a &*& std::alloc::Allocator(t, a, ?id) &*& matching_allocator(ptr.as_ptr() as pointer, id) == true &*&
    <std::ptr::NonNull<ArcInner<T>>>.own(t, ptr) &*& owned_payload::<T>(t, ptr.as_ptr());

lem split_exclusive_arc<T: ?Sized, A>(k: lifetime_t, t: thread_id_t, l: *Arc<T, A>)
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, Arc_full_borrow_content::<T, A>(t, l), ?q) &*& *l |-> ?v &*& <Arc<T, A>>.own(t, v);
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, arc_pointer::<T, A>(l, v.ptr)) &*&
        full_borrow(k, arc_exclusive_fields::<T, A>(t, l, v.ptr));
{
    let whole = Arc_full_borrow_content::<T, A>(t, l);
    open <Arc<T, A>>.own(t, v);
    open_points_to(l);
    let field = arc_pointer::<T, A>(l, v.ptr);
    let rest = arc_exclusive_fields::<T, A>(t, l, v.ptr);
    close arc_pointer::<T, A>(l, v.ptr)();
    close arc_exclusive_fields::<T, A>(t, l, v.ptr)();
    close sep(field, rest)();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(field, rest), whole)() {
        open True();
        open sep(field, rest)();
        open arc_pointer::<T, A>(l, v.ptr)();
        open arc_exclusive_fields::<T, A>(t, l, v.ptr)();
        assert (*l).alloc |-> ?a;
        close <Arc<T, A>>.own(t, Arc::<T, A> { ptr: v.ptr, alloc: a });
        close Arc_full_borrow_content::<T, A>(t, l)();
    } {
        close True();
        close_full_borrow_strong_();
    }
    full_borrow_split(k, field, rest);
    full_borrow_into_frac(k, field);
}

lem Arc_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        <Arc<T0, A0>>.own(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        <Arc<T1, A1>>.own(t, Arc::<T1, A1> { ptr: upcast(v.ptr), alloc: upcast(v.alloc) });
{
    open <Arc<T0, A0>>.own(t, v);
    std::ptr::NonNull_upcast::<ArcInner<T0>, ArcInner<T1>>(v.ptr);
    std::alloc::Allocator_upcast::<A0, A1>(v.alloc);
    leak <std::ptr::NonNull<ArcInner<T0>>>.own(t, v.ptr);
    std::ptr::close_NonNull_own::<ArcInner<T1>>(t, upcast(v.ptr));
    open owned_payload::<T0>(t, v.ptr.as_ptr());
    open exists::<option<private_header>>(?state);
    match state {
        some(words) => { upcast_unpublished_payload::<T0, T1>(t, v.ptr.as_ptr(), words.sp, words.wp); }
        none => {
            open strong_handle::<T0>(v.ptr.as_ptr() as pointer, t);
            open exists::<header_ticket>(?h);
            close exists::<header_ticket>(h);
            upcast_heap_payload_view::<T0, T1>(t, v.ptr.as_ptr() as pointer, heap_payload_site(h));
            close strong_handle::<T1>(v.ptr.as_ptr() as pointer, t);
        }
    }
    close exists::<option<private_header>>(state);
    close owned_payload::<T1>(t, v.ptr.as_ptr() as *ArcInner<T1>);
    close <Arc<T1, A1>>.own(t, Arc::<T1, A1> { ptr: upcast(v.ptr), alloc: upcast(v.alloc) });
}

lem Arc_send<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*& is_Send(typeid(T)) == true &*& is_Sync(typeid(T)) == true &*&
        is_Send(typeid(A)) == true &*& is_Sync(typeid(A)) == true &*& <Arc<T, A>>.own(?t0, ?v);
    ens type_interp::<T>() &*& type_interp::<A>() &*& <Arc<T, A>>.own(t1, v);
{
    open <Arc<T, A>>.own(t0, v);
    std::alloc::Allocator_send(t1, v.alloc);
    open owned_payload::<T>(t0, v.ptr.as_ptr());
    open exists::<option<private_header>>(?state);
    match state {
        some(words) => { send_unpublished_payload::<T>(t0, t1, v.ptr.as_ptr(), words.sp, words.wp); }
        none => {
            open strong_handle::<T>(v.ptr.as_ptr() as pointer, t0);
            open exists::<header_ticket>(?h);
            transfer_static_creation(h, t0, t1);
            sync_heap_payload_view::<T>(t1, v.ptr.as_ptr() as pointer, heap_payload_site(h));
            close exists::<header_ticket>(h);
            close strong_handle::<T>(v.ptr.as_ptr() as pointer, t1);
        }
    }
    close exists::<option<private_header>>(state);
    close owned_payload::<T>(t1, v.ptr.as_ptr());
    leak <std::ptr::NonNull<ArcInner<T>>>.own(t0, v.ptr);
    std::ptr::close_NonNull_own(t1, v.ptr);
    close <Arc<T, A>>.own(t1, v);
}

pred_ctor arc_fields<T, A>(l: *Arc<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>)(;) =
    (*l).ptr |-> ptr &*& struct_Arc_padding::<T, A>(l);
pred_ctor clone_forwards_arc<T, A>()() = true;
type_pred_def for<T, A> <Arc<T, A>>.clone_forwards_arc = clone_forwards_arc::<T, A>;
pred_ctor arc_clone_post<T, A>()(k: lifetime_t, l: *Arc<T, A>, v: Arc<T, A>) =
    [_]frac_borrow(k, arc_fields::<T, A>(l, v.ptr));
type_pred_def for<T, A> <Arc<T, A>>.arc_clone_post = arc_clone_post::<T, A>;

pred<T, A> <Arc<T, A>>.share(k, t, l) =
    exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr) &*& exists::<header_ticket>(?h) &*&
    h != NoHeader &*& pointer_within_limits(ptr.as_ptr()) == true &*& ptr.as_ptr() as usize != 0 &*&
    [_]header_at(ptr.as_ptr() as pointer, h) &*& [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)) &*& [_]frac_borrow(k, held_count(h, true)) &*&
    pointer_within_limits(&(*l).alloc) == true &*&
    [_]frac_borrow(k, arc_fields::<T, A>(l, ptr)) &*& [_]std::alloc::Allocator_share(k, t, &(*l).alloc, ?id) &*& matching_allocator(ptr.as_ptr() as pointer, id) == true;

// Reading the header pointer borrows the handle's fields and keeps one
// counted strong handle live. It does not access the allocator field.
pred arc_receiver<T, A>(k: lifetime_t, t: thread_id_t, l: *Arc<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket) =
    h != NoHeader &*& strong_payload_live(h, k) == true &*& pointer_within_limits(ptr.as_ptr()) == true &*&
    ptr.as_ptr() as usize != 0 &*& [_]header_at(ptr.as_ptr() as pointer, h) &*&
    [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)) &*& [_]frac_borrow(k, held_count(h, true)) &*&
    [_]frac_borrow(k, arc_fields::<T, A>(l, ptr));

pred identified_arc_receiver<T, A>(k: lifetime_t, t: thread_id_t, l: *Arc<T, A>, p: std::ptr::NonNull<ArcInner<T>>, h: header_ticket) =
    [_]arc_receiver(k, t, l, p, h) &*& h != NoHeader &*& [_]header_at(p.as_ptr() as pointer, h) &*&
    [_]frac_borrow(k, held_count(h, true));

lem arc_shared_receiver<T: ?Sized, A>(k: lifetime_t, t: thread_id_t, l: *Arc<T, A>)
    req [_](<Arc<T, A>>.share)(k, t, l);
    ens [_]arc_receiver(k, t, l, ?ptr, ?h) &*& [_]identified_arc_receiver(k, t, l, ptr, h);
{
    open [_](<Arc<T, A>>.share)(k, t, l);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr);
    open [_]exists::<header_ticket>(?h);
    strong_borrow_lifetime(h, k);
    close arc_receiver(k, t, l, ptr, h);
    leak arc_receiver(k, t, l, ptr, h);
    close identified_arc_receiver(k, t, l, ptr, h);
    leak identified_arc_receiver(k, t, l, ptr, h);
}

lem arc_shared_allocator<T: ?Sized, A>(k: lifetime_t, t: thread_id_t, l: *Arc<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>, q: real)
    nonghost_callers_only
    req [_](<Arc<T, A>>.share)(k, t, l) &*& [_]frac_borrow(k, arc_fields::<T, A>(l, ptr)) &*& [q]lifetime_token(k);
    ens [q]lifetime_token(k) &*& matching_allocator(ptr.as_ptr() as pointer, std::alloc::standard_allocator_id::<A>()) == true;
{
    open [_](<Arc<T, A>>.share)(k, t, l);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?other);
    std::alloc::arc_allocator_share_id::<A>(&(*l).alloc);
    if ptr != other {
        let a = open_frac_borrow(k, arc_fields::<T, A>(l, ptr), q/2);
        let b = open_frac_borrow(k, arc_fields::<T, A>(l, other), q/2);
        open [a]arc_fields::<T, A>(l, ptr)();
        open [b]arc_fields::<T, A>(l, other)();
    }
}

lem Arc_share_mono<T, A>(k: lifetime_t, k1: lifetime_t, t: thread_id_t, l: *Arc<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& lifetime_inclusion(k1, k) == true &*& [_](<Arc<T, A>>.share)(k, t, l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_](<Arc<T, A>>.share)(k1, t, l);
{
    open [_](<Arc<T, A>>.share)(k, t, l);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr);
    open [_]exists::<header_ticket>(?h);
    frac_borrow_mono(k, k1, arc_fields::<T, A>(l, ptr));
    frac_borrow_mono(k, k1, held_count(h, true));
    std::alloc::Allocator_share_mono(k, k1, t, &(*l).alloc);
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(ptr);
    close (<Arc<T, A>>.share)(k1, t, l);
    leak (<Arc<T, A>>.share)(k1, t, l);
}

lem Arc_sync<T, A>(t1: thread_id_t)
    req type_interp::<T>() &*& type_interp::<A>() &*&
        is_Sync(typeid(Arc<T, A>)) == true &*& is_Sync(typeid(T)) == true &*& is_Sync(typeid(A)) == true &*& [_](<Arc<T, A>>.share)(?k, ?t, ?l);
    ens type_interp::<T>() &*& type_interp::<A>() &*& [_](<Arc<T, A>>.share)(k, t1, l);
{
    close sync_tail::<T, A>()(typeid(T));
    std::arc_sync_tail_send::<Arc<T, A>, T>();
    open [_](<Arc<T, A>>.share)(k, t, l);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr);
    open [_]exists::<header_ticket>(?h);
    std::alloc::Allocator_sync::<A>(t1);
    sync_heap_payload_view::<T>(t1, ptr.as_ptr() as pointer, heap_payload_site(h));
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(ptr);
    close (<Arc<T, A>>.share)(k, t1, l);
    leak (<Arc<T, A>>.share)(k, t1, l);
}

pred_ctor arc_owner_context<T>(ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket, t: thread_id_t)() =
    <std::ptr::NonNull<ArcInner<T>>>.own(t, ptr) &*& h != NoHeader &*&
    pointer_within_limits(ptr.as_ptr()) == true &*& ptr.as_ptr() as usize != 0 &*&
    [_]header_at(ptr.as_ptr() as pointer, h) &*& [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)) &*& owner_binding(h, t)() &*& static_creation(h, t);

pred registered_arc_owner<T, A>(t: thread_id_t, v: Arc<T, A>, h: header_ticket) =
    std::alloc::Allocator(t, v.alloc, ?aid) &*& matching_allocator(v.ptr.as_ptr() as pointer, aid) == true &*&
    arc_owner_context::<T>(v.ptr, h, t)() &*& held_count(h, true)();

lem into_arc_owner<T, A>(t: thread_id_t, v: Arc<T, A>, h: header_ticket)
    req registered_arc_owner(t, v, h);
    ens <Arc<T, A>>.own(t, v);
{
    open registered_arc_owner(t, v, h);
    open arc_owner_context::<T>(v.ptr, h, t)();
    close exists::<header_ticket>(h);
    close strong_handle::<T>(v.ptr.as_ptr() as pointer, t);
    published_owner::<T>(t, v.ptr.as_ptr());
    close <Arc<T, A>>.own(t, v);
}

pred arc_receiver_loan_end<T, A>(k: lifetime_t, t: thread_id_t, r: *Arc<T, A>, v: Arc<T, A>, f: real, h: header_ticket) =
    arc_owner_context::<T>(v.ptr, h, t)() &*&
    std::alloc::Allocator(t, v.alloc, ?id) &*& matching_allocator(v.ptr.as_ptr() as pointer, id) == true &*&
    borrow_end_token(k, held_count(h, true)) &*&
    borrow_end_token(k, scaledp(f, arc_fields::<T, A>(r, v.ptr))) &*& [f]((*r).alloc |-> v.alloc);

lem borrow_arc_receiver_fields<T: ?Sized, A>(k: lifetime_t, t: thread_id_t, r: *Arc<T, A>, h: header_ticket)
    nonghost_callers_only
    req [?f](*r |-> ?v) &*& arc_owner_context::<T>(v.ptr, h, t)() &*&
        held_count(h, true)() &*& std::alloc::Allocator(t, v.alloc, ?aid) &*& matching_allocator(v.ptr.as_ptr() as pointer, aid) == true;
    ens [_]arc_receiver(k, t, r, v.ptr, h) &*& [_]identified_arc_receiver(k, t, r, v.ptr, h) &*& arc_receiver_loan_end(k, t, r, v, f, h);
{
    open arc_owner_context::<T>(v.ptr, h, t)();
    close arc_owner_context::<T>(v.ptr, h, t)();
    open_points_to(r);
    close [f]arc_fields::<T, A>(r, v.ptr)();
    let fields = arc_fields::<T, A>(r, v.ptr);
    close scaledp(f, fields)();
    borrow(k, scaledp(f, fields));
    full_borrow_into_frac(k, scaledp(f, fields));
    frac_borrow_implies_scaled(k, f, fields);
    borrow(k, held_count(h, true));
    full_borrow_into_frac(k, held_count(h, true));
    strong_borrow_lifetime(h, k);
    close arc_receiver(k, t, r, v.ptr, h);
    leak arc_receiver(k, t, r, v.ptr, h);
    close identified_arc_receiver(k, t, r, v.ptr, h);
    leak identified_arc_receiver(k, t, r, v.ptr, h);
    close arc_receiver_loan_end(k, t, r, v, f, h);
}

lem borrow_arc_receiver<T: ?Sized, A>(k: lifetime_t, t: thread_id_t, r: *Arc<T, A>)
    nonghost_callers_only
    req [?f](*r |-> ?v) &*& <Arc<T, A>>.own(t, v);
    ens [_]arc_receiver(k, t, r, v.ptr, ?h) &*& [_]identified_arc_receiver(k, t, r, v.ptr, h) &*& arc_receiver_loan_end(k, t, r, v, f, h);
{
    open <Arc<T, A>>.own(t, v);
    publish_owner::<T>(t, v.ptr.as_ptr());
    open strong_handle::<T>(v.ptr.as_ptr() as pointer, t);
    open exists::<header_ticket>(?h);
    close arc_owner_context::<T>(v.ptr, h, t)();
    borrow_arc_receiver_fields(k, t, r, h);
}

lem restore_arc_receiver_parts<T: ?Sized, A>(k: lifetime_t, t: thread_id_t, r: *Arc<T, A>)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& arc_receiver_loan_end(k, t, r, ?v, ?f, ?h);
    ens [f](*r |-> v) &*& arc_owner_context::<T>(v.ptr, h, t)() &*& held_count(h, true)() &*& std::alloc::Allocator(t, v.alloc, ?aid) &*& matching_allocator(v.ptr.as_ptr() as pointer, aid) == true;
{
    open arc_receiver_loan_end(k, t, r, v, f, h);
    borrow_end(k, held_count(h, true));
    borrow_end(k, scaledp(f, arc_fields::<T, A>(r, v.ptr)));
    open scaledp(f, arc_fields::<T, A>(r, v.ptr))();
    open [f]arc_fields::<T, A>(r, v.ptr)();
    close_points_to(r, f);
}

lem restore_arc_receiver<T: ?Sized, A>(k: lifetime_t, t: thread_id_t, r: *Arc<T, A>)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& arc_receiver_loan_end(k, t, r, ?v, ?f, ?h);
    ens [f](*r |-> v) &*& <Arc<T, A>>.own(t, v);
{
    restore_arc_receiver_parts(k, t, r);
    open arc_owner_context::<T>(v.ptr, h, t)();
    close exists::<header_ticket>(h);
    close strong_handle::<T>(v.ptr.as_ptr() as pointer, t);
    published_owner::<T>(t, v.ptr.as_ptr());
    close <Arc<T, A>>.own(t, v);
}

pred local_arc_receiver_end<T, A>(k: lifetime_t, t: thread_id_t, l: *Arc<T, A>, r: *Arc<T, A>,
                                  v: Arc<T, A>, f: real, h: header_ticket) =
    arc_receiver_loan_end(k, t, r, v, f/2, h) &*& [f/2](*l |-> v) &*&
    ref_readonly_end_token(&(*r).alloc, &(*l).alloc, f/2) &*&
    ref_end_token(&(*r).ptr, &(*l).ptr, f/2) &*& ref_padding_end_token(r, l, f/2);

lem init_local_arc_receiver<T, A>(k: lifetime_t, t: thread_id_t, r: *Arc<T, A>) -> header_ticket
    nonghost_callers_only
    req ref_init_perm(r, ?l) &*& [?f](*l |-> ?v) &*& <Arc<T, A>>.own(t, v);
    ens ref_initialized(r) &*& [_]arc_receiver(k, t, r, v.ptr, result) &*&
        local_arc_receiver_end(k, t, l, r, v, f, result);
{
    open_points_to(l);
    open_ref_init_perm_Arc(r);
    std::ptr::init_ref_NonNull(&(*r).ptr, 1/2);
    init_ref_padding_Arc(r, 1/2);
    init_ref_readonly(&(*r).alloc, 1/2);
    close_ref_initialized_Arc(r);
    close_points_to(l, f/2);
    close_points_to(r, f/2);
    borrow_arc_receiver(k, t, r);
    assert arc_receiver_loan_end(k, t, r, v, f/2, ?h);
    close local_arc_receiver_end(k, t, l, r, v, f, h);
    return h;
}

lem end_local_arc_receiver<T, A>(k: lifetime_t, t: thread_id_t, r: *Arc<T, A>)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& ref_initialized(r) &*& local_arc_receiver_end(k, t, ?l, r, ?v, ?f, ?h);
    ens [f](*l |-> v) &*& arc_owner_context::<T>(v.ptr, h, t)() &*& held_count(h, true)() &*& std::alloc::Allocator(t, v.alloc, ?aid) &*& matching_allocator(v.ptr.as_ptr() as pointer, aid) == true;
{
    open local_arc_receiver_end(k, t, l, r, v, f, h);
    restore_arc_receiver_parts(k, t, r);
    open_points_to(l);
    open_points_to(r);
    open_ref_initialized_Arc(r);
    std::ptr::end_ref_NonNull(&(*r).ptr);
    end_ref_padding_Arc(r);
    end_ref_readonly(&(*r).alloc);
    close_points_to(l, f);
}

lem end_local_arc_fields<T, A>(k: lifetime_t, r: *Arc<T, A>, l: *Arc<T, A>, v: Arc<T, A>, f: real)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& ref_initialized(r) &*&
        borrow_end_token(k, scaledp(f/2, arc_fields::<T, A>(r, v.ptr))) &*& [f/2](*l |-> v) &*& [f/2]((*r).alloc |-> v.alloc) &*&
        ref_readonly_end_token(&(*r).alloc, &(*l).alloc, f/2) &*& ref_end_token(&(*r).ptr, &(*l).ptr, f/2) &*& ref_padding_end_token(r, l, f/2);
    ens [f](*l |-> v);
{
    borrow_end(k, scaledp(f/2, arc_fields::<T, A>(r, v.ptr)));
    open scaledp(f/2, arc_fields::<T, A>(r, v.ptr))();
    open [f/2]arc_fields::<T, A>(r, v.ptr)();
    open_points_to(l);
    open_ref_initialized_Arc(r);
    std::ptr::end_ref_NonNull(&(*r).ptr);
    end_ref_padding_Arc(r);
    end_ref_readonly(&(*r).alloc);
    close_points_to(l, f);
}

lem Arc_share_full<T, A>(k: lifetime_t, t: thread_id_t, l: *Arc<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        full_borrow(k, Arc_full_borrow_content::<T, A>(t, l)) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(MaskTop) &*&
        [q]lifetime_token(k) &*& [_](<Arc<T, A>>.share)(k, t, l);
{
    let whole = Arc_full_borrow_content::<T, A>(t, l);
    open_full_borrow_strong_m_(k, whole);
    open Arc_full_borrow_content::<T, A>(t, l)();
    assert *l |-> ?v;
    open <Arc<T, A>>.own(t, v);
    open owned_payload::<T>(t, v.ptr.as_ptr());
    open exists::<option<private_header>>(?state);
    match state {
        none => {}
        some(words) => {
            publish_unique_heap_m::<T>(t, v.ptr.as_ptr(), words.sp, words.wp);
        }
    }
    open strong_handle::<T>(v.ptr.as_ptr() as pointer, t);
    open exists::<header_ticket>(?h);
    assert std::alloc::Allocator(t, v.alloc, ?alloc_id);
    open_points_to(l);
    let layout = arc_fields::<T, A>(l, v.ptr);
    let counted = held_count(h, true);
    let allocator = std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
    close arc_fields::<T, A>(l, v.ptr)();
    std::alloc::close_Allocator_full_borrow_content_(t, &(*l).alloc);
    let parts = sep(allocator, sep(layout, counted));
    close sep(layout, counted)();
    close sep(allocator, sep(layout, counted))();
    close arc_owner_context::<T>(v.ptr, h, t)();
    produce_lem_ptr_chunk restore_full_borrow_(arc_owner_context::<T>(v.ptr, h, t), parts, whole)() {
        open arc_owner_context::<T>(v.ptr, h, t)();
        open sep(allocator, sep(layout, counted))();
        open sep(layout, counted)();
        open arc_fields::<T, A>(l, v.ptr)();
        std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, alloc_id);
        assert (*l).alloc |-> ?new_alloc;
        close exists::<header_ticket>(h);
        close strong_handle::<T>(v.ptr.as_ptr() as pointer, t);
        published_owner::<T>(t, v.ptr.as_ptr());
        close <Arc<T, A>>.own(t, Arc::<T, A> { ptr: v.ptr, alloc: new_alloc });
        close Arc_full_borrow_content::<T, A>(t, l)();
    } {
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, allocator, sep(layout, counted));
    full_borrow_split_m(k, layout, counted);
    full_borrow_into_frac_m(k, layout);
    full_borrow_into_frac_m(k, counted);
    std::alloc::share_Allocator_full_borrow_content_m(k, t, &(*l).alloc, alloc_id);
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(v.ptr);
    close (<Arc<T, A>>.share)(k, t, l);
    leak (<Arc<T, A>>.share)(k, t, l);
}

pred_ctor arc_handle_initialized<T, A>(p: *Arc<T, A>)(;) =
    ref_initialized(&(*p).ptr) &*& ref_padding_initialized(p);
pred_ctor arc_retag_context<T, A>(p: *Arc<T, A>, x: *Arc<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>, f: real)() =
    [f]arc_fields::<T, A>(x, ptr)() &*& ref_end_token(&(*p).ptr, &(*x).ptr, f) &*& ref_padding_end_token(p, x, f);

lem init_ref_Arc<T, A>(p: *Arc<T, A>)
    req type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& ref_init_perm(p, ?x) &*&
        [_](<Arc<T, A>>.share)(?k, ?t, x) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& type_interp::<A>() &*& atomic_mask(Nlft) &*& [q]lifetime_token(k) &*&
        [_](<Arc<T, A>>.share)(k, t, p) &*& [_]frac_borrow(k, ref_initialized_(p));
{
    open [_](<Arc<T, A>>.share)(k, t, x);
    open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr);
    open [_]exists::<header_ticket>(?h);
    open_ref_init_perm_Arc(p);
    ref_init_perm_inv::<A>();
    assert ref_origin(&(*p).alloc) == ref_origin(&(*x).alloc);
    assert pointer_within_limits(ref_origin(&(*x).alloc)) == true;
    assert pointer_within_limits(&(*p).alloc) == true;
    std::alloc::init_ref_Allocator_share_m(k, t, &(*p).alloc);
    let old = arc_fields::<T, A>(x, ptr);
    let tagged = arc_fields::<T, A>(p, ptr);
    let field_tags = arc_handle_initialized::<T, A>(p);
    open_frac_borrow_strong__m(k, old, q);
    open [?f]arc_fields::<T, A>(x, ptr)();
    std::ptr::init_ref_NonNull(&(*p).ptr, 1/2);
    init_ref_padding_Arc(p, 1/2);
    close [f/2]arc_fields::<T, A>(x, ptr)();
    close [f/2]arc_fields::<T, A>(p, ptr)();
    close arc_handle_initialized::<T, A>(p)();
    close arc_retag_context::<T, A>(p, x, ptr, f/2)();
    let contents = sep_(scaledp(f/2, tagged), field_tags);
    close scaledp(f/2, tagged)();
    close sep_(scaledp(f/2, tagged), field_tags)();
    produce_lem_ptr_chunk restore_frac_borrow(arc_retag_context::<T, A>(p, x, ptr, f/2), contents, f, old)() {
        open arc_retag_context::<T, A>(p, x, ptr, f/2)();
        open sep_(scaledp(f/2, tagged), field_tags)();
        open scaledp(f/2, tagged)();
        open arc_handle_initialized::<T, A>(p)();
        open [f/2]arc_fields::<T, A>(p, ptr)();
        std::ptr::end_ref_NonNull(&(*p).ptr);
        end_ref_padding_Arc(p);
        open [f/2]arc_fields::<T, A>(x, ptr)();
        close [f]arc_fields::<T, A>(x, ptr)();
    } {
        close_frac_borrow_strong__m();
    }
    full_borrow_into_frac_m(k, contents);
    frac_borrow_split(k, scaledp(f/2, tagged), field_tags);
    frac_borrow_implies_scaled(k, f/2, tagged);
    let alloc_tag = ref_initialized_(&(*p).alloc);
    let joined = sep_(alloc_tag, field_tags);
    frac_borrow_sep(k, alloc_tag, field_tags);
    produce_lem_ptr_chunk implies_frac(joined, ref_initialized_(p))() {
        open [?g]sep_(alloc_tag, field_tags)();
        open [g]ref_initialized_::<A>(&(*p).alloc)();
        open [g]arc_handle_initialized::<T, A>(p)();
        close_ref_initialized_Arc(p);
        close [g]ref_initialized_::<Arc<T, A>>(p)();
    } {
        produce_lem_ptr_chunk implies_frac(ref_initialized_(p), joined)() {
            open [?g]ref_initialized_::<Arc<T, A>>(p)();
            open_ref_initialized_Arc(p);
            close [g]arc_handle_initialized::<T, A>(p)();
            close [g]ref_initialized_::<A>(&(*p).alloc)();
            close [g]sep_(alloc_tag, field_tags)();
        } {
            frac_borrow_implies(k, joined, ref_initialized_(p));
        }
    }
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(ptr);
    close (<Arc<T, A>>.share)(k, t, p);
    leak (<Arc<T, A>>.share)(k, t, p);
}

pred<T> <ArcInner<T>>.own(t, v) =
    type_interp::<std::sync::atomic::AtomicUsize>() &*& type_interp::<std::sync::atomic::AtomicUsize>() &*&
    is_Send(typeid(std::sync::atomic::AtomicUsize)) == true &*&
    is_subtype_of::<std::sync::atomic::AtomicUsize, std::sync::atomic::AtomicUsize>() == true &*&
    <std::sync::atomic::AtomicUsize>.own(t, v.strong) &*&
    <std::sync::atomic::AtomicUsize>.own(t, v.weak) &*& <T>.own(t, v.data);

lem ArcInner_drop<T>()
    req <ArcInner<T>>.own(?t, ?v);
    ens <std::sync::atomic::AtomicUsize>.own(t, v.strong) &*& <std::sync::atomic::AtomicUsize>.own(t, v.weak) &*& <T>.own(t, v.data);
{
    open <ArcInner<T>>.own(t, v);
    leak type_interp::<std::sync::atomic::AtomicUsize>();
    leak type_interp::<std::sync::atomic::AtomicUsize>();
}

lem ArcInner_own_mono<T0, T1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& is_subtype_of::<T0, T1>() == true &*&
        <ArcInner<T0>>.own(?t, ?v);
    ens type_interp::<T0>() &*& type_interp::<T1>() &*&
        <ArcInner<T1>>.own(t, ArcInner::<T1> { strong: upcast(v.strong), weak: upcast(v.weak), data: upcast(v.data) });
{
    open <ArcInner<T0>>.own(t, v);
    own_mono::<std::sync::atomic::AtomicUsize, std::sync::atomic::AtomicUsize>(t, v.strong);
    own_mono::<std::sync::atomic::AtomicUsize, std::sync::atomic::AtomicUsize>(t, v.weak);
    own_mono::<T0, T1>(t, v.data);
    close <ArcInner<T1>>.own(t, ArcInner::<T1> { strong: upcast(v.strong), weak: upcast(v.weak), data: upcast(v.data) });
}

lem ArcInner_send<T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(T)) == true &*& <ArcInner<T>>.own(?t, ?v);
    ens type_interp::<T>() &*& <ArcInner<T>>.own(t1, v);
{
    open <ArcInner<T>>.own(t, v);
    Send::send::<std::sync::atomic::AtomicUsize>(t, t1, v.strong);
    Send::send::<std::sync::atomic::AtomicUsize>(t, t1, v.weak);
    Send::send::<T>(t, t1, v.data);
    close <ArcInner<T>>.own(t1, v);
}

lem ArcInner_share_full<T>(k: lifetime_t, t: thread_id_t, p: *ArcInner<T>)
    req type_interp::<T>() &*& atomic_mask(MaskTop) &*& full_borrow(k, ArcInner_full_borrow_content::<T>(t, p)) &*& [?q]lifetime_token(k);
    ens type_interp::<T>() &*& atomic_mask(MaskTop) &*& [q]lifetime_token(k) &*& [_](<ArcInner<T>>.share)(k, t, p);
{
    let whole = ArcInner_full_borrow_content::<T>(t, p);
    open_full_borrow_strong_m_(k, whole);
    open ArcInner_full_borrow_content::<T>(t, p)();
    assert *p |-> ?v;
    open <ArcInner<T>>.own(t, v);
    open_points_to(p);
    points_to_limits(&(*p).data);
    points_to_limits(&(*p).strong);
    points_to_limits(&(*p).weak);
    let a = (<std::sync::atomic::AtomicUsize>.full_borrow_content)(t, &(*p).strong);
    let b = (<std::sync::atomic::AtomicUsize>.full_borrow_content)(t, &(*p).weak);
    let c = (<T>.full_borrow_content)(t, &(*p).data);
    let d = header_padding::<T>(p);
    close_full_borrow_content(t, &(*p).strong);
    close_full_borrow_content(t, &(*p).weak);
    close_full_borrow_content(t, &(*p).data);
    close header_padding::<T>(p)();
    close sep(c, d)();
    close sep(b, sep(c, d))();
    close sep(a, sep(b, sep(c, d)))();
    produce_lem_ptr_chunk restore_full_borrow_(True, sep(a, sep(b, sep(c, d))), whole)() {
        open True();
        open sep(a, sep(b, sep(c, d)))();
        open sep(b, sep(c, d))();
        open sep(c, d)();
        open header_padding::<T>(p)();
        open_full_borrow_content(t, &(*p).strong);
        open_full_borrow_content(t, &(*p).weak);
        open_full_borrow_content(t, &(*p).data);
        close_points_to(p);
        assert *p |-> ?v1;
        std::sync::atomic::usize_type_interp();
        std::sync::atomic::usize_type_interp();
        close <ArcInner<T>>.own(t, v1);
        open_points_to(p);
        close ArcInner_full_borrow_content::<T>(t, p)();
    } {
        close True();
        close_full_borrow_strong_m_();
    }
    full_borrow_split_m(k, a, sep(b, sep(c, d)));
    full_borrow_split_m(k, b, sep(c, d));
    full_borrow_split_m(k, c, d);
    full_borrow_into_frac_m(k, d);
    share_full_borrow_m::<std::sync::atomic::AtomicUsize>(k, t, &(*p).strong);
    share_full_borrow_m::<std::sync::atomic::AtomicUsize>(k, t, &(*p).weak);
    share_full_borrow_m::<T>(k, t, &(*p).data);
    leak type_interp::<std::sync::atomic::AtomicUsize>();
    leak type_interp::<std::sync::atomic::AtomicUsize>();
    close (<ArcInner<T>>.share)(k, t, p);
    leak (<ArcInner<T>>.share)(k, t, p);
}

lem take_weak_lock(id: i32, phase: arc_phase, lease: i32, resource: pred(i32; usize), sid: i32, gen: usize,
                   weight: real, part: real, s: usize, w: usize)
    req phase_cell(id, phase, lease, ?old_part) &*& lock_deposit(phase, lease, old_part, resource, sid, gen) &*&
        [part]ticket(resource, sid, weight) &*& [part*weight]resource(sid, gen) &*& 0 < part &*& 0 < weight &*&
        (phase == ActiveShared || phase == ImmortalStatic) &*& observed_counts(phase, s, w) == some(pair(?strong, 1));
    ens phase_cell(id, WeakLocked(phase == ImmortalStatic), lease, part) &*&
        lock_deposit(WeakLocked(phase == ImmortalStatic), lease, part, resource, sid, gen) &*&
        [1/2]ghost_cell(lease, pair(weight, part)) &*& w == 0 &*&
        observed_counts(WeakLocked(phase == ImmortalStatic), s, w) == some(pair(strong, usize::MAX));
{
    open phase_cell(id, phase, lease, old_part);
    open lock_deposit(phase, lease, old_part, resource, sid, gen);
    assert [_]ghost_cell(id, pair(lease, ?phase_id));
    let locked = WeakLocked(phase == ImmortalStatic);
    ghost_cell_mutate(phase_id, prepublish_flag(locked));
    ghost_cell_mutate(lease, pair(weight, part));
    close exists::<real>(weight);
    close lock_deposit(locked, lease, part, resource, sid, gen);
    close phase_cell(id, locked, lease, part);
    if phase == ActiveShared {} else {}
}

lem release_weak_lock(id: i32, root: bool, lease: i32, resource: pred(i32; usize), sid: i32, gen: usize,
                      weight: real, part: real)
    req phase_cell(id, WeakLocked(root), lease, ?stored_part) &*&
        lock_deposit(WeakLocked(root), lease, stored_part, resource, sid, gen) &*& [1/2]ghost_cell(lease, pair(weight, part));
    ens phase_cell(id, if root { ImmortalStatic } else { ActiveShared }, lease, 1) &*&
        lock_deposit(if root { ImmortalStatic } else { ActiveShared }, lease, 1, resource, sid, gen) &*&
        [part]ticket(resource, sid, weight) &*& [part*weight]resource(sid, gen);
{
    if root {} else {}
    open phase_cell(id, WeakLocked(root), lease, stored_part);
    open lock_deposit(WeakLocked(root), lease, stored_part, resource, sid, gen);
    open exists::<real>(?f);
    merge_fractions ghost_cell::<pair<real, real>>(lease, _);
    ghost_cell_mutate(lease, pair::<real, real>(0, 0));
    assert [_]ghost_cell(id, pair(lease, ?phase_id));
    let phase = if root { ImmortalStatic } else { ActiveShared };
    ghost_cell_mutate(phase_id, prepublish_flag(phase));
    close lock_deposit(phase, lease, 1, resource, sid, gen);
    close phase_cell(id, phase, lease, 1);
}

lem locked_strong_has_peer(root: bool, lease: i32, part: real, b: arc_backing, id: i32, gen: usize, user: real)
    req lock_deposit(WeakLocked(root), lease, part, count_resource(b, true), id, gen) &*&
        counting(count_resource(b, true), id, ?s, gen) &*& 0 < s &*&
        ticket(count_resource(b, true), id, user) &*& [user](count_resource(b, true))(id, gen);
    ens lock_deposit(WeakLocked(root), lease, part, count_resource(b, true), id, gen) &*&
        counting(count_resource(b, true), id, s, gen) &*& 2 <= s &*&
        ticket(count_resource(b, true), id, user) &*& [user](count_resource(b, true))(id, gen);
{
    if s == 1 {
        destroy_ticket(count_resource(b, true), id);
        if root {} else {}
        open lock_deposit(WeakLocked(root), lease, part, count_resource(b, true), id, gen);
        open exists::<real>(?f);
        match b {
            HeapBacking(dk, end, shared, storage) => {
                open [part*f]std::sync::atomic::lifetime_handle(dk)(id, gen);
            }
            StaticBacking => {}
        }
        open [part*f]std::sync::atomic::handle_cell(id, gen);
        ghost_cell_fraction_info::<usize>(id);
        stop_counting(count_resource(b, true), id);
        match b {
            HeapBacking(dk, end, shared, storage) => { open std::sync::atomic::lifetime_handle(dk)(id, gen); }
            StaticBacking => {}
        }
        open std::sync::atomic::handle_cell(id, gen);
        merge_fractions ghost_cell::<usize>(id, _);
        ghost_cell_fraction_info::<usize>(id);
    }
}

pred_ctor input_payload<T>(t: thread_id_t, x: T)() = <T>.own(t, x);

// During the final move, the counters remain shared with Weak handles. The
// reader borrows the stable payload bytes and separately pins their owner.
pred_ctor retiring_header_read<T>()(k: lifetime_t, t: thread_id_t, p: *ArcInner<T>) =
    [_](<std::sync::atomic::AtomicUsize>.share)(k, t, &(*p).strong) &*&
    [_](<std::sync::atomic::AtomicUsize>.share)(k, t, &(*p).weak) &*&
    [_]frac_borrow(k, header_padding::<T>(p)) &*&
    exists::<T>(?v) &*& [_]frac_borrow(k, mk_points_to(&(*p).data, v)) &*&
    full_borrow(k, input_payload::<T>(t, v));
type_pred_def for<T> <ArcInner<T>>.arc_header_read = retiring_header_read::<T>;

lem charge_inner_allocation<T>(t: thread_id_t, v: ArcInner<T>)
    nonghost_callers_only
    req <std::sync::atomic::AtomicUsize>.own(t, v.strong) &*& <std::sync::atomic::AtomicUsize>.own(t, v.weak) &*&
        <T>.own(t, v.data) &*& is_Send(typeid(std::sync::atomic::AtomicUsize)) == true &*&
        is_subtype_of::<std::sync::atomic::AtomicUsize, std::sync::atomic::AtomicUsize>() == true;
    ens drop_perm::<ArcInner<T>>(true, input_payload::<ArcInner<T>>(t, v), t, v);
{
    produce_type_interp::<std::sync::atomic::AtomicUsize>();
    produce_type_interp::<std::sync::atomic::AtomicUsize>();
    close <ArcInner<T>>.own(t, v);
    close input_payload::<ArcInner<T>>(t, v)();
    produce_lem_ptr_chunk to_own<ArcInner<T>>(input_payload::<ArcInner<T>>(t, v), t, v)() {
        open input_payload::<ArcInner<T>>(t, v)();
    };
    close drop_perm::<ArcInner<T>>(true, input_payload::<ArcInner<T>>(t, v), t, v);
}

lem finish_inner_allocation<T>(t: thread_id_t, v: ArcInner<T>)
    req drop_perm::<ArcInner<T>>(true, input_payload::<ArcInner<T>>(t, v), t, v);
    ens <T>.own(t, v.data);
{
    open drop_perm::<ArcInner<T>>(true, input_payload::<ArcInner<T>>(t, v), t, v);
    leak is_to_own::<ArcInner<T>>(_, input_payload::<ArcInner<T>>(t, v), t, v);
    open input_payload::<ArcInner<T>>(t, v)();
    ArcInner_drop::<T>();
    leak <std::sync::atomic::AtomicUsize>.own(t, v.strong);
    leak <std::sync::atomic::AtomicUsize>.own(t, v.weak);
}

pred_ctor arc_payload<T>(t: thread_id_t, p: *T)() =
    pointer_within_limits(p) == true &*& *p |-> ?v &*& <T>.own(t, v);
pred_ctor payload_end<T>(dk: lifetime_t, t: thread_id_t, p: *T)() =
    pointer_within_limits(p) == true &*& borrow_end_token(dk, (<T>.full_borrow_content)(t, p));
lem share_heap_header<T, A>(t: thread_id_t, r: Arc<T, A>) -> header_ticket
    nonghost_callers_only
    req std::alloc::Allocator(t, r.alloc, ?aid) &*& *r.ptr.as_ptr() |-> ?inner &*&
        r.ptr.as_ptr() as usize != std::verifast::arc_static_constant().address &*&
        inner.strong.inner() == 1 &*& inner.weak.inner() == 1 &*& <T>.own(t, inner.data) &*&
        std::alloc::alloc_block_in(aid, r.ptr.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<T>>());
    ens registered_arc_owner(t, r, result);
{
    let p = r.ptr.as_ptr();
    std::ptr::NonNull_Sized_as_ptr(r.ptr);
    points_to_limits(p);
    open_points_to(p);
    points_to_limits(&(*p).strong);
    points_to_limits(&(*p).weak);
    close std::sync::atomic::word_at(&(*p).strong, 1, nil, True, nil);
    close exists::<list<std::sync::atomic::publication>>(nil);
    close exists::<pred()>(True);
    close std::sync::atomic::word(&(*p).strong, 1, nil);
    close std::sync::atomic::word_at(&(*p).weak, 1, nil, True, nil);
    close exists::<list<std::sync::atomic::publication>>(nil);
    close exists::<pred()>(True);
    close std::sync::atomic::word(&(*p).weak, 1, nil);
    let data = &(*p).data;
    points_to_limits(data);
    to_u8s_::<T>(data);
    from_u8s_::<T>(data);
    std::alloc::arc_block_in_not_static(p as *u8);
    std::alloc::arc_sized_layout::<ArcInner<T>>(p);
    let sp = &(*p).strong;
    let wp = &(*p).weak;
    let raw_pad = raw_header_padding::<T>(p);
    close header_padding::<T>(p)();
    close arc_tail::<T>()(p, typeid(T), data as pointer);
    std::arc_padding_bytes::<ArcInner<T>, T>(p, data, true, 1);
    produce_lem_ptr_chunk pack_header_bytes(p as pointer, sp, wp, std::cell_bytes::<T>(data), raw_pad)() {
        std::sync::atomic::retire_word(sp);
        std::sync::atomic::retire_word(wp);
        open std::vacant_bytes(data as pointer, std::mem::size_of_val(data))();
        from_u8s_::<T>(data);
        close arc_tail::<T>()(p, typeid(T), data as pointer);
        std::arc_padding_bytes::<ArcInner<T>, T>(p, data, false, 1);
        open header_padding::<T>(p)();
        open_struct(p as *ArcInner<T>);
    };
    weak_field_layout(p);
    close std::sync::atomic::abort_window(sp, 0);
    close std::sync::atomic::abort_window(wp, 0);
    close unique_heap_header::<T>(p, sp, wp);
    close_full_borrow_content::<T>(t, data);
    close unpublished_payload::<T>(t, p as pointer, sp, wp)();
    publish_unique_heap::<T>(t, p, sp, wp);
    open strong_handle::<T>(p as pointer, t);
    open exists::<header_ticket>(?h);
    std::ptr::close_NonNull_own(t, r.ptr);
    close arc_owner_context::<T>(r.ptr, h, t)();
    close registered_arc_owner(t, r, h);
    return h;
}

lem initialize_unique_box<T, A>(t: thread_id_t, r: UniqueArc<T, A>)
    nonghost_callers_only
    req std::alloc::Allocator(t, r.alloc, ?aid) &*& *r.ptr.as_ptr() |-> ?inner &*&
        inner.strong.inner() == 0 &*& inner.weak.inner() == 1 &*& <T>.own(t, inner.data) &*&
        std::alloc::alloc_block_in(aid, r.ptr.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<T>>());
    ens <UniqueArc<T, A>>.own(t, r);
{
    let p = r.ptr.as_ptr();
    std::ptr::NonNull_Sized_as_ptr(r.ptr);
    points_to_limits(p);
    open_points_to(p);
    points_to_limits(&(*p).strong);
    points_to_limits(&(*p).weak);
    close std::sync::atomic::word_at(&(*p).strong, 0, nil, True, nil);
    close exists::<list<std::sync::atomic::publication>>(nil);
    close exists::<pred()>(True);
    close std::sync::atomic::word(&(*p).strong, 0, nil);
    close std::sync::atomic::word_at(&(*p).weak, 1, nil, True, nil);
    close exists::<list<std::sync::atomic::publication>>(nil);
    close exists::<pred()>(True);
    close std::sync::atomic::word(&(*p).weak, 1, nil);
    let data = &(*p).data;
    points_to_limits(data);
    to_u8s_::<T>(data);
    from_u8s_::<T>(data);
    std::alloc::arc_block_in_not_static(p as *u8);
    std::alloc::arc_sized_layout::<ArcInner<T>>(p);
    let sp = &(*p).strong;
    let wp = &(*p).weak;
    let raw_pad = raw_header_padding::<T>(p);
    close header_padding::<T>(p)();
    close arc_tail::<T>()(p, typeid(T), data as pointer);
    std::arc_padding_bytes::<ArcInner<T>, T>(p, data, true, 1);
    produce_lem_ptr_chunk pack_header_bytes(p as pointer, sp, wp, std::cell_bytes::<T>(data), raw_pad)() {
        std::sync::atomic::retire_word(sp);
        std::sync::atomic::retire_word(wp);
        open std::vacant_bytes(data as pointer, std::mem::size_of_val(data))();
        from_u8s_::<T>(data);
        close arc_tail::<T>()(p, typeid(T), data as pointer);
        std::arc_padding_bytes::<ArcInner<T>, T>(p, data, false, 1);
        open header_padding::<T>(p)();
        open_struct(p as *ArcInner<T>);
    };
    weak_field_layout(p);
    close std::sync::atomic::abort_window(sp, 0);
    close std::sync::atomic::abort_window(wp, 0);
    let dk = begin_lifetime();
    produce_type_interp::<T>();
    std::make_cell_box::<T>(t, data);
    leak type_interp::<T>();
    let protected = (<T>.full_borrow_content)(t, data);
    close payload_converter::<T>(t, data as pointer, protected)();
    borrow(dk, raw_pad);
    full_borrow_into_frac(dk, raw_pad);
    let pad = header_padding::<T>(p);
    produce_lem_ptr_chunk implies_frac(raw_pad, pad)() {
        assert [?f]raw_pad();
        close arc_tail::<T>()(p, typeid(T), data as pointer);
        std::arc_padding_bytes::<ArcInner<T>, T>(p, data, false, f);
    } {
        produce_lem_ptr_chunk implies_frac(pad, raw_pad)() {
            assert [?f]pad();
            close arc_tail::<T>()(p, typeid(T), data as pointer);
            std::arc_padding_bytes::<ArcInner<T>, T>(p, data, true, f);
        } {
            frac_borrow_implies(dk, raw_pad, pad);
        }
    }
    let slot = create_ghost_cell(Occupied);
    let loan = PayloadBorrow(data as pointer, protected, payload_converter::<T>(t, data as pointer, protected),
        std::cell_bytes::<T>(data), raw_pad, slot, std::shared_at::<T>(dk, t, data));
    close payload_storage_slot(dk, loan, PrePublish, 0, 0);
    let block = heap_storage(p as pointer, sp, wp, loan);
    close heap_storage(p as pointer, sp, wp, loan)();
    let b = HeapBacking(dk, loan, payload_share::<T>(dk, t, data), block);
    close backing_resources(b, PrePublish, 0, 0);
    close counter_resources(b, 0, sp, wp, 0, 1);
    let h = register_builder_header::<T>(t, p, b, sp, wp);
    match h { NoHeader => {} HeaderTicket(s1, w1, state, sid, wid, gen, origin, root, backing, f) => {} }
    std::conditional_share_identity::<T>(dk, t, data);
    close heap_payload_view::<T>(t, p as pointer, heap_payload_site(h));
    leak heap_payload_view::<T>(t, p as pointer, heap_payload_site(h));
    close builder_details(t, p, h);
    close builder_context(t, p, h);
    close exists::<header_ticket>(h);
    close_full_borrow_content::<T>(t, data);
    close <UniqueArc<T, A>>.own(t, r);
}

lem share_new_global<T>(t: thread_id_t, r: Arc<T, std::alloc::Global>) -> header_ticket
    nonghost_callers_only
    req r.alloc == std::alloc::Global {} &*& *r.ptr.as_ptr() |-> ?inner &*&
        inner.strong.inner() == 1 &*& inner.weak.inner() == 1 &*& <T>.own(t, inner.data) &*&
        std::alloc::alloc_block(r.ptr.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<T>>());
    ens registered_arc_owner(t, r, result);
{
    std::ptr::NonNull_Sized_as_ptr(r.ptr);
    std::alloc::produce_Allocator_Global(t);
    std::alloc::arc_global_block_not_static(r.ptr.as_ptr() as *u8);
    std::alloc::arc_global_block(r.ptr.as_ptr() as *u8);
    return share_heap_header(t, r);
}

lem publish_heap_box_in<T, A>(t: thread_id_t, r: Arc<T, A>, aid: std::alloc::alloc_id_t) -> header_ticket
    nonghost_callers_only
    req std::alloc::Allocator(t, r.alloc, aid) &*&
        *r.ptr.as_ptr() |-> ?v &*& v.strong.inner() == 1 &*& v.weak.inner() == 1 &*&
        <T>.own(t, v.data) &*& std::alloc::alloc_block_in(aid, r.ptr.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<T>>());
    ens registered_arc_owner(t, r, result);
{
    std::ptr::NonNull_Sized_as_ptr(r.ptr);
    std::alloc::arc_block_in_not_static(r.ptr.as_ptr() as *u8);
    return share_heap_header(t, r);
}

pred fresh_arc<T, A>(t: thread_id_t, r: Arc<T, A>, data: T) =
    std::alloc::Allocator(t, r.alloc, ?aid) &*& *r.ptr.as_ptr() |-> ?inner &*&
    inner.strong.inner() == 1 &*& inner.weak.inner() == 1 &*& inner.data == data &*& <T>.own(t, data) &*&
    std::alloc::alloc_block_in(aid, r.ptr.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<T>>());

pred_ctor fresh_for_pin<T, A>()(t: thread_id_t, r: Arc<T, A>) =
    fresh_arc(t, r, ?data) &*& std::alloc::standard_allocator_id::<A>().lft == 'static;
type_pred_def for<T, A> <Arc<T, A>>.arc_fresh_for_pin = fresh_for_pin::<T, A>;

lem prepare_arc_pin<T, A>(t: thread_id_t, r: Arc<T, A>)
    req fresh_arc(t, r, ?data);
    ens fresh_for_pin::<T, A>()(t, r);
{
    open fresh_arc(t, r, data);
    std::alloc::Allocator_inv::<A>();
    std::alloc::arc_allocator_id(r.alloc);
    close fresh_arc(t, r, data);
    close fresh_for_pin::<T, A>()(t, r);
}

lem fresh_global_arc<T>(t: thread_id_t, r: Arc<T, std::alloc::Global>)
    req r.alloc == std::alloc::Global {} &*& *r.ptr.as_ptr() |-> ?inner &*&
        inner.strong.inner() == 1 &*& inner.weak.inner() == 1 &*& <T>.own(t, inner.data) &*&
        std::alloc::alloc_block(r.ptr.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<T>>());
    ens fresh_arc(t, r, inner.data);
{
    std::alloc::produce_Allocator_Global(t);
    std::alloc::arc_global_block(r.ptr.as_ptr() as *u8);
    close fresh_arc(t, r, inner.data);
}

// The standard existential records the return value, or none on unwind.
// Each successful safety adapter still consumes the ownership of its actual variant.
lem own_try_new<T, A>(t: thread_id_t, data: T)
    nonghost_callers_only
    req exists::<option<std::result::Result<Arc<T, A>, std::alloc::AllocError>>>(?out) &*&
        match out { none => true, some(r) => match r {
            Result::Ok(v) => fresh_arc(t, v, data), Result::Err(e) => <std::alloc::AllocError>.own(t, e) } };
    ens match out { none => true, some(r) => <std::result::Result<Arc<T, A>, std::alloc::AllocError>>.own(t, r) };
{
    open exists(out);
    match out {
        none => {}
        some(r) => {
            match r {
                Result::Ok(v) => {
                    open fresh_arc(t, v, data);
                    assert std::alloc::Allocator(t, v.alloc, ?aid);
                    let h = publish_heap_box_in(t, v, aid);
                    into_arc_owner(t, v, h);
                }
                Result::Err(e) => {}
            }
            close <std::result::Result<Arc<T, A>, std::alloc::AllocError>>.own(t, r);
        }
    }
}

lem own_alloc_result<V>(t: thread_id_t)
    req exists::<option<std::result::Result<V, std::alloc::AllocError>>>(?out) &*&
        match out { none => true, some(r) => match r {
            Result::Ok(v) => <V>.own(t, v), Result::Err(e) => <std::alloc::AllocError>.own(t, e) } };
    ens match out { none => true, some(r) => <std::result::Result<V, std::alloc::AllocError>>.own(t, r) };
{
    open exists(out);
    match out {
        none => {}
        some(r) => {
            match r { Result::Ok(p) => {} Result::Err(e) => {} }
            close <std::result::Result<V, std::alloc::AllocError>>.own(t, r);
        }
    }
}

pred_ctor retired_static_payload<T>(t: thread_id_t, p: *T)() = arc_payload::<T>(t, p)();

pred_ctor last_heap_strong(dk: lifetime_t, loan: payload_borrow, wid: i32, gen: i32)() =
    lifetime_token(dk) &*& borrow_end_token(dk, loan.content) &*& borrow_end_token(dk, loan.padding) &*& (loan.converter)() &*& exists::<real>(?f) &*& [1/2]ghost_cell(loan.slot, AwaitingBytes(f)) &*&
    [1/2]ticket(std::sync::atomic::handle_cell, wid, f) &*& [f/2]std::sync::atomic::handle_cell(wid, gen as usize);

lem retire_active_heap(dk: lifetime_t, end: payload_borrow, shared: pred(), storage: pred(),
                       state: i32, sid: i32, wid: i32, gen: i32, f: real)
    req phase_cell(state, ActiveShared, ?lease, ?q) &*&
        registered_strong(ActiveShared, HeapBacking(dk, end, shared, storage), sid, 1, gen as usize) &*&
        ticket(std::sync::atomic::lifetime_handle(dk), sid, f) &*& [f]std::sync::atomic::lifetime_handle(dk)(sid, gen as usize) &*&
        counting(std::sync::atomic::handle_cell, wid, ?w, gen as usize) &*&
        backing_resources(HeapBacking(dk, end, shared, storage), ActiveShared, wid, gen);
    ens phase_cell(state, PayloadExtracted, lease, q) &*&
        registered_strong(PayloadExtracted, HeapBacking(dk, end, shared, storage), sid, 0, gen as usize) &*&
        counting(std::sync::atomic::handle_cell, wid, w + 1, gen as usize) &*&
        backing_resources(HeapBacking(dk, end, shared, storage), PayloadExtracted, wid, gen) &*& last_heap_strong(dk, end, wid, gen)();
{
    let b = HeapBacking(dk, end, shared, storage);
    open phase_cell(state, ActiveShared, lease, q);
    assert [_]ghost_cell(state, pair(lease, ?phase_id));
    ghost_cell_mutate(phase_id, prepublish_flag(PayloadExtracted));
    close phase_cell(state, PayloadExtracted, lease, q);
    open registered_strong(ActiveShared, b, sid, 1, gen as usize);
    destroy_ticket(std::sync::atomic::lifetime_handle(dk), sid);
    stop_counting(std::sync::atomic::lifetime_handle(dk), sid);
    open std::sync::atomic::lifetime_handle(dk)(sid, gen as usize);
    close registered_strong(PayloadExtracted, b, sid, 0, gen as usize);
    open backing_resources(b, ActiveShared, wid, gen);
    open payload_storage_slot(dk, end, ActiveShared, wid, gen);
    merge_fractions ghost_cell::<storage_state>(end.slot, _);
    let weak = create_ticket(std::sync::atomic::handle_cell, wid);
    ghost_cell_mutate(end.slot, AwaitingBytes(weak));
    close payload_storage_slot(dk, end, PayloadExtracted, wid, gen);
    close backing_resources(b, PayloadExtracted, wid, gen);
    close exists::<real>(weak);
    close last_heap_strong(dk, end, wid, gen)();
}

fix strong_retirement(cas: bool, resource: pred()) -> std::sync::atomic::change {
    if cas { std::sync::atomic::TakeRetiring(resource) } else { std::sync::atomic::SubRetiring(True, resource) }
}

// An owned strong ticket excludes every zero-strong phase, including the
// interval between the last atomic decrement and the retiring thread's fence.
lem heap_strong_is_live(dk: lifetime_t, end: payload_borrow, shared: pred(), storage: pred(), phase: arc_phase, sid: i32, gen: usize, f: real)
    req registered_strong(phase, HeapBacking(dk, end, shared, storage), sid, ?s, gen) &*& 0 <= s &*&
        [f]std::sync::atomic::lifetime_handle(dk)(sid, gen);
    ens registered_strong(phase, HeapBacking(dk, end, shared, storage), sid, s, gen) &*& 0 < s &*&
        [f]std::sync::atomic::lifetime_handle(dk)(sid, gen);
{
    if s == 0 {
        open [f]std::sync::atomic::lifetime_handle(dk)(sid, gen);
        open [f]std::sync::atomic::handle_cell(sid, gen);
        ghost_cell_fraction_info::<usize>(sid);
        open registered_strong(phase, HeapBacking(dk, end, shared, storage), sid, 0, gen);
        if phase != PayloadExtracted && phase != PrePublish {
            stop_counting(std::sync::atomic::lifetime_handle(dk), sid);
            open std::sync::atomic::lifetime_handle(dk)(sid, gen);
        }
        open std::sync::atomic::handle_cell(sid, gen);
        merge_fractions ghost_cell::<usize>(sid, _);
        ghost_cell_fraction_info::<usize>(sid);
    }
}

pred_ctor take_owner_read<T>(t: thread_id_t, p: *ArcInner<T>, h: header_ticket, id: i32, restore: pred())() =
    type_interp::<T>() &*& heap_header(h) == true &*& p as usize != 0 &*& pointer_within_limits(p as *u8) == true &*&
    [_]header_at(p as pointer, h) &*& [_]heap_payload_view::<T>(t, p as pointer, heap_payload_site(h)) &*& held_count(h, true)() &*&
    owner_binding(h, t)() &*& static_creation(h, t) &*& owner_query(h, t, id, restore) &*&
    std::sync::atomic::query_read(some(id), t, ref_origin(&(*p).strong), 1) &*& std::sync::atomic::unlocked_read_thread(t, id, ref_origin(&(*p).strong), ref_origin(&(*p).weak)) &*&
    [_]std::sync::atomic::read_after_cas(t, ref_origin(&(*p).weak), 1, usize::MAX, ref_origin(&(*p).strong), some(id), 1);
pred_ctor private_payload<T>(t: thread_id_t, p: *ArcInner<T>, restore: pred())() =
    thread_token(t) &*& restore() &*& exists::<private_header>(?words) &*& unpublished_payload::<T>(t, p as pointer, words.sp, words.wp)();

// Close the old registration with zero tickets before ending its payload lifetime.
// The sole owner takes both physical words, including their modification histories.
lem unpublish_owner<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>, h: header_ticket, id: i32, restore: pred())
    nonghost_callers_only
    req take_owner_read::<T>(t, p, h, id, restore)();
    ens private_payload::<T>(t, p, restore)();
{
    let pre = take_owner_read::<T>(t, p, h, id, restore);
    let post = private_payload::<T>(t, p, restore);
    produce_lem_ptr_chunk atomic_block(pre, post)() {
        open take_owner_read::<T>(t, p, h, id, restore)();
        registered_counter_sites(p, h);
        open [_]header_at(p as pointer, h);
        open owner_query(h, t, id, restore);
        open static_creation(h, t);
        open owner_binding(h, t)();
        leak ghost_cell::<thread_id_t>(_, t);
        open held_count(h, true)();
        match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            match b { StaticBacking => {} HeapBacking(dk, loan, shared, storage) => {
                let space = ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b);
                open_atomic_space(MaskSingle(sp), space);
                open ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b)();
                assert phase_cell(state, ?phase, ?lease, ?part);
                assert registered_strong(phase, b, sid, ?s, ?generation);
                assert counting(std::sync::atomic::handle_cell, wid, ?w, generation);
                heap_strong_is_live(dk, loan, shared, storage, phase, sid, generation, f);
                match phase {
                    ActiveShared => {} WeakLocked(r) => {} PrePublish => {} TransientZero => {}
                    ImmortalStatic => {} Reclaimed => {} WeakSentinel => {} UninitOwned => {}
                    PayloadExtracted => { open registered_strong(phase, b, sid, s, generation); }
                }
                let weak = if phase == ActiveShared { w + 1 } else { usize::MAX };
                open counter_resources(b, gen, sp, wp, s, weak);
                open std::sync::atomic::word(sp, s, ?messages);
                open exists::<pred()>(?head);
                open exists::<list<std::sync::atomic::publication>>(?past);
                close held_count(h, true)();
                close exists::<header_ticket>(h);
                close registered_query_count(p as pointer, true, gen, ref_origin(sp), ref_origin(wp), held_count(h, true));
                std::sync::atomic::finish_owner_read(t, id, gen, sp, wp);
                open held_count(h, true)();
                leak std::sync::atomic::delivered(messages);
                close exists::<list<std::sync::atomic::publication>>(past);
                close exists::<pred()>(head);
                close std::sync::atomic::word(sp, 1, nil);

                open registered_strong(ActiveShared, b, sid, 1, generation);
                destroy_ticket(std::sync::atomic::lifetime_handle(dk), sid);
                stop_counting(std::sync::atomic::lifetime_handle(dk), sid);
                open std::sync::atomic::lifetime_handle(dk)(sid, generation);
                close registered_strong(PayloadExtracted, b, sid, 0, generation);
                open phase_cell(state, ActiveShared, lease, part);
                assert [_]ghost_cell(state, pair(lease, ?phase_id));
                ghost_cell_mutate(phase_id, prepublish_flag(PayloadExtracted));
                close phase_cell(state, PayloadExtracted, lease, part);
                open lock_deposit(ActiveShared, lease, part, count_resource(b, true), sid, generation);
                close lock_deposit(PayloadExtracted, lease, part, count_resource(b, true), sid, generation);
                open backing_resources(b, ActiveShared, wid, gen);
                open payload_storage_slot(dk, loan, ActiveShared, wid, gen);
                merge_fractions ghost_cell::<storage_state>(loan.slot, _);
                ghost_cell_mutate(loan.slot, Vacant);
                leak ghost_cell(loan.slot, Vacant);
                end_lifetime_m(dk);
                close retired_backing(b);
                close ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b)();
                close_atomic_space(MaskSingle(sp));

                borrow_end_m(dk, loan.content);
                borrow_end_m(dk, loan.padding);
                open [_]heap_payload_view::<T>(t, p as pointer, heap_payload_site(h));
                std::open_cell_box::<T>(t, t, &(*p).data);
                close_full_borrow_content::<T>(t, &(*p).data);
                leak (loan.converter)();
                open heap_storage(p as pointer, sp, wp, loan)();
                close unique_heap_header::<T>(p, sp, wp);
                close unpublished_payload::<T>(t, p as pointer, sp, wp)();
                close exists::<private_header>(PrivateHeader(sp, wp));
            } }
        } }
        leak type_interp::<T>();
        close private_payload::<T>(t, p, restore)();
    } {
        perform_atomically();
    }
}

pred_ctor arc_borrow_fields<T, A>(t: thread_id_t, l: *Arc<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>)() =
    struct_Arc_padding::<T, A>(l) &*& (*l).alloc |-> ?a &*& std::alloc::Allocator(t, a, ?aid) &*&
    matching_allocator(ptr.as_ptr() as pointer, aid) == true &*& <std::ptr::NonNull<ArcInner<T>>>.own(t, ptr);

lem lend_arc_payload<T: ?Sized, A>(k: lifetime_t, t: thread_id_t, l: *Arc<T, A>, words: private_header)
    nonghost_callers_only
    req close_full_borrow_token_strong_(k, Arc_full_borrow_content::<T, A>(t, l), ?q) &*& *l |-> ?v &*&
        std::alloc::Allocator(t, v.alloc, ?aid) &*& matching_allocator(v.ptr.as_ptr() as pointer, aid) == true &*&
        <std::ptr::NonNull<ArcInner<T>>>.own(t, v.ptr) &*& unpublished_payload::<T>(t, v.ptr.as_ptr() as pointer, words.sp, words.wp)();
    ens [q]lifetime_token(k) &*& [_]frac_borrow(k, arc_pointer::<T, A>(l, v.ptr)) &*&
        full_borrow(k, (<T>.full_borrow_content)(t, &(*v.ptr.as_ptr()).data));
{
    let p = v.ptr.as_ptr();
    let field = arc_pointer::<T, A>(l, v.ptr);
    let payload = unpublished_payload::<T>(t, p as pointer, words.sp, words.wp);
    let fields = arc_borrow_fields::<T, A>(t, l, v.ptr);
    let whole = Arc_full_borrow_content::<T, A>(t, l);
    open_points_to(l);
    close arc_pointer::<T, A>(l, v.ptr)();
    close arc_borrow_fields::<T, A>(t, l, v.ptr)();
    close sep(field, payload)();
    produce_lem_ptr_chunk restore_full_borrow_(fields, sep(field, payload), whole)() {
        open arc_borrow_fields::<T, A>(t, l, v.ptr)();
        open sep(field, payload)();
        open arc_pointer::<T, A>(l, v.ptr)();
        assert (*l).alloc |-> ?a;
        close exists::<option<private_header>>(some(words));
        close owned_payload::<T>(t, p);
        close <Arc<T, A>>.own(t, Arc::<T, A> { ptr: v.ptr, alloc: a });
        close Arc_full_borrow_content::<T, A>(t, l)();
    } { close_full_borrow_strong_(); }
    full_borrow_split(k, field, payload);
    full_borrow_into_frac(k, field);
    let tail = (<T>.full_borrow_content)(t, &(*p).data);
    let pre = sep(full_borrow_(k, payload), lifetime_token_(q, k));
    let post = sep(full_borrow_(k, tail), lifetime_token_(q, k));
    produce_lem_ptr_chunk atomic_block(pre, post)() {
        open sep(full_borrow_(k, payload), lifetime_token_(q, k))();
        open full_borrow_(k, payload)();
        open lifetime_token_(q, k)();
        lend_unpublished_payload::<T>(k, t, p, words.sp, words.wp);
        close lifetime_token_(q, k)();
        close full_borrow_(k, tail)();
        close sep(full_borrow_(k, tail), lifetime_token_(q, k))();
    } {
        close full_borrow_(k, payload)();
        close lifetime_token_(q, k)();
        close sep(full_borrow_(k, payload), lifetime_token_(q, k))();
        perform_atomically();
    }
    open sep(full_borrow_(k, tail), lifetime_token_(q, k))();
    open full_borrow_(k, tail)();
    open lifetime_token_(q, k)();
}
lem prepare_payload_take<T>(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, data: *T)
    req std::sync::atomic::is_counter_ghop(?op, ?site, std::sync::atomic::TakeRetiring(retired_static_payload::<T>(t, data)),
            ?ns, ?space_inv, ?input, ?out, ?claim) &*& ref_origin(site) == ref_origin(tag) &*&
        [_]atomic_space(ns, space_inv) &*& std::sync::atomic::tickets(input);
    ens std::sync::atomic::before(t, tag, std::sync::atomic::TakeRetiring(retired_static_payload::<T>(t, data)), out, claim);
{
    close std::sync::atomic::before(t, tag, std::sync::atomic::TakeRetiring(retired_static_payload::<T>(t, data)), out, claim);
}

fix keep_tickets(xs: list<std::sync::atomic::ticket>, r: std::sync::atomic::reply) -> list<std::sync::atomic::ticket> { xs }
fix static_take_misses(v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool {
    1 < v && r == std::sync::atomic::Miss(v)
}

fix static_drop_has_peer(v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool {
    1 < v && r == std::sync::atomic::Wrote(v)
}

fix strong_predecessor(v: usize, ms: list<pred()>, r: std::sync::atomic::reply) -> bool {
    r == std::sync::atomic::Miss(v) || r == std::sync::atomic::Wrote(v)
}

fix downgrade_change(observe: bool, expected: usize) -> std::sync::atomic::change {
    if observe { std::sync::atomic::Observe } else { std::sync::atomic::CasAcquire(expected, expected + 1, true) }
}

fix downgrade_tickets(part: std::sync::atomic::ticket, weak: std::sync::atomic::ticket, r: std::sync::atomic::reply) -> list<std::sync::atomic::ticket> {
    cons(part, match r { Wrote(n) => cons(weak, nil), Miss(n) => nil, Read(n) => nil })
}

lem prepare_downgrade(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, origin: thread_id_t, root: bool, b: arc_backing, f: real, part: real, observe: bool, expected: usize)
    nonghost_callers_only
    req ref_origin(wp) == ref_origin(tag) &*& 0 < f &*& 0 < part &*&
        (observe || expected <= isize::MAX) &*& [_]atomic_space(MaskSingle(sp), ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)) &*&
        [part]held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f), true)();
    ens std::sync::atomic::before(t, tag, downgrade_change(observe, expected),
            (downgrade_tickets)(std::sync::atomic::CountPart(counted_lifetime(b), sid, f, gen as usize, part),
                std::sync::atomic::NewWeak(wid, gen as usize)), std::sync::atomic::bounded_observation);
{
    let space = ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b);
    let strong = std::sync::atomic::CountPart(counted_lifetime(b), sid, f, gen as usize, part);
    let weak = std::sync::atomic::NewWeak(wid, gen as usize);
    let update = downgrade_change(observe, expected);
    let out = (downgrade_tickets)(strong, weak);
    produce_lem_ptr_chunk std::sync::atomic::counter_ghop(wp, update, MaskSingle(sp), space, cons(strong, nil), out, std::sync::atomic::bounded_observation)() {
        open std::sync::atomic::tickets(cons(strong, nil));
        open_atomic_space(MaskSingle(sp), space);
        open ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
        assert registered_strong(?phase, b, sid, ?s, ?generation);
        assert counting(std::sync::atomic::handle_cell, wid, ?w, generation);
        match b {
            HeapBacking(dk, end, shared, storage) => {
                heap_strong_is_live(dk, end, shared, storage, phase, sid, generation, part*f);
                if phase == PayloadExtracted { open registered_strong(phase, b, sid, s, generation); }
            }
            StaticBacking => {}
        }
        let unlocked = if root { ImmortalStatic } else { ActiveShared };
        match phase {
            ActiveShared => {} ImmortalStatic => {} WeakLocked(r) => {}
            PrePublish => {} TransientZero => {} UninitOwned => {} PayloadExtracted => {} WeakSentinel => {} Reclaimed => {}
        }
        let old = if phase == unlocked { w + 1 } else { usize::MAX };
        open counter_resources(b, gen, sp, wp, s, old);
        assert std::sync::atomic::is_counter_op(?op, ?writer, wp, update, _, _);
        if observe {} else {}
        close std::sync::atomic::history_word(wp, _, _, none);
        op(none);
        open std::sync::atomic::changed(wp, update, old, _, ?r);
        match r {
            Wrote(n) => {
                assert phase == unlocked;
                let fresh = create_ticket(std::sync::atomic::handle_cell, wid);
                close exists::<real>(fresh);
                close std::sync::atomic::tickets(cons(weak, nil));
                close counter_resources(b, gen, sp, wp, s, old + 1);
            }
            Miss(n) => { close counter_resources(b, gen, sp, wp, s, old); }
            Read(n) => { close counter_resources(b, gen, sp, wp, s, old); }
        }
        close ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
        close_atomic_space(MaskSingle(sp));
        close std::sync::atomic::tickets(out(r));
    };
    open [part]held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f), true)();
    match b { HeapBacking(dk, end, shared, storage) => {} StaticBacking => {} }
    close std::sync::atomic::tickets(nil);
    close std::sync::atomic::tickets(cons(strong, nil));
    close std::sync::atomic::before(t, tag, update, out, std::sync::atomic::bounded_observation);
}

fix downgrade_output(h: header_ticket, q: real) -> fix(std::sync::atomic::reply, list<std::sync::atomic::ticket>) {
    match h {
        NoHeader => std::sync::atomic::no_tickets,
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
            (downgrade_tickets)(std::sync::atomic::CountPart(counted_lifetime(b), sid, f, gen as usize, q), std::sync::atomic::NewWeak(wid, gen as usize))
    }
}

lem begin_downgrade_attempt(t: thread_id_t, p: pointer, h: header_ticket, tag: *std::sync::atomic::AtomicUsize, q: real, observe: bool, n: usize)
    nonghost_callers_only
    req [_]header_at(p, h) &*& count_site(h, false, tag) == true &*& [q]held_count(h, true)() &*& 0 < q &*& (observe || n <= isize::MAX);
    ens std::sync::atomic::before(t, tag, downgrade_change(observe, n), downgrade_output(h, q), std::sync::atomic::bounded_observation);
{
    open [_]header_at(p, h);
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            prepare_downgrade(t, tag, p, sp, wp, state, sid, wid, gen, origin, root, b, f, q, observe, n);
        }
    }
}

lem finish_downgrade_attempt(t: thread_id_t, p: pointer, h: header_ticket, tag: *std::sync::atomic::AtomicUsize, q: real,
        observe: bool, n: usize, r: std::sync::atomic::reply)
    req [_]header_at(p, h) &*& h != NoHeader &*&
        std::sync::atomic::after(t, tag, downgrade_change(observe, n), r, downgrade_output(h, q), std::sync::atomic::bounded_observation);
    ens [q]held_count(h, true)() &*& std::sync::atomic::bounded_reply(r) == true &*& match r {
        Read(v) => true, Miss(v) => true, Wrote(v) => exists::<header_ticket>(?new_h) &*&
            heap_payload_site(new_h) == heap_payload_site(h) &*& [_]header_at(p, new_h) &*& held_count(new_h, false)() &*& owner_binding(new_h, t)()
    };
{
    open std::sync::atomic::after(_, _, _, _, _, _);
    open exists::<usize>(?old);
    open exists::<list<pred()>>(_);
    open [_]header_at(p, h);
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            let strong = std::sync::atomic::CountPart(counted_lifetime(b), sid, f, gen as usize, q);
            let weak = std::sync::atomic::NewWeak(wid, gen as usize);
            match r {
                Read(v) => { open std::sync::atomic::tickets(cons(strong, nil)); }
                Miss(v) => { open std::sync::atomic::tickets(cons(strong, nil)); }
                Wrote(v) => {
                    open std::sync::atomic::tickets(cons(strong, cons(weak, nil)));
                    open std::sync::atomic::tickets(cons(weak, nil));
                    open exists::<real>(?fresh);
                    let new_h = HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, fresh);
                    match b { HeapBacking(dk, end, shared, storage) => {} StaticBacking => {} }
                    close held_count(new_h, false)();
                    close header_at(p, new_h);
                    leak header_at(p, new_h);
                    create_ghost_cell(t);
                    close owner_binding(new_h, t)();
                    close exists::<header_ticket>(new_h);
                    if observe {} else if r == std::sync::atomic::Wrote(old) { leak std::sync::atomic::delivered(_); }
                }
            }
            open std::sync::atomic::tickets(nil);
            match b { HeapBacking(dk, end, shared, storage) => {} StaticBacking => {} }
            close [q]held_count(h, true)();
        }
    }
}

lem prepare_weak_lock(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, origin: thread_id_t, root: bool, b: arc_backing, lease: i32, f: real, part: real)
    nonghost_callers_only
    req ref_origin(wp) == ref_origin(tag) &*& 0 < f &*& 0 < part &*&
        [_]ghost_cell::<pair<i32, i32>>(state, pair(lease, ?phase_id)) &*&
        [_]atomic_space(MaskSingle(sp), ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)) &*&
        [part]held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f), true)();
    ens std::sync::atomic::before(t, tag, std::sync::atomic::CasAcquire(1, usize::MAX, false),
            (std::sync::atomic::lock_result)(std::sync::atomic::CountPart(counted_lifetime(b), sid, f, gen as usize, part),
                std::sync::atomic::LockReceipt(lease, f, part)), strong_predecessor);
{
    let space = ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b);
    let share = std::sync::atomic::CountPart(counted_lifetime(b), sid, f, gen as usize, part);
    let receipt = std::sync::atomic::LockReceipt(lease, f, part);
    let lock = std::sync::atomic::CasAcquire(1, usize::MAX, false);
    let output = (std::sync::atomic::lock_result)(share, receipt);
    let name = std::sync::atomic::LockName(state, lease, phase_id);
    let input = cons(share, cons(name, nil));
    produce_lem_ptr_chunk std::sync::atomic::counter_ghop(wp, lock, MaskSingle(sp), space, input, output, strong_predecessor)() {
        open std::sync::atomic::tickets(input);
        open std::sync::atomic::tickets(cons(name, nil));
        open_atomic_space(MaskSingle(sp), space);
        open ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
        assert registered_strong(?phase, b, sid, ?s, ?generation);
        assert counting(std::sync::atomic::handle_cell, wid, ?w, generation);
        assert phase_cell(state, phase, ?registered_lease, ?q);
        open phase_cell(state, phase, registered_lease, q);
        merge_fractions ghost_cell::<pair<i32, i32>>(state, _);
        close phase_cell(state, phase, lease, q);
        match b {
            HeapBacking(dk, end, shared, storage) => {
                heap_strong_is_live(dk, end, shared, storage, phase, sid, generation, part*f);
                if phase == PayloadExtracted { open registered_strong(phase, b, sid, s, generation); }
            }
            StaticBacking => {}
        }
        let unlocked = if root { ImmortalStatic } else { ActiveShared };
        match phase {
            ActiveShared => {} ImmortalStatic => {} WeakLocked(r) => {}
            UninitOwned => {} PrePublish => {} TransientZero => {} Reclaimed => {} WeakSentinel => {} PayloadExtracted => {}
        }
        let weak = if phase == unlocked { w + 1 } else { usize::MAX };
        open counter_resources(b, gen, sp, wp, s, weak);
        assert std::sync::atomic::is_counter_op(?op, ?writer, wp, lock, _, _);
        close std::sync::atomic::history_word(wp, _, _, none);
        op(none);
        open std::sync::atomic::changed(wp, lock, weak, _, ?r);
        if r == std::sync::atomic::Wrote(weak) {
            take_weak_lock(state, phase, lease, count_resource(b, true), sid, generation, f, part, if root { s - 1 } else { s }, w);
            open registered_strong(phase, b, sid, s, generation);
            close registered_strong(WeakLocked(root), b, sid, s, generation);
            open backing_resources(b, phase, wid, gen);
            match b { StaticBacking => {} HeapBacking(dk, loan, shared, storage) => {
                open payload_storage_slot(dk, loan, phase, wid, gen);
                merge_fractions ghost_cell::<storage_state>(loan.slot, _);
                close payload_storage_slot(dk, loan, WeakLocked(root), wid, gen);
            } }
            close backing_resources(b, WeakLocked(root), wid, gen);
            close counter_resources(b, gen, sp, wp, s, usize::MAX);
            close std::sync::atomic::tickets(cons(receipt, nil));
        } else {
            close counter_resources(b, gen, sp, wp, s, weak);
            close std::sync::atomic::tickets(cons(share, nil));
        }
        close ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
        close_atomic_space(MaskSingle(sp));
    };
    open [part]held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f), true)();
    match b { HeapBacking(dk, end, shared, storage) => {} StaticBacking => {} }
    close std::sync::atomic::tickets(nil);
    close std::sync::atomic::tickets(cons(name, nil));
    close std::sync::atomic::tickets(input);
    close std::sync::atomic::before(t, tag, lock, output, strong_predecessor);
}

lem identify_locked_phase(state: i32, phase: arc_phase, actual: i32, lease: i32, q: real,
        resource: pred(i32; usize), sid: i32, gen: usize, weight: real, part: real)
    req phase_cell(state, phase, actual, q) &*& [_]ghost_cell::<pair<i32, i32>>(state, pair(lease, ?phase_id)) &*&
        lock_deposit(phase, actual, q, resource, sid, gen) &*& [1/2]ghost_cell(lease, pair(weight, part)) &*& 0 < weight;
    ens phase_cell(state, phase, actual, q) &*& actual == lease &*&
        lock_deposit(phase, actual, q, resource, sid, gen) &*& [1/2]ghost_cell(lease, pair(weight, part)) &*&
        (phase == WeakLocked(true) || phase == WeakLocked(false));
{
    open phase_cell(state, phase, actual, q);
    merge_fractions ghost_cell::<pair<i32, i32>>(state, _);
    close phase_cell(state, phase, actual, q);
    if phase != WeakLocked(true) && phase != WeakLocked(false) {
        open lock_deposit(phase, actual, q, resource, sid, gen);
        merge_fractions ghost_cell::<pair<real, real>>(lease, _);
    }
}

lem prepare_locked_load(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, origin: thread_id_t, root: bool, b: arc_backing, lease: i32, f: real, part: real, query: option<i32>)
    nonghost_callers_only
    req std::sync::atomic::query_start(query) &*& [_]query_for(query, HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f)) &*& ref_origin(tag) == ref_origin(sp) &*& 0 < f &*&
        [_]ghost_cell::<pair<i32, i32>>(state, pair(lease, ?phase_id)) &*& [1/2]ghost_cell(lease, pair(f, part)) &*&
        [_]atomic_space(MaskSingle(sp), ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)) &*&
        [_]std::sync::atomic::cas_succeeded(t, ref_origin(wp), 1, usize::MAX);
    ens std::sync::atomic::before(t, tag, std::sync::atomic::ObserveAfterCas(ref_origin(wp), 1, usize::MAX, t, query),
            (std::sync::atomic::read_tickets)(query, t, ref_origin(sp), std::sync::atomic::LockReceipt(lease, f, part)), std::sync::atomic::observation);
{
    let space = ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b);
    let receipt = std::sync::atomic::LockReceipt(lease, f, part);
    let name = std::sync::atomic::LockName(state, lease, phase_id);
    open [_]query_for(query, HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f));
    let input = cons(std::sync::atomic::StartRead(query, gen, ref_origin(sp), root), cons(name, cons(receipt, nil)));
    let output = (std::sync::atomic::read_tickets)(query, t, ref_origin(sp), receipt);
    let observe = std::sync::atomic::ObserveAfterCas(ref_origin(wp), 1, usize::MAX, t, query);
    produce_lem_ptr_chunk std::sync::atomic::publication_ghop(t, sp, observe, MaskSingle(sp), space, input, output, std::sync::atomic::observation)() {
        open std::sync::atomic::tickets(input);
        open std::sync::atomic::tickets(cons(name, cons(receipt, nil)));
        open std::sync::atomic::tickets(cons(receipt, nil));
        open_atomic_space(MaskSingle(sp), space);
        open ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
        assert phase_cell(state, ?phase, ?actual, ?q);
        assert registered_strong(phase, b, sid, ?s, ?generation);
        identify_locked_phase(state, phase, actual, lease, q, count_resource(b, true), sid, generation, f, part);
        if root {} else {}
        match b { HeapBacking(dk, end, shared, storage) => {} StaticBacking => {} }
        open counter_resources(b, gen, sp, wp, s, usize::MAX);
        let era = if root { some(gen) } else { none };
        if root { open static_word(gen, sp, s); } else {
            open std::sync::atomic::word(sp, s, _);
            open exists::<pred()>(_);
            open exists::<list<std::sync::atomic::publication>>(_);
            close std::sync::atomic::word_at_era(none, sp, s, _, _, _);
        }
        assert std::sync::atomic::word_at_era(era, sp, s, ?messages, ?head, ?past);
        assert std::sync::atomic::is_publication_op(?op, t, sp, observe, _, ?Q);
        let history = cons(std::sync::atomic::Publication(s, head), past);
        open std::sync::atomic::query_start(query);
        match query {
            none => {
                close std::sync::atomic::preceding_write(era, sp, none);
                op(era, none);
            }
            some(id) => {
                open std::sync::atomic::query_pin(query);
                open [_]std::sync::atomic::query_word(query, gen, ref_origin(sp), root);
                merge_fractions std::sync::atomic::query_descriptor(id, _, _);
                assert [_]std::sync::atomic::query_descriptor(id, ?slot, ?window);
                open std::sync::atomic::window_pin(window);
                match window {
                    none => {
                        close std::sync::atomic::preceding_write(era, sp, none);
                        op(era, none);
                    }
                    some(w) => {
                        merge_fractions ghost_cell::<pair<i32, i32>>(gen, _);
                        counting_match_fraction(std::sync::atomic::epoch_floor, w.epoch);
                        let stamp = some(pair(w.observer, w.birth));
                        close std::sync::atomic::preceding_write(era, sp, stamp);
                        op(era, stamp);
                    }
                }
                close std::sync::atomic::window_pin(window);
                close std::sync::atomic::query_pin(query);
                assert Q(s, cons(?view, nil), std::sync::atomic::Read(?n));
                ghost_cell_mutate(slot, some(std::sync::atomic::ReadSample(ref_origin(sp), history, std::sync::atomic::Publication(n, view))));
            }
        }
        assert Q(s, cons(?acquired, nil), std::sync::atomic::Read(?n));
        close std::sync::atomic::query_read(query, t, ref_origin(sp), n);
        if root { close static_word(gen, sp, s); } else {
            open std::sync::atomic::word_at_era(none, sp, s, messages, head, past);
            close exists::<list<std::sync::atomic::publication>>(past);
            close exists::<pred()>(head);
            close std::sync::atomic::word(sp, s, messages);
        }
        close counter_resources(b, gen, sp, wp, s, usize::MAX);
        close ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
        close_atomic_space(MaskSingle(sp));
        close std::sync::atomic::tickets(cons(receipt, nil));
        close std::sync::atomic::tickets(cons(std::sync::atomic::EndRead(query, t, ref_origin(sp), n), cons(receipt, nil)));
    };
    close std::sync::atomic::tickets(nil);
    close std::sync::atomic::tickets(cons(receipt, nil));
    close std::sync::atomic::tickets(cons(name, cons(receipt, nil)));
    close std::sync::atomic::tickets(input);
    close std::sync::atomic::before(t, tag, observe, output, std::sync::atomic::observation);
}

pred_ctor lock_releases(ms: list<pred()>)() = std::sync::atomic::delivered(ms);

fix unlocked_weak(v: usize, messages: list<pred()>, r: std::sync::atomic::reply) -> bool {
    v == usize::MAX && r == std::sync::atomic::Wrote(v)
}

lem prepare_weak_unlock(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, origin: thread_id_t, root: bool, b: arc_backing, lease: i32, f: real, part: real, ms: list<pred()>)
    nonghost_callers_only
    req ref_origin(wp) == ref_origin(tag) &*& 0 < f &*& 0 < part &*&
        [_]ghost_cell::<pair<i32, i32>>(state, pair(lease, ?phase_id)) &*& [1/2]ghost_cell(lease, pair(f, part)) &*&
        [_]atomic_space(MaskSingle(sp), ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)) &*&
        std::sync::atomic::delivered(ms);
    ens std::sync::atomic::before(t, tag, std::sync::atomic::StoreRelease(1, lock_releases(ms)),
            (keep_tickets)(cons(std::sync::atomic::CountPart(counted_lifetime(b), sid, f, gen as usize, part), nil)), unlocked_weak);
{
    let space = ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b);
    let receipt = std::sync::atomic::LockReceipt(lease, f, part);
    let name = std::sync::atomic::LockName(state, lease, phase_id);
    let input = cons(name, cons(receipt, nil));
    let share = std::sync::atomic::CountPart(counted_lifetime(b), sid, f, gen as usize, part);
    let output = (keep_tickets)(cons(share, nil));
    let unlock = std::sync::atomic::StoreRelease(1, lock_releases(ms));
    produce_lem_ptr_chunk std::sync::atomic::counter_ghop(wp, unlock, MaskSingle(sp), space, input, output, unlocked_weak)() {
        open std::sync::atomic::tickets(input);
        open std::sync::atomic::tickets(cons(receipt, nil));
        open_atomic_space(MaskSingle(sp), space);
        open ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
        assert phase_cell(state, ?phase, ?actual, ?q);
        assert registered_strong(phase, b, sid, ?s, ?generation);
        identify_locked_phase(state, phase, actual, lease, q, count_resource(b, true), sid, generation, f, part);
        if root {} else {}
        match b { HeapBacking(dk, end, shared, storage) => {} StaticBacking => {} }
        open counter_resources(b, gen, sp, wp, s, usize::MAX);
        assert std::sync::atomic::is_counter_op(?op, ?writer, wp, unlock, _, _);
        close std::sync::atomic::history_word(wp, _, _, none);
        op(none);
        open std::sync::atomic::changed(wp, unlock, _, _, _);
        release_weak_lock(state, root, lease, count_resource(b, true), sid, generation, f, part);
        let unlocked = if root { ImmortalStatic } else { ActiveShared };
        open registered_strong(phase, b, sid, s, generation);
        close registered_strong(unlocked, b, sid, s, generation);
        open backing_resources(b, phase, wid, gen);
        match b { StaticBacking => {} HeapBacking(dk, loan, shared, storage) => {
            open payload_storage_slot(dk, loan, phase, wid, gen);
            merge_fractions ghost_cell::<storage_state>(loan.slot, _);
            close payload_storage_slot(dk, loan, unlocked, wid, gen);
        } }
        close backing_resources(b, unlocked, wid, gen);
        close counter_resources(b, gen, sp, wp, s, 1);
        close ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
        close_atomic_space(MaskSingle(sp));
        close std::sync::atomic::tickets(cons(share, nil));
    };
    close std::sync::atomic::tickets(nil);
    close std::sync::atomic::tickets(cons(receipt, nil));
    close std::sync::atomic::tickets(input);
    close lock_releases(ms)();
    close std::sync::atomic::deposit(lock_releases(ms));
    close std::sync::atomic::before(t, tag, unlock, output, unlocked_weak);
}

lem prepare_heap_retirement(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, origin: thread_id_t, dk: lifetime_t, end: payload_borrow, shared: pred(), storage: pred(), f: real, cas: bool)
    nonghost_callers_only
    req ref_origin(sp) == ref_origin(tag) &*& 0 < f &*&
        [_]atomic_space(MaskSingle(sp), ArcInv(p, sp, wp, state, sid, wid, gen, origin, false, HeapBacking(dk, end, shared, storage))) &*&
        held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, false, HeapBacking(dk, end, shared, storage), f), true)();
    ens std::sync::atomic::before(t, tag, strong_retirement(cas, last_heap_strong(dk, end, wid, gen)),
            (std::sync::atomic::keep_on_miss)(cons(std::sync::atomic::CountPart(some(dk), sid, f, gen as usize, 1), nil)), strong_predecessor);
{
    let b = HeapBacking(dk, end, shared, storage);
    let space = ArcInv(p, sp, wp, state, sid, wid, gen, origin, false, b);
    let update = strong_retirement(cas, last_heap_strong(dk, end, wid, gen));
    let xs = cons(std::sync::atomic::CountPart(some(dk), sid, f, gen as usize, 1), nil);
    produce_lem_ptr_chunk std::sync::atomic::counter_ghop(sp, update, MaskSingle(sp), space, xs,
            (std::sync::atomic::keep_on_miss)(xs), strong_predecessor)() {
        open_atomic_space(MaskSingle(sp), space);
        open ArcInv(p, sp, wp, state, sid, wid, gen, origin, false, b)();
        open std::sync::atomic::tickets(xs);
        assert phase_cell(state, ?phase, ?lease, ?q);
        assert registered_strong(phase, b, sid, ?s, ?generation);
        assert counting(std::sync::atomic::handle_cell, wid, ?w, generation);
        heap_strong_is_live(dk, end, shared, storage, phase, sid, generation, f);
        match phase {
            ActiveShared => {}
            WeakLocked(root) => {
                open registered_strong(phase, b, sid, s, generation);
                locked_strong_has_peer(root, lease, q, b, sid, generation, f);
                close registered_strong(phase, b, sid, s, generation);
            }
            PayloadExtracted => { open registered_strong(phase, b, sid, s, generation); }
            PrePublish => {} TransientZero => {} ImmortalStatic => {} UninitOwned => {} Reclaimed => {} WeakSentinel => {}
        }
        let weak = if phase == ActiveShared { w + 1 } else { usize::MAX };
        open counter_resources(b, gen, sp, wp, s, weak);
        assert std::sync::atomic::is_counter_op(?op, ?writer, sp, update, _, _);
        if cas {} else {}
        close std::sync::atomic::history_word(sp, _, _, none);
        op(none);
        open std::sync::atomic::changed(sp, update, s, _, ?r);
        if s == 1 {
            open lock_deposit(ActiveShared, lease, q, count_resource(b, true), sid, generation);
            close lock_deposit(PayloadExtracted, lease, q, count_resource(b, true), sid, generation);
            retire_active_heap(dk, end, shared, storage, state, sid, wid, gen, f);
            close counter_resources(b, gen, sp, wp, 0, weak);
        } else if cas {
            close counter_resources(b, gen, sp, wp, s, weak);
            close std::sync::atomic::tickets(xs);
        } else {
            open registered_strong(phase, b, sid, s, generation);
            destroy_ticket(std::sync::atomic::lifetime_handle(dk), sid);
            close registered_strong(phase, b, sid, s - 1, generation);
            close counter_resources(b, gen, sp, wp, s - 1, weak);
        }
        close ArcInv(p, sp, wp, state, sid, wid, gen, origin, false, b)();
        close_atomic_space(MaskSingle(sp));
    };
    open held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, false, b, f), true)();
    close std::sync::atomic::tickets(nil);
    close std::sync::atomic::tickets(xs);
    if !cas {
        close True();
        close std::sync::atomic::deposit(True);
    }
    close std::sync::atomic::before(t, tag, update, (std::sync::atomic::keep_on_miss)(xs), strong_predecessor);
}

lem prepare_static_decrement(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, owner: thread_id_t, f: real)
    nonghost_callers_only
    req ref_origin(sp) == ref_origin(tag) &*&
        [_]atomic_space(MaskSingle(sp), ArcInv(p, sp, wp, state, sid, wid, gen, owner, true, StaticBacking)) &*&
        std::sync::atomic::handle_interval(gen, ?creator, ref_origin(sp), _) &*& held_count(HeaderTicket(sp, wp, state, sid, wid, gen, owner, true, StaticBacking, f), true)();
    ens std::sync::atomic::before(t, tag, std::sync::atomic::SubRelease(True), std::sync::atomic::no_tickets, static_drop_has_peer);
{
    let space = ArcInv(p, sp, wp, state, sid, wid, gen, owner, true, StaticBacking);
    let end_ticket = cons(std::sync::atomic::EndInterval(gen, creator, ref_origin(sp)), nil);
    let xs = cons(std::sync::atomic::Handle(sid, f, gen as usize), end_ticket);
    let dec = std::sync::atomic::SubRelease(True);
    produce_lem_ptr_chunk std::sync::atomic::counter_ghop(sp, dec, MaskSingle(sp), space, xs, std::sync::atomic::no_tickets, static_drop_has_peer)() {
        open std::sync::atomic::tickets(xs);
        open std::sync::atomic::tickets(end_ticket);
        open_atomic_space(MaskSingle(sp), space);
        open ArcInv(p, sp, wp, state, sid, wid, gen, owner, true, StaticBacking)();
        open exists::<real>(?base);
        assert phase_cell(state, ?phase, ?lease, ?q);
        open registered_strong(phase, StaticBacking, sid, ?s, ?generation);
        assert counting(std::sync::atomic::handle_cell, wid, ?w, generation);
        static_handle_has_peer(sid, generation, base, f);
        let weak = if phase == ImmortalStatic { w + 1 } else { usize::MAX };
        if phase == ImmortalStatic {} else { assert phase == WeakLocked(true); }
        open counter_resources(StaticBacking, gen, sp, wp, s, weak);
        assert std::sync::atomic::is_counter_op(?op, ?writer, sp, dec, _, _);
        open static_word(gen, sp, s);
        assert std::sync::atomic::word_at_era(some(gen), sp, s, ?ms, ?head, ?past);
        let snapshot = std::sync::atomic::WordHistory(gen, head, past);
        close std::sync::atomic::history_word(sp, s, ms, some(snapshot));
        op(some(snapshot));
        open std::sync::atomic::changed_history(writer, sp, dec, s, ms, ?r, snapshot);
        match r { Wrote(n) => {} Miss(n) => {} Read(n) => {} }
        open std::sync::atomic::handle_interval(gen, creator, ref_origin(sp), _);
        merge_fractions ghost_cell::<pair<i32, i32>>(gen, _);
        assert [_]ghost_cell::<pair<i32, i32>>(gen, pair(?fields, ?epoch));
        destroy_ticket(std::sync::atomic::epoch_floor, epoch);
        if s == 2 {
            stop_counting(std::sync::atomic::epoch_floor, epoch);
            open std::sync::atomic::epoch_floor(epoch, _);
            ghost_cell_mutate::<usize>(epoch, length(past) + 2);
            close std::sync::atomic::epoch_floor(epoch, length(past) + 2);
            start_counting(std::sync::atomic::epoch_floor, epoch);
        }
        close static_word(gen, sp, s - 1);
        destroy_ticket(std::sync::atomic::handle_cell, sid);
        close counter_resources(StaticBacking, gen, sp, wp, s - 1, weak);
        close registered_strong(phase, StaticBacking, sid, s - 1, generation);
        close exists::<real>(base);
        close ArcInv(p, sp, wp, state, sid, wid, gen, owner, true, StaticBacking)();
        close_atomic_space(MaskSingle(sp));
    };
    open held_count(HeaderTicket(sp, wp, state, sid, wid, gen, owner, true, StaticBacking, f), true)();
    close std::sync::atomic::tickets(nil);
    close std::sync::atomic::tickets(end_ticket);
    close std::sync::atomic::tickets(xs);
    close True();
    close std::sync::atomic::deposit(True);
    close std::sync::atomic::before(t, tag, dec, std::sync::atomic::no_tickets, static_drop_has_peer);
}

lem prepare_static_weak_decrement(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, origin: thread_id_t, f: real)
    nonghost_callers_only
    req ref_origin(wp) == ref_origin(tag) &*& 0 < f &*&
        [_]atomic_space(MaskSingle(sp), ArcInv(p, sp, wp, state, sid, wid, gen, origin, true, StaticBacking)) &*&
        held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, true, StaticBacking, f), false)();
    ens std::sync::atomic::before(t, tag, std::sync::atomic::SubRelease(True), std::sync::atomic::no_tickets, static_drop_has_peer);
{
    let space = ArcInv(p, sp, wp, state, sid, wid, gen, origin, true, StaticBacking);
    let xs = cons(std::sync::atomic::Handle(wid, f, gen as usize), nil);
    let dec = std::sync::atomic::SubRelease(True);
    produce_lem_ptr_chunk std::sync::atomic::counter_ghop(wp, dec, MaskSingle(sp), space, xs, std::sync::atomic::no_tickets, static_drop_has_peer)() {
        open std::sync::atomic::tickets(xs);
        open_atomic_space(MaskSingle(sp), space);
        open ArcInv(p, sp, wp, state, sid, wid, gen, origin, true, StaticBacking)();
        assert counting(std::sync::atomic::handle_cell, wid, ?w, ?generation);
        assert registered_strong(?phase, StaticBacking, sid, ?s, generation);
        if w == 0 {
            stop_counting(std::sync::atomic::handle_cell, wid);
            open std::sync::atomic::handle_cell(wid, generation);
            open [f]std::sync::atomic::handle_cell(wid, generation);
            merge_fractions ghost_cell::<usize>(wid, _);
            ghost_cell_fraction_info::<usize>(wid);
        }
        assert phase == ImmortalStatic;
        open counter_resources(StaticBacking, gen, sp, wp, s, w + 1);
        assert std::sync::atomic::is_counter_op(?op, ?writer, wp, dec, _, _);
        close std::sync::atomic::history_word(wp, _, _, none);
        op(none);
        open std::sync::atomic::changed(wp, dec, _, _, _);
        destroy_ticket(std::sync::atomic::handle_cell, wid);
        close counter_resources(StaticBacking, gen, sp, wp, s, w);
        close ArcInv(p, sp, wp, state, sid, wid, gen, origin, true, StaticBacking)();
        close_atomic_space(MaskSingle(sp));
    };
    open held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, true, StaticBacking, f), false)();
    close std::sync::atomic::tickets(nil);
    close std::sync::atomic::tickets(xs);
    close True();
    close std::sync::atomic::deposit(True);
    close std::sync::atomic::before(t, tag, dec, std::sync::atomic::no_tickets, static_drop_has_peer);
}

pred_ctor last_heap_weak(sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize,
                        loan: payload_borrow, storage: pred())() =
    std::sync::atomic::word(sp, 0, _) &*& std::sync::atomic::word(wp, 0, nil) &*&
    (loan.vacant)() &*& (loan.padding)() &*& storage();

lem weak_count_live(wid: i32, gen: usize, f: real)
    req counting(std::sync::atomic::handle_cell, wid, ?w, gen) &*& 0 <= w &*&
        [f]std::sync::atomic::handle_cell(wid, gen);
    ens counting(std::sync::atomic::handle_cell, wid, w, gen) &*& 0 < w &*& [f]std::sync::atomic::handle_cell(wid, gen);
{
    if w == 0 {
        open [f]std::sync::atomic::handle_cell(wid, gen);
        ghost_cell_fraction_info::<usize>(wid);
        close [f]std::sync::atomic::handle_cell(wid, gen);
        stop_counting(std::sync::atomic::handle_cell, wid);
        open std::sync::atomic::handle_cell(wid, gen);
        open [f]std::sync::atomic::handle_cell(wid, gen);
        ghost_cell_fraction_info::<usize>(wid);
    }
}

lem prepare_heap_weak_decrement(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, origin: thread_id_t, dk: lifetime_t, loan: payload_borrow, shared: pred(), storage: pred(), f: real)
    nonghost_callers_only
    req ref_origin(wp) == ref_origin(tag) &*& 0 < f &*&
        [_]atomic_space(MaskSingle(sp), ArcInv(p, sp, wp, state, sid, wid, gen, origin, false, HeapBacking(dk, loan, shared, storage))) &*&
        held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, false, HeapBacking(dk, loan, shared, storage), f), false)();
    ens std::sync::atomic::before(t, tag, std::sync::atomic::SubRetiring(True, last_heap_weak(sp, wp, loan, storage)),
            std::sync::atomic::no_tickets, strong_predecessor);
{
    let b = HeapBacking(dk, loan, shared, storage);
    let space = ArcInv(p, sp, wp, state, sid, wid, gen, origin, false, b);
    let retired = last_heap_weak(sp, wp, loan, storage);
    let dec = std::sync::atomic::SubRetiring(True, retired);
    let xs = cons(std::sync::atomic::Handle(wid, f, gen as usize), nil);
    produce_lem_ptr_chunk std::sync::atomic::counter_ghop(wp, dec, MaskSingle(sp), space, xs, std::sync::atomic::no_tickets, strong_predecessor)() {
        open std::sync::atomic::tickets(xs);
        open_atomic_space(MaskSingle(sp), space);
        open ArcInv(p, sp, wp, state, sid, wid, gen, origin, false, b)();
        assert registered_strong(?phase, b, sid, ?s, ?generation);
        assert counting(std::sync::atomic::handle_cell, wid, ?w, generation);
        weak_count_live(wid, generation, f);
        destroy_ticket(std::sync::atomic::handle_cell, wid);
        match phase {
            ActiveShared => {} PrePublish => {} TransientZero => {} PayloadExtracted => {}
            WeakLocked(root) => {} ImmortalStatic => {} Reclaimed => {} UninitOwned => {} WeakSentinel => {}
        }
        if phase == PayloadExtracted {
            open registered_strong(phase, b, sid, s, generation);
            close registered_strong(phase, b, sid, s, generation);
        }
        let old = if phase == PayloadExtracted { w } else { w + 1 };
        open counter_resources(b, gen, sp, wp, s, old);
        assert std::sync::atomic::is_counter_op(?op, ?writer, wp, dec, _, _);
        close std::sync::atomic::history_word(wp, _, _, none);
        op(none);
        open std::sync::atomic::changed(wp, dec, old, _, _);
        if old == 1 {
            open registered_strong(phase, b, sid, s, generation);
            close registered_strong(phase, b, sid, s, generation);
            open backing_resources(b, phase, wid, gen);
            open payload_storage_slot(dk, loan, phase, wid, gen);
            assert [1/2]ghost_cell::<storage_state>(loan.slot, ?slot);
            match slot {
                Occupied => {}
                AwaitingBytes(q) => {
                    stop_counting(std::sync::atomic::handle_cell, wid);
                    open std::sync::atomic::handle_cell(wid, generation);
                    open [q/2]std::sync::atomic::handle_cell(wid, generation);
                    merge_fractions ghost_cell::<usize>(wid, _);
                    ghost_cell_fraction_info::<usize>(wid);
                }
                Vacant => {
                    leak [1/2]ghost_cell(loan.slot, Vacant);
                    close retired_backing(b);
                    close last_heap_weak(sp, wp, loan, storage)();
                    leak std::sync::atomic::abort_window(sp, _);
                    leak std::sync::atomic::abort_window(wp, _);
                }
            }
        } else {
            close counter_resources(b, gen, sp, wp, s, old - 1);
        }
        close ArcInv(p, sp, wp, state, sid, wid, gen, origin, false, b)();
        close_atomic_space(MaskSingle(sp));
    };
    open held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, false, b, f), false)();
    close std::sync::atomic::tickets(nil);
    close std::sync::atomic::tickets(xs);
    close True();
    close std::sync::atomic::deposit(True);
    close std::sync::atomic::before(t, tag, dec, std::sync::atomic::no_tickets, strong_predecessor);
}

lem finish_heap_weak_decrement(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, resource: pred(), old: usize)
    req std::sync::atomic::after(t, tag, std::sync::atomic::SubRetiring(True, resource), std::sync::atomic::Wrote(old),
            std::sync::atomic::no_tickets, strong_predecessor);
    ens if old == 1 { std::sync::atomic::pending_acquire_reclaim(t, tag, cons(resource, ?messages)) } else { true };
{
    open std::sync::atomic::after(_, _, _, _, _, _);
    open exists::<usize>(?v);
    open exists::<list<pred()>>(?ms);
    open std::sync::atomic::tickets(nil);
}

lem finish_heap_release(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, resource: pred(), old: usize,
                        input: list<std::sync::atomic::ticket>)
    req std::sync::atomic::after(t, tag, std::sync::atomic::SubRetiring(True, resource), std::sync::atomic::Wrote(old),
            (std::sync::atomic::keep_on_miss)(input), strong_predecessor);
    ens if old == 1 { std::sync::atomic::pending_acquire_reclaim(t, tag, cons(resource, ?messages)) } else { true };
{
    open std::sync::atomic::after(_, _, _, _, _, _);
    open exists::<usize>(?v);
    open exists::<list<pred()>>(?ms);
    open std::sync::atomic::tickets(nil);
}

lem finish_static_decrement(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, old: usize)
    req std::sync::atomic::after(t, tag, std::sync::atomic::SubRelease(True), std::sync::atomic::Wrote(old),
            std::sync::atomic::no_tickets, static_drop_has_peer);
    ens old > 1;
{
    open std::sync::atomic::after(_, _, _, _, _, _);
    open exists::<usize>(?previous);
    open exists::<list<pred()>>(_);
    open std::sync::atomic::tickets(nil);
}

lem prepare_static_payload_take<T>(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, data: *T, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, owner: thread_id_t, f: real)
    nonghost_callers_only
    req ref_origin(sp) == ref_origin(tag) &*&
        [_]atomic_space(MaskSingle(sp), ArcInv(p, sp, wp, state, sid, wid, gen, owner, true, StaticBacking)) &*&
        held_count(HeaderTicket(sp, wp, state, sid, wid, gen, owner, true, StaticBacking, f), true)();
    ens std::sync::atomic::before(t, tag, std::sync::atomic::TakeRetiring(retired_static_payload::<T>(t, data)),
            (keep_tickets)(cons(std::sync::atomic::Handle(sid, f, gen as usize), nil)), static_take_misses);
{
    let space_inv = ArcInv(p, sp, wp, state, sid, wid, gen, owner, true, StaticBacking);
    let xs = cons(std::sync::atomic::Handle(sid, f, gen as usize), nil);
    let take = std::sync::atomic::TakeRetiring(retired_static_payload::<T>(t, data));
    produce_lem_ptr_chunk std::sync::atomic::counter_ghop(sp, take, MaskSingle(sp), space_inv, xs, (keep_tickets)(xs), static_take_misses)() {
        open std::sync::atomic::tickets(xs);
        open_atomic_space(MaskSingle(sp), space_inv);
        open ArcInv(p, sp, wp, state, sid, wid, gen, owner, true, StaticBacking)();
        open exists::<real>(?base);
        assert phase_cell(state, ?phase, ?lease, ?q);
        open registered_strong(phase, StaticBacking, sid, ?s, ?generation);
        assert counting(std::sync::atomic::handle_cell, wid, ?w, _);
        static_handle_has_peer(sid, generation, base, f);
        let weak = if phase == ImmortalStatic { w + 1 } else { usize::MAX };
        if phase == ImmortalStatic {} else { assert phase == WeakLocked(true); }
        open counter_resources(StaticBacking, gen, sp, wp, s, weak);
        assert std::sync::atomic::is_counter_op(?op, ?writer, sp, take, _, _);
        open static_word(gen, sp, s);
        assert std::sync::atomic::word_at_era(some(gen), sp, s, ?ms, ?head, ?past);
        let snapshot = std::sync::atomic::WordHistory(gen, head, past);
        close std::sync::atomic::history_word(sp, s, ms, some(snapshot));
        op(some(snapshot));
        open std::sync::atomic::changed_history(writer, sp, take, s, ms, ?r, snapshot);
        match r { Wrote(n) => {} Miss(n) => {} Read(n) => {} }
        close static_word(gen, sp, s);
        close counter_resources(StaticBacking, gen, sp, wp, s, weak);
        close registered_strong(phase, StaticBacking, sid, s, generation);
        close exists::<real>(base);
        close ArcInv(p, sp, wp, state, sid, wid, gen, owner, true, StaticBacking)();
        close_atomic_space(MaskSingle(sp));
        close std::sync::atomic::tickets(xs);
    };
    open held_count(HeaderTicket(sp, wp, state, sid, wid, gen, owner, true, StaticBacking, f), true)();
    close std::sync::atomic::tickets(nil);
    close std::sync::atomic::tickets(xs);
    prepare_payload_take(t, tag, data);
}

lem finish_payload_take(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, resource: pred(), value: std::result::Result<usize, usize>)
    req std::sync::atomic::after(t, tag, std::sync::atomic::TakeRetiring(resource), ?r, ?out, ?claim) &*&
        std::sync::atomic::cas_return(value, r) &*&
        (!std::result::update_succeeded(value) || std::result::update_observed(value) == 1);
    ens std::sync::atomic::tickets(out(r)) &*& std::sync::atomic::cas_return(value, r) &*&
        exists::<usize>(?old) &*& exists::<list<pred()>>(?releases) &*& claim(old, releases, r) == true &*&
        r == (if std::result::update_succeeded(value) { std::sync::atomic::Wrote(std::result::update_observed(value)) }
              else { std::sync::atomic::Miss(std::result::update_observed(value)) }) &*&
        if std::result::update_succeeded(value) {
            std::sync::atomic::pending_acquire_reclaim(t, tag, cons(resource, releases))
        } else { true };
{
    open std::sync::atomic::after(_, _, _, _, _, _);
    open exists::<usize>(?old);
    open exists::<list<pred()>>(?releases);
    open std::sync::atomic::cas_return(value, r);
    close std::sync::atomic::cas_return(value, r);
    close exists::<list<pred()>>(releases);
    close exists::<usize>(old);
}



lem redeem_last_heap_strong(sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize,
        state: i32, sid: i32, wid: i32, gen: i32, origin: thread_id_t, dk: lifetime_t, protected: payload_borrow, shared: pred(), storage: pred())
    nonghost_callers_only
    req std::sync::atomic::delivered(cons(last_heap_strong(dk, protected, wid, gen), ?rest));
    ens [_]lifetime_dead_token(dk) &*& (protected.content)() &*& (protected.converter)() &*& (protected.padding)() &*& std::sync::atomic::delivered(rest) &*& exists::<real>(?weak) &*& [1/2]ghost_cell(protected.slot, AwaitingBytes(weak)) &*&
        [1/2]held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, false, HeapBacking(dk, protected, shared, storage), weak), false)();
{
    let b = HeapBacking(dk, protected, shared, storage);
    open std::sync::atomic::delivered(_);
    open last_heap_strong(dk, protected, wid, gen)();
    open exists::<real>(?weak);
    end_lifetime(dk);
    borrow_end(dk, protected.content);
    borrow_end(dk, protected.padding);
    close [1/2]held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, false, b, weak), false)();
    close exists::<real>(weak);
}

pred implicit_weak_handle<T>(t: thread_id_t, ptr: std::ptr::NonNull<ArcInner<T>>) =
    exists::<header_ticket>(?weak) &*& weak_owner_context::<T>(ptr, weak, t)() &*& held_count(weak, false)();

fix with_fraction(h: header_ticket, f: real) -> header_ticket {
    match h {
        NoHeader => NoHeader,
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, old) =>
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f)
    }
}

pred pending_implicit<T>(t: thread_id_t, ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket) =
    exists::<real>(?q) &*& weak_owner_context::<T>(ptr, with_fraction(h, q), t)() &*&
    [1/2]held_count(with_fraction(h, q), false)() &*& match h {
        NoHeader => false,
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => match b {
            StaticBacking => false,
            HeapBacking(dk, loan, shared, storage) => [_]lifetime_dead_token(dk) &*& [1/2]ghost_cell(loan.slot, AwaitingBytes(q))
        }
    };

pred_ctor builder_retirement<T>(t: thread_id_t, ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket)() =
    builder_context(t, ptr.as_ptr(), h) &*& builder_stamp(h)();

pred_ctor builder_retired<T>(t: thread_id_t, ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket)() =
    pending_implicit(t, ptr, h) &*& header_padding::<T>(ptr.as_ptr())();

lem retire_builder<T: ?Sized>(t: thread_id_t, ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket)
    nonghost_callers_only
    req builder_context(t, ptr.as_ptr(), h) &*& builder_stamp(h)();
    ens pending_implicit(t, ptr, h) &*& header_padding::<T>(ptr.as_ptr())() &*&
        [_]header_at(ptr.as_ptr() as pointer, h) &*& [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)) &*&
        pointer_within_limits(&(*ptr.as_ptr()).data) == true;
{
    let p = ptr.as_ptr();
    open builder_context(t, p, h);
    open builder_details(t, p, h);
    close builder_details(t, p, h);
    close builder_context(t, p, h);
    close builder_retirement::<T>(t, ptr, h)();
    produce_lem_ptr_chunk atomic_block(builder_retirement::<T>(t, ptr, h), builder_retired::<T>(t, ptr, h))() {
        open builder_retirement::<T>(t, ptr, h)();
        open builder_context(t, p, h);
        open builder_details(t, p, h);
        open builder_stamp(h)();
        open [_]header_at(p as pointer, h);
        match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            match b { StaticBacking => {} HeapBacking(dk, loan, shared, storage) => {
                let space = ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b);
                open_atomic_space(MaskSingle(sp), space);
                open ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b)();
                assert phase_cell(state, ?phase, ?lease, ?q);
                open phase_cell(state, phase, lease, q);
                assert [_]ghost_cell(state, pair(lease, ?id));
                if phase != PrePublish {
                    merge_fractions ghost_cell::<usize>(id, _);
                }
                merge_fractions ghost_cell::<usize>(id, _);
                ghost_cell_mutate(id, prepublish_flag(PayloadExtracted));
                close phase_cell(state, PayloadExtracted, lease, q);
                open lock_deposit(PrePublish, lease, q, count_resource(b, true), sid, gen as usize);
                close lock_deposit(PayloadExtracted, lease, q, count_resource(b, true), sid, gen as usize);
                open registered_strong(PrePublish, b, sid, _, gen as usize);
                close registered_strong(PayloadExtracted, b, sid, 0, gen as usize);
                open backing_resources(b, PrePublish, wid, gen);
                open payload_storage_slot(dk, loan, PrePublish, wid, gen);
                merge_fractions ghost_cell::<storage_state>(loan.slot, _);
                let wf = create_ticket(std::sync::atomic::handle_cell, wid);
                ghost_cell_mutate(loan.slot, AwaitingBytes(wf));
                close payload_storage_slot(dk, loan, PayloadExtracted, wid, gen);
                close backing_resources(b, PayloadExtracted, wid, gen);
                close ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b)();
                close_atomic_space(MaskSingle(sp));
                end_lifetime_m(dk);
                borrow_end_m(dk, loan.padding);
                close arc_tail::<T>()(p, typeid(T), &(*p).data as pointer);
                std::arc_padding_bytes::<ArcInner<T>, T>(p, &(*p).data, false, 1);
                leak (loan.converter)();
                let weak = with_fraction(h, wf);
                std::ptr::close_NonNull_own(t, ptr);
                create_ghost_cell(t);
                close owner_binding(weak, t)();
                close header_at(p as pointer, weak);
                leak header_at(p as pointer, weak);
                close weak_owner_context::<T>(ptr, weak, t)();
                close [1/2]held_count(weak, false)();
                close exists::<real>(wf);
                close pending_implicit(t, ptr, h);
            } }
        } }
        close builder_retired::<T>(t, ptr, h)();
    } { perform_atomically(); }
    open builder_retired::<T>(t, ptr, h)();
}

lem receive_implicit_weak<T: ?Sized>(t: thread_id_t, ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket)
    req [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)) &*& <std::ptr::NonNull<ArcInner<T>>>.own(t, ptr) &*& [_]header_at(ptr.as_ptr() as pointer, h) &*&
        owner_binding(h, t)() &*& exists::<real>(?q) &*& match h {
            NoHeader => false,
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
                !root &*& (match b { StaticBacking => false, HeapBacking(dk, loan, share, storage) => [_]lifetime_dead_token(dk) &*& [1/2]ghost_cell(loan.slot, AwaitingBytes(q)) }) &*& [1/2]held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, false, b, q), false)()
        };
    ens pending_implicit(t, ptr, h);
{
    open exists::<real>(q);
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            let weak = HeaderTicket(sp, wp, state, sid, wid, gen, origin, false, b, q);
            match b { StaticBacking => {} HeapBacking(dk, loan, shared, storage) => {} }
            open [1/2]held_count(weak, false)();
            open [q/2]std::sync::atomic::handle_cell(wid, gen as usize);
            ghost_cell_fraction_info::<usize>(wid);
            close [q/2]std::sync::atomic::handle_cell(wid, gen as usize);
            close [1/2]held_count(weak, false)();
            open owner_binding(h, t)();
            close owner_binding(weak, t)();
            open [_]header_at(ptr.as_ptr() as pointer, h);
            close header_at(ptr.as_ptr() as pointer, weak);
            leak header_at(ptr.as_ptr() as pointer, weak);
            close weak_owner_context::<T>(ptr, weak, t)();
            close exists::<real>(q);
            close pending_implicit(t, ptr, h);
        }
    }
}

lem own_implicit_weak<T: ?Sized, A>(t: thread_id_t, v: Weak<T, A>)
    req implicit_weak_handle(t, v.ptr) &*& std::alloc::Allocator(t, v.alloc, ?aid) &*& matching_allocator(v.ptr.as_ptr() as pointer, aid) == true;
    ens <Weak<T, A>>.own(t, v);
{
    open implicit_weak_handle(t, v.ptr);
    open exists::<header_ticket>(?weak);
    open weak_owner_context::<T>(v.ptr, weak, t)();
    close exists::<header_ticket>(weak);
    close <Weak<T, A>>.own(t, v);
}

lem apply_payload_converter<T: ?Sized>(t: thread_id_t, data: *T, content: pred())
    req type_interp::<T>() &*& content() &*& payload_converter::<T>(t, data as pointer, content)();
    ens type_interp::<T>() &*& *data |-> ?v &*& <T>.own(t, v);
{
    open payload_converter::<T>(t, data as pointer, content)();
    std::open_cell_box::<T>(t, t, data);
}

lem open_registered_payload_share<T: ?Sized>(k: lifetime_t, t: thread_id_t, p: *ArcInner<T>, h: header_ticket)
    nonghost_callers_only
    req [_]header_at(p as pointer, h) &*& [_]concrete_header(p, h) &*& strong_payload_live(h, k) == true &*&
        match h {
            NoHeader => false,
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
                !root &*& [_]published_payload(b) &*& (t == origin || is_Sync(typeid(T)))
        };
    ens pointer_within_limits(&(*p).data) == true &*& exists::<lifetime_t>(?dk) &*& exists::<thread_id_t>(?origin) &*&
        lifetime_inclusion(k, dk) == true &*& (t == origin || is_Sync(typeid(T))) &*&
        [_](<T>.share)(dk, origin, &(*p).data);
{
    concrete_fields(p, h);
    open [_]header_at(p as pointer, h);
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            open [_]published_payload(b);
            match b {
                HeapBacking(dk, loan, shared, storage) => {
                    open [_]payload_share::<T>(dk, origin, &(*p).data)();
                    close exists::<thread_id_t>(origin);
                    close exists::<lifetime_t>(dk);
                }
                StaticBacking => {}
            }
        }
    }
}

lem recover_last_heap_payload<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>, h: header_ticket, loan: payload_borrow)
    nonghost_callers_only
    req [_]header_at(p as pointer, h) &*& [_]heap_payload_view::<T>(t, p as pointer, heap_payload_site(h)) &*&
        (loan.content)() &*& (loan.converter)() &*& (loan.padding)() &*&
        match h {
            NoHeader => false,
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => match b {
                HeapBacking(dk, registered, shared, storage) => loan == registered,
                StaticBacking => false
            }
        };
    ens pointer_within_limits(&(*p).data) == true &*& *(&(*p).data) |-> ?v &*& <T>.own(t, v) &*& header_padding::<T>(p)();
{
    open [_]header_at(p as pointer, h);
    open [_]heap_payload_view::<T>(t, p as pointer, heap_payload_site(h));
    produce_type_interp::<T>();
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            match b {
                HeapBacking(dk, registered, shared, storage) => {
                    std::open_cell_box::<T>(t, t, &(*p).data);
                    close arc_tail::<T>()(p, typeid(T), &(*p).data as pointer);
                    std::arc_padding_bytes::<ArcInner<T>, T>(p, &(*p).data, false, 1);
                    leak (loan.converter)();
                }
                StaticBacking => {}
            }
        }
    }
    leak type_interp::<T>();
}

pred_ctor fill_payload_storage(dk: lifetime_t, loan: payload_borrow, sp: *std::sync::atomic::AtomicUsize, space: pred(), q: real)() =
    [_]lifetime_dead_token(dk) &*& [_]atomic_space(MaskSingle(sp), space) &*& [1/2]ghost_cell(loan.slot, AwaitingBytes(q)) &*& (loan.vacant)() &*& (loan.padding)();
pred_ctor released_implicit(wid: i32, gen: i32, q: real)() =
    [1/2]ticket(std::sync::atomic::handle_cell, wid, q) &*& [q/2]std::sync::atomic::handle_cell(wid, gen as usize);

// The implicit Weak still keeps the allocation live. Return the vacated cell
// before dropping that Weak so the final deallocator can recover its bytes.
lem return_payload_storage<T: ?Sized>(t: thread_id_t, ptr: std::ptr::NonNull<ArcInner<T>>, h: header_ticket)
    nonghost_callers_only
    req [_]header_at(ptr.as_ptr() as pointer, h) &*& [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)) &*&
        pending_implicit(t, ptr, h) &*& *(&(*ptr.as_ptr()).data) |-?-> _ &*& header_padding::<T>(ptr.as_ptr())();
    ens implicit_weak_handle(t, ptr);
{
    let p = ptr.as_ptr();
    open pending_implicit(t, ptr, h);
    open exists::<real>(?q);
    open [_]header_at(p as pointer, h);
    open [_]heap_payload_view::<T>(t, p as pointer, heap_payload_site(h));
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            match b {
                StaticBacking => {}
                HeapBacking(dk, loan, shared, storage) => {
                    let space = ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, root, b);
                    std::close_vacated_cell_box::<T>(t, &(*p).data);
                    close arc_tail::<T>()(p, typeid(T), &(*p).data as pointer);
                    std::arc_padding_bytes::<ArcInner<T>, T>(p, &(*p).data, true, 1);
                    close fill_payload_storage(dk, loan, sp, space, q)();
                    produce_lem_ptr_chunk atomic_block(fill_payload_storage(dk, loan, sp, space, q), released_implicit(wid, gen, q))() {
                        open fill_payload_storage(dk, loan, sp, space, q)();
                        open_atomic_space(MaskSingle(sp), space);
                        open ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, root, b)();
                        assert phase_cell(state, ?phase, _, _);
                        assert counting(std::sync::atomic::handle_cell, wid, ?w, _);
                        if phase == PayloadExtracted && w == 0 {
                            open retired_backing(b);
                        }
                        open backing_resources(b, phase, wid, gen);
                        open payload_storage_slot(dk, loan, phase, wid, gen);
                        merge_fractions ghost_cell::<storage_state>(loan.slot, _);
                        ghost_cell_mutate(loan.slot, Vacant);
                        leak [1/2]ghost_cell(loan.slot, Vacant);
                        close released_implicit(wid, gen, q)();
                        close payload_storage_slot(dk, loan, phase, wid, gen);
                        close backing_resources(b, phase, wid, gen);
                        close ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, root, b)();
                        close_atomic_space(MaskSingle(sp));
                    };
                    perform_atomically();
                    leak is_atomic_block(_, fill_payload_storage(dk, loan, sp, space, q), released_implicit(wid, gen, q));
                    open released_implicit(wid, gen, q)();
                    let weak = with_fraction(h, q);
                    close [1/2]held_count(weak, false)();
                    close exists::<header_ticket>(weak);
                    close implicit_weak_handle(t, ptr);
                }
            }
        }
    }
}

lem recover_storage(a: std::alloc::alloc_id_t, base: *u8, layout: std::alloc::Layout, rest: list<pred()>)
    req std::sync::atomic::delivered(cons(arc_storage(a, base, layout), rest));
    ens std::alloc::alloc_block_in(a, base, layout) &*& std::sync::atomic::delivered(rest);
{
    open std::sync::atomic::delivered(_);
    open arc_storage(a, base, layout)();
}

lem increment_headroom(old: usize, in_flight: usize)
    req 0 <= in_flight &*& 0 <= old &*& old <= isize::MAX + 1 + in_flight &*&
        (old <= isize::MAX || in_flight + 1 < usize::MAX - isize::MAX - 1);
    ens old + 1 < usize::MAX &*& (old + 1) % (usize::MAX + 1) == old + 1;
{
    div_rem_nonneg_unique(old + 1, usize::MAX + 1, 0, old + 1);
}

fix clone_output(t: thread_id_t, h: header_ticket, strong: bool, part: real, r: std::sync::atomic::reply) -> list<std::sync::atomic::ticket> {
    match h {
        NoHeader => nil,
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
            cons(std::sync::atomic::CountPart(if strong { counted_lifetime(b) } else { none }, if strong { sid } else { wid }, f, gen as usize, part),
                 cons(std::sync::atomic::NewCount(if strong { counted_lifetime(b) } else { none }, if strong { sid } else { wid }, gen as usize, if strong && root { some(pair(t, ref_origin(sp))) } else { none }), nil))
    }
}

fix count_site(h: header_ticket, strong: bool, tag: *std::sync::atomic::AtomicUsize) -> bool {
    match h {
        NoHeader => false,
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
            ref_origin(if strong { sp } else { wp }) == ref_origin(tag)
    }
}

pred_ctor fraction_marker(id: i32)(;) = ghost_cell(id, true);
pred count_borrow_end(k: lifetime_t, count: pred(;), part: real, q: real) =
    exists::<i32>(?id) &*& [part]fraction_marker(id)() &*& close_frac_borrow_token(part, sep_(count, fraction_marker(id)), q, k);

// A fresh ghost cell witnesses the exact positive fraction returned for this loan.
lem open_count_part(k: lifetime_t, count: pred(;), q: real) -> real
    nonghost_callers_only
    req [_]frac_borrow(k, count) &*& [q]lifetime_token(k);
    ens 0 < result &*& [result]count() &*& count_borrow_end(k, count, result, q);
{
    let id = create_ghost_cell(true);
    let marker = fraction_marker(id);
    close fraction_marker(id)();
    borrow(k, marker);
    leak borrow_end_token(k, marker);
    full_borrow_into_frac(k, marker);
    frac_borrow_sep(k, count, marker);
    let part = open_frac_borrow(k, sep_(count, marker), q);
    open [part]sep_(count, marker)();
    open [part]fraction_marker(id)();
    ghost_cell_fraction_info::<bool>(id);
    close [part]fraction_marker(id)();
    close exists::<i32>(id);
    close count_borrow_end(k, count, part, q);
    return part;
}

lem close_count_part(k: lifetime_t, count: pred(;), part: real)
    nonghost_callers_only
    req count_borrow_end(k, count, part, ?q) &*& [part]count();
    ens [q]lifetime_token(k);
{
    open count_borrow_end(k, count, part, q);
    open exists::<i32>(?id);
    close [part]sep_(count, fraction_marker(id))();
    close_frac_borrow(part, sep_(count, fraction_marker(id)));
}

pred_ctor publication_input(p: pointer, h: header_ticket, part: real)() = [_]header_at(p, h) &*& [part]held_count(h, true)();
pred_ctor publication_seen(ready: pred())() = [_]ready();

lem read_published_fields(p: pointer, h: header_ticket, part: real)
    nonghost_callers_only
    req h != NoHeader &*& [_]header_at(p, h) &*& [part]held_count(h, true)() &*& 0 < part;
    ens [part]held_count(h, true)() &*& [_](published_fields(heap_payload_site(h)))();
{
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            open [_]header_at(p, h);
            match b {
                StaticBacking => { close True(); leak True(); }
                HeapBacking(dk, loan, shared, storage) => {
                    let ticket = scaledp(part, held_count(h, true));
                    let seen = publication_seen(loan.ready);
                    let post = sep(ticket, seen);
                    let space = ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b);
                    produce_lem_ptr_chunk atomic_block(publication_input(p, h, part), post)() {
                        open publication_input(p, h, part)();
                        open [_]header_at(p, h);
                        open [part]held_count(h, true)();
                        open_atomic_space(MaskSingle(sp), space);
                        open ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
                        assert registered_strong(?phase, b, sid, ?s, ?generation);
                        heap_strong_is_live(dk, loan, shared, storage, phase, sid, generation, part*f);
                        match phase {
                            ActiveShared => {} WeakLocked(r) => {} ImmortalStatic => {} PrePublish => {}
                            TransientZero => {} UninitOwned => {} Reclaimed => {} WeakSentinel => {}
                            PayloadExtracted => { open registered_strong(phase, b, sid, s, generation); }
                        }
                        open backing_resources(b, phase, wid, gen);
                        close backing_resources(b, phase, wid, gen);
                        close ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
                        close_atomic_space(MaskSingle(sp));
                        close [part]held_count(h, true)();
                        close scaledp(part, held_count(h, true))();
                        close publication_seen(loan.ready)();
                        close sep(ticket, seen)();
                    } {
                        close publication_input(p, h, part)();
                        perform_atomically();
                        open sep(ticket, seen)();
                        open scaledp(part, held_count(h, true))();
                        open publication_seen(loan.ready)();
                    }
                }
            }
        }
    }
}

pred_ctor count_word_context(base: pointer, h: header_ticket, strong_field: bool, site: *std::sync::atomic::AtomicUsize)() =
    [_]header_at(base, h) &*& count_site(h, strong_field, site) == true;

pred_ctor builder_publication(p: pointer, h: header_ticket)() =
    [_]header_at(p, h) &*& builder_stamp(h)() &*& match h {
        NoHeader => false,
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => !root &*&
            match b { StaticBacking => false, HeapBacking(dk, loan, shared, storage) =>
                lifetime_token(dk) &*& borrow_end_token(dk, loan.content) &*& borrow_end_token(dk, loan.padding) &*&
                (loan.converter)() &*& [1/2]ghost_cell(loan.slot, Occupied) &*& [_](loan.ready)() }
    };

pred_ctor publication_once(id: i32, prepared: pred())() =
    [1/2]ghost_cell::<usize>(id, ?state) &*& if state == 0 { prepared() } else { true };

fix first_strong(h: header_ticket) -> list<std::sync::atomic::ticket> {
    match h { NoHeader => nil, HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) =>
        cons(std::sync::atomic::NewCount(counted_lifetime(b), sid, gen as usize, none), nil) }
}

fix published_zero(old: usize, messages: list<pred()>, r: std::sync::atomic::reply) -> bool {
    old == 0 && r == std::sync::atomic::Wrote(0)
}

lem prepare_builder_store<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>, h: header_ticket, tag: *std::sync::atomic::AtomicUsize)
    nonghost_callers_only
    req builder_context(t, p, h) &*& builder_stamp(h)() &*& count_site(h, true, tag) == true &*&
        ((<T>.full_borrow_content)(t, &(*p).data))();
    ens [_]header_at(p as pointer, h) &*& [_]heap_payload_view::<T>(t, p as pointer, heap_payload_site(h)) &*&
        std::sync::atomic::before(t, tag, std::sync::atomic::StoreRelease(1, published_fields(heap_payload_site(h))), (keep_tickets)(first_strong(h)), published_zero);
{
    open builder_context(t, p, h);
    open builder_details(t, p, h);
    match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
        match b { StaticBacking => {} HeapBacking(dk, loan, shared, storage) => {
            let data = &(*p).data;
            produce_type_interp::<T>();
            if t != origin {
                std::make_cell_box::<T>(t, data);
                std::open_cell_box::<T>(t, origin, data);
                close_full_borrow_content::<T>(origin, data);
            }
            borrow(dk, loan.content);
            share_full_borrow::<T>(dk, origin, data);
            close std::shared_at::<T>(dk, origin, data)();
            leak std::shared_at::<T>(dk, origin, data)();
            leak type_interp::<T>();
            let prepared = builder_publication(p as pointer, h);
            let box_id = create_ghost_cell::<usize>(0);
            let box_ = publication_once(box_id, prepared);
            close builder_publication(p as pointer, h)();
            close publication_once(box_id, prepared)();
            create_atomic_space(MaskSingle(wp), box_);
            leak atomic_space(MaskSingle(wp), box_);
            let key = std::sync::atomic::Ticket(box_id, 1/2, 0);
            let change = std::sync::atomic::StoreRelease(1, loan.ready);
            let out = (keep_tickets)(first_strong(h));
            let space = ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b);
            produce_lem_ptr_chunk std::sync::atomic::counter_ghop(sp, change, MaskSingle(wp), box_, cons(key, nil), out, published_zero)() {
                open std::sync::atomic::tickets(cons(key, nil));
                open_atomic_space(MaskSingle(wp), box_);
                open publication_once(box_id, prepared)();
                merge_fractions ghost_cell::<usize>(box_id, _);
                ghost_cell_mutate::<usize>(box_id, 1);
                close publication_once(box_id, prepared)();
                close_atomic_space(MaskSingle(wp));
                leak [1/2]ghost_cell::<usize>(box_id, 1);
                open builder_publication(p as pointer, h)();
                open builder_stamp(h)();
                open [_]header_at(p as pointer, h);
                open_atomic_space(MaskSingle(sp), space);
                open ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b)();
                assert phase_cell(state, ?phase, ?lease, ?q);
                open phase_cell(state, phase, lease, q);
                assert [_]ghost_cell(state, pair(lease, ?id));
                if phase != PrePublish { merge_fractions ghost_cell::<usize>(id, _); }
                merge_fractions ghost_cell::<usize>(id, _);
                ghost_cell_mutate(id, prepublish_flag(ActiveShared));
                close phase_cell(state, ActiveShared, lease, q);
                open lock_deposit(PrePublish, lease, q, count_resource(b, true), sid, gen as usize);
                close lock_deposit(ActiveShared, lease, q, count_resource(b, true), sid, gen as usize);
                open registered_strong(PrePublish, b, sid, _, gen as usize);
                close initial_payload_lifetime(b);
                start_strong_counter(b, sid);
                let weight = create_ticket(count_resource(b, true), sid);
                close exists::<real>(weight);
                close std::sync::atomic::tickets(first_strong(h));
                close registered_strong(ActiveShared, b, sid, 1, gen as usize);
                open backing_resources(b, PrePublish, wid, gen);
                open payload_storage_slot(dk, loan, PrePublish, wid, gen);
                close payload_storage_slot(dk, loan, ActiveShared, wid, gen);
                close backing_resources(b, ActiveShared, wid, gen);
                assert counter_resources(b, gen, sp, wp, 0, ?weak);
                open counter_resources(b, gen, sp, wp, 0, weak);
                assert std::sync::atomic::is_counter_op(?op, ?writer, sp, change, _, _);
                close std::sync::atomic::history_word(sp, 0, nil, none);
                op(none);
                open std::sync::atomic::changed(sp, change, 0, nil, _);
                close counter_resources(b, gen, sp, wp, 1, weak);
                close ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b)();
                close_atomic_space(MaskSingle(sp));
            };
            close std::sync::atomic::tickets(nil);
            close std::sync::atomic::tickets(cons(key, nil));
            close std::shared_at::<T>(dk, origin, data)();
            close std::sync::atomic::deposit(loan.ready);
            close std::sync::atomic::before(t, tag, change, out, published_zero);
        } }
    } }
}

fix builder_increment_out(h: header_ticket, id: i32, part: real) -> list<std::sync::atomic::ticket> {
    match h { NoHeader => nil, HeaderTicket(sp,wp,state,sid,wid,gen,origin,root,b,f) =>
        cons(std::sync::atomic::Ticket(id,part/2,0), cons(std::sync::atomic::NewWeak(wid,gen as usize), nil)) }
}

lem prepare_builder_increment(t: thread_id_t, p: pointer, h: header_ticket, tag: *std::sync::atomic::AtomicUsize, part: real) -> i32
    nonghost_callers_only
    req [_]header_at(p,h) &*& h != NoHeader &*& heap_header(h) == true &*& count_site(h,false,tag) == true &*& [part]builder_stamp(h)() &*& 0 < part;
    ens (match h { NoHeader => false, HeaderTicket(sp,wp,state,sid,wid,gen,origin,root,b,f) => [_]ghost_cell::<pair<i32,i32>>(state,pair(?lease,result)) }) &*& std::sync::atomic::before(t,tag,std::sync::atomic::AddRelaxed,(keep_tickets)(builder_increment_out(h,result,part)),std::sync::atomic::observation);
{
    open [part]builder_stamp(h)();
    open [_]header_at(p,h);
    match h { NoHeader => {} HeaderTicket(sp,wp,state,sid,wid,gen,origin,root,b,f) => {
        assert [_]ghost_cell::<pair<i32,i32>>(state,pair(?lease,?id));
        ghost_cell_fraction_info::<usize>(id);
        let phase_pin = std::sync::atomic::Ticket(id,part/2,0);
        let name = std::sync::atomic::LockName(state,lease,id);
        let input = cons(name,cons(phase_pin,nil));
        let space = ArcInv(p,sp,wp,state,sid,wid,gen,origin,false,b);
        let out = (keep_tickets)(builder_increment_out(h,id,part));
        produce_lem_ptr_chunk std::sync::atomic::increment_ghop(t,wp,MaskSingle(sp),space,input,out,std::sync::atomic::observation)() {
            open std::sync::atomic::tickets(input);
            open std::sync::atomic::tickets(cons(phase_pin,nil));
            open_atomic_space(MaskSingle(sp),space);
            open ArcInv(p,sp,wp,state,sid,wid,gen,origin,false,b)();
            assert phase_cell(state,?phase,?actual,?q);
            open phase_cell(state,phase,actual,q);
            merge_fractions ghost_cell::<pair<i32,i32>>(state,_);
            if phase != PrePublish { merge_fractions ghost_cell::<usize>(id,_); }
            close phase_cell(state,PrePublish,lease,q);
            assert counting(std::sync::atomic::handle_cell,wid,?w,gen as usize);
            open counter_resources(b,gen,sp,wp,0,w+1);
            assert std::sync::atomic::abort_window(wp,?pending);
            close std::sync::atomic::history_word(wp,w+1,_,none);
            assert std::sync::atomic::is_increment_op(?op,t,wp,_,_);
            op(none);
            increment_headroom(w+1,pending);
            if w+1 > isize::MAX { close std::sync::atomic::abort_window(wp,pending+1); }
            let wf = create_ticket(std::sync::atomic::handle_cell,wid);
            close exists::<real>(wf);
            close std::sync::atomic::tickets(cons(std::sync::atomic::NewWeak(wid,gen as usize),nil));
            close std::sync::atomic::tickets(builder_increment_out(h,id,part));
            close counter_resources(b,gen,sp,wp,0,w+2);
            close ArcInv(p,sp,wp,state,sid,wid,gen,origin,false,b)();
            close_atomic_space(MaskSingle(sp));
        };
        close std::sync::atomic::tickets(nil);
        close std::sync::atomic::tickets(cons(phase_pin,nil));
        close std::sync::atomic::tickets(input);
        close std::sync::atomic::before(t,tag,std::sync::atomic::AddRelaxed,out,std::sync::atomic::observation);
        return id;
    } }
}

lem finish_builder_increment(t: thread_id_t, p: pointer, h: header_ticket, tag: *std::sync::atomic::AtomicUsize, id: i32, part: real)
    req [_]header_at(p,h) &*& h != NoHeader &*&
        (match h { NoHeader => false, HeaderTicket(sp,wp,state,sid,wid,gen,origin,root,b,f) =>
            [_]ghost_cell::<pair<i32,i32>>(state,pair(?lease,id)) }) &*&
        std::sync::atomic::after(t,tag,std::sync::atomic::AddRelaxed,std::sync::atomic::Wrote(?old),(keep_tickets)(builder_increment_out(h,id,part)),std::sync::atomic::observation);
    ens [part]builder_stamp(h)() &*& exists::<header_ticket>(?fresh) &*& [_]header_at(p,fresh) &*&
        held_count(fresh,false)() &*& owner_binding(fresh,t)() &*& heap_payload_site(fresh) == heap_payload_site(h);
{
    open std::sync::atomic::after(t,tag,_,_,_,_);
    open [_]header_at(p,h);
    match h { NoHeader => {} HeaderTicket(sp,wp,state,sid,wid,gen,origin,root,b,f) => {
        open std::sync::atomic::tickets(builder_increment_out(h,id,part));
        open std::sync::atomic::tickets(cons(std::sync::atomic::NewWeak(wid,gen as usize),nil));
        open std::sync::atomic::tickets(nil);
        open exists::<real>(?wf);
        close [part]builder_stamp(h)();
        match b { StaticBacking => {} HeapBacking(dk,loan,shared,storage) => {} }
        let fresh = with_fraction(h,wf);
        close header_at(p,fresh);
        leak header_at(p,fresh);
        close held_count(fresh,false)();
        create_ghost_cell(t);
        close owner_binding(fresh,t)();
        close exists::<header_ticket>(fresh);
    } }
}

lem finish_builder_store<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>, h: header_ticket, tag: *std::sync::atomic::AtomicUsize)
    req p as usize != 0 &*& pointer_within_limits(p as *u8) == true &*& h != NoHeader &*& heap_header(h) == true &*&
        [_]header_at(p as pointer, h) &*& [_]heap_payload_view::<T>(t, p as pointer, heap_payload_site(h)) &*&
        std::sync::atomic::after(t, tag, std::sync::atomic::StoreRelease(1, published_fields(heap_payload_site(h))), std::sync::atomic::Wrote(?old), (keep_tickets)(first_strong(h)), published_zero);
    ens strong_handle::<T>(p as pointer, t);
{
    open std::sync::atomic::after(t, tag, _, _, _, _);
    open [_]header_at(p as pointer, h);
    match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
        match b { StaticBacking => {} HeapBacking(dk, loan, shared, storage) => {
            open std::sync::atomic::tickets(first_strong(h));
            open std::sync::atomic::tickets(nil);
            open exists::<real>(?weight);
            let fresh = with_fraction(h, weight);
            close header_at(p as pointer, fresh);
            leak header_at(p as pointer, fresh);
            close held_count(fresh, true)();
            create_ghost_cell(t);
            close owner_binding(fresh, t)();
            close static_creation(fresh, t);
            close exists::<header_ticket>(fresh);
            close strong_handle::<T>(p as pointer, t);
        } }
    } }
}

pred_ctor past_allocation()() = false;

lem share_heap_word<T: ?Sized>(t: thread_id_t, p: *ArcInner<T>, h: header_ticket, strong: bool, site: *std::sync::atomic::AtomicUsize)
    nonghost_callers_only
    req [_]header_at(p as pointer, h) &*& heap_header(h) == true &*& h != NoHeader &*& count_site(h, strong, site) == true;
    ens [_](<std::sync::atomic::AtomicUsize>.share)(payload_lifetime(heap_payload_site(h)), t, site) &*& pointer_within_limits(site) == true;
{
    match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
        open [_]header_at(p as pointer, h);
        match b { StaticBacking => {} HeapBacking(dk, loan, shared, storage) => {
            let space = ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b);
            let ctx = count_word_context(p as pointer, h, strong, site);
            close count_word_context(p as pointer, h, strong, site)();
            leak count_word_context(p as pointer, h, strong, site)();
            produce_lem_ptr_chunk std::sync::atomic::access_word_during(dk, site, ctx)() {
                open [_]count_word_context(p as pointer, h, strong, site)();
                open [_]header_at(p as pointer, h);
                open_atomic_space(MaskSingle(sp), space);
                open ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b)();
                assert registered_strong(?phase, b, sid, ?s, ?generation);
                assert counting(std::sync::atomic::handle_cell, wid, ?w, generation);
                if phase == PayloadExtracted && w == 0 {
                    open retired_backing(b);
                    close retired_backing(b);
                    close ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b)();
                    close_atomic_space(MaskSingle(sp));
                    assert [?q]lifetime_token(dk);
                    full_borrow_fake_m(dk, past_allocation());
                    open_full_borrow_m(q, dk, past_allocation());
                    open past_allocation()();
                }
                assert counter_resources(b, gen, sp, wp, ?sv, ?wv);
                open counter_resources(b, gen, sp, wp, sv, wv);
                let actual = if strong { sp } else { wp };
                if strong {} else {}
                assert std::sync::atomic::word(actual, ?n, ?ms);
                close std::sync::atomic::history_word(actual, n, ms, none);
                assert std::sync::atomic::is_inspect_live_word(?inspect, site, _, _);
                inspect(actual, none);
                open std::sync::atomic::history_word(actual, n, ms, none);
                close counter_resources(b, gen, sp, wp, sv, wv);
                close ArcInv(p as pointer, sp, wp, state, sid, wid, gen, origin, false, b)();
                close_atomic_space(MaskSingle(sp));
            };
            leak std::sync::atomic::is_access_word_during(_, dk, site, ctx);
            std::sync::atomic::share_word_during(dk, t, site);
            let actual = if strong { sp } else { wp };
            if strong {} else {}
            ref_origin_min_addr((actual as pointer).provenance);
            ref_origin_max_addr((actual as pointer).provenance);
            ref_origin_min_addr((site as pointer).provenance);
            ref_origin_max_addr((site as pointer).provenance);
        } }
    } }
}

lem share_count_word(k: lifetime_t, t: thread_id_t, base: pointer, h: header_ticket, strong_handle: bool,
                     strong_field: bool, site: *std::sync::atomic::AtomicUsize)
    nonghost_callers_only
    req h != NoHeader &*& [_]header_at(base, h) &*& [_]frac_borrow(k, held_count(h, strong_handle)) &*&
        count_site(h, strong_field, site) == true;
    ens [_](<std::sync::atomic::AtomicUsize>.share)(k, t, site) &*& pointer_within_limits(site) == true &*&
        is_Sync(typeid(std::sync::atomic::AtomicUsize)) == true;
{
    open [_]header_at(base, h);
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            let counted_header = HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f);
            let counted = held_count(counted_header, strong_handle);
            let space = ArcInv(base, sp, wp, state, sid, wid, gen, origin, root, b);
            let context = count_word_context(base, counted_header, strong_field, site);
            close count_word_context(base, counted_header, strong_field, site)();
            leak count_word_context(base, counted_header, strong_field, site)();
            produce_lem_ptr_chunk std::sync::atomic::access_live_word(site, counted, context)() {
                assert std::sync::atomic::is_inspect_live_word(?inspect, site, ?pre, ?post);
                open [_]count_word_context(base, counted_header, strong_field, site)();
                open [_]header_at(base, counted_header);
                open_atomic_space(MaskSingle(sp), space);
                open ArcInv(base, sp, wp, state, sid, wid, gen, origin, root, b)();
                assert registered_strong(?phase, b, sid, ?s, ?generation);
                assert counting(std::sync::atomic::handle_cell, wid, ?w, generation);
                if phase == PayloadExtracted && w == 0 {
                    open [?part]held_count(counted_header, strong_handle)();
                    match b {
                        StaticBacking => {}
                        HeapBacking(dk, loan, shared, storage) => {
                            if strong_handle {
                                heap_strong_is_live(dk, loan, shared, storage, phase, sid, generation, part*f);
                            } else { weak_count_live(wid, generation, part*f); }
                        }
                    }
                }
                assert counter_resources(b, gen, sp, wp, ?sv, ?wv);
                open counter_resources(b, gen, sp, wp, sv, wv);
                if strong_field && root {
                    open static_word(gen, sp, sv);
                    assert std::sync::atomic::word_at_era(some(gen), sp, sv, ?ms, ?head, ?past);
                    let snapshot = some(std::sync::atomic::WordHistory(gen, head, past));
                    close std::sync::atomic::history_word(sp, sv, ms, snapshot);
                    inspect(sp, snapshot);
                    open std::sync::atomic::history_word(sp, sv, ms, snapshot);
                    close static_word(gen, sp, sv);
                } else {
                    let actual = if strong_field { sp } else { wp };
                    if strong_field {} else {}
                    assert std::sync::atomic::word(actual, ?n, ?ms);
                    close std::sync::atomic::history_word(actual, n, ms, none);
                    inspect(actual, none);
                    open std::sync::atomic::history_word(actual, n, ms, none);
                }
                close counter_resources(b, gen, sp, wp, sv, wv);
                close ArcInv(base, sp, wp, state, sid, wid, gen, origin, root, b)();
                close_atomic_space(MaskSingle(sp));
            };
            leak std::sync::atomic::is_access_live_word(_, site, counted, context);
            std::sync::atomic::share_live_word(k, t, site, counted);
            let actual = if strong_field { sp } else { wp };
            if strong_field {} else {}
            ref_origin_min_addr((actual as pointer).provenance);
            ref_origin_max_addr((actual as pointer).provenance);
            ref_origin_min_addr((site as pointer).provenance);
            ref_origin_max_addr((site as pointer).provenance);
        }
    }
}

fix upgrade_gain(creation: option<pair<thread_id_t, *std::sync::atomic::AtomicUsize>>, k: option<lifetime_t>, sid: i32, gen: usize, old: usize, next: usize) -> list<std::sync::atomic::ticket> {
    cons(std::sync::atomic::NewCount(k, sid, gen, creation), nil)
}
fix upgrade_claim(old: usize, next: usize, value: usize, messages: list<pred()>, r: std::sync::atomic::reply) -> bool { true }

lem prepare_upgrade_step(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, origin: thread_id_t, root: bool, b: arc_backing, f: real, part: real, observe: bool, old: usize, next: usize)
    req (observe || 0 < old && old <= isize::MAX && next == old + 1) &*& atomic_mask(MaskTop) &*&
        [_]atomic_space(MaskSingle(sp), ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)) &*&
        std::sync::atomic::tickets(cons(std::sync::atomic::CountPart(none, wid, f, gen as usize, part), nil)) &*&
        std::sync::atomic::is_counter_op(?op, ?writer, sp, if observe { std::sync::atomic::Observe } else { std::sync::atomic::CasAcquire(old, next, true) }, ?P, ?Q) &*& (observe || writer == t) &*& P();
    ens atomic_mask(MaskTop) &*& std::sync::atomic::is_counter_op(op, writer, sp, if observe { std::sync::atomic::Observe } else { std::sync::atomic::CasAcquire(old, next, true) }, P, Q) &*&
        Q(?v, ?ms, ?r) &*& std::sync::atomic::tickets(if observe { cons(std::sync::atomic::CountPart(none, wid, f, gen as usize, part), nil) }
            else { std::sync::atomic::retry_tickets(cons(std::sync::atomic::CountPart(none, wid, f, gen as usize, part), nil), (upgrade_gain)(if root { some(pair(t, ref_origin(sp))) } else { none }, counted_lifetime(b), sid, gen as usize), next, r) });
{
    let held = std::sync::atomic::CountPart(none, wid, f, gen as usize, part);
    let reserve = cons(held, nil);
    let change = if observe { std::sync::atomic::Observe } else { std::sync::atomic::CasAcquire(old, next, true) };
    let k = counted_lifetime(b);
    let fresh = std::sync::atomic::NewCount(k, sid, gen as usize, if root { some(pair(t, ref_origin(sp))) } else { none });
    let space = ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b);
    open std::sync::atomic::tickets(reserve);
    open_atomic_space(MaskSingle(sp), space);
    open ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
    assert registered_strong(?phase, b, sid, ?s, ?generation);
    assert counting(std::sync::atomic::handle_cell, wid, ?w, generation);
    weak_count_live(wid, generation, part*f);
    match phase {
        ActiveShared => {} ImmortalStatic => {} WeakLocked(r) => {}
        PrePublish => {} TransientZero => {} UninitOwned => {} PayloadExtracted => {} WeakSentinel => {} Reclaimed => {}
    }
    if phase == PayloadExtracted {
        open registered_strong(phase, b, sid, s, generation);
        close registered_strong(phase, b, sid, s, generation);
    }
    let wc = if phase == PayloadExtracted { w } else { w + 1 };
    open counter_resources(b, gen, sp, wp, s, wc);
    if observe {} else {}
    if root {
        open static_word(gen, sp, s);
        assert std::sync::atomic::word_at_era(some(gen), sp, s, ?ms, ?head, ?past);
        let snapshot = std::sync::atomic::WordHistory(gen, head, past);
        close std::sync::atomic::history_word(sp, s, ms, some(snapshot));
        op(some(snapshot));
        open std::sync::atomic::changed_history(writer, sp, change, s, ms, ?reply, snapshot);
        match reply {
            Wrote(n) => { issue_static_interval(gen, sp, t, s, head, past); }
            Miss(n) => { close static_word(gen, sp, s); }
            Read(n) => { close static_word(gen, sp, s); }
        }
    } else {
        close std::sync::atomic::history_word(sp, s, _, none);
        op(none);
        open std::sync::atomic::changed(sp, change, s, _, _);
    }
    assert Q(s, ?previous_messages, ?r);
    match r {
        Wrote(n) => {
            assert !observe && s == old;
            open registered_strong(phase, b, sid, s, generation);
            let weight = create_ticket(count_resource(b, true), sid);
            close exists::<real>(weight);
            close std::sync::atomic::tickets(cons(fresh, nil));
            close std::sync::atomic::tickets(cons(held, cons(fresh, nil)));
            close registered_strong(phase, b, sid, next, generation);
            close counter_resources(b, gen, sp, wp, next, wc);
        }
        Read(n) => {
            close std::sync::atomic::tickets(reserve);
            close counter_resources(b, gen, sp, wp, s, wc);
        }
        Miss(n) => {
            close std::sync::atomic::tickets(reserve);
            close counter_resources(b, gen, sp, wp, s, wc);
        }
    }
    close ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
    close_atomic_space(MaskSingle(sp));
}

pred_ctor upgrade_guard<F>(callback: F)() = [_]std::sync::atomic::named_increment::<F>();

lem prepare_upgrade<F>(t: thread_id_t, callback: F, tag: *std::sync::atomic::AtomicUsize, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, origin: thread_id_t, root: bool, b: arc_backing, f: real, part: real)
    nonghost_callers_only
    req [_]std::sync::atomic::named_increment::<F>() &*& 0 < part &*&
        [_]header_at(p, HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f)) &*& ref_origin(tag) == ref_origin(sp) &*&
        [part]held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f), false)();
    ens [_]std::sync::atomic::retry_session::<F>(t, tag, ?guard, cons(std::sync::atomic::CountPart(none, wid, f, gen as usize, part), nil), (upgrade_gain)(if root { some(pair(t, ref_origin(sp))) } else { none }, counted_lifetime(b), sid, gen as usize), upgrade_claim) &*&
        std::sync::atomic::before(t, tag, std::sync::atomic::Observe, (std::sync::atomic::keep_reserve)(cons(std::sync::atomic::CountPart(none, wid, f, gen as usize, part), nil)), std::sync::atomic::observation);
{
    let h = HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f);
    let reserve = cons(std::sync::atomic::CountPart(none, wid, f, gen as usize, part), nil);
    let gain = (upgrade_gain)(if root { some(pair(t, ref_origin(sp))) } else { none }, counted_lifetime(b), sid, gen as usize);
    open [_]header_at(p, h);
    let guard = upgrade_guard::<F>(callback);
    let space = ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b);
    produce_lem_ptr_chunk std::sync::atomic::retry_arm(t, sp, MaskSingle(sp), space, guard, (std::sync::atomic::proposal_some)(0 as *F), reserve, gain, upgrade_claim)(old, next) {
        open [_]upgrade_guard::<F>(callback)();
        std::sync::atomic::named_increment_return::<F>(old, std::option::Option::Some(next));
        prepare_upgrade_step(t, tag, p, sp, wp, state, sid, wid, gen, origin, root, b, f, part, false, old, next);
    };
    leak std::sync::atomic::is_retry_arm(_, t, sp, MaskSingle(sp), space, guard, (std::sync::atomic::proposal_some)(0 as *F), reserve, gain, upgrade_claim);
    close upgrade_guard::<F>(callback)();
    leak upgrade_guard::<F>(callback)();
    close std::sync::atomic::retry_session::<F>(t, tag, guard, reserve, gain, upgrade_claim);
    leak std::sync::atomic::retry_session::<F>(t, tag, guard, reserve, gain, upgrade_claim);
    open [part]held_count(h, false)();
    close std::sync::atomic::tickets(nil);
    close std::sync::atomic::tickets(reserve);
    produce_lem_ptr_chunk std::sync::atomic::counter_ghop(sp, std::sync::atomic::Observe, MaskSingle(sp), space, reserve, (std::sync::atomic::keep_reserve)(reserve), std::sync::atomic::observation)() {
        prepare_upgrade_step(t, tag, p, sp, wp, state, sid, wid, gen, origin, root, b, f, part, true, 0, 0);
    };
    close std::sync::atomic::before(t, tag, std::sync::atomic::Observe, (std::sync::atomic::keep_reserve)(reserve), std::sync::atomic::observation);
}

lem finish_upgrade<F>(t: thread_id_t, callback: F, tag: *std::sync::atomic::AtomicUsize, p: pointer,
        sp: *std::sync::atomic::AtomicUsize, wp: *std::sync::atomic::AtomicUsize, state: i32, sid: i32, wid: i32,
        gen: i32, origin: thread_id_t, root: bool, b: arc_backing, f: real, part: real, result: std::result::Result<usize, usize>)
    req [_]header_at(p, HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f)) &*&
        std::sync::atomic::retry_returned::<F>(t, tag, result, cons(std::sync::atomic::CountPart(none, wid, f, gen as usize, part), nil), (upgrade_gain)(if root { some(pair(t, ref_origin(sp))) } else { none }, counted_lifetime(b), sid, gen as usize), upgrade_claim);
    ens [part]held_count(HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f), false)() &*&
        if std::result::update_succeeded(result) { exists::<header_ticket>(?fresh) &*& [_]header_at(p, fresh) &*&
            heap_payload_site(fresh) == heap_payload_site(HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f)) &*& fresh != NoHeader &*&
            held_count(fresh, true)() &*& owner_binding(fresh, t)() &*& static_creation(fresh, t) } else { true };
{
    let h = HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f);
    let held = std::sync::atomic::CountPart(none, wid, f, gen as usize, part);
    let k = counted_lifetime(b);
    let extra = std::sync::atomic::NewCount(k, sid, gen as usize, if root { some(pair(t, ref_origin(sp))) } else { none });
    open std::sync::atomic::retry_returned::<F>(t, tag, result, cons(held, nil), (upgrade_gain)(if root { some(pair(t, ref_origin(sp))) } else { none }, k, sid, gen as usize), upgrade_claim);
    if std::result::update_succeeded(result) {
        open exists::<usize>(?next);
        open std::sync::atomic::cas_return(result, ?reply);
        open std::sync::atomic::after(_, _, _, _, _, _);
        open exists::<usize>(?actual);
        open exists::<list<pred()>>(_);
        match reply { Wrote(n) => {} Miss(n) => {} Read(n) => {} }
        if reply == std::sync::atomic::Wrote(actual) { leak std::sync::atomic::delivered(_); }
        open std::sync::atomic::tickets(cons(held, cons(extra, nil)));
        open std::sync::atomic::tickets(cons(extra, nil));
        open exists::<real>(?weight);
        let fresh = HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, weight);
        match b { HeapBacking(dk, loan, shared, storage) => {} StaticBacking => {} }
        open [_]header_at(p, h);
        close header_at(p, fresh);
        leak header_at(p, fresh);
        close held_count(fresh, true)();
        create_ghost_cell(t);
        close owner_binding(fresh, t)();
        close static_creation(fresh, t);
        close exists::<header_ticket>(fresh);
    } else { open std::sync::atomic::tickets(cons(held, nil)); }
    open std::sync::atomic::tickets(nil);
    close [part]held_count(h, false)();
}

lem retag_count_site(h: header_ticket, strong: bool, p: *std::sync::atomic::AtomicUsize, tag: *std::sync::atomic::AtomicUsize)
    req count_site(h, strong, p) == true &*& ref_origin(p) == ref_origin(tag);
    ens count_site(h, strong, tag) == true;
{
    match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {} }
}

lem prepare_clone(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, p: pointer, h: header_ticket,
                  strong: bool, part: real)
    nonghost_callers_only
    req [_]header_at(p, h) &*& count_site(h, strong, tag) == true &*& 0 < part &*& [part]held_count(h, strong)();
    ens std::sync::atomic::before(t, tag, std::sync::atomic::AddRelaxed, (clone_output)(t, h, strong, part), std::sync::atomic::observation);
{
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            open [_]header_at(p, h);
            let k = if strong { counted_lifetime(b) } else { none };
            let id = if strong { sid } else { wid };
            let site = if strong { sp } else { wp };
            let borrowed = std::sync::atomic::CountPart(k, id, f, gen as usize, part);
            let fresh = std::sync::atomic::NewCount(k, id, gen as usize, if strong && root { some(pair(t, ref_origin(sp))) } else { none });
            let space = ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b);
            let out = (clone_output)(t, h, strong, part);
            produce_lem_ptr_chunk std::sync::atomic::increment_ghop(t, site, MaskSingle(sp), space,
                    cons(borrowed, nil), out, std::sync::atomic::observation)() {
                open std::sync::atomic::tickets(cons(borrowed, nil));
                open_atomic_space(MaskSingle(sp), space);
                open ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
                assert registered_strong(?phase, b, sid, ?s, ?generation);
                assert counting(std::sync::atomic::handle_cell, wid, ?w, generation);
                assert count_resource(b, strong) == std::sync::atomic::counted_resource(k);
                if strong {
                    match b {
                        HeapBacking(dk, loan, shared, storage) => { heap_strong_is_live(dk, loan, shared, storage, phase, sid, generation, part*f); }
                        StaticBacking => {}
                    }
                } else if w == 0 {
                    open [part*f]std::sync::atomic::handle_cell(wid, generation);
                    ghost_cell_fraction_info::<usize>(wid);
                    stop_counting(std::sync::atomic::handle_cell, wid);
                    open std::sync::atomic::handle_cell(wid, generation);
                    merge_fractions ghost_cell::<usize>(wid, _);
                    ghost_cell_fraction_info::<usize>(wid);
                }
                match phase {
                    ActiveShared => {} WeakLocked(r) => {} ImmortalStatic => {} PayloadExtracted => {}
                    PrePublish => {} TransientZero => {} UninitOwned => {} Reclaimed => {} WeakSentinel => {}
                }
                if phase == PayloadExtracted {
                    open registered_strong(phase, b, sid, s, generation);
                    close registered_strong(phase, b, sid, s, generation);
                }
                close [part]held_count(h, strong)();
                let wc = if phase == WeakLocked(root) { usize::MAX } else if phase == PayloadExtracted { w } else { w + 1 };
                open counter_resources(b, gen, sp, wp, s, wc);
                assert std::sync::atomic::is_increment_op(?op, t, site, _, _);
                let old = if strong { s } else { wc };
                assert std::sync::atomic::abort_window(site, ?pending);
                if strong && root {
                    open static_word(gen, sp, s);
                    assert std::sync::atomic::word_at_era(some(gen), sp, s, ?ms, ?head, ?past);
                    let snapshot = std::sync::atomic::WordHistory(gen, head, past);
                    close std::sync::atomic::history_word(sp, s, ms, some(snapshot));
                    op(some(snapshot));
                    increment_headroom(old, pending);
                    issue_static_interval(gen, sp, t, s, head, past);
                } else {
                    if strong {} else {}
                    close std::sync::atomic::history_word(site, old, _, none);
                    op(none);
                    increment_headroom(old, pending);
                }
                if old > isize::MAX { close std::sync::atomic::abort_window(site, pending + 1); }
                if root { close root_ticket(sid, generation); }
                if strong {
                    open registered_strong(phase, b, sid, s, generation);
                    let weight = create_ticket(std::sync::atomic::counted_resource(k), id);
                    close exists::<real>(weight);
                    close std::sync::atomic::tickets(cons(fresh, nil));
                    close registered_strong(phase, b, sid, s + 1, generation);
                    close counter_resources(b, gen, sp, wp, s + 1, wc);
                } else {
                    let weight = create_ticket(std::sync::atomic::counted_resource(k), id);
                    close exists::<real>(weight);
                    close std::sync::atomic::tickets(cons(fresh, nil));
                    close counter_resources(b, gen, sp, wp, s, wc + 1);
                }
                open [part]held_count(h, strong)();
                close std::sync::atomic::tickets(cons(borrowed, cons(fresh, nil)));
                if root { open root_ticket(sid, generation); }
                close ArcInv(p, sp, wp, state, sid, wid, gen, origin, root, b)();
                close_atomic_space(MaskSingle(sp));
            };
            open [part]held_count(h, strong)();
            if strong {} else {}
            match b { HeapBacking(dk, loan, shared, storage) => {} StaticBacking => {} }
            close std::sync::atomic::tickets(nil);
            close std::sync::atomic::tickets(cons(borrowed, nil));
            close std::sync::atomic::before(t, tag, std::sync::atomic::AddRelaxed, out, std::sync::atomic::observation);
        }
    }
}

lem finish_clone(t: thread_id_t, tag: *std::sync::atomic::AtomicUsize, p: pointer, h: header_ticket, strong: bool, part: real, old: usize)
    req [_]header_at(p, h) &*& h != NoHeader &*&
        std::sync::atomic::after(t, tag, std::sync::atomic::AddRelaxed, std::sync::atomic::Wrote(old), (clone_output)(t, h, strong, part), std::sync::atomic::observation);
    ens [part]held_count(h, strong)() &*& exists::<header_ticket>(?fresh) &*&
        fresh != NoHeader &*& heap_payload_site(fresh) == heap_payload_site(h) &*& [_]header_at(p, fresh) &*& held_count(fresh, strong)() &*& owner_binding(fresh, t)() &*& if strong { static_creation(fresh, t) } else { true };
{
    open std::sync::atomic::after(_, _, _, _, _, _);
    open exists::<usize>(_);
    open exists::<list<pred()>>(_);
    open [_]header_at(p, h);
    match h {
        NoHeader => {}
        HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            let k = if strong { counted_lifetime(b) } else { none };
            let id = if strong { sid } else { wid };
            open std::sync::atomic::tickets(cons(std::sync::atomic::CountPart(k, id, f, gen as usize, part), cons(std::sync::atomic::NewCount(k, id, gen as usize, if strong && root { some(pair(t, ref_origin(sp))) } else { none }), nil)));
            close [part]held_count(h, strong)();
            open std::sync::atomic::tickets(cons(std::sync::atomic::NewCount(k, id, gen as usize, if strong && root { some(pair(t, ref_origin(sp))) } else { none }), nil));
            open std::sync::atomic::tickets(nil);
            open exists::<real>(?weight);
            let fresh = HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, weight);
            if strong {} else {}
            match b { HeapBacking(dk, loan, shared, storage) => {} StaticBacking => {} }
            close held_count(fresh, strong)();
            close header_at(p, fresh);
            leak header_at(p, fresh);
            create_ghost_cell(t);
            close owner_binding(fresh, t)();
            if strong { close static_creation(fresh, t); }
            close exists::<header_ticket>(fresh);
        }
    }
}
@*/

#[cold]
#[cfg_attr(not(panic = "immediate-abort"), inline(never))]
#[cfg_attr(panic = "immediate-abort", inline)]
#[track_caller]
fn panic_arc_overflow() -> !
/*@ req thread_token(?t); @*/
/*@ ens false; @*/
/*@ on_unwind_ens thread_token(t); @*/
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
#[rustc_diagnostic_item = "Arc"]
#[stable(feature = "rust1", since = "1.0.0")]
#[rustc_insignificant_dtor]
#[diagnostic::on_move(
    message = "the type `{Self}` does not implement `Copy`",
    label = "this move could be avoided by cloning the original `{Self}`, which is inexpensive",
    note = "consider using `Arc::clone`"
)]
pub struct Arc<
    #[rustc_assert_variance(covariant)] T: ?Sized,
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
    /*@ req true; @*/
    /*@ ens result.ptr == ptr &*& result.alloc == std::alloc::Global {}; @*/
    /*@ on_unwind_ens false; @*/
    {
        // SAFETY: Upheld by caller.
        unsafe { Self::from_inner_in(ptr, Global) }
    }

    unsafe fn from_ptr(ptr: *mut ArcInner<T>) -> Self {
        // SAFETY: Upheld by caller.
        unsafe { Self::from_ptr_in(ptr, Global) }
    }
}

impl<T: ?Sized, A: Allocator> Arc<T, A> {
    #[inline]
    fn into_inner_with_allocator(this: Self) -> (NonNull<ArcInner<T>>, A)
    /*@ req thread_token(?t); @*/
    /*@ ens thread_token(t) &*& result.0 == this.ptr &*& result.1 == this.alloc; @*/
    /*@ on_unwind_ens false; @*/
    /*@ safety_proof {
        open <Arc<T, A>>.own(_t, this);
        std::alloc::Allocator_to_own(this.alloc);
        let parts = call();
        close <(std::ptr::NonNull<ArcInner<T>>, A)>.own(_t, parts);
        leak owned_payload::<T>(_t, this.ptr.as_ptr());
    } @*/
    {
        /*@ open_points_to(&this); @*/
        let packed = mem::ManuallyDrop::new(this);
        /*@ close_points_to(&packed, 1/2); @*/
        /*@ let first = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(first, 1/2); @*/
        /*@ open_points_to(first); @*/
        let ptr = packed.ptr;
        /*@ close_points_to(first, 1/4); @*/
        /*@ end_ref_readonly(first); @*/
        /*@ let second = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(second, 1/2); @*/
        /*@ open_points_to(second); @*/
        /*@ let alloc_ref = precreate_ref(&(*second).alloc); @*/
        /*@ init_ref_readonly(alloc_ref, 1/2); @*/
        // SAFETY: Pointer is valid for reads.
        let alloc = unsafe { ptr::read(&packed.alloc) };
        /*@ end_ref_readonly(alloc_ref); @*/
        /*@ close_points_to(second, 1/4); @*/
        /*@ end_ref_readonly(second); @*/
        /*@ open_points_to(&packed); @*/
        /*@ open [1/2]points_to(&this.ptr, _); @*/
        (ptr, alloc)
    }

    #[inline]
    unsafe fn from_inner_in(ptr: NonNull<ArcInner<T>>, alloc: A) -> Self
    /*@ req true; @*/
    /*@ ens result.ptr == ptr &*& result.alloc == alloc; @*/
    /*@ on_unwind_ens false; @*/
    {
        Self { ptr, phantom: PhantomData, alloc }
    }

    #[inline]
    unsafe fn from_ptr_in(ptr: *mut ArcInner<T>, alloc: A) -> Self
    /*@ req thread_token(?t) &*& ptr as usize != 0 &*& pointer_within_limits(ptr) == true; @*/
    /*@ ens thread_token(t) &*& result.ptr.as_ptr() == ptr &*& result.alloc == alloc &*& <std::ptr::NonNull<ArcInner<T>>>.own(t, result.ptr); @*/
    /*@ on_unwind_ens false; @*/
    {
        // SAFETY: Upheld by caller.
        unsafe { Self::from_inner_in(NonNull::new_unchecked(ptr), alloc) }
    }
}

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
#[rustc_diagnostic_item = "ArcWeak"]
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
fn arcinner_layout_for_value_layout(layout: Layout) -> Layout {
    // Calculate layout using the given value layout.
    // Previously, layout was calculated on the expression
    // `&*(ptr as *const ArcInner<T>)`, but this created a misaligned
    // reference (see #54908).
    Layout::new::<ArcInner<()>>()
        .extend(layout)
        .unwrap_or_else(|_| panic!("capacity overflow"))
        .0
        .pad_to_align()
}

unsafe impl<T: ?Sized + Sync + Send> Send for ArcInner<T> {}
unsafe impl<T: ?Sized + Sync + Send> Sync for ArcInner<T> {}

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
    /*@ req thread_token(?thread) &*& <T>.own(thread, data); @*/
    /*@ ens thread_token(thread) &*& result.alloc == std::alloc::Global {} &*&
            *result.ptr.as_ptr() |-> ?inner &*& inner.data == data &*& inner.strong.inner() == 1 &*& inner.weak.inner() == 1 &*&
            <T>.own(thread, data) &*& std::alloc::alloc_block(result.ptr.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<T>>()); @*/
    /*@ on_unwind_ens thread_token(thread); @*/
    /*@ safety_proof {
        let r = call();
        let h = share_new_global(_t, r);
        into_arc_owner(_t, r, h);
    } @*/
    {
        // Start the weak pointer count as 1 which is the weak pointer that's
        // held by all the strong pointers (kinda), see std/rc.rs for more info
        let inner = ArcInner {
            strong: atomic::AtomicUsize::new(1),
            weak: atomic::AtomicUsize::new(1),
            data,
        };
        /*@ let value = inner; @*/
        /*@ charge_inner_allocation(thread, value); @*/
        let x: Box<_> = Box::new(inner);
        /*@ finish_inner_allocation(thread, value); @*/
        // SAFETY: Pointer is valid.
        unsafe { Self::from_inner(Box::into_non_null(x)) }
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
    pub fn new_uninit() -> Arc<mem::MaybeUninit<T>> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Arc::from_ptr(Arc::allocate_for_layout(
                Layout::new::<T>(),
                |layout| Global.allocate(layout),
                <*mut u8>::cast,
            ))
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
    pub fn new_zeroed() -> Arc<mem::MaybeUninit<T>> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Arc::from_ptr(Arc::allocate_for_layout(
                Layout::new::<T>(),
                |layout| Global.allocate_zeroed(layout),
                <*mut u8>::cast,
            ))
        }
    }

    /// Constructs a new `Pin<Arc<T>>`. If `T` does not implement `Unpin`, then
    /// `data` will be pinned in memory and unable to be moved.
    #[cfg(not(no_global_oom_handling))]
    #[stable(feature = "pin", since = "1.33.0")]
    #[must_use]
    pub fn pin(data: T) -> Pin<Arc<T>>
    /*@ req thread_token(?t) &*& <T>.own(t, data); @*/
    /*@ ens thread_token(t) &*& <std::pin::Pin<Arc<T, std::alloc::Global>>>.own(t, result); @*/
    /*@ on_unwind_ens thread_token(t); @*/
    {
        let arc = Arc::new(data);
        /*@ fresh_global_arc(t, arc); @*/
        /*@ prepare_arc_pin(t, arc); @*/
        // SAFETY: We own and create the pinned pointer.
        unsafe { Pin::new_unchecked(arc) }
    }

    /// Constructs a new `Pin<Arc<T>>`, return an error if allocation fails.
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    #[inline]
    pub fn try_pin(data: T) -> Result<Pin<Arc<T>>, AllocError>
    /*@ req thread_token(?t) &*& <T>.own(t, data); @*/
    /*@ ens thread_token(t) &*& exists::<option<std::result::Result<std::pin::Pin<Arc<T, std::alloc::Global>>, std::alloc::AllocError>>>(some(result)) &*&
            match result { Result::Ok(p) => <std::pin::Pin<Arc<T, std::alloc::Global>>>.own(t, p),
                           Result::Err(e) => <std::alloc::AllocError>.own(t, e) }; @*/
    /*@ on_unwind_ens thread_token(t) &*& exists::<option<std::result::Result<std::pin::Pin<Arc<T, std::alloc::Global>>, std::alloc::AllocError>>>(none); @*/
    /*@ safety_proof { call(); own_alloc_result::<std::pin::Pin<Arc<T, std::alloc::Global>>>(_t); } @*/
    {
        let arc = Arc::try_new(data)?;
        /*@ prepare_arc_pin(t, arc); @*/
        // SAFETY: We own and create the pinned pointer.
        unsafe { Ok(Pin::new_unchecked(arc)) }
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
    /*@ req thread_token(?t) &*& <T>.own(t, data); @*/
    /*@ ens thread_token(t) &*& exists::<option<std::result::Result<Arc<T, std::alloc::Global>, std::alloc::AllocError>>>(some(result)) &*&
            match result { Result::Ok(v) => fresh_arc(t, v, data),
               Result::Err(e) => <std::alloc::AllocError>.own(t, e) }; @*/
    /*@ on_unwind_ens thread_token(t) &*& exists::<option<std::result::Result<Arc<T, std::alloc::Global>, std::alloc::AllocError>>>(none); @*/
    /*@ safety_proof { call(); own_try_new::<T, std::alloc::Global>(_t, data); } @*/
    {
        // Start the weak pointer count as 1 which is the weak pointer that's
        // held by all the strong pointers (kinda), see std/rc.rs for more info
        let inner = ArcInner {
            strong: atomic::AtomicUsize::new(1),
            weak: atomic::AtomicUsize::new(1),
            data,
        };
        /*@ let value = inner; @*/
        /*@ charge_inner_allocation(t, value); @*/
        let x: Box<_> = Box::try_new(inner)?;
        /*@ finish_inner_allocation(t, value); @*/
        // SAFETY: Pointer is valid.
        let arc = unsafe { Self::from_inner(Box::into_non_null(x)) };
        /*@ fresh_global_arc(t, arc); @*/
        Ok(arc)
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
    pub fn try_new_uninit() -> Result<Arc<mem::MaybeUninit<T>>, AllocError> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Ok(Arc::from_ptr(Arc::try_allocate_for_layout(
                Layout::new::<T>(),
                |layout| Global.allocate(layout),
                <*mut u8>::cast,
            )?))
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
    pub fn try_new_zeroed() -> Result<Arc<mem::MaybeUninit<T>>, AllocError> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Ok(Arc::from_ptr(Arc::try_allocate_for_layout(
                Layout::new::<T>(),
                |layout| Global.allocate_zeroed(layout),
                <*mut u8>::cast,
            )?))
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
    /*@ req thread_token(?thread) &*& <T>.own(thread, data) &*& <A>.own(thread, alloc); @*/
    /*@ ens thread_token(thread) &*& std::alloc::Allocator(thread, result.alloc, ?aid) &*&
            std::alloc::alloc_block_in(aid, result.ptr.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<T>>()) &*&
            exists::<ArcInner<T>>(?value) &*& value.data == data &*& value.strong.inner() == 1 &*& value.weak.inner() == 1 &*&
            <T>.own(thread, data) &*& *result.ptr.as_ptr() |-> value; @*/
    /*@ on_unwind_ens thread_token(thread); @*/
    /*@ safety_proof {
        let r = call();
        open exists::<ArcInner<T>>(?inner);
        assert std::alloc::Allocator::<A>(_t, r.alloc, ?aid);
        let h = publish_heap_box_in(_t, r, aid);
        into_arc_owner(_t, r, h);
    } @*/
    {
        // Start the weak pointer count as 1 which is the weak pointer that's
        // held by all the strong pointers (kinda), see std/rc.rs for more info
        /*@ std::alloc::open_Allocator_own(alloc); @*/
        /*@ std::alloc::arc_allocator_id::<A>(alloc); @*/
        let inner = ArcInner {
            strong: atomic::AtomicUsize::new(1),
            weak: atomic::AtomicUsize::new(1),
            data,
        };
        /*@ let value = inner; @*/
        /*@ charge_inner_allocation(thread, value); @*/
        let x = Box::new_in(inner, alloc);
        /*@ finish_inner_allocation(thread, value); @*/
        let (ptr, alloc) = Box::into_non_null_with_allocator(x);
        /*@ close exists::<ArcInner<T>>(value); @*/
        // SAFETY: Pointer is valid.
        unsafe { Self::from_inner_in(ptr, alloc) }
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
    pub fn new_uninit_in(alloc: A) -> Arc<mem::MaybeUninit<T>, A> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Arc::from_ptr_in(
                Arc::allocate_for_layout(
                    Layout::new::<T>(),
                    |layout| alloc.allocate(layout),
                    <*mut u8>::cast,
                ),
                alloc,
            )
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
    pub fn new_zeroed_in(alloc: A) -> Arc<mem::MaybeUninit<T>, A> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Arc::from_ptr_in(
                Arc::allocate_for_layout(
                    Layout::new::<T>(),
                    |layout| alloc.allocate_zeroed(layout),
                    <*mut u8>::cast,
                ),
                alloc,
            )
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
    /*@ req thread_token(?t) &*& <T>.own(t, data) &*& <A>.own(t, alloc); @*/
    /*@ ens thread_token(t) &*& <std::pin::Pin<Arc<T, A>>>.own(t, result); @*/
    /*@ on_unwind_ens thread_token(t); @*/
    {
        let arc = Arc::new_in(data, alloc);
        /*@ open exists::<ArcInner<T>>(?inner); @*/
        /*@ close fresh_arc(t, arc, data); @*/
        /*@ prepare_arc_pin(t, arc); @*/
        // SAFETY: We own and create the pinned pointer.
        unsafe { Pin::new_unchecked(arc) }
    }

    /// Constructs a new `Pin<Arc<T, A>>` in the provided allocator, return an error if allocation
    /// fails.
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn try_pin_in(data: T, alloc: A) -> Result<Pin<Arc<T, A>>, AllocError>
    where
        A: StaticAllocator,
    /*@ req thread_token(?t) &*& <T>.own(t, data) &*& <A>.own(t, alloc); @*/
    /*@ ens thread_token(t) &*& exists::<option<std::result::Result<std::pin::Pin<Arc<T, A>>, std::alloc::AllocError>>>(some(result)) &*&
            match result { Result::Ok(p) => <std::pin::Pin<Arc<T, A>>>.own(t, p),
                           Result::Err(e) => <std::alloc::AllocError>.own(t, e) }; @*/
    /*@ on_unwind_ens thread_token(t) &*& exists::<option<std::result::Result<std::pin::Pin<Arc<T, A>>, std::alloc::AllocError>>>(none); @*/
    /*@ safety_proof { call(); own_alloc_result::<std::pin::Pin<Arc<T, A>>>(_t); } @*/
    {
        let arc = Arc::try_new_in(data, alloc)?;
        /*@ prepare_arc_pin(t, arc); @*/
        // SAFETY: We own and create the pinned pointer.
        unsafe { Ok(Pin::new_unchecked(arc)) }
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
    /*@ req thread_token(?t) &*& <T>.own(t, data) &*& <A>.own(t, alloc); @*/
    /*@ ens thread_token(t) &*& exists::<option<std::result::Result<Arc<T, A>, std::alloc::AllocError>>>(some(result)) &*&
            match result { Result::Ok(v) => fresh_arc(t, v, data),
               Result::Err(e) => <std::alloc::AllocError>.own(t, e) }; @*/
    /*@ on_unwind_ens thread_token(t) &*& exists::<option<std::result::Result<Arc<T, A>, std::alloc::AllocError>>>(none); @*/
    /*@ safety_proof { call(); own_try_new::<T, A>(_t, data); } @*/
    {
        // Start the weak pointer count as 1 which is the weak pointer that's
        // held by all the strong pointers (kinda), see std/rc.rs for more info
        /*@ std::alloc::open_Allocator_own(alloc); @*/
        let inner = ArcInner {
            strong: atomic::AtomicUsize::new(1),
            weak: atomic::AtomicUsize::new(1),
            data,
        };
        /*@ let value = inner; @*/
        /*@ charge_inner_allocation(t, value); @*/
        let x = Box::try_new_in(inner, alloc)?;
        /*@ finish_inner_allocation(t, value); @*/
        let (ptr, alloc) = Box::into_non_null_with_allocator(x);
        // SAFETY: Pointer is valid since we created it.
        let arc = unsafe { Self::from_inner_in(ptr, alloc) };
        /*@ close fresh_arc(t, arc, value.data); @*/
        Ok(arc)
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
    pub fn try_new_uninit_in(alloc: A) -> Result<Arc<mem::MaybeUninit<T>, A>, AllocError> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Ok(Arc::from_ptr_in(
                Arc::try_allocate_for_layout(
                    Layout::new::<T>(),
                    |layout| alloc.allocate(layout),
                    <*mut u8>::cast,
                )?,
                alloc,
            ))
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
    pub fn try_new_zeroed_in(alloc: A) -> Result<Arc<mem::MaybeUninit<T>, A>, AllocError> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Ok(Arc::from_ptr_in(
                Arc::try_allocate_for_layout(
                    Layout::new::<T>(),
                    |layout| alloc.allocate_zeroed(layout),
                    <*mut u8>::cast,
                )?,
                alloc,
            ))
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
    pub fn try_unwrap(this: Self) -> Result<T, Self>
    /*@ req thread_token(?t) &*& <Arc<T, A>>.own(t, this); @*/
    /*@ ens thread_token(t) &*& <std::result::Result<T, Arc<T, A>>>.own(t, result) &*&
            if result == std::result::Result::Err(this) { true } else { exists::<T>(?v) &*& result == std::result::Result::Ok(v) }; @*/
    /*@ on_unwind_ens thread_token(t); @*/
    {
        /*@ assert [?share](*&this |-> ?owner); @*/
        /*@ let receiver = precreate_ref(&this); @*/
        /*@ let k = begin_lifetime(); @*/
        /*@ let h = init_local_arc_receiver(k, t, receiver); @*/
        /*@ assert local_arc_receiver_end(k, t, &this, receiver, owner, share, h); @*/
        let taken;
        {
            let inner;
            {
                /*@ let_lft 'view = k; @*/
                inner = this.inner/*@::<T, A, 'view>@*/();
            }
            /*@ let field = begin_atomic_projection(k, t, &(*inner).strong); @*/
            /*@ close exists::<option<std::sync::atomic::unlock_read>>(none); @*/
            taken = inner.strong.compare_exchange(1, 0, {
                /*@ end_atomic_projection(field); @*/
                /*@ end_lifetime(k); @*/
                /*@ end_local_arc_receiver(k, t, receiver); @*/
                /*@ open arc_owner_context::<T>(owner.ptr, h, t)(); @*/
                /*@ open [_]header_at(owner.ptr.as_ptr() as pointer, h); @*/
                /*@ match h {
                    NoHeader => {}
                    HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                        match b {
                            HeapBacking(dk, end, shared, storage) => {
                                prepare_heap_retirement(t, field, owner.ptr.as_ptr() as pointer, sp, wp, state, sid, wid, gen, origin,
                                    dk, end, shared, storage, f, true);
                            }
                            StaticBacking => {
                                prepare_static_payload_take(t, field, &(*owner.ptr.as_ptr()).data, owner.ptr.as_ptr() as pointer,
                                    sp, wp, state, sid, wid, gen, origin, f);
                            }
                        }
                    }
                } @*/
                Relaxed
            }, Relaxed);
            /*@ match h {
                NoHeader => {}
                HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                    match b {
                        HeapBacking(dk, end, shared, storage) => {
                            finish_payload_take(t, field, last_heap_strong(dk, end, wid, gen), taken);
                            if !std::result::update_succeeded(taken) {
                                open std::sync::atomic::tickets(cons(std::sync::atomic::CountPart(some(dk), sid, f, gen as usize, 1), nil));
                                close held_count(h, true)();
                            }
                            open std::sync::atomic::tickets(nil);
                        }
                        StaticBacking => {
                            finish_payload_take(t, field, retired_static_payload::<T>(t, &(*owner.ptr.as_ptr()).data), taken);
                            open std::sync::atomic::tickets(cons(std::sync::atomic::Handle(sid, f, gen as usize), nil));
                            open std::sync::atomic::tickets(nil);
                            close held_count(h, true)();
                        }
                    }
                }
            } @*/
            /*@ open exists::<usize>(?previous); @*/
            /*@ open exists::<list<pred()>>(?releases); @*/
            /*@ open std::sync::atomic::cas_return(taken, _); @*/
        }
        let failed = taken.is_err();
        if failed {
            /*@ close exists::<header_ticket>(h); @*/
            /*@ close strong_handle::<T>(owner.ptr.as_ptr() as pointer, t); @*/
            /*@ published_owner::<T>(t, owner.ptr.as_ptr()); @*/
            /*@ close <Arc<T, A>>.own(t, owner); @*/
            /*@ close <std::result::Result<T, Arc<T, A>>>.own(t, std::result::Result::Err(owner)); @*/
            /*@ open_points_to(&this); @*/
            let err = Err(this);
            /*@ open [share]points_to(&this.ptr, _); @*/
            return err;
        }

        acquire!(this.inner().strong);
        /*@ open static_creation(h, t); @*/
        /*@ match h {
            NoHeader => {}
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                match b {
                    HeapBacking(dk, end, shared, storage) => {
                        redeem_last_heap_strong(sp, wp, state, sid, wid, gen, origin, dk, end, shared, storage);
                        recover_last_heap_payload(t, owner.ptr.as_ptr(), h, end);
                        receive_implicit_weak(t, owner.ptr, h);
                        leak std::sync::atomic::delivered(_);
                    }
                    StaticBacking => { assert false; }

                }
            }
        } @*/

        /*@ open_points_to(&this); @*/
        let packed = ManuallyDrop::new(this);
        /*@ open [share]points_to(&this.ptr, _); @*/
        /*@ close_points_to(&packed, 1/2); @*/
        /*@ let packed_ref = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(packed_ref, 1/2); @*/
        /*@ open_points_to(packed_ref); @*/
        /*@ let ptr_ref = precreate_ref(&(*packed_ref).ptr); @*/
        /*@ init_ref_readonly(ptr_ref, 1/2); @*/
        /*@ let read_k = begin_lifetime(); @*/
        /*@ let object = owner.ptr.as_ptr(); @*/
        /*@ let data = &(*object).data; @*/
        /*@ open pending_implicit(t, owner.ptr, h); @*/
        /*@ open exists::<real>(?implicit_f); @*/
        /*@ let implicit = with_fraction(h, implicit_f); @*/
        /*@ open weak_owner_context::<T>(owner.ptr, implicit, t)(); @*/
        /*@ registered_counter_sites(object, implicit); @*/
        /*@ close scaledp(1/2, held_count(implicit, false))(); @*/
        /*@ borrow(read_k, scaledp(1/2, held_count(implicit, false))); @*/
        /*@ full_borrow_into_frac(read_k, scaledp(1/2, held_count(implicit, false))); @*/
        /*@ frac_borrow_implies_scaled(read_k, 1/2, held_count(implicit, false)); @*/
        /*@ share_count_word(read_k, t, object as pointer, implicit, false, true, &(*object).strong); @*/
        /*@ share_count_word(read_k, t, object as pointer, implicit, false, false, &(*object).weak); @*/
        /*@ assert *data |-> ?owned_value; @*/
        /*@ let header_tag = precreate_ref(object); @*/
        /*@ open_ref_init_perm_ArcInner(header_tag); @*/
        /*@ init_ref_readonly(&(*header_tag).data, 1/2); @*/
        /*@ produce_type_interp::<std::sync::atomic::AtomicUsize>(); @*/
        /*@ init_ref_share::<std::sync::atomic::AtomicUsize>(read_k, t, &(*header_tag).strong); @*/
        /*@ init_ref_share::<std::sync::atomic::AtomicUsize>(read_k, t, &(*header_tag).weak); @*/
        /*@ open header_padding::<T>(object)(); @*/
        /*@ init_ref_padding_ArcInner(header_tag, 1/2); @*/
        /*@ let pad = header_padding::<T>(header_tag); @*/
        /*@ let bytes = mk_points_to(&(*header_tag).data, owned_value); @*/
        /*@ close [1/2]header_padding::<T>(header_tag)(); @*/
        /*@ close scaledp(1/2, pad)(); @*/
        /*@ borrow(read_k, scaledp(1/2, pad)); @*/
        /*@ full_borrow_into_frac(read_k, scaledp(1/2, pad)); @*/
        /*@ frac_borrow_implies_scaled(read_k, 1/2, pad); @*/
        /*@ close [1/2]mk_points_to::<T>(&(*header_tag).data, owned_value)(); @*/
        /*@ close scaledp(1/2, bytes)(); @*/
        /*@ borrow(read_k, scaledp(1/2, bytes)); @*/
        /*@ full_borrow_into_frac(read_k, scaledp(1/2, bytes)); @*/
        /*@ frac_borrow_implies_scaled(read_k, 1/2, bytes); @*/
        /*@ close input_payload::<T>(t, owned_value)(); @*/
        /*@ borrow(read_k, input_payload::<T>(t, owned_value)); @*/
        /*@ close exists::<T>(owned_value); @*/
        /*@ close retiring_header_read::<T>()(read_k, t, header_tag); @*/
        /*@ close std::ptr::nonnull_read(read_k, t, header_tag, true); @*/

        /*@ let data_init = ref_initialized_(&(*header_tag).data); @*/
        /*@ let pad_init = padding_initialized::<T>(header_tag); @*/
        /*@ close ref_initialized_::<T>(&(*header_tag).data)(); @*/
        /*@ borrow(read_k, data_init); @*/
        /*@ full_borrow_into_frac(read_k, data_init); @*/
        /*@ close padding_initialized::<T>(header_tag)(); @*/
        /*@ borrow(read_k, pad_init); @*/
        /*@ full_borrow_into_frac(read_k, pad_init); @*/
        /*@ borrow_initialized_header::<T>(read_k, header_tag); @*/
        /*@ let tags = open_frac_borrow(read_k, ref_initialized_(header_tag), 1/2); @*/
        /*@ open [tags]ref_initialized_::<ArcInner<T>>(header_tag)(); @*/
        // SAFETY: Pointer is valid for reads, contains initialised memory,
        // and not dropped multiple times (we return it).
        let inner;
        {
            /*@ let_lft 'read = read_k; @*/
            inner = unsafe { packed.ptr.as_ref/*@::<ArcInner<T>, 'read, 'read>@*/() };
        }
        /*@ open std::ptr::nonnull_read(read_k, t, header_tag, true); @*/
        /*@ open retiring_header_read::<T>()(read_k, t, header_tag); @*/
        /*@ open exists::<T>(?pinned); @*/
        /*@ open_ref_initialized_ArcInner(header_tag); @*/
        /*@ let f_read = open_frac_borrow(read_k, bytes, 1/4); @*/
        /*@ open [f_read]mk_points_to::<T>(&(*header_tag).data, owned_value)(); @*/
        /*@ points_to_limits(&(*header_tag).data); @*/
        /*@ reborrow_ref_(&(*header_tag).data); @*/
        let elem: T = unsafe { ptr::read(&inner.data) };
        /*@ close [f_read]mk_points_to::<T>(&(*header_tag).data, owned_value)(); @*/
        /*@ close_frac_borrow(f_read, bytes); @*/

        /*@ close_ref_initialized_ArcInner(header_tag); @*/
        /*@ close [tags]ref_initialized_::<ArcInner<T>>(header_tag)(); @*/
        /*@ close_frac_borrow(tags, ref_initialized_(header_tag)); @*/
        /*@ end_lifetime(read_k); @*/
        /*@ leak full_borrow(read_k, input_payload::<T>(t, pinned)); @*/
        /*@ borrow_end(read_k, input_payload::<T>(t, owned_value)); @*/
        /*@ open input_payload::<T>(t, owned_value)(); @*/
        /*@ borrow_end(read_k, scaledp(1/2, bytes)); @*/
        /*@ open scaledp(1/2, bytes)(); @*/
        /*@ open [1/2]mk_points_to::<T>(&(*header_tag).data, owned_value)(); @*/
        /*@ borrow_end(read_k, scaledp(1/2, pad)); @*/
        /*@ open scaledp(1/2, pad)(); @*/
        /*@ open [1/2]header_padding::<T>(header_tag)(); @*/
        /*@ borrow_end(read_k, data_init); @*/
        /*@ open ref_initialized_::<T>(&(*header_tag).data)(); @*/
        /*@ end_ref_readonly(&(*header_tag).data); @*/
        /*@ borrow_end(read_k, pad_init); @*/
        /*@ open padding_initialized::<T>(header_tag)(); @*/
        /*@ end_ref_padding_ArcInner(header_tag); @*/
        /*@ close header_padding::<T>(object)(); @*/
        /*@ borrow_end(read_k, scaledp(1/2, held_count(implicit, false))); @*/
        /*@ open scaledp(1/2, held_count(implicit, false))(); @*/
        /*@ close weak_owner_context::<T>(owner.ptr, implicit, t)(); @*/
        /*@ close exists::<real>(implicit_f); @*/
        /*@ close pending_implicit(t, owner.ptr, h); @*/
        /*@ return_payload_storage(t, owner.ptr, h); @*/
        /*@ leak type_interp::<std::sync::atomic::AtomicUsize>(); @*/
        /*@ end_ref_readonly(ptr_ref); @*/
        /*@ close_points_to(packed_ref, 1/4); @*/
        /*@ end_ref_readonly(packed_ref); @*/
        /*@ let alloc_owner = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(alloc_owner, 1/2); @*/
        /*@ open_points_to(alloc_owner); @*/
        /*@ let alloc_ref = precreate_ref(&(*alloc_owner).alloc); @*/
        /*@ init_ref_readonly(alloc_ref, 1/2); @*/
        // SAFETY: As above, but we explicitly drop the allocator only once
        // upon creating and dropping a weak pointer.
        let alloc: A = unsafe { ptr::read(&packed.alloc) }; // copy the allocator
        /*@ end_ref_readonly(alloc_ref); @*/
        /*@ close_points_to(alloc_owner, 1/4); @*/
        /*@ end_ref_readonly(alloc_owner); @*/

        // Make a weak pointer to clean up the implicit strong-weak reference
        /*@ let weak_owner = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(weak_owner, 1/2); @*/
        /*@ open_points_to(weak_owner); @*/
        let _weak = Weak { ptr: packed.ptr, alloc };
        /*@ close_points_to(weak_owner, 1/4); @*/
        /*@ end_ref_readonly(weak_owner); @*/
        /*@ own_implicit_weak(t, _weak); @*/
        /*@ close <std::result::Result<T, Arc<T, A>>>.own(t, std::result::Result::Ok(elem)); @*/
        /*@ close exists::<T>(elem); @*/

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
    /*@ req thread_token(?t) &*& <Arc<T, A>>.own(t, this); @*/
    /*@ ens thread_token(t) &*& <std::option::Option<T>>.own(t, result); @*/
    /*@ on_unwind_ens thread_token(t); @*/
    {
        // Make sure that the ordinary `Drop` implementation isn’t called as well
        let mut slot = mem::ManuallyDrop::new(this);
        /*@ assert *&slot |-> ?owner; @*/
        /*@ let receiver = precreate_ref(&slot); @*/
        /*@ let k = begin_lifetime(); @*/
        /*@ let h = init_local_arc_receiver(k, t, receiver); @*/
        /*@ open local_arc_receiver_end(k, t, &slot, receiver, owner, 1, h); @*/
        /*@ open arc_receiver_loan_end(k, t, receiver, owner, 1/2, h); @*/
        /*@ open arc_owner_context::<T>(owner.ptr, h, t)(); @*/
        /*@ close ref_initialized_::<Arc<T, A>>(receiver)(); @*/
        /*@ borrow(k, ref_initialized_(receiver)); @*/
        /*@ full_borrow_into_frac(k, ref_initialized_(receiver)); @*/
        /*@ let tag = open_frac_borrow(k, ref_initialized_(receiver), 1/2); @*/
        /*@ open [tag]ref_initialized_::<Arc<T, A>>(receiver)(); @*/

        // Following the implementation of `drop` and `drop_slow`
        let inner = slot.inner();
        /*@ close [tag]ref_initialized_::<Arc<T, A>>(receiver)(); @*/
        /*@ close_frac_borrow(tag, ref_initialized_(receiver)); @*/
        /*@ let field = begin_atomic_projection(k, t, &(*inner).strong); @*/
        let old = inner.strong.fetch_sub(1, {
            /*@ end_atomic_projection(field); @*/
            /*@ end_lifetime(k); @*/
            /*@ borrow_end(k, held_count(h, true)); @*/
            /*@ borrow_end(k, ref_initialized_(receiver)); @*/
            /*@ open ref_initialized_::<Arc<T, A>>(receiver)(); @*/
            /*@ end_local_arc_fields(k, receiver, &slot, owner, 1); @*/
            /*@ open [_]header_at(owner.ptr.as_ptr() as pointer, h); @*/
            /*@ match h {
                NoHeader => {}
                HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                    match b {
                        StaticBacking => {
                            open static_creation(h, t);
                            prepare_static_decrement(t, field, owner.ptr.as_ptr() as pointer, sp, wp, state, sid, wid, gen, origin, f);
                        }
                        HeapBacking(dk, end, shared, storage) => {
                            open static_creation(h, t);
                            prepare_heap_retirement(t, field, owner.ptr.as_ptr() as pointer, sp, wp, state, sid, wid, gen, origin,
                                dk, end, shared, storage, f, false);
                        }

                    }
                }
            } @*/
            Release
        });
        /*@ match h {
            NoHeader => {}
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                match b {
                    StaticBacking => { finish_static_decrement(t, field, old); }
                    HeapBacking(dk, end, shared, storage) => {
                        finish_heap_release(t, field, last_heap_strong(dk, end, wid, gen), old,
                            cons(std::sync::atomic::CountPart(some(dk), sid, f, gen as usize, 1), nil));
                    }

                }
            }
        } @*/
        if old != 1 {
            // ManuallyDrop leaves the pointer and allocator in the consumed handle.
            /*@ leak owner_binding(h, t)(); @*/
            /*@ leak <std::ptr::NonNull<ArcInner<T>>>.own(t, owner.ptr); @*/
            /*@ std::alloc::Allocator_to_own(owner.alloc); @*/
            /*@ leak <A>.own(t, owner.alloc); @*/
            /*@ close <std::option::Option<T>>.own(t, std::option::Option::None); @*/
            return None;
        }

        acquire!(slot.inner().strong);
        /*@ match h {
            NoHeader => {}
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                match b {
                    HeapBacking(dk, end, shared, storage) => {
                        redeem_last_heap_strong(sp, wp, state, sid, wid, gen, origin, dk, end, shared, storage);
                        recover_last_heap_payload(t, owner.ptr.as_ptr(), h, end);
                        receive_implicit_weak(t, owner.ptr, h);
                        leak std::sync::atomic::delivered(_);
                    }
                    StaticBacking => { assert false; }

                }
            }
        } @*/

        // SAFETY: This mirrors the line
        //
        //     unsafe { ptr::drop_in_place(Self::get_mut_unchecked(self)) };
        //
        // in `drop_slow`. Instead of dropping the value behind the pointer,
        // it is read and eventually returned; `ptr::read` has the same
        // safety conditions as `ptr::drop_in_place`.
        /*@ let read_k = begin_lifetime(); @*/
        /*@ let object = owner.ptr.as_ptr(); @*/
        /*@ let data = &(*object).data; @*/
        /*@ open_points_to(&slot); @*/
        /*@ close arc_pointer::<T, A>(&slot, owner.ptr)(); @*/
        /*@ borrow(read_k, arc_pointer::<T, A>(&slot, owner.ptr)); @*/
        /*@ full_borrow_into_frac(read_k, arc_pointer::<T, A>(&slot, owner.ptr)); @*/
        /*@ close_full_borrow_content(t, data); @*/
        /*@ borrow(read_k, (<T>.full_borrow_content)(t, data)); @*/
        /*@ close exists::<std::ptr::NonNull<ArcInner<T>>>(owner.ptr); @*/
        let element_ptr: *const T = unsafe { Self::get_mut_unchecked(&mut slot) };
        /*@ end_lifetime(read_k); @*/
        /*@ borrow_end(read_k, (<T>.full_borrow_content)(t, data)); @*/
        /*@ open_full_borrow_content::<T>(t, data); @*/
        /*@ borrow_end(read_k, arc_pointer::<T, A>(&slot, owner.ptr)); @*/
        /*@ open arc_pointer::<T, A>(&slot, owner.ptr)(); @*/
        /*@ close_points_to(&slot); @*/
        let element = unsafe { ptr::read(element_ptr) };
        /*@ return_payload_storage(t, owner.ptr, h); @*/
        /*@ leak full_borrow(read_k, (<T>.full_borrow_content)(t, element_ptr)); @*/
        // SAFETY: Pointer is valid for reads.
        /*@ let alloc_owner = precreate_ref(&slot); @*/
        /*@ init_ref_readonly(alloc_owner, 1/2); @*/
        /*@ open_points_to(alloc_owner); @*/
        /*@ let alloc_ref = precreate_ref(&(*alloc_owner).alloc); @*/
        /*@ init_ref_readonly(alloc_ref, 1/2); @*/
        let alloc = unsafe { ptr::read(&slot.alloc) };
        /*@ end_ref_readonly(alloc_ref); @*/
        /*@ close_points_to(alloc_owner, 1/2); @*/
        /*@ end_ref_readonly(alloc_owner); @*/

        /*@ let weak_owner = precreate_ref(&slot); @*/
        /*@ init_ref_readonly(weak_owner, 1/2); @*/
        /*@ open_points_to(weak_owner); @*/
        let weak = Weak { ptr: slot.ptr, alloc };
        /*@ close_points_to(weak_owner, 1/2); @*/
        /*@ end_ref_readonly(weak_owner); @*/
        /*@ own_implicit_weak(t, weak); @*/
        drop(weak);

        /*@ close <std::option::Option<T>>.own(t, std::option::Option::Some(element)); @*/
        Some(element)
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
    pub fn new_uninit_slice(len: usize) -> Arc<[mem::MaybeUninit<T>]> {
        // ignore-tidy-undocumented-unsafe
        unsafe { Arc::from_ptr(Arc::allocate_for_slice(len)) }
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
    pub fn new_zeroed_slice(len: usize) -> Arc<[mem::MaybeUninit<T>]> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Arc::from_ptr(Arc::allocate_for_layout(
                Layout::array::<T>(len).unwrap(),
                |layout| Global.allocate_zeroed(layout),
                |mem| mem.cast::<T>().cast_slice(len) as *mut ArcInner<[mem::MaybeUninit<T>]>,
            ))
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
    pub fn new_uninit_slice_in(len: usize, alloc: A) -> Arc<[mem::MaybeUninit<T>], A> {
        // ignore-tidy-undocumented-unsafe
        unsafe { Arc::from_ptr_in(Arc::allocate_for_slice_in(len, &alloc), alloc) }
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
    pub fn new_zeroed_slice_in(len: usize, alloc: A) -> Arc<[mem::MaybeUninit<T>], A> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Arc::from_ptr_in(
                Arc::allocate_for_layout(
                    Layout::array::<T>(len).unwrap(),
                    |layout| alloc.allocate_zeroed(layout),
                    |mem| mem.cast::<T>().cast_slice(len) as *mut ArcInner<[mem::MaybeUninit<T>]>,
                ),
                alloc,
            )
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
    #[requires({
        let p = (&*self) as *const mem::MaybeUninit<T> as *const T;
        core::ub_checks::can_dereference(p)
    })]
    #[ensures(|result: &Arc<T, A>| {
        let input_ptr = old(Arc::<mem::MaybeUninit<T>, A>::as_ptr(&self)) as *const T;
        Arc::<T, A>::as_ptr(result) == input_ptr
            && core::ub_checks::can_dereference(Arc::<T, A>::as_ptr(result))
    })]
    pub unsafe fn assume_init(self) -> Arc<T, A>
    /*@ req thread_token(?t) &*& std::alloc::Allocator(t, self.alloc, ?aid) &*&
            std::alloc::alloc_block_in(aid, self.ptr.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<std::mem::MaybeUninit<T>>>()) &*&
            *self.ptr.as_ptr() |-> ?header &*& header.strong.inner() == 1 &*& header.weak.inner() == 1 &*&
            header.data.inner() == some(?value) &*& <T>.own(t, value); @*/
    /*@ ens thread_token(t) &*& <Arc<T, A>>.own(t, result) &*& result.ptr.as_ptr() as pointer == self.ptr.as_ptr() as pointer; @*/
    /*@ on_unwind_ens false; @*/
    {
        let (ptr, alloc) = Arc::into_inner_with_allocator(self);
        /*@ std::ptr::NonNull_Sized_as_ptr(ptr); @*/
        /*@ let p = ptr.as_ptr(); @*/
        /*@ open_points_to(p); @*/
        // ignore-tidy-undocumented-unsafe
        let result = unsafe { Arc::from_inner_in(ptr.cast(), alloc) };
        /*@ let q = result.ptr.as_ptr(); @*/
        /*@ init_header_layout::<T>(p, q); @*/
        /*@ std::mem::open_MaybeUninit(&(*p).data); @*/
        /*@ close_points_to(q, 1); @*/
        /*@ let h = publish_heap_box_in(t, result, aid); @*/
        /*@ into_arc_owner(t, result, h); @*/
        result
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
    #[requires({
        let p = (&*self) as *const [mem::MaybeUninit<T>] as *const [T];
        core::ub_checks::can_dereference(p)
    })]
    #[ensures(|result: &Arc<[T], A>| {
        let input_ptr = old(Arc::<[mem::MaybeUninit<T>], A>::as_ptr(&self)) as *const [T];
        Arc::<[T], A>::as_ptr(result) == input_ptr
            && core::ub_checks::can_dereference(Arc::<[T], A>::as_ptr(result))
    })]
    pub unsafe fn assume_init(self) -> Arc<[T], A>
    /*@ req thread_token(?t) &*& std::alloc::Allocator(t, self.alloc, ?aid) &*&
            unique_heap_header::<[std::mem::MaybeUninit<T>]>(self.ptr.as_ptr(), ?sp, ?wp) &*&
            matching_allocator(self.ptr.as_ptr() as pointer, aid) == true &*&
            exists::<list<T>>(?values) &*& length(values) == (&(*self.ptr.as_ptr()).data).len() &*&
            initialized_slots(t, strip_pointer_metadata(&(*self.ptr.as_ptr()).data as pointer) as *std::mem::MaybeUninit<T>, values); @*/
    /*@ ens thread_token(t) &*& <Arc<[T], A>>.own(t, result) &*& result.ptr.as_ptr() as pointer == self.ptr.as_ptr() as pointer; @*/
    /*@ on_unwind_ens false; @*/
    {
        let (ptr, alloc) = Arc::into_inner_with_allocator(self);
        /*@ let p = ptr.as_ptr(); @*/
        /*@ init_slice_header::<T>(p, sp, wp); @*/
        // SAFETY: Upheld by caller.
        let result = unsafe { Arc::from_ptr_in(ptr.as_ptr() as _, alloc) };
        /*@ let q = result.ptr.as_ptr(); @*/
        /*@ open exists::<list<T>>(values); @*/
        /*@ open_initialized_slots(t, strip_pointer_metadata(&(*p).data as pointer) as *std::mem::MaybeUninit<T>, values); @*/
        /*@ close slice_full_borrow_content::<T>(t, &(*q).data)(); @*/
        /*@ close unpublished_payload::<[T]>(t, q as pointer, sp, wp)(); @*/
        /*@ publish_unique_heap::<[T]>(t, q, sp, wp); @*/
        /*@ published_owner::<[T]>(t, q); @*/
        /*@ close <Arc<[T], A>>.own(t, result); @*/
        result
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
    #[requires(unsafe { arc_raw_valid(ptr) })]
    pub unsafe fn from_raw(ptr: *const T) -> Self
    /*@ req thread_token(?t) &*& raw_count::<T>(t, ptr, true, std::alloc::Global_alloc_id); @*/
    /*@ ens thread_token(t) &*& <Arc<T, std::alloc::Global>>.own(t, result) &*& raw_address(result.ptr.as_ptr(), true) == ptr; @*/
    /*@ on_unwind_ens false; @*/
    {
        /*@ std::alloc::produce_Allocator_Global(t); @*/
        // SAFETY: Upheld by caller.
        unsafe { Arc::from_raw_in(ptr, Global) }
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
    /*@ req thread_token(?t) &*& <Arc<T, std::alloc::Global>>.own(t, this); @*/
    /*@ ens thread_token(t) &*& raw_count::<T>(t, result, true, std::alloc::Global_alloc_id) &*& result == raw_address(this.ptr.as_ptr(), true); @*/
    /*@ on_unwind_ens false; @*/
    /*@ safety_proof { let p = call(); leak raw_count::<T>(_t, p, true, std::alloc::Global_alloc_id); } @*/
    {
        /*@ detach_raw_arc(t, this); @*/
        /*@ std::alloc::produce_Allocator_Global(t); @*/
        /*@ std::alloc::arc_allocator_id(std::alloc::Global {}); @*/
        /*@ leak std::alloc::Allocator(_, _, _); @*/
        /*@ leak std::alloc::Allocator(_, _, _); @*/
        let packed = ManuallyDrop::new(this);
        /*@ close_points_to(&packed, 1/2); @*/
        /*@ let view = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(view, 1/2); @*/
        /*@ open_points_to(view); @*/
        let raw = Self::as_ptr(&*packed);
        /*@ close_points_to(view, 1/4); @*/
        /*@ end_ref_readonly(view); @*/
        /*@ open_points_to(&packed); @*/
        raw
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
    #[requires(unsafe { arc_raw_valid(ptr) })]
    #[ensures(|_: &()| {
        let (strong_ptr, strong_before) = old({
            let strong_ptr = unsafe { arc_strong_ptr(ptr) };
            (strong_ptr, unsafe { (*strong_ptr).load(Relaxed) })
        });
        strong_before.checked_add(1) == Some(unsafe { (*strong_ptr).load(Relaxed) })
    })]
    #[cfg_attr(kani, kani::modifies(unsafe { arc_strong_ptr(ptr) }))]
    pub unsafe fn increment_strong_count(ptr: *const T)
    /*@ req thread_token(?t) &*& raw_count::<T>(t, ptr, true, std::alloc::Global_alloc_id); @*/
    /*@ ens thread_token(t) &*& raw_count::<T>(t, ptr, true, std::alloc::Global_alloc_id) &*& raw_count::<T>(t, ptr, true, std::alloc::Global_alloc_id); @*/
    /*@ on_unwind_ens thread_token(t); @*/
    {
        /*@ std::alloc::produce_Allocator_Global(t); @*/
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
    #[requires(unsafe { arc_raw_valid(ptr) })]
    // A final decrement may destroy the value and deallocate the allocation.
    // Since the current Kani function-contract API has no `frees` clause, the
    // postcondition constrains only non-final decrements whose allocation survives.
    #[ensures(|_: &()| {
        let (strong_ptr, strong_before) = old({
            let strong_ptr = unsafe { arc_strong_ptr(ptr) };
            (strong_ptr, unsafe { (*strong_ptr).load(Relaxed) })
        });
        strong_before == 1 || {
            let strong_after = unsafe { (*strong_ptr).load(Relaxed) };
            strong_before.checked_sub(1) == Some(strong_after)
        }
    })]
    #[cfg_attr(kani, kani::modifies(unsafe { arc_strong_ptr(ptr) }))]
    pub unsafe fn decrement_strong_count(ptr: *const T)
    /*@ req thread_token(?t) &*& raw_count::<T>(t, ptr, true, std::alloc::Global_alloc_id); @*/
    /*@ ens thread_token(t); @*/
    /*@ on_unwind_ens thread_token(t); @*/
    {
        /*@ std::alloc::produce_Allocator_Global(t); @*/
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
    pub fn allocator(this: &Self) -> &A {
        &this.alloc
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
    /*@ req thread_token(?t) &*& <Arc<T, A>>.own(t, this); @*/
    /*@ ens thread_token(t) &*& raw_count::<T>(t, result.0, true, std::alloc::standard_allocator_id::<A>()) &*&
            result.0 == raw_address(this.ptr.as_ptr(), true) &*& result.1 == this.alloc &*& <A>.own(t, result.1); @*/
    /*@ on_unwind_ens false; @*/
    /*@ safety_proof {
        let r = call();
        close raw_ptr_own::<T>()(_t, r.0);
        close <(*const T, A)>.own(_t, r);
        leak raw_count::<T>(_t, r.0, true, std::alloc::standard_allocator_id::<A>());
    } @*/
    {
        /*@ assert [?f](*&this |-> ?v); @*/
        /*@ detach_raw_arc(t, v); @*/
        /*@ std::alloc::Allocator_to_own(v.alloc); @*/
        /*@ open_points_to(&this); @*/
        let packed = mem::ManuallyDrop::new(this);
        /*@ close_points_to(&packed, 1/2); @*/
        /*@ let view = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(view, 1/2); @*/
        /*@ open_points_to(view); @*/
        let raw = Self::as_ptr(&packed);
        /*@ close_points_to(view, 1/4); @*/
        /*@ end_ref_readonly(view); @*/
        /*@ let second = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(second, 1/2); @*/
        /*@ open_points_to(second); @*/
        /*@ let field = precreate_ref(&(*second).alloc); @*/
        /*@ init_ref_readonly(field, 1/2); @*/
        // SAFETY: `packed` is ManuallyDrop so the allocator will not be double-dropped
        let alloc = unsafe { ptr::read(&packed.alloc) };
        /*@ end_ref_readonly(field); @*/
        /*@ close_points_to(second, 1/4); @*/
        /*@ end_ref_readonly(second); @*/
        /*@ open_points_to(&packed); @*/
        /*@ open [f]points_to(&this.ptr, _); @*/
        (raw, alloc)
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
    //| req [?f]((*this).ptr |-> ?stored) &*& pointer_within_limits(&(*stored.as_ptr()).data) == true;
    //| ens [f]((*this).ptr |-> stored) &*& result == raw_address(stored.as_ptr(), true);
    //| on_unwind_ens false;
    //| safety_proof {
    //|         open [_](<Arc<T, A>>.share)(?k, _t, this);
    //|         open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?p);
    //|         open [_]exists::<header_ticket>(?h);
    //|         record_raw_tail(_t, p.as_ptr(), h, true);
    //|         assert [?q]lifetime_token(k);
    //|         let f = open_frac_borrow(k, arc_fields::<T, A>(this, p), q);
    //|         open [f]arc_fields::<T, A>(this, p)();
    //|         call();
    //|         close [f]arc_fields::<T, A>(this, p)();
    //|         close_frac_borrow(f, arc_fields::<T, A>(this, p));
    //|     }
    pub fn as_ptr(this: &Self) -> *const T {
        let ptr: *mut ArcInner<T> = NonNull::as_ptr(this.ptr);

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
    #[requires(unsafe { arc_raw_valid(ptr) })]
    #[ensures(|result: &Self| {
        let result_ptr = Arc::<T, A>::as_ptr(result);
        ptr::eq(result_ptr, ptr)
            && kani::mem::checked_size_of_raw(result_ptr)
                == kani::mem::checked_size_of_raw(ptr)
            && kani::mem::checked_align_of_raw(result_ptr)
                == kani::mem::checked_align_of_raw(ptr)
    })]
    pub unsafe fn from_raw_in(ptr: *const T, alloc: A) -> Self
    /*@ req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?aid) &*& raw_count::<T>(t, ptr, true, aid); @*/
    /*@ ens thread_token(t) &*& <Arc<T, A>>.own(t, result) &*& raw_address(result.ptr.as_ptr(), true) == ptr; @*/
    /*@ on_unwind_ens false; @*/
    {
        /*@ open raw_count::<T>(t, ptr, true, aid); @*/
        /*@ open exists::<std::ptr::NonNull<ArcInner<T>>>(?original); @*/
        /*@ open exists::<header_ticket>(?h); @*/
        /*@ let base = original.as_ptr(); @*/
        /*@ close arc_tail::<T>()(base, typeid(T), &(*base).data as pointer); @*/
        /*@ std::arc_tail_cast::<ArcInner<T>, T>(base, &(*base).data); @*/
        // SAFETY: Upheld by caller.
        unsafe {
            let offset = data_offset(ptr);

            // Reverse the offset to find the original ArcInner.
            let arc_ptr = ptr.byte_sub(offset) as *mut ArcInner<T>;

            let result = Self::from_ptr_in(arc_ptr, alloc);
            /*@ close exists::<header_ticket>(h); @*/
            /*@ close strong_handle::<T>(base as pointer, t); @*/
            /*@ published_owner::<T>(t, base); @*/
            /*@ leak <std::ptr::NonNull<ArcInner<T>>>.own(t, original); @*/
            /*@ close <Arc<T, A>>.own(t, result); @*/
            result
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
    /*@ req thread_token(?t) &*& [_](<Arc<T, A>>.share)('a, t, this) &*& [?q]lifetime_token('a) &*&
            [_]identified_arc_receiver('a, t, this, ?stored, ?h); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <Weak<T, A>>.own(t, result); @*/
    /*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& exists::<bool>(?incremented) &*&
            if incremented { exists::<header_ticket>(?fresh) &*& held_count(fresh, false)() &*& owner_binding(fresh, t)() } else { true }; @*/
    /*@ safety_proof {
        arc_shared_receiver('a, _t, this);
        call();
    } @*/
    {
        /*@ let k = 'a; @*/
        /*@ open [_]identified_arc_receiver(k, t, this, stored, h); @*/
        /*@ registered_counter_sites(stored.as_ptr(), h); @*/
        /*@ let part = open_count_part(k, held_count(h, true), q/2); @*/
        // This Relaxed is OK because we're checking the value in the CAS
        // below.
        let inner = this.inner(); //~ignore_ref_creation
        /*@ let initial_field = begin_atomic_projection(k, t, &(*inner).weak); @*/
        /*@ retag_count_site(h, false, &(*inner).weak, initial_field); @*/
        /*@ begin_downgrade_attempt(t, stored.as_ptr() as pointer, h, initial_field, part, true, 0); @*/
        let mut cur = inner.weak.load(Relaxed);
        /*@ finish_downgrade_attempt(t, stored.as_ptr() as pointer, h, initial_field, part, true, 0, std::sync::atomic::Read(cur)); @*/
        /*@ end_atomic_projection(initial_field); @*/

        loop {
            /*@ inv thread_token(t) &*& [q/2]lifetime_token(k) &*& [_]arc_receiver(k, t, this, stored, h) &*&
                    [_]identified_arc_receiver(k, t, this, stored, h) &*& [_]header_at(stored.as_ptr() as pointer, h) &*&
                    h != NoHeader &*& count_site(h, false, &(*stored.as_ptr()).weak) == true &*&
                    0 < part &*& [part]held_count(h, true)() &*&
                    count_borrow_end(k, held_count(h, true), part, q/2) &*&
                    [_](<Arc<T, A>>.share)(k, t, this) &*& 0 <= cur &*& cur <= usize::MAX; @*/
            // check if the weak counter is currently "locked"; if so, spin.
            if cur == usize::MAX {
                hint::spin_loop();
                let inner = this.inner(); //~ignore_ref_creation
                let observed_header = inner;
                /*@ let polled_field = begin_atomic_projection(k, t, &(*observed_header).weak); @*/
                /*@ retag_count_site(h, false, &(*observed_header).weak, polled_field); @*/
                /*@ begin_downgrade_attempt(t, stored.as_ptr() as pointer, h, polled_field, part, true, 0); @*/
                cur = observed_header.weak.load(Relaxed);
                /*@ finish_downgrade_attempt(t, stored.as_ptr() as pointer, h, polled_field, part, true, 0, std::sync::atomic::Read(cur)); @*/
                /*@ end_atomic_projection(polled_field); @*/
                continue;
            }

            // We can't allow the refcount to increase much past `MAX_REFCOUNT`.
            if cur > MAX_REFCOUNT {
                /*@ close_count_part(k, held_count(h, true), part); @*/
                /*@ close exists::<bool>(false); @*/
                panic_arc_overflow();
            }
            // NOTE: this code currently ignores the possibility of overflow
            // into usize::MAX; in general both Rc and Arc need to be adjusted
            // to deal with overflow.

            // Unlike with Clone(), we need this to be an Acquire read to
            // synchronize with the write coming from `is_unique`, so that the
            // events prior to that write happen before this read.
            let inner = this.inner(); //~ignore_ref_creation
            let cas_header = inner;
            /*@ let cas_field = begin_atomic_projection(k, t, &(*cas_header).weak); @*/
            /*@ retag_count_site(h, false, &(*cas_header).weak, cas_field); @*/
            /*@ begin_downgrade_attempt(t, stored.as_ptr() as pointer, h, cas_field, part, false, cur); @*/
            /*@ assert std::sync::atomic::before(t, ?cas_site, std::sync::atomic::CasAcquire(cur, cur + 1, true), ?update_out, ?update_post); @*/
            /*@ close exists::<bool>(false); @*/
            /*@ close std::sync::atomic::weak_before(t, cas_site, cur, cur + 1, update_out, update_post); @*/
            let updated = cas_header.weak.compare_exchange_weak(cur, cur + 1, Acquire, Relaxed);
            /*@ open std::sync::atomic::cas_return(updated, ?reply); @*/
            /*@ finish_downgrade_attempt(t, stored.as_ptr() as pointer, h, cas_field, part, false, cur, reply); @*/
            /*@ end_atomic_projection(cas_field); @*/
            match updated {
                Ok(_) => {
                    /*@ close_count_part(k, held_count(h, true), part); @*/
                    // Make sure we do not create a dangling Weak
                    /*@ open [_]arc_receiver(k, t, this, stored, h); @*/
                    /*@ arc_shared_allocator(k, t, this, stored, q/2); @*/
                    /*@ let f = open_frac_borrow(k, arc_fields::<T, A>(this, stored), q/2); @*/
                    /*@ open [f]arc_fields::<T, A>(this, stored)(); @*/
                    /*@ open [_]header_at(stored.as_ptr() as pointer, h); @*/
                    /*@ match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, frac) => {} } @*/
                    debug_assert!(!is_dangling(this.ptr.as_ptr()));
                    let ptr = this.ptr;
                    /*@ close [f]arc_fields::<T, A>(this, stored)(); @*/
                    /*@ close_frac_borrow(f, arc_fields::<T, A>(this, stored)); @*/
                    /*@ open [_](<Arc<T, A>>.share)(k, t, this); @*/
                    /*@ let tag = precreate_ref(&(*this).alloc); @*/
                    /*@ std::alloc::init_ref_Allocator_share(k, t, tag); @*/
                    /*@ std::alloc::close_Allocator_share(k, t, tag); @*/
                    /*@ std::alloc::arc_allocator_share_id::<A>(tag); @*/
                    /*@ let a = open_frac_borrow(k, ref_initialized_(tag), q/2); @*/
                    /*@ open [a]ref_initialized_::<A>(tag)(); @*/
                    let allocator = &this.alloc;
                    /*@ close [a]ref_initialized_::<A>(tag)(); @*/
                    /*@ close_frac_borrow(a, ref_initialized_(tag)); @*/
                    /*@ close exists::<bool>(true); @*/
                    let alloc = allocator.clone/*@::<A, 'a>@*/();
                    /*@ open exists::<bool>(true); @*/
                    /*@ std::ptr::close_NonNull_own::<ArcInner<T>>(t, ptr); @*/
                    /*@ std::alloc::open_Allocator_own(alloc); @*/
                    /*@ std::alloc::arc_allocator_id::<A>(alloc); @*/
                    /*@ close <Weak<T, A>>.own(t, Weak::<T, A> { ptr: ptr, alloc: alloc }); @*/
                    return Weak { ptr, alloc };
                }
                Err(old) => cur = old,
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
    pub fn weak_count(this: &Self) -> usize {
        let cnt = this.inner().weak.load(Relaxed);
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
    pub fn strong_count(this: &Self) -> usize {
        this.inner().strong.load(Relaxed)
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
    #[requires(unsafe { arc_raw_valid(ptr) })]
    #[ensures(|_: &()| {
        let (strong_ptr, strong_before) = old({
            let strong_ptr = unsafe { arc_strong_ptr(ptr) };
            (strong_ptr, unsafe { (*strong_ptr).load(Relaxed) })
        });
        strong_before.checked_add(1) == Some(unsafe { (*strong_ptr).load(Relaxed) })
    })]
    #[cfg_attr(kani, kani::modifies(unsafe { arc_strong_ptr(ptr) }))]
    pub unsafe fn increment_strong_count_in(ptr: *const T, alloc: A)
    where
        A: AllocatorClone,
    /*@ req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?aid) &*& raw_count::<T>(t, ptr, true, aid); @*/
    /*@ ens thread_token(t) &*& raw_count::<T>(t, ptr, true, aid) &*& raw_count::<T>(t, ptr, true, aid); @*/
    /*@ on_unwind_ens thread_token(t); @*/
    {
        // Retain Arc, but don't touch refcount by wrapping in ManuallyDrop
        // SAFETY: Upheld by caller.
        /*@ std::alloc::arc_allocator_id(alloc); @*/
        let arc = unsafe { mem::ManuallyDrop::new(Arc::from_raw_in(ptr, alloc)) };
        /*@ close_points_to(&arc, 1/2); @*/
        /*@ let receiver = precreate_ref(&arc); @*/
        /*@ init_ref_readonly(receiver, 1/2); @*/
        /*@ assert [?f](*receiver |-> ?old); @*/
        /*@ let k = begin_lifetime(); @*/
        /*@ open <Arc<T, A>>.own(t, old); @*/
        /*@ publish_owner::<T>(t, old.ptr.as_ptr()); @*/
        /*@ open strong_handle::<T>(old.ptr.as_ptr() as pointer, t); @*/
        /*@ open exists::<header_ticket>(?h); @*/
        /*@ std::alloc::arc_allocator_id(old.alloc); @*/
        /*@ open_points_to(receiver); @*/
        /*@ let fields = arc_fields::<T, A>(receiver, old.ptr); @*/
        /*@ close [f]arc_fields::<T, A>(receiver, old.ptr)(); @*/
        /*@ close scaledp(f, fields)(); @*/
        /*@ borrow(k, scaledp(f, fields)); @*/
        /*@ full_borrow_into_frac(k, scaledp(f, fields)); @*/
        /*@ frac_borrow_implies_scaled(k, f, fields); @*/
        /*@ let allocator = std::alloc::arc_allocator_field::<A>(t, &(*receiver).alloc, old.alloc, aid, f); @*/
        /*@ close std::alloc::arc_allocator_field::<A>(t, &(*receiver).alloc, old.alloc, aid, f)(); @*/
        /*@ borrow(k, allocator); @*/
        /*@ std::alloc::arc_share_allocator_field(k, t, &(*receiver).alloc, old.alloc, aid, f); @*/
        /*@ borrow(k, held_count(h, true)); @*/
        /*@ full_borrow_into_frac(k, held_count(h, true)); @*/
        /*@ close exists::<header_ticket>(h); @*/
        /*@ close exists::<std::ptr::NonNull<ArcInner<T>>>(old.ptr); @*/
        /*@ close (<Arc<T, A>>.share)(k, t, receiver); @*/
        /*@ leak (<Arc<T, A>>.share)(k, t, receiver); @*/
        // Now increase refcount, but don't drop new refcount either
        let _arc_clone: mem::ManuallyDrop<_>;
        {
            /*@ let_lft 'call = k; @*/
            _arc_clone = arc.clone/*@::<Arc<T, A>, 'call>@*/();
        }
        /*@ let cloned = _arc_clone; @*/
        /*@ close clone_forwards_arc::<T, A>()(); @*/
        /*@ std::clone::forward_arc_post(k, t, receiver, cloned); @*/
        /*@ open [_]arc_clone_post::<T, A>()(k, receiver, cloned); @*/
        /*@ if old.ptr != cloned.ptr {
            let a = open_frac_borrow(k, fields, 1/2);
            let b = open_frac_borrow(k, arc_fields::<T, A>(receiver, cloned.ptr), 1/2);
            open [a]arc_fields::<T, A>(receiver, old.ptr)();
            open [b]arc_fields::<T, A>(receiver, cloned.ptr)();
        } @*/
        /*@ end_lifetime(k); @*/
        /*@ borrow_end(k, held_count(h, true)); @*/
        /*@ borrow_end(k, allocator); @*/
        /*@ open std::alloc::arc_allocator_field::<A>(t, &(*receiver).alloc, old.alloc, aid, f)(); @*/
        /*@ borrow_end(k, scaledp(f, fields)); @*/
        /*@ open scaledp(f, fields)(); @*/
        /*@ open [f]arc_fields::<T, A>(receiver, old.ptr)(); @*/
        /*@ close_points_to(receiver, f); @*/
        /*@ end_ref_readonly(receiver); @*/
        /*@ open_points_to(&arc); @*/
        /*@ close exists::<header_ticket>(h); @*/
        /*@ close strong_handle::<T>(old.ptr.as_ptr() as pointer, t); @*/
        /*@ published_owner::<T>(t, old.ptr.as_ptr()); @*/
        /*@ close <Arc<T, A>>.own(t, old); @*/
        /*@ detach_raw_arc(t, old); @*/
        /*@ detach_raw_arc(t, cloned); @*/
        /*@ leak std::alloc::Allocator(t, old.alloc, aid); @*/
        /*@ leak std::alloc::Allocator(t, cloned.alloc, aid); @*/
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
    #[requires(unsafe { arc_raw_valid(ptr) })]
    // A final decrement may destroy the value and deallocate the allocation.
    // Since the current Kani function-contract API has no `frees` clause, the
    // postcondition constrains only non-final decrements whose allocation survives.
    #[ensures(|_: &()| {
        let (strong_ptr, strong_before) = old({
            let strong_ptr = unsafe { arc_strong_ptr(ptr) };
            (strong_ptr, unsafe { (*strong_ptr).load(Relaxed) })
        });
        strong_before == 1 || {
            let strong_after = unsafe { (*strong_ptr).load(Relaxed) };
            strong_before.checked_sub(1) == Some(strong_after)
        }
    })]
    #[cfg_attr(kani, kani::modifies(unsafe { arc_strong_ptr(ptr) }))]
    pub unsafe fn decrement_strong_count_in(ptr: *const T, alloc: A)
    /*@ req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?aid) &*& raw_count::<T>(t, ptr, true, aid); @*/
    /*@ ens thread_token(t); @*/
    /*@ on_unwind_ens thread_token(t); @*/
    {
        // SAFETY: Upheld by caller.
        unsafe { drop(Arc::from_raw_in(ptr, alloc)) };
    }

    #[inline]
    fn inner<'a>(&'a self) -> &'a ArcInner<T>
    /*@ req [_]arc_receiver(?k, ?t, self, ?ptr, ?h) &*& [?q]lifetime_token(k); @*/
    /*@ ens [q]lifetime_token(k) &*& [_](<ArcInner<T>>.share)(k, t, result) &*&
            count_site(h, true, &(*result).strong) == true &*&
            count_site(h, false, &(*result).weak) == count_site(h, false, &(*ptr.as_ptr()).weak) &*&
            ref_origin(result) == ref_origin(ptr.as_ptr()) &*&
            ref_origin(&(*result).strong) == ref_origin(&(*ptr.as_ptr()).strong) &*&
            ref_origin(&(*result).weak) == ref_origin(&(*ptr.as_ptr()).weak) &*&
            ref_origin(&(*result).data) == ref_origin(&(*ptr.as_ptr()).data) &*&
            pointer_within_limits(&(*result).data) == true &*& [_](<T>.share)(k, t, &(*result).data) &*&
            pointer_within_limits(&(*result).strong) == true &*& pointer_within_limits(&(*result).weak) == true &*&
            [_](<std::sync::atomic::AtomicUsize>.share)(k, t, &(*result).strong) &*&
            [_](<std::sync::atomic::AtomicUsize>.share)(k, t, &(*result).weak); @*/
    /*@ on_unwind_ens false; @*/
    /*@ safety_proof {
        arc_shared_receiver('a, _t, self);
        call();
    } @*/
    {
        /*@ open [_]arc_receiver(k, t, self, ptr, h); @*/
        /*@ registered_counter_sites(ptr.as_ptr(), h); @*/
        /*@ share_count_word(k, t, ptr.as_ptr() as pointer, h, true, true, &(*ptr.as_ptr()).strong); @*/
        /*@ share_count_word(k, t, ptr.as_ptr() as pointer, h, true, false, &(*ptr.as_ptr()).weak); @*/
        /*@ open [_]header_at(ptr.as_ptr() as pointer, h); @*/
        /*@ open [_]heap_payload_view::<T>(t, ptr.as_ptr() as pointer, heap_payload_site(h)); @*/
        /*@ match h {
            NoHeader => {}
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                match b {
                    StaticBacking => {
                        produce_lifetime_token_static();
                        assert [?s]lifetime_token('static);
                        close lifetime_token_(s, 'static)();
                        borrow(k, lifetime_token_(s, 'static));
                        full_borrow_into_frac(k, lifetime_token_(s, 'static));
                        frac_borrow_lft_incl(k, s, 'static);
                        leak borrow_end_token(k, lifetime_token_(s, 'static));
                    }
                    HeapBacking(dk, loan, sharing, storage) => {}
                }
            }
        } @*/
        /*@ let dk = payload_lifetime(heap_payload_site(h)); @*/
        /*@ produce_type_interp::<T>(); @*/
        /*@ let part = open_count_part(k, held_count(h, true), q); @*/
        /*@ read_published_fields(ptr.as_ptr() as pointer, h, part); @*/
        /*@ close_count_part(k, held_count(h, true), part); @*/
        /*@ std::conditional_share_elim::<T>(published_fields(heap_payload_site(h)), dk, t, &(*ptr.as_ptr()).data); @*/
        /*@ share_mono::<T>(dk, k, t, &(*ptr.as_ptr()).data); @*/
        /*@ frac_borrow_mono(dk, k, header_padding::<T>(ptr.as_ptr())); @*/
        /*@ let f = open_frac_borrow(k, arc_fields::<T, A>(self, ptr), q/2); @*/
        /*@ open [f]arc_fields::<T, A>(self, ptr)(); @*/
        /*@ points_to_limits(&(*self).ptr); @*/
        /*@ let ptr_ref = precreate_ref(&(*self).ptr); @*/
        /*@ init_ref_readonly(ptr_ref, 1/2); @*/
        /*@ let header_tag = precreate_ref(ptr.as_ptr()); @*/
        /*@ close (<ArcInner<T>>.share)(k, t, ptr.as_ptr()); @*/
        /*@ leak (<ArcInner<T>>.share)(k, t, ptr.as_ptr()); @*/
        /*@ produce_type_interp::<ArcInner<T>>(); @*/
        /*@ init_ref_share::<ArcInner<T>>(k, t, header_tag); @*/
        /*@ open [_](<ArcInner<T>>.share)(k, t, header_tag); @*/
        /*@ leak type_interp::<ArcInner<T>>(); @*/
        /*@ let init = open_frac_borrow(k, ref_initialized_(header_tag), q/4); @*/
        /*@ open [init]ref_initialized_::<ArcInner<T>>(header_tag)(); @*/
        // SAFETY: While this arc is alive we're guaranteed
        // that the inner pointer is valid. Furthermore, we know that the
        // `ArcInner` structure itself is `Sync` if the inner data is
        // `Sync` as well, so we're ok loaning out an immutable pointer to these
        // contents.
        let inner;
        {
            /*@ let_lft 'out = k; @*/
            /*@ close std::ptr::nonnull_read(k, t, header_tag, false); @*/
            inner = unsafe { self.ptr.as_ref/*@::<ArcInner<T>, 'out, 'out>@*/() };
        }
        /*@ open std::ptr::nonnull_read(k, t, header_tag, false); @*/
        /*@ close [init]ref_initialized_::<ArcInner<T>>(header_tag)(); @*/
        /*@ close_frac_borrow(init, ref_initialized_(header_tag)); @*/
        /*@ leak type_interp::<T>(); @*/
        /*@ end_ref_readonly(ptr_ref); @*/
        /*@ close [f]arc_fields::<T, A>(self, ptr)(); @*/
        /*@ close_frac_borrow(f, arc_fields::<T, A>(self, ptr)); @*/
        inner
    }

    // Non-inlined part of `drop`.
    #[inline(never)]
    unsafe fn drop_slow(&mut self)
    /*@ req thread_token(?t) &*& *self |-> ?v &*&
            std::alloc::Allocator(t, v.alloc, ?aid) &*& matching_allocator(v.ptr.as_ptr() as pointer, aid) == true &*&
            exists::<header_ticket>(?h) &*& heap_header(h) == true &*& [_]header_at(v.ptr.as_ptr() as pointer, h) &*&
            [_]heap_payload_view::<T>(t, v.ptr.as_ptr() as pointer, heap_payload_site(h)) &*& pending_implicit(t, v.ptr, h) &*& header_padding::<T>(v.ptr.as_ptr())() &*&
            arc_payload::<T>(t, &(*v.ptr.as_ptr()).data)(); @*/
    /*@ ens thread_token(t) &*& (*self).ptr |-> v.ptr &*& struct_Arc_padding::<T, A>(self) &*&
            std::alloc::ref_Allocator_end_token_at_lifetime::<A>(t, ?tag, &(*self).alloc, aid, ?k) &*& ref_initialized(tag) &*& lifetime_token(k); @*/
    /*@ on_unwind_ens thread_token(t) &*& (*self).ptr |-> v.ptr &*& struct_Arc_padding::<T, A>(self) &*&
            std::alloc::ref_Allocator_end_token_at_lifetime::<A>(t, ?tag, &(*self).alloc, aid, ?k) &*& ref_initialized(tag) &*& lifetime_token(k); @*/
    {
        // Drop the weak ref collectively held by all strong references when this
        // variable goes out of scope. This ensures that the memory is deallocated
        // even if the destructor of `T` panics.
        // Take a reference to `self.alloc` instead of cloning because 1. it'll last long
        // enough, and 2. you should be able to drop `Arc`s with unclonable allocators
        /*@ open_points_to(self); @*/
        /*@ open exists::<header_ticket>(h); @*/
        /*@ let allocator_ref = precreate_ref(&(*self).alloc); @*/
        /*@ let cleanup = begin_lifetime(); @*/
        {
            /*@ let_lft 'guard = cleanup; @*/
            /*@ std::alloc::init_ref_Allocator_at_lifetime::<'guard, A>(allocator_ref); @*/
            let _weak = Weak { ptr: self.ptr, alloc: &self.alloc };
            /*@ open arc_payload::<T>(t, &(*v.ptr.as_ptr()).data)(); @*/

            // Destroy the data at this time, even though we must not free the box
            // allocation itself (there might still be weak pointers lying around).
            // We cannot use `get_mut_unchecked` here, because `self.alloc` is borrowed.
            // ignore-tidy-undocumented-unsafe
            /*@ close exists::<header_ticket>(h); @*/
            unsafe { drop_with_weak__VeriFast_wrapper/*@::<T, &'guard A>@*/(self.ptr.as_ptr(), _weak) };
        }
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
    pub fn ptr_eq(this: &Self, other: &Self) -> bool {
        ptr::addr_eq(this.ptr.as_ptr(), other.ptr.as_ptr())
    }
}

/*@
pred drop_slow_end<T, A>(t: thread_id_t, l: *Arc<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>, aid: std::alloc::alloc_id_t) =
    (*l).ptr |-> ptr &*& struct_Arc_padding::<T, A>(l) &*&
    std::alloc::ref_Allocator_end_token_at_lifetime::<A>(t, ?tag, &(*l).alloc, aid, ?k) &*& ref_initialized(tag) &*& lifetime_token(k);

lem finish_drop_slow<T: ?Sized, A>(t: thread_id_t, l: *Arc<T, A>)
    nonghost_callers_only
    req drop_slow_end(t, l, ?ptr, ?aid);
    ens *l |-> ?v &*& v.ptr == ptr &*& std::alloc::Allocator(t, v.alloc, aid);
{
    open drop_slow_end(t, l, ptr, aid);
    assert lifetime_token(?k);
    end_lifetime(k);
    std::alloc::end_ref_Allocator_at_lifetime::<A>();
    close_points_to(l);
}
@*/

unsafe fn drop_with_weak__VeriFast_wrapper<T: ?Sized, B: Allocator>(p: *mut ArcInner<T>, _weak: Weak<T, B>)
/*@ req thread_token(?t) &*& pointer_within_limits(&(*p).data) == true &*& *(&(*p).data) |-> ?v &*& <T>.own(t, v) &*& std::alloc::Allocator(t, _weak.alloc, ?aid) &*& matching_allocator(_weak.ptr.as_ptr() as pointer, aid) == true &*& p == _weak.ptr.as_ptr() &*&
        exists::<header_ticket>(?h) &*& [_]header_at(p as pointer, h) &*& [_]heap_payload_view::<T>(t, p as pointer, heap_payload_site(h)) &*& pending_implicit(t, _weak.ptr, h) &*& header_padding::<T>(p)(); @*/
/*@ ens thread_token(t); @*/
/*@ on_unwind_ens thread_token(t); @*/
{
    /*@ open exists::<header_ticket>(h); @*/
    unsafe { ptr::drop_in_place(&mut (*p).data) };
    /*@ assert [?arg](*&_weak |-> ?owner); @*/
    /*@ return_payload_storage(t, owner.ptr, h); @*/
    /*@ own_implicit_weak(t, owner); @*/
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
    unsafe fn allocate_for_ptr_in(ptr: *const T, alloc: &A) -> *mut ArcInner<T> {
        // Allocate for the `ArcInner<T>` using the given value.
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Arc::allocate_for_layout(
                Layout::for_value_raw(ptr),
                |layout| alloc.allocate(layout),
                |mem| mem.with_metadata_of(ptr as *const ArcInner<T>),
            )
        }
    }

    #[cfg(not(no_global_oom_handling))]
    fn from_box_in(src: Box<T, A>) -> Arc<T, A> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let value_size = size_of_val(&*src);
            let ptr = Self::allocate_for_ptr_in(&*src, Box::allocator(&src));

            // Copy value as bytes
            ptr::copy_nonoverlapping(
                (&raw const *src) as *const u8,
                (&raw mut (*ptr).data) as *mut u8,
                value_size,
            );

            // Free the allocation without dropping its contents
            let (bptr, alloc) = Box::into_raw_with_allocator(src);
            let src = Box::from_raw_in(bptr as *mut mem::ManuallyDrop<T>, &alloc);
            drop(src);

            Self::from_ptr_in(ptr, alloc)
        }
    }
}

impl<T> Arc<[T]> {
    /// Allocates an `ArcInner<[T]>` with the given length.
    #[cfg(not(no_global_oom_handling))]
    unsafe fn allocate_for_slice(len: usize) -> *mut ArcInner<[T]> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Self::allocate_for_layout(
                Layout::array::<T>(len).unwrap(),
                |layout| Global.allocate(layout),
                |mem| mem.cast::<T>().cast_slice(len) as *mut ArcInner<[T]>,
            )
        }
    }

    /// Copy elements from slice into newly allocated `Arc<[T]>`
    ///
    /// Unsafe because the caller must either take ownership, bind `T: Copy` or
    /// bind `T: TrivialClone`.
    #[cfg(not(no_global_oom_handling))]
    unsafe fn copy_from_slice(v: &[T]) -> Arc<[T]> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let ptr = Self::allocate_for_slice(v.len());

            ptr::copy_nonoverlapping(v.as_ptr(), (&raw mut (*ptr).data) as *mut T, v.len());

            Self::from_ptr(ptr)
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
    unsafe fn allocate_for_slice_in(len: usize, alloc: &A) -> *mut ArcInner<[T]> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            Arc::allocate_for_layout(
                Layout::array::<T>(len).unwrap(),
                |layout| alloc.allocate(layout),
                |mem| mem.cast::<T>().cast_slice(len) as *mut ArcInner<[T]>,
            )
        }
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
    fn from_slice(v: &[T]) -> Self {
        // SAFETY: `T` implements `TrivialClone`, so this is sound and equivalent
        // to the above.
        unsafe { Arc::copy_from_slice(v) }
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
    /*@ req thread_token(?t) &*& [_](<Arc<T, A>>.share)('a, t, self) &*& [?q]lifetime_token('a); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <Arc<T, A>>.own(t, result) &*& [_](<Arc<T, A>>.arc_clone_post)('a, self, result); @*/
    /*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& typeid(A) != typeid(std::alloc::Global) &*&
            exists::<header_ticket>(?fresh) &*& held_count(fresh, true)() &*& owner_binding(fresh, t)(); @*/
    /*@ safety_proof {
        call();
    } @*/
    {
        /*@ let k = 'a; @*/
        /*@ arc_shared_receiver(k, t, self); @*/
        /*@ assert [_]identified_arc_receiver(k, t, self, ?stored, ?h); @*/
        /*@ open [_]identified_arc_receiver(k, t, self, stored, h); @*/
        // Using a relaxed ordering is alright here, as knowledge of the
        // original reference prevents other threads from erroneously deleting
        // the object.
        //
        // As explained in the [Boost documentation][1], Increasing the
        // reference counter can always be done with memory_order_relaxed: New
        // references to an object can only be formed from an existing
        // reference, and passing an existing reference from one thread to
        // another must already provide any required synchronization.
        //
        // [1]: (www.boost.org/doc/libs/1_55_0/doc/html/atomic/usage_examples.html)
        let inner = self.inner(); //~ignore_ref_creation
        /*@ let field = begin_atomic_projection(k, t, &(*inner).strong); @*/
        /*@ open [_]header_at(stored.as_ptr() as pointer, h); @*/
        /*@ match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {} } @*/
        /*@ let part = open_count_part(k, held_count(h, true), q/4); @*/
        /*@ prepare_clone(t, field, stored.as_ptr() as pointer, h, true, part); @*/
        let old_size = inner.strong.fetch_add(1, Relaxed);
        /*@ finish_clone(t, field, stored.as_ptr() as pointer, h, true, part, old_size); @*/
        /*@ close_count_part(k, held_count(h, true), part); @*/
        /*@ end_atomic_projection(field); @*/

        // However we need to guard against massive refcounts in case someone is `mem::forget`ing
        // Arcs. If we don't do this the count can overflow and users will use-after free. This
        // branch will never be taken in any realistic program. We abort because such a program is
        // incredibly degenerate, and we don't care to support it.
        //
        // This check is not 100% water-proof: we error when the refcount grows beyond `isize::MAX`.
        // But we do that check *after* having done the increment, so there is a chance here that
        // the worst already happened and we actually do overflow the `usize` counter. However, that
        // requires the counter to grow from `isize::MAX` to `usize::MAX` between the increment
        // above and the `abort` below, which seems exceedingly unlikely.
        //
        // This is a global invariant, and also applies when using a compare-exchange loop to increment
        // counters in other methods.
        // Otherwise, the counter could be brought to an almost-overflow using a compare-exchange loop,
        // and then overflow using a few `fetch_add`s.
        if old_size > MAX_REFCOUNT {
            intrinsics::abort_immediate();
        }

        // SAFETY: Pointer is valid & allocator corresponds to the one used to allocate it.
        /*@ open [_]arc_receiver(k, t, self, stored, h); @*/
        /*@ arc_shared_allocator(k, t, self, stored, q/2); @*/
        /*@ let f = open_frac_borrow(k, arc_fields::<T, A>(self, stored), q/2); @*/
        /*@ open [f]arc_fields::<T, A>(self, stored)(); @*/
        let ptr = self.ptr;
        /*@ close [f]arc_fields::<T, A>(self, stored)(); @*/
        /*@ close_frac_borrow(f, arc_fields::<T, A>(self, stored)); @*/
        /*@ open [_](<Arc<T, A>>.share)(k, t, self); @*/
        /*@ let tag = precreate_ref(&(*self).alloc); @*/
        /*@ std::alloc::init_ref_Allocator_share(k, t, tag); @*/
        /*@ std::alloc::close_Allocator_share(k, t, tag); @*/
        /*@ std::alloc::arc_allocator_share_id::<A>(tag); @*/
        /*@ let a = open_frac_borrow(k, ref_initialized_(tag), q/2); @*/
        /*@ open [a]ref_initialized_::<A>(tag)(); @*/
        let allocator = &self.alloc;
        /*@ close [a]ref_initialized_::<A>(tag)(); @*/
        /*@ close_frac_borrow(a, ref_initialized_(tag)); @*/
        let alloc = allocator.clone/*@::<A, 'a>@*/();
        let cloned = unsafe { Self::from_inner_in(ptr, alloc) };
        /*@ std::alloc::open_Allocator_own(alloc); @*/
        /*@ std::alloc::arc_allocator_id::<A>(alloc); @*/
        /*@ std::ptr::close_NonNull_own::<ArcInner<T>>(t, ptr); @*/
        /*@ close strong_handle::<T>(stored.as_ptr() as pointer, t); @*/
        /*@ published_owner::<T>(t, stored.as_ptr()); @*/
        /*@ close <Arc<T, A>>.own(t, cloned); @*/
        /*@ let returned = cloned; @*/
        /*@ close arc_clone_post::<T, A>()('a, self, returned); @*/
        /*@ leak arc_clone_post::<T, A>()('a, self, returned); @*/
        cloned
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
    /*@ req thread_token(?t) &*& [_]arc_receiver(?k, t, self, ?ptr, ?h) &*& [?q]lifetime_token(k); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token(k) &*& [_](<T>.share)(k, t, result) &*&
            (result as pointer).metadata == (ptr.as_ptr() as pointer).metadata; @*/
    /*@ on_unwind_ens false; @*/
    /*@ safety_proof { arc_shared_receiver('a, _t, self); call(); } @*/
    {
        let inner = self.inner(); //~ignore_ref_creation
        /*@ let tag = precreate_ref(&(*inner).data); @*/
        /*@ produce_type_interp::<T>(); @*/
        /*@ init_ref_share::<T>(k, t, tag); @*/
        /*@ let f = open_frac_borrow(k, ref_initialized_(tag), q/2); @*/
        /*@ open [f]ref_initialized_::<T>(tag)(); @*/
        let data = &inner.data;
        /*@ close [f]ref_initialized_::<T>(tag)(); @*/
        /*@ close_frac_borrow(f, ref_initialized_(tag)); @*/
        /*@ leak type_interp::<T>(); @*/
        data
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
    /*@ req thread_token(?t) &*& full_borrow('a, Arc_full_borrow_content::<T, A>(t, this)) &*& [?q]lifetime_token('a); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <std::option::Option<&'a mut T>>.own(t, result); @*/
    /*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a); @*/
    {
        /*@ let k = 'a; @*/
        /*@ open_full_borrow_strong_(k, Arc_full_borrow_content::<T, A>(t, this)); @*/
        /*@ open Arc_full_borrow_content::<T, A>(t, this)(); @*/
        /*@ assert *this |-> ?value; @*/
        /*@ let local = begin_lifetime(); @*/
        /*@ open <Arc<T, A>>.own(t, value); @*/
        /*@ publish_owner::<T>(t, value.ptr.as_ptr()); @*/
        /*@ open strong_handle::<T>(value.ptr.as_ptr() as pointer, t); @*/
        /*@ open exists::<header_ticket>(?h); @*/
        /*@ let query = name_owner_query(h, t, k, this); @*/
        /*@ let tag = precreate_ref(this); @*/
        /*@ init_ref_readonly(tag, 1/2); @*/
        /*@ close arc_owner_context::<T>(value.ptr, h, t)(); @*/
        /*@ borrow_arc_receiver_fields(local, t, tag, h); @*/
        /*@ open arc_receiver_loan_end(local, t, tag, value, 1/2, h); @*/
        /*@ open arc_owner_context::<T>(value.ptr, h, t)(); @*/
        /*@ start_owner_query(h, t, query); @*/
        /*@ registered_counter_sites(value.ptr.as_ptr(), h); @*/
        /*@ match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {} } @*/
        /*@ close exists::<option<i32>>(some(query)); @*/
        let unique = Self::is_unique(this);
        /*@ if unique {
            open [_]observed_one_after_weak_cas(t, value.ptr, h, some(query));
            if !heap_header(h) {
                open std::sync::atomic::query_read(some(query), t, ref_origin(&(*value.ptr.as_ptr()).strong), 1);
                open query_remainder(h, query, t);
                let strong = ref_origin(&(*value.ptr.as_ptr()).strong);
                merge_fractions std::sync::atomic::query_descriptor(query, _, _);
                assert [_]std::sync::atomic::query_descriptor(query, ?slot, ?window);
                assert ghost_cell(slot, some(std::sync::atomic::ReadSample(strong, ?history, std::sync::atomic::Publication(1, ?view))));
                match window {
                    none => {}
                    some(w) => {
                        static_one_predates_handle(history, w, t, view);
                    }
                }
            }
        } @*/
        /*@ return_query_pin(h, query, t); @*/
        /*@ close arc_owner_context::<T>(value.ptr, h, t)(); @*/
        /*@ close arc_receiver_loan_end(local, t, tag, value, 1/2, h); @*/
        /*@ end_lifetime(local); @*/
        /*@ restore_arc_receiver_parts(local, t, tag); @*/
        /*@ end_ref_readonly(tag); @*/
        /*@ open arc_owner_context::<T>(value.ptr, h, t)(); @*/
        if unique {
            /*@ let restore = std::sync::atomic::restore_owner(k, Arc_full_borrow_content::<T, A>(t, this), q); @*/
            /*@ produce_type_interp::<T>(); @*/
            /*@ close take_owner_read::<T>(t, value.ptr.as_ptr(), h, query, restore)(); @*/
            /*@ unpublish_owner::<T>(t, value.ptr.as_ptr(), h, query, restore); @*/
            /*@ open private_payload::<T>(t, value.ptr.as_ptr(), restore)(); @*/
            /*@ open std::sync::atomic::restore_owner(k, Arc_full_borrow_content::<T, A>(t, this), q)(); @*/
            /*@ open exists::<private_header>(?words); @*/
            /*@ lend_arc_payload(k, t, this, words); @*/
            /*@ close exists::<std::ptr::NonNull<ArcInner<T>>>(value.ptr); @*/
            // SAFETY: We're guaranteed that the pointer
            // returned is the *only* pointer that will ever be returned to T. Our
            // reference count is guaranteed to be 1 at this point, and we required
            // the Arc itself to be `mut`, so we're returning the only possible
            // reference to the inner data.
            let data = unsafe { Arc::get_mut_unchecked(this) };
            /*@ close_ref_mut_own::<'a, T>(t, data); @*/
            /*@ close <std::option::Option<&'a mut T>>.own(t, std::option::Option::Some(data)); @*/
            Some(data)
        } else {
            /*@ open owner_query(h, t, query, _); @*/
            /*@ match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => { std::sync::atomic::cancel_owner_read(); } } @*/
            /*@ open std::sync::atomic::restore_owner(k, Arc_full_borrow_content::<T, A>(t, this), q)(); @*/
            /*@ close exists::<header_ticket>(h); @*/
            /*@ close strong_handle::<T>(value.ptr.as_ptr() as pointer, t); @*/
            /*@ published_owner::<T>(t, value.ptr.as_ptr()); @*/
            /*@ close <Arc<T, A>>.own(t, value); @*/
            /*@ split_exclusive_arc(k, t, this); @*/
            /*@ leak full_borrow(k, arc_exclusive_fields::<T, A>(t, this, value.ptr)); @*/
            /*@ close <std::option::Option<&'a mut T>>.own(t, std::option::Option::None); @*/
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
    #[requires({
        let inner = this.ptr.as_ptr();
        let data = unsafe { &raw mut (*inner).data };
        kani::mem::can_dereference(inner)
            && kani::mem::can_dereference(data)
            && kani::mem::can_write(data)
    })]
    #[ensures(|result: &&mut T| {
        let inner = old(this.ptr.as_ptr());
        let data = unsafe { &raw const (*inner).data };
        core::ptr::eq((*result) as *const T, data)
    })]
    pub unsafe fn get_mut_unchecked(this: &mut Self) -> &mut T
    /*@ req thread_token(?t) &*& exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr) &*&
            [_]frac_borrow(?k, arc_pointer::<T, A>(this, ptr)) &*& [?q]lifetime_token(k) &*&
            [_]header_at(ptr.as_ptr() as pointer, ?h) &*& heap_header(h) == true &*&
            pointer_within_limits(&(*ptr.as_ptr()).data) == true &*&
            full_borrow(k, (<T>.full_borrow_content)(t, &(*ptr.as_ptr()).data)); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token(k) &*& full_borrow(k, (<T>.full_borrow_content)(t, result)) &*&
            result == &(*ptr.as_ptr()).data &*& ref_origin(result) == ref_origin(&(*ptr.as_ptr()).data); @*/
    /*@ on_unwind_ens false; @*/
    {
        /*@ let f = open_frac_borrow(k, arc_pointer::<T, A>(this, ptr), q/2); @*/
        /*@ open [f]arc_pointer::<T, A>(this, ptr)(); @*/
        /*@ points_to_limits(&(*this).ptr); @*/
        // We are careful to *not* create a reference covering the "count" fields, as
        // this would alias with concurrent access to the reference counts (e.g. by `Weak`).
        // ignore-tidy-undocumented-unsafe
        let data = unsafe { &mut (*this.ptr.as_ptr()).data };
        /*@ close [f]arc_pointer::<T, A>(this, ptr)(); @*/
        /*@ close_frac_borrow(f, arc_pointer::<T, A>(this, ptr)); @*/
        data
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
    /*@ req [_]identified_arc_receiver(?k, ?t, this, ?ptr, ?h) &*& [?q]lifetime_token(k) &*& exists::<option<i32>>(?query) &*&
            (match query { none => thread_token(t), some(id) => std::sync::atomic::query_thread(t, id, ref_origin(&(*ptr.as_ptr()).strong), ref_origin(&(*ptr.as_ptr()).weak)) }) &*& [_]query_for(query, h) &*& std::sync::atomic::query_start(query); @*/
    /*@ ens (match query { none => thread_token(t), some(id) => if result {
            std::sync::atomic::unlocked_read_thread(t, id, ref_origin(&(*ptr.as_ptr()).strong), ref_origin(&(*ptr.as_ptr()).weak))
        } else { thread_token(t) } }) &*& [q]lifetime_token(k) &*& std::sync::atomic::query_pin(query) &*& if result {
            std::sync::atomic::query_read(query, t, ref_origin(&(*ptr.as_ptr()).strong), 1) &*& [_]observed_one_after_weak_cas(t, ptr, h, query) } else { true }; @*/
    /*@ on_unwind_ens false; @*/
    /*@ safety_proof {
        arc_shared_receiver('a, _t, this);
        assert [_]identified_arc_receiver('a, _t, this, ?ptr, ?h);
        close exists::<option<i32>>(none);
        match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            close std::sync::atomic::query_word(none, gen, ref_origin(sp), root);
            leak std::sync::atomic::query_word(none, gen, ref_origin(sp), root);
        } }
        close query_for(none, h);
        leak query_for(none, h);
        close std::sync::atomic::query_pin(none);
        close std::sync::atomic::query_start(none);
        let r = call();
        open std::sync::atomic::query_pin(none);
        if r { open std::sync::atomic::query_read(none, _t, ref_origin(&(*ptr.as_ptr()).strong), 1); }
    } @*/
    {
        /*@ open [_]identified_arc_receiver(k, t, this, ptr, h); @*/
        /*@ registered_counter_sites(ptr.as_ptr(), h); @*/
        // lock the weak pointer count if we appear to be the sole weak pointer
        // holder.
        //
        // The acquire label here ensures a happens-before relationship with any
        // writes to `strong` (in particular in `Weak::upgrade`) prior to decrements
        // of the `weak` count (via `Weak::drop`, which uses release). If the upgraded
        // weak ref was never dropped, the CAS here will fail so we do not care to synchronize.
        let inner = this.inner(); //~ignore_ref_creation
        /*@ let weak_tag = begin_atomic_projection(k, t, &(*inner).weak); @*/
        /*@ let lock_word = ref_origin(&(*inner).weak); @*/
        /*@ let part = open_count_part(k, held_count(h, true), q/4); @*/
        /*@ open [_]header_at(ptr.as_ptr() as pointer, h); @*/
        /*@ match h {
            NoHeader => {}
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                assert [_]ghost_cell::<pair<i32, i32>>(state, ?ids);
                match ids { pair(lease, phase_id) => {} }
                prepare_weak_lock(t, weak_tag, ptr.as_ptr() as pointer, sp, wp, state, sid, wid, gen, origin, root, b, fst(ids), f, part);
            }
        } @*/
        /*@ match query { none => {} some(id) => {} } @*/
        /*@ close exists::<option<std::sync::atomic::unlock_read>>(std::sync::atomic::query_unlock(query, ref_origin(&(*ptr.as_ptr()).strong), lock_word)); @*/
        let locked = inner.weak.compare_exchange(1, usize::MAX, Acquire, Relaxed);
        let acquired = locked.is_ok();
        /*@ open std::sync::atomic::cas_return(locked, ?reply); @*/
        /*@ open std::sync::atomic::after(_, _, _, _, _, _); @*/
        /*@ open exists::<usize>(?old); @*/
        /*@ open exists::<list<pred()>>(?prior); @*/
        /*@ match h {
            NoHeader => {}
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                assert [_]ghost_cell::<pair<i32, i32>>(state, ?ids);
                if acquired {
                    open std::sync::atomic::tickets(cons(std::sync::atomic::LockReceipt(fst(ids), f, part), nil));
                } else {
                    open std::sync::atomic::tickets(cons(std::sync::atomic::CountPart(counted_lifetime(b), sid, f, gen as usize, part), nil));
                    match b { HeapBacking(dk, end, shared, storage) => {} StaticBacking => {} }
                    close [part]held_count(h, true)();
                    close_count_part(k, held_count(h, true), part);
                }
                open std::sync::atomic::tickets(nil);
            }
        } @*/
        /*@ end_atomic_projection(weak_tag); @*/
        if acquired {
            // This needs to be an `Acquire` to synchronize with the decrement of the `strong`
            // counter in `drop` -- the only access that happens when any but the last reference
            // is being dropped.
            let inner = this.inner(); //~ignore_ref_creation
            let locked_header = inner;
            /*@ let strong_tag = begin_atomic_projection(k, t, &(*locked_header).strong); @*/
            /*@ match h {
                NoHeader => {}
                HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                    assert [_]ghost_cell::<pair<i32, i32>>(state, ?ids);
                    prepare_locked_load(t, strong_tag, ptr.as_ptr() as pointer, sp, wp, state, sid, wid, gen, origin, root, b, fst(ids), f, part, query);
                }
            } @*/
            let observed = locked_header.strong.load(Acquire);
            /*@ read_under_weak_lock(t, strong_tag, lock_word, query, observed); @*/
            /*@ open std::sync::atomic::after(_, _, _, _, _, _); @*/
            /*@ open exists::<usize>(_); @*/
            /*@ open exists::<list<pred()>>(_); @*/
            /*@ open std::sync::atomic::tickets(cons(_, cons(_, nil))); @*/
            /*@ open std::sync::atomic::tickets(cons(_, nil)); @*/
            /*@ open std::sync::atomic::tickets(nil); @*/
            let unique = observed == 1;
            /*@ end_atomic_projection(strong_tag); @*/

            // The release write here synchronizes with a read in `downgrade`,
            // effectively preventing the above read of `strong` from happening
            // after the write.
            let inner = this.inner(); //~ignore_ref_creation
            let unlocked_header = inner;
            /*@ let release_tag = begin_atomic_projection(k, t, &(*unlocked_header).weak); @*/
            /*@ match h {
                NoHeader => {}
                HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                    assert [_]ghost_cell::<pair<i32, i32>>(state, ?ids);
                    prepare_weak_unlock(t, release_tag, ptr.as_ptr() as pointer, sp, wp, state, sid, wid, gen,
                        origin, root, b, fst(ids), f, part, prior);
                }
            } @*/
            /*@ let job = std::sync::atomic::unlock_from(std::sync::atomic::ObserveAfterCas(lock_word, 1, usize::MAX, t, query), ref_origin(strong_tag), observed); @*/
            /*@ match query { none => {} some(id) => {} } @*/
            /*@ close std::sync::atomic::store_thread(t, release_tag, 1, job); @*/
            /*@ close exists::<option<std::sync::atomic::unlock_read>>(job); @*/
            unlocked_header.weak.store(1, Release); // release the lock
            /*@ open std::sync::atomic::after(_, _, _, _, _, _); @*/
            /*@ open exists::<usize>(?unlocked); @*/
            /*@ open std::sync::atomic::stored_thread(t, release_tag, unlocked, job); @*/
            /*@ open exists::<list<pred()>>(_); @*/
            /*@ match h {
                NoHeader => {}
                HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                    open std::sync::atomic::tickets(cons(std::sync::atomic::CountPart(counted_lifetime(b), sid, f, gen as usize, part), nil));
                    open std::sync::atomic::tickets(nil);
                    match b { HeapBacking(dk, end, shared, storage) => {} StaticBacking => {} }
                    close [part]held_count(h, true)();
                }
            } @*/
            /*@ close_count_part(k, held_count(h, true), part); @*/
            /*@ end_atomic_projection(release_tag); @*/
            /*@ if unique {
                assert pointer_within_limits(ref_origin(&(*unlocked_header).data)) == true;
                assert pointer_within_limits(ref_origin(&(*ptr.as_ptr()).data)) == true;
                close observed_one_after_weak_cas(t, ptr, h, query);
                leak observed_one_after_weak_cas(t, ptr, h, query);
            } @*/
            /*@ if !unique { leak std::sync::atomic::query_read(query, t, _, observed); } @*/
            unique
        } else {
            /*@ open std::sync::atomic::query_start(query); @*/
            /*@ match query { none => {} some(id) => { leak ghost_cell::<option<std::sync::atomic::read_sample>>(_, _); } } @*/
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
    /*@ req thread_token(?t) &*& Arc_full_borrow_content::<T, A>(t, self)(); @*/
    /*@ ens thread_token(t) &*& (*self).ptr |-> ?p &*& <std::ptr::NonNull<ArcInner<T>>>.own(t, p) &*&
            (*self).alloc |-> ?a &*& <A>.own(t, a) &*& struct_Arc_padding::<T, A>(self); @*/
    /*@ on_unwind_ens thread_token(t) &*& (*self).ptr |-> ?p &*& <std::ptr::NonNull<ArcInner<T>>>.own(t, p) &*&
            (*self).alloc |-> ?a &*& <A>.own(t, a) &*& struct_Arc_padding::<T, A>(self); @*/
    {
        /*@ let receiver = precreate_ref(self); @*/
        /*@ let k = begin_lifetime(); @*/
        /*@ open Arc_full_borrow_content::<T, A>(t, self)(); @*/
        /*@ assert *self |-> ?owner; @*/
        /*@ init_ref_readonly(receiver, 1/2); @*/
        /*@ borrow_arc_receiver(k, t, receiver); @*/
        /*@ open arc_receiver_loan_end(k, t, receiver, owner, 1/2, ?h); @*/
        /*@ open arc_owner_context::<T>(owner.ptr, h, t)(); @*/
        // Because `fetch_sub` is already atomic, we do not need to synchronize
        // with other threads unless we are going to delete the object. This
        // same logic applies to the below `fetch_sub` to the `weak` count.
        let inner = self.inner();
        /*@ let field = begin_atomic_projection(k, t, &(*inner).strong); @*/
        let old = inner.strong.fetch_sub(1, {
            /*@ end_atomic_projection(field); @*/
            /*@ end_lifetime(k); @*/
            /*@ borrow_end(k, held_count(h, true)); @*/
            /*@ borrow_end(k, scaledp(1/2, arc_fields::<T, A>(receiver, owner.ptr))); @*/
            /*@ open scaledp(1/2, arc_fields::<T, A>(receiver, owner.ptr))(); @*/
            /*@ open [1/2]arc_fields::<T, A>(receiver, owner.ptr)(); @*/
            /*@ close_points_to(receiver, 1/2); @*/
            /*@ end_ref_readonly(receiver); @*/
            /*@ open [_]header_at(owner.ptr.as_ptr() as pointer, h); @*/
            /*@ match h {
                NoHeader => {}
                HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                    match b {
                        StaticBacking => {
                            open static_creation(h, t);
                            prepare_static_decrement(t, field, owner.ptr.as_ptr() as pointer, sp, wp, state, sid, wid, gen, origin, f);
                        }
                        HeapBacking(dk, end, shared, storage) => {
                            open static_creation(h, t);
                            prepare_heap_retirement(t, field, owner.ptr.as_ptr() as pointer, sp, wp, state, sid, wid, gen, origin,
                                dk, end, shared, storage, f, false);
                        }

                    }
                }
            } @*/
            Release
        });
        /*@ match h {
            NoHeader => {}
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                match b {
                    StaticBacking => { finish_static_decrement(t, field, old); }
                    HeapBacking(dk, end, shared, storage) => {
                        finish_heap_release(t, field, last_heap_strong(dk, end, wid, gen), old,
                            cons(std::sync::atomic::CountPart(some(dk), sid, f, gen as usize, 1), nil));
                    }

                }
            }
        } @*/
        if old != 1 {
            /*@ leak owner_binding(h, t)(); @*/
            /*@ std::alloc::Allocator_to_own(owner.alloc); @*/
            /*@ open_points_to(self); @*/
            return;
        }

        // This fence is needed to prevent reordering of use of the data and
        // deletion of the data. Because it is marked `Release`, the decreasing
        // of the reference count synchronizes with this `Acquire` fence. This
        // means that use of the data happens before decreasing the reference
        // count, which happens before this fence, which happens before the
        // deletion of the data.
        //
        // As explained in the [Boost documentation][1],
        //
        // > It is important to enforce any possible access to the object in one
        // > thread (through an existing reference) to *happen before* deleting
        // > the object in a different thread. This is achieved by a "release"
        // > operation after dropping a reference (any access to the object
        // > through this reference must obviously happened before), and an
        // > "acquire" operation before deleting the object.
        //
        // In particular, while the contents of an Arc are usually immutable, it's
        // possible to have interior writes to something like a Mutex<T>. Since a
        // Mutex is not acquired when it is deleted, we can't rely on its
        // synchronization logic to make writes in thread A visible to a destructor
        // running in thread B.
        //
        // Also note that the Acquire fence here could probably be replaced with an
        // Acquire load, which could improve performance in highly-contended
        // situations. See [2].
        //
        // [1]: (www.boost.org/doc/libs/1_55_0/doc/html/atomic/usage_examples.html)
        // [2]: (https://github.com/rust-lang/rust/pull/41714)
        acquire!(self.inner().strong);
        /*@ open_points_to(self); @*/

        // Make sure we aren't trying to "drop" the shared static for empty slices
        // used by Default::default.
        debug_assert!(
            !ptr::addr_eq(self.ptr.as_ptr(), {
                let static_base = &STATIC_INNER_SLICE;
                /*@ leak <&'static SliceArcInnerForStatic>.own(t, static_base); @*/
                /*@ open_ref_initialized_SliceArcInnerForStatic(static_base); @*/
                /*@ reborrow_ref_(&(*static_base).inner); @*/
                &static_base.inner
            }),
            "Arcs backed by a static should never reach a strong count of 0. \
            Likely decrement_strong_count or from_raw were called too many times.",
        );

        /*@ match h {
            NoHeader => {}
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                match b {
                    HeapBacking(dk, loan, sharing, storage) => {
                        redeem_last_heap_strong(sp, wp, state, sid, wid, gen, origin, dk, loan, sharing, storage);
                        recover_last_heap_payload(t, owner.ptr.as_ptr(), h, loan);
                        receive_implicit_weak(t, owner.ptr, h);
                        close arc_payload::<T>(t, &(*owner.ptr.as_ptr()).data)();
                        leak std::sync::atomic::delivered(_);
                    }
                    StaticBacking => { assert false; }
                }
            }
        } @*/
        /*@ close exists::<header_ticket>(h); @*/
        /*@ close_points_to(self); @*/
        // ignore-tidy-undocumented-unsafe
        unsafe {
            self.drop_slow();
        }
        /*@ close drop_slow_end(t, self, owner.ptr, _); @*/
        /*@ finish_drop_slow(t, self); @*/
        /*@ std::ptr::close_NonNull_own(t, owner.ptr); @*/
        /*@ open_points_to(self); @*/
        /*@ std::alloc::Allocator_to_own((*self).alloc); @*/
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
    #[requires((*self).is::<T>())]
    #[ensures(|result: &Arc<T, A>| {
        core::ub_checks::can_dereference(Arc::<T, A>::as_ptr(result))
    })]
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
    /*@ req thread_token(?t); @*/
    /*@ ens thread_token(t) &*& <Weak<T, std::alloc::Global>>.own(t, result) &*&
            result.ptr.as_ptr() as usize == usize::MAX; @*/
    /*@ on_unwind_ens false; @*/
    {
        /*@ std::alloc::produce_Allocator_Global(t); @*/
        let dangling = NonNull::without_provenance(NonZeroUsize::MAX);
        /*@ close header_at(dangling.as_ptr() as pointer, NoHeader); @*/
        /*@ leak header_at(dangling.as_ptr() as pointer, NoHeader); @*/
        /*@ empty_heap_payload_view::<T>(t, dangling.as_ptr() as pointer); @*/
        /*@ close held_count(NoHeader, false)(); @*/
        /*@ close owner_binding(NoHeader, t)(); @*/
        /*@ close exists::<header_ticket>(NoHeader); @*/
        /*@ std::ptr::close_NonNull_own(t, dangling); @*/
        /*@ close <Weak<T, std::alloc::Global>>.own(t, Weak::<T, std::alloc::Global> {
                ptr: dangling,
                alloc: std::alloc::Global {}
            }); @*/
        Weak { ptr: dangling, alloc: Global }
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
    /*@ req thread_token(?t) &*& <A>.own(t, alloc); @*/
    /*@ ens thread_token(t) &*& <Weak<T, A>>.own(t, result) &*& result.alloc == alloc &*&
            result.ptr.as_ptr() as usize == usize::MAX; @*/
    /*@ on_unwind_ens false; @*/
    {
        /*@ std::alloc::open_Allocator_own(alloc); @*/
        /*@ std::alloc::arc_allocator_id::<A>(alloc); @*/
        let dangling = NonNull::without_provenance(NonZeroUsize::MAX);
        /*@ close header_at(dangling.as_ptr() as pointer, NoHeader); @*/
        /*@ leak header_at(dangling.as_ptr() as pointer, NoHeader); @*/
        /*@ empty_heap_payload_view::<T>(t, dangling.as_ptr() as pointer); @*/
        /*@ close held_count(NoHeader, false)(); @*/
        /*@ close owner_binding(NoHeader, t)(); @*/
        /*@ close exists::<header_ticket>(NoHeader); @*/
        /*@ std::ptr::close_NonNull_own(t, dangling); @*/
        /*@ close <Weak<T, A>>.own(t, Weak::<T, A> {
                ptr: dangling,
                alloc: alloc
            }); @*/
        Weak { ptr: dangling, alloc }
    }
}

/// Helper type to allow accessing the reference counts without
/// making any assertions about the data field.
struct WeakInner<'a> {
    weak: &'a Atomic<usize>,
    strong: &'a Atomic<usize>,
}

/*@
pred<'a> <WeakInner<'a>>.own(t, fields) =
    type_interp::<std::sync::atomic::AtomicUsize>() &*& is_Sync(typeid(std::sync::atomic::AtomicUsize)) == true &*&
    [_](<std::sync::atomic::AtomicUsize>.share)('a, t, fields.strong) &*&
    [_](<std::sync::atomic::AtomicUsize>.share)('a, t, fields.weak);

lem WeakInner_own_mono<'a0, 'a1>()
    req WeakInner_own::<'a0>(?t, ?v) &*& lifetime_inclusion('a1, 'a0) == true;
    ens WeakInner_own::<'a1>(t, WeakInner::<'a1> { weak: v.weak as *_, strong: v.strong as *_ });
{
    open <WeakInner<'a0>>.own(t, v);
    share_mono::<std::sync::atomic::AtomicUsize>('a0, 'a1, t, v.weak);
    share_mono::<std::sync::atomic::AtomicUsize>('a0, 'a1, t, v.strong);
    close <WeakInner<'a1>>.own(t, WeakInner::<'a1> { weak: v.weak as *_, strong: v.strong as *_ });
}

lem WeakInner_send<'a>(t1: thread_id_t)
    req is_Send(typeid(WeakInner<'a>)) == true &*& WeakInner_own::<'a>(?t0, ?v);
    ens WeakInner_own::<'a>(t1, v);
{
    open <WeakInner<'a>>.own(t0, v);
    Sync::sync::<std::sync::atomic::AtomicUsize>('a, t0, t1, v.weak);
    Sync::sync::<std::sync::atomic::AtomicUsize>('a, t0, t1, v.strong);
    close <WeakInner<'a>>.own(t1, v);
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
    // `is_dangling` recognizes the `usize::MAX` sentinel used by `Weak::new`,
    // not an arbitrary dangling allocation pointer. The sentinel has no backing
    // `ArcInner`, so allocation and reference-count checks apply only otherwise.
    #[requires(unsafe { weak_raw_valid(ptr) })]
    #[ensures(|result: &Self| {
        let result_ptr = result.as_ptr();
        ptr::eq(result_ptr, ptr)
            && old(unsafe { weak_raw_count_snapshot(ptr) })
                == unsafe { weak_raw_count_snapshot(result_ptr) }
    })]
    pub unsafe fn from_raw(ptr: *const T) -> Self
    /*@ req thread_token(?t) &*& raw_count::<T>(t, ptr, false, std::alloc::Global_alloc_id); @*/
    /*@ ens thread_token(t) &*& <Weak<T, std::alloc::Global>>.own(t, result) &*& raw_address(result.ptr.as_ptr(), false) == ptr; @*/
    /*@ on_unwind_ens false; @*/
    {
        /*@ std::alloc::produce_Allocator_Global(t); @*/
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
    /*@ req thread_token(?t) &*& <Weak<T, std::alloc::Global>>.own(t, self); @*/
    /*@ ens thread_token(t) &*& raw_count::<T>(t, result, false, std::alloc::Global_alloc_id) &*& result == raw_address(self.ptr.as_ptr(), false); @*/
    /*@ on_unwind_ens false; @*/
    /*@ safety_proof { let p = call(); leak raw_count::<T>(_t, p, false, std::alloc::Global_alloc_id); } @*/
    {
        /*@ detach_raw_weak(t, self); @*/
        /*@ std::alloc::produce_Allocator_Global(t); @*/
        /*@ std::alloc::arc_allocator_id(std::alloc::Global {}); @*/
        /*@ leak std::alloc::Allocator(_, _, _); @*/
        /*@ leak std::alloc::Allocator(_, _, _); @*/
        let packed = ManuallyDrop::new(self);
        /*@ close_points_to(&packed, 1/2); @*/
        /*@ let view = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(view, 1/2); @*/
        /*@ open_points_to(view); @*/
        let raw = Weak::as_ptr(&*packed);
        /*@ close_points_to(view, 1/4); @*/
        /*@ end_ref_readonly(view); @*/
        /*@ open_points_to(&packed); @*/
        raw
    }
}

impl<T: ?Sized, A: Allocator> Weak<T, A> {
    /// Returns a reference to the underlying allocator.
    #[inline]
    #[unstable(feature = "allocator_ext", issue = "163177", implied_by = "allocator_api")]
    pub fn allocator(&self) -> &A {
        &self.alloc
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
    //| req [?f]((*self).ptr |-> ?stored) &*& (stored.as_ptr() as usize == usize::MAX || pointer_within_limits(&(*stored.as_ptr()).data));
    //| ens [f]((*self).ptr |-> stored) &*& result == raw_address(stored.as_ptr(), false);
    //| on_unwind_ens false;
    //| safety_proof {
    //|         open [_](<Weak<T, A>>.share)(?k, _t, self);
    //|         open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?p);
    //|         open [_]exists::<header_ticket>(?h);
    //|         record_raw_tail(_t, p.as_ptr(), h, false);
    //|         assert [?q]lifetime_token(k);
    //|         let f = open_frac_borrow(k, weak_fields::<T, A>(self, p), q);
    //|         open [f]weak_fields::<T, A>(self, p)();
    //|         call();
    //|         close [f]weak_fields::<T, A>(self, p)();
    //|         close_frac_borrow(f, weak_fields::<T, A>(self, p));
    //|     }
    pub fn as_ptr(&self) -> *const T {
        let ptr: *mut ArcInner<T> = NonNull::as_ptr(self.ptr);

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
    /*@ req thread_token(?t) &*& <Weak<T, A>>.own(t, self); @*/
    /*@ ens thread_token(t) &*& raw_count::<T>(t, result.0, false, std::alloc::standard_allocator_id::<A>()) &*&
            result.0 == raw_address(self.ptr.as_ptr(), false) &*& result.1 == self.alloc &*& <A>.own(t, result.1); @*/
    /*@ on_unwind_ens false; @*/
    /*@ safety_proof {
        let r = call();
        close raw_ptr_own::<T>()(_t, r.0);
        close <(*const T, A)>.own(_t, r);
        leak raw_count::<T>(_t, r.0, false, std::alloc::standard_allocator_id::<A>());
    } @*/
    {
        /*@ assert [?f](*&self |-> ?v); @*/
        /*@ detach_raw_weak(t, v); @*/
        /*@ std::alloc::Allocator_to_own(v.alloc); @*/
        /*@ open_points_to(&self); @*/
        let packed = mem::ManuallyDrop::new(self);
        /*@ close_points_to(&packed, 1/2); @*/
        /*@ let view = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(view, 1/2); @*/
        /*@ open_points_to(view); @*/
        let raw = Weak::as_ptr(&*packed);
        /*@ close_points_to(view, 1/4); @*/
        /*@ end_ref_readonly(view); @*/
        /*@ let second = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(second, 1/2); @*/
        /*@ open_points_to(second); @*/
        /*@ let field = precreate_ref(&(*second).alloc); @*/
        /*@ init_ref_readonly(field, 1/2); @*/
        // SAFETY: `packed` is ManuallyDrop so the allocator will not be double-dropped
        let alloc = unsafe { ptr::read(&packed.alloc) };
        /*@ end_ref_readonly(field); @*/
        /*@ close_points_to(second, 1/4); @*/
        /*@ end_ref_readonly(second); @*/
        /*@ open_points_to(&packed); @*/
        /*@ open [f]points_to(&self.ptr, _); @*/
        (raw, alloc)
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
    // `is_dangling` recognizes the `usize::MAX` sentinel used by `Weak::new_in`,
    // not an arbitrary dangling allocation pointer. The sentinel has no backing
    // `ArcInner`, so allocation and reference-count checks apply only otherwise.
    #[requires(unsafe { weak_raw_valid(ptr) })]
    #[ensures(|result: &Self| {
        let result_ptr = result.as_ptr();
        ptr::eq(result_ptr, ptr)
            && old(unsafe { weak_raw_count_snapshot(ptr) })
                == unsafe { weak_raw_count_snapshot(result_ptr) }
    })]
    pub unsafe fn from_raw_in(ptr: *const T, alloc: A) -> Self
    /*@ req thread_token(?t) &*& std::alloc::Allocator(t, alloc, ?aid) &*& raw_count::<T>(t, ptr, false, aid); @*/
    /*@ ens thread_token(t) &*& <Weak<T, A>>.own(t, result) &*& raw_address(result.ptr.as_ptr(), false) == ptr; @*/
    /*@ on_unwind_ens false; @*/
    {
        /*@ open raw_count::<T>(t, ptr, false, aid); @*/
        /*@ open exists::<std::ptr::NonNull<ArcInner<T>>>(?original); @*/
        /*@ open exists::<header_ticket>(?h); @*/
        /*@ let base = original.as_ptr(); @*/
        /*@ close arc_tail::<T>()(base, typeid(T), &(*base).data as pointer); @*/
        /*@ std::arc_tail_cast::<ArcInner<T>, T>(base, &(*base).data); @*/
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
            unsafe { ptr.byte_sub(offset) as *mut ArcInner<T> }
        };

        // SAFETY: we now have recovered the original Weak pointer, so can create the Weak.
        let value = Weak { ptr: unsafe { NonNull::new_unchecked(ptr) }, alloc };
        /*@ leak <std::ptr::NonNull<ArcInner<T>>>.own(t, original); @*/
        /*@ close exists::<header_ticket>(h); @*/
        /*@ close <Weak<T, A>>.own(t, value); @*/
        value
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
    /*@ req thread_token(?t) &*& [_](<Weak<T, A>>.share)('a, t, self) &*& [?q]lifetime_token('a) &*&
            [_]weak_receiver('a, t, self, ?stored, ?h); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <std::option::Option<Arc<T, A>>>.own(t, result); @*/
    /*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a); @*/
    /*@ safety_proof { weak_shared_receiver('a, _t, self); call(); } @*/
    {
        #[inline]
        fn checked_increment(n: usize) -> Option<usize>
        /*@ req thread_token(?t); @*/
        /*@ ens thread_token(t) &*& <std::option::Option<usize>>.own(t, result) &*&
                std::sync::atomic::checked_increment_returns(n, result) == true; @*/
        /*@ on_unwind_ens thread_token(t) &*& n > isize::MAX as usize; @*/
        {
            // Any write of 0 we can observe leaves the field in permanently zero state.
            if n == 0 {
                /*@ close <std::option::Option<usize>>.own(t, std::option::Option::None); @*/
                return None;
            }
            // See comments in `Arc::clone` for why we do this (for `mem::forget`).
            if n > MAX_REFCOUNT {
                /*@ assert n > isize::MAX as usize; @*/
                panic_arc_overflow();
            }
            /*@ close usize_own(t, n + 1); @*/
            /*@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(n + 1)); @*/
            Some(n + 1)
        }

        // We use a CAS loop to increment the strong count instead of a
        // fetch_add as this function should never take the reference count
        // from zero to one.
        //
        // Relaxed is fine for the failure case because we don't have any expectations about the new state.
        // Acquire is necessary for the success case to synchronise with `Arc::new_cyclic`, when the inner
        // value can be initialized after `Weak` references have already been created. In that case, we
        // expect to observe the fully initialized value.
        let inner = self.inner/*@::<T, A, 'a>@*/(); //~ignore_ref_creation
        /*@ open [_]weak_receiver('a, t, self, stored, h); @*/
        /*@ if inner == std::option::Option::None { close std::option::Option_own::<Arc<T, A>>()(t, std::option::Option::None); } @*/
        let fields = inner?;
        /*@ weak_atomic_fields::<'a,T,A>('a, t, self, fields); @*/
        /*@ borrow_atomic_tag('a, fields.strong, q/2); @*/
        let increment = checked_increment;
        /*@ register_increment(increment, t); @*/
        /*@ let part = open_count_part('a, held_count(h, false), q/4); @*/
        /*@ match h {
            NoHeader => {}
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                prepare_upgrade(t, increment, fields.strong, stored.as_ptr() as pointer, sp, wp, state, sid, wid, gen, origin, root, b, f, part);
            }
        } @*/
        let update = fields.strong.try_update(Acquire, Relaxed, checked_increment);
        let upgraded = update.is_ok();
        /*@ assert upgraded == std::result::update_succeeded(update); @*/
        /*@ match h {
            NoHeader => {}
            HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                finish_upgrade(t, increment, fields.strong, stored.as_ptr() as pointer, sp, wp, state, sid, wid, gen, origin, root, b, f, part, update);
            }
        } @*/
        /*@ close_count_part('a, held_count(h, false), part); @*/
        /*@ end_atomic_projection(fields.strong); @*/
        if upgraded {
            /*@ let f = open_frac_borrow('a, weak_fields::<T, A>(self, stored), q/2); @*/
            /*@ open [f]weak_fields::<T, A>(self, stored)(); @*/
            let ptr = self.ptr;
            /*@ close [f]weak_fields::<T, A>(self, stored)(); @*/
            /*@ close_frac_borrow(f, weak_fields::<T, A>(self, stored)); @*/
            /*@ weak_shared_allocator('a, t, self, stored, q/2); @*/
            /*@ open [_](<Weak<T, A>>.share)('a, t, self); @*/
            /*@ let tag = precreate_ref(&(*self).alloc); @*/
            /*@ std::alloc::init_ref_Allocator_share('a, t, tag); @*/
            /*@ std::alloc::close_Allocator_share('a, t, tag); @*/
            /*@ let f2 = open_frac_borrow('a, ref_initialized_(tag), q/2); @*/
            /*@ open [f2]ref_initialized_::<A>(tag)(); @*/
            let allocator = &self.alloc;
            /*@ close [f2]ref_initialized_::<A>(tag)(); @*/
            /*@ close_frac_borrow(f2, ref_initialized_(tag)); @*/
            let alloc = allocator.clone/*@::<A, 'a>@*/();
            // SAFETY: pointer is not null, verified in checked_increment
            let arc = unsafe { Arc::from_inner_in(ptr, alloc) };
            /*@ std::alloc::open_Allocator_own(alloc); @*/
            /*@ std::alloc::arc_allocator_id::<A>(alloc); @*/
            /*@ std::ptr::close_NonNull_own::<ArcInner<T>>(t, ptr); @*/
            /*@ close strong_handle::<T>(stored.as_ptr() as pointer, t); @*/
            /*@ published_owner::<T>(t, stored.as_ptr()); @*/
            /*@ close <Arc<T, A>>.own(t, arc); @*/
            /*@ close std::option::Option_own::<Arc<T, A>>()(t, std::option::Option::Some(arc)); @*/
            Some(arc)
        } else {
            /*@ close std::option::Option_own::<Arc<T, A>>()(t, std::option::Option::None); @*/
            None
        }
    }

    /// Gets the number of strong (`Arc`) pointers pointing to this allocation.
    ///
    /// If `self` was created using [`Weak::new`], this will return 0.
    #[must_use]
    #[stable(feature = "weak_counts", since = "1.41.0")]
    pub fn strong_count(&self) -> usize {
        if let Some(inner) = self.inner() { inner.strong.load(Relaxed) } else { 0 }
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
    pub fn weak_count(&self) -> usize {
        if let Some(inner) = self.inner() {
            let weak = inner.weak.load(Acquire);
            let strong = inner.strong.load(Relaxed);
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
        }
    }

    /// Returns `None` when the pointer is dangling and there is no allocated `ArcInner`,
    /// (i.e., when this `Weak` was created by `Weak::new`).
    #[inline]
    fn inner<'a>(&'a self) -> Option<WeakInner<'a>>
    /*@ req thread_token(?t) &*& [_]weak_receiver(?k, t, self, ?header, ?h) &*& [?q]lifetime_token(k); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token(k) &*& [_]weak_inner_result(k, t, self, result, h) &*&
            (result == std::option::Option::None) == (header.as_ptr() as usize == usize::MAX); @*/
    /*@ on_unwind_ens false; @*/
    /*@ safety_proof {
        weak_shared_receiver('a, _t, self);
        let r = call();
        open [_]weak_inner_result::<'a,T,A>('a, _t, self, r, _);
        if r != std::option::Option::None {
            open [_]exists::<WeakInner<'a>>(?fields);
            produce_type_interp::<std::sync::atomic::AtomicUsize>();
            close <WeakInner<'a>>.own(_t, fields);
        }
        close std::option::Option_own::<WeakInner<'a>>()(_t, r);
    } @*/
    {
        /*@ open [_]weak_receiver(k, t, self, header, h); @*/
        /*@ registered_counter_sites(header.as_ptr(), h); @*/
        /*@ let f = open_frac_borrow(k, weak_fields::<T, A>(self, header), q); @*/
        /*@ open [f]weak_fields::<T, A>(self, header)(); @*/
        let ptr = self.ptr.as_ptr();
        /*@ close [f]weak_fields::<T, A>(self, header)(); @*/
        /*@ close_frac_borrow(f, weak_fields::<T, A>(self, header)); @*/
        if is_dangling(ptr) {
            /*@ weak_inner_none(k, self, header); @*/
            /*@ close weak_inner_result::<'a,T,A>(k, t, self, std::option::Option::None, h); @*/
            /*@ leak weak_inner_result::<'a,T,A>(k, t, self, std::option::Option::None, h); @*/
            None
        } else {
            // We are careful to *not* create a reference covering the "data" field, as
            // the field may be mutated concurrently (for example, if the last `Arc`
            // is dropped, the data field will be dropped in-place).
            // ignore-tidy-undocumented-unsafe
            /*@ open [_]header_at(ptr as pointer, h); @*/
            /*@ match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f0) => {} } @*/
            /*@ share_count_word(k, t, ptr as pointer, h, false, true, &(*ptr).strong); @*/
            /*@ share_count_word(k, t, ptr as pointer, h, false, false, &(*ptr).weak); @*/
            /*@ let strong_tag = begin_atomic_projection(k, t, &(*ptr).strong); @*/
            /*@ let weak_tag = begin_atomic_projection(k, t, &(*ptr).weak); @*/
            let fields = unsafe { WeakInner { strong: &(*ptr).strong, weak: &(*ptr).weak } };
            /*@ let returned = std::option::Option::Some(fields); @*/
            /*@ end_atomic_projection(weak_tag); @*/
            /*@ end_atomic_projection(strong_tag); @*/
            /*@ close exists::<WeakInner<'a>>(fields); @*/
            /*@ close exists::<std::ptr::NonNull<ArcInner<T>>>(header); @*/
            /*@ close weak_inner_result::<'a,T,A>(k, t, self, returned, h); @*/
            /*@ leak weak_inner_result::<'a,T,A>(k, t, self, returned, h); @*/
            Some(fields)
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
    pub fn ptr_eq(&self, other: &Self) -> bool {
        ptr::addr_eq(self.ptr.as_ptr(), other.ptr.as_ptr())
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
    /*@ req thread_token(?t) &*& [_](<Weak<T, A>>.share)('a, t, self) &*& [?q]lifetime_token('a) &*&
            [_]weak_receiver('a, t, self, ?stored, ?h); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <Weak<T, A>>.own(t, result); @*/
    /*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& typeid(A) != typeid(std::alloc::Global) &*&
            exists::<header_ticket>(?fresh) &*& held_count(fresh, false)() &*& owner_binding(fresh, t)(); @*/
    /*@ safety_proof {
        weak_shared_receiver('a, _t, self);
        call();
    } @*/
    {
        let inner = self.inner/*@::<T, A, 'a>@*/(); //~ignore_ref_creation
        /*@ open [_]weak_receiver('a, t, self, stored, h); @*/
        if let Some(fields) = inner {
            /*@ weak_atomic_fields::<'a,T,A>('a, t, self, fields); @*/
            /*@ borrow_atomic_tag('a, fields.weak, q/2); @*/
            // See comments in Arc::clone() for why this is relaxed. This can use a
            // fetch_add (ignoring the lock) because the weak count is only locked
            // where are *no other* weak pointers in existence. (So we can't be
            // running this code in that case).
            /*@ let part = open_count_part('a, held_count(h, false), q/4); @*/
            /*@ prepare_clone(t, fields.weak, stored.as_ptr() as pointer, h, false, part); @*/
            let old_size = fields.weak.fetch_add(1, Relaxed);
            /*@ match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {} } @*/
            /*@ finish_clone(t, fields.weak, stored.as_ptr() as pointer, h, false, part, old_size); @*/
            /*@ close_count_part('a, held_count(h, false), part); @*/
            /*@ end_atomic_projection(fields.weak); @*/

            // See comments in Arc::clone() for why we do this (for mem::forget).
            if old_size > MAX_REFCOUNT {
                intrinsics::abort_immediate();
            }
        }

        /*@ if stored.as_ptr() as usize == usize::MAX {
            close header_at(stored.as_ptr() as pointer, NoHeader);
            leak header_at(stored.as_ptr() as pointer, NoHeader);
            empty_heap_payload_view::<T>(t, stored.as_ptr() as pointer);
            close held_count(NoHeader, false)();
            close owner_binding(NoHeader, t)();
            close exists::<header_ticket>(NoHeader);
        } @*/
        /*@ let f = open_frac_borrow('a, weak_fields::<T, A>(self, stored), q/2); @*/
        /*@ open [f]weak_fields::<T, A>(self, stored)(); @*/
        let ptr = self.ptr;
        /*@ close [f]weak_fields::<T, A>(self, stored)(); @*/
        /*@ close_frac_borrow(f, weak_fields::<T, A>(self, stored)); @*/
        /*@ weak_shared_allocator('a, t, self, stored, q/2); @*/
        /*@ open [_](<Weak<T, A>>.share)('a, t, self); @*/
        /*@ let alloc_tag = precreate_ref(&(*self).alloc); @*/
        /*@ std::alloc::init_ref_Allocator_share('a, t, alloc_tag); @*/
        /*@ std::alloc::close_Allocator_share('a, t, alloc_tag); @*/
        /*@ std::alloc::arc_allocator_share_id::<A>(alloc_tag); @*/
        /*@ let a = open_frac_borrow('a, ref_initialized_(alloc_tag), q/2); @*/
        /*@ open [a]ref_initialized_::<A>(alloc_tag)(); @*/
        let allocator = &self.alloc;
        /*@ close [a]ref_initialized_::<A>(alloc_tag)(); @*/
        /*@ close_frac_borrow(a, ref_initialized_(alloc_tag)); @*/
        let alloc = allocator.clone/*@::<A, 'a>@*/();
        /*@ std::alloc::open_Allocator_own(alloc); @*/
        /*@ std::alloc::arc_allocator_id::<A>(alloc); @*/
        /*@ std::ptr::close_NonNull_own::<ArcInner<T>>(t, ptr); @*/
        /*@ close <Weak<T, A>>.own(t, Weak::<T, A> { ptr: stored, alloc: alloc }); @*/
        Weak { ptr, alloc }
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
    fn default() -> Weak<T> {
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
    /*@ req thread_token(?t) &*& Weak_full_borrow_content::<T, A>(t, self)(); @*/
    /*@ ens thread_token(t) &*& (*self).ptr |-> ?p &*& <std::ptr::NonNull<ArcInner<T>>>.own(t, p) &*&
            (*self).alloc |-> ?a &*& <A>.own(t, a) &*& struct_Weak_padding::<T, A>(self); @*/
    /*@ on_unwind_ens thread_token(t) &*& (*self).ptr |-> ?p &*& <std::ptr::NonNull<ArcInner<T>>>.own(t, p) &*&
            (*self).alloc |-> ?a &*& <A>.own(t, a) &*& struct_Weak_padding::<T, A>(self); @*/
    {
        /*@ let receiver = precreate_ref(self); @*/
        /*@ let k = begin_lifetime(); @*/
        /*@ open Weak_full_borrow_content::<T, A>(t, self)(); @*/
        /*@ assert *self |-> ?value; @*/
        /*@ init_owned_weak_receiver(k, t, receiver); @*/
        /*@ assert weak_receiver_end(k, receiver, self, value, ?h); @*/
        // If we find out that we were the last weak pointer, then its time to
        // deallocate the data entirely. See the discussion in Arc::drop() about
        // the memory orderings
        //
        // It's not necessary to check for the locked state here, because the
        // weak count can only be locked if there was precisely one weak ref,
        // meaning that drop could only subsequently run ON that remaining weak
        // ref, which can only happen after the lock is released.
        {
            let observation = self.inner();
            let inner = if let Some(inner) = observation { inner } else {
                /*@ end_lifetime(k); @*/
                /*@ end_owned_weak_receiver(k, receiver); @*/
                /*@ open [_]header_at(value.ptr.as_ptr() as pointer, h); @*/
                /*@ match h { NoHeader => {} HeaderTicket(sp, wp, state, s, w, gen, origin, root, b, frac) => {} } @*/
                /*@ open held_count(h, false)(); @*/
                /*@ open owner_binding(h, t)(); @*/
                /*@ std::alloc::Allocator_to_own(value.alloc); @*/
                /*@ open_points_to(self); @*/
                return;
            };

            /*@ weak_atomic_fields(k, t, receiver, inner); @*/
            /*@ borrow_atomic_tag(k, inner.weak, 1/2); @*/
            let old = inner.weak.fetch_sub(1, {
                /*@ end_atomic_projection(inner.weak); @*/
                /*@ end_lifetime(k); @*/
                /*@ end_owned_weak_receiver(k, receiver); @*/
                /*@ open [_]header_at(value.ptr.as_ptr() as pointer, h); @*/
                /*@ match h {
                    NoHeader => {}
                    HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                        match b {
                            StaticBacking => { prepare_static_weak_decrement(t, inner.weak, value.ptr.as_ptr() as pointer, sp, wp, state, sid, wid, gen, origin, f); }
                            HeapBacking(dk, loan, shared, storage) => {
                                prepare_heap_weak_decrement(t, inner.weak, value.ptr.as_ptr() as pointer, sp, wp, state, sid, wid, gen, origin, dk, loan, shared, storage, f);
                            }
                        }
                    }
                } @*/
                Release
            });
            /*@ match h {
                NoHeader => {}
                HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                    match b {
                        StaticBacking => { finish_static_decrement(t, inner.weak, old); }
                        HeapBacking(dk, loan, shared, storage) => {
                            finish_heap_weak_decrement(t, inner.weak, last_heap_weak(sp, wp, loan, storage), old);
                        }
                    }
                }
            } @*/
            /*@ if old != 1 {
                leak owner_binding(h, t)();
                std::alloc::Allocator_to_own(value.alloc);
                open_points_to(self);
            } @*/
            if old == 1 {
                acquire!(inner.weak);
                /*@ open [_]weak_receiver(k, t, receiver, value.ptr, h); @*/
                /*@ open [_]heap_payload_view::<T>(t, value.ptr.as_ptr() as pointer, heap_payload_site(h)); @*/
                /*@ match h {
                    NoHeader => {}
                    HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
                        match b {
                            StaticBacking => {}
                            HeapBacking(dk, loan, shared, storage) => {
                                let registered_base = value.ptr.as_ptr() as pointer;
                                open std::sync::atomic::delivered(cons(last_heap_weak(sp, wp, loan, storage), _));
                                open last_heap_weak(sp, wp, loan, storage)();
                                open heap_storage(registered_base, sp, wp, loan)();
                                assert is_pack_header_bytes(?pack, registered_base, sp, wp, loan.vacant, loan.padding);
                                pack();
                                leak is_pack_header_bytes(pack, registered_base, sp, wp, loan.vacant, loan.padding);
                                leak std::sync::atomic::delivered(_);
                            }
                        }
                    }
                } @*/
                /*@ open_points_to(self); @*/

                // Make sure we aren't trying to "deallocate" the shared static for empty slices
                // used by Default::default.
                debug_assert!(
                    !ptr::addr_eq(self.ptr.as_ptr(), {
                        let static_base = &STATIC_INNER_SLICE;
                        /*@ leak <&'static SliceArcInnerForStatic>.own(t, static_base); @*/
                        /*@ open_ref_initialized_SliceArcInnerForStatic(static_base); @*/
                        /*@ reborrow_ref_(&(*static_base).inner); @*/
                        &static_base.inner
                    }),
                    "Arc/Weaks backed by a static should never be deallocated. \
                    Likely decrement_strong_count or from_raw were called too many times.",
                );

                // ignore-tidy-undocumented-unsafe
                /*@ let cleanup = begin_lifetime(); @*/
                let result;
                unsafe {
                    /*@ let_lft 'cleanup_ref = cleanup; @*/
                    /*@ let tag = precreate_ref(&(*self).alloc); @*/
                    /*@ std::alloc::init_ref_Allocator_at_lifetime::<'cleanup_ref, A>(tag); @*/
                    result = self.alloc.deallocate/*@::<A, 'cleanup_ref>@*/(self.ptr.cast(), Layout::for_value_raw(self.ptr.as_ptr()));
                }
                /*@ end_lifetime(cleanup); @*/
                /*@ std::alloc::end_ref_Allocator_at_lifetime::<A>(); @*/
                /*@ assert *(&(*self).alloc) |-> ?allocator; @*/
                /*@ std::alloc::Allocator_to_own(allocator); @*/
                /*@ leak owner_binding(h, t)(); @*/
                result
            }
        }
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
    /*@ req thread_token(?t); @*/
    /*@ ens thread_token(t) &*& <Arc<T, std::alloc::Global>>.own(t, result); @*/
    /*@ on_unwind_ens thread_token(t); @*/
    {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let boxed = Box::new_uninit();
            let strong = atomic::AtomicUsize::new(1);
            /*@ leak <std::sync::atomic::AtomicUsize>.own(t, strong); @*/
            let weak = atomic::AtomicUsize::new(1);
            /*@ leak <std::sync::atomic::AtomicUsize>.own(t, weak); @*/
            let inner = ArcInner { strong, weak, data: T::default() };
            let initialized = Box::write(boxed, inner);
            /*@ std::boxed::global_box(initialized); @*/
            let arc = Self::from_inner(Box::into_non_null(initialized));
            /*@ let h = share_new_global(t, arc); @*/
            /*@ into_arc_owner(t, arc, h); @*/
            arc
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

/*@
pred static_initial_counts(p: *SliceArcInnerForStatic) =
    *(&(*p).inner.strong) |-> ?s &*& s.inner() == 1 &*& *(&(*p).inner.weak) |-> ?w &*& w.inner() == 1;
pred static_slice_root(p: *SliceArcInnerForStatic) =
    exists::<header_ticket>(?h) &*& h != NoHeader &*& heap_payload_site(h) == none &*& [_]held_count(h, true)() &*& [_]header_at(&(*p).inner as pointer, h);

type_pred_def <SliceArcInnerForStatic>.arc_static_initial = static_initial_counts;
type_pred_def <SliceArcInnerForStatic>.arc_static_root = static_slice_root;

lem register_static_slice(p: *SliceArcInnerForStatic, origin: thread_id_t)
    req static_initial_counts(p) &*& [_]std::verifast::local_static_origin::<SliceArcInnerForStatic>("arc::STATIC_INNER_SLICE", p);
    ens [_]std::verifast::registered_arc_static(p, static_slice_root);
{
    open static_initial_counts(p);
    points_to_limits(&(*p).inner.strong);
    points_to_limits(&(*p).inner.weak);
    close std::sync::atomic::word_at(&(*p).inner.weak, 1, nil, True, nil);
    close exists::<list<std::sync::atomic::publication>>(nil);
    close exists::<pred()>(True);
    close std::sync::atomic::word(&(*p).inner.weak, 1, nil);
    let sp = &(*p).inner.strong;
    let wp = &(*p).inner.weak;
    let epoch = create_ghost_cell::<usize>(1);
    close std::sync::atomic::epoch_floor(epoch, 1);
    start_counting(std::sync::atomic::epoch_floor, epoch);
    let fields = create_ghost_cell(registration_at(origin, &(*p).inner));
    leak ghost_cell(fields, _);
    let generation = create_ghost_cell(pair::<i32, i32>(fields, epoch));
    leak [1/4]ghost_cell(generation, _);
    close std::sync::atomic::word_at_era(some(generation), sp, 1, nil, True, nil);
    close header_registration(generation, registration_at(origin, &(*p).inner));
    leak header_registration(generation, _);
    close registered_fields(generation, origin, &(*p).inner as pointer, sp, wp, StaticBacking);
    leak registered_fields(generation, origin, &(*p).inner as pointer, sp, wp, StaticBacking);
    let strong_id = create_ghost_cell::<usize>(generation as usize);
    let weak_id = create_ghost_cell::<usize>(generation as usize);
    close std::sync::atomic::handle_cell(strong_id, generation as usize);
    close std::sync::atomic::handle_cell(weak_id, generation as usize);
    start_counting(std::sync::atomic::handle_cell, strong_id);
    start_counting(std::sync::atomic::handle_cell, weak_id);
    let base = create_ticket(std::sync::atomic::handle_cell, strong_id);
    close permanent_strong(strong_id, generation as usize, base)();
    close exists::<real>(base);
    let lease = create_ghost_cell(pair::<real, real>(0, 0));
    let phase_id = create_ghost_cell(prepublish_flag(ImmortalStatic));
    let state = create_ghost_cell(pair(lease, phase_id));
    leak ghost_cell(state, _);
    let root = HeaderTicket(&(*p).inner.strong, &(*p).inner.weak, state, strong_id, weak_id, generation, origin, true, StaticBacking, base);
    close [1/2]held_count(root, true)();
    leak [1/2]held_count(root, true)();
    close phase_cell(state, ImmortalStatic, lease, 1);
    close lock_deposit(ImmortalStatic, lease, 1, std::sync::atomic::handle_cell, strong_id, generation as usize);
    close registered_strong(ImmortalStatic, StaticBacking, strong_id, 1, generation as usize);
    close backing_resources(StaticBacking, ImmortalStatic, weak_id, generation);
    close std::sync::atomic::abort_window(&(*p).inner.strong, 0);
    close std::sync::atomic::abort_window(&(*p).inner.weak, 0);
    close static_word(generation, sp, 1);
    close counter_resources(StaticBacking, generation, &(*p).inner.strong, &(*p).inner.weak, 1, 1);
    close ArcInv(&(*p).inner as pointer, &(*p).inner.strong, &(*p).inner.weak,
                 state, strong_id, weak_id, generation, origin, true, StaticBacking)();
    create_atomic_space(MaskSingle(&(*p).inner.strong), ArcInv(&(*p).inner as pointer, &(*p).inner.strong, &(*p).inner.weak,
                         state, strong_id, weak_id, generation, origin, true, StaticBacking));
    leak atomic_space(_, _);
    close published_payload(StaticBacking);
    leak published_payload(StaticBacking);
    weak_field_layout(&(*p).inner);
    close header_at(&(*p).inner as pointer, root);
    leak header_at(&(*p).inner as pointer, root);
    close exists::<header_ticket>(root);
    close static_slice_root(p);
    leak static_slice_root(p);
    close std::verifast::registered_arc_static(p, static_slice_root);
    leak std::verifast::registered_arc_static(p, static_slice_root);
}

// The base ticket is shared for the lifetime of the program. Only the
// pointer, padding and allocator of the temporary stack handle are borrowed.
lem borrow_static_arc<T, A, E>(k: lifetime_t, t: thread_id_t, l: *Arc<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>, root: *SliceArcInnerForStatic)
    nonghost_callers_only
    req pointer_within_limits(&(*ptr.as_ptr()).data) == true &*& [_](<T>.share)('static, t, &(*ptr.as_ptr()).data) &*&
        [_]frac_borrow('static, header_padding::<T>(ptr.as_ptr())) &*& typeid(T) == typeid([E; 0]) &*& typeid(A) == typeid(std::alloc::Global) &*& std::mem::align_of::<E>() <= 16 &*&
        [?g]arc_fields::<T, A>(l, ptr)() &*&
        *(&(*l).alloc) |-> ?a &*& std::alloc::Allocator(t, a, std::alloc::Global_alloc_id) &*&
        ptr.as_ptr() as usize == std::verifast::arc_static_constant().address &*& ptr.as_ptr() as pointer == &(*root).inner as pointer &*& [_]static_slice_root(root) &*& [?q]lifetime_token(k);
    ens [_](<Arc<T, A>>.share)(k, t, l) &*& [q]lifetime_token(k) &*&
        borrow_end_token(k, scaledp(g, arc_fields::<T, A>(l, ptr))) &*&
        borrow_end_token(k, std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, std::alloc::Global_alloc_id));
{
    points_to_limits(&(*l).alloc);
    open [_]static_slice_root(root);
    open [_]exists::<header_ticket>(?h);
    std::conditional_share_intro::<T>(True, 'static, t, &(*ptr.as_ptr()).data);
    close heap_payload_view::<T>(t, ptr.as_ptr() as pointer, none);
    leak heap_payload_view::<T>(t, ptr.as_ptr() as pointer, none);
    assert [?f]held_count(h, true)();
    let count = held_count(h, true);
    close scaledp(f, count)();
    borrow(k, scaledp(f, count));
    leak borrow_end_token(k, scaledp(f, count));
    full_borrow_into_frac(k, scaledp(f, count));
    frac_borrow_implies_scaled(k, f, count);
    let fields = arc_fields::<T, A>(l, ptr);
    close scaledp(g, fields)();
    borrow(k, scaledp(g, fields));
    full_borrow_into_frac(k, scaledp(g, fields));
    frac_borrow_implies_scaled(k, g, fields);
    std::alloc::close_Allocator_full_borrow_content_(t, &(*l).alloc);
    borrow(k, std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, std::alloc::Global_alloc_id));
    std::alloc::share_Allocator_full_borrow_content_(k, t, &(*l).alloc, std::alloc::Global_alloc_id);
    close exists::<header_ticket>(h);
    close exists::<std::ptr::NonNull<ArcInner<T>>>(ptr);
    close (<Arc<T, A>>.share)(k, t, l);
    leak (<Arc<T, A>>.share)(k, t, l);
}

lem end_static_arc<T, A>(k: lifetime_t, t: thread_id_t, l: *Arc<T, A>, ptr: std::ptr::NonNull<ArcInner<T>>, aid: std::alloc::alloc_id_t, g: real)
    nonghost_callers_only
    req [_]lifetime_dead_token(k) &*& borrow_end_token(k, scaledp(g, arc_fields::<T, A>(l, ptr))) &*&
        borrow_end_token(k, std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, aid));
    ens [g]arc_fields::<T, A>(l, ptr)() &*& *(&(*l).alloc) |-> ?a &*& std::alloc::Allocator(t, a, aid);
{
    borrow_end(k, scaledp(g, arc_fields::<T, A>(l, ptr)));
    open scaledp(g, arc_fields::<T, A>(l, ptr))();
    borrow_end(k, std::alloc::Allocator_full_borrow_content_::<A>(t, &(*l).alloc, aid));
    std::alloc::open_Allocator_full_borrow_content_::<A>(t, &(*l).alloc, aid);
}
@*/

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
    fn from(t: T) -> Self
    /*@ req thread_token(?thread) &*& <T>.own(thread, t); @*/
    /*@ ens thread_token(thread) &*& result.alloc == std::alloc::Global {} &*&
            *result.ptr.as_ptr() |-> ?inner &*& inner.data == t &*& inner.strong.inner() == 1 &*& inner.weak.inner() == 1 &*&
            <T>.own(thread, t) &*& std::alloc::alloc_block(result.ptr.as_ptr() as *u8, std::alloc::Layout::new::<ArcInner<T>>()); @*/
    /*@ on_unwind_ens thread_token(thread); @*/
    /*@ safety_proof {
        let r = call();
        let h = share_new_global(_t, r);
        into_arc_owner(_t, r, h);
    } @*/
    {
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
    fn from(v: Vec<T, A>) -> Arc<[T], A> {
        // ignore-tidy-undocumented-unsafe
        unsafe {
            let (vec_ptr, len, cap, alloc) = v.into_raw_parts_with_allocator();

            let rc_ptr = Self::allocate_for_slice_in(len, &alloc);
            ptr::copy_nonoverlapping(vec_ptr, (&raw mut (*rc_ptr).data) as *mut T, len);

            // Create a `Vec<T, &A>` with length 0, to deallocate the buffer
            // without dropping its contents or the allocator
            let _ = Vec::from_raw_parts_in(vec_ptr, 0, cap, &alloc);

            Self::from_ptr_in(rc_ptr, alloc)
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
/*@ req [_]std::mem::raw_tail_metadata(ptr); @*/
/*@ ens result == raw_offset(ptr); @*/
/*@ on_unwind_ens false; @*/
{
    // Align the unsized value to the end of the ArcInner.
    // Because ArcInner is repr(C), it will always be the last field in memory.
    // SAFETY: since the only unsized types possible are slices, trait objects,
    // and extern types, the input safety requirement is currently enough to
    // satisfy the requirements of Alignment::of_val_raw; this is an implementation
    // detail of the language that must not be relied upon outside of std.
    unsafe { data_offset_alignment(Alignment::of_val_raw(ptr)) }
}

// These helpers are used only from Kani contracts.
#[cfg(kani)]
#[inline]
unsafe fn arc_raw_parts<T: ?Sized>(
    ptr: *const T,
) -> (*const ArcInner<T>, *const T, *const Atomic<usize>) {
    let offset = unsafe { data_offset(ptr) };
    let inner = unsafe { ptr.byte_sub(offset) as *const ArcInner<T> };
    let data = unsafe { &raw const (*inner).data };
    let strong = unsafe { &raw const (*inner).strong };
    (inner, data, strong)
}

#[cfg(kani)]
#[inline]
unsafe fn arc_raw_layout_valid<T: ?Sized>(ptr: *const T) -> bool {
    let (_, data, _) = unsafe { arc_raw_parts(ptr) };
    ptr::addr_eq(ptr, data)
        && kani::mem::checked_size_of_raw(ptr) == Some(unsafe { mem::size_of_val_raw(data) })
        && kani::mem::checked_align_of_raw(ptr) == Some(unsafe { mem::align_of_val_raw(data) })
}

#[cfg(kani)]
#[inline]
unsafe fn arc_raw_valid<T: ?Sized>(ptr: *const T) -> bool {
    let strong = unsafe { arc_strong_ptr(ptr) };
    (unsafe { arc_raw_layout_valid(ptr) })
        && kani::mem::can_dereference(strong)
        && (unsafe { (*strong).load(Relaxed) >= 1 })
}

#[cfg(kani)]
#[inline]
unsafe fn arc_strong_ptr<T: ?Sized>(ptr: *const T) -> *const Atomic<usize> {
    unsafe { arc_raw_parts(ptr).2 }
}

#[cfg(kani)]
#[inline]
unsafe fn arc_weak_ptr<T: ?Sized>(ptr: *const T) -> *const Atomic<usize> {
    let offset = unsafe { data_offset(ptr) };
    let inner = unsafe { ptr.byte_sub(offset) as *const ArcInner<T> };
    unsafe { &raw const (*inner).weak }
}

#[cfg(kani)]
#[inline]
unsafe fn weak_raw_layout_valid<T: ?Sized>(ptr: *const T) -> bool {
    let (inner, data, _) = unsafe { arc_raw_parts(ptr) };

    kani::mem::same_allocation(ptr.cast::<u8>(), inner.cast::<u8>())
        && ptr::addr_eq(ptr, data)
        && kani::mem::checked_size_of_raw(ptr) == Some(unsafe { mem::size_of_val_raw(data) })
        && kani::mem::checked_align_of_raw(ptr) == Some(unsafe { mem::align_of_val_raw(data) })
}

#[cfg(kani)]
#[inline]
unsafe fn weak_raw_valid<T: ?Sized>(ptr: *const T) -> bool {
    if is_dangling(ptr) {
        true
    } else {
        let weak = unsafe { arc_weak_ptr(ptr) };

        (unsafe { weak_raw_layout_valid(ptr) })
            && kani::mem::can_dereference(weak)
            && unsafe { (*weak).load(Relaxed) > 0 }
    }
}

#[cfg(kani)]
#[inline]
unsafe fn weak_raw_count_snapshot<T: ?Sized>(ptr: *const T) -> Option<usize> {
    if is_dangling(ptr) {
        None
    } else {
        let weak = unsafe { arc_weak_ptr(ptr) };
        Some(unsafe { (*weak).load(Relaxed) })
    }
}

#[inline]
fn data_offset_alignment(alignment: Alignment) -> usize
/*@ req true; @*/
/*@ ens result == std::alloc::Layout::new::<ArcInner<()>>().size() + std::alloc::arc_padding_for(std::alloc::Layout::new::<ArcInner<()>>(), alignment); @*/
/*@ on_unwind_ens false; @*/
/*@ safety_proof { leak <std::mem::Alignment>.own(_t, alignment); call(); } @*/
{
    let layout = Layout::new::<ArcInner<()>>();
    layout.size() + layout.padding_needed_for(alignment)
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
pred_ctor arc_prefix_layout<T>()(l: std::alloc::Layout) = l == std::alloc::Layout::new::<ArcInner<()>>();
type_pred_def for<T> <ArcInner<T>>.arc_prefix_layout = arc_prefix_layout::<T>;

fix uninit_offset(tail: std::alloc::Layout) -> usize {
    std::alloc::Layout::new::<ArcInner<()>>().size() + std::alloc::arc_padding_for(std::alloc::Layout::new::<ArcInner<()>>(), std::mem::Alignment::new(tail.align()))
}
fix uninit_alignment(tail: std::alloc::Layout) -> usize {
    if tail.align() > std::alloc::Layout::new::<ArcInner<()>>().align() { tail.align() } else { std::alloc::Layout::new::<ArcInner<()>>().align() }
}
fix padded_tail_size(end: usize, align: usize) -> usize { end + (align - end % align) % align }

pred uninit_block(base: pointer, tail: std::alloc::Layout, aid: std::alloc::alloc_id_t) =
    std::alloc::alloc_block_in(aid, strip_pointer_metadata(base) as *u8, ?layout) &*&
    (strip_pointer_metadata(base) as *u8)[..layout.size()] |-?-> _ &*&
    uninit_offset(tail) + tail.size() <= layout.size() &*& layout.size() <= isize::MAX &*&
    layout.align() == uninit_alignment(tail) &*& layout.align() >= tail.align() &*&
    layout.size() == padded_tail_size(uninit_offset(tail) + tail.size(), layout.align()) &*& base.address != 0;

pred<T, A> <UniqueArcUninit<T, A>>.own(t, v) =
    exists::<A>(?alloc) &*& v.alloc == std::option::Option::Some(alloc) &*& std::alloc::Allocator(t, alloc, ?aid) &*&
    std::alloc::is_valid_layout(std::mem::size_of_val(&(*v.ptr.as_ptr()).data), std::mem::align_of_val(&(*v.ptr.as_ptr()).data)) == true &*&
    v.layout_for_value == std::alloc::Layout::for_value(&(*v.ptr.as_ptr()).data) &*& uninit_block(v.ptr.as_ptr() as pointer, v.layout_for_value, aid);

lem UniqueArcUninit_own_mono<T0, T1, A0, A1>()
    req type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        <UniqueArcUninit<T0, A0>>.own(?t, ?v) &*& is_subtype_of::<T0, T1>() == true &*& is_subtype_of::<A0, A1>() == true;
    ens type_interp::<T0>() &*& type_interp::<T1>() &*& type_interp::<A0>() &*& type_interp::<A1>() &*&
        <UniqueArcUninit<T1, A1>>.own(t, UniqueArcUninit::<T1, A1> { ptr: upcast(v.ptr), layout_for_value: upcast(v.layout_for_value), alloc: upcast(v.alloc) });
{
    open <UniqueArcUninit<T0, A0>>.own(t, v);
    let p = v.ptr.as_ptr();
    let q = p as *ArcInner<T1>;
    close arc_tail::<T0>()(p, typeid(T0), &(*p).data as pointer);
    close arc_tail::<T1>()(q, typeid(T1), &(*q).data as pointer);
    std::arc_tail_layout::<ArcInner<T0>, ArcInner<T1>, T0, T1>(p, &(*p).data, &(*q).data);
    open exists::<A0>(?alloc);
    std::option::arc_upcast_some::<A0, A1>(alloc);
    std::alloc::arc_upcast_layout(v.layout_for_value);
    std::alloc::Allocator_upcast::<A0, A1>(alloc);
    close exists::<A1>(upcast(alloc));
    std::ptr::NonNull_upcast::<ArcInner<T0>, ArcInner<T1>>(v.ptr);
    close <UniqueArcUninit<T1, A1>>.own(t, UniqueArcUninit::<T1, A1> { ptr: upcast(v.ptr), layout_for_value: upcast(v.layout_for_value), alloc: upcast(v.alloc) });
}
@*/

impl<T: ?Sized, A: Allocator> UniqueArcUninit<T, A> {
    /// Allocates an ArcInner with layout suitable to contain `for_value` or a clone of it.
    #[cfg(not(no_global_oom_handling))]
    fn new(for_value: &T, alloc: A) -> UniqueArcUninit<T, A> {
        let layout = Layout::for_value(for_value);
        // ignore-tidy-undocumented-unsafe
        let ptr = unsafe {
            Arc::allocate_for_layout(
                layout,
                |layout_for_arcinner| alloc.allocate(layout_for_arcinner),
                |mem| mem.with_metadata_of(ptr::from_ref(for_value) as *const ArcInner<T>),
            )
        };
        Self { ptr: NonNull::new(ptr).unwrap(), layout_for_value: layout, alloc: Some(alloc) }
    }

    /// Allocates an ArcInner with layout suitable to contain `for_value` or a clone of it,
    /// returning an error if allocation fails.
    fn try_new(for_value: &T, alloc: A) -> Result<UniqueArcUninit<T, A>, AllocError> {
        let layout = Layout::for_value(for_value);
        // ignore-tidy-undocumented-unsafe
        let ptr = unsafe {
            Arc::try_allocate_for_layout(
                layout,
                |layout_for_arcinner| alloc.allocate(layout_for_arcinner),
                |mem| mem.with_metadata_of(ptr::from_ref(for_value) as *const ArcInner<T>),
            )?
        };
        Ok(Self { ptr: NonNull::new(ptr).unwrap(), layout_for_value: layout, alloc: Some(alloc) })
    }

    /// Returns the pointer to be written into to initialize the [`Arc`].
    fn data_ptr(&mut self) -> *mut T
    /*@ req thread_token(?t) &*& *self |-> ?guard &*& <UniqueArcUninit<T, A>>.own(t, guard); @*/
    /*@ ens thread_token(t) &*& *self |-> guard &*& <UniqueArcUninit<T, A>>.own(t, guard) &*&
            result as pointer == ptr_add(guard.ptr.as_ptr() as pointer, uninit_offset(guard.layout_for_value)) &*& result as usize == &(*guard.ptr.as_ptr()).data as usize; @*/
    /*@ on_unwind_ens false; @*/
    {
        /*@ open <UniqueArcUninit<T, A>>.own(t, guard); @*/
        /*@ open uninit_block(guard.ptr.as_ptr() as pointer, guard.layout_for_value, ?aid); @*/
        /*@ open_points_to(self); @*/
        /*@ let tag = precreate_ref(&(*self).layout_for_value); @*/
        /*@ init_ref_readonly(tag, 1/2); @*/
        let offset = data_offset_alignment(self.layout_for_value.alignment());
        /*@ std::alloc::Layout_inv(guard.layout_for_value); @*/
        /*@ end_ref_readonly(tag); @*/
        // ignore-tidy-undocumented-unsafe
        let tail = unsafe { self.ptr.as_ptr().byte_add(offset) as *mut T };
        /*@ close arc_tail::<T>()(guard.ptr.as_ptr(), typeid(T), &(*guard.ptr.as_ptr()).data as pointer); @*/
        /*@ close arc_prefix_layout::<T>()(std::alloc::Layout::new::<ArcInner<()>>()); @*/
        /*@ std::arc_offset_tail_cast::<ArcInner<T>, T>(guard.ptr.as_ptr(), &(*guard.ptr.as_ptr()).data, std::alloc::Layout::new::<ArcInner<()>>(), offset); @*/
        /*@ close uninit_block(guard.ptr.as_ptr() as pointer, guard.layout_for_value, aid); @*/
        /*@ close <UniqueArcUninit<T, A>>.own(t, guard); @*/
        /*@ close_points_to(self); @*/
        tail
    }

    /// Upgrade this into a normal [`Arc`].
    ///
    /// # Safety
    ///
    /// The data must have been initialized (by writing to [`Self::data_ptr()`]).
    unsafe fn into_arc(self) -> Arc<T, A> {
        let mut this = ManuallyDrop::new(self);
        let ptr = this.ptr.as_ptr();
        let alloc = this.alloc.take().unwrap();

        // SAFETY: The pointer is valid as per `UniqueArcUninit::new`, and the caller is responsible
        // for having initialized the data.
        unsafe { Arc::from_ptr_in(ptr, alloc) }
    }
}

impl<T: ?Sized, A: Allocator> Drop for UniqueArcUninit<T, A> {
    fn drop(&mut self) {
        // SAFETY:
        // * new() produced a pointer safe to deallocate.
        // * We own the pointer unless into_arc() was called, which forgets us.
        unsafe {
            self.alloc.take().unwrap().deallocate(
                self.ptr.cast(),
                arcinner_layout_for_value_layout(self.layout_for_value),
            );
        }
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
    /*@ req thread_token(?t) &*& <T>.own(t, value); @*/
    /*@ ens thread_token(t) &*& <UniqueArc<T, std::alloc::Global>>.own(t, result); @*/
    /*@ on_unwind_ens thread_token(t); @*/
    {
        /*@ std::alloc::produce_Allocator_Global(t); @*/
        /*@ std::alloc::Allocator_to_own(std::alloc::Global {}); @*/
        Self::new_in(value, Global)
    }

    /// Like [`new`](Self::new), but returns an error if the allocation
    /// fails, instead of calling [`handle_alloc_error`].
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    pub fn try_new(value: T) -> Result<Self, AllocError> {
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
    /*@ req thread_token(?t) &*& <T>.own(t, data) &*& <A>.own(t, alloc); @*/
    /*@ ens thread_token(t) &*& <UniqueArc<T, A>>.own(t, result); @*/
    /*@ on_unwind_ens thread_token(t); @*/
    {
        /*@ std::alloc::open_Allocator_own(alloc); @*/
        /*@ std::alloc::arc_allocator_id::<A>(alloc); @*/
        let inner = ArcInner {
            strong: atomic::AtomicUsize::new(0),
            // keep one weak reference so if all the weak pointers that are created are dropped
            // the UniqueArc still stays valid.
            weak: atomic::AtomicUsize::new(1),
            data,
        };
        /*@ let value = inner; @*/
        /*@ charge_inner_allocation(t, value); @*/
        let boxed = Box::new_in(inner, alloc);
        /*@ finish_inner_allocation(t, value); @*/
        let (ptr, alloc) = Box::into_non_null_with_allocator(boxed);
        let unique = Self { ptr, _marker: PhantomData, _marker2: PhantomData, alloc };
        /*@ initialize_unique_box(t, unique); @*/
        unique
    }

    /// Like [`new_in`](Self::new_in), but returns an error if the allocation
    /// fails, instead of calling [`handle_alloc_error`].
    #[unstable(feature = "unique_rc_arc", issue = "112566")]
    // #[unstable(feature = "allocator_api", issue = "163177")]
    pub fn try_new_in(data: T, alloc: A) -> Result<Self, AllocError> {
        let (ptr, alloc) = Box::into_non_null_with_allocator(Box::try_new_in(
            ArcInner {
                strong: atomic::AtomicUsize::new(0),
                // keep one weak reference so if all the weak pointers that are created are dropped
                // the UniqueArc still stays valid.
                weak: atomic::AtomicUsize::new(1),
                data,
            },
            alloc,
        )?);
        Ok(Self { ptr, _marker: PhantomData, _marker2: PhantomData, alloc })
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
    unsafe fn from_raw_with_allocator(ptr: *const T, alloc: A) -> Self {
        // SAFETY: Upheld by caller.
        let offset = unsafe { data_offset(ptr) };

        // Reverse the offset to find the original ArcInner.
        // SAFETY: Upheld by caller.
        let rc_ptr = unsafe { ptr.byte_sub(offset) as *mut ArcInner<T> };

        Self {
            // SAFETY: Upheld by caller.
            ptr: unsafe { NonNull::new_unchecked(rc_ptr) },
            _marker: PhantomData,
            _marker2: PhantomData,
            alloc,
        }
    }

    fn into_raw_with_allocator(this: Self) -> (*const T, A) {
        let this = ManuallyDrop::new(this);
        // SAFETY: The copy of the allocator stored in `this` is forgotten
        (Self::as_ptr(&*this), unsafe { ptr::read(&this.alloc) })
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
    /*@ req thread_token(?t) &*& <UniqueArc<T,A>>.own(t, this); @*/
    /*@ ens thread_token(t) &*& <Arc<T,A>>.own(t, result) &*& result.ptr == this.ptr &*& result.alloc == this.alloc; @*/
    /*@ on_unwind_ens false; @*/
    {
        /*@ assert [?share](*&this |-> ?owner); @*/
        /*@ open <UniqueArc<T,A>>.own(t, owner); @*/
        /*@ open exists::<header_ticket>(?h); @*/
        /*@ open_points_to(&this); @*/
        let packed = ManuallyDrop::new(this);
        /*@ close_points_to(&packed, 1/2); @*/
        /*@ let a = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(a, 1/2); @*/
        /*@ open_points_to(a); @*/
        /*@ let tag_a = precreate_ref(&(*a).alloc); @*/
        /*@ init_ref_readonly(tag_a, 1/2); @*/
        // Move the allocator from the ManuallyDrop into the published Arc.
        let alloc: A = unsafe { ptr::read(&packed.alloc) };
        /*@ end_ref_readonly(tag_a); @*/
        /*@ close_points_to(a, 1/4); @*/
        /*@ end_ref_readonly(a); @*/
        /*@ let source = precreate_ref(&packed); @*/
        /*@ init_ref_readonly(source, 1/2); @*/
        /*@ open_points_to(source); @*/
        /*@ let p = owner.ptr.as_ptr(); @*/
        /*@ open builder_context(t, p, h); @*/
        /*@ open builder_details(t, p, h); @*/
        /*@ concrete_fields(p, h); @*/
        /*@ match h { NoHeader => {} HeaderTicket(sp, wp, state, sid, wid, gen, origin, root, b, f) => {
            match b { StaticBacking => {} HeapBacking(dk, loan, shared, storage) => {} }
        } } @*/
        /*@ let dk = payload_lifetime(heap_payload_site(h)); @*/
        /*@ share_heap_word(t, p, h, true, &(*p).strong); @*/
        /*@ let tag = begin_atomic_projection(dk, t, &(*p).strong); @*/
        unsafe {
            let strong = &(*packed.ptr.as_ptr()).strong;
            /*@ end_atomic_projection(tag); @*/
            /*@ close_points_to(source, 1/4); @*/
            /*@ end_ref_readonly(source); @*/
            /*@ close builder_details(t, p, h); @*/
            /*@ close builder_context(t, p, h); @*/
            /*@ retag_count_site(h, true, &(*p).strong, tag); @*/
            /*@ prepare_builder_store(t, p, h, tag); @*/
            /*@ close exists::<option<std::sync::atomic::unlock_read>>(none); @*/
            /*@ close std::sync::atomic::store_thread(t, tag, 1, none); @*/
            strong.store(1, Release); //~ignore_ref_creation
            /*@ open std::sync::atomic::stored_thread(t, tag, ?old, none); @*/
            /*@ finish_builder_store(t, p, h, tag); @*/
            /*@ let dst = precreate_ref(&packed); @*/
            /*@ init_ref_readonly(dst, 1/2); @*/
            /*@ open_points_to(dst); @*/
            let result = Arc::from_inner_in(packed.ptr, alloc);
            /*@ close_points_to(dst, 1/4); @*/
            /*@ end_ref_readonly(dst); @*/
            /*@ open_points_to(&packed); @*/
            /*@ open [1/2]points_to(&this.ptr, _); @*/
            /*@ std::ptr::close_NonNull_own(t, owner.ptr); @*/
            /*@ published_owner::<T>(t, p); @*/
            /*@ close <Arc<T,A>>.own(t, result); @*/
            result
        }
    }

    #[cfg(not(no_global_oom_handling))]
    fn weak_count(this: &Self) -> usize {
        this.inner().weak.load(Acquire) - 1
    }

    #[cfg(not(no_global_oom_handling))]
    fn inner(&self) -> &ArcInner<T> {
        // SAFETY: while this UniqueArc is alive we're guaranteed that the inner pointer is valid.
        unsafe { self.ptr.as_ref() }
    }

    fn as_ptr(this: &Self) -> *const T {
        let ptr: *mut ArcInner<T> = NonNull::as_ptr(this.ptr);

        // SAFETY: This cannot go through Deref::deref or UniqueArc::inner because
        // this is required to retain raw/mut provenance such that e.g. `get_mut` can
        // write through the pointer after the Rc is recovered through `from_raw`.
        unsafe { &raw mut (*ptr).data }
    }

    #[inline]
    fn into_inner_with_allocator(this: Self) -> (NonNull<ArcInner<T>>, A) {
        let this = mem::ManuallyDrop::new(this);
        // SAFETY: Pointer is valid for reads and only read once.
        (this.ptr, unsafe { ptr::read(&this.alloc) })
    }

    #[inline]
    unsafe fn from_inner_in(ptr: NonNull<ArcInner<T>>, alloc: A) -> Self {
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
    /*@ req thread_token(?t) &*& [_](<UniqueArc<T,A>>.share)('a,t,this) &*& [?q]lifetime_token('a); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <Weak<T,A>>.own(t,result) &*& exists::<header_ticket>(?left) &*& held_count(left,false)() &*& owner_binding(left,t)(); @*/
    /*@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& exists::<header_ticket>(?left) &*& held_count(left,false)() &*& owner_binding(left,t)(); @*/
    /*@ safety_proof {
        call();
        open exists::<header_ticket>(?left);
        leak held_count(left,false)();
        leak owner_binding(left,_t)();
    } @*/
    {
        /*@ open [_](<UniqueArc<T,A>>.share)('a,t,this); @*/
        /*@ open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?stored); @*/
        /*@ open [_]exists::<header_ticket>(?h); @*/
        /*@ let p = stored.as_ptr(); @*/
        /*@ let dk = payload_lifetime(heap_payload_site(h)); @*/
        /*@ registered_counter_sites(p,h); @*/
        /*@ share_heap_word(t,p,h,false,&(*p).weak); @*/
        /*@ produce_type_interp::<std::sync::atomic::AtomicUsize>(); @*/
        /*@ share_mono::<std::sync::atomic::AtomicUsize>(dk,'a,t,&(*p).weak); @*/
        /*@ leak type_interp::<std::sync::atomic::AtomicUsize>(); @*/
        /*@ lifetime_token_inv('a); @*/
        /*@ let f = open_frac_borrow('a,unique_fields::<T,A>(this,stored),q/4); @*/
        /*@ open [f]unique_fields::<T,A>(this,stored)(); @*/
        /*@ let tag = begin_atomic_projection('a,t,&(*p).weak); @*/
        /*@ retag_count_site(h,false,&(*p).weak,tag); @*/
        /*@ let part = open_count_part('a,builder_stamp(h),q/4); @*/
        /*@ let id = prepare_builder_increment(t,p as pointer,h,tag,part); @*/
        // Using a relaxed ordering is alright here, as knowledge of the
        // original reference prevents other threads from erroneously deleting
        // the object or converting the object to a normal `Arc<T, A>`.
        //
        // Note that we don't need to test if the weak counter is locked because there
        // are no such operations like `Arc::get_mut` or `Arc::make_mut` that will lock
        // the weak counter.
        //
        // SAFETY: This pointer was allocated at creation time so we know it is valid.
        let old_size = unsafe { (*this.ptr.as_ptr()).weak.fetch_add(1, Relaxed) };

        /*@ finish_builder_increment(t,p as pointer,h,tag,id,part); @*/
        /*@ close_count_part('a,builder_stamp(h),part); @*/
        /*@ end_atomic_projection(tag); @*/
        /*@ close [f]unique_fields::<T,A>(this,stored)(); @*/
        /*@ close_frac_borrow(f,unique_fields::<T,A>(this,stored)); @*/
        // See comments in Arc::clone() for why we do this (for mem::forget).
        if old_size > MAX_REFCOUNT {
            intrinsics::abort_immediate();
        }

        /*@ let field = open_frac_borrow('a,unique_fields::<T,A>(this,stored),q/2); @*/
        /*@ open [field]unique_fields::<T,A>(this,stored)(); @*/
        let ptr = this.ptr;
        /*@ close [field]unique_fields::<T,A>(this,stored)(); @*/
        /*@ close_frac_borrow(field,unique_fields::<T,A>(this,stored)); @*/
        /*@ let alloc_tag = precreate_ref(&(*this).alloc); @*/
        /*@ std::alloc::init_ref_Allocator_share('a,t,alloc_tag); @*/
        /*@ std::alloc::close_Allocator_share('a,t,alloc_tag); @*/
        /*@ std::alloc::arc_allocator_share_id::<A>(alloc_tag); @*/
        /*@ let a = open_frac_borrow('a,ref_initialized_(alloc_tag),q/2); @*/
        /*@ open [a]ref_initialized_::<A>(alloc_tag)(); @*/
        let allocator = &this.alloc;
        /*@ close [a]ref_initialized_::<A>(alloc_tag)(); @*/
        /*@ close_frac_borrow(a,ref_initialized_(alloc_tag)); @*/
        let alloc = allocator.clone/*@::<A, 'a>@*/();
        /*@ std::alloc::open_Allocator_own(alloc); @*/
        /*@ std::alloc::arc_allocator_id::<A>(alloc); @*/
        /*@ std::ptr::close_NonNull_own::<ArcInner<T>>(t,ptr); @*/
        /*@ close <Weak<T,A>>.own(t,Weak::<T,A> { ptr: stored, alloc: alloc }); @*/
        // On success the returned Weak holds the new count. A panicking clone abandons it.
        /*@ close held_count(NoHeader,false)(); @*/
        /*@ close owner_binding(NoHeader,t)(); @*/
        /*@ close exists::<header_ticket>(NoHeader); @*/
        Weak { ptr, alloc }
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
    pub unsafe fn assume_init(self) -> UniqueArc<T, A> {
        let (ptr, alloc) = UniqueArc::into_inner_with_allocator(self);
        // SAFETY: Upheld by caller.
        unsafe { UniqueArc::from_inner_in(ptr.cast(), alloc) }
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized, A: Allocator> Deref for UniqueArc<T, A> {
    type Target = T;

    fn deref<'a>(&'a self) -> &'a T
    /*@ req thread_token(?t) &*& [_](<UniqueArc<T,A>>.share)('a,t,self) &*& [?q]lifetime_token('a); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& [_](<T>.share)('a,t,result); @*/
    /*@ on_unwind_ens false; @*/
    {
        /*@ let k = 'a; @*/
        /*@ open [_](<UniqueArc<T,A>>.share)(k,t,self); @*/
        /*@ open [_]exists::<std::ptr::NonNull<ArcInner<T>>>(?ptr); @*/
        /*@ open [_]exists::<header_ticket>(?h); @*/
        /*@ let p = ptr.as_ptr(); @*/
        /*@ let dk = payload_lifetime(heap_payload_site(h)); @*/
        /*@ registered_counter_sites(p,h); @*/
        /*@ share_heap_word(t,p,h,true,&(*p).strong); @*/
        /*@ share_heap_word(t,p,h,false,&(*p).weak); @*/
        /*@ produce_type_interp::<std::sync::atomic::AtomicUsize>(); @*/
        /*@ share_mono::<std::sync::atomic::AtomicUsize>(dk,k,t,&(*p).strong); @*/
        /*@ share_mono::<std::sync::atomic::AtomicUsize>(dk,k,t,&(*p).weak); @*/
        /*@ leak type_interp::<std::sync::atomic::AtomicUsize>(); @*/
        /*@ open [_]header_at(p as pointer,h); @*/
        /*@ match h { NoHeader => {} HeaderTicket(sp,wp,state,sid,wid,gen,origin,root,b,f) => {} } @*/
        /*@ open [_]heap_payload_view::<T>(t,p as pointer,heap_payload_site(h)); @*/
        /*@ produce_type_interp::<T>(); @*/
        /*@ frac_borrow_mono(dk, k, header_padding::<T>(ptr.as_ptr())); @*/
        /*@ let f = open_frac_borrow(k, unique_fields::<T, A>(self, ptr), q/2); @*/
        /*@ open [f]unique_fields::<T, A>(self, ptr)(); @*/
        /*@ points_to_limits(&(*self).ptr); @*/
        /*@ let ptr_ref = precreate_ref(&(*self).ptr); @*/
        /*@ init_ref_readonly(ptr_ref, 1/2); @*/
        /*@ let header_tag = precreate_ref(ptr.as_ptr()); @*/
        /*@ close (<ArcInner<T>>.share)(k, t, ptr.as_ptr()); @*/
        /*@ leak (<ArcInner<T>>.share)(k, t, ptr.as_ptr()); @*/
        /*@ produce_type_interp::<ArcInner<T>>(); @*/
        /*@ init_ref_share::<ArcInner<T>>(k, t, header_tag); @*/
        /*@ open [_](<ArcInner<T>>.share)(k, t, header_tag); @*/
        /*@ leak type_interp::<ArcInner<T>>(); @*/
        /*@ let init = open_frac_borrow(k, ref_initialized_(header_tag), q/4); @*/
        /*@ open [init]ref_initialized_::<ArcInner<T>>(header_tag)(); @*/
        let inner;
        {
            /*@ let_lft 'out = k; @*/
            /*@ close std::ptr::nonnull_read(k, t, header_tag, false); @*/
            inner = unsafe { self.ptr.as_ref/*@::<ArcInner<T>, 'out, 'out>@*/() };
        }
        /*@ open std::ptr::nonnull_read(k, t, header_tag, false); @*/
        /*@ close [init]ref_initialized_::<ArcInner<T>>(header_tag)(); @*/
        /*@ close_frac_borrow(init, ref_initialized_(header_tag)); @*/
        /*@ leak type_interp::<T>(); @*/
        /*@ end_ref_readonly(ptr_ref); @*/
        /*@ close [f]unique_fields::<T, A>(self, ptr)(); @*/
        /*@ close_frac_borrow(f, unique_fields::<T, A>(self, ptr)); @*/
        /*@ let tag = precreate_ref(&(*inner).data); @*/
        /*@ produce_type_interp::<T>(); @*/
        /*@ init_ref_share::<T>(k, t, tag); @*/
        /*@ let tail_fraction = open_frac_borrow(k, ref_initialized_(tag), q/2); @*/
        /*@ open [tail_fraction]ref_initialized_::<T>(tag)(); @*/
        let data = &inner.data;
        /*@ close [tail_fraction]ref_initialized_::<T>(tag)(); @*/
        /*@ close_frac_borrow(tail_fraction, ref_initialized_(tag)); @*/
        /*@ leak type_interp::<T>(); @*/
        data
    }
}

// #[unstable(feature = "unique_rc_arc", issue = "112566")]
#[unstable(feature = "pin_coerce_unsized_trait", issue = "150112")]
unsafe impl<T: ?Sized, A: StaticAllocator> PinSafePointer for UniqueArc<T, A> {}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
impl<T: ?Sized, A: Allocator> DerefMut for UniqueArc<T, A> {
    fn deref_mut<'a>(&'a mut self) -> &'a mut T
    /*@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& full_borrow('a, UniqueArc_full_borrow_content::<T,A>(t, self)); @*/
    /*@ ens thread_token(t) &*& [q]lifetime_token('a) &*& full_borrow('a, (<T>.full_borrow_content)(t, result)); @*/
    /*@ on_unwind_ens false; @*/
    {
        /*@ let ptr = lend_builder_payload('a, t, self); @*/
        /*@ let f = open_frac_borrow('a, unique_pointer::<T,A>(self, ptr), q/2); @*/
        /*@ open [f]unique_pointer::<T,A>(self, ptr)(); @*/
        /*@ points_to_limits(&(*self).ptr); @*/
        // SAFETY: This pointer was allocated at creation time so we know it is valid. We know we
        // have unique ownership and therefore it's safe to make a mutable reference because
        // `UniqueArc` owns the only strong reference to itself.
        // We also need to be careful to only create a mutable reference to the `data` field,
        // as a mutable reference to the entire `ArcInner` would assert uniqueness over the
        // ref count fields too, invalidating any attempt by `Weak`s to access the ref count.
        let data = unsafe { &mut (*self.ptr.as_ptr()).data };
        /*@ close [f]unique_pointer::<T,A>(self, ptr)(); @*/
        /*@ close_frac_borrow(f, unique_pointer::<T,A>(self, ptr)); @*/
        data
    }
}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
// #[unstable(feature = "deref_pure_trait", issue = "87121")]
unsafe impl<T: ?Sized, A: Allocator> DerefPure for UniqueArc<T, A> {}

#[unstable(feature = "unique_rc_arc", issue = "112566")]
unsafe impl<#[may_dangle] T: ?Sized, A: Allocator> Drop for UniqueArc<T, A> {
    fn drop(&mut self)
    /*@ req thread_token(?t) &*& UniqueArc_full_borrow_content::<T,A>(t, self)(); @*/
    /*@ ens thread_token(t) &*& (*self).ptr |-> ?p &*& struct_UniqueArc_padding::<T,A>(self) &*& std::alloc::ref_Allocator_end_token_at_lifetime::<A>(t,?tag,&(*self).alloc,?aid,?k) &*& ref_initialized(tag) &*& lifetime_token(k); @*/
    /*@ on_unwind_ens thread_token(t) &*& (*self).ptr |-> ?p &*& struct_UniqueArc_padding::<T,A>(self) &*& std::alloc::ref_Allocator_end_token_at_lifetime::<A>(t,?tag,&(*self).alloc,?aid,?k) &*& ref_initialized(tag) &*& lifetime_token(k); @*/
    /*@ safety_proof {
        call();
        assert lifetime_token(?k);
        end_lifetime(k);
        std::alloc::end_ref_Allocator_at_lifetime::<A>();
        assert (*self).alloc |-> ?a;
        std::alloc::Allocator_to_own(a);
        assert (*self).ptr |-> ?ptr;
        std::ptr::close_NonNull_own(_t, ptr);
    } @*/
    {
        /*@ open UniqueArc_full_borrow_content::<T,A>(t, self)(); @*/
        /*@ assert *self |-> ?v; @*/
        /*@ open <UniqueArc<T,A>>.own(t, v); @*/
        /*@ open exists::<header_ticket>(?h); @*/
        /*@ retire_builder(t, v.ptr, h); @*/
        /*@ produce_type_interp::<T>(); @*/
        /*@ std::make_cell_box::<T>(t, &(*v.ptr.as_ptr()).data); @*/
        /*@ std::open_cell_box::<T>(t, t, &(*v.ptr.as_ptr()).data); @*/
        /*@ leak type_interp::<T>(); @*/
        /*@ open_points_to(self); @*/
        /*@ let a = precreate_ref(&(*self).alloc); @*/
        /*@ let k = begin_lifetime(); @*/
        {
            /*@ let_lft 'guard = k; @*/
            /*@ std::alloc::init_ref_Allocator_at_lifetime::<'guard, A>(a); @*/
            // See Arc::drop_slow. The local Weak guards the allocation during payload drop.
            let _weak = Weak { ptr: self.ptr, alloc: &self.alloc };
            /*@ close exists::<header_ticket>(h); @*/
            unsafe { drop_with_weak__VeriFast_wrapper/*@::<T, &'guard A>@*/(self.ptr.as_ptr(), _weak) };
        }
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

// ===================================================================================
// Challenge 27: Verify atomically reference-counted implementation harnesses
// ===================================================================================

#[cfg(kani)]
#[unstable(feature = "kani", issue = "none")]
mod verify {
    use core::any::Any;
    use core::ffi::CStr;
    use core::marker::PhantomPinned;

    use super::*;

    fn verifier_nondet_vec<T>() -> Vec<T> {
        let cap: usize = kani::any();
        let elem_layout = Layout::new::<T>();
        kani::assume(elem_layout.repeat(cap).is_ok());
        let mut v = Vec::<T>::with_capacity(cap);
        unsafe {
            let sz: usize = kani::any();
            kani::assume(sz <= cap);
            // Keep the CI configuration stable by bounding this otherwise unbounded symbolic
            // length. The full Arc harness suite can exceed the resource budget of shared CI
            // runners when every harness explores an unbounded length, so this assumption is
            // only a verification-time tractability limit for CI. It is not a safety condition,
            // does not describe the function's behavior, and does not assume the proof result.
            // For local verification, this bound can be removed to restore the actual unbounded
            // input space; the harnesses are intended to be unbounded outside CI.
            kani::assume(sz <= 25);
            ptr::write_bytes(
                v.as_mut_ptr().cast::<u8>(),
                kani::any::<u8>(),
                mem::size_of::<T>() * sz,
            );
            let initialized = ptr::slice_from_raw_parts(v.as_ptr(), sz);
            // Constrain only the harness-generated bytes to form valid `T`
            // values before `set_len`, as required by its safety contract.
            // This does not assume any property or result of the boxed function
            // under verification, so it is not assuming the proof conclusion.
            kani::assume(core::ub_checks::can_dereference(initialized));
            v.set_len(sz);
        }
        v
    }

    fn arc_slice_layout_ok<T>(len: usize) -> bool {
        Layout::array::<T>(len)
            .and_then(|value_layout| Layout::new::<ArcInner<()>>().extend(value_layout).map(|_| ()))
            .is_ok()
    }

    fn nondet_arc_slice<T>(vec: &Vec<T>) -> &[T] {
        let len = vec.len();
        kani::assume(arc_slice_layout_ok::<T>(len));
        vec.as_slice()
    }

    fn verifier_nondet_vec_arc<T>() -> Vec<T> {
        let vec = verifier_nondet_vec();
        kani::assume(arc_slice_layout_ok::<T>(vec.len()));
        vec
    }

    // === UNSAFE FUNCTIONS ===

    // Harness for Arc::assume_init.
    macro_rules! gen_assume_init_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(Arc::<core::mem::MaybeUninit<T>, A>::assume_init)]
            pub fn $name() {
                let value: $ty = kani::any::<$ty>();
                let expected = value.clone();
                let mut uninit: Arc<mem::MaybeUninit<$ty>, Global> = Arc::new_uninit_in(Global);
                Arc::get_mut(&mut uninit).unwrap().write(value);
                let init: Arc<$ty, Global> = unsafe { uninit.assume_init() };
                kani::cover(true, "Arc::assume_init contract call is reachable");
                assert_eq!(&*init, &expected);
            }
        };
    }

    gen_assume_init_harness!(harness_arc_assume_init_i32, i32);
    gen_assume_init_harness!(harness_arc_assume_init_unit, ());
    gen_assume_init_harness!(harness_arc_assume_init_array, [u8; 4]);
    gen_assume_init_harness!(harness_arc_assume_init_bool, bool);

    // Harness for Arc<[MaybeUninit<T>]>::assume_init.
    macro_rules! gen_assume_init_slice_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(Arc::<[core::mem::MaybeUninit<T>], A>::assume_init)]
            pub fn $name() {
                let len = kani::any_where(|l: &usize| arc_slice_layout_ok::<$elem>(*l));
                // Keep symbolic slice allocation tractable on macOS CI; Ubuntu remains unbounded.
                #[cfg(target_os = "macos")]
                kani::assume(len <= 4);
                let mut initialized = Vec::<mem::MaybeUninit<$elem>, Global>::with_capacity(len);
                unsafe {
                    initialized.set_len(len);
                    ptr::write_bytes(
                        initialized.as_mut_ptr().cast::<u8>(),
                        kani::any::<u8>(),
                        mem::size_of::<$elem>() * len,
                    );
                }
                let uninit: Arc<[mem::MaybeUninit<$elem>], Global> = Arc::from(initialized);
                let _result: Arc<[$elem], Global> = unsafe { uninit.assume_init() };
                kani::cover(true, "Arc<[MaybeUninit<T>]>::assume_init contract call is reachable");
            }
        };
    }

    gen_assume_init_slice_harness!(harness_arc_assume_init_slice_i32, i32);
    gen_assume_init_slice_harness!(harness_arc_assume_init_slice_unit, ());
    gen_assume_init_slice_harness!(harness_arc_assume_init_slice_array, [u8; 4]);

    // Harness for Arc::from_raw.
    macro_rules! gen_from_raw_sized_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(Arc::<$ty>::from_raw)]
            pub fn $name() {
                let value: $ty = kani::any();
                let arc: Arc<$ty> = Arc::new(value);
                let ptr: *const $ty = Arc::into_raw(arc);
                let _: Arc<$ty> = unsafe { Arc::from_raw(ptr) };
                kani::cover(true, "Arc::from_raw contract call is reachable");
            }
        };
    }

    macro_rules! gen_from_raw_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(Arc::<[$elem]>::from_raw)]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem]> = Arc::from(vec);
                let ptr: *const [$elem] = Arc::into_raw(arc);
                let _: Arc<[$elem]> = unsafe { Arc::from_raw(ptr) };
                kani::cover(true, "Arc<[T]>::from_raw contract call is reachable");
            }
        };
    }

    gen_from_raw_sized_harness!(harness_arc_from_raw_i32, i32);
    gen_from_raw_sized_harness!(harness_arc_from_raw_bool, bool);
    gen_from_raw_sized_harness!(harness_arc_from_raw_unit, ());
    gen_from_raw_sized_harness!(harness_arc_from_raw_array, [u8; 4]);

    gen_from_raw_unsized_harness!(harness_arc_from_raw_vec_u8, u8);
    gen_from_raw_unsized_harness!(harness_arc_from_raw_vec_u32, u32);

    // Harness for Arc::increment_strong_count.
    macro_rules! gen_increment_strong_count_sized_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(Arc::<$ty>::increment_strong_count)]
            pub fn $name() {
                let value: $ty = kani::any();
                let arc: Arc<$ty> = Arc::new(value);
                let ptr: *const $ty = Arc::into_raw(arc);
                unsafe {
                    Arc::<$ty>::increment_strong_count(ptr);
                    kani::cover(true, "Arc::increment_strong_count contract call is reachable");
                    let _recovered: Arc<$ty> = Arc::from_raw(ptr);
                    Arc::<$ty>::decrement_strong_count(ptr);
                }
            }
        };
    }

    macro_rules! gen_increment_strong_count_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(Arc::<[$elem]>::increment_strong_count)]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem]> = Arc::from(vec);
                let ptr: *const [$elem] = Arc::into_raw(arc);
                unsafe {
                    Arc::<[$elem]>::increment_strong_count(ptr);
                    kani::cover(
                        true,
                        "Arc<[T]>::increment_strong_count contract call is reachable",
                    );
                    let _recovered: Arc<[$elem]> = Arc::from_raw(ptr);
                    Arc::<[$elem]>::decrement_strong_count(ptr);
                }
            }
        };
    }

    gen_increment_strong_count_sized_harness!(harness_arc_increment_strong_count_i32, i32);
    gen_increment_strong_count_sized_harness!(harness_arc_increment_strong_count_bool, bool);
    gen_increment_strong_count_sized_harness!(harness_arc_increment_strong_count_unit, ());
    gen_increment_strong_count_sized_harness!(harness_arc_increment_strong_count_array, [u8; 4]);

    gen_increment_strong_count_unsized_harness!(harness_arc_increment_strong_count_vec_u8, u8);
    gen_increment_strong_count_unsized_harness!(harness_arc_increment_strong_count_vec_u32, u32);

    // Harness for Arc::decrement_strong_count.
    macro_rules! gen_decrement_strong_count_sized_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(Arc::<$ty>::decrement_strong_count)]
            pub fn $name() {
                let value: $ty = kani::any();
                let arc: Arc<$ty> = Arc::new(value);
                let ptr: *const $ty = Arc::into_raw(arc);
                unsafe {
                    Arc::<$ty>::increment_strong_count(ptr);
                    Arc::<$ty>::decrement_strong_count(ptr);
                    kani::cover(true, "Arc::decrement_strong_count contract call is reachable");
                    let _: Arc<$ty> = Arc::from_raw(ptr);
                }
            }
        };
    }

    macro_rules! gen_decrement_strong_count_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(Arc::<[$elem]>::decrement_strong_count)]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem]> = Arc::from(vec);
                let ptr: *const [$elem] = Arc::into_raw(arc);
                unsafe {
                    Arc::<[$elem]>::increment_strong_count(ptr);
                    Arc::<[$elem]>::decrement_strong_count(ptr);
                    kani::cover(
                        true,
                        "Arc<[T]>::decrement_strong_count contract call is reachable",
                    );
                    let _: Arc<[$elem]> = Arc::from_raw(ptr);
                }
            }
        };
    }

    gen_decrement_strong_count_sized_harness!(harness_arc_decrement_strong_count_i32, i32);
    gen_decrement_strong_count_sized_harness!(harness_arc_decrement_strong_count_bool, bool);
    gen_decrement_strong_count_sized_harness!(harness_arc_decrement_strong_count_unit, ());
    gen_decrement_strong_count_sized_harness!(harness_arc_decrement_strong_count_array, [u8; 4]);

    gen_decrement_strong_count_unsized_harness!(harness_arc_decrement_strong_count_vec_u8, u8);
    gen_decrement_strong_count_unsized_harness!(harness_arc_decrement_strong_count_vec_u32, u32);

    // Harness for Arc::from_raw_in.
    macro_rules! gen_from_raw_in_sized_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(Arc::<$ty, Global>::from_raw_in)]
            pub fn $name() {
                let value: $ty = kani::any();
                let arc: Arc<$ty, Global> = Arc::new_in(value, Global);
                let (ptr, alloc): (*const $ty, Global) = Arc::into_raw_with_allocator(arc);
                let _: Arc<$ty, Global> = unsafe { Arc::from_raw_in(ptr, alloc) };
                kani::cover(true, "Arc::from_raw_in contract call is reachable");
            }
        };
    }

    macro_rules! gen_from_raw_in_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(Arc::<[$elem], Global>::from_raw_in)]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem], Global> = Arc::from(vec);
                let (ptr, alloc): (*const [$elem], Global) = Arc::into_raw_with_allocator(arc);
                let _: Arc<[$elem], Global> = unsafe { Arc::from_raw_in(ptr, alloc) };
                kani::cover(true, "Arc<[T]>::from_raw_in contract call is reachable");
            }
        };
    }

    gen_from_raw_in_sized_harness!(harness_arc_from_raw_in_i32, i32);
    gen_from_raw_in_sized_harness!(harness_arc_from_raw_in_unit, ());
    gen_from_raw_in_sized_harness!(harness_arc_from_raw_in_bool, bool);
    gen_from_raw_in_sized_harness!(harness_arc_from_raw_in_array, [u8; 4]);

    gen_from_raw_in_unsized_harness!(harness_arc_from_raw_in_vec_u8, u8);
    gen_from_raw_in_unsized_harness!(harness_arc_from_raw_in_vec_u32, u32);

    // Harness for Arc::increment_strong_count_in.
    macro_rules! gen_increment_strong_count_in_sized_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(Arc::<$ty, Global>::increment_strong_count_in)]
            pub fn $name() {
                let value: $ty = kani::any();
                let arc: Arc<$ty, Global> = Arc::new_in(value, Global);
                let (ptr, _alloc): (*const $ty, Global) = Arc::into_raw_with_allocator(arc);
                unsafe {
                    Arc::<$ty, Global>::increment_strong_count_in(ptr, Global);
                    kani::cover(true, "Arc::increment_strong_count_in contract call is reachable");
                    let _: Arc<$ty, Global> = Arc::<$ty, Global>::from_raw_in(ptr, Global);
                    Arc::<$ty, Global>::decrement_strong_count_in(ptr, Global);
                }
            }
        };
    }

    macro_rules! gen_increment_strong_count_in_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(Arc::<[$elem], Global>::increment_strong_count_in)]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem], Global> = Arc::from(vec);
                let (ptr, _alloc): (*const [$elem], Global) = Arc::into_raw_with_allocator(arc);
                unsafe {
                    Arc::<[$elem], Global>::increment_strong_count_in(ptr, Global);
                    kani::cover(
                        true,
                        "Arc<[T]>::increment_strong_count_in contract call is reachable",
                    );
                    let _: Arc<[$elem], Global> = Arc::<[$elem], Global>::from_raw_in(ptr, Global);
                    Arc::<[$elem], Global>::decrement_strong_count_in(ptr, Global);
                }
            }
        };
    }

    gen_increment_strong_count_in_sized_harness!(harness_arc_increment_strong_count_in_i32, i32);
    gen_increment_strong_count_in_sized_harness!(harness_arc_increment_strong_count_in_bool, bool);
    gen_increment_strong_count_in_sized_harness!(harness_arc_increment_strong_count_in_unit, ());
    gen_increment_strong_count_in_sized_harness!(
        harness_arc_increment_strong_count_in_array,
        [u8; 4]
    );

    gen_increment_strong_count_in_unsized_harness!(
        harness_arc_increment_strong_count_in_vec_u8,
        u8
    );
    gen_increment_strong_count_in_unsized_harness!(
        harness_arc_increment_strong_count_in_vec_u32,
        u32
    );

    // Harness for Arc::decrement_strong_count_in.
    macro_rules! gen_decrement_strong_count_in_sized_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(Arc::<$ty, Global>::decrement_strong_count_in)]
            pub fn $name() {
                let value: $ty = kani::any();
                let arc: Arc<$ty, Global> = Arc::new_in(value, Global);
                let arc2: Arc<$ty, Global> = arc.clone();
                let (ptr, alloc): (*const $ty, Global) = Arc::into_raw_with_allocator(arc2);
                unsafe {
                    Arc::<$ty, Global>::decrement_strong_count_in(ptr, alloc);
                    kani::cover(true, "Arc::decrement_strong_count_in contract call is reachable");
                }
            }
        };
    }

    macro_rules! gen_decrement_strong_count_in_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(Arc::<[$elem], Global>::decrement_strong_count_in)]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem], Global> = Arc::from(vec);
                let arc2: Arc<[$elem], Global> = arc.clone();
                let (ptr, alloc): (*const [$elem], Global) = Arc::into_raw_with_allocator(arc2);
                unsafe {
                    Arc::<[$elem], Global>::decrement_strong_count_in(ptr, alloc);
                    kani::cover(
                        true,
                        "Arc<[T]>::decrement_strong_count_in contract call is reachable",
                    );
                }
            }
        };
    }

    gen_decrement_strong_count_in_sized_harness!(harness_arc_decrement_strong_count_in_i32, i32);
    gen_decrement_strong_count_in_sized_harness!(harness_arc_decrement_strong_count_in_bool, bool);
    gen_decrement_strong_count_in_sized_harness!(harness_arc_decrement_strong_count_in_unit, ());
    gen_decrement_strong_count_in_sized_harness!(
        harness_arc_decrement_strong_count_in_array,
        [u8; 4]
    );

    gen_decrement_strong_count_in_unsized_harness!(
        harness_arc_decrement_strong_count_in_vec_u8,
        u8
    );
    gen_decrement_strong_count_in_unsized_harness!(
        harness_arc_decrement_strong_count_in_vec_u32,
        u32
    );

    // Harness for Arc::get_mut_unchecked.
    macro_rules! gen_get_mut_unchecked_sized_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(Arc::<$ty>::get_mut_unchecked)]
            pub fn $name() {
                let value: $ty = kani::any();
                let replacement: $ty = kani::any();
                let mut arc: Arc<$ty> = Arc::new(value);
                unsafe {
                    *Arc::get_mut_unchecked(&mut arc) = replacement;
                }
                kani::cover(true, "Arc::get_mut_unchecked contract call is reachable");
            }
        };
    }

    macro_rules! gen_get_mut_unchecked_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(Arc::<[$elem]>::get_mut_unchecked)]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let mut arc: Arc<[$elem]> = Arc::from(vec);
                unsafe {
                    let data: &mut [$elem] = Arc::get_mut_unchecked(&mut arc);
                    if !data.is_empty() {
                        data[0] = kani::any::<$elem>();
                    }
                }
                kani::cover(true, "Arc<[T]>::get_mut_unchecked contract call is reachable");
            }
        };
    }

    gen_get_mut_unchecked_sized_harness!(harness_arc_get_mut_unchecked_i32, i32);
    gen_get_mut_unchecked_sized_harness!(harness_arc_get_mut_unchecked_bool, bool);
    gen_get_mut_unchecked_sized_harness!(harness_arc_get_mut_unchecked_unit, ());
    gen_get_mut_unchecked_sized_harness!(harness_arc_get_mut_unchecked_array, [u8; 4]);

    gen_get_mut_unchecked_unsized_harness!(harness_arc_get_mut_unchecked_vec_u8, u8);
    gen_get_mut_unchecked_unsized_harness!(harness_arc_get_mut_unchecked_vec_u32, u32);

    // Harness for Arc::downcast_unchecked.
    macro_rules! gen_downcast_unchecked_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(Arc::<dyn Any + Send + Sync, Global>::downcast_unchecked::<$ty>)]
            pub fn $name() {
                let value: $ty = kani::any();
                let arc_dyn: Arc<dyn Any + Send + Sync, Global> = Arc::new_in(value, Global);
                let _downcasted: Arc<$ty, Global> = unsafe { arc_dyn.downcast_unchecked::<$ty>() };
                kani::cover(true, "Arc::downcast_unchecked contract call is reachable");
            }
        };
    }

    macro_rules! gen_downcast_unchecked_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(Arc::<dyn Any + Send + Sync, Global>::downcast_unchecked::<Vec<$elem>>)]
            pub fn $name() {
                let v = verifier_nondet_vec::<$elem>();
                let arc_dyn: Arc<dyn Any + Send + Sync, Global> = Arc::new_in(v, Global);
                let _downcasted: Arc<Vec<$elem>, Global> =
                    unsafe { arc_dyn.downcast_unchecked::<Vec<$elem>>() };
                kani::cover(true, "Arc<Vec<T>>::downcast_unchecked contract call is reachable");
            }
        };
    }

    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_i8, i8);
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_i16, i16);
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_i32, i32);
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_i64, i64);
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_i128, i128);
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_u8, u8);
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_u16, u16);
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_u32, u32);
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_u64, u64);
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_u128, u128);
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_bool, bool);
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_unit, ());
    gen_downcast_unchecked_harness!(harness_arc_downcast_unchecked_array, [u8; 4]);

    gen_downcast_unchecked_unsized_harness!(harness_arc_downcast_unchecked_vec_u8, u8);
    gen_downcast_unchecked_unsized_harness!(harness_arc_downcast_unchecked_vec_u16, u16);
    gen_downcast_unchecked_unsized_harness!(harness_arc_downcast_unchecked_vec_u32, u32);
    gen_downcast_unchecked_unsized_harness!(harness_arc_downcast_unchecked_vec_u64, u64);
    gen_downcast_unchecked_unsized_harness!(harness_arc_downcast_unchecked_vec_u128, u128);

    // Harness for Weak::from_raw.
    macro_rules! gen_weak_from_raw_sized_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(Weak::<$ty>::from_raw)]
            pub fn $name() {
                let value: $ty = kani::any();
                let mut weak: Option<Weak<$ty>> = None;
                let strong: Arc<$ty> = Arc::new_cyclic(|initial_weak| {
                    weak = Some(initial_weak.clone());
                    value
                });
                let weak = weak.unwrap();
                let ptr: *const $ty = weak.into_raw();
                let _recovered: Weak<$ty> = unsafe { Weak::from_raw(ptr) };
                kani::cover(true, "Weak::from_raw contract call is reachable");
            }
        };
    }

    macro_rules! gen_weak_from_raw_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(Weak::<[$elem]>::from_raw)]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let strong: Arc<[$elem]> = Arc::from(vec);
                // A fresh Arc owns the single implicit weak count. Reserve one
                // additional count for the explicit Weak constructed below.
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                let weak: Weak<[$elem]> = Weak { ptr: strong.ptr, alloc: Global };
                let ptr: *const [$elem] = weak.into_raw();
                let _recovered: Weak<[$elem]> = unsafe { Weak::from_raw(ptr) };
                kani::cover(true, "Weak<[T]>::from_raw contract call is reachable");
            }
        };
    }

    gen_weak_from_raw_sized_harness!(harness_arc_weak_from_raw_i32, i32);
    gen_weak_from_raw_sized_harness!(harness_arc_weak_from_raw_bool, bool);
    gen_weak_from_raw_sized_harness!(harness_arc_weak_from_raw_unit, ());
    gen_weak_from_raw_sized_harness!(harness_arc_weak_from_raw_array, [u8; 4]);

    gen_weak_from_raw_unsized_harness!(harness_arc_weak_from_raw_vec_u8, u8);
    gen_weak_from_raw_unsized_harness!(harness_arc_weak_from_raw_vec_u32, u32);

    #[kani::proof_for_contract(Weak::<u8>::from_raw)]
    pub fn harness_arc_weak_from_raw_sentinel() {
        let weak: Weak<u8> = Weak::new();
        let ptr: *const u8 = weak.into_raw();
        assert!(is_dangling(ptr));

        let recovered: Weak<u8> = unsafe { Weak::from_raw(ptr) };

        // `from_raw` must preserve the sentinel representation.
        assert!(is_dangling(recovered.ptr.as_ptr()));
        assert!(recovered.inner().is_none());

        kani::cover(true, "Weak::from_raw accepts the sentinel produced by Weak::new");
    }

    // Harness for Weak::from_raw_in.
    macro_rules! gen_weak_from_raw_in_sized_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof_for_contract(Weak::<$ty, Global>::from_raw_in)]
            pub fn $name() {
                let value: $ty = kani::any();
                let mut weak: Option<Weak<$ty, Global>> = None;
                let strong: Arc<$ty, Global> = Arc::new_cyclic_in(
                    |initial_weak| {
                        weak = Some(initial_weak.clone());
                        value
                    },
                    Global,
                );
                let weak = weak.unwrap();
                let (ptr, alloc): (*const $ty, Global) = weak.into_raw_with_allocator();
                let _recovered: Weak<$ty, Global> = unsafe { Weak::from_raw_in(ptr, alloc) };
                kani::cover(true, "Weak::from_raw_in contract call is reachable");
            }
        };
    }

    macro_rules! gen_weak_from_raw_in_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof_for_contract(Weak::<[$elem], Global>::from_raw_in)]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let strong: Arc<[$elem], Global> = Arc::from(vec);
                // A fresh Arc owns the single implicit weak count. Reserve one
                // additional count for the explicit Weak constructed below.
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                let weak: Weak<[$elem], Global> = Weak { ptr: strong.ptr, alloc: Global };
                let (ptr, alloc): (*const [$elem], Global) = weak.into_raw_with_allocator();
                let _recovered: Weak<[$elem], Global> = unsafe { Weak::from_raw_in(ptr, alloc) };
                kani::cover(true, "Weak<[T]>::from_raw_in contract call is reachable");
            }
        };
    }

    gen_weak_from_raw_in_sized_harness!(harness_arc_weak_from_raw_in_i32, i32);
    gen_weak_from_raw_in_sized_harness!(harness_arc_weak_from_raw_in_bool, bool);
    gen_weak_from_raw_in_sized_harness!(harness_arc_weak_from_raw_in_unit, ());
    gen_weak_from_raw_in_sized_harness!(harness_arc_weak_from_raw_in_array, [u8; 4]);

    gen_weak_from_raw_in_unsized_harness!(harness_arc_weak_from_raw_in_vec_u8, u8);
    gen_weak_from_raw_in_unsized_harness!(harness_arc_weak_from_raw_in_vec_u32, u32);

    #[kani::proof_for_contract(Weak::<u8, Global>::from_raw_in)]
    pub fn harness_arc_weak_from_raw_in_sentinel() {
        let weak: Weak<u8, Global> = Weak::new_in(Global);
        let (ptr, alloc): (*const u8, Global) = weak.into_raw_with_allocator();
        assert!(is_dangling(ptr));

        let recovered: Weak<u8, Global> = unsafe { Weak::from_raw_in(ptr, alloc) };

        // `from_raw_in` must preserve the sentinel representation.
        assert!(is_dangling(recovered.ptr.as_ptr()));
        assert!(recovered.inner().is_none());

        kani::cover(true, "Weak::from_raw_in accepts the sentinel produced by Weak::new_in");
    }

    // === SAFE FUNCTIONS ===

    // Harness for Arc::into_inner_with_allocator.
    macro_rules! gen_into_inner_with_allocator_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let arc: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                let (ptr, alloc) = Arc::<$ty, Global>::into_inner_with_allocator(arc);
                let _recovered: Arc<$ty, Global> =
                    unsafe { Arc::<$ty, Global>::from_inner_in(ptr, alloc) };
            }
        };
    }

    macro_rules! gen_into_inner_with_allocator_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem], Global> = Arc::from(vec);
                let (ptr, alloc) = Arc::<[$elem], Global>::into_inner_with_allocator(arc);
                let _recovered: Arc<[$elem], Global> =
                    unsafe { Arc::<[$elem], Global>::from_inner_in(ptr, alloc) };
            }
        };
    }

    gen_into_inner_with_allocator_harness!(harness_arc_into_inner_with_allocator_i32, i32);
    gen_into_inner_with_allocator_harness!(harness_arc_into_inner_with_allocator_unit, ());
    gen_into_inner_with_allocator_harness!(harness_arc_into_inner_with_allocator_array, [u8; 4]);
    gen_into_inner_with_allocator_harness!(harness_arc_into_inner_with_allocator_bool, bool);

    gen_into_inner_with_allocator_unsized_harness!(
        harness_arc_into_inner_with_allocator_vec_u8,
        u8
    );
    gen_into_inner_with_allocator_unsized_harness!(
        harness_arc_into_inner_with_allocator_vec_u32,
        u32
    );

    // Harness for Arc::new.
    macro_rules! gen_arc_new_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let value: $ty = kani::any();
                let _arc: Arc<$ty> = Arc::new(value);
            }
        };
    }

    gen_arc_new_harness!(harness_arc_new_i32, i32);
    gen_arc_new_harness!(harness_arc_new_unit, ());
    gen_arc_new_harness!(harness_arc_new_array, [u8; 4]);
    gen_arc_new_harness!(harness_arc_new_bool, bool);

    // Harness for Arc::new_uninit.
    macro_rules! gen_arc_new_uninit_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _arc: Arc<mem::MaybeUninit<$ty>> = Arc::<$ty>::new_uninit();
            }
        };
    }

    gen_arc_new_uninit_harness!(harness_arc_new_uninit_i32, i32);
    gen_arc_new_uninit_harness!(harness_arc_new_uninit_unit, ());
    gen_arc_new_uninit_harness!(harness_arc_new_uninit_array, [u8; 4]);
    gen_arc_new_uninit_harness!(harness_arc_new_uninit_bool, bool);

    // Harness for Arc::new_zeroed.
    macro_rules! gen_arc_new_zeroed_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _arc: Arc<mem::MaybeUninit<$ty>> = Arc::<$ty>::new_zeroed();
            }
        };
    }

    gen_arc_new_zeroed_harness!(harness_arc_new_zeroed_i32, i32);
    gen_arc_new_zeroed_harness!(harness_arc_new_zeroed_unit, ());
    gen_arc_new_zeroed_harness!(harness_arc_new_zeroed_array, [u8; 4]);
    gen_arc_new_zeroed_harness!(harness_arc_new_zeroed_bool, bool);

    struct NotUnpinSentinel(u8, PhantomPinned);

    // Harness for Arc::pin.
    macro_rules! gen_arc_pin_harness {
        ($name:ident, NotUnpinSentinel) => {
            #[kani::proof]
            pub fn $name() {
                let value = NotUnpinSentinel(kani::any(), PhantomPinned);
                let _pinned = Arc::pin(value);
            }
        };
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let value: $ty = kani::any();
                let _pinned = Arc::pin(value);
            }
        };
    }

    gen_arc_pin_harness!(harness_arc_pin_i32, i32);
    gen_arc_pin_harness!(harness_arc_pin_unit, ());
    gen_arc_pin_harness!(harness_arc_pin_bool, bool);
    gen_arc_pin_harness!(harness_arc_pin_array, [u8; 4]);
    gen_arc_pin_harness!(harness_arc_pin_not_unpin_sentinel, NotUnpinSentinel);

    // Harness for Arc::try_pin.
    macro_rules! gen_arc_try_pin_harness {
        ($name:ident, NotUnpinSentinel) => {
            #[kani::proof]
            pub fn $name() {
                let value = NotUnpinSentinel(kani::any(), PhantomPinned);
                let _result = Arc::try_pin(value);
            }
        };
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let value: $ty = kani::any();
                let _result = Arc::try_pin(value);
            }
        };
    }

    gen_arc_try_pin_harness!(harness_arc_try_pin_i32, i32);
    gen_arc_try_pin_harness!(harness_arc_try_pin_unit, ());
    gen_arc_try_pin_harness!(harness_arc_try_pin_bool, bool);
    gen_arc_try_pin_harness!(harness_arc_try_pin_array, [u8; 4]);
    gen_arc_try_pin_harness!(harness_arc_try_pin_not_unpin_sentinel, NotUnpinSentinel);

    // Harness for Arc::try_new.
    macro_rules! gen_arc_try_new_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _result = Arc::<$ty>::try_new(kani::any::<$ty>());
            }
        };
    }

    macro_rules! gen_arc_try_new_vec_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec::<$elem>();
                let _result = Arc::<Vec<$elem>>::try_new(vec);
            }
        };
    }

    gen_arc_try_new_harness!(harness_arc_try_new_i32, i32);
    gen_arc_try_new_harness!(harness_arc_try_new_unit, ());
    gen_arc_try_new_harness!(harness_arc_try_new_bool, bool);
    gen_arc_try_new_harness!(harness_arc_try_new_array, [u8; 4]);

    gen_arc_try_new_vec_harness!(harness_arc_try_new_vec_u8, u8);
    gen_arc_try_new_vec_harness!(harness_arc_try_new_vec_u32, u32);

    // Harness for Arc::try_new_uninit.
    macro_rules! gen_arc_try_new_uninit_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _result = Arc::<$ty>::try_new_uninit();
            }
        };
    }

    gen_arc_try_new_uninit_harness!(harness_arc_try_new_uninit_i32, i32);
    gen_arc_try_new_uninit_harness!(harness_arc_try_new_uninit_unit, ());
    gen_arc_try_new_uninit_harness!(harness_arc_try_new_uninit_array, [u8; 4]);
    gen_arc_try_new_uninit_harness!(harness_arc_try_new_uninit_bool, bool);

    // Harness for Arc::try_new_zeroed.
    macro_rules! gen_arc_try_new_zeroed_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _result = Arc::<$ty>::try_new_zeroed();
            }
        };
    }

    gen_arc_try_new_zeroed_harness!(harness_arc_try_new_zeroed_i32, i32);
    gen_arc_try_new_zeroed_harness!(harness_arc_try_new_zeroed_unit, ());
    gen_arc_try_new_zeroed_harness!(harness_arc_try_new_zeroed_array, [u8; 4]);
    gen_arc_try_new_zeroed_harness!(harness_arc_try_new_zeroed_bool, bool);

    // Harness for Arc::new_in.
    macro_rules! gen_arc_new_in_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let value: $ty = kani::any();
                let _result: Arc<$ty, Global> = Arc::<$ty, Global>::new_in(value, Global);
            }
        };
    }

    macro_rules! gen_arc_new_in_vec_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec::<$elem>();
                let _result: Arc<Vec<$elem>, Global> =
                    Arc::<Vec<$elem>, Global>::new_in(vec, Global);
            }
        };
    }

    gen_arc_new_in_harness!(harness_arc_new_in_i32, i32);
    gen_arc_new_in_harness!(harness_arc_new_in_unit, ());
    gen_arc_new_in_harness!(harness_arc_new_in_array, [u8; 4]);
    gen_arc_new_in_harness!(harness_arc_new_in_bool, bool);

    gen_arc_new_in_vec_harness!(harness_arc_new_in_vec_u8, u8);
    gen_arc_new_in_vec_harness!(harness_arc_new_in_vec_u32, u32);

    // Harness for Arc::new_uninit_in.
    macro_rules! gen_arc_new_uninit_in_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _arc: Arc<mem::MaybeUninit<$ty>, Global> =
                    Arc::<$ty, Global>::new_uninit_in(Global);
            }
        };
    }

    gen_arc_new_uninit_in_harness!(harness_arc_new_uninit_in_i32, i32);
    gen_arc_new_uninit_in_harness!(harness_arc_new_uninit_in_unit, ());
    gen_arc_new_uninit_in_harness!(harness_arc_new_uninit_in_array, [u8; 4]);
    gen_arc_new_uninit_in_harness!(harness_arc_new_uninit_in_bool, bool);

    // Harness for Arc::new_zeroed_in.
    macro_rules! gen_arc_new_zeroed_in_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _arc: Arc<mem::MaybeUninit<$ty>, Global> =
                    Arc::<$ty, Global>::new_zeroed_in(Global);
            }
        };
    }

    gen_arc_new_zeroed_in_harness!(harness_arc_new_zeroed_in_i32, i32);
    gen_arc_new_zeroed_in_harness!(harness_arc_new_zeroed_in_unit, ());
    gen_arc_new_zeroed_in_harness!(harness_arc_new_zeroed_in_array, [u8; 4]);
    gen_arc_new_zeroed_in_harness!(harness_arc_new_zeroed_in_bool, bool);
    struct HoldsWeak<T> {
        _weak: Weak<HoldsWeak<T>, Global>,
        _value: T,
    }

    // Harness for Arc::new_cyclic_in.
    macro_rules! gen_arc_new_cyclic_in_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let arc: Arc<$ty, Global> = Arc::<$ty, Global>::new_cyclic_in(
                    |weak: &Weak<$ty, Global>| {
                        assert!(!is_dangling(weak.ptr.as_ptr()));
                        assert!(weak.inner().is_some());
                        assert_eq!(weak.inner().unwrap().strong.load(Relaxed), 0);
                        kani::any::<$ty>()
                    },
                    Global,
                );
                assert_eq!(Arc::strong_count(&arc), 1);
            }
        };
    }

    gen_arc_new_cyclic_in_harness!(harness_arc_new_cyclic_in_i32, i32);
    gen_arc_new_cyclic_in_harness!(harness_arc_new_cyclic_in_unit, ());
    gen_arc_new_cyclic_in_harness!(harness_arc_new_cyclic_in_array, [u8; 4]);
    gen_arc_new_cyclic_in_harness!(harness_arc_new_cyclic_in_bool, bool);

    // `new_cyclic_in` documents that safe code inside `data_fn` can clone the
    // non-upgradeable `Weak` and store or drop those clones. This harness covers
    // the self-referential case where the returned value keeps a cloned `Weak`,
    // exercising the weak-count path in addition to the plain value path above.
    #[kani::proof]
    pub fn harness_arc_new_cyclic_in_holds_weak() {
        let _arc: Arc<HoldsWeak<u8>, Global> = Arc::<HoldsWeak<u8>, Global>::new_cyclic_in(
            |weak: &Weak<HoldsWeak<u8>, Global>| HoldsWeak {
                _weak: weak.clone(),
                _value: kani::any::<u8>(),
            },
            Global,
        );
    }

    // Harness for Arc::pin_in.
    macro_rules! gen_arc_pin_in_harness {
        ($name:ident, NotUnpinSentinel) => {
            #[kani::proof]
            pub fn $name() {
                let value = NotUnpinSentinel(kani::any(), PhantomPinned);
                let _pinned = Arc::<NotUnpinSentinel, Global>::pin_in(value, Global);
            }
        };
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _pinned = Arc::<$ty, Global>::pin_in(kani::any::<$ty>(), Global);
            }
        };
    }

    gen_arc_pin_in_harness!(harness_arc_pin_in_i32, i32);
    gen_arc_pin_in_harness!(harness_arc_pin_in_unit, ());
    gen_arc_pin_in_harness!(harness_arc_pin_in_array, [u8; 4]);
    gen_arc_pin_in_harness!(harness_arc_pin_in_bool, bool);
    gen_arc_pin_in_harness!(harness_arc_pin_in_not_unpin_sentinel, NotUnpinSentinel);

    // Harness for Arc::try_pin_in.
    macro_rules! gen_arc_try_pin_in_harness {
        ($name:ident, NotUnpinSentinel) => {
            #[kani::proof]
            pub fn $name() {
                let value = NotUnpinSentinel(kani::any(), PhantomPinned);
                let _result = Arc::<NotUnpinSentinel, Global>::try_pin_in(value, Global);
            }
        };
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _result = Arc::<$ty, Global>::try_pin_in(kani::any::<$ty>(), Global);
            }
        };
    }

    gen_arc_try_pin_in_harness!(harness_arc_try_pin_in_i32, i32);
    gen_arc_try_pin_in_harness!(harness_arc_try_pin_in_unit, ());
    gen_arc_try_pin_in_harness!(harness_arc_try_pin_in_array, [u8; 4]);
    gen_arc_try_pin_in_harness!(harness_arc_try_pin_in_bool, bool);
    gen_arc_try_pin_in_harness!(harness_arc_try_pin_in_not_unpin_sentinel, NotUnpinSentinel);

    // Harness for Arc::try_new_in.
    macro_rules! gen_arc_try_new_in_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _result = Arc::<$ty, Global>::try_new_in(kani::any::<$ty>(), Global);
            }
        };
    }

    macro_rules! gen_arc_try_new_in_vec_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec::<$elem>();
                let _result = Arc::<Vec<$elem>, Global>::try_new_in(vec, Global);
            }
        };
    }

    gen_arc_try_new_in_harness!(harness_arc_try_new_in_i32, i32);
    gen_arc_try_new_in_harness!(harness_arc_try_new_in_unit, ());
    gen_arc_try_new_in_harness!(harness_arc_try_new_in_array, [u8; 4]);
    gen_arc_try_new_in_harness!(harness_arc_try_new_in_bool, bool);

    gen_arc_try_new_in_vec_harness!(harness_arc_try_new_in_vec_u8, u8);
    gen_arc_try_new_in_vec_harness!(harness_arc_try_new_in_vec_u32, u32);

    // Harness for Arc::try_new_uninit_in.
    macro_rules! gen_arc_try_new_uninit_in_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _result = Arc::<$ty, Global>::try_new_uninit_in(Global);
            }
        };
    }

    gen_arc_try_new_uninit_in_harness!(harness_arc_try_new_uninit_in_i32, i32);
    gen_arc_try_new_uninit_in_harness!(harness_arc_try_new_uninit_in_unit, ());
    gen_arc_try_new_uninit_in_harness!(harness_arc_try_new_uninit_in_array, [u8; 4]);
    gen_arc_try_new_uninit_in_harness!(harness_arc_try_new_uninit_in_bool, bool);

    // Harness for Arc::try_new_zeroed_in.
    macro_rules! gen_arc_try_new_zeroed_in_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _result = Arc::<$ty, Global>::try_new_zeroed_in(Global);
            }
        };
    }

    gen_arc_try_new_zeroed_in_harness!(harness_arc_try_new_zeroed_in_i32, i32);
    gen_arc_try_new_zeroed_in_harness!(harness_arc_try_new_zeroed_in_unit, ());
    gen_arc_try_new_zeroed_in_harness!(harness_arc_try_new_zeroed_in_array, [u8; 4]);
    gen_arc_try_new_zeroed_in_harness!(harness_arc_try_new_zeroed_in_bool, bool);

    // `Arc::try_unwrap` first runs
    // `this.inner().strong.compare_exchange(1, 0, Relaxed, Relaxed)`.
    // That atomic operation determines the branch:
    // - In `$unique`, `Arc::new_in` creates exactly one strong handle. The
    //   strong count is 1, so the compare-exchange changes it to 0 and the
    //   function continues to the success path: it performs the acquire fence,
    //   reads `T` out of `ArcInner::data`, creates a temporary `Weak` to clean
    //   up the implicit strong-weak reference, and returns `Ok(T)`.
    // - In `$shared`, `Arc::clone(&arc)` creates a second strong handle before
    //   `try_unwrap(arc)` is called. The strong count is therefore greater than
    //   1, so `compare_exchange(1, 0, ...)` fails and the function immediately
    //   returns `Err(arc)` without reading or moving the stored value.
    // - In `$weak_present`, `Arc::new_cyclic_in` creates one explicit weak
    //   handle without adding a strong owner. The strong count remains 1, so
    //   the compare-exchange still succeeds and the function takes the same
    //   `Ok(T)` path as `$unique`, while the explicit weak keeps the allocation
    //   alive after the strong value is unwrapped.

    // Harness for Arc::try_unwrap.
    macro_rules! gen_arc_try_unwrap_harness {
        ($unique:ident, $shared:ident, $weak_present:ident, $ty:ty) => {
            gen_arc_try_unwrap_harness!($unique, $shared, $weak_present, $ty, kani::any::<$ty>());
        };
        ($unique:ident, $shared:ident, $weak_present:ident, $ty:ty, $expr:expr) => {
            #[kani::proof]
            pub fn $unique() {
                let arc: Arc<$ty, Global> = Arc::new_in($expr, Global);
                let _result = Arc::<$ty, Global>::try_unwrap(arc);
            }

            #[kani::proof]
            pub fn $shared() {
                let arc: Arc<$ty, Global> = Arc::new_in($expr, Global);
                let shared = Arc::clone(&arc);
                let _result = Arc::<$ty, Global>::try_unwrap(arc);
                // The remaining strong owner requires `try_unwrap` to return `Err`.
                assert!(_result.is_err());
                core::mem::forget(shared);
            }

            #[kani::proof]
            pub fn $weak_present() {
                let mut weak = None;
                let arc: Arc<$ty, Global> = Arc::new_cyclic_in(
                    |initial_weak| {
                        weak = Some(initial_weak.clone());
                        $expr
                    },
                    Global,
                );
                let _weak = weak.unwrap();
                let _result = Arc::<$ty, Global>::try_unwrap(arc);
            }
        };
    }

    macro_rules! gen_arc_try_unwrap_vec_harness {
        ($unique:ident, $shared:ident, $weak_present:ident, $elem:ty) => {
            gen_arc_try_unwrap_harness!(
                $unique,
                $shared,
                $weak_present,
                Vec<$elem>,
                verifier_nondet_vec::<$elem>()
            );
        };
    }

    gen_arc_try_unwrap_harness!(
        harness_arc_try_unwrap_i32_unique,
        harness_arc_try_unwrap_i32_shared,
        harness_arc_try_unwrap_i32_weak_present,
        i32
    );
    gen_arc_try_unwrap_harness!(
        harness_arc_try_unwrap_unit_unique,
        harness_arc_try_unwrap_unit_shared,
        harness_arc_try_unwrap_unit_weak_present,
        ()
    );
    gen_arc_try_unwrap_harness!(
        harness_arc_try_unwrap_array_unique,
        harness_arc_try_unwrap_array_shared,
        harness_arc_try_unwrap_array_weak_present,
        [u8; 4]
    );
    gen_arc_try_unwrap_harness!(
        harness_arc_try_unwrap_bool_unique,
        harness_arc_try_unwrap_bool_shared,
        harness_arc_try_unwrap_bool_weak_present,
        bool
    );

    gen_arc_try_unwrap_vec_harness!(
        harness_arc_try_unwrap_vec_u8_unique,
        harness_arc_try_unwrap_vec_u8_shared,
        harness_arc_try_unwrap_vec_u8_weak_present,
        u8
    );
    gen_arc_try_unwrap_vec_harness!(
        harness_arc_try_unwrap_vec_u32_unique,
        harness_arc_try_unwrap_vec_u32_shared,
        harness_arc_try_unwrap_vec_u32_weak_present,
        u32
    );

    // `Arc::into_inner` first wraps `this` in `ManuallyDrop`, then runs
    // `this.inner().strong.fetch_sub(1, Release)`.
    //
    // The returned old strong count determines the branch:
    // - In the unique harness, `Arc::new_in` creates exactly one strong handle.
    //   `fetch_sub` therefore returns 1, so the function enters the success
    //   path: it runs the acquire fence, reads `T` out through
    //   `get_mut_unchecked`, drops the implicit weak reference with
    //   `drop(Weak { .. })`, and returns `Some(T)`.
    // - In the shared harness, `Arc::clone(&arc)` creates a second strong
    //   handle before `into_inner(arc)`. `fetch_sub` observes a value greater
    //   than 1, so the function returns `None` immediately without reading or
    //   moving `T`. The remaining clone is forgotten so this harness stays
    //   focused on the `into_inner` shared branch instead of also proving the
    //   final `Arc::drop` destruction path.
    // - In the weak-present harness, `Arc::new_cyclic_in` creates an explicit
    //   weak handle without adding a strong owner. The strong count remains 1,
    //   so `fetch_sub` returns 1 and the function still returns `Some(T)` while
    //   an outstanding `Weak` exists during the successful unwrap.

    // Harness for Arc::into_inner.
    macro_rules! gen_arc_into_inner_harness {
        ($unique:ident, $shared:ident, $weak_present:ident, $ty:ty) => {
            gen_arc_into_inner_harness!($unique, $shared, $weak_present, $ty, kani::any::<$ty>());
        };
        ($unique:ident, $shared:ident, $weak_present:ident, $ty:ty, $expr:expr) => {
            #[kani::proof]
            pub fn $unique() {
                let arc: Arc<$ty, Global> = Arc::new_in($expr, Global);
                let _result = Arc::<$ty, Global>::into_inner(arc);
            }

            #[kani::proof]
            pub fn $shared() {
                let arc: Arc<$ty, Global> = Arc::new_in($expr, Global);
                let shared = Arc::clone(&arc);
                let _result = Arc::<$ty, Global>::into_inner(arc);
                core::mem::forget(shared);
            }

            #[kani::proof]
            pub fn $weak_present() {
                let mut weak = None;
                let arc: Arc<$ty, Global> = Arc::new_cyclic_in(
                    |initial_weak| {
                        weak = Some(initial_weak.clone());
                        $expr
                    },
                    Global,
                );
                let _weak = weak.unwrap();
                let _result = Arc::<$ty, Global>::into_inner(arc);
            }
        };
    }

    macro_rules! gen_arc_into_inner_vec_harness {
        ($unique:ident, $shared:ident, $weak_present:ident, $elem:ty) => {
            gen_arc_into_inner_harness!(
                $unique,
                $shared,
                $weak_present,
                Vec<$elem>,
                verifier_nondet_vec::<$elem>()
            );
        };
    }

    gen_arc_into_inner_harness!(
        harness_arc_into_inner_i32_unique,
        harness_arc_into_inner_i32_shared,
        harness_arc_into_inner_i32_weak_present,
        i32
    );
    gen_arc_into_inner_harness!(
        harness_arc_into_inner_unit_unique,
        harness_arc_into_inner_unit_shared,
        harness_arc_into_inner_unit_weak_present,
        ()
    );
    gen_arc_into_inner_harness!(
        harness_arc_into_inner_array_unique,
        harness_arc_into_inner_array_shared,
        harness_arc_into_inner_array_weak_present,
        [u8; 4]
    );
    gen_arc_into_inner_harness!(
        harness_arc_into_inner_bool_unique,
        harness_arc_into_inner_bool_shared,
        harness_arc_into_inner_bool_weak_present,
        bool
    );

    gen_arc_into_inner_vec_harness!(
        harness_arc_into_inner_vec_u8_unique,
        harness_arc_into_inner_vec_u8_shared,
        harness_arc_into_inner_vec_u8_weak_present,
        u8
    );
    gen_arc_into_inner_vec_harness!(
        harness_arc_into_inner_vec_u32_unique,
        harness_arc_into_inner_vec_u32_shared,
        harness_arc_into_inner_vec_u32_weak_present,
        u32
    );

    // Harness for Arc::new_uninit_slice.
    macro_rules! gen_arc_new_uninit_slice_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let len = kani::any_where(|l: &usize| arc_slice_layout_ok::<$ty>(*l));
                let _arc: Arc<[mem::MaybeUninit<$ty>]> = Arc::<[$ty]>::new_uninit_slice(len);
            }
        };
    }

    gen_arc_new_uninit_slice_harness!(harness_arc_new_uninit_slice_i32, i32);
    gen_arc_new_uninit_slice_harness!(harness_arc_new_uninit_slice_unit, ());
    gen_arc_new_uninit_slice_harness!(harness_arc_new_uninit_slice_bool, bool);
    gen_arc_new_uninit_slice_harness!(harness_arc_new_uninit_slice_array, [u8; 4]);

    // Harness for Arc::new_zeroed_slice.
    macro_rules! gen_arc_new_zeroed_slice_harness {
        ($name:ident, $elem_ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let len = kani::any_where(|l: &usize| arc_slice_layout_ok::<$elem_ty>(*l));
                let _arc: Arc<[mem::MaybeUninit<$elem_ty>]> =
                    Arc::<[$elem_ty]>::new_zeroed_slice(len);
            }
        };
    }

    gen_arc_new_zeroed_slice_harness!(harness_arc_new_zeroed_slice_i32, i32);
    gen_arc_new_zeroed_slice_harness!(harness_arc_new_zeroed_slice_unit, ());
    gen_arc_new_zeroed_slice_harness!(harness_arc_new_zeroed_slice_bool, bool);
    gen_arc_new_zeroed_slice_harness!(harness_arc_new_zeroed_slice_array, [u8; 4]);

    // `Arc<[T]>::into_array::<N>` branches only on `self.len() == N`.
    // The harness builds `self` from a nondeterministic `Vec<T>`, so the slice
    // length is symbolic. With `N` fixed to 4, Kani explores:
    // - `vec.len() == 4`: `into_array` calls `Arc::into_raw(self)`, casts the
    //   slice pointer to `*const [T; 4]`, rebuilds it with `Arc::from_raw`,
    //   and returns `Ok(Arc<[T; 4]>)`.
    // - `vec.len() != 4`: the length check fails, so `into_array` returns
    //   `Err(Arc<[T]>)` without reinterpreting the slice pointer as an array.

    // Harness for Arc::into_array.
    macro_rules! gen_arc_into_array_slice_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$ty>();
                let arc: Arc<[$ty]> = Arc::from(vec);
                const N: usize = 4;
                let _: Result<Arc<[$ty; N]>, Arc<[$ty]>> = arc.into_array::<N>();
            }
        };
    }

    gen_arc_into_array_slice_harness!(harness_arc_into_array_slice_i32, i32);
    gen_arc_into_array_slice_harness!(harness_arc_into_array_slice_unit, ());
    gen_arc_into_array_slice_harness!(harness_arc_into_array_slice_bool, bool);
    gen_arc_into_array_slice_harness!(harness_arc_into_array_slice_array, [u8; 4]);

    // Harness for Arc::new_uninit_slice_in.
    macro_rules! gen_arc_new_uninit_slice_in_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let len = kani::any_where(|l: &usize| arc_slice_layout_ok::<$ty>(*l));
                let _arc: Arc<[mem::MaybeUninit<$ty>], Global> =
                    Arc::<[$ty]>::new_uninit_slice_in(len, Global);
            }
        };
    }

    gen_arc_new_uninit_slice_in_harness!(harness_arc_new_uninit_slice_in_i32, i32);
    gen_arc_new_uninit_slice_in_harness!(harness_arc_new_uninit_slice_in_unit, ());
    gen_arc_new_uninit_slice_in_harness!(harness_arc_new_uninit_slice_in_bool, bool);
    gen_arc_new_uninit_slice_in_harness!(harness_arc_new_uninit_slice_in_array, [u8; 4]);

    // Harness for Arc::new_zeroed_slice_in.
    macro_rules! gen_arc_new_zeroed_slice_in_harness {
        ($name:ident, $elem_ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                type T = $elem_ty;
                let len = kani::any_where(|l: &usize| arc_slice_layout_ok::<T>(*l));
                let _arc: Arc<[mem::MaybeUninit<T>], Global> =
                    Arc::<[T]>::new_zeroed_slice_in(len, Global);
            }
        };
    }

    gen_arc_new_zeroed_slice_in_harness!(harness_arc_new_zeroed_slice_in_i32, i32);
    gen_arc_new_zeroed_slice_in_harness!(harness_arc_new_zeroed_slice_in_unit, ());
    gen_arc_new_zeroed_slice_in_harness!(harness_arc_new_zeroed_slice_in_bool, bool);
    gen_arc_new_zeroed_slice_in_harness!(harness_arc_new_zeroed_slice_in_array, [u8; 4]);

    // Harness for Arc::into_raw_with_allocator.
    macro_rules! gen_arc_into_raw_with_allocator_sized_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let arc: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                let (ptr, alloc): (*const $ty, Global) =
                    Arc::<$ty, Global>::into_raw_with_allocator(arc);
                let _recovered: Arc<$ty, Global> =
                    unsafe { Arc::<$ty, Global>::from_raw_in(ptr, alloc) };
            }
        };
    }

    macro_rules! gen_arc_into_raw_with_allocator_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem], Global> = Arc::from(vec);
                let (ptr, alloc): (*const [$elem], Global) =
                    Arc::<[$elem], Global>::into_raw_with_allocator(arc);
                let _recovered: Arc<[$elem], Global> =
                    unsafe { Arc::<[$elem], Global>::from_raw_in(ptr, alloc) };
            }
        };
    }

    gen_arc_into_raw_with_allocator_sized_harness!(harness_arc_into_raw_with_allocator_i32, i32);
    gen_arc_into_raw_with_allocator_sized_harness!(harness_arc_into_raw_with_allocator_unit, ());
    gen_arc_into_raw_with_allocator_sized_harness!(harness_arc_into_raw_with_allocator_bool, bool);
    gen_arc_into_raw_with_allocator_sized_harness!(
        harness_arc_into_raw_with_allocator_array,
        [u8; 4]
    );
    gen_arc_into_raw_with_allocator_unsized_harness!(
        harness_arc_into_raw_with_allocator_vec_u8,
        u8
    );
    gen_arc_into_raw_with_allocator_unsized_harness!(
        harness_arc_into_raw_with_allocator_vec_u32,
        u32
    );

    // Harness for Arc::as_ptr.
    macro_rules! gen_arc_as_ptr_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let arc: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                let arc_clone: Arc<$ty, Global> = Arc::clone(&arc);
                let _ptr = Arc::<$ty, Global>::as_ptr(&arc);
                let _clone_ptr = Arc::<$ty, Global>::as_ptr(&arc_clone);
            }
        };
    }

    macro_rules! gen_arc_as_ptr_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem], Global> = Arc::from(vec);
                let arc_clone: Arc<[$elem], Global> = Arc::clone(&arc);
                let _ptr = Arc::<[$elem], Global>::as_ptr(&arc);
                let _clone_ptr = Arc::<[$elem], Global>::as_ptr(&arc_clone);
            }
        };
    }

    gen_arc_as_ptr_harness!(harness_arc_as_ptr_i32, i32);
    gen_arc_as_ptr_harness!(harness_arc_as_ptr_unit, ());
    gen_arc_as_ptr_harness!(harness_arc_as_ptr_bool, bool);
    gen_arc_as_ptr_harness!(harness_arc_as_ptr_array, [u8; 4]);
    gen_arc_as_ptr_unsized_harness!(harness_arc_as_ptr_vec_u8, u8);
    gen_arc_as_ptr_unsized_harness!(harness_arc_as_ptr_vec_u32, u32);

    // Harness for Arc::inner.
    macro_rules! gen_arc_inner_sized_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let arc: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                let _ = arc.inner();
            }
        };
    }

    macro_rules! gen_arc_inner_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem], Global> = Arc::from(vec);
                let _ = arc.inner();
            }
        };
    }

    gen_arc_inner_sized_harness!(harness_arc_inner_i32, i32);
    gen_arc_inner_sized_harness!(harness_arc_inner_unit, ());
    gen_arc_inner_sized_harness!(harness_arc_inner_bool, bool);
    gen_arc_inner_sized_harness!(harness_arc_inner_array, [u8; 4]);
    gen_arc_inner_unsized_harness!(harness_arc_inner_vec_u8, u8);
    gen_arc_inner_unsized_harness!(harness_arc_inner_vec_u32, u32);

    // Harness for Arc::from_box_in.
    macro_rules! gen_arc_from_box_in_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let src: Box<$ty, Global> = Box::new_in(kani::any::<$ty>(), Global);
                let _ = Arc::<$ty, Global>::from_box_in(src);
            }
        };
    }

    macro_rules! gen_arc_from_box_in_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let src: Box<[$elem], Global> = Box::from(vec);
                let _ = Arc::<[$elem], Global>::from_box_in(src);
            }
        };
    }

    gen_arc_from_box_in_harness!(harness_arc_from_box_in_i32, i32);
    gen_arc_from_box_in_harness!(harness_arc_from_box_in_unit, ());
    gen_arc_from_box_in_harness!(harness_arc_from_box_in_bool, bool);
    gen_arc_from_box_in_harness!(harness_arc_from_box_in_array, [u8; 4]);
    gen_arc_from_box_in_unsized_harness!(harness_arc_from_box_in_vec_u8, u8);
    gen_arc_from_box_in_unsized_harness!(harness_arc_from_box_in_vec_u32, u32);

    // Harness for ArcFromSlice::from_slice.
    macro_rules! gen_arc_from_slice_copy_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$ty>();
                let _ = <Arc<[$ty], Global> as ArcFromSlice<$ty>>::from_slice(vec.as_slice());
            }
        };
    }

    gen_arc_from_slice_copy_harness!(harness_arc_from_slice_copy_i32, i32);
    gen_arc_from_slice_copy_harness!(harness_arc_from_slice_copy_unit, ());
    gen_arc_from_slice_copy_harness!(harness_arc_from_slice_copy_array, [u8; 4]);

    // A manual `Clone` implementation keeps this type out of the `TrivialClone`
    // specialization, forcing `ArcFromSlice` to use its default clone-per-element path.
    struct NonTrivialClone<T>(T);

    impl<T: Clone> Clone for NonTrivialClone<T> {
        fn clone(&self) -> Self {
            Self(self.0.clone())
        }
    }

    // `from_iter_exact` consumes a `Cloned<slice::Iter<_>>`, whose private iterator state
    // cannot currently be summarized by a sound, tractable Kani loop contract. Bound the
    // source and unwind the real loop instead.
    macro_rules! gen_arc_from_slice_clone_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            #[kani::unwind(6)]
            pub fn $name() {
                type Elem = NonTrivialClone<$ty>;
                let values: [$ty; 4] = kani::any();
                let source = [
                    NonTrivialClone(values[0]),
                    NonTrivialClone(values[1]),
                    NonTrivialClone(values[2]),
                    NonTrivialClone(values[3]),
                ];
                let source_len: usize = kani::any();
                kani::assume(source_len <= source.len());
                let source = &source[..source_len];

                let arc = <Arc<[Elem], Global> as ArcFromSlice<Elem>>::from_slice(source);
                let ptr = Arc::as_ptr(&arc);
                assert!(!ptr.is_null());
                assert!(arc.len() == source_len);
                assert!(Arc::strong_count(&arc) == 1);
                assert!(Arc::weak_count(&arc) == 0);
                kani::cover(
                    true,
                    "ArcFromSlice Clone returns a valid uniquely-owned allocation preserving length",
                );
            }
        };
    }

    gen_arc_from_slice_clone_harness!(harness_arc_from_slice_clone_i32, i32);
    gen_arc_from_slice_clone_harness!(harness_arc_from_slice_clone_unit, ());
    gen_arc_from_slice_clone_harness!(harness_arc_from_slice_clone_array, [u8; 4]);
    gen_arc_from_slice_clone_harness!(harness_arc_from_slice_clone_bool, bool);

    // Harness for Arc::clone.
    macro_rules! gen_arc_clone_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let arc: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                let _ = Arc::clone(&arc);
            }
        };
    }

    macro_rules! gen_arc_clone_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem], Global> = Arc::from(vec);
                let _ = Arc::clone(&arc);
            }
        };
    }

    gen_arc_clone_harness!(harness_arc_clone_i32, i32);
    gen_arc_clone_harness!(harness_arc_clone_unit, ());
    gen_arc_clone_harness!(harness_arc_clone_bool, bool);
    gen_arc_clone_harness!(harness_arc_clone_array, [u8; 4]);
    gen_arc_clone_unsized_harness!(harness_arc_clone_vec_u8, u8);
    gen_arc_clone_unsized_harness!(harness_arc_clone_vec_u32, u32);

    // `Arc::make_mut` has three behavior-defining states:
    //
    // 1) Unique strong and no user `Weak`:
    //    A fresh `Arc` starts with `strong == 1` and only the implicit weak
    //    reference, so `strong.compare_exchange(1, 0, Acquire, Relaxed)`
    //    succeeds and `weak.load(Relaxed) == 1`. `make_mut` restores
    //    `strong` to 1 and returns mutable access to the same allocation.
    //
    // 2) Another strong `Arc` is alive:
    //    `Arc::clone(&arc)` increments `strong` to 2. The compare-exchange
    //    from 1 to 0 fails, so `make_mut` allocates `UniqueArcUninit`, clones
    //    the value with `clone_to_uninit`, converts it into a new `Arc`, and
    //    replaces `arc` with that new allocation.
    //
    // 3) No other strong `Arc`, but a user `Weak` is alive:
    //    the harness constructs one explicit weak while `strong` remains 1.
    //    The compare-exchange succeeds, then `weak.load(Relaxed)` observes a
    //    value other than 1. `make_mut` byte-copies the value into a new
    //    allocation and writes the new `Arc` back, leaving the old allocation
    //    to be cleaned up through the remaining `Weak`.

    // Harness for Arc::make_mut.
    macro_rules! gen_arc_make_mut_harness {
        ($unique:ident, $shared:ident, $weak_present:ident, $ty:ty) => {
            gen_arc_make_mut_harness!($unique, $shared, $weak_present, $ty, kani::any::<$ty>());
        };
        ($unique:ident, $shared:ident, $weak_present:ident, $ty:ty, $expr:expr) => {
            #[kani::proof]
            pub fn $unique() {
                let mut arc: Arc<$ty, Global> = Arc::new_in($expr, Global);
                let _ = Arc::<$ty, Global>::make_mut(&mut arc);
            }

            #[kani::proof]
            pub fn $shared() {
                let mut arc: Arc<$ty, Global> = Arc::new_in($expr, Global);
                let shared: Arc<$ty, Global> = Arc::clone(&arc);
                let _ = Arc::<$ty, Global>::make_mut(&mut arc);
                // A shared value requires clone-on-write to use a new allocation.
                assert!(!Arc::ptr_eq(&arc, &shared));
                core::mem::forget(shared);
            }

            #[kani::proof]
            pub fn $weak_present() {
                let mut weak = None;
                let mut arc: Arc<$ty, Global> = Arc::new_cyclic_in(
                    |initial_weak| {
                        weak = Some(initial_weak.clone());
                        $expr
                    },
                    Global,
                );
                let _weak: Weak<$ty, Global> = weak.unwrap();
                let _ = Arc::<$ty, Global>::make_mut(&mut arc);
            }
        };
    }

    // Use a bound to keep verification tractable; elements remain symbolic.
    macro_rules! gen_arc_make_mut_unsized_harness {
        ($unique:ident, $shared:ident, $weak_present:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $unique() {
                let mut arc: Arc<[$elem], Global> = Arc::new_in(kani::any::<[$elem; 4]>(), Global);
                let old_ptr = Arc::as_ptr(&arc);
                let _ = Arc::make_mut(&mut arc);
                assert!(core::ptr::eq(old_ptr, Arc::as_ptr(&arc)));
            }

            #[kani::proof]
            pub fn $shared() {
                let mut arc: Arc<[$elem], Global> = Arc::new_in(kani::any::<[$elem; 4]>(), Global);
                let shared = Arc::clone(&arc);
                let _ = Arc::make_mut(&mut arc);
                assert!(!Arc::ptr_eq(&arc, &shared));
                core::mem::forget(shared);
            }

            #[kani::proof]
            pub fn $weak_present() {
                let mut arc: Arc<[$elem], Global> = Arc::new_in(kani::any::<[$elem; 4]>(), Global);
                let old_weak = arc.inner().weak.fetch_add(1, Relaxed);
                assert_eq!(old_weak, 1);
                let weak: Weak<[$elem], Global> = Weak { ptr: arc.ptr, alloc: Global };
                let old_ptr = Weak::as_ptr(&weak);

                let _ = Arc::make_mut(&mut arc);

                assert!(!core::ptr::eq(old_ptr, Arc::as_ptr(&arc)));
                assert_eq!(weak.inner().unwrap().strong.load(Relaxed), 0);
                core::mem::forget(weak);
            }
        };
    }

    gen_arc_make_mut_harness!(
        harness_arc_make_mut_i32_unique,
        harness_arc_make_mut_i32_shared,
        harness_arc_make_mut_i32_weak_present,
        i32
    );
    gen_arc_make_mut_harness!(
        harness_arc_make_mut_unit_unique,
        harness_arc_make_mut_unit_shared,
        harness_arc_make_mut_unit_weak_present,
        ()
    );
    gen_arc_make_mut_harness!(
        harness_arc_make_mut_bool_unique,
        harness_arc_make_mut_bool_shared,
        harness_arc_make_mut_bool_weak_present,
        bool
    );
    gen_arc_make_mut_harness!(
        harness_arc_make_mut_array_unique,
        harness_arc_make_mut_array_shared,
        harness_arc_make_mut_array_weak_present,
        [u8; 4]
    );

    gen_arc_make_mut_unsized_harness!(
        harness_arc_make_mut_vec_u8_unique,
        harness_arc_make_mut_vec_u8_shared,
        harness_arc_make_mut_vec_u8_weak_present,
        u8
    );
    gen_arc_make_mut_unsized_harness!(
        harness_arc_make_mut_vec_u32_unique,
        harness_arc_make_mut_vec_u32_shared,
        harness_arc_make_mut_vec_u32_weak_present,
        u32
    );

    // `Arc::get_mut` has one explicit `if/else`, but the branch condition is
    // `Arc::is_unique(this)`, which is determined by two atomic checks:
    //
    // 1) `is_unique` first tries `weak.compare_exchange(1, usize::MAX, Acquire, Relaxed)`.
    //    This succeeds only when there is no user-visible `Weak`, because a
    //    fresh `Arc` holds only its implicit weak reference.
    //
    // 2) If that weak-count lock succeeds, it then checks `strong.load(Acquire) == 1`.
    //    If there is exactly one strong `Arc`, `get_mut` returns `Some(&mut T)`;
    //    otherwise it returns `None`.
    //
    // The harnesses below realize the three behavior-relevant states explicitly:
    // - unique: fresh `Arc`, so the weak CAS succeeds and strong is 1 => `Some`;
    // - shared: keep one extra strong clone alive, so the weak CAS succeeds
    //   but strong is 2 => `None`;
    // - weak-present: keep one user `Weak` alive, so weak is greater than 1
    //   and the CAS fails immediately => `None`.

    // Harness for Arc::get_mut.
    macro_rules! gen_arc_get_mut_harness {
        ($unique:ident, $shared:ident, $weak_present:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $unique() {
                let mut arc: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                let _ = Arc::<$ty, Global>::get_mut(&mut arc);
            }

            #[kani::proof]
            pub fn $shared() {
                let mut arc: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                let shared: Arc<$ty, Global> = Arc::clone(&arc);
                let _ = Arc::<$ty, Global>::get_mut(&mut arc);
                core::mem::forget(shared);
            }

            #[kani::proof]
            pub fn $weak_present() {
                let value = kani::any::<$ty>();
                let mut weak = None;
                let mut arc: Arc<$ty, Global> = Arc::new_cyclic_in(
                    |initial_weak| {
                        weak = Some(initial_weak.clone());
                        value
                    },
                    Global,
                );
                let weak: Weak<$ty, Global> = weak.unwrap();
                let _result = Arc::<$ty, Global>::get_mut(&mut arc);
                // An outstanding weak reference prevents unique mutable access.
                assert!(_result.is_none());
                core::mem::forget(weak);
            }
        };
    }

    macro_rules! gen_arc_get_mut_unsized_harness {
        ($unique:ident, $shared:ident, $weak_present:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $unique() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let mut arc: Arc<[$elem], Global> = Arc::from(vec);
                let _ = Arc::<[$elem], Global>::get_mut(&mut arc);
            }

            #[kani::proof]
            pub fn $shared() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let mut arc: Arc<[$elem], Global> = Arc::from(vec);
                let shared: Arc<[$elem], Global> = Arc::clone(&arc);
                let _ = Arc::<[$elem], Global>::get_mut(&mut arc);
                core::mem::forget(shared);
            }

            #[kani::proof]
            pub fn $weak_present() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let mut arc: Arc<[$elem], Global> = Arc::from(vec);
                let old_weak = arc.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                let weak: Weak<[$elem], Global> = Weak { ptr: arc.ptr, alloc: Global };
                let _result = Arc::<[$elem], Global>::get_mut(&mut arc);
                // An outstanding weak reference prevents unique mutable access.
                assert!(_result.is_none());
                core::mem::forget(weak);
            }
        };
    }

    gen_arc_get_mut_harness!(
        harness_arc_get_mut_i32_unique_some,
        harness_arc_get_mut_i32_shared_none,
        harness_arc_get_mut_i32_weak_present_none,
        i32
    );
    gen_arc_get_mut_harness!(
        harness_arc_get_mut_unit_unique_some,
        harness_arc_get_mut_unit_shared_none,
        harness_arc_get_mut_unit_weak_present_none,
        ()
    );
    gen_arc_get_mut_harness!(
        harness_arc_get_mut_bool_unique_some,
        harness_arc_get_mut_bool_shared_none,
        harness_arc_get_mut_bool_weak_present_none,
        bool
    );
    gen_arc_get_mut_harness!(
        harness_arc_get_mut_array_unique_some,
        harness_arc_get_mut_array_shared_none,
        harness_arc_get_mut_array_weak_present_none,
        [u8; 4]
    );
    gen_arc_get_mut_unsized_harness!(
        harness_arc_get_mut_vec_u8_unique_some,
        harness_arc_get_mut_vec_u8_shared_none,
        harness_arc_get_mut_vec_u8_weak_present_none,
        u8
    );
    gen_arc_get_mut_unsized_harness!(
        harness_arc_get_mut_vec_u32_unique_some,
        harness_arc_get_mut_vec_u32_shared_none,
        harness_arc_get_mut_vec_u32_weak_present_none,
        u32
    );

    // `Arc::drop` has two direct control-flow branches:
    //
    // 1) `strong.fetch_sub(1, Release) != 1`:
    //    dropping this handle does not remove the last strong owner, so `drop`
    //    returns immediately without the acquire fence and without `drop_slow`.
    //
    // 2) `strong.fetch_sub(1, Release) == 1`:
    //    this handle was the last strong owner, so `drop` executes the acquire
    //    fence and then calls `drop_slow`.
    //
    // We cover the behavior-relevant ownership states explicitly:
    // - unique: fresh Arc, so dropping it takes branch (2) with no user Weak;
    // - shared: keep one extra strong clone alive, so dropping the first Arc
    //   takes branch (1);
    // - weak-present: keep one user Weak alive, so dropping the unique strong
    //   Arc still takes branch (2), but drop_slow runs while the allocation
    //   must remain alive for the outstanding Weak.

    // Harness for Arc::drop.
    macro_rules! gen_drop_arc_sized {
        ($unique:ident, $shared:ident, $weak_present:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $unique() {
                let arc: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                // Drop the only strong owner at function end.
                let _ = arc;
            }

            #[kani::proof]
            pub fn $shared() {
                let arc: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                // Keep a second strong owner alive so the first drop takes the
                // early-return path (`fetch_sub` returns 2).
                let arc_clone: Arc<$ty, Global> = Arc::clone(&arc);
                {
                    // Drop one strong owner while another is still alive.
                    let _dropped = arc;
                }
                // Keep the remaining strong owner alive past the first drop.
                let _ = arc_clone;
            }

            #[kani::proof]
            pub fn $weak_present() {
                let value = kani::any::<$ty>();
                let mut weak = None;
                let arc: Arc<$ty, Global> = Arc::new_cyclic_in(
                    |initial_weak| {
                        weak = Some(initial_weak.clone());
                        value
                    },
                    Global,
                );
                // Keep a user-visible weak owner without increasing `strong`.
                let weak: Weak<$ty, Global> = weak.unwrap();
                {
                    // Drop the last strong owner while the weak handle remains alive.
                    let _dropped = arc;
                }
                // Keep the weak handle alive through that drop point.
                let _ = weak;
            }
        };
    }

    macro_rules! gen_drop_arc_unsized {
        ($unique:ident, $shared:ident, $weak_present:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $unique() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem], Global> = Arc::from(vec);
                // Drop the only strong owner at function end.
                let _ = arc;
            }

            #[kani::proof]
            pub fn $shared() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem], Global> = Arc::from(vec);
                // Keep a second strong owner alive so the first drop takes the
                // early-return path (`fetch_sub` returns 2).
                let arc_clone: Arc<[$elem], Global> = Arc::clone(&arc);
                {
                    // Drop one strong owner while another is still alive.
                    let _dropped = arc;
                }
                // Keep the remaining strong owner alive past the first drop.
                let _ = arc_clone;
            }

            #[kani::proof]
            pub fn $weak_present() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let arc: Arc<[$elem], Global> = Arc::from(vec);
                let old_weak = arc.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                // Add a user-visible weak owner without increasing `strong`.
                let weak: Weak<[$elem], Global> = Weak { ptr: arc.ptr, alloc: Global };
                {
                    // Drop the last strong owner while the weak handle remains alive.
                    let _dropped = arc;
                }
                // Keep the weak handle alive through that drop point.
                let _ = weak;
            }
        };
    }

    gen_drop_arc_sized!(
        harness_drop_arc_i32_unique,
        harness_drop_arc_i32_shared,
        harness_drop_arc_i32_weak_present,
        i32
    );
    gen_drop_arc_sized!(
        harness_drop_arc_unit_unique,
        harness_drop_arc_unit_shared,
        harness_drop_arc_unit_weak_present,
        ()
    );
    gen_drop_arc_sized!(
        harness_drop_arc_array_unique,
        harness_drop_arc_array_shared,
        harness_drop_arc_array_weak_present,
        [u8; 4]
    );
    gen_drop_arc_sized!(
        harness_drop_arc_bool_unique,
        harness_drop_arc_bool_shared,
        harness_drop_arc_bool_weak_present,
        bool
    );

    gen_drop_arc_unsized!(
        harness_drop_arc_vec_u8_unique,
        harness_drop_arc_vec_u8_shared,
        harness_drop_arc_vec_u8_weak_present,
        u8
    );
    gen_drop_arc_unsized!(
        harness_drop_arc_vec_u32_unique,
        harness_drop_arc_vec_u32_shared,
        harness_drop_arc_vec_u32_weak_present,
        u32
    );

    // `Arc<dyn Any + Send + Sync>::downcast::<T>` branches only on the runtime
    // type test `(*self).is::<T>()`:
    //
    // 1) `is::<T>() == true`: `downcast` consumes the trait-object `Arc`,
    //    extracts `(ptr, alloc)` with `into_inner_with_allocator`, casts the
    //    pointer to `ArcInner<T>`, and returns `Ok(Arc<T, A>)`.
    //
    // 2) `is::<T>() == false`: `downcast` returns `Err(self)` unchanged.
    //
    // Each harness pair below covers both branches by:
    // - success case: build `Arc<U>` with `U == T`, coerce to
    //   `Arc<dyn Any + Send + Sync>`, then call `downcast::<T>`;
    // - failure case: build `Arc<bool>` (or another concrete type different
    //   from `T`), coerce it to the trait-object form, then call
    //   `downcast::<T>` and exercise the `Err` path.

    // Harness for Arc::downcast.
    macro_rules! gen_arc_downcast_harness {
        ($success:ident, $failure:ident, bool) => {
            #[kani::proof]
            pub fn $success() {
                let value: bool = kani::any::<bool>();
                let arc_value: Arc<bool, Global> = Arc::new_in(value, Global);
                let arc_any: Arc<dyn Any + Send + Sync, Global> = arc_value;
                let _ = Arc::<dyn Any + Send + Sync, Global>::downcast::<bool>(arc_any);
            }

            #[kani::proof]
            pub fn $failure() {
                let arc_value: Arc<i8, Global> = Arc::new_in(kani::any::<i8>(), Global);
                let arc_any: Arc<dyn Any + Send + Sync, Global> = arc_value;
                let _ = Arc::<dyn Any + Send + Sync, Global>::downcast::<bool>(arc_any);
            }
        };
        ($success:ident, $failure:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $success() {
                let value: $ty = kani::any::<$ty>();
                let arc_value: Arc<$ty, Global> = Arc::new_in(value, Global);
                let arc_any: Arc<dyn Any + Send + Sync, Global> = arc_value;
                let _ = Arc::<dyn Any + Send + Sync, Global>::downcast::<$ty>(arc_any);
            }

            #[kani::proof]
            pub fn $failure() {
                let arc_value: Arc<bool, Global> = Arc::new_in(kani::any::<bool>(), Global);
                let arc_any: Arc<dyn Any + Send + Sync, Global> = arc_value;
                let _ = Arc::<dyn Any + Send + Sync, Global>::downcast::<$ty>(arc_any);
            }
        };
    }

    macro_rules! gen_arc_downcast_vec_harness {
        ($success:ident, $failure:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $success() {
                let value: Vec<$elem> = verifier_nondet_vec::<$elem>();
                let arc_value: Arc<Vec<$elem>, Global> = Arc::new_in(value, Global);
                let arc_any: Arc<dyn Any + Send + Sync, Global> = arc_value;
                let _ = Arc::<dyn Any + Send + Sync, Global>::downcast::<Vec<$elem>>(arc_any);
            }

            #[kani::proof]
            pub fn $failure() {
                let arc_value: Arc<bool, Global> = Arc::new_in(kani::any::<bool>(), Global);
                let arc_any: Arc<dyn Any + Send + Sync, Global> = arc_value;
                let _ = Arc::<dyn Any + Send + Sync, Global>::downcast::<Vec<$elem>>(arc_any);
            }
        };
    }

    gen_arc_downcast_harness!(harness_arc_downcast_i8_success, harness_arc_downcast_i8_failure, i8);
    gen_arc_downcast_harness!(
        harness_arc_downcast_i16_success,
        harness_arc_downcast_i16_failure,
        i16
    );
    gen_arc_downcast_harness!(
        harness_arc_downcast_i32_success,
        harness_arc_downcast_i32_failure,
        i32
    );
    gen_arc_downcast_harness!(
        harness_arc_downcast_i64_success,
        harness_arc_downcast_i64_failure,
        i64
    );
    gen_arc_downcast_harness!(
        harness_arc_downcast_i128_success,
        harness_arc_downcast_i128_failure,
        i128
    );
    gen_arc_downcast_harness!(harness_arc_downcast_u8_success, harness_arc_downcast_u8_failure, u8);
    gen_arc_downcast_harness!(
        harness_arc_downcast_u16_success,
        harness_arc_downcast_u16_failure,
        u16
    );
    gen_arc_downcast_harness!(
        harness_arc_downcast_u32_success,
        harness_arc_downcast_u32_failure,
        u32
    );
    gen_arc_downcast_harness!(
        harness_arc_downcast_u64_success,
        harness_arc_downcast_u64_failure,
        u64
    );
    gen_arc_downcast_harness!(
        harness_arc_downcast_u128_success,
        harness_arc_downcast_u128_failure,
        u128
    );
    gen_arc_downcast_harness!(
        harness_arc_downcast_arr4_success,
        harness_arc_downcast_arr4_failure,
        [u8; 4]
    );
    gen_arc_downcast_harness!(
        harness_arc_downcast_unit_success,
        harness_arc_downcast_unit_failure,
        ()
    );
    gen_arc_downcast_harness!(
        harness_arc_downcast_bool_success,
        harness_arc_downcast_bool_failure,
        bool
    );

    gen_arc_downcast_vec_harness!(
        harness_arc_downcast_vec_u8_success,
        harness_arc_downcast_vec_u8_failure,
        u8
    );
    gen_arc_downcast_vec_harness!(
        harness_arc_downcast_vec_u16_success,
        harness_arc_downcast_vec_u16_failure,
        u16
    );
    gen_arc_downcast_vec_harness!(
        harness_arc_downcast_vec_u32_success,
        harness_arc_downcast_vec_u32_failure,
        u32
    );
    gen_arc_downcast_vec_harness!(
        harness_arc_downcast_vec_u64_success,
        harness_arc_downcast_vec_u64_failure,
        u64
    );
    gen_arc_downcast_vec_harness!(
        harness_arc_downcast_vec_u128_success,
        harness_arc_downcast_vec_u128_failure,
        u128
    );

    // `Weak::as_ptr` only branches on whether `self.ptr` is the sentinel:
    //
    // 1) `is_dangling(ptr) == true`:
    //    return the sentinel address directly as `*const T`.
    // 2) `is_dangling(ptr) == false`:
    //    treat `ptr` as a real `ArcInner<T>` allocation and return a raw
    //    pointer to its `data` field.
    //
    // Each harness pair below covers both branches:
    // - `live`: reserve an explicit weak count in a real Arc allocation and
    //   construct the corresponding `Weak`, so `is_dangling` is false.
    // - `dangling`: build `Weak::new_in(Global)`, which stores only the
    //   sentinel and no backing allocation, so `is_dangling` is true.

    // Harness for Weak::as_ptr.
    macro_rules! gen_weak_as_ptr_harness {
        ($live:ident, $dangling:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $live() {
                let strong: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                // This explicit weak points to the live Arc allocation.
                let weak: Weak<$ty, Global> = Weak { ptr: strong.ptr, alloc: Global };
                let _ptr: *const $ty = Weak::<$ty, Global>::as_ptr(&weak);
            }

            #[kani::proof]
            pub fn $dangling() {
                // This weak handle contains only the sentinel and no `ArcInner`,
                // so `Weak::as_ptr` must take the dangling branch.
                let weak: Weak<$ty, Global> = Weak::new_in(Global);
                let _ptr: *const $ty = Weak::<$ty, Global>::as_ptr(&weak);
            }
        };
    }

    macro_rules! gen_weak_as_ptr_unsized_harness {
        ($live:ident, $dangling:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $live() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let strong: Arc<[$elem], Global> = Arc::from(vec);
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                // Preserve the real slice allocation and its pointer metadata.
                let weak: Weak<[$elem], Global> = Weak { ptr: strong.ptr, alloc: Global };
                let _ptr: *const [$elem] = Weak::<[$elem], Global>::as_ptr(&weak);
            }

            #[kani::proof]
            pub fn $dangling() {
                // Start from the sentinel `Weak<[E; 1]>` and coerce to
                // `Weak<[E]>`. This changes only slice metadata, not the
                // sentinel address, so `is_dangling` stays true.
                let weak_arr: Weak<[$elem; 1], Global> = Weak::new_in(Global);
                let weak: Weak<[$elem], Global> = weak_arr;
                let _ptr: *const [$elem] = Weak::<[$elem], Global>::as_ptr(&weak);
            }
        };
    }

    gen_weak_as_ptr_harness!(
        harness_arc_weak_as_ptr_i32_live,
        harness_arc_weak_as_ptr_i32_dangling,
        i32
    );
    gen_weak_as_ptr_harness!(
        harness_arc_weak_as_ptr_unit_live,
        harness_arc_weak_as_ptr_unit_dangling,
        ()
    );
    gen_weak_as_ptr_harness!(
        harness_arc_weak_as_ptr_array_live,
        harness_arc_weak_as_ptr_array_dangling,
        [u8; 4]
    );
    gen_weak_as_ptr_harness!(
        harness_arc_weak_as_ptr_bool_live,
        harness_arc_weak_as_ptr_bool_dangling,
        bool
    );
    gen_weak_as_ptr_unsized_harness!(
        harness_arc_weak_as_ptr_vec_u8_live,
        harness_arc_weak_as_ptr_vec_u8_dangling,
        u8
    );
    gen_weak_as_ptr_unsized_harness!(
        harness_arc_weak_as_ptr_vec_u32_live,
        harness_arc_weak_as_ptr_vec_u32_dangling,
        u32
    );

    // `Weak::into_raw_with_allocator` itself has no explicit `if/else`:
    // it wraps `self` in `ManuallyDrop`, calls `as_ptr()`, then reads out the
    // allocator. The behavior-relevant split therefore comes from `as_ptr()`:
    //
    // 1) live weak backed by a real `ArcInner<T>` allocation -> `as_ptr()`
    //    returns its payload pointer;
    // 2) dangling weak (from `Weak::new_in`) -> `as_ptr()` returns the
    //    sentinel pointer.
    //
    // Each harness consumes the weak with `into_raw_with_allocator`, then
    // immediately rebuilds it with `from_raw_in(ptr, alloc)`. That matches the
    // ownership contract of the API and avoids leaking the weak token.

    // Harness for Weak::into_raw_with_allocator.
    macro_rules! gen_weak_into_raw_with_allocator_harness {
        ($live:ident, $dangling:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $live() {
                let strong: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                // The explicit weak gives `as_ptr()` a non-dangling allocation.
                let weak: Weak<$ty, Global> = Weak { ptr: strong.ptr, alloc: Global };
                let (ptr, alloc): (*const $ty, Global) =
                    Weak::<$ty, Global>::into_raw_with_allocator(weak);
                let _recovered: Weak<$ty, Global> =
                    unsafe { Weak::<$ty, Global>::from_raw_in(ptr, alloc) };
            }

            #[kani::proof]
            pub fn $dangling() {
                // Sentinel weak from `new_in` -> dangling `as_ptr()` path during
                // `into_raw_with_allocator`.
                let weak: Weak<$ty, Global> = Weak::new_in(Global);
                let (ptr, alloc): (*const $ty, Global) =
                    Weak::<$ty, Global>::into_raw_with_allocator(weak);
                let _recovered: Weak<$ty, Global> =
                    unsafe { Weak::<$ty, Global>::from_raw_in(ptr, alloc) };
            }
        };
    }

    macro_rules! gen_weak_into_raw_with_allocator_unsized_harness {
        ($live:ident, $dangling:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $live() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let strong: Arc<[$elem], Global> = Arc::from(vec);
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                // Preserve the real slice allocation and its pointer metadata.
                let weak: Weak<[$elem], Global> = Weak { ptr: strong.ptr, alloc: Global };
                let (ptr, alloc): (*const [$elem], Global) =
                    Weak::<[$elem], Global>::into_raw_with_allocator(weak);
                let _recovered: Weak<[$elem], Global> =
                    unsafe { Weak::<[$elem], Global>::from_raw_in(ptr, alloc) };
            }

            #[kani::proof]
            pub fn $dangling() {
                // The array-to-slice coercion changes metadata only; the sentinel
                // address from `Weak::new_in(Global)` is preserved.
                let weak_arr: Weak<[$elem; 1], Global> = Weak::new_in(Global);
                let weak: Weak<[$elem], Global> = weak_arr;
                let (ptr, alloc): (*const [$elem], Global) =
                    Weak::<[$elem], Global>::into_raw_with_allocator(weak);
                let _recovered: Weak<[$elem], Global> =
                    unsafe { Weak::<[$elem], Global>::from_raw_in(ptr, alloc) };
            }
        };
    }

    gen_weak_into_raw_with_allocator_harness!(
        harness_arc_weak_into_raw_with_allocator_i32_live,
        harness_arc_weak_into_raw_with_allocator_i32_dangling,
        i32
    );
    gen_weak_into_raw_with_allocator_harness!(
        harness_arc_weak_into_raw_with_allocator_unit_live,
        harness_arc_weak_into_raw_with_allocator_unit_dangling,
        ()
    );
    gen_weak_into_raw_with_allocator_harness!(
        harness_arc_weak_into_raw_with_allocator_arr_live,
        harness_arc_weak_into_raw_with_allocator_arr_dangling,
        [u8; 4]
    );
    gen_weak_into_raw_with_allocator_harness!(
        harness_arc_weak_into_raw_with_allocator_bool_live,
        harness_arc_weak_into_raw_with_allocator_bool_dangling,
        bool
    );
    gen_weak_into_raw_with_allocator_unsized_harness!(
        harness_arc_weak_into_raw_with_allocator_vec_u8_live,
        harness_arc_weak_into_raw_with_allocator_vec_u8_dangling,
        u8
    );
    gen_weak_into_raw_with_allocator_unsized_harness!(
        harness_arc_weak_into_raw_with_allocator_vec_u32_live,
        harness_arc_weak_into_raw_with_allocator_vec_u32_dangling,
        u32
    );

    // Harnesses for `Weak::upgrade`.
    //
    // `upgrade` has three relevant states:
    // - live: the allocation has a positive strong count, so upgrading succeeds;
    // - strong-zero: the allocation still exists, but upgrading returns `None`;
    // - dangling: a sentinel `Weak` returns `None` through `self.inner()?`.
    macro_rules! gen_weak_upgrade_harness {
        ($live:ident, $strong_zero:ident, $dangling:ident, $ty:ty) => {
            #[kani::proof]
            #[kani::unwind(2)]
            pub fn $live() {
                let strong: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                // Construct one explicit `Weak` without calling `Arc::downgrade`.
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                assert_eq!(old_weak, 1);
                let weak: Weak<$ty, Global> = Weak { ptr: strong.ptr, alloc: Global };
                assert!(!is_dangling(weak.ptr.as_ptr()));
                assert!(weak.inner().is_some());
                let strong_before = weak.inner().unwrap().strong.load(Relaxed);
                assert_eq!(strong_before, 1);
                let result = weak.upgrade();
                assert!(result.is_some());
                let strong_after = weak.inner().unwrap().strong.load(Relaxed);
                assert_eq!(strong_after, strong_before + 1);
            }

            #[kani::proof]
            #[kani::unwind(2)]
            pub fn $strong_zero() {
                let strong: Arc<$ty, Global> = Arc::new_cyclic_in(
                    |weak| {
                        // `new_cyclic_in` invokes this closure while the allocation
                        // exists but before the first strong reference is installed.
                        assert!(!is_dangling(weak.ptr.as_ptr()));
                        assert!(weak.inner().is_some());
                        assert_eq!(weak.inner().unwrap().strong.load(Relaxed), 0);
                        // With strong == 0, `checked_increment` returns `None`
                        // before `try_update` can execute a CAS retry.
                        let result = weak.upgrade();
                        assert!(result.is_none());
                        kani::any::<$ty>()
                    },
                    Global,
                );
                // Keep the returned Arc well-formed and let it drop normally.
                drop(strong);
            }

            #[kani::proof]
            #[kani::unwind(2)]
            pub fn $dangling() {
                let weak: Weak<$ty, Global> = Weak::new_in(Global);
                // A sentinel Weak must return through `self.inner()?` before
                // reaching `Atomic::<usize>::try_update`.
                assert!(is_dangling(weak.ptr.as_ptr()));
                assert!(weak.inner().is_none());
                let result = Weak::<$ty, Global>::upgrade(&weak);
                assert!(result.is_none());
            }
        };
    }

    macro_rules! gen_weak_upgrade_unsized_harness {
        ($live:ident, $strong_zero:ident, $dangling:ident, $elem:ty) => {
            #[kani::proof]
            #[kani::unwind(2)]
            pub fn $live() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let strong: Arc<[$elem], Global> = Arc::from(vec);
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                // The weak points to a real slice allocation with a live strong owner.
                let weak: Weak<[$elem], Global> = Weak { ptr: strong.ptr, alloc: Global };
                assert!(Weak::<[$elem], Global>::upgrade(&weak).is_some());
            }

            #[kani::proof]
            #[kani::unwind(2)]
            pub fn $strong_zero() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let strong: Arc<[$elem], Global> = Arc::from(vec);
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                let weak: Weak<[$elem], Global> = Weak { ptr: strong.ptr, alloc: Global };
                // After the last strong owner is dropped, the weak still names
                // the allocation, but `upgrade()` must observe strong == 0.
                drop(strong);
                assert!(Weak::<[$elem], Global>::upgrade(&weak).is_none());
            }

            #[kani::proof]
            #[kani::unwind(2)]
            pub fn $dangling() {
                let weak_arr: Weak<[$elem; 1], Global> = Weak::new_in(Global);
                let weak: Weak<[$elem], Global> = weak_arr;
                // The unsizing coercion must preserve the sentinel address.
                assert!(is_dangling(weak.ptr.as_ptr()));
                // A sentinel Weak must take the early-return branch in upgrade.
                assert!(weak.inner().is_none());
                let result = Weak::<[$elem], Global>::upgrade(&weak);
                assert!(result.is_none());
            }
        };
    }

    gen_weak_upgrade_harness!(
        harness_arc_weak_upgrade_i32_live,
        harness_arc_weak_upgrade_i32_strong_zero,
        harness_arc_weak_upgrade_i32_dangling,
        i32
    );
    gen_weak_upgrade_harness!(
        harness_arc_weak_upgrade_unit_live,
        harness_arc_weak_upgrade_unit_strong_zero,
        harness_arc_weak_upgrade_unit_dangling,
        ()
    );
    gen_weak_upgrade_harness!(
        harness_arc_weak_upgrade_array_live,
        harness_arc_weak_upgrade_array_strong_zero,
        harness_arc_weak_upgrade_array_dangling,
        [u8; 4]
    );
    gen_weak_upgrade_harness!(
        harness_arc_weak_upgrade_bool_live,
        harness_arc_weak_upgrade_bool_strong_zero,
        harness_arc_weak_upgrade_bool_dangling,
        bool
    );
    gen_weak_upgrade_unsized_harness!(
        harness_arc_weak_upgrade_vec_u8_live,
        harness_arc_weak_upgrade_vec_u8_strong_zero,
        harness_arc_weak_upgrade_vec_u8_dangling,
        u8
    );
    gen_weak_upgrade_unsized_harness!(
        harness_arc_weak_upgrade_vec_u32_live,
        harness_arc_weak_upgrade_vec_u32_strong_zero,
        harness_arc_weak_upgrade_vec_u32_dangling,
        u32
    );

    // `Weak::inner` has exactly two branches:
    // 1) `is_dangling(self.ptr.as_ptr()) == true`  -> `None`
    // 2) `is_dangling(self.ptr.as_ptr()) == false` -> `Some(WeakInner { strong, weak })`
    //
    // Coverage strategy:
    // - `*_some`: reserve an explicit weak count in a live Arc allocation and
    //   construct the corresponding non-sentinel `Weak`.
    // - `*_none`: create a sentinel weak via `Weak::new_in(Global)` so the
    //   pointer is dangling.
    //
    // Compared with Rc, the branch structure is the same. The Arc-specific
    // difference is that `WeakInner` contains references to atomic `strong` and
    // `weak` counters, and the implementation carefully avoids creating a
    // reference that would cover the `data` field because that field may be
    // dropped concurrently when the last strong owner disappears.

    // Harness for Weak::inner.
    macro_rules! gen_weak_inner_harness {
        ($some:ident, $none:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $some() {
                // Branch (2): explicit weak backed by a live strong Arc.
                let strong: Arc<$ty, Global> = Arc::new_in(kani::any::<$ty>(), Global);
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                let weak: Weak<$ty, Global> = Weak { ptr: strong.ptr, alloc: Global };
                let _inner = Weak::<$ty, Global>::inner(&weak);
            }

            #[kani::proof]
            pub fn $none() {
                // Branch (1): sentinel weak created directly.
                let weak: Weak<$ty, Global> = Weak::new_in(Global);
                let _inner = Weak::<$ty, Global>::inner(&weak);
            }
        };
    }

    // Unsized (`T = [E]`) follows the same two-branch coverage.
    macro_rules! gen_weak_inner_unsized_harness {
        ($some:ident, $none:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $some() {
                // Branch (2): non-dangling unsized weak from a live `Arc<[E]>`.
                let vec = verifier_nondet_vec_arc::<$elem>();
                let strong: Arc<[$elem], Global> = Arc::from(vec);
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                let weak: Weak<[$elem], Global> = Weak { ptr: strong.ptr, alloc: Global };
                let _inner = Weak::<[$elem], Global>::inner(&weak);
            }

            #[kani::proof]
            pub fn $none() {
                // Branch (1): sentinel weak remains dangling after array-to-slice coercion.
                let weak_arr: Weak<[$elem; 1], Global> = Weak::new_in(Global);
                let weak: Weak<[$elem], Global> = weak_arr;
                let _inner = Weak::<[$elem], Global>::inner(&weak);
            }
        };
    }

    gen_weak_inner_harness!(harness_arc_weak_inner_i32_some, harness_arc_weak_inner_i32_none, i32);
    gen_weak_inner_harness!(harness_arc_weak_inner_unit_some, harness_arc_weak_inner_unit_none, ());
    gen_weak_inner_harness!(
        harness_arc_weak_inner_array_some,
        harness_arc_weak_inner_array_none,
        [u8; 4]
    );
    gen_weak_inner_harness!(
        harness_arc_weak_inner_bool_some,
        harness_arc_weak_inner_bool_none,
        bool
    );
    gen_weak_inner_unsized_harness!(
        harness_arc_weak_inner_vec_u8_some,
        harness_arc_weak_inner_vec_u8_none,
        u8
    );
    gen_weak_inner_unsized_harness!(
        harness_arc_weak_inner_vec_u32_some,
        harness_arc_weak_inner_vec_u32_none,
        u32
    );

    // `Drop for Weak` executes the following decision chain:
    // 1) `self.inner()` checks whether `self.ptr` is sentinel-dangling.
    //    - dangling (`Weak::new_in`) => `None` => return immediately.
    // 2) if `inner` exists, drop always decrements the weak count with
    //    `inner.weak.fetch_sub(1, Release)`.
    // 3) then it checks the pre-decrement value returned by `fetch_sub`:
    //    - `== 1` => this weak was the last one => acquire fence + deallocate.
    //    - `!= 1` => some weak still exists => do not deallocate.
    //
    // Relative to Rc, the state split is the same, but Arc uses atomic weak
    // counters and an acquire fence on the last-weak path.
    //
    // Harness mapping:
    // - `*_live`: keep one strong owner alive while dropping one explicit weak
    //   -> after decrement, the implicit weak owned by strong pointers remains
    //   -> non-last-weak branch.
    // - `*_after_strong_drop`: create weak, then drop all strong owners before
    //   weak drop -> now this explicit weak is the last weak token
    //   -> last-weak deallocation branch.
    // - `*_dangling`: construct sentinel weak via `Weak::new_in`
    //   -> `inner()` is `None` -> early return branch.

    // Harness for Weak::drop.
    macro_rules! gen_drop_weak_harness {
        ($live:ident, $after_drop:ident, $dangling:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $live() {
                let value = kani::any::<$ty>();
                let mut weak = None;
                let strong: Arc<$ty, Global> = Arc::new_cyclic_in(
                    |initial_weak| {
                        weak = Some(initial_weak.clone());
                        value
                    },
                    Global,
                );
                let weak: Weak<$ty, Global> = weak.unwrap();
                {
                    // Create an explicit weak and let it drop while one strong
                    // owner is still alive.
                    let _weak = weak;
                }
                // The implicit weak is still present via `strong`, so this does
                // not take the last-weak branch.
            }

            #[kani::proof]
            pub fn $after_drop() {
                let value = kani::any::<$ty>();
                let mut weak = None;
                let strong: Arc<$ty, Global> = Arc::new_cyclic_in(
                    |initial_weak| {
                        weak = Some(initial_weak.clone());
                        value
                    },
                    Global,
                );
                let weak: Weak<$ty, Global> = weak.unwrap();
                // Remove the implicit weak by dropping the last strong owner first.
                drop(strong);
                // This explicit weak is now the last one, so dropping it reaches
                // the final deallocation path.
                let _ = weak;
            }

            #[kani::proof]
            pub fn $dangling() {
                let weak: Weak<$ty, Global> = Weak::new_in(Global);
                // Sentinel weak => `inner() == None` => early return path.
                let _ = weak;
            }
        };
    }

    // Unsized slice (`T = [E]`) follows the same three-path state machine.
    // The only difference is construction:
    // - live / after-strong-drop use `Arc<[E]>` from nondet vec;
    // - dangling uses sentinel `Weak<[E; 1]>` coerced to `Weak<[E]>`.
    macro_rules! gen_drop_weak_unsized_harness {
        ($live:ident, $after_drop:ident, $dangling:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $live() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let strong: Arc<[$elem], Global> = Arc::from(vec);
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                let weak: Weak<[$elem], Global> = Weak { ptr: strong.ptr, alloc: Global };
                {
                    // Drop one explicit weak while the strong owner still exists.
                    let _weak = weak;
                }
                // The implicit weak is still present, so this is not the
                // deallocation branch.
            }

            #[kani::proof]
            pub fn $after_drop() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let strong: Arc<[$elem], Global> = Arc::from(vec);
                let old_weak = strong.inner().weak.fetch_add(1, Relaxed);
                // A fresh Arc must have exactly one implicit weak reference.
                assert_eq!(old_weak, 1);
                let weak: Weak<[$elem], Global> = Weak { ptr: strong.ptr, alloc: Global };
                // Dropping the last strong owner removes the implicit weak.
                drop(strong);
                // The explicit weak is now the last weak token.
                let _ = weak;
            }

            #[kani::proof]
            pub fn $dangling() {
                let weak_arr: Weak<[$elem; 1], Global> = Weak::new_in(Global);
                let weak: Weak<[$elem], Global> = weak_arr;
                // Array-to-slice coercion preserves the sentinel address.
                let _ = weak;
            }
        };
    }

    gen_drop_weak_harness!(
        harness_drop_arc_weak_i32_live,
        harness_drop_arc_weak_i32_after_strong_drop,
        harness_drop_arc_weak_i32_dangling,
        i32
    );
    gen_drop_weak_harness!(
        harness_drop_arc_weak_unit_live,
        harness_drop_arc_weak_unit_after_strong_drop,
        harness_drop_arc_weak_unit_dangling,
        ()
    );
    gen_drop_weak_harness!(
        harness_drop_arc_weak_array_live,
        harness_drop_arc_weak_array_after_strong_drop,
        harness_drop_arc_weak_array_dangling,
        [u8; 4]
    );
    gen_drop_weak_harness!(
        harness_drop_arc_weak_bool_live,
        harness_drop_arc_weak_bool_after_strong_drop,
        harness_drop_arc_weak_bool_dangling,
        bool
    );
    gen_drop_weak_unsized_harness!(
        harness_drop_arc_weak_vec_u8_live,
        harness_drop_arc_weak_vec_u8_after_strong_drop,
        harness_drop_arc_weak_vec_u8_dangling,
        u8
    );
    gen_drop_weak_unsized_harness!(
        harness_drop_arc_weak_vec_u32_live,
        harness_drop_arc_weak_vec_u32_after_strong_drop,
        harness_drop_arc_weak_vec_u32_dangling,
        u32
    );

    // Harness for Arc::default.
    macro_rules! gen_arc_default_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let _ = Arc::<$ty>::default();
            }
        };
    }

    gen_arc_default_harness!(harness_arc_default_i32, i32);
    gen_arc_default_harness!(harness_arc_default_unit, ());
    gen_arc_default_harness!(harness_arc_default_array, [u8; 4]);
    gen_arc_default_harness!(harness_arc_default_bool, bool);
    gen_arc_default_harness!(harness_arc_default_vec_u8, Vec<u8>);
    gen_arc_default_harness!(harness_arc_default_vec_u32, Vec<u32>);

    // Harness for Arc::<CStr>::default.
    #[kani::proof]
    pub fn harness_arc_default_cstr() {
        let _ = Arc::<CStr>::default();
    }

    macro_rules! define_aligned_type {
        ($name:ident, $align:literal) => {
            #[repr(align($align))]
            struct $name;
        };
    }

    define_aligned_type!(Align32, 32);
    define_aligned_type!(Align64, 64);
    define_aligned_type!(Align128, 128);

    // `Arc<[T]>::default()` has two implementation paths:
    // 1) `align_of::<T>() <= 16`:
    //    reuse the shared static empty-slice backing storage and clone it.
    // 2) `align_of::<T>() > 16`:
    //    the static backing storage is not sufficiently aligned, so construct
    //    a fresh empty array `[]` and convert it with `Arc::from(arr)`.
    // The harnesses below cover both paths:
    // - ordinary scalar / bool / array / unit element types cover path (1);
    // - `Align32` / `Align64` / `Align128` force path (2).

    // Harness for Arc<[T]>::default.
    macro_rules! gen_arc_default_slice_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let result = Arc::<[$ty]>::default();
                core::mem::forget(result);
            }
        };
    }

    gen_arc_default_slice_harness!(harness_arc_default_slice_i32, i32);
    gen_arc_default_slice_harness!(harness_arc_default_slice_unit, ());
    gen_arc_default_slice_harness!(harness_arc_default_slice_bool, bool);
    gen_arc_default_slice_harness!(harness_arc_default_slice_array, [u8; 4]);
    gen_arc_default_slice_harness!(harness_arc_default_slice_align32, Align32);
    gen_arc_default_slice_harness!(harness_arc_default_slice_align64, Align64);
    gen_arc_default_slice_harness!(harness_arc_default_slice_align128, Align128);

    // Harness for Arc::<str>::from.
    macro_rules! gen_from_ref_str_arc_harness {
        ($name:ident, $value:expr) => {
            #[kani::proof]
            pub fn $name() {
                let _ = Arc::<str>::from($value);
            }
        };
    }

    gen_from_ref_str_arc_harness!(harness_from_ref_str_arc_str_empty, "");
    gen_from_ref_str_arc_harness!(harness_from_ref_str_arc_str_nonempty, "test");

    // Harness for Arc<[u8]>::from(Arc<str>).
    macro_rules! gen_from_arc_str_to_arc_u8_slice_harness {
        ($name:ident, $value:expr) => {
            #[kani::proof]
            pub fn $name() {
                let arc: Arc<str> = Arc::from($value);
                let _ = <Arc<[u8]>>::from(arc);
            }
        };
    }

    gen_from_arc_str_to_arc_u8_slice_harness!(harness_from_arc_str_to_arc_u8_slice_empty, "");
    gen_from_arc_str_to_arc_u8_slice_harness!(
        harness_from_arc_str_to_arc_u8_slice_nonempty,
        "test"
    );

    // Harness for Arc<[T]>::from(Vec<T>).
    macro_rules! gen_from_vec_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let v: Vec<$ty, Global> = verifier_nondet_vec_arc::<$ty>();
                let _ = Arc::<[$ty], Global>::from(v);
            }
        };
    }

    gen_from_vec_harness!(harness_from_vec_arc_i32, i32);
    gen_from_vec_harness!(harness_from_vec_arc_unit, ());
    gen_from_vec_harness!(harness_from_vec_arc_array, [u8; 4]);

    // The `TrustedLen` path enters `from_iter_exact` with iterator state that current Kani
    // loop contracts cannot summarize while preserving pointer validity and yielded values.
    // A two-element symbolic source is sufficient to cover zero, one, and repeated loop
    // iterations while keeping verification tractable. All element values remain symbolic.
    macro_rules! gen_to_arc_slice_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            #[kani::unwind(4)]
            pub fn $name() {
                let values: [$ty; 2] = kani::any();
                let source_len: usize = kani::any_where(|len| *len <= values.len());
                let arc = ToArcSlice::to_arc_slice(values.into_iter().take(source_len));
                let ptr = Arc::as_ptr(&arc);
                assert!(!ptr.is_null());
                assert!(arc.len() == source_len);
                assert!(Arc::strong_count(&arc) == 1);
                assert!(Arc::weak_count(&arc) == 0);
                kani::cover(true, "ToArcSlice assertions are reachable");
            }
        };
    }

    gen_to_arc_slice_harness!(harness_to_arc_slice_i32, i32);
    gen_to_arc_slice_harness!(harness_to_arc_slice_unit, ());
    gen_to_arc_slice_harness!(harness_to_arc_slice_array, [u8; 4]);
    gen_to_arc_slice_harness!(harness_to_arc_slice_bool, bool);

    // Harness for TryFrom<Arc<[T], A>> for Arc<[T; N], A>. `N` is a const generic and cannot
    // be symbolic, so each harness uses a fixed target length of two. The bounded source covers
    // both the matching-length Ok path and the mismatched-length Err path.
    macro_rules! gen_arc_try_from_slice_to_array_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let values = verifier_nondet_vec_arc::<$ty>();
                let arc: Arc<[$ty], Global> = Arc::from(values);
                let source_len = arc.len();
                let expected_ptr = Arc::as_ptr(&arc);
                let result = <Arc<[$ty; 2], Global> as core::convert::TryFrom<
                    Arc<[$ty], Global>,
                >>::try_from(arc);

                match result {
                    Ok(array) => {
                        assert!(source_len == 2);
                        assert!(array.len() == 2);
                        assert!(core::ptr::eq(
                            expected_ptr as *const $ty,
                            Arc::as_ptr(&array) as *const $ty
                        ));
                        assert!(Arc::strong_count(&array) == 1);
                        assert!(Arc::weak_count(&array) == 0);
                        kani::cover(true, "TryFrom Arc slice returns Ok for the matching length");
                    }
                    Err(rest) => {
                        assert!(source_len != 2);
                        assert!(rest.len() == source_len);
                        assert!(core::ptr::eq(Arc::as_ptr(&rest), expected_ptr));
                        assert!(Arc::strong_count(&rest) == 1);
                        assert!(Arc::weak_count(&rest) == 0);
                        kani::cover(true, "TryFrom Arc slice returns Err for a mismatched length");
                    }
                }
            }
        };
    }

    gen_arc_try_from_slice_to_array_harness!(harness_arc_try_from_slice_to_array_i32, i32);
    gen_arc_try_from_slice_to_array_harness!(harness_arc_try_from_slice_to_array_unit, ());
    gen_arc_try_from_slice_to_array_harness!(harness_arc_try_from_slice_to_array_array, [u8; 4]);
    gen_arc_try_from_slice_to_array_harness!(harness_arc_try_from_slice_to_array_bool, bool);

    // Harness for UniqueArcUninit::new.
    macro_rules! gen_unique_arc_uninit_new_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let value: $ty = kani::any::<$ty>();
                let for_value: &$ty = &value;
                let _uninit: UniqueArcUninit<$ty, Global> = UniqueArcUninit::new(for_value, Global);
            }
        };
    }

    macro_rules! gen_unique_arc_uninit_new_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let _uninit: UniqueArcUninit<[$elem], Global> = UniqueArcUninit::new(&vec, Global);
            }
        };
    }

    gen_unique_arc_uninit_new_harness!(harness_unique_arc_uninit_new_i32, i32);
    gen_unique_arc_uninit_new_harness!(harness_unique_arc_uninit_new_unit, ());
    gen_unique_arc_uninit_new_harness!(harness_unique_arc_uninit_new_array, [u8; 4]);
    gen_unique_arc_uninit_new_harness!(harness_unique_arc_uninit_new_bool, bool);
    gen_unique_arc_uninit_new_unsized_harness!(harness_unique_arc_uninit_new_vec_u8, u8);
    gen_unique_arc_uninit_new_unsized_harness!(harness_unique_arc_uninit_new_vec_u32, u32);

    // Harness for UniqueArcUninit::data_ptr.
    macro_rules! gen_data_ptr_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let value: $ty = kani::any::<$ty>();
                let mut uninit: UniqueArcUninit<$ty, Global> = UniqueArcUninit::new(&value, Global);
                let _ptr: *mut $ty = uninit.data_ptr();
            }
        };
    }

    macro_rules! gen_data_ptr_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let mut uninit: UniqueArcUninit<[$elem], Global> =
                    UniqueArcUninit::new(&vec, Global);
                let _ptr: *mut [$elem] = uninit.data_ptr();
            }
        };
    }

    gen_data_ptr_harness!(harness_data_ptr_arc_i32, i32);
    gen_data_ptr_harness!(harness_data_ptr_arc_unit, ());
    gen_data_ptr_harness!(harness_data_ptr_arc_array, [u8; 4]);
    gen_data_ptr_harness!(harness_data_ptr_arc_bool, bool);
    gen_data_ptr_unsized_harness!(harness_data_ptr_arc_slice_u8, u8);
    gen_data_ptr_unsized_harness!(harness_data_ptr_arc_slice_u32, u32);

    // Harness for UniqueArcUninit::drop.
    macro_rules! gen_unique_arc_uninit_drop_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let value: $ty = kani::any::<$ty>();
                let _uninit: UniqueArcUninit<$ty, Global> = UniqueArcUninit::new(&value, Global);
            }
        };
    }

    macro_rules! gen_unique_arc_uninit_drop_unsized_harness {
        ($name:ident, $elem:ty) => {
            #[kani::proof]
            pub fn $name() {
                let vec = verifier_nondet_vec_arc::<$elem>();
                let _uninit: UniqueArcUninit<[$elem], Global> = UniqueArcUninit::new(&vec, Global);
            }
        };
    }

    gen_unique_arc_uninit_drop_harness!(harness_unique_arc_uninit_drop_i32, i32);
    gen_unique_arc_uninit_drop_harness!(harness_unique_arc_uninit_drop_unit, ());
    gen_unique_arc_uninit_drop_harness!(harness_unique_arc_uninit_drop_array, [u8; 4]);
    gen_unique_arc_uninit_drop_harness!(harness_unique_arc_uninit_drop_bool, bool);
    gen_unique_arc_uninit_drop_unsized_harness!(harness_unique_arc_uninit_drop_slice_u8, u8);
    gen_unique_arc_uninit_drop_unsized_harness!(harness_unique_arc_uninit_drop_slice_u32, u32);

    // Harness for UniqueArc::into_arc.
    macro_rules! gen_uniquearc_into_arc_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let unique: UniqueArc<$ty, Global> = UniqueArc::new_in(kani::any::<$ty>(), Global);
                let _arc: Arc<$ty, Global> = UniqueArc::into_arc(unique);
            }
        };
    }

    gen_uniquearc_into_arc_harness!(harness_uniquearc_into_arc_i32, i32);
    gen_uniquearc_into_arc_harness!(harness_uniquearc_into_arc_bool, bool);
    gen_uniquearc_into_arc_harness!(harness_uniquearc_into_arc_unit, ());
    gen_uniquearc_into_arc_harness!(harness_uniquearc_into_arc_array, [u8; 4]);
    // Harness for UniqueArc::downgrade.
    macro_rules! gen_downgrade_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let unique: UniqueArc<$ty, Global> = UniqueArc::new_in(kani::any::<$ty>(), Global);
                let _weak: Weak<$ty, Global> = UniqueArc::downgrade(&unique);
            }
        };
    }

    gen_downgrade_harness!(harness_uniquearc_downgrade_i32, i32);
    gen_downgrade_harness!(harness_uniquearc_downgrade_unit, ());
    gen_downgrade_harness!(harness_uniquearc_downgrade_array, [u8; 4]);
    gen_downgrade_harness!(harness_uniquearc_downgrade_bool, bool);
    // Harness for UniqueArc::deref.
    macro_rules! gen_deref_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let unique: UniqueArc<$ty, Global> = UniqueArc::new_in(kani::any::<$ty>(), Global);
                let _: &$ty = core::ops::Deref::deref(&unique);
            }
        };
    }

    gen_deref_harness!(harness_uniquearc_deref_i32, i32);
    gen_deref_harness!(harness_uniquearc_deref_bool, bool);
    gen_deref_harness!(harness_uniquearc_deref_unit, ());
    gen_deref_harness!(harness_uniquearc_deref_array, [u8; 4]);
    // Harness for UniqueArc::deref_mut.
    macro_rules! gen_deref_mut_harness {
        ($name:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $name() {
                let mut unique: UniqueArc<$ty, Global> =
                    UniqueArc::new_in(kani::any::<$ty>(), Global);
                let _: &mut $ty = core::ops::DerefMut::deref_mut(&mut unique);
            }
        };
    }

    gen_deref_mut_harness!(harness_uniquearc_deref_mut_i32, i32);
    gen_deref_mut_harness!(harness_uniquearc_deref_mut_bool, bool);
    gen_deref_mut_harness!(harness_uniquearc_deref_mut_unit, ());
    gen_deref_mut_harness!(harness_uniquearc_deref_mut_array, [u8; 4]);
    // `UniqueArc::drop` itself always performs the same two operations:
    // 1) build one temporary `Weak` from the stored pointer and allocator reference;
    // 2) drop the payload `data` in place.
    //
    // The behavior-relevant branch happens immediately after that, when the temporary `Weak`
    // created in `drop` is itself dropped:
    // - if no user `Weak` exists, that temporary `Weak` is the last weak owner, so its
    //   `Weak::drop` path deallocates the backing allocation;
    // - if one user `Weak` is kept alive, the temporary `Weak` is not the last weak owner,
    //   so allocation cleanup is deferred to the remaining `Weak`.

    // Harness for UniqueArc::drop.
    macro_rules! gen_drop_unique_arc_harness {
        ($unique:ident, $weak_present:ident, $ty:ty) => {
            #[kani::proof]
            pub fn $unique() {
                // No external weak exists, so dropping `unique` lets the temporary `Weak`
                // created inside `UniqueArc::drop` become the last weak owner.
                let _unique: UniqueArc<$ty, Global> = UniqueArc::new_in(kani::any::<$ty>(), Global);
            }

            #[kani::proof]
            pub fn $weak_present() {
                // Create one user-visible weak first, so the temporary `Weak` built by
                // `UniqueArc::drop` is not the last weak owner.
                let unique: UniqueArc<$ty, Global> = UniqueArc::new_in(kani::any::<$ty>(), Global);
                let weak: Weak<$ty, Global> = UniqueArc::downgrade(&unique);
                {
                    // Drop the strong owner now. The remaining `weak` keeps the allocation alive
                    // after `UniqueArc::drop` finishes dropping `data`.
                    let _dropped_strong = unique;
                }
                let _ = weak;
            }
        };
    }

    gen_drop_unique_arc_harness!(
        harness_uniquearc_drop_i32_unique,
        harness_uniquearc_drop_i32_weak_present,
        i32
    );
    gen_drop_unique_arc_harness!(
        harness_uniquearc_drop_bool_unique,
        harness_uniquearc_drop_bool_weak_present,
        bool
    );
    gen_drop_unique_arc_harness!(
        harness_uniquearc_drop_unit_unique,
        harness_uniquearc_drop_unit_weak_present,
        ()
    );
    gen_drop_unique_arc_harness!(
        harness_uniquearc_drop_array_unique,
        harness_uniquearc_drop_array_weak_present,
        [u8; 4]
    );
}
