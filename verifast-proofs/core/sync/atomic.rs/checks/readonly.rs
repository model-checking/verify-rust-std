// === file: readonly-base.rs ===
// Read-only fractional borrow witnesses for AtomicBool, all supported atomic integer
// types (i8..usize, plus i128/u128 on aarch64), and AtomicPtr<T>.
// Models concurrent atomic loads and guaranteed-failing compare_exchange(_weak)
// alongside ordinary non-atomic reads on native 8-bit CAS targets.
use super::{
    AtomicBool, AtomicI8, AtomicI16, AtomicI32, AtomicI64, AtomicIsize, AtomicPtr, AtomicU8,
    AtomicU16, AtomicU32, AtomicU64, AtomicUsize, Ordering, atomic_compare_exchange,
    atomic_compare_exchange_weak, atomic_store,
};

/*@
pred keep_u8(p: *u8, f: real, v: u8) = [f](*p |-> v);
pred keep_u32(p: *u32, f: real, v: u32) = [f](*p |-> v);
pred keep_val<T>(p: *T, f: real, v: T) = [f](*p |-> v);
pred_ctor writable_bool_slot(slot: *bool, value: bool)(;) =
    *slot |-> value;

lem prepare_bool_readonly(slot: *bool, k: lifetime_t, af: real, value: bool)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& full_borrow(k, writable_bool_slot(slot, value));
    ens [q]lifetime_token(k) &*& [_]sync::atomic::ro_bool_borrow(k, slot, af, value);
{
    let long = open_full_borrow_strong(k, writable_bool_slot(slot, value), q);
    open writable_bool_slot(slot, value)();
    {
        pred Pre() = 0 < af &*& af < 1 &*& *slot |-> value;
        pred Post() = sync::atomic::ro_bool_content(slot, af, value)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            points_to_limits(slot);
            points_to_bool_to_u8(slot);
            if value {} else {}
            close keep_u8(slot as *u8, 1 - af, if value { 1 } else { 0 });
            std::intrinsics::atomic_align_of_u8();
            div_rem_nonneg(slot as usize, 1);
            std::intrinsics::close_atomic_points_to_m(slot as *u8, (sync::atomic::is_bool_byte)(if value { 1 } else { 0 }));
            open keep_u8(slot as *u8, 1 - af, if value { 1 } else { 0 });
            close sync::atomic::ro_bool_content(slot, af, value)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = 0 < af &*& af < 1;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sync::atomic::ro_bool_content(slot, af, value), long, writable_bool_slot(slot, value))() {
            open Ctx();
            open sync::atomic::ro_bool_content(slot, af, value)();
            std::intrinsics::open_atomic_points_to(slot as *u8);
            if value {} else {}
            merge_fractions points_to::<u8>(slot as *u8, _);
            points_to_u8_to_bool(slot as *u8);
            close writable_bool_slot(slot, value)();
        } {
            close Ctx();
            close_full_borrow_strong(long, writable_bool_slot(slot, value), sync::atomic::ro_bool_content(slot, af, value));
            full_borrow_mono(long, k, sync::atomic::ro_bool_content(slot, af, value));
        }
    }
    full_borrow_into_frac(k, sync::atomic::ro_bool_content(slot, af, value));
    close sync::atomic::ro_bool_borrow(k, slot, af, value);
    leak sync::atomic::ro_bool_borrow(k, slot, af, value);
}

pred_ctor writable_u32_slot(slot: *u32, value: u32)(;) =
    *slot |-> value;

lem open_ro_int_content<T>(f: real, p: *_, af: real, val: T)
    req [f]sync::atomic::ro_int_content::<T>(p, af, val)();
    ens 0 < af &*& af <= 1 &*& [f]std::intrinsics::atomic_points_to::<T>(p as *T, af, (sync::atomic::is_int_val)(val)) &*&
        (if af < 1 { [f * (1 - af)](*(p as *T) |-> val) } else { true });
{
    open [f]sync::atomic::ro_int_content::<T>(p, af, val)();
}

lem close_ro_int_content<T>(f: real, p: *_, af: real, val: T)
    req 0 < af &*& af <= 1 &*& [f]std::intrinsics::atomic_points_to::<T>(p as *T, af, (sync::atomic::is_int_val)(val)) &*&
        (if af < 1 { [f * (1 - af)](*(p as *T) |-> val) } else { true });
    ens [f]sync::atomic::ro_int_content::<T>(p, af, val)();
{
    close [f]sync::atomic::ro_int_content::<T>(p, af, val)();
}

lem prepare_u32_readonly(slot: *u32, k: lifetime_t, af: real, value: u32)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& full_borrow(k, writable_u32_slot(slot, value)) &*&
        slot as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
    ens [q]lifetime_token(k) &*& [_]sync::atomic::ro_int_borrow::<u32>(k, slot, af, value);
{
    let long = open_full_borrow_strong(k, writable_u32_slot(slot, value), q);
    open writable_u32_slot(slot, value)();
    {
        pred Pre() = 0 < af &*& af < 1 &*& *slot |-> value &*&
            slot as usize % std::intrinsics::atomic_align_of::<u32>() == 0;
        pred Post() = (sync::atomic::ro_int_content::<u32>(slot, af, value))();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            points_to_limits(slot);
            close keep_u32(slot, 1 - af, value);
            std::intrinsics::close_atomic_points_to_m(slot, (sync::atomic::is_int_val)(value));
            open keep_u32(slot, 1 - af, value);
            close_ro_int_content::<u32>(1, slot, af, value);
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = 0 < af &*& af < 1;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sync::atomic::ro_int_content::<u32>(slot, af, value), long, writable_u32_slot(slot, value))() {
            open Ctx();
            open_ro_int_content::<u32>(1, slot, af, value);
            std::intrinsics::open_atomic_points_to(slot);
            merge_fractions points_to::<u32>(slot, _);
            close writable_u32_slot(slot, value)();
        } {
            close Ctx();
            close_full_borrow_strong(long, writable_u32_slot(slot, value), sync::atomic::ro_int_content::<u32>(slot, af, value));
            full_borrow_mono(long, k, sync::atomic::ro_int_content::<u32>(slot, af, value));
        }
    }
    full_borrow_into_frac(k, sync::atomic::ro_int_content::<u32>(slot, af, value));
    close sync::atomic::ro_int_borrow::<u32>(k, slot, af, value);
    leak sync::atomic::ro_int_borrow::<u32>(k, slot, af, value);
}

pred_ctor writable_int_slot<T>(slot: *T, value: T)(;) =
    *slot |-> value;

lem prepare_int_readonly<T>(slot: *T, k: lifetime_t, af: real, value: T)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& full_borrow(k, writable_int_slot::<T>(slot, value)) &*&
        slot as usize % std::intrinsics::atomic_align_of::<T>() == 0;
    ens [q]lifetime_token(k) &*& [_]sync::atomic::ro_int_borrow::<T>(k, slot, af, value);
{
    let long = open_full_borrow_strong(k, writable_int_slot::<T>(slot, value), q);
    open writable_int_slot::<T>(slot, value)();
    {
        pred Pre() = 0 < af &*& af < 1 &*& *slot |-> value &*&
            slot as usize % std::intrinsics::atomic_align_of::<T>() == 0;
        pred Post() = sync::atomic::ro_int_content::<T>(slot, af, value)();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            points_to_limits(slot);
            close keep_val::<T>(slot, 1 - af, value);
            std::intrinsics::close_atomic_points_to_m(slot, (sync::atomic::is_int_val)(value));
            open keep_val::<T>(slot, 1 - af, value);
            close sync::atomic::ro_int_content::<T>(slot, af, value)();
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = 0 < af &*& af < 1;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sync::atomic::ro_int_content::<T>(slot, af, value), long, writable_int_slot::<T>(slot, value))() {
            open Ctx();
            open sync::atomic::ro_int_content::<T>(slot, af, value)();
            std::intrinsics::open_atomic_points_to(slot);
            merge_fractions points_to::<T>(slot, _);
            close writable_int_slot::<T>(slot, value)();
        } {
            close Ctx();
            close_full_borrow_strong(long, writable_int_slot::<T>(slot, value), sync::atomic::ro_int_content::<T>(slot, af, value));
            full_borrow_mono(long, k, sync::atomic::ro_int_content::<T>(slot, af, value));
        }
    }
    full_borrow_into_frac(k, sync::atomic::ro_int_content::<T>(slot, af, value));
    close sync::atomic::ro_int_borrow::<T>(k, slot, af, value);
    leak sync::atomic::ro_int_borrow::<T>(k, slot, af, value);
}

lem start_int_readonly<T>(slot: *T, k: lifetime_t, af: real, value: T)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& *slot |-> value &*&
        slot as usize % std::intrinsics::atomic_align_of::<T>() == 0;
    ens [q]lifetime_token(k) &*& [_]sync::atomic::ro_int_borrow::<T>(k, slot, af, value) &*&
        borrow_end_token(k, writable_int_slot::<T>(slot, value));
{
    close writable_int_slot::<T>(slot, value)();
    borrow(k, writable_int_slot::<T>(slot, value));
    prepare_int_readonly::<T>(slot, k, af, value);
}

lem finish_int_readonly<T>(slot: *T, k: lifetime_t, value: T)
    nonghost_callers_only
    req lifetime_token(k) &*& borrow_end_token(k, writable_int_slot::<T>(slot, value));
    ens *slot |-> value;
{
    end_lifetime(k);
    borrow_end(k, writable_int_slot::<T>(slot, value));
    open writable_int_slot::<T>(slot, value)();
}

pred_ctor ro_ptr_thread_content<T>(slot: *_, af: real, val: *T)(;) =
    0 < af &*& af <= 1 &*& std::intrinsics::atomic_points_to::<*T>(slot as **T, af, (sync::atomic::is_ptr_addr)(val)) &*& (if af < 1 { [1 - af](*(slot as **T) |-> val) } else { true });

pred ro_ptr_thread_borrow<T>(k: lifetime_t, slot: **T, af: real, val: *T) = [_]frac_borrow(k, ro_ptr_thread_content::<T>(slot, af, val));

pred_ctor rw_ptr_thread_content<T>(slot: *_)(;) =
    std::intrinsics::atomic_points_to::<*T>(slot as **T, 1, sync::atomic::accepts_pointer);

lem open_ro_ptr_content<P: ?Sized>(f: real, p: *_, af: real, val: *P)
    req [f]sync::atomic::ro_ptr_content::<P>(p, af, val)();
    ens sync::atomic::thin_raw_slot_type::<*P>() == true &*& 0 < af &*& af <= 1 &*&
        [f]std::intrinsics::atomic_points_to::<*P>(p as **P, af, (sync::atomic::is_ptr_addr)(val)) &*&
        (if af < 1 { [f * (1 - af)](*(p as **P) |-> val) } else { true });
{
    open [f]sync::atomic::ro_ptr_content::<P>(p, af, val)();
}

lem close_ro_ptr_content<P: ?Sized>(f: real, p: *_, af: real, val: *P)
    req sync::atomic::thin_raw_slot_type::<*P>() == true &*& 0 < af &*& af <= 1 &*&
        [f]std::intrinsics::atomic_points_to::<*P>(p as **P, af, (sync::atomic::is_ptr_addr)(val)) &*&
        (if af < 1 { [f * (1 - af)](*(p as **P) |-> val) } else { true });
    ens [f]sync::atomic::ro_ptr_content::<P>(p, af, val)();
{
    close [f]sync::atomic::ro_ptr_content::<P>(p, af, val)();
}

lem certify_ro_ptr_borrow<T: ?Sized>(slot: **T, k: lifetime_t, af: real, val: *T)
    nonghost_callers_only
    req [_]ro_ptr_thread_borrow::<T>(k, slot, af, val) &*& sync::atomic::thin_raw_slot_type::<*T>() == true;
    ens [_]sync::atomic::ro_ptr_borrow::<T>(k, slot, af, val);
{
    open ro_ptr_thread_borrow::<T>(k, slot, af, val);
    produce_lem_ptr_chunk implies_frac(ro_ptr_thread_content::<T>(slot, af, val), sync::atomic::ro_ptr_content::<T>(slot, af, val))() {
        open [?f]ro_ptr_thread_content::<T>(slot, af, val)();
        close_ro_ptr_content::<T>(f, slot, af, val);
    } {
        produce_lem_ptr_chunk implies_frac(sync::atomic::ro_ptr_content::<T>(slot, af, val), ro_ptr_thread_content::<T>(slot, af, val))() {
            assert [?f](sync::atomic::ro_ptr_content::<T>(slot, af, val))();
            open_ro_ptr_content::<T>(f, slot, af, val);
            close [f]ro_ptr_thread_content::<T>(slot, af, val)();
        } {
            frac_borrow_implies(k, ro_ptr_thread_content::<T>(slot, af, val), sync::atomic::ro_ptr_content::<T>(slot, af, val));
        }
    }
    close sync::atomic::ro_ptr_borrow::<T>(k, slot, af, val);
    leak sync::atomic::ro_ptr_borrow::<T>(k, slot, af, val);
}

lem uncertify_ro_ptr_borrow<T: ?Sized>(slot: **T, k: lifetime_t, af: real, val: *T)
    nonghost_callers_only
    req [_]sync::atomic::ro_ptr_borrow::<T>(k, slot, af, val) &*& sync::atomic::thin_raw_slot_type::<*T>() == true;
    ens [_]ro_ptr_thread_borrow::<T>(k, slot, af, val);
{
    open sync::atomic::ro_ptr_borrow::<T>(k, slot, af, val);
    produce_lem_ptr_chunk implies_frac(sync::atomic::ro_ptr_content::<T>(slot, af, val), ro_ptr_thread_content::<T>(slot, af, val))() {
        assert [?f](sync::atomic::ro_ptr_content::<T>(slot, af, val))();
        open_ro_ptr_content::<T>(f, slot, af, val);
        close [f]ro_ptr_thread_content::<T>(slot, af, val)();
    } {
        produce_lem_ptr_chunk implies_frac(ro_ptr_thread_content::<T>(slot, af, val), sync::atomic::ro_ptr_content::<T>(slot, af, val))() {
            open [?f]ro_ptr_thread_content::<T>(slot, af, val)();
            close_ro_ptr_content::<T>(f, slot, af, val);
        } {
            frac_borrow_implies(k, sync::atomic::ro_ptr_content::<T>(slot, af, val), ro_ptr_thread_content::<T>(slot, af, val));
        }
    }
    close ro_ptr_thread_borrow::<T>(k, slot, af, val);
    leak ro_ptr_thread_borrow::<T>(k, slot, af, val);
}

pred_ctor writable_ptr_slot<T>(slot: **T, value: *T)(;) =
    *slot |-> value;

lem prepare_ptr_readonly<T: ?Sized>(slot: **T, k: lifetime_t, af: real, value: *T)
    nonghost_callers_only
    req [?q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& full_borrow(k, writable_ptr_slot::<T>(slot, value)) &*&
        slot as usize % std::intrinsics::atomic_align_of::<*T>() == 0 &*& sync::atomic::thin_raw_slot_type::<*T>() == true;
    ens [q]lifetime_token(k) &*& [_]sync::atomic::ro_ptr_borrow::<T>(k, slot, af, value);
{
    let long = open_full_borrow_strong(k, writable_ptr_slot::<T>(slot, value), q);
    open writable_ptr_slot::<T>(slot, value)();
    {
        pred Pre() = 0 < af &*& af < 1 &*& *slot |-> value &*&
            slot as usize % std::intrinsics::atomic_align_of::<*T>() == 0 &*& sync::atomic::thin_raw_slot_type::<*T>() == true;
        pred Post() = (sync::atomic::ro_ptr_content::<T>(slot, af, value))();
        close Pre();
        produce_lem_ptr_chunk atomic_block(Pre, Post)() {
            open Pre();
            points_to_limits(slot);
            close keep_val::<*T>(slot, 1 - af, value);
            std::intrinsics::close_atomic_points_to_m(slot, (sync::atomic::is_ptr_addr)(value));
            open keep_val::<*T>(slot, 1 - af, value);
            close_ro_ptr_content::<T>(1, slot, af, value);
            close Post();
        } { perform_atomically(); }
        open Post();
    }
    {
        pred Ctx() = 0 < af &*& af < 1;
        produce_lem_ptr_chunk full_borrow_convert_strong(Ctx, sync::atomic::ro_ptr_content::<T>(slot, af, value), long, writable_ptr_slot::<T>(slot, value))() {
            open Ctx();
            open_ro_ptr_content::<T>(1, slot, af, value);
            std::intrinsics::open_atomic_points_to(slot);
            merge_fractions points_to::<*T>(slot, _);
            close writable_ptr_slot::<T>(slot, value)();
        } {
            close Ctx();
            close_full_borrow_strong(long, writable_ptr_slot::<T>(slot, value), sync::atomic::ro_ptr_content::<T>(slot, af, value));
            full_borrow_mono(long, k, sync::atomic::ro_ptr_content::<T>(slot, af, value));
        }
    }
    full_borrow_into_frac(k, sync::atomic::ro_ptr_content::<T>(slot, af, value));
    close sync::atomic::ro_ptr_borrow::<T>(k, slot, af, value);
    leak sync::atomic::ro_ptr_borrow::<T>(k, slot, af, value);
}

lem make_bool_cas_guard(af: real, actual: u8, old: u8, new: u8)
    nonghost_callers_only
    req sync::atomic::valid_bool_byte(actual) == true &*& sync::atomic::valid_bool_byte(old) == true &*& sync::atomic::valid_bool_byte(new) == true &*&
        (if af == 1 { new == actual || old != actual } else { old != actual });
    ens sync::atomic::cas_write_guard::<u8>(true, sync::atomic::int_cas_eq, af, (sync::atomic::is_bool_byte)(actual), old, new);
{
    close sync::atomic::u8_cas_eq_model(sync::atomic::int_cas_eq);
    leak sync::atomic::u8_cas_eq_model(sync::atomic::int_cas_eq);
    if af != 1 || new != actual {
        produce_lem_ptr_chunk sync::atomic::cas_implies(
            sync::atomic::cas_hit::<u8>(sync::atomic::int_cas_eq, (sync::atomic::is_bool_byte)(actual), old),
            sync::atomic::cas_never()
        )() {
            open sync::atomic::cas_hit::<u8>(sync::atomic::int_cas_eq, (sync::atomic::is_bool_byte)(actual), old)();
        };
    }
    close sync::atomic::cas_write_guard::<u8>(true, sync::atomic::int_cas_eq, af, (sync::atomic::is_bool_byte)(actual), old, new);
}

lem make_int_cas_guard<T: ?Sized>(af: real, actual: T, old: T, new: T)
    nonghost_callers_only
    req [_](<T>.ro_cas_eq)(sync::atomic::int_cas_eq) &*&
        (if af == 1 { new == actual || old != actual } else { old != actual });
    ens sync::atomic::cas_write_guard::<T>(true, sync::atomic::int_cas_eq, af, (sync::atomic::is_int_val)(actual), old, new);
{
    if af != 1 || new != actual {
        produce_lem_ptr_chunk sync::atomic::cas_implies(
            sync::atomic::cas_hit::<T>(sync::atomic::int_cas_eq, (sync::atomic::is_int_val)(actual), old),
            sync::atomic::cas_never()
        )() {
            open sync::atomic::cas_hit::<T>(sync::atomic::int_cas_eq, (sync::atomic::is_int_val)(actual), old)();
        };
    }
    close sync::atomic::cas_write_guard::<T>(true, sync::atomic::int_cas_eq, af, (sync::atomic::is_int_val)(actual), old, new);
}

lem make_ptr_cas_guard<P: ?Sized>(af: real, actual: *P, old: *P, new: *P)
    nonghost_callers_only
    req if af == 1 { new as usize == actual as usize || old as usize != actual as usize } else { old as usize != actual as usize };
    ens sync::atomic::cas_write_guard::<*P>(true, sync::atomic::ptr_cas_eq, af, (sync::atomic::is_ptr_addr)(actual), old, new);
{
    close sync::atomic::ptr_cas_eq_model::<P>()(sync::atomic::ptr_cas_eq);
    leak sync::atomic::ptr_cas_eq_model::<P>()(sync::atomic::ptr_cas_eq);
    if af != 1 || new as usize != actual as usize {
        produce_lem_ptr_chunk sync::atomic::cas_implies(
            sync::atomic::cas_hit::<*P>(sync::atomic::ptr_cas_eq, (sync::atomic::is_ptr_addr)(actual), old),
            sync::atomic::cas_never()
        )() {
            open sync::atomic::cas_hit::<*P>(sync::atomic::ptr_cas_eq, (sync::atomic::is_ptr_addr)(actual), old)();
        };
    }
    close sync::atomic::cas_write_guard::<*P>(true, sync::atomic::ptr_cas_eq, af, (sync::atomic::is_ptr_addr)(actual), old, new);
}

pred ro_int_plain_tok<T>(p: *T, k: lifetime_t, q: real, af: real, val: T, f: real) =
    0 < af &*& af < 1 &*& [f]std::intrinsics::atomic_points_to::<T>(p, af, (sync::atomic::is_int_val)(val)) &*&
    close_frac_borrow_token(f, sync::atomic::ro_int_content::<T>(p, af, val), q, k);

lem open_ro_int_plain<T>(p: *T, k: lifetime_t, q: real, af: real, val: T)
    nonghost_callers_only
    req [q]lifetime_token(k) &*& 0 < af &*& af < 1 &*& [_]sync::atomic::ro_int_borrow::<T>(k, p, af, val);
    ens ro_int_plain_tok::<T>(p, k, q, af, val, ?f) &*& [f * (1 - af)](*p |-> val);
{
    open sync::atomic::ro_int_borrow::<T>(k, p, af, val);
    let f = open_frac_borrow(k, sync::atomic::ro_int_content::<T>(p, af, val), q);
    open [f]sync::atomic::ro_int_content::<T>(p, af, val)();
    close ro_int_plain_tok::<T>(p, k, q, af, val, f);
}

lem close_ro_int_plain<T>(p: *T, k: lifetime_t, q: real, af: real, val: T)
    nonghost_callers_only
    req ro_int_plain_tok::<T>(p, k, q, af, val, ?f) &*& [f * (1 - af)](*p |-> val);
    ens [q]lifetime_token(k);
{
    open ro_int_plain_tok::<T>(p, k, q, af, val, f);
    close [f]sync::atomic::ro_int_content::<T>(p, af, val)();
    close_frac_borrow(f, sync::atomic::ro_int_content::<T>(p, af, val));
}
@*/

unsafe fn ro_bool_from_ptr<'a>(ptr: *mut bool) -> &'a AtomicBool
//@ req [?q]lifetime_token('a) &*& [_]sync::atomic::ro_bool_borrow('a, ptr, ?af, ?val) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]sync::atomic::ro_bool_borrow('a, ref_origin(result), af, val) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as pointer == ptr as pointer;
//@ on_unwind_ens false;
{
    let view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(ptr) };
    view
}

unsafe fn ro_bool_load(receiver: &AtomicBool, order: Ordering) -> bool
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_bool_borrow(k, ref_origin(receiver), ?af, ?val) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_bool_borrow(k, ref_origin(receiver), af, val);
    //@ close sync::atomic::ro_content_borrow::<bool>(k, receiver, af, val);
    //@ leak sync::atomic::ro_content_borrow::<bool>(k, receiver, af, val);
    //@ close sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<bool>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.load(order)
}

unsafe fn ro_bool_store(receiver: &AtomicBool, val: bool, order: Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::rw_bool_content(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ let f = open_frac_borrow(k, sync::atomic::rw_bool_content(ref_origin(receiver)), q/2);
    //@ open [f]sync::atomic::rw_bool_content(ref_origin(receiver))();
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u8, true, f, 1, sync::atomic::valid_bool_byte);
    //@ if val {} else {}
    unsafe {
        atomic_store::<_, /* VOLATILE */ false>(receiver.as_ptr().cast::<u8>(), val as u8, order);
    }
    //@ close [f]sync::atomic::rw_bool_content(ref_origin(receiver))();
    //@ close_frac_borrow(f, sync::atomic::rw_bool_content(ref_origin(receiver)));
}

unsafe fn ro_bool_compare_exchange(
    receiver: &AtomicBool,
    current: bool,
    new: bool,
    success: Ordering,
    failure: Ordering,
) -> Result<bool, bool>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_bool_borrow(k, ref_origin(receiver), ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<bool, bool>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual &*& v != current };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_bool_borrow(k, ref_origin(receiver), af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_bool_content(ref_origin(receiver), af, actual), q/2);
    //@ open [f]sync::atomic::ro_bool_content(ref_origin(receiver), af, actual)();
    //@ if actual {} else {}
    //@ if current {} else {}
    //@ if new {} else {}
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u8, true, f, af, (sync::atomic::is_bool_byte)(if actual { 1 } else { 0 }));
    //@ make_bool_cas_guard(af, if actual { 1 } else { 0 }, if current { 1 } else { 0 }, if new { 1 } else { 0 });
    let raw = unsafe {
        atomic_compare_exchange(receiver.as_ptr().cast::<u8>(), current as u8, new as u8, success, failure)
    };
    //@ close [f]sync::atomic::ro_bool_content(ref_origin(receiver), af, actual)();
    //@ close_frac_borrow(f, sync::atomic::ro_bool_content(ref_origin(receiver), af, actual));
    //@ open result::Result_own::<u8, u8>(currentThread, raw);
    /*@ match raw {
        Result::Ok(v) => {
            open u8_own(currentThread, v);
            close bool_own(currentThread, v != 0);
            close result::Result_own::<bool, bool>(currentThread, result::Result::Ok(v != 0));
        }
        Result::Err(v) => {
            open u8_own(currentThread, v);
            close bool_own(currentThread, v != 0);
            close result::Result_own::<bool, bool>(currentThread, result::Result::Err(v != 0));
        }
    } @*/
    match raw {
        Ok(x) => Ok(x != 0),
        Err(x) => Err(x != 0),
    }
}

unsafe fn ro_bool_compare_exchange_weak(
    receiver: &AtomicBool,
    current: bool,
    new: bool,
    success: Ordering,
    failure: Ordering,
) -> Result<bool, bool>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_bool_borrow(k, ref_origin(receiver), ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<bool, bool>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_bool_borrow(k, ref_origin(receiver), af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_bool_content(ref_origin(receiver), af, actual), q/2);
    //@ open [f]sync::atomic::ro_bool_content(ref_origin(receiver), af, actual)();
    //@ if actual {} else {}
    //@ if current {} else {}
    //@ if new {} else {}
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u8, true, f, af, (sync::atomic::is_bool_byte)(if actual { 1 } else { 0 }));
    //@ make_bool_cas_guard(af, if actual { 1 } else { 0 }, if current { 1 } else { 0 }, if new { 1 } else { 0 });
    let raw = unsafe {
        atomic_compare_exchange_weak(receiver.as_ptr().cast::<u8>(), current as u8, new as u8, success, failure)
    };
    //@ close [f]sync::atomic::ro_bool_content(ref_origin(receiver), af, actual)();
    //@ close_frac_borrow(f, sync::atomic::ro_bool_content(ref_origin(receiver), af, actual));
    //@ open result::Result_own::<u8, u8>(currentThread, raw);
    /*@ match raw {
        Result::Ok(v) => {
            open u8_own(currentThread, v);
            close bool_own(currentThread, v != 0);
            close result::Result_own::<bool, bool>(currentThread, result::Result::Ok(v != 0));
        }
        Result::Err(v) => {
            open u8_own(currentThread, v);
            close bool_own(currentThread, v != 0);
            close result::Result_own::<bool, bool>(currentThread, result::Result::Err(v != 0));
        }
    } @*/
    match raw {
        Ok(x) => Ok(x != 0),
        Err(x) => Err(x != 0),
    }
}

unsafe fn ro_u32_from_ptr<'a>(ptr: *mut u32) -> &'a AtomicU32
//@ req [?q]lifetime_token('a) &*& [_]sync::atomic::ro_int_borrow::<u32>('a, ptr, ?af, ?val) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]sync::atomic::ro_int_borrow::<u32>('a, ref_origin(result) as *u32, af, val) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as *_ == ptr as *_;
//@ on_unwind_ens false;
{
    let view = unsafe { AtomicU32::from_ptr/*@::<'a>@*/(ptr) };
    view
}

unsafe fn ro_u32_load(receiver: &AtomicU32, order: Ordering) -> u32
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_int_borrow::<u32>(k, ref_origin(receiver) as *u32, ?af, ?val) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_int_borrow::<u32>(k, ref_origin(receiver) as *u32, af, val);
    //@ close sync::atomic::ro_content_borrow::<u32>(k, receiver, af, val);
    //@ leak sync::atomic::ro_content_borrow::<u32>(k, receiver, af, val);
    //@ close sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<u32>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.load(order)
}

unsafe fn ro_u32_store(receiver: &AtomicU32, val: u32, order: Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::rw_int_content::<u32>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ let f = open_frac_borrow(k, sync::atomic::rw_int_content::<u32>(ref_origin(receiver)), q/2);
    //@ open [f]sync::atomic::rw_int_content::<u32>(ref_origin(receiver))();
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u32, true, f, 1, sync::atomic::accepts_int);
    unsafe {
        atomic_store::<_, /* VOLATILE */ false>(receiver.as_ptr(), val, order);
    }
    //@ close [f]sync::atomic::rw_int_content::<u32>(ref_origin(receiver))();
    //@ close_frac_borrow(f, sync::atomic::rw_int_content::<u32>(ref_origin(receiver)));
}

unsafe fn ro_u32_compare_exchange(
    receiver: &AtomicU32,
    current: u32,
    new: u32,
    success: Ordering,
    failure: Ordering,
) -> Result<u32, u32>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_int_borrow::<u32>(k, ref_origin(receiver) as *u32, ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<u32, u32>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual &*& v != current };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_int_borrow::<u32>(k, ref_origin(receiver) as *u32, af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_int_content::<u32>(ref_origin(receiver), af, actual), q/2);
    //@ open_ro_int_content::<u32>(f, ref_origin(receiver), af, actual);
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u32, true, f, af, (sync::atomic::is_int_val)(actual));
    //@ close sync::atomic::u32_cas_eq_model(sync::atomic::int_cas_eq);
    //@ leak sync::atomic::u32_cas_eq_model(sync::atomic::int_cas_eq);
    //@ make_int_cas_guard::<u32>(af, actual, current, new);
    let out = unsafe {
        atomic_compare_exchange(receiver.as_ptr(), current, new, success, failure)
    };
    //@ close_ro_int_content::<u32>(f, ref_origin(receiver), af, actual);
    //@ close_frac_borrow(f, sync::atomic::ro_int_content::<u32>(ref_origin(receiver), af, actual));
    out
}

unsafe fn ro_u32_compare_exchange_weak(
    receiver: &AtomicU32,
    current: u32,
    new: u32,
    success: Ordering,
    failure: Ordering,
) -> Result<u32, u32>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_int_borrow::<u32>(k, ref_origin(receiver) as *u32, ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<u32, u32>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_int_borrow::<u32>(k, ref_origin(receiver) as *u32, af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_int_content::<u32>(ref_origin(receiver), af, actual), q/2);
    //@ open_ro_int_content::<u32>(f, ref_origin(receiver), af, actual);
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *u32, true, f, af, (sync::atomic::is_int_val)(actual));
    //@ close sync::atomic::u32_cas_eq_model(sync::atomic::int_cas_eq);
    //@ leak sync::atomic::u32_cas_eq_model(sync::atomic::int_cas_eq);
    //@ make_int_cas_guard::<u32>(af, actual, current, new);
    let out = unsafe {
        atomic_compare_exchange_weak(receiver.as_ptr(), current, new, success, failure)
    };
    //@ close_ro_int_content::<u32>(f, ref_origin(receiver), af, actual);
    //@ close_frac_borrow(f, sync::atomic::ro_int_content::<u32>(ref_origin(receiver), af, actual));
    out
}

unsafe fn ro_i64_from_ptr<'a>(ptr: *mut i64) -> &'a AtomicI64
//@ req [?q]lifetime_token('a) &*& [_]sync::atomic::ro_int_borrow::<i64>('a, ptr, ?af, ?val) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]sync::atomic::ro_int_borrow::<i64>('a, ref_origin(result) as *i64, af, val) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as *_ == ptr as *_;
//@ on_unwind_ens false;
{
    let view = unsafe { AtomicI64::from_ptr/*@::<'a>@*/(ptr) };
    view
}

unsafe fn ro_i64_load(receiver: &AtomicI64, order: Ordering) -> i64
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_int_borrow::<i64>(k, ref_origin(receiver) as *i64, ?af, ?val) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_int_borrow::<i64>(k, ref_origin(receiver) as *i64, af, val);
    //@ close sync::atomic::ro_content_borrow::<i64>(k, receiver, af, val);
    //@ leak sync::atomic::ro_content_borrow::<i64>(k, receiver, af, val);
    //@ close sync::atomic::Atomic_share::<i64>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<i64>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.load(order)
}

unsafe fn ro_i64_store(receiver: &AtomicI64, val: i64, order: Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::rw_int_content::<i64>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ let f = open_frac_borrow(k, sync::atomic::rw_int_content::<i64>(ref_origin(receiver)), q/2);
    //@ open [f]sync::atomic::rw_int_content::<i64>(ref_origin(receiver))();
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *i64, true, f, 1, sync::atomic::accepts_int);
    unsafe {
        atomic_store::<_, /* VOLATILE */ false>(receiver.as_ptr(), val, order);
    }
    //@ close [f]sync::atomic::rw_int_content::<i64>(ref_origin(receiver))();
    //@ close_frac_borrow(f, sync::atomic::rw_int_content::<i64>(ref_origin(receiver)));
}

unsafe fn ro_i64_compare_exchange(
    receiver: &AtomicI64,
    current: i64,
    new: i64,
    success: Ordering,
    failure: Ordering,
) -> Result<i64, i64>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_int_borrow::<i64>(k, ref_origin(receiver) as *i64, ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<i64, i64>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual &*& v != current };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_int_borrow::<i64>(k, ref_origin(receiver) as *i64, af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_int_content::<i64>(ref_origin(receiver), af, actual), q/2);
    //@ open_ro_int_content::<i64>(f, ref_origin(receiver), af, actual);
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *i64, true, f, af, (sync::atomic::is_int_val)(actual));
    //@ close sync::atomic::i64_cas_eq_model(sync::atomic::int_cas_eq);
    //@ leak sync::atomic::i64_cas_eq_model(sync::atomic::int_cas_eq);
    //@ make_int_cas_guard::<i64>(af, actual, current, new);
    let out = unsafe {
        atomic_compare_exchange(receiver.as_ptr(), current, new, success, failure)
    };
    //@ close_ro_int_content::<i64>(f, ref_origin(receiver), af, actual);
    //@ close_frac_borrow(f, sync::atomic::ro_int_content::<i64>(ref_origin(receiver), af, actual));
    out
}

unsafe fn ro_i64_compare_exchange_weak(
    receiver: &AtomicI64,
    current: i64,
    new: i64,
    success: Ordering,
    failure: Ordering,
) -> Result<i64, i64>
//@ req [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_int_borrow::<i64>(k, ref_origin(receiver) as *i64, ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<i64, i64>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_int_borrow::<i64>(k, ref_origin(receiver) as *i64, af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_int_content::<i64>(ref_origin(receiver), af, actual), q/2);
    //@ open_ro_int_content::<i64>(f, ref_origin(receiver), af, actual);
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as *i64, true, f, af, (sync::atomic::is_int_val)(actual));
    //@ close sync::atomic::i64_cas_eq_model(sync::atomic::int_cas_eq);
    //@ leak sync::atomic::i64_cas_eq_model(sync::atomic::int_cas_eq);
    //@ make_int_cas_guard::<i64>(af, actual, current, new);
    let out = unsafe {
        atomic_compare_exchange_weak(receiver.as_ptr(), current, new, success, failure)
    };
    //@ close_ro_int_content::<i64>(f, ref_origin(receiver), af, actual);
    //@ close_frac_borrow(f, sync::atomic::ro_int_content::<i64>(ref_origin(receiver), af, actual));
    out
}

unsafe fn ro_ptr_from_ptr<'a, T>(ptr: *mut *mut T) -> &'a AtomicPtr<T>
//@ req [?q]lifetime_token('a) &*& [_]ro_ptr_thread_borrow::<T>('a, ptr, ?af, ?val) &*& ref_origin(ptr) == ptr;
//@ ens [q]lifetime_token('a) &*& [_]ro_ptr_thread_borrow::<T>('a, ref_origin(result) as **T, af, val) &*& [_]frac_borrow('a, ref_initialized_(result)) &*& ref_origin(result) as pointer == ptr as pointer;
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(ptr) };
    //@ certify_ro_ptr_borrow::<T>(ptr, 'a, af, val);
    let view = unsafe { AtomicPtr::<T>::from_ptr/*@::<_, 'a>@*/(ptr) };
    //@ uncertify_ro_ptr_borrow::<T>(ref_origin(view) as **T, 'a, af, val);
    view
}

unsafe fn ro_ptr_load<T>(receiver: &AtomicPtr<T>, order: Ordering) -> *mut T
//@ req [?q]lifetime_token(?k) &*& [_]ro_ptr_thread_borrow::<T>(k, ref_origin(receiver) as **T, ?af, ?val) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Release &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(receiver as *const AtomicPtr<T> as *mut *mut T) };
    //@ certify_ro_ptr_borrow::<T>(ref_origin(receiver) as **T, k, af, val);
    //@ open sync::atomic::ro_ptr_borrow::<T>(k, ref_origin(receiver) as **T, af, val);
    //@ close sync::atomic::ro_content_borrow::<*T>(k, receiver, af, val);
    //@ leak sync::atomic::ro_content_borrow::<*T>(k, receiver, af, val);
    //@ close sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ leak sync::atomic::Atomic_share::<*T>(k, currentThread, receiver);
    //@ close sync::atomic::Ordering_own(currentThread, order);
    receiver.load(order)
}

unsafe fn ro_ptr_store<T>(receiver: &AtomicPtr<T>, val: *mut T, order: Ordering)
//@ req [?q]lifetime_token(?k) &*& [_]frac_borrow(k, rw_ptr_thread_content::<T>(ref_origin(receiver))) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(val as *mut *mut T) };
    //@ let f = open_frac_borrow(k, rw_ptr_thread_content::<T>(ref_origin(receiver)), q/2);
    //@ open [f]rw_ptr_thread_content::<T>(ref_origin(receiver))();
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as **T, true, f, 1, sync::atomic::accepts_pointer);
    unsafe {
        atomic_store::<_, /* VOLATILE */ false>(receiver.as_ptr(), val, order);
    }
    //@ close [f]rw_ptr_thread_content::<T>(ref_origin(receiver))();
    //@ close_frac_borrow(f, rw_ptr_thread_content::<T>(ref_origin(receiver)));
}

unsafe fn ro_ptr_compare_exchange<T>(
    receiver: &AtomicPtr<T>,
    current: *mut T,
    new: *mut T,
    success: Ordering,
    failure: Ordering,
) -> Result<*mut T, *mut T>
//@ req [?q]lifetime_token(?k) &*& [_]ro_ptr_thread_borrow::<T>(k, ref_origin(receiver) as **T, ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new as usize == actual as usize || current as usize != actual as usize } else { current as usize != actual as usize }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<*T, *T>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v as usize == actual as usize &*& v as usize == current as usize, Result::Err(v) => v as usize == actual as usize &*& v as usize != current as usize };
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(current as *mut *mut T) };
    //@ open ro_ptr_thread_borrow::<T>(k, ref_origin(receiver) as **T, af, actual);
    //@ let f = open_frac_borrow(k, ro_ptr_thread_content::<T>(ref_origin(receiver), af, actual), q/2);
    //@ open [f]ro_ptr_thread_content::<T>(ref_origin(receiver), af, actual)();
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as **T, true, f, af, (sync::atomic::is_ptr_addr)(actual));
    //@ make_ptr_cas_guard::<T>(af, actual, current, new);
    let out = unsafe {
        atomic_compare_exchange(receiver.as_ptr(), current, new, success, failure)
    };
    //@ close [f]ro_ptr_thread_content::<T>(ref_origin(receiver), af, actual)();
    //@ close_frac_borrow(f, ro_ptr_thread_content::<T>(ref_origin(receiver), af, actual));
    out
}

unsafe fn ro_ptr_compare_exchange_weak<T>(
    receiver: &AtomicPtr<T>,
    current: *mut T,
    new: *mut T,
    success: Ordering,
    failure: Ordering,
) -> Result<*mut T, *mut T>
//@ req [?q]lifetime_token(?k) &*& [_]ro_ptr_thread_borrow::<T>(k, ref_origin(receiver) as **T, ?af, ?actual) &*& [_]frac_borrow(k, ref_initialized_(receiver)) &*& (if af == 1 { new as usize == actual as usize || current as usize != actual as usize } else { current as usize != actual as usize }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<*T, *T>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v as usize == actual as usize &*& v as usize == current as usize, Result::Err(v) => v as usize == actual as usize };
//@ on_unwind_ens false;
{
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(current as *mut *mut T) };
    //@ open ro_ptr_thread_borrow::<T>(k, ref_origin(receiver) as **T, af, actual);
    //@ let f = open_frac_borrow(k, ro_ptr_thread_content::<T>(ref_origin(receiver), af, actual), q/2);
    //@ open [f]ro_ptr_thread_content::<T>(ref_origin(receiver), af, actual)();
    //@ close sync::atomic::ordering_access(ref_origin(receiver) as **T, true, f, af, (sync::atomic::is_ptr_addr)(actual));
    //@ make_ptr_cas_guard::<T>(af, actual, current, new);
    let out = unsafe {
        atomic_compare_exchange_weak(receiver.as_ptr(), current, new, success, failure)
    };
    //@ close [f]ro_ptr_thread_content::<T>(ref_origin(receiver), af, actual)();
    //@ close_frac_borrow(f, ro_ptr_thread_content::<T>(ref_origin(receiver), af, actual));
    out
}

// Generic integer read-only store/CAS helpers exercised across all 10/12 integer atomic types.
unsafe fn ro_int_store<T: Copy>(slot: *mut T, val: T, order: Ordering)
//@ req sync::atomic::ro_integer_type(typeid(T)) == true &*& [?q]lifetime_token(?k) &*& [_]frac_borrow(k, sync::atomic::rw_int_content::<T>(slot)) &*& order != sync::atomic::Ordering::Acquire &*& order != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k);
//@ on_unwind_ens false;
{
    //@ let f = open_frac_borrow(k, sync::atomic::rw_int_content::<T>(slot), q/2);
    //@ open [f]sync::atomic::rw_int_content::<T>(slot)();
    //@ close sync::atomic::ordering_access(slot, true, f, 1, sync::atomic::accepts_int);
    unsafe {
        atomic_store::<_, /* VOLATILE */ false>(slot, val, order);
    }
    //@ close [f]sync::atomic::rw_int_content::<T>(slot)();
    //@ close_frac_borrow(f, sync::atomic::rw_int_content::<T>(slot));
}

unsafe fn ro_int_compare_exchange<T: Copy>(
    slot: *mut T,
    current: T,
    new: T,
    success: Ordering,
    failure: Ordering,
) -> Result<T, T>
//@ req sync::atomic::ro_integer_type(typeid(T)) == true &*& [_](<T>.ro_cas_eq)(sync::atomic::int_cas_eq) &*& [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_int_borrow::<T>(k, slot, ?af, ?actual) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<T, T>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual &*& v != current };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_int_borrow::<T>(k, slot, af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_int_content::<T>(slot, af, actual), q/2);
    //@ open [f]sync::atomic::ro_int_content::<T>(slot, af, actual)();
    //@ close sync::atomic::ordering_access(slot, true, f, af, (sync::atomic::is_int_val)(actual));
    //@ make_int_cas_guard::<T>(af, actual, current, new);
    let out = unsafe {
        atomic_compare_exchange(slot, current, new, success, failure)
    };
    //@ close [f]sync::atomic::ro_int_content::<T>(slot, af, actual)();
    //@ close_frac_borrow(f, sync::atomic::ro_int_content::<T>(slot, af, actual));
    out
}

unsafe fn ro_int_compare_exchange_weak<T: Copy>(
    slot: *mut T,
    current: T,
    new: T,
    success: Ordering,
    failure: Ordering,
) -> Result<T, T>
//@ req sync::atomic::ro_integer_type(typeid(T)) == true &*& [_](<T>.ro_cas_eq)(sync::atomic::int_cas_eq) &*& [?q]lifetime_token(?k) &*& [_]sync::atomic::ro_int_borrow::<T>(k, slot, ?af, ?actual) &*& (if af == 1 { new == actual || current != actual } else { current != actual }) &*& failure != sync::atomic::Ordering::Release &*& failure != sync::atomic::Ordering::AcqRel;
//@ ens [q]lifetime_token(k) &*& result::Result_own::<T, T>(currentThread, result) &*& match result { Result::Ok(v) => af == 1 &*& v == actual &*& v == current, Result::Err(v) => v == actual };
//@ on_unwind_ens false;
{
    //@ open sync::atomic::ro_int_borrow::<T>(k, slot, af, actual);
    //@ let f = open_frac_borrow(k, sync::atomic::ro_int_content::<T>(slot, af, actual), q/2);
    //@ open [f]sync::atomic::ro_int_content::<T>(slot, af, actual)();
    //@ close sync::atomic::ordering_access(slot, true, f, af, (sync::atomic::is_int_val)(actual));
    //@ make_int_cas_guard::<T>(af, actual, current, new);
    let out = unsafe {
        atomic_compare_exchange_weak(slot, current, new, success, failure)
    };
    //@ close [f]sync::atomic::ro_int_content::<T>(slot, af, actual)();
    //@ close_frac_borrow(f, sync::atomic::ro_int_content::<T>(slot, af, actual));
    out
}

unsafe fn ro_bool_local_round_trip(initial: bool, next: bool, after: bool) -> (bool, bool)
//@ req true;
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close writable_bool_slot(p, initial)();
    //@ let k = begin_lifetime();
    //@ borrow(k, writable_bool_slot(p, initial));
    //@ prepare_bool_readonly(p, k, 1/2, initial);
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicBool::from_ptr/*@::<'a>@*/(p) };
        // CH7_RO_BOOL_LIVE
        //@ open sync::atomic::ro_bool_borrow(k, p, 1/2, initial);
        //@ let fp = open_frac_borrow(k, sync::atomic::ro_bool_content(p, 1/2, initial), 1/4);
        //@ open [fp]sync::atomic::ro_bool_content(p, 1/2, initial)();
        //@ if initial {} else {}
        plain = unsafe { *p.cast::<u8>() != 0 };
        //@ close [fp]sync::atomic::ro_bool_content(p, 1/2, initial)();
        //@ close_frac_borrow(fp, sync::atomic::ro_bool_content(p, 1/2, initial));
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        let strong = unsafe { ro_bool_compare_exchange(view, !initial, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<bool, bool>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open bool_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_bool_compare_exchange_weak(view, !initial, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<bool, bool>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open bool_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, writable_bool_slot(p, initial));
    //@ open writable_bool_slot(p, initial)();
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_u32_local_round_trip(initial: u32, next: u32, after: u32) -> (u32, u32)
//@ req std::intrinsics::atomic_align_of::<u32>() == std::mem::align_of::<u32>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close writable_u32_slot(p, initial)();
    //@ let k = begin_lifetime();
    //@ borrow(k, writable_u32_slot(p, initial));
    //@ prepare_u32_readonly(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU32::from_ptr/*@::<'a>@*/(p) };
        // CH7_RO_U32_LIVE
        //@ open_ro_int_plain::<u32>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<u32>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        let strong = unsafe { ro_u32_compare_exchange(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u32, u32>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open u32_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_u32_compare_exchange_weak(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u32, u32>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open u32_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, writable_u32_slot(p, initial));
    //@ open writable_u32_slot(p, initial)();
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_i8_local_round_trip(initial: i8, next: i8, after: i8) -> (i8, i8)
//@ req std::intrinsics::atomic_align_of::<i8>() == std::mem::align_of::<i8>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<i8>(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicI8::from_ptr/*@::<'a>@*/(p) };
        // CH7_RO_I8_LIVE
        //@ open_ro_int_plain::<i8>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<i8>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        //@ close sync::atomic::i8_cas_eq_model(sync::atomic::int_cas_eq);
        //@ leak sync::atomic::i8_cas_eq_model(sync::atomic::int_cas_eq);
        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<i8, i8>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open i8_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_int_compare_exchange_weak(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<i8, i8>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open i8_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ finish_int_readonly::<i8>(p, k, initial);
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_u8_local_round_trip(initial: u8, next: u8, after: u8) -> (u8, u8)
//@ req std::intrinsics::atomic_align_of::<u8>() == std::mem::align_of::<u8>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<u8>(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU8::from_ptr/*@::<'a>@*/(p) };
        //@ open_ro_int_plain::<u8>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<u8>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        //@ close sync::atomic::u8_cas_eq_model(sync::atomic::int_cas_eq);
        //@ leak sync::atomic::u8_cas_eq_model(sync::atomic::int_cas_eq);
        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u8, u8>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open u8_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_int_compare_exchange_weak(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u8, u8>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open u8_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ finish_int_readonly::<u8>(p, k, initial);
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_i16_local_round_trip(initial: i16, next: i16, after: i16) -> (i16, i16)
//@ req std::intrinsics::atomic_align_of::<i16>() == std::mem::align_of::<i16>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<i16>(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicI16::from_ptr/*@::<'a>@*/(p) };
        //@ open_ro_int_plain::<i16>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<i16>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        //@ close sync::atomic::i16_cas_eq_model(sync::atomic::int_cas_eq);
        //@ leak sync::atomic::i16_cas_eq_model(sync::atomic::int_cas_eq);
        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<i16, i16>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open i16_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_int_compare_exchange_weak(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<i16, i16>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open i16_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ finish_int_readonly::<i16>(p, k, initial);
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_u16_local_round_trip(initial: u16, next: u16, after: u16) -> (u16, u16)
//@ req std::intrinsics::atomic_align_of::<u16>() == std::mem::align_of::<u16>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<u16>(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU16::from_ptr/*@::<'a>@*/(p) };
        //@ open_ro_int_plain::<u16>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<u16>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        //@ close sync::atomic::u16_cas_eq_model(sync::atomic::int_cas_eq);
        //@ leak sync::atomic::u16_cas_eq_model(sync::atomic::int_cas_eq);
        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u16, u16>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open u16_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_int_compare_exchange_weak(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u16, u16>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open u16_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ finish_int_readonly::<u16>(p, k, initial);
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_i32_local_round_trip(initial: i32, next: i32, after: i32) -> (i32, i32)
//@ req std::intrinsics::atomic_align_of::<i32>() == std::mem::align_of::<i32>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<i32>(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicI32::from_ptr/*@::<'a>@*/(p) };
        //@ open_ro_int_plain::<i32>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<i32>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        //@ close sync::atomic::i32_cas_eq_model(sync::atomic::int_cas_eq);
        //@ leak sync::atomic::i32_cas_eq_model(sync::atomic::int_cas_eq);
        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<i32, i32>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open i32_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_int_compare_exchange_weak(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<i32, i32>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open i32_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ finish_int_readonly::<i32>(p, k, initial);
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_i64_local_round_trip(initial: i64, next: i64, after: i64) -> (i64, i64)
//@ req std::intrinsics::atomic_align_of::<i64>() == std::mem::align_of::<i64>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<i64>(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicI64::from_ptr/*@::<'a>@*/(p) };
        // CH7_RO_I64_LIVE
        //@ open_ro_int_plain::<i64>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<i64>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        let strong = unsafe { ro_i64_compare_exchange(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<i64, i64>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open i64_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_i64_compare_exchange_weak(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<i64, i64>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open i64_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ finish_int_readonly::<i64>(p, k, initial);
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_u64_local_round_trip(initial: u64, next: u64, after: u64) -> (u64, u64)
//@ req std::intrinsics::atomic_align_of::<u64>() == std::mem::align_of::<u64>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<u64>(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU64::from_ptr/*@::<'a>@*/(p) };
        //@ open_ro_int_plain::<u64>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<u64>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        //@ close sync::atomic::u64_cas_eq_model(sync::atomic::int_cas_eq);
        //@ leak sync::atomic::u64_cas_eq_model(sync::atomic::int_cas_eq);
        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u64, u64>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open u64_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_int_compare_exchange_weak(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u64, u64>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open u64_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ finish_int_readonly::<u64>(p, k, initial);
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_isize_local_round_trip(initial: isize, next: isize, after: isize) -> (isize, isize)
//@ req std::intrinsics::atomic_align_of::<isize>() == std::mem::align_of::<isize>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<isize>(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicIsize::from_ptr/*@::<'a>@*/(p) };
        //@ open_ro_int_plain::<isize>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<isize>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        //@ close sync::atomic::isize_cas_eq_model(sync::atomic::int_cas_eq);
        //@ leak sync::atomic::isize_cas_eq_model(sync::atomic::int_cas_eq);
        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<isize, isize>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open isize_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_int_compare_exchange_weak(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<isize, isize>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open isize_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ finish_int_readonly::<isize>(p, k, initial);
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_usize_local_round_trip(initial: usize, next: usize, after: usize) -> (usize, usize)
//@ req std::intrinsics::atomic_align_of::<usize>() == std::mem::align_of::<usize>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<usize>(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicUsize::from_ptr/*@::<'a>@*/(p) };
        //@ open_ro_int_plain::<usize>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<usize>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        //@ close sync::atomic::usize_cas_eq_model(sync::atomic::int_cas_eq);
        //@ leak sync::atomic::usize_cas_eq_model(sync::atomic::int_cas_eq);
        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<usize, usize>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open usize_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_int_compare_exchange_weak(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<usize, usize>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open usize_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ finish_int_readonly::<usize>(p, k, initial);
    unsafe { *p = after };
    (plain, unsafe { *p })
}

// (128-bit integer round-trip witnesses are appended from readonly-128.rs on aarch64.)

unsafe fn ro_ptr_local_round_trip<T>(initial: *mut T, mismatch: *mut T, next: *mut T, after: *mut T) -> (*mut T, *mut T)
//@ req std::intrinsics::atomic_align_of::<*T>() == std::mem::align_of::<*T>() &*& mismatch as usize != initial as usize;
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    unsafe { crate::intrinsics::ch7_pointer_shape::<T, *mut T, ()>(p) };
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ close writable_ptr_slot::<T>(p, initial)();
    //@ let k = begin_lifetime();
    //@ borrow(k, writable_ptr_slot::<T>(p, initial));
    //@ prepare_ptr_readonly::<T>(p, k, 1/2, initial);
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicPtr::<T>::from_ptr/*@::<_, 'a>@*/(p) };
        // CH7_RO_PTR_LIVE
        //@ open sync::atomic::ro_ptr_borrow::<T>(k, p, 1/2, initial);
        //@ let fp = open_frac_borrow(k, sync::atomic::ro_ptr_content::<T>(p, 1/2, initial), 1/4);
        //@ open_ro_ptr_content::<T>(fp, p, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_ptr_content::<T>(fp, p, 1/2, initial);
        //@ close_frac_borrow(fp, sync::atomic::ro_ptr_content::<T>(p, 1/2, initial));
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        //@ uncertify_ro_ptr_borrow::<T>(p, k, 1/2, initial);
        let strong = unsafe { ro_ptr_compare_exchange(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<*T, *T>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open raw_ptr_own::<T>()(currentThread, v); assert v as usize == initial as usize; } } @*/
        let weak = unsafe { ro_ptr_compare_exchange_weak(view, mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<*T, *T>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open raw_ptr_own::<T>()(currentThread, v); assert v as usize == initial as usize; } } @*/
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, writable_ptr_slot::<T>(p, initial));
    //@ open writable_ptr_slot::<T>(p, initial)();
    unsafe { *p = after };
    (plain, unsafe { *p })
}

/*@
fix ro_ptr_layout<T>(payload: *T) -> bool {
    std::intrinsics::atomic_align_of::<*T>() == std::mem::align_of::<*T>()
}
@*/

macro_rules! ro_ptr_size_case {
    ($name:ident, $pointee:ty, $size:literal) => {
        const _: () = {
            assert!(crate::mem::size_of::<$pointee>() == $size);
            assert!(crate::mem::size_of::<*mut $pointee>() == crate::mem::size_of::<usize>());
        };
        unsafe fn $name(initial: *mut $pointee, mismatch: *mut $pointee, next: *mut $pointee, after: *mut $pointee) -> (*mut $pointee, *mut $pointee)
        //@ req ro_ptr_layout(initial) == true &*& mismatch as usize != initial as usize;
        //@ ens result.0 == initial &*& result.1 == after;
        //@ on_unwind_ens false;
        { unsafe { ro_ptr_local_round_trip(initial, mismatch, next, after) } }
    };
}

ro_ptr_size_case!(ro_ptr_zero, (), 0);
ro_ptr_size_case!(ro_ptr_one, u8, 1);
ro_ptr_size_case!(ro_ptr_two, u16, 2);
ro_ptr_size_case!(ro_ptr_three, [u8; 3], 3);
ro_ptr_size_case!(ro_ptr_four, u32, 4);
// === file: readonly-128.rs ===
use super::{AtomicI128, AtomicU128};

unsafe fn ro_i128_local_round_trip(initial: i128, next: i128, after: i128) -> (i128, i128)
//@ req std::intrinsics::atomic_align_of::<i128>() == std::mem::align_of::<i128>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<i128>(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicI128::from_ptr/*@::<'a>@*/(p) };
        //@ open_ro_int_plain::<i128>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<i128>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        //@ close sync::atomic::i128_cas_eq_model(sync::atomic::int_cas_eq);
        //@ leak sync::atomic::i128_cas_eq_model(sync::atomic::int_cas_eq);
        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<i128, i128>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open i128_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_int_compare_exchange_weak(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<i128, i128>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open i128_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ finish_int_readonly::<i128>(p, k, initial);
    unsafe { *p = after };
    (plain, unsafe { *p })
}

unsafe fn ro_u128_local_round_trip(initial: u128, next: u128, after: u128) -> (u128, u128)
//@ req std::intrinsics::atomic_align_of::<u128>() == std::mem::align_of::<u128>();
//@ ens result.0 == initial &*& result.1 == after;
//@ on_unwind_ens false;
{
    let mut value = initial;
    let p = &raw mut value;
    //@ to_u8s_(p);
    //@ from_u8s_(p);
    //@ let k = begin_lifetime();
    //@ start_int_readonly::<u128>(p, k, 1/2, initial);
    let mismatch = if initial == 0 { 1 } else { 0 };
    let plain;
    {
        //@ let_lft 'a = k;
        let view = unsafe { AtomicU128::from_ptr/*@::<'a>@*/(p) };
        //@ open_ro_int_plain::<u128>(p, k, 1/4, 1/2, initial);
        plain = unsafe { *p };
        //@ close_ro_int_plain::<u128>(p, k, 1/4, 1/2, initial);
        //@ close sync::atomic::Ordering_own(currentThread, sync::atomic::Ordering::Relaxed);
        let _loaded = view.load(Ordering::Relaxed);
        //@ close sync::atomic::u128_cas_eq_model(sync::atomic::int_cas_eq);
        //@ leak sync::atomic::u128_cas_eq_model(sync::atomic::int_cas_eq);
        let strong = unsafe { ro_int_compare_exchange(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u128, u128>(currentThread, strong);
        /*@ match strong { Result::Ok(v) => {} Result::Err(v) => { open u128_own(currentThread, v); assert v == initial; } } @*/
        let weak = unsafe { ro_int_compare_exchange_weak(view.as_ptr(), mismatch, next, Ordering::Relaxed, Ordering::Relaxed) };
        //@ open result::Result_own::<u128, u128>(currentThread, weak);
        /*@ match weak { Result::Ok(v) => {} Result::Err(v) => { open u128_own(currentThread, v); assert v == initial; } } @*/
    }
    //@ finish_int_readonly::<u128>(p, k, initial);
    unsafe { *p = after };
    (plain, unsafe { *p })
}
