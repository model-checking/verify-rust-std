// Non-vacuity client for `core::slice::sort::shared::smallsort`.
//
// Verified with ZERO `assume` or `assume_correct` statements (enforced by `verify.sh`).
// Exercises the verified contracts from a caller's perspective:
//   - Proves `strict_weak_order::<i32>(i32_lt, _)` and `strict_weak_order::<()>(unit_lt, _)`
//     constructively via `produce_lem_ptr_chunk`.
//   - Calls the verified targets in `ord == none` (UB-freedom) mode as safe `fn`s using only
//     standard Rust ownership (no abstract predicates at all — VeriFast also checks RustBelt
//     semantic well-typedness of these safe callers).
//   - Calls the verified targets in `ord == some(lt)` (sorting correctness) mode given only
//     the abstract `is_less_model` predicate, obtaining `sorted_by` and `is_perm`.
//   - Covers `has_efficient_in_place_swap`, `swap_if_less`, `sort4_stable`,
//     `insertion_sort_shift_left` (both `i32` and ZST `()`), and all four `small_sort_*`
//     algorithm drivers (`small_sort_fallback`, `small_sort_general_with_scratch`,
//     `small_sort_general`, `small_sort_network`) backing the six trait implementations.

use super::*;

/*@
fix i32_lt(a: i32, b: i32) -> bool {
    a < b
}

fix unit_lt(a: (), b: ()) -> bool {
    false
}

lem sorted_take_1<t>(lt: fix(t, t, bool), xs: list<t>)
    req true;
    ens smallsort::sorted_by(lt, take(1, xs)) == true;
{
    match xs {
        nil => {}
        cons(x, xs0) => {}
    }
}
@*/

#[allow(unused_variables)]
fn client_has_efficient_in_place_swap()
//@ req true;
//@ ens true;
{
    let b1 = has_efficient_in_place_swap::<u8>();
    //@ assert b1 == true;
    let b4 = has_efficient_in_place_swap::<i32>();
    //@ assert b4 == true;
    let b8 = has_efficient_in_place_swap::<u64>();
    //@ assert b8 == true;
    let b16 = has_efficient_in_place_swap::<i128>();
    //@ assert b16 == false;
}

unsafe fn client_swap_if_less_safety<F: FnMut(&i32, &i32) -> bool>(
    v_base: *mut i32,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    v_base[..2] |-> ?vs &*& foreach(vs, own::<i32>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f);
@*/
/*@
ens
    thread_token(t) &*&
    v_base[..2] |-> ?vs1 &*& foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == 2 &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1);
@*/
{
    //@ close smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
    unsafe { swap_if_less(v_base, 0, 1, is_less); }
    //@ open smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
}

unsafe fn client_swap_if_less_sorted<F: FnMut(&i32, &i32) -> bool>(
    v_base: *mut i32,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    v_base[..2] |-> ?vs &*& foreach(vs, own::<i32>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f) &*&
    smallsort::is_less_model::<i32, F>(f, i32_lt);
@*/
/*@
ens
    thread_token(t) &*&
    v_base[..2] |-> ?vs1 &*& foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == 2 &*&
    smallsort::is_perm(vs1, vs) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    smallsort::is_less_model::<i32, F>(f1, i32_lt);
@*/
{
    /*@ produce_lem_ptr_chunk smallsort::swo_witness<i32>(i32_lt)(x, y, z) {}; @*/
    //@ assert smallsort::is_swo_witness::<i32>(?w, i32_lt);
    //@ close smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ close smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    unsafe { swap_if_less(v_base, 0, 1, is_less); }
    //@ open smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    //@ open smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ leak smallsort::is_swo_witness::<i32>(w, i32_lt);
    //@ open smallsort::swap_step_rel::<i32>(i32_lt, vs, 0, 1, _);
}

unsafe fn client_sort4_stable_safety<F: FnMut(&i32, &i32) -> bool>(
    v_base: *const i32,
    dst: *mut i32,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (v_base as *mut i32)[..4] |-> ?vs &*& foreach(vs, own::<i32>(t)) &*&
    dst[..4] |-> _ &*&
    *is_less |-> ?f &*& <F>.own(t, f);
@*/
/*@
ens
    thread_token(t) &*&
    (v_base as *mut i32)[..4] |-> ?vs_after &*&
    dst[..4] |-> ?res &*& foreach(res, own::<i32>(t)) &*&
    length(res) == 4 &*&
    smallsort::is_perm(res, vs_after) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1);
@*/
{
    //@ close smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
    unsafe { sort4_stable(v_base, dst, is_less); }
    //@ open smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
}

unsafe fn client_sort4_stable_sorted<F: FnMut(&i32, &i32) -> bool>(
    v_base: *const i32,
    dst: *mut i32,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (v_base as *mut i32)[..4] |-> ?vs &*& foreach(vs, own::<i32>(t)) &*&
    dst[..4] |-> _ &*&
    *is_less |-> ?f &*& <F>.own(t, f) &*&
    smallsort::is_less_model::<i32, F>(f, i32_lt);
@*/
/*@
ens
    thread_token(t) &*&
    (v_base as *mut i32)[..4] |-> vs &*&
    dst[..4] |-> ?res &*& foreach(res, own::<i32>(t)) &*&
    length(res) == 4 &*&
    smallsort::sorted_by(i32_lt, res) == true &*&
    smallsort::is_perm(res, vs) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    smallsort::is_less_model::<i32, F>(f1, i32_lt);
@*/
{
    /*@ produce_lem_ptr_chunk smallsort::swo_witness<i32>(i32_lt)(x, y, z) {}; @*/
    //@ assert smallsort::is_swo_witness::<i32>(?w, i32_lt);
    //@ close smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ close smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    unsafe { sort4_stable(v_base, dst, is_less); }
    //@ open smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    //@ open smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ leak smallsort::is_swo_witness::<i32>(w, i32_lt);
}

fn client_insertion_sort_safety<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    offset: usize,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<i32>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == v.len() &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1);
@*/
{
    //@ close smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
    insertion_sort_shift_left(v, offset, is_less);
    //@ open smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
}

unsafe fn client_insertion_sort_sorted<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<i32>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f) &*&
    smallsort::is_less_model::<i32, F>(f, i32_lt);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == v.len() &*&
    smallsort::sorted_by(i32_lt, vs1) == true &*&
    smallsort::is_perm(vs1, vs) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    smallsort::is_less_model::<i32, F>(f1, i32_lt);
@*/
{
    //@ sorted_take_1::<i32>(i32_lt, vs);
    /*@ produce_lem_ptr_chunk smallsort::swo_witness<i32>(i32_lt)(x, y, z) {}; @*/
    //@ assert smallsort::is_swo_witness::<i32>(?w, i32_lt);
    //@ close smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ close smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    insertion_sort_shift_left(v, 1, is_less);
    //@ open smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    //@ open smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ leak smallsort::is_swo_witness::<i32>(w, i32_lt);
}

fn client_insertion_sort_zst_safety<F: FnMut(&(), &()) -> bool>(
    v: &mut [()],
    offset: usize,
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *())[..v.len()] |-> ?vs &*&
    foreach(vs, own::<()>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *())[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<()>(t)) &*&
    length(vs1) == v.len() &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1);
@*/
{
    //@ close smallsort::comparator::<(), F>(t, is_less, none, 0 as *_);
    insertion_sort_shift_left(v, offset, is_less);
    //@ open smallsort::comparator::<(), F>(t, is_less, none, 0 as *_);
}

unsafe fn client_insertion_sort_zst_sorted<F: FnMut(&(), &()) -> bool>(
    v: &mut [()],
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *())[..v.len()] |-> ?vs &*&
    foreach(vs, own::<()>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f) &*&
    smallsort::is_less_model::<(), F>(f, unit_lt);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *())[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<()>(t)) &*&
    length(vs1) == v.len() &*&
    smallsort::sorted_by(unit_lt, vs1) == true &*&
    smallsort::is_perm(vs1, vs) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    smallsort::is_less_model::<(), F>(f1, unit_lt);
@*/
{
    //@ sorted_take_1::<()>(unit_lt, vs);
    /*@ produce_lem_ptr_chunk smallsort::swo_witness<()>(unit_lt)(x, y, z) {}; @*/
    //@ assert smallsort::is_swo_witness::<()>(?w, unit_lt);
    //@ close smallsort::strict_weak_order::<()>(unit_lt, w);
    //@ close smallsort::comparator::<(), F>(t, is_less, some(unit_lt), w);
    insertion_sort_shift_left(v, 1, is_less);
    //@ open smallsort::comparator::<(), F>(t, is_less, some(unit_lt), w);
    //@ open smallsort::strict_weak_order::<()>(unit_lt, w);
    //@ leak smallsort::is_swo_witness::<()>(w, unit_lt);
}

fn client_small_sort_fallback_safety<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<i32>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == v.len() &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1);
@*/
{
    //@ close smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
    small_sort_fallback(v, is_less);
    //@ open smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
}

unsafe fn client_small_sort_fallback_sorted<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<i32>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f) &*&
    smallsort::is_less_model::<i32, F>(f, i32_lt);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == v.len() &*&
    smallsort::sorted_by(i32_lt, vs1) == true &*&
    smallsort::is_perm(vs1, vs) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    smallsort::is_less_model::<i32, F>(f1, i32_lt);
@*/
{
    /*@ produce_lem_ptr_chunk smallsort::swo_witness<i32>(i32_lt)(x, y, z) {}; @*/
    //@ assert smallsort::is_swo_witness::<i32>(?w, i32_lt);
    //@ close smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ close smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    small_sort_fallback(v, is_less);
    //@ open smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    //@ open smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ leak smallsort::is_swo_witness::<i32>(w, i32_lt);
}

fn client_small_sort_general_with_scratch_safety<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    scratch: &mut [MaybeUninit<i32>],
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<i32>(t)) &*&
    (strip_pointer_metadata(scratch as pointer) as *std::mem::MaybeUninit<i32>)[..scratch.len()] |-> ?ms &*&
    foreach(ms, own::<std::mem::MaybeUninit<i32>>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == v.len() &*&
    (strip_pointer_metadata(scratch as pointer) as *std::mem::MaybeUninit<i32>)[..scratch.len()] |-> ?ms1 &*&
    foreach(ms1, own::<std::mem::MaybeUninit<i32>>(t)) &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1);
@*/
{
    //@ close smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
    small_sort_general_with_scratch(v, scratch, is_less);
    //@ open smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
}

unsafe fn client_small_sort_general_with_scratch_sorted<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    scratch: &mut [MaybeUninit<i32>],
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<i32>(t)) &*&
    (strip_pointer_metadata(scratch as pointer) as *std::mem::MaybeUninit<i32>)[..scratch.len()] |-> ?ms &*&
    foreach(ms, own::<std::mem::MaybeUninit<i32>>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f) &*&
    smallsort::is_less_model::<i32, F>(f, i32_lt);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == v.len() &*&
    (strip_pointer_metadata(scratch as pointer) as *std::mem::MaybeUninit<i32>)[..scratch.len()] |-> ?ms1 &*&
    foreach(ms1, own::<std::mem::MaybeUninit<i32>>(t)) &*&
    smallsort::sorted_by(i32_lt, vs1) == true &*&
    smallsort::is_perm(vs1, vs) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    smallsort::is_less_model::<i32, F>(f1, i32_lt);
@*/
{
    /*@ produce_lem_ptr_chunk smallsort::swo_witness<i32>(i32_lt)(x, y, z) {}; @*/
    //@ assert smallsort::is_swo_witness::<i32>(?w, i32_lt);
    //@ close smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ close smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    small_sort_general_with_scratch(v, scratch, is_less);
    //@ open smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    //@ open smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ leak smallsort::is_swo_witness::<i32>(w, i32_lt);
}

fn client_small_sort_general_safety<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<i32>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == v.len() &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1);
@*/
{
    //@ close smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
    small_sort_general(v, is_less);
    //@ open smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
}

unsafe fn client_small_sort_general_sorted<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<i32>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f) &*&
    smallsort::is_less_model::<i32, F>(f, i32_lt);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == v.len() &*&
    smallsort::sorted_by(i32_lt, vs1) == true &*&
    smallsort::is_perm(vs1, vs) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    smallsort::is_less_model::<i32, F>(f1, i32_lt);
@*/
{
    /*@ produce_lem_ptr_chunk smallsort::swo_witness<i32>(i32_lt)(x, y, z) {}; @*/
    //@ assert smallsort::is_swo_witness::<i32>(?w, i32_lt);
    //@ close smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ close smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    small_sort_general(v, is_less);
    //@ open smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    //@ open smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ leak smallsort::is_swo_witness::<i32>(w, i32_lt);
}

fn client_small_sort_network_safety<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<i32>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == v.len() &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1);
@*/
{
    //@ close smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
    small_sort_network(v, is_less);
    //@ open smallsort::comparator::<i32, F>(t, is_less, none, 0 as *_);
}

unsafe fn client_small_sort_network_sorted<F: FnMut(&i32, &i32) -> bool>(
    v: &mut [i32],
    is_less: &mut F,
)
/*@
req
    thread_token(?t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs &*&
    foreach(vs, own::<i32>(t)) &*&
    *is_less |-> ?f &*& <F>.own(t, f) &*&
    smallsort::is_less_model::<i32, F>(f, i32_lt);
@*/
/*@
ens
    thread_token(t) &*&
    (strip_pointer_metadata(v as pointer) as *i32)[..v.len()] |-> ?vs1 &*&
    foreach(vs1, own::<i32>(t)) &*&
    length(vs1) == v.len() &*&
    smallsort::sorted_by(i32_lt, vs1) == true &*&
    smallsort::is_perm(vs1, vs) == true &*&
    *is_less |-> ?f1 &*& <F>.own(t, f1) &*&
    smallsort::is_less_model::<i32, F>(f1, i32_lt);
@*/
{
    /*@ produce_lem_ptr_chunk smallsort::swo_witness<i32>(i32_lt)(x, y, z) {}; @*/
    //@ assert smallsort::is_swo_witness::<i32>(?w, i32_lt);
    //@ close smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ close smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    small_sort_network(v, is_less);
    //@ open smallsort::comparator::<i32, F>(t, is_less, some(i32_lt), w);
    //@ open smallsort::strict_weak_order::<i32>(i32_lt, w);
    //@ leak smallsort::is_swo_witness::<i32>(w, i32_lt);
}
