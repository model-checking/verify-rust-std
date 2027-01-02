use std::cell::Cell;
//@ use sort_theory::*;
//@ use smallsort::*;

struct Tagged {
    pub key: i32,
    pub tag: u32,
}

/*@
fix tagged_key_lt(left: Tagged, right: Tagged) -> bool { left.key < right.key }

lem tagged_order_triples(values: list<Tagged>, left: Tagged, middle: Tagged)
    req true;
    ens forall(values, (swo_triple)(tagged_key_lt, left, middle)) == true;
{
    match values {
        nil => {}
        cons(right, rest) => {
            assert swo_triple(tagged_key_lt, left, middle, right) == true;
            tagged_order_triples(rest, left, middle);
        }
    }
}

lem tagged_order_pairs(values: list<Tagged>, domain: list<Tagged>, left: Tagged)
    req true;
    ens forall(values, (swo_pair)(tagged_key_lt, domain, left)) == true;
{
    match values {
        nil => {}
        cons(middle, rest) => {
            tagged_order_triples(domain, left, middle);
            tagged_order_pairs(rest, domain, left);
        }
    }
}

lem tagged_order_elements(values: list<Tagged>, domain: list<Tagged>)
    req true;
    ens forall(values, (swo_element)(tagged_key_lt, domain)) == true;
{
    match values {
        nil => {}
        cons(left, rest) => {
            tagged_order_pairs(domain, domain, left);
            tagged_order_elements(rest, domain);
        }
    }
}

lem tagged_key_strict_weak_order(values: list<Tagged>)
    req true;
    ens is_swo_on_list(tagged_key_lt, values) == true;
{
    tagged_order_elements(values, values);
}
@*/

struct PureTaggedLt;

/*@
pred tagged_comparator_model(t: thread_id_t, cmp: *_, cmp_type: *_, less: fix(Tagged, Tagged, bool)) =
    cmp_type == typeid(PureTaggedLt) && less == tagged_key_lt;

type_pred_def <Tagged>.comparator_model = tagged_comparator_model;

// The functional model is tied to PureTaggedLt's verified call_mut contract.
lem pure_tagged_comparator(t: thread_id_t, cmp: *PureTaggedLt)
    req *cmp |-> ?state &*& <PureTaggedLt>.own(t, state);
    ens comparator::<Tagged, PureTaggedLt>(t, cmp, FunctionalMode, tagged_key_lt);
{
    close tagged_comparator_model(t, cmp as *_, typeid(PureTaggedLt), tagged_key_lt);
    close cmp_functional::<Tagged, PureTaggedLt>(t, cmp, tagged_key_lt);
    close comparator::<Tagged, PureTaggedLt>(t, cmp, FunctionalMode, tagged_key_lt);
}
@*/

unsafe fn functional_mode_witness<F, A, B>(cmp: &mut F, args: (A, B)) -> bool
where
    F: FnMut(A, B) -> bool,
    /*@
    req thread_token(?t) &*& *cmp |-> ?state &*& <F>.own(t, state) &*&
        <(A, B)>.own(t, args);
    @*/
    /*@
    ens thread_token(t) &*& *cmp |-> ?state_after &*& <F>.own(t, state_after);
    @*/
{
    cmp(args.0, args.1)
}

impl<'a, 'b> FnOnce<(&'a Tagged, &'b Tagged)> for PureTaggedLt {
    type Output = bool;

    extern "rust-call" fn call_once(mut self, args: (&'a Tagged, &'b Tagged)) -> bool {
        self.call_mut(args)
    }
}

impl<'a, 'b> FnMut<(&'a Tagged, &'b Tagged)> for PureTaggedLt {
    extern "rust-call" fn call_mut(&mut self, args: (&'a Tagged, &'b Tagged)) -> bool
/*@
    req thread_token(?t) &*& *self |-> ?state &*& <PureTaggedLt>.own(t, state) &*&
        [?q1]((*args.0).key |-> ?a) &*& [?q2]((*args.1).key |-> ?b) &*&
        [?q3]((*args.0).tag |-> ?ta) &*& [?q4]((*args.1).tag |-> ?tb);
    @*/
    /*@
    ens thread_token(t) &*& *self |-> state &*& <PureTaggedLt>.own(t, state) &*&
        [q1]((*args.0).key |-> a) &*& [q2]((*args.1).key |-> b) &*&
        [q3]((*args.0).tag |-> ta) &*& [q4]((*args.1).tag |-> tb) &*&
        result == tagged_key_lt(Tagged { key: a, tag: ta }, Tagged { key: b, tag: tb });
    @*/
    /*@
    safety_proof {
        open_shared_pair::<'a, 'b, Tagged, Tagged>(_t, args);
        open <Tagged>.share('a, _t, args.0);
        open <Tagged>.share('b, _t, args.1);
        let lk = &(*args.0).key;
        let rk = &(*args.1).key;
        let lt = &(*args.0).tag;
        let rt = &(*args.1).tag;
        let qlk = open_frac_borrow('a, i32_full_borrow_content(_t, lk), _q_a/2);
        let qlt = open_frac_borrow('a, u32_full_borrow_content(_t, lt), _q_a/2);
        let qrk = open_frac_borrow('b, i32_full_borrow_content(_t, rk), _q_b/2);
        let qrt = open_frac_borrow('b, u32_full_borrow_content(_t, rt), _q_b/2);
        open [qlk]i32_full_borrow_content(_t, lk)();
        open [qlt]u32_full_borrow_content(_t, lt)();
        open [qrk]i32_full_borrow_content(_t, rk)();
        open [qrt]u32_full_borrow_content(_t, rt)();
        call();
        close [qlk]i32_full_borrow_content(_t, lk)();
        close [qlt]u32_full_borrow_content(_t, lt)();
        close [qrk]i32_full_borrow_content(_t, rk)();
        close [qrt]u32_full_borrow_content(_t, rt)();
        close_frac_borrow(qrt, u32_full_borrow_content(_t, rt));
        close_frac_borrow(qrk, i32_full_borrow_content(_t, rk));
        close_frac_borrow(qlt, u32_full_borrow_content(_t, lt));
        close_frac_borrow(qlk, i32_full_borrow_content(_t, lk));
        merge_fractions lifetime_token('a);
        merge_fractions lifetime_token('b);
    }
    @*/ {
        args.0.key < args.1.key
    }
}

unsafe fn sort_tagged_four(src: *const Tagged, dst: *mut Tagged, cmp: &mut PureTaggedLt)
/*@
req thread_token(?t) &*&
    *cmp |-> ?state &*& <PureTaggedLt>.own(t, state) &*&
    [?q]src[..4] |-> ?input &*& dst[..4] |-?-> _;
@*/
/*@
ens thread_token(t) &*&
    *cmp |-> ?final_state &*& <PureTaggedLt>.own(t, final_state) &*&
    [q]src[..4] |-> input &*& dst[..4] |-> ?output &*&
    is_perm(output, input) == true && is_sorted(tagged_key_lt, output) == true;
@*/
{
    //@ pure_tagged_comparator(t, cmp);
    //@ close mode_owns(t, FunctionalMode, input);
    // SAFETY: The caller provides four initialized source elements and four writable,
    // disjoint destination slots. PureTaggedLt leaves the source unchanged.
    unsafe { crate::smallsort::sort4_stable(src, dst, cmp) };
    //@ assert dst[..4] |-> ?output;
    //@ open mode_owns(t, FunctionalMode, output);
    //@ open comparator::<Tagged, PureTaggedLt>(t, cmp, FunctionalMode, tagged_key_lt);
    //@ open cmp_functional::<Tagged, PureTaggedLt>(t, cmp, tagged_key_lt);
    //@ open tagged_comparator_model(t, cmp as *_, typeid(PureTaggedLt), tagged_key_lt);
    //@ tagged_key_strict_weak_order(input);
}

struct CellMutatingCmp;

impl CellMutatingCmp {
    unsafe fn safety_mode_witness<'a>(&mut self, cell: &'a Cell<i32>) -> bool
/*@
    req thread_token(?t) &*& [?q]lifetime_token('a) &*& [_]frac_borrow('a, ref_initialized_(cell)) &*&
        *(ref_origin(cell as *_) as *i32) |-> ?old &*& i32_own(t, old);
    @*/
    /*@
    ens thread_token(t) &*& [q]lifetime_token('a) &*&
        *(ref_origin(cell as *_) as *i32) |-> 42 &*& i32_own(t, 42) &*& result == false;
    @*/ {
        //@ close i32_own(t, 42);
        cell.set(42);
        false
    }
}

impl<'a, 'b> FnOnce<(&'a Cell<i32>, &'b Cell<i32>)> for CellMutatingCmp {
    type Output = bool;

    extern "rust-call" fn call_once(mut self, args: (&'a Cell<i32>, &'b Cell<i32>)) -> bool {
        self.call_mut(args)
    }
}

impl<'a, 'b> FnMut<(&'a Cell<i32>, &'b Cell<i32>)> for CellMutatingCmp {
    extern "rust-call" fn call_mut(&mut self, args: (&'a Cell<i32>, &'b Cell<i32>)) -> bool {
        // SAFETY: The first argument is a live, initialized Cell whose interior can be set
        // through the shared reference. The SafetyNonFreeze contract supplies its value chunk.
        unsafe { self.safety_mode_witness(args.0) }
    }
}

// The proof copies expose swap_if_less within the crate for this witness.
#[cfg(verifast_smallsort_witnesses)]
unsafe fn swap_cells_with_mutating_comparator(base: *mut Cell<i32>, cmp: &mut CellMutatingCmp)
/*@
req thread_token(?t) &*& *cmp |-> ?state &*& <CellMutatingCmp>.own(t, state) &*&
    base[..2] |-> ?before &*& foreach(before, own::<std::cell::Cell<i32>>(t));
@*/
/*@
ens thread_token(t) &*& *cmp |-> ?state_after &*& <CellMutatingCmp>.own(t, state_after) &*&
    base[..2] |-> ?after &*& foreach(after, own::<std::cell::Cell<i32>>(t));
@*/
{
    //@ close comparator::<std::cell::Cell<i32>, CellMutatingCmp>(t, cmp, SafetyNonFreeze, (constant_comparison)(false));
    //@ close mode_owns(t, SafetyNonFreeze, before);
    // SAFETY: The caller provides two initialized, writable cells, so both indices are in bounds.
    unsafe {
        crate::smallsort::swap_if_less(base, 1, 0, cmp);
        crate::smallsort::swap_if_less(base, 0, 0, cmp);
    }
    //@ assert base[..2] |-> ?after;
    //@ open mode_owns(t, SafetyNonFreeze, after);
    //@ open comparator::<std::cell::Cell<i32>, CellMutatingCmp>(t, cmp, SafetyNonFreeze, (constant_comparison)(false));
}

unsafe fn sort_cells_with_mutating_comparator(
    src: *const Cell<i32>,
    dst: *mut Cell<i32>,
    cmp: &mut CellMutatingCmp,
)
/*@
req thread_token(?t) &*& *cmp |-> ?state &*& <CellMutatingCmp>.own(t, state) &*&
    src[..4] |-> ?before &*& foreach(before, own::<std::cell::Cell<i32>>(t)) &*& dst[..4] |-?-> _;
@*/
/*@
ens thread_token(t) &*& *cmp |-> ?state_after &*& <CellMutatingCmp>.own(t, state_after) &*&
    src[..4] |-> ?src_after &*& dst[..4] |-> ?result_values &*&
    foreach(result_values, own::<std::cell::Cell<i32>>(t)) &*& is_perm(result_values, src_after) == true;
@*/
{
    //@ close comparator::<std::cell::Cell<i32>, CellMutatingCmp>(t, cmp, SafetyNonFreeze, (constant_comparison)(false));
    //@ close mode_owns(t, SafetyNonFreeze, before);
    // SAFETY: The caller provides four initialized source cells and four writable, disjoint
    // destination slots. The comparator mutates the cells through their shared references.
    unsafe { crate::smallsort::sort4_stable(src, dst, cmp) };
    //@ assert dst[..4] |-> ?after;
    //@ open mode_owns(t, SafetyNonFreeze, after);
    //@ open comparator::<std::cell::Cell<i32>, CellMutatingCmp>(t, cmp, SafetyNonFreeze, (constant_comparison)(false));
}

#[cfg(verifast_smallsort_witnesses)]
// The array has zero elements and inherits the Copy bound of its element type.
type NonCopyZst = [Tagged; 0];

#[cfg(verifast_smallsort_witnesses)]
struct NonCopyZstLt;

#[cfg(verifast_smallsort_witnesses)]
impl<'a, 'b> FnOnce<(&'a NonCopyZst, &'b NonCopyZst)> for NonCopyZstLt {
    type Output = bool;

    extern "rust-call" fn call_once(mut self, args: (&'a NonCopyZst, &'b NonCopyZst)) -> bool {
        self.call_mut(args)
    }
}

#[cfg(verifast_smallsort_witnesses)]
impl<'a, 'b> FnMut<(&'a NonCopyZst, &'b NonCopyZst)> for NonCopyZstLt {
    extern "rust-call" fn call_mut(&mut self, _args: (&'a NonCopyZst, &'b NonCopyZst)) -> bool {
        false
    }
}

#[cfg(verifast_smallsort_witnesses)]
unsafe fn sort_non_copy_zst_pair(v: &mut [NonCopyZst], cmp: &mut NonCopyZstLt)
/*@
req thread_token(?t) &*& *cmp |-> ?state &*& <NonCopyZstLt>.own(t, state) &*&
    v.len() == 2 &*& (v as *[Tagged; 0])[..2] |-> ?before &*& foreach(before, own::<[Tagged; 0]>(t));
@*/
/*@
ens thread_token(t) &*& *cmp |-> ?state_after &*& <NonCopyZstLt>.own(t, state_after) &*&
    (v as *[Tagged; 0])[..2] |-> ?after &*& foreach(after, own::<[Tagged; 0]>(t));
@*/
{
    //@ assert std::mem::size_of::<[Tagged; 0]>() == 0;
    //@ close comparator::<[Tagged; 0], NonCopyZstLt>(t, cmp, SafetyNonFreeze, (constant_comparison)(false));
    //@ close mode_owns(t, SafetyNonFreeze, before);
    // The dispatch bridge calls the Freeze trait's default implementation for this type.
    #[cfg(not(verifast_smallsort_specialized_impls))]
    crate::smallsort::unstable_freeze_small_sort__VeriFast_wrapper(v, cmp);
    #[cfg(verifast_smallsort_specialized_impls)]
    crate::smallsort::small_sort_general(v, cmp);
    //@ assert (v as *[Tagged; 0])[..2] |-> ?after;
    //@ open mode_owns(t, SafetyNonFreeze, after);
    //@ open comparator::<[Tagged; 0], NonCopyZstLt>(t, cmp, SafetyNonFreeze, (constant_comparison)(false));
}
