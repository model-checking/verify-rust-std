use super::{spec_extend, spec_from_elem, spec_from_iter, spec_from_iter_nested, Vec};

struct Underreporting {
    remaining: u8,
}

//@ pred <vec::into_iter::Underreporting>.own(t, v) = true;

impl Iterator for Underreporting {
    type Item = u8;

    fn next(&mut self) -> Option<u8>
    //@ req thread_token(currentThread) &*& *self |-> ?before &*& <vec::into_iter::Underreporting>.own(currentThread, before);
    //@ ens thread_token(currentThread) &*& *self |-> ?after &*& <vec::into_iter::Underreporting>.own(currentThread, after) &*& <std::option::Option<u8>>.own(currentThread, result);
    {
        //@ open <vec::into_iter::Underreporting>.own(currentThread, before);
        //@ open_points_to(self);
        let value = if self.remaining == 0 {
            None
        } else {
            self.remaining -= 1;
            //@ close u8_own(currentThread, (*self).remaining);
            Some(self.remaining)
        };
        //@ close_points_to(self);
        //@ close <vec::into_iter::Underreporting>.own(currentThread, *self);
        //@ close <std::option::Option<u8>>.own(currentThread, value);
        value
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, None)
    }
}

fn collect_underreporting()
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
{
    // With a byte element and lower == 0, the first allocation has capacity 8.
    let input = Underreporting { remaining: 17 };
    //@ close <vec::into_iter::Underreporting>.own(currentThread, input);
    let result: Vec<u8> = spec_from_iter_nested::collect_default(input);
    drop(result);
}

fn byte_initialization()
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
{
    //@ close <alloc::Global>.own(currentThread, alloc::Global {});
    //@ std::alloc::open_Allocator_own(alloc::Global {});
    let zero = unsafe { spec_from_elem::repeated_byte__VeriFast_wrapper(0, 3, Global) };
    //@ filled_u8_vec_to_own(currentThread, zero);
    drop(zero);

    //@ close <alloc::Global>.own(currentThread, alloc::Global {});
    //@ std::alloc::open_Allocator_own(alloc::Global {});
    let filled = unsafe { spec_from_elem::repeated_byte__VeriFast_wrapper(7, 11, Global) };
    //@ filled_u8_vec_to_own(currentThread, filled);
    drop(filled);
}

fn signed_and_unit_initialization()
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
{
    //@ close <alloc::Global>.own(currentThread, alloc::Global {});
    //@ std::alloc::open_Allocator_own(alloc::Global {});
    let zero = unsafe { spec_from_elem::repeated_i8__VeriFast_wrapper(0, 3, Global) };
    //@ filled_i8_vec_to_own(currentThread, zero);
    drop(zero);

    //@ close <alloc::Global>.own(currentThread, alloc::Global {});
    //@ std::alloc::open_Allocator_own(alloc::Global {});
    let negative = unsafe { spec_from_elem::repeated_i8__VeriFast_wrapper(-7, 11, Global) };
    //@ filled_i8_vec_to_own(currentThread, negative);
    drop(negative);

    //@ close <alloc::Global>.own(currentThread, alloc::Global {});
    //@ std::alloc::open_Allocator_own(alloc::Global {});
    let units = unsafe { spec_from_elem::repeated_unit__VeriFast_wrapper(5, Global) };
    //@ assert units.len == 5;
    drop(units);
}

fn byte_iterator(n: usize) -> IntoIter<u8>
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread) &*& vec::into_iter::iter_contents(currentThread, result, ?id, 0, ?items) &*& length(items) == n &*& result.cap == n;
/*@
safety_proof {
    let output = call();
    close vec::into_iter::IntoIter_own::<u8, alloc::Global>(_t, output);
    leak usize_own(_t, n);
}
@*/
{
    //@ close <alloc::Global>.own(currentThread, alloc::Global {});
    //@ std::alloc::open_Allocator_own(alloc::Global {});
    let v = unsafe { spec_from_elem::repeated_byte__VeriFast_wrapper(7, n, Global) };
    //@ filled_u8_vec_to_own(currentThread, v);
    super::smoke_into_iter(v)
}

unsafe fn remaining_bytes(n: usize, consumed: usize) -> IntoIter<u8>
//@ req thread_token(currentThread) &*& consumed <= n;
//@ ens thread_token(currentThread) &*& vec::into_iter::iter_contents(currentThread, result, ?id, consumed, ?items) &*& length(items) == n - consumed &*& result.cap == n;
{
    let mut iter = byte_iterator(n);
    //@ close_points_to(&iter);
    //@ iter_element_layout::<u8>();
    let skipped = iter.advance_by(consumed);
    //@ assert exists::<usize>(consumed);
    //@ open exists::<usize>(consumed);
    drop(skipped);
    //@ open_points_to(&iter);
    iter
}

fn collect_into_iter_branches()
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
{
    let untouched = unsafe { spec_from_iter::collect_into_vec__VeriFast_wrapper(byte_iterator(8)) };
    //@ assert untouched.len == 8;
    drop(untouched);

    let overlapping = unsafe { spec_from_iter::collect_into_vec__VeriFast_wrapper(remaining_bytes(8, 1)) };
    //@ assert overlapping.len == 7;
    drop(overlapping);

    let separated = unsafe { spec_from_iter::collect_into_vec__VeriFast_wrapper(remaining_bytes(8, 4)) };
    //@ assert separated.len == 4;
    drop(separated);

    let reallocated = unsafe { spec_from_iter::collect_into_vec__VeriFast_wrapper(remaining_bytes(8, 6)) };
    //@ assert reallocated.len == 2;
    drop(reallocated);
}

fn deque_transfers()
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
{
    let tail = unsafe { remaining_bytes(8, 8) };
    //@ assert tail.cap == 8;
    let empty = tail.into_vecdeque();
    //@ collections::vec_deque::into_deque_own(empty);
    drop(empty);

    //@ close <alloc::Global>.own(currentThread, alloc::Global {});
    //@ std::alloc::open_Allocator_own(alloc::Global {});
    let units = unsafe { spec_from_elem::repeated_unit__VeriFast_wrapper(3, Global) };
    let deque = super::smoke_into_iter(units).into_vecdeque();
    //@ collections::vec_deque::into_deque_own(deque);
    drop(deque);
}

unsafe fn extend_with_borrowed_allocator<'source>(allocator: &'source Global)
//@ req thread_token(currentThread) &*& std::alloc::Allocator::<&'source alloc::Global>(currentThread, allocator, _);
//@ ens thread_token(currentThread);
{
    let mut target = Vec::<u8>::new();
    let source = unsafe { spec_from_elem::repeated_byte__VeriFast_wrapper/*@::<&'source alloc::Global>@*/(3, 4, allocator) };
    //@ filled_u8_vec_to_own(currentThread, source);
    let mut iter = super::smoke_into_iter/*@::<u8, &'source alloc::Global>@*/(source);
    //@ close_points_to(&iter);
    //@ assert *(&iter) |-> ?initial &*& vec::into_iter::iter_contents(currentThread, initial, _, 0, ?original);
    //@ length_drop(1, original);
    //@ drop_n_plus_one(0, original);
    let front = iter.next/*@::<u8, &'source alloc::Global, 'source>@*/();
    //@ close std::option::Option_own::<u8>(currentThread, front);
    drop(front);
    //@ length_take(2, tail(original));
    let back = iter.next_back/*@::<u8, &'source alloc::Global, 'source>@*/();
    //@ close std::option::Option_own::<u8>(currentThread, back);
    drop(back);
    //@ open_points_to(&iter);
    //@ close_points_to(&target);
    unsafe { spec_extend::append_into_iter__VeriFast_wrapper/*@::<u8, alloc::Global, &'source alloc::Global, 'source>@*/(&mut target, iter) };
    //@ assert *(&target) |-> ?extended &*& extended.len == 2;
    //@ open_points_to(&target);
    drop(target);
}

#[derive(Clone)]
struct NonCopy(u8);

// The generated Clone copies the sole byte field.
unsafe impl core::clone::TrivialClone for NonCopy {}

fn extend_non_copy<'a>(input: core::slice::Iter<'a, NonCopy>)
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
    <std::slice::Iter<'a, vec::into_iter::NonCopy>>.own(currentThread, input);
@*/
//@ ens thread_token(currentThread) &*& [q]lifetime_token('a);
{
    let mut target = Vec::<NonCopy>::new();
    let slice = spec_extend::trivial_clone_source__VeriFast_wrapper/*@::<vec::into_iter::NonCopy, 'a>@*/(input);
    //@ close_points_to(&target);
    unsafe { spec_extend::append_shared_slice__VeriFast_wrapper/*@::<vec::into_iter::NonCopy, alloc::Global, 'a, 'a>@*/(&mut target, slice) };
    //@ open_points_to(&target);
    drop(target);
}

fn remaining_from_both_ends()
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
{
    let mut iter = unsafe { remaining_bytes(8, 1) };
    //@ close_points_to(&iter);
    //@ assert *(&iter) |-> ?initial &*& vec::into_iter::iter_contents(currentThread, initial, _, 1, ?original);
    //@ length_drop(1, original);
    //@ drop_n_plus_one(0, original);
    let first = iter.next();
    //@ close std::option::Option_own::<u8>(currentThread, first);
    drop(first);
    //@ length_take(5, tail(original));
    let last = iter.next_back();
    //@ close std::option::Option_own::<u8>(currentThread, last);
    drop(last);

    //@ assert *(&iter) |-> ?stepped &*& vec::into_iter::iter_contents(currentThread, stepped, _, 2, ?before);
    //@ length_take(4, before);
    let discarded = iter.advance_back_by(1);
    //@ open exists::<usize>(1);
    drop(discarded);
    //@ assert *(&iter) |-> ?value &*& vec::into_iter::iter_contents(currentThread, value, ?id, 2, ?items);
    //@ open vec::into_iter::iter_contents(currentThread, value, id, 2, items);
    //@ open raw_vec::backing_allocation(currentThread, value.alloc, id, base_ptr(value), value.cap);
    //@ close live_alloc::<alloc::Global>(owned_alloc(currentThread, value.alloc), id);
    //@ let view = precreate_ref(&iter);
    //@ init_ref_readonly(view, 1/2);
    //@ split_iter_header(view);
    let hint = iter.size_hint();
    //@ join_iter_header(view, 1/2);
    //@ end_ref_readonly(view);
    drop(hint);
    //@ open live_alloc::<alloc::Global>(owned_alloc(currentThread, value.alloc), id);
    //@ close raw_vec::backing_allocation(currentThread, value.alloc, id, base_ptr(value), value.cap);
    //@ close vec::into_iter::iter_contents(currentThread, value, id, 2, items);
    //@ close u8_own(currentThread, nth(0, items));
    let observed = unsafe { iter.__iterator_get_unchecked(0) };
    //@ leak u8_own(currentThread, observed);
    //@ open_points_to(&iter);
    let deque = iter.into_vecdeque();
    //@ collections::vec_deque::into_deque_own(deque);
    drop(deque);
}

fn edit_remaining_slice()
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
{
    let mut iter = unsafe { remaining_bytes(5, 1) };
    //@ close_points_to(&iter);
    let back = iter.next_back();
    //@ close std::option::Option_own::<u8>(currentThread, back);
    drop(back);
    //@ close vec::into_iter::IntoIter_own::<u8, alloc::Global>(currentThread, *(&iter));
    unsafe { edit_borrowed_slice(&mut iter) };
    //@ open_points_to(&iter);
    drop(iter);
}

unsafe fn edit_borrowed_slice<A: Allocator>(receiver: &mut IntoIter<u8, A>)
/*@
req thread_token(currentThread) &*& *receiver |-> ?value &*& vec::into_iter::IntoIter_own::<u8, A>(currentThread, value);
@*/
/*@
ens thread_token(currentThread) &*& *receiver |-> ?value1 &*& vec::into_iter::IntoIter_own::<u8, A>(currentThread, value1);
@*/
{
    //@ let tid = currentThread;
    //@ let k = begin_lifetime();
    //@ let original = vec::into_iter::IntoIter_full_borrow_content::<u8, A>(tid, receiver);
    //@ open_points_to(receiver);
    //@ close vec::into_iter::IntoIter_full_borrow_content::<u8, A>(tid, receiver)();
    //@ borrow(k, original);
    {
        //@ let_lft 'view = k;
        let view = receiver.as_mut_slice/*@::<u8, A, 'view>@*/();
        //@ let elems = slice_full_borrow_content::<u8>(tid, view);
        //@ assert [?credit]lifetime_token('view);
        //@ open_full_borrow(credit, 'view, elems);
        //@ open slice_full_borrow_content::<u8>(tid, view)();
        if view.len() > 0 {
            let p = view as *mut [u8] as *mut u8;
            //@ open array(p, ?count, ?values);
            //@ open foreach(values, own::<u8>(tid));
            //@ leak own::<u8>(tid)(head(values));
            unsafe { *p = 42; }
            let observed = unsafe { *p };
            //@ assert observed == 42;
            //@ close array(p, count, cons(42 as u8, tail(values)));
            //@ close u8_own(tid, 42);
            //@ close own::<u8>(tid)(42);
            //@ close foreach(cons(42 as u8, tail(values)), own::<u8>(tid));
        }
        //@ close slice_full_borrow_content::<u8>(tid, view)();
        //@ close_full_borrow(elems);
        //@ leak full_borrow(k, elems);
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, original);
    //@ open vec::into_iter::IntoIter_full_borrow_content::<u8, A>(tid, receiver)();
    //@ close_points_to(receiver);
}

fn fold_advanced<F: FnMut(u8, u8) -> u8>(combine: F)
//@ req thread_token(currentThread) &*& <F>.own(currentThread, combine);
//@ ens thread_token(currentThread);
{
    let mut iter = unsafe { remaining_bytes(5, 1) };
    //@ close_points_to(&iter);
    let back = iter.next_back();
    //@ close std::option::Option_own::<u8>(currentThread, back);
    drop(back);
    //@ open_points_to(&iter);
    //@ close u8_own(currentThread, 0);
    let accumulator = iter.fold(0u8, combine);
    drop(accumulator);
}

struct ExtractSmokeFilter {
    seen: u8,
}

//@ pred <vec::into_iter::ExtractSmokeFilter>.own(t, v) = true;

impl<'slot> FnOnce<(&'slot mut u8,)> for ExtractSmokeFilter {
    type Output = bool;

    extern "rust-call" fn call_once(mut self, args: (&'slot mut u8,)) -> bool {
        self.call_mut(args)
    }
}

impl<'slot> FnMut<(&'slot mut u8,)> for ExtractSmokeFilter {
    extern "rust-call" fn call_mut(&mut self, _: (&'slot mut u8,)) -> bool {
        // Remove the first and third elements, retaining the second in the first hole.
        if self.seen < 4 {
            self.seen += 1;
        }
        self.seen == 1 || self.seen == 3
    }
}

fn extract_with_holes()
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
{
    let filter = ExtractSmokeFilter { seen: 0 };
    //@ close <vec::into_iter::ExtractSmokeFilter>.own(currentThread, filter);
    //@ close <alloc::Global>.own(currentThread, alloc::Global {});
    smoke_extract(filter, Global);
}

fn smoke_extract<F: FnMut(&mut u8) -> bool, A: Allocator>(filter: F, allocator: A)
//@ req thread_token(currentThread) &*& <F>.own(currentThread, filter) &*& <A>.own(currentThread, allocator);
//@ ens thread_token(currentThread);
{
    //@ let tid = currentThread;
    //@ std::alloc::open_Allocator_own(allocator);
    let mut values = unsafe { spec_from_elem::repeated_byte__VeriFast_wrapper(7, 4, allocator) };
    //@ filled_u8_vec_to_own(tid, values);
    let vector = &raw mut values;
    //@ close_points_to(&(*vector).buf);
    //@ let contents = vec::Vec_full_borrow_content::<u8, A>(tid, vector);
    //@ close vec::Vec_full_borrow_content::<u8, A>(tid, vector)();
    //@ let epoch = begin_lifetime();
    //@ let loan = lifetime_intersection(epoch, func_lft);
    //@ lifetime_intersection_symm(epoch, func_lft);
    //@ lifetime_inclusion_intersection(func_lft, epoch);
    //@ lifetime_inclusion_trans(loan, func_lft, lft_of_type::<A>());
    //@ close_lifetime_intersection_token(1, epoch, func_lft);
    //@ borrow(loan, contents);
    {
        //@ let_lft 'extract = loan;
        unsafe { super::extract_if::smoke_extract_loan/*@::<F, A, 'extract>@*/(&mut *vector, filter) };
    }
    //@ merge_fractions lifetime_token(loan);
    //@ open_lifetime_intersection_token(1, epoch, func_lft);
    //@ end_lifetime(epoch);
    //@ close_lifetime_intersection_dead_token(epoch, func_lft);
    //@ borrow_end(loan, contents);
    //@ open vec::Vec_full_borrow_content::<u8, A>(tid, vector)();
    //@ open_points_to(&(*vector).buf);
    drop(values);
}

// Begin vec::extract_if client
struct ExtractSmokeRange {}

//@ pred <vec::extract_if::ExtractSmokeRange>.own(t, v) = true;

impl RangeBounds<usize> for ExtractSmokeRange {
    fn start_bound(&self) -> core::ops::Bound<&usize> {
        core::ops::Bound::Unbounded
    }

    fn end_bound(&self) -> core::ops::Bound<&usize> {
        core::ops::Bound::Unbounded
    }
}

pub(super) unsafe fn smoke_extract_loan<'a, F: FnMut(&mut u8) -> bool, A: Allocator>(
    vector: &'a mut Vec<u8, A>,
    filter: F,
)
/*@
req thread_token(currentThread) &*& [?q]lifetime_token('a) &*&
    lifetime_inclusion('a, lft_of_type::<A>()) == true &*&
    full_borrow('a, vec::Vec_full_borrow_content::<u8, A>(currentThread, vector)) &*&
    <F>.own(currentThread, filter);
@*/
//@ ens thread_token(currentThread) &*& [q]lifetime_token('a);
{
    //@ let tid = currentThread;
    let range = ExtractSmokeRange {};
    //@ close <vec::extract_if::ExtractSmokeRange>.own(tid, range);
    let mut iter = unsafe {
        ExtractIf::new/*@::<'a, u8, F, A, vec::extract_if::ExtractSmokeRange>@*/(vector, filter, range)
    };
    //@ close_points_to(&iter);
    let first = iter.next/*@::<'a, u8, F, A, 'a>@*/();
    //@ open exists(false);
    if let Some(value) = first {
        //@ assert *(&iter) |-> ?state;
        //@ assert state.del == 1;
        //@ open <std::option::Option<u8>>.own(tid, first);
        drop(value);
        let second = iter.next/*@::<'a, u8, F, A, 'a>@*/();
        //@ open exists(false);
        drop(second);
    } else {
        drop(first);
    }
    //@ open_points_to(&iter);
    drop(iter);
}
// End vec::extract_if client

unsafe fn forget_keeps_owned_allocation(iter: &mut IntoIter<u8>)
/*@
req thread_token(currentThread) &*& *iter |-> ?before &*&
    vec::into_iter::iter_contents(currentThread, before, ?id, ?front, ?values) &*&
    front > 0 &*& length(values) > 0;
@*/
/*@
ens thread_token(currentThread) &*& reset_iterator(currentThread, iter, before.alloc, id) &*&
    retired_allocation(id, base_ptr(before), before.cap, front, length(values), ?remaining) &*&
    array_at_lft_(id.lft, remaining as *u8, length(values), _);
@*/
{
    //@ close exists(false);
    //@ close exists::<real>(0);
    iter.forget_allocation_drop_remaining();
    //@ assert reset_iterator(currentThread, iter, before.alloc, id);
    //@ assert retired_allocation(id, base_ptr(before), before.cap, front, length(values), _);
}

unsafe fn drop_generic_iter<T, A: Allocator>(iter: &mut IntoIter<T, A>)
/*@
req thread_token(currentThread) &*& *iter |-> ?before &*&
    vec::into_iter::iter_contents(currentThread, before, ?id, ?front, ?values);
@*/
//@ ens thread_token(currentThread) &*& *iter |-> before;
{
    //@ let k = begin_lifetime();
    {
        //@ let_lft 'a = k;
        unsafe { drop_with_guard/*@::<T, A, 'a>@*/(iter) };
    }
    //@ end_lifetime(k);
    //@ borrow_end(k, drop_guard_slot(iter, before));
    //@ open drop_guard_slot::<T, A>(iter, before)();
}

fn drop_nonempty_iter()
//@ req thread_token(currentThread);
//@ ens thread_token(currentThread);
{
    let mut iter = core::mem::ManuallyDrop::new(unsafe { remaining_bytes(6, 2) });
    //@ close_points_to(&iter);
    unsafe { drop_generic_iter(&mut iter) };
    //@ open_points_to(&iter);
}
