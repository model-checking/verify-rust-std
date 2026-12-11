use core::marker::PhantomData;
use core::ptr::NonNull;
//@ use std::ptr::NonNull;

/// Models a reborrow of some unique reference, when you know that the reborrow
/// and all its descendants (i.e., all pointers and references derived from it)
/// will not be used any more at some point, after which you want to use the
/// original unique reference again.
///
/// The borrow checker usually handles this stacking of borrows for you, but
/// some control flows that accomplish this stacking are too complicated for
/// the compiler to follow. A `DormantMutRef` allows you to check borrowing
/// yourself, while still expressing its stacked nature, and encapsulating
/// the raw pointer code needed to do this without undefined behavior.
pub(super) struct DormantMutRef<'a, T> {
    ptr: NonNull<T>,
    _marker: PhantomData<&'a mut T>,
}

/*@
// A dormant cursor owns no access to its pointee. The live reborrow and the
// token that restores its lender are accounted for separately.
pred<'a, T> <btree::borrow::DormantMutRef<'a, T>>.own(t, dormant) =
    dormant.ptr.as_ptr() as usize != 0;

lem btree::borrow::DormantMutRef_own_mono<'a0, 'a1, T>()
    req type_interp::<T>() &*&
        btree::borrow::DormantMutRef_own::<'a0, T>(?t, ?cursor) &*&
        lifetime_inclusion('a1, 'a0) == true;
    ens type_interp::<T>() &*&
        btree::borrow::DormantMutRef_own::<'a1, T>(t, btree::borrow::DormantMutRef::<'a1, T> { ptr: upcast(cursor.ptr) });
{
    open btree::borrow::DormantMutRef_own::<'a0, T>(t, cursor);
    close btree::borrow::DormantMutRef_own::<'a1, T>(t, btree::borrow::DormantMutRef::<'a1, T> { ptr: upcast(cursor.ptr) });
}

lem btree::borrow::DormantMutRef_drop<'a, T>()
    req btree::borrow::DormantMutRef_own::<'a, T>(?t, ?cursor);
    ens true;
{
    open btree::borrow::DormantMutRef_own::<'a, T>(t, cursor);
}

lem btree::borrow::DormantMutRef_send<'a, T>(t1: thread_id_t)
    req type_interp::<T>() &*& is_Send(typeid(btree::borrow::DormantMutRef<'a, T>)) == true &*&
        btree::borrow::DormantMutRef_own::<'a, T>(?t, ?cursor);
    ens type_interp::<T>() &*& btree::borrow::DormantMutRef_own::<'a, T>(t1, cursor);
{
    open btree::borrow::DormantMutRef_own::<'a, T>(t, cursor);
    close btree::borrow::DormantMutRef_own::<'a, T>(t1, cursor);
}
@*/
unsafe impl<'a, T> Sync for DormantMutRef<'a, T> where &'a mut T: Sync {}
unsafe impl<'a, T> Send for DormantMutRef<'a, T> where &'a mut T: Send {}

impl<'a, T> DormantMutRef<'a, T> {
    /// Capture a unique borrow, and immediately reborrow it. For the compiler,
    /// the lifetime of the new reference is the same as the lifetime of the
    /// original reference, but you promise to use it for a shorter period.
    pub(super) fn new(t: &'a mut T) -> (&'a mut T, Self) /*@
        req thread_token(?thread) &*&
            full_borrow('a, <T>.full_borrow_content(thread, t)) &*&
            exists::<lifetime_t>(?active) &*& lifetime_inclusion(active, 'a) == true &*&
            [?q]lifetime_token(active);
    @*//*@
        ens thread_token(thread) &*& [q]lifetime_token(active) &*&
            result.1.ptr.as_ptr() == t &*&
            full_borrow(active, <T>.full_borrow_content(thread, result.0)) &*&
            end_reborrow_token(active, 'a, <T>.full_borrow_content(thread, t));
    @*//*@ on_unwind_ens false; @*//*@
        safety_proof {
            close exists('a);
            let outcome = call();
            match outcome {
                returning(r) => {
                    close_ref_mut_own::<'a, T>(currentThread, r.0);
                    close DormantMutRef_own::<'a, T>(currentThread, r.1);
                    close_tuple_2_own(currentThread, r.0, r.1);
                    leak end_reborrow_token('a, 'a, <T>.full_borrow_content(currentThread, t));
                }
                unwinding => {}
            }
        }
    @*/{
        //@ open exists(active);
        //@ reborrow(active, 'a, <T>.full_borrow_content(thread, t));
        //@ open_full_borrow(q, active, <T>.full_borrow_content(thread, t));
        //@ open_full_borrow_content(thread, t);
        //@ points_to_limits(t);
        //@ close_full_borrow_content(thread, t);
        //@ close_full_borrow(<T>.full_borrow_content(thread, t));
        let ptr = NonNull::from(t);
        // SAFETY: we hold the borrow throughout 'a via `_marker`, and we expose
        // only this reference, so it is unique.
        let new_ref = unsafe { &mut *ptr.as_ptr() };
        (new_ref, Self { ptr, _marker: PhantomData })
    }

    /// Revert to the unique borrow initially captured.
    ///
    /// # Safety
    ///
    /// The reborrow must have ended, i.e., the reference returned by `new` and
    /// all pointers and references derived from it, must not be used anymore.
    pub(super) unsafe fn awaken(self) -> &'a mut T /*@
        req thread_token(?t) &*&
            end_reborrow_token(?previous, 'a, <T>.full_borrow_content(t, self.ptr.as_ptr())) &*&
            [_]lifetime_dead_token(previous);
    @*//*@
        ens thread_token(t) &*& result == self.ptr.as_ptr() &*&
            full_borrow('a, <T>.full_borrow_content(t, result));
    @*//*@ on_unwind_ens false; @*/{
        //@ end_reborrow(previous, 'a, <T>.full_borrow_content(t, self.ptr.as_ptr()));
        // SAFETY: our own safety conditions imply this reference is again unique.
        unsafe { &mut *self.ptr.as_ptr() }
    }

    /// Borrows a new mutable reference from the unique borrow initially captured.
    ///
    /// # Safety
    ///
    /// The reborrow must have ended, i.e., the reference returned by `new` and
    /// all pointers and references derived from it, must not be used anymore.
    pub(super) unsafe fn reborrow(&mut self) -> &'a mut T /*@
        req (*self).ptr |-> ?ptr &*& thread_token(?t) &*&
            end_reborrow_token(?previous, 'a, <T>.full_borrow_content(t, ptr.as_ptr())) &*&
            [_]lifetime_dead_token(previous) &*& exists::<lifetime_t>(?active) &*&
            lifetime_inclusion(active, 'a) == true;
    @*//*@
        ens (*self).ptr |-> ptr &*& thread_token(t) &*& result == ptr.as_ptr() &*&
            full_borrow(active, <T>.full_borrow_content(t, result)) &*&
            end_reborrow_token(active, 'a, <T>.full_borrow_content(t, ptr.as_ptr()));
    @*//*@ on_unwind_ens false; @*/{
        //@ open exists(active);
        //@ end_reborrow(previous, 'a, <T>.full_borrow_content(t, ptr.as_ptr()));
        //@ reborrow(active, 'a, <T>.full_borrow_content(t, ptr.as_ptr()));
        // SAFETY: our own safety conditions imply this reference is again unique.
        unsafe { &mut *self.ptr.as_ptr() }
    }

    /// Borrows a new shared reference from the unique borrow initially captured.
    ///
    /// # Safety
    ///
    /// The reborrow must have ended, i.e., the reference returned by `new` and
    /// all pointers and references derived from it, must not be used anymore.
    pub(super) unsafe fn reborrow_shared(&self) -> &'a T /*@
        req [?f]((*self).ptr |-> ?ptr) &*& thread_token(?t) &*& type_interp::<T>() &*&
            end_reborrow_token(?previous, 'a, <T>.full_borrow_content(t, ptr.as_ptr())) &*&
            [_]lifetime_dead_token(previous) &*& exists::<lifetime_t>(?active) &*&
            lifetime_inclusion(active, 'a) == true &*& [?q]lifetime_token(active);
    @*//*@
        ens [f]((*self).ptr |-> ptr) &*& thread_token(t) &*& type_interp::<T>() &*&
            end_reborrow_token(active, 'a, <T>.full_borrow_content(t, ptr.as_ptr())) &*&
            [q/2]lifetime_token(active) &*& ref_origin(result) == ref_origin(ptr.as_ptr()) &*&
            close_frac_borrow_token(?f_tag, ref_initialized_(result), q/2, active) &*&
            [f_tag]ref_initialized(result) &*&
            [_](<T>.share)(active, t, result) &*& [_]frac_borrow(active, ref_initialized_(result));
    @*//*@ on_unwind_ens false; @*/{
        //@ open exists(active);
        //@ let origin = ptr.as_ptr();
        //@ end_reborrow(previous, 'a, <T>.full_borrow_content(t, origin));
        //@ reborrow(active, 'a, <T>.full_borrow_content(t, origin));
        //@ share_full_borrow(active, t, origin);
        //@ let tag = precreate_ref(origin);
        //@ init_ref_share(active, t, tag);
        //@ let ftag = open_frac_borrow(active, ref_initialized_(tag), q / 2);
        //@ open [ftag]ref_initialized_::<T>(tag)();
        // SAFETY: our own safety conditions imply this reference is again unique.
        unsafe { &*self.ptr.as_ptr() }
    }
}

#[cfg(test)]
mod tests;
