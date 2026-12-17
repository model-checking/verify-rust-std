//! Macros used by iterators of slice.

/// Convenience & performance macro for consuming the `end_or_len` field, by
/// giving a `(&mut) usize` or `(&mut) NonNull<T>` depending whether `T` is
/// or is not a ZST respectively.
///
/// Internally, this reads the `end` through a pointer-to-`NonNull` so that
/// it'll get the appropriate non-null metadata in the backend without needing
/// to call `assume` manually.
macro_rules! if_zst {
    (mut $this:ident, $len:ident => $zst_body:expr, $end:ident => $other_body:expr,) => {{
        #![allow(unused_unsafe)] // we're sometimes used within an unsafe block

        if T::IS_ZST {
            // SAFETY: for ZSTs, the pointer is storing a provenance-free length,
            // so consuming and updating it as a `usize` is fine.
            let $len = unsafe { &mut *(&raw mut $this.end_or_len).cast::<usize>() };
            $zst_body
        } else {
            // SAFETY: for non-ZSTs, the type invariant ensures it cannot be null
            let $end = unsafe { &mut *(&raw mut $this.end_or_len).cast::<NonNull<T>>() };
            $other_body
        }
    }};
    ($this:ident, $len:ident => $zst_body:expr, $end:ident => $other_body:expr,) => {{
        #![allow(unused_unsafe)] // we're sometimes used within an unsafe block

        if T::IS_ZST {
            let $len = $this.end_or_len.addr();
            $zst_body
        } else {
            // SAFETY: for non-ZSTs, the type invariant ensures it cannot be null
            let $end = unsafe { mem::transmute::<*const T, NonNull<T>>($this.end_or_len) };
            $other_body
        }
    }};
}

// Inlining is_empty and len makes a huge performance difference
macro_rules! is_empty {
    ($self: ident) => {
        if_zst!($self,
            len => len == 0,
            end => $self.ptr == end,
        )
    };
}

macro_rules! len {
    ($self: ident) => {{
        if_zst!($self,
            len => len,
            end => {
                // To get rid of some bounds checks (see `position`), we use ptr_sub instead of
                // offset_from (Tested by `codegen/slice-position-bounds-check`.)
                // SAFETY: by the type invariant pointers are aligned and `start <= end`
                unsafe { end.offset_from_unsigned($self.ptr) }
            },
        )
    }};
}

// The shared definition of the `Iter` and `IterMut` iterators
macro_rules! iterator {
    // PROOF: `IterMut` goes to the last arm, which is upstream's text with four contracts. The arm after this one is for `Iter`.
    (struct IterMut -> $($rest:tt)*) => { iterator! {@mut struct IterMut -> $($rest)*} };
    (
        struct $name:ident -> $ptr:ty,
        $elem:ty,
        $raw_mut:tt,
        {$( $mut_:tt )?},
        $into_ref:ident,
        $array_ref:ident,
        {$($extra:tt)*}
    ) => {
        impl<'a, T> $name<'a, T> {
            /// Returns the last element and moves the end of the iterator backwards by 1.
            ///
            /// # Safety
            ///
            /// The iterator must not be empty
            #[inline]
            #[cfg_attr(kani, kani::modifies(self))]
            #[safety::requires(!is_empty!(self))]
            #[safety::ensures(|_| self.is_safe())]
            unsafe fn next_back_unchecked(&mut self) -> $elem
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.iter_own_n(t, self0, ?n) &*& 1 <= n;
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.iter_own_n(t, self1, n - 1) &*& < <Self as std::iter::Iterator>::Item>.own(t, result) &*& <Self>.iter_is_mut(?m1) &*& ref_ready::<'a, T>(m1, result as *T);
            //@ on_unwind_ens false;
            {
                // SAFETY: the caller promised it's not empty, so
                // the offsetting is in-bounds and there's an element to return.
                unsafe {
                    //@ open <Self>.iter_own_n(t, self0, n);
                    //@ assert iter_rep::<'a, T>(?m, t, _, _, n);
                    let mut tmp = self.pre_dec_end(1);
                    //@ end_ref_mut_::<Self>();
                    //@ assert *self |-> ?self1;
                    //@ close <Self>.iter_own_n(t, self1, n - 1);
                    //@ let p = tmp.as_ptr();
                    //@ iter_elems_one::<'a, T>(p);
                    //@ let r_ = elem_deref_start::<'a, T>(p);
                    //@ open elem_deref_token::<'a, T>(m, t, p, r_, q);
                    let r = nonnull_deref!($into_ref, tmp);
                    // This arm is for `Iter` only (`IterMut` has the arm below), so m == false.
                    //@ elem_deref_end_shared::<'a, T>(r as *T);
                    //@ close_ref_own::<'a, T>(r as &'a T);
                    //@ close ref_ready::<'a, T>(m, r as *T);
                    //@ close <Self>.iter_is_mut(m);
                    r
                }
            }

            // Helper function for creating a slice from the iterator.
            #[inline(always)]
            // VERIFIED COPY: `unsafe`, unlike the original. For IterMut the type `&'a [T]` promises more than is true: the elements are
            // shared only while the iterator is borrowed. The contract says for how long: k.
            unsafe fn make_slice(&self) -> &'a [T]
            //@ req [?f](*self |-> ?self0) &*& [_]array_share::<T>(?k, ?t, self0.ptr.as_ptr(), ?n) &*& [?q]lifetime_token(k) &*& iter_inv::<T>(self0.ptr.as_ptr(), self0.end_or_len, n) == true;
            //@ ens [f](*self |-> self0) &*& [q]lifetime_token(k) &*& ref_origin(result as *T) == ref_origin(self0.ptr.as_ptr()) &*& result.len() == n &*& [_](<[T]>.share)(k, t, result);
            //@ on_unwind_ens false;
            {
                //@ iter_inv_facts::<T>(self0.ptr.as_ptr(), self0.end_or_len, n);
                //@ close exists::<usize>(n);
                //@ open_points_to(self);
                // SAFETY: the iterator was created from a slice with pointer
                // `self.ptr` and length `len!(self)`. This guarantees that all
                // the prerequisites for `from_raw_parts` are fulfilled.
                //@ produce_type_interp::<T>();
                //@ new_slice_begin::<T>(k, t, self0.ptr.as_ptr(), n);
                let r = unsafe { from_raw_parts(self.ptr.as_ptr(), len!(self)) };
                //@ new_slice_end::<T>(k, t, r);
                //@ leak type_interp::<T>();
                //@ close_points_to(self, f);
                //@ open exists::<usize>(n);
                r
            }

            // Helper function for moving the start of the iterator forwards by `offset` elements,
            // returning the old start.
            // Unsafe because the offset must not exceed `self.len()`.
            #[inline(always)]
            #[cfg_attr(kani, kani::modifies(self))]
            #[safety::requires(offset <= len!(self))]
            #[safety::ensures(|_| self.is_safe())]
            unsafe fn post_inc_start(&mut self, offset: usize) -> NonNull<T>
            //@ req *self |-> ?self0 &*& iter_rep::<'a, T>(?m, ?t, self0.ptr, self0.end_or_len, ?n) &*& offset <= n;
            //@ ens *self |-> ?self1 &*& iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, n - offset) &*& iter_elems::<'a, T>(m, t, self0.ptr.as_ptr(), offset) &*& result == self0.ptr;
            //@ on_unwind_ens false;
            {
                //@ open_points_to(self);
                //@ open iter_rep::<'a, T>(m, t, ?p0, ?e0, n);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, n);
                //@ produce_limits(offset);
                //@ iter_inv_advance::<T>(p, e0, n, offset);
                let old = self.ptr;

                //@ end_or_len_open::<T>(&(*self).end_or_len as **T);
                // SAFETY: the caller guarantees that `offset` doesn't exceed `self.len()`,
                // so this new pointer is inside `self` and thus guaranteed to be non-null.
                unsafe {
                    if_zst!(mut self,
                        // Using the intrinsic directly avoids emitting a UbCheck
                        len => *len = crate::intrinsics::unchecked_sub(*len, offset),
                        _end => self.ptr = self.ptr.add(offset),
                    );
                }
                //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_place_to_ptr::<T>(&(*self).end_or_len as **T); } else { std::ptr::NonNull_place_to_ptr::<T>(&(*self).end_or_len as **T); }
                //@ iter_elems_split::<'a, T>(p, offset);
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, n - offset);
                old
            }

            // Helper function for moving the end of the iterator backwards by `offset` elements,
            // returning the new end.
            // Unsafe because the offset must not exceed `self.len()`.
            #[inline(always)]
            #[cfg_attr(kani, kani::modifies(self))]
            #[safety::requires(offset <= len!(self))]
            #[safety::ensures(|_| self.is_safe())]
            unsafe fn pre_dec_end(&mut self, offset: usize) -> NonNull<T>
            //@ req *self |-> ?self0 &*& iter_rep::<'a, T>(?m, ?t, self0.ptr, self0.end_or_len, ?n) &*& offset <= n;
            //@ ens *self |-> ?self1 &*& iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, n - offset) &*& iter_elems::<'a, T>(m, t, result.as_ptr(), offset) &*& elems_in_limits::<T>(result.as_ptr(), offset) == true;
            //@ on_unwind_ens false;
            {
                //@ open_points_to(self);
                //@ open iter_rep::<'a, T>(m, t, ?p0, ?e0, n);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, n);
                //@ produce_limits(offset);
                //@ iter_inv_retreat::<T>(p, e0, n, offset);
                //@ end_or_len_open::<T>(&(*self).end_or_len as **T);
                let r = if_zst!(mut self,
                    // SAFETY: By our precondition, `offset` can be at most the
                    // current length, so the subtraction can never overflow.
                    len => unsafe {
                        // Using the intrinsic directly avoids emitting a UbCheck
                        *len = crate::intrinsics::unchecked_sub(*len, offset);
                        self.ptr
                    },
                    // SAFETY: the caller guarantees that `offset` doesn't exceed `self.len()`,
                    // which is guaranteed to not overflow an `isize`. Also, the resulting pointer
                    // is in bounds of `slice`, which fulfills the other requirements for `offset`.
                    end => unsafe {
                        *end = end.sub(offset);
                        *end
                    },
                );
                //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_place_to_ptr::<T>(&(*self).end_or_len as **T); } else { std::ptr::NonNull_place_to_ptr::<T>(&(*self).end_or_len as **T); }
                //@ iter_elems_split::<'a, T>(p, n - offset);
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, n - offset);
                r
            }
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<T> ExactSizeIterator for $name<'_, T> {
            #[inline(always)]
            fn len(&self) -> usize
            //@ req [_](<Self>.share)(?k, ?t, self) &*& [?q]lifetime_token(k);
            //@ ens [q]lifetime_token(k);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.share(k, t, self);
                //@ assert [_]iter_shr::<T>(?m, ?a, t, ?p0, ?e0, ?n);
                //@ open iter_shr::<T>(m, a, t, p0, e0, n);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, n);
                //@ let fq = shared_read::<Self>(self);
                //@ close exists::<usize>(n);
                let r = len!(self);
                //@ assert r == n;
                //@ open exists::<usize>(n);
                //@ shared_unread::<Self>(self);
                r
            }

            #[inline(always)]
            fn is_empty(&self) -> bool
            //@ req [_](<Self>.share)(?k, ?t, self) &*& [?q]lifetime_token(k);
            //@ ens [q]lifetime_token(k);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.share(k, t, self);
                //@ assert [_]iter_shr::<T>(?m, ?a, t, ?p0, ?e0, ?n);
                //@ open iter_shr::<T>(m, a, t, p0, e0, n);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, n);
                //@ let fq = shared_read::<Self>(self);
                //@ open_points_to(self);
                //@ let pr = precreate_ref(&(*self).ptr);
                //@ std::ptr::init_ref_NonNull(pr, 1/2);
                let r = is_empty!(self);
                //@ if std::mem::size_of::<T>() == 0 { leak ref_precreated_token(_, pr); }
                //@ std::ptr::end_ref_NonNull(pr);
                //@ close_points_to(self, fq);
                //@ shared_unread::<Self>(self);
                r
            }
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, T> Iterator for $name<'a, T> {
            type Item = $elem;

            #[inline]
            fn next(&mut self) -> Option<$elem>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0);
            /*@
            ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result) &*&
                match result { Option::None => iter_len::<T>(self0.ptr, self0.end_or_len) == 0, Option::Some(r_) => [_](<Self>.iter_item_ready)(r_ as *T) &*& 1 <= iter_len::<T>(self0.ptr, self0.end_or_len) &*& iter_len::<T>(self1.ptr, self1.end_or_len) == iter_len::<T>(self0.ptr, self0.end_or_len) - 1 };
            @*/
            // Nothing here panics: `without_provenance_mut` cannot (see ../../../TRUSTED-BASE.md).
            //@ on_unwind_ens false;
            {
                // intentionally not using the helpers because this is
                // one of the most mono'd things in the library.

                //@ open_points_to(self);
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?n);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, n);
                //@ iter_len_eq::<T>(p0, e0, n);
                //@ iter_inv_empty::<T>(p, e0, n);
                let ptr = self.ptr;
                let end_or_len = self.end_or_len;
                // SAFETY: See inner comments. (For some reason having multiple
                // block breaks inlining this -- if you can fix that please do!)
                unsafe {
                    if T::IS_ZST {
                        let len = end_or_len.addr();
                        if len == 0 {
                            //@ close_points_to(self);
                            //@ close iter_rep::<'a, T>(m, t, p0, e0, n);
                            //@ close <Self>.own(t, self0);
                            //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::None);
                            return None;
                        }
                        // SAFETY: just checked that it's not zero, so subtracting one
                        // cannot wrap.  (Ideally this would be `checked_sub`, which
                        // does the same thing internally, but as of 2025-02 that
                        // doesn't optimize quite as small in MIR.)
                        // The iterator is whole again before the call of `without_provenance_mut`.
                        //@ close_points_to(self);
                        //@ close iter_rep::<'a, T>(m, t, p0, e0, n);
                        //@ close <Self>.own(t, self0);
                        self.end_or_len = without_provenance_mut(len.unchecked_sub(1));
                        //@ open <Self>.own(t, self0);
                        //@ open iter_rep::<'a, T>(m, t, p0, e0, ?n1);
                        //@ iter_len_eq::<T>(p0, e0, n1);
                    } else {
                        // SAFETY: by type invariant, the `end_or_len` field is always
                        // non-null for a non-ZST pointee.  (This transmute ensures we
                        // get `!nonnull` metadata on the load of the field.)
                        if ptr == crate::intrinsics::transmute::<$ptr, NonNull<T>>(end_or_len) {
                            //@ close_points_to(self);
                            //@ close iter_rep::<'a, T>(m, t, p0, e0, n);
                            //@ close <Self>.own(t, self0);
                            //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::None);
                            return None;
                        }
                        //@ iter_inv_advance::<T>(p, e0, n, 1);
                        // SAFETY: since it's not empty, per the check above, moving
                        // forward one keeps us inside the slice, and this is valid.
                        self.ptr = ptr.add(1);
                    }
                    //@ iter_inv_advance::<T>(p, e0, n, 1);
                    //@ iter_elems_split::<'a, T>(p, 1);
                    //@ iter_elems_one::<'a, T>(p);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ iter_len_eq::<T>(self1.ptr, self1.end_or_len, n - 1);
                    //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, n - 1);
                    //@ close <Self>.own(t, self1);
                    // SAFETY: Now that we know it wasn't empty and we've moved past
                    // the first one (to avoid giving a duplicate `&mut` next time),
                    // we can give out a reference to it.
                    let mut tmp = ptr;
                    //@ let r_ = elem_deref_start::<'a, T>(p);
                    //@ open elem_deref_token::<'a, T>(m, t, p, r_, q);
                    let r = nonnull_deref!($into_ref, tmp);
                    //@ elem_deref_end_shared::<'a, T>(r as *T);
                    //@ close_ref_own::<'a, T>(r as &'a T);
                    //@ close <Self>.iter_item_ready(r as *T);
                    //@ leak <Self>.iter_item_ready(r as *T);
                    //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::Some(r));
                    Some(r)
                }
            }

            fn next_chunk<const N:usize>(&mut self) -> Result<[$elem; N], crate::array::IntoIter<$elem, N>> {
                if T::IS_ZST || len!(self) < N {
                    return crate::array::iter_next_chunk(self);
                }

                // SAFETY: the check above ensures len >= N
                unsafe {
                    let r = self
                        .post_inc_start(N)
                        .cast_array() // NonNull<T> -> NonNull<[T; N]>
                        // SAFETY: post_inc_start(N) insures we don't return overlapping `&mut`s
                        .$into_ref() // NonNull<[T; N]> -> &{mut} [T; N]
                        .$array_ref(); // must convert &{mut} [T; N] to [&{mut} T; N]

                    Ok(r)
                }
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>)
            //@ req thread_token(?t) &*& [_](<Self>.share)(?k, t, self) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& result.1 == std::option::Option::Some(result.0);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.share(k, t, self);
                //@ assert [_]iter_shr::<T>(?m, ?a, t, ?p0, ?e0, ?n);
                //@ open iter_shr::<T>(m, a, t, p0, e0, n);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, n);
                //@ let fq = shared_read::<Self>(self);
                //@ close exists::<usize>(n);
                let exact = len!(self);
                //@ open exists::<usize>(n);
                //@ shared_unread::<Self>(self);
                //@ close usize_own(t, exact);
                //@ close usize_own(t, exact);
                //@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(exact));
                let r = (exact, Some(exact));
                //@ close_tuple_2_own::<usize, std::option::Option<usize>>(t, r);
                r
            }

            #[inline]
            fn count(self) -> usize
            //@ req thread_token(?t) &*& <Self>.own(t, self);
            //@ ens thread_token(t);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.own(t, self);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?n);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, n);
                //@ leak iter_elems::<'a, T>(m, t, _, n);
                //@ close exists::<usize>(n);
                let r = len!(self);
                //@ open exists::<usize>(n);
                r
            }

            #[inline]
            fn nth(&mut self, n: usize) -> Option<$elem>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?len0);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, len0);
                //@ produce_limits(n);
                //@ close exists::<usize>(len0);
                let len_ = len!(self);
                //@ open exists::<usize>(len0);
                if n >= len_ {
                    //@ open_points_to(self);
                    //@ end_or_len_open::<T>(&(*self).end_or_len as **T);
                    // This iterator is now empty.
                    if_zst!(mut self,
                        len => *len = 0,
                        end => self.ptr = *end,
                    );
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_place_to_ptr::<T>(&(*self).end_or_len as **T); } else { std::ptr::NonNull_place_to_ptr::<T>(&(*self).end_or_len as **T); }
                    //@ iter_inv_advance::<T>(p, e0, len0, len0);
                    //@ iter_elems_split::<'a, T>(p, len0);
                    //@ leak iter_elems::<'a, T>(m, t, p, len0);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, 0);
                    //@ close <Self>.own(t, self1);
                    //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::None);
                    return None;
                }
                //@ close iter_rep::<'a, T>(m, t, p0, e0, len0);
                // SAFETY: We are in bounds. `post_inc_start` does the right thing even for ZSTs.
                unsafe {
                    self.post_inc_start(n);
                    //@ end_ref_mut_::<Self>();
                    //@ leak iter_elems::<'a, T>(m, t, p, n);
                    //@ assert *self |-> ?self1;
                    //@ open iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, len0 - n);
                    //@ iter_inv_advance::<T>(self1.ptr.as_ptr(), self1.end_or_len, len0 - n, 1);
                    //@ iter_inv_facts::<T>(self1.ptr.as_ptr(), self1.end_or_len, len0 - n);
                    //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, len0 - n);
                    let mut tmp = self.post_inc_start(1);
                    //@ end_ref_mut_::<Self>();
                    //@ assert *self |-> ?self2;
                    //@ close <Self>.own(t, self2);
                    //@ let p1 = tmp.as_ptr();
                    //@ iter_elems_one::<'a, T>(p1);
                    //@ let r_ = elem_deref_start::<'a, T>(p1);
                    //@ open elem_deref_token::<'a, T>(m, t, p1, r_, q);
                    let r = nonnull_deref!($into_ref, tmp);
                    //@ elem_deref_end_shared::<'a, T>(r as *T);
                    //@ close_ref_own::<'a, T>(r as &'a T);
                    //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::Some(r));
                    Some(r)
                }
            }

            #[inline]
            fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0);
            /*@
            ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result) &*&
                iter_len::<T>(self1.ptr, self1.end_or_len) == (if n < iter_len::<T>(self0.ptr, self0.end_or_len) { iter_len::<T>(self0.ptr, self0.end_or_len) - n } else { 0 }) &*&
                match result { Result::Ok(u_) => true, Result::Err(k_) => iter_len::<T>(self0.ptr, self0.end_or_len) < n &*& k_.get() == n - iter_len::<T>(self0.ptr, self0.end_or_len) };
            @*/
            //@ on_unwind_ens false;
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?len0);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, len0);
                //@ produce_limits(n);
                //@ close exists::<usize>(len0);
                let advance = cmp::min(len!(self), n);
                //@ open exists::<usize>(len0);
                //@ iter_len_eq::<T>(p0, e0, len0);
                //@ close iter_rep::<'a, T>(m, t, p0, e0, len0);
                // SAFETY: By construction, `advance` does not exceed `self.len()`.
                unsafe { self.post_inc_start(advance) };
                //@ end_ref_mut_::<Self>();
                //@ leak iter_elems::<'a, T>(m, t, p, advance);
                //@ assert *self |-> ?self1;
                //@ open iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, len0 - advance);
                //@ iter_len_eq::<T>(self1.ptr, self1.end_or_len, len0 - advance);
                //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, len0 - advance);
                //@ close <Self>.own(t, self1);
                match NonZero::new(n - advance) {
                    None => {
                        //@ close_tuple_0_own(t);
                        //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Ok(std_tuple_0_ {}));
                        Ok(())
                    }
                    Some(left) => {
                        //@ std::num::NonZero_usize_limits(left);
                        //@ std::num::close_NonZero_usize_own(t, left);
                        //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Err(left));
                        Err(left)
                    }
                }
            }

            #[inline]
            fn last(mut self) -> Option<$elem>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <Self>.own(t, self);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result);
            //@ on_unwind_ens false;
            {
                let r = self.next_back();
                //@ leak <Self>.own(t, _);
                r
            }

            #[inline]
            fn fold<B, F>(self, init: B, mut f: F) -> B
                where
                    F: FnMut(B, Self::Item) -> B,
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <Self>.own(t, self) &*& <B>.own(t, init) &*& <F>.own(t, f);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <B>.own(t, result);
            {
                // this implementation consists of the following optimizations compared to the
                // default implementation:
                // - do-while loop, as is llvm's preferred loop shape,
                //   see https://releases.llvm.org/16.0.0/docs/LoopTerminology.html#more-canonical-loops
                // - bumps an index instead of a pointer since the latter case inhibits
                //   some optimizations, see #111603
                // - avoids Option wrapping/matching
                //@ open <Self>.own(t, ?self0);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?n);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, n);
                //@ iter_inv_empty::<T>(p, e0, n);
                //@ open_points_to(&self);
                if is_empty!(self) {
                    //@ leak iter_elems::<'a, T>(m, t, p, n);
                    //@ close_points_to(&self, 1/2);
                    return init;
                }
                let mut acc = init;
                let mut i = 0;
                //@ close exists::<usize>(n);
                let len = len!(self);
                //@ open exists::<usize>(n);
                //@ iter_inv_end_at_start::<T>(p, e0, n);
                loop {
                    //@ inv thread_token(t) &*& [1/2]self.ptr |-> p0 &*& [q]lifetime_token('a) &*& <B>.own(t, acc) &*& f |-> ?f1 &*& <F>.own(t, f1) &*& 0 <= i &*& i < n &*& iter_elems::<'a, T>(m, t, p + i, n - i);
                    //@ iter_inv_advance::<T>(p, e0, n, i);
                    //@ iter_inv_advance::<T>(p, e0, n, i + 1);
                    //@ iter_elems_split::<'a, T>(p + i, 1);
                    //@ iter_elems_one::<'a, T>(p + i);
                    //@ let r_ = elem_deref_start::<'a, T>(p + i);
                    //@ open elem_deref_token::<'a, T>(m, t, p + i, r_, q);
                    //@ close_ref_own::<'a, T>(r_ as &'a T);
                    //@ close_tuple_2_own::<B, <Self as std::iter::Iterator>::Item>(t, std_tuple_2_::<B, <Self as std::iter::Iterator>::Item> { 0: acc, 1: r_ as <Self as std::iter::Iterator>::Item });
                    // SAFETY: the loop iterates `i in 0..len`, which always is in bounds of
                    // the slice allocation
                    acc = f/*@::<F, (B, <Self as std::iter::Iterator>::Item), 'static>@*/(acc, unsafe { & $( $mut_ )? *self.ptr.add(i).as_ptr() });
                    //@ if !m { elem_deref_end_shared::<'a, T>(r_); }
                    // SAFETY: `i` can't overflow since it'll only reach usize::MAX if the
                    // slice had that length, in which case we'll break out of the loop
                    // after the increment
                    i = unsafe { i.unchecked_add(1) };
                    if i == len {
                        break;
                    }
                }
                //@ leak iter_elems::<'a, T>(m, t, _, _);
                //@ close_points_to(&self, 1/2);
                acc
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile.
            #[inline]
            fn for_each<F>(mut self, mut f: F)
            where
                Self: Sized,
                F: FnMut(Self::Item),
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <Self>.own(t, self) &*& <F>.own(t, f);
            // The iterator is handed back, also after a panic, so that the safety_proof drops it on both paths.
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <Self>.own(t, ?self2);
            // The closure (and dropping it) may panic.
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& <Self>.own(t, ?self2);
            /*@
            safety_proof {
                let r = call();
                leak <Self>.own(_t, _);
            }
            @*/
            {
                loop {
                    //@ inv thread_token(t) &*& [q]lifetime_token('a) &*& self |-> ?self1 &*& <Self>.own(t, self1) &*& f |-> ?f1 &*& <F>.own(t, f1);
                    let Some(x) = self.next() else { break };
                    //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
                    //@ open [_]<Self>.iter_item_ready(x as *T);
                    //@ close_tuple_1_own::< <Self as std::iter::Iterator>::Item>(t, std_tuple_1_::< <Self as std::iter::Iterator>::Item> { 0: x });
                    f/*@::<F, (<Self as std::iter::Iterator>::Item,), 'static>@*/(x);
                    //@ open_tuple_0_own(t);
                };
                //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile.
            #[inline]
            fn all<F>(&mut self, mut f: F) -> bool
            where
                Self: Sized,
                F: FnMut(Self::Item) -> bool,
            {
                while let Some(x) = self.next() {
                    if !f(x) {
                        return false;
                    }
                }
                true
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile.
            #[inline]
            fn any<F>(&mut self, mut f: F) -> bool
            where
                Self: Sized,
                F: FnMut(Self::Item) -> bool,
            {
                while let Some(x) = self.next() {
                    if f(x) {
                        return true;
                    }
                }
                false
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile.
            #[inline]
            fn find<P>(&mut self, mut predicate: P) -> Option<Self::Item>
            where
                Self: Sized,
                P: FnMut(&Self::Item) -> bool,
            {
                while let Some(x) = self.next() {
                    if predicate(&x) {
                        return Some(x);
                    }
                }
                None
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile.
            #[inline]
            fn find_map<B, F>(&mut self, mut f: F) -> Option<B>
            where
                Self: Sized,
                F: FnMut(Self::Item) -> Option<B>,
            {
                while let Some(x) = self.next() {
                    if let Some(y) = f(x) {
                        return Some(y);
                    }
                }
                None
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile. Also, the `assume` avoids a bounds check.
            #[inline]
            fn position<P>(&mut self, mut predicate: P) -> Option<usize> where
                Self: Sized,
                P: FnMut(Self::Item) -> bool,
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0) &*& <P>.own(t, predicate);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::option::Option<usize>>.own(t, result) &*& match result { Option::None => true, Option::Some(i_) => i_ < iter_len::<T>(self0.ptr, self0.end_or_len) };
            // The closure (and dropping it) may panic. The iterator is then valid, with no more elements than at the start.
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& iter_len::<T>(self1.ptr, self1.end_or_len) <= iter_len::<T>(self0.ptr, self0.end_or_len);
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?len0);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, len0);
                //@ iter_len_eq::<T>(p0, e0, len0);
                //@ close exists::<usize>(len0);
                let n = len!(self);
                //@ open exists::<usize>(len0);
                //@ close iter_rep::<'a, T>(m, t, p0, e0, len0);
                //@ close <Self>.own(t, self0);
                let mut i = 0;
                loop {
                    //@ inv thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& predicate |-> ?pr &*& <P>.own(t, pr) &*& 0 <= i &*& i + iter_len::<T>(self1.ptr, self1.end_or_len) == n;
                    let Some(x) = self.next() else { break };
                    //@ end_ref_mut_::<Self>();
                    //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
                    //@ open [_]<Self>.iter_item_ready(x as *T);
                    //@ close_tuple_1_own::< <Self as std::iter::Iterator>::Item>(t, std_tuple_1_::< <Self as std::iter::Iterator>::Item> { 0: x });
                    let b = predicate/*@::<P, (<Self as std::iter::Iterator>::Item,), 'static>@*/(x);
                    //@ leak <bool>.own(t, b);
                    if b {
                        // SAFETY: we are guaranteed to be in bounds by the loop invariant:
                        // when `i >= n`, `self.next()` returns `None` and the loop breaks.
                        unsafe { assert_unchecked(i < n) };
                        //@ close usize_own(t, i);
                        //@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(i));
                        return Some(i);
                    }
                    i += 1;
                };
                //@ end_ref_mut_::<Self>();
                //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
                //@ close <std::option::Option<usize>>.own(t, std::option::Option::None);
                None
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile. Also, the `assume` avoids a bounds check.
            #[inline]
            fn rposition<P>(&mut self, mut predicate: P) -> Option<usize> where
                P: FnMut(Self::Item) -> bool,
                Self: Sized + ExactSizeIterator + DoubleEndedIterator
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0) &*& <P>.own(t, predicate);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::option::Option<usize>>.own(t, result) &*& match result { Option::None => true, Option::Some(i_) => i_ < iter_len::<T>(self0.ptr, self0.end_or_len) };
            // The closure (and dropping it) may panic. The iterator is then valid, with no more elements than at the start.
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& iter_len::<T>(self1.ptr, self1.end_or_len) <= iter_len::<T>(self0.ptr, self0.end_or_len);
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?len0);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, len0);
                //@ iter_len_eq::<T>(p0, e0, len0);
                //@ close exists::<usize>(len0);
                let n = len!(self);
                //@ open exists::<usize>(len0);
                //@ close iter_rep::<'a, T>(m, t, p0, e0, len0);
                //@ close <Self>.own(t, self0);
                let mut i = n;
                loop {
                    //@ inv thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& predicate |-> ?pr &*& <P>.own(t, pr) &*& i <= n &*& i == iter_len::<T>(self1.ptr, self1.end_or_len);
                    let Some(x) = self.next_back() else { break };
                    //@ end_ref_mut_::<Self>();
                    //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
                    //@ open [_]<Self>.iter_item_ready(x as *T);
                    i -= 1;
                    //@ close_tuple_1_own::< <Self as std::iter::Iterator>::Item>(t, std_tuple_1_::< <Self as std::iter::Iterator>::Item> { 0: x });
                    let b = predicate/*@::<P, (<Self as std::iter::Iterator>::Item,), 'static>@*/(x);
                    //@ leak <bool>.own(t, b);
                    if b {
                        // SAFETY: `i` must be lower than `n` since it starts at `n`
                        // and is only decreasing.
                        unsafe { assert_unchecked(i < n) };
                        //@ close usize_own(t, i);
                        //@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(i));
                        return Some(i);
                    }
                };
                //@ end_ref_mut_::<Self>();
                //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
                //@ close <std::option::Option<usize>>.own(t, std::option::Option::None);
                None
            }

            #[inline]
            #[safety::requires(idx < len!(self))]
            unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
                // SAFETY: the caller must guarantee that `i` is in bounds of
                // the underlying slice, so `i` cannot overflow an `isize`, and
                // the returned references is guaranteed to refer to an element
                // of the slice and thus guaranteed to be valid.
                //
                // Also note that the caller also guarantees that we're never
                // called with the same index again, and that no other methods
                // that will access this subslice are called, so it is valid
                // for the returned reference to be mutable in the case of
                // `IterMut`
                unsafe { & $( $mut_ )? * self.ptr.as_ptr().add(idx) }
            }

            $($extra)*
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, T> DoubleEndedIterator for $name<'a, T> {
            #[inline]
            fn next_back(&mut self) -> Option<$elem>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0);
            /*@
            ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result) &*&
                match result { Option::None => iter_len::<T>(self0.ptr, self0.end_or_len) == 0, Option::Some(r_) => [_](<Self>.iter_item_ready)(r_ as *T) &*& 1 <= iter_len::<T>(self0.ptr, self0.end_or_len) &*& iter_len::<T>(self1.ptr, self1.end_or_len) == iter_len::<T>(self0.ptr, self0.end_or_len) - 1 };
            @*/
            //@ on_unwind_ens false;
            {
                // could be implemented with slices, but this avoids bounds checks

                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?n);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, n);
                //@ iter_len_eq::<T>(p0, e0, n);
                //@ open_points_to(self);
                //@ let pr = precreate_ref(&(*self).ptr);
                //@ std::ptr::init_ref_NonNull(pr, 1/2);
                // SAFETY: The call to `next_back_unchecked`
                // is safe since we check if the iterator is empty first.
                unsafe {
                    let empty = is_empty!(self);
                    //@ if std::mem::size_of::<T>() == 0 { leak ref_precreated_token(_, pr); }
                    //@ std::ptr::end_ref_NonNull(pr);
                    //@ close_points_to(self);
                    //@ iter_inv_empty::<T>(p0.as_ptr(), e0, n);
                    //@ close iter_rep::<'a, T>(m, t, p0, e0, n);
                    if empty {
                        //@ close <Self>.own(t, self0);
                        //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::None);
                        None
                    } else {
                        //@ close <Self>.iter_own_n(t, self0, n);
                        let r = self.next_back_unchecked();
                        //@ end_ref_mut_::<Self>();
                        //@ open <Self>.iter_is_mut(_);
                        //@ open ref_ready::<'a, T>(_, r as *T);
                        //@ assert *self |-> ?self1;
                        //@ open <Self>.iter_own_n(t, self1, n - 1);
                        //@ open iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, n - 1);
                        //@ iter_len_eq::<T>(self1.ptr, self1.end_or_len, n - 1);
                        //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, n - 1);
                        //@ close <Self>.own(t, self1);
                        //@ close <Self>.iter_item_ready(r as *T);
                        //@ leak <Self>.iter_item_ready(r as *T);
                        //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::Some(r));
                        Some(r)
                    }
                }
            }

            #[inline]
            fn nth_back(&mut self, n: usize) -> Option<$elem>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?len0);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, len0);
                //@ produce_limits(n);
                //@ close exists::<usize>(len0);
                let len_ = len!(self);
                //@ open exists::<usize>(len0);
                if n >= len_ {
                    //@ open_points_to(self);
                    //@ end_or_len_open::<T>(&(*self).end_or_len as **T);
                    // This iterator is now empty.
                    if_zst!(mut self,
                        len => *len = 0,
                        end => *end = self.ptr,
                    );
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_place_to_ptr::<T>(&(*self).end_or_len as **T); } else { std::ptr::NonNull_place_to_ptr::<T>(&(*self).end_or_len as **T); }
                    //@ iter_inv_retreat::<T>(p, e0, len0, len0);
                    //@ iter_inv_end_at_start::<T>(p, e0, len0);
                    //@ iter_elems_split::<'a, T>(p, 0);
                    //@ leak iter_elems::<'a, T>(m, t, _, len0 - 0);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, 0);
                    //@ close <Self>.own(t, self1);
                    //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::None);
                    return None;
                }
                //@ close iter_rep::<'a, T>(m, t, p0, e0, len0);
                // SAFETY: We are in bounds. `pre_dec_end` does the right thing even for ZSTs.
                unsafe {
                    self.pre_dec_end(n);
                    //@ end_ref_mut_::<Self>();
                    //@ leak iter_elems::<'a, T>(m, t, _, n);
                    //@ assert *self |-> ?self1;
                    //@ close <Self>.iter_own_n(t, self1, len0 - n);
                    let r = self.next_back_unchecked();
                    //@ end_ref_mut_::<Self>();
                    //@ open <Self>.iter_is_mut(_);
                    //@ open ref_ready::<'a, T>(_, r as *T);
                    //@ assert *self |-> ?self2;
                    //@ open <Self>.iter_own_n(t, self2, len0 - n - 1);
                    //@ close <Self>.own(t, self2);
                    //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::Some(r));
                    Some(r)
                }
            }

            #[inline]
            fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0);
            /*@
            ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result) &*&
                iter_len::<T>(self1.ptr, self1.end_or_len) == (if n < iter_len::<T>(self0.ptr, self0.end_or_len) { iter_len::<T>(self0.ptr, self0.end_or_len) - n } else { 0 }) &*&
                match result { Result::Ok(u_) => true, Result::Err(k_) => iter_len::<T>(self0.ptr, self0.end_or_len) < n &*& k_.get() == n - iter_len::<T>(self0.ptr, self0.end_or_len) };
            @*/
            //@ on_unwind_ens false;
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?len0);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, len0);
                //@ produce_limits(n);
                //@ close exists::<usize>(len0);
                let advance = cmp::min(len!(self), n);
                //@ open exists::<usize>(len0);
                //@ iter_len_eq::<T>(p0, e0, len0);
                //@ close iter_rep::<'a, T>(m, t, p0, e0, len0);
                // SAFETY: By construction, `advance` does not exceed `self.len()`.
                unsafe { self.pre_dec_end(advance) };
                //@ end_ref_mut_::<Self>();
                //@ leak iter_elems::<'a, T>(m, t, _, advance);
                //@ assert *self |-> ?self1;
                //@ open iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, len0 - advance);
                //@ iter_len_eq::<T>(self1.ptr, self1.end_or_len, len0 - advance);
                //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, len0 - advance);
                //@ close <Self>.own(t, self1);
                match NonZero::new(n - advance) {
                    None => {
                        //@ close_tuple_0_own(t);
                        //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Ok(std_tuple_0_ {}));
                        Ok(())
                    }
                    Some(left) => {
                        //@ std::num::NonZero_usize_limits(left);
                        //@ std::num::close_NonZero_usize_own(t, left);
                        //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Err(left));
                        Err(left)
                    }
                }
            }
        }

        #[stable(feature = "fused", since = "1.26.0")]
        impl<T> FusedIterator for $name<'_, T> {}

        #[unstable(feature = "trusted_len", issue = "37572")]
        unsafe impl<T> TrustedLen for $name<'_, T> {}

        #[stable(feature = "default_iters", since = "1.70.0")]
        impl<T> Default for $name<'_, T> {
            /// Creates an empty slice iterator.
            ///
            /// ```
            #[doc = concat!("# use core::slice::", stringify!($name), ";")]
            #[doc = concat!("let iter: ", stringify!($name<'_, u8>), " = Default::default();")]
            /// assert_eq!(iter.len(), 0);
            /// ```
            fn default() -> Self {
                $name::new(& $( $mut_ )? []) // PREP: was (& $( $mut_ )? []).into_iter(), the same call inlined
            }
        }
    };
    // PROOF: upstream's arm again, for `IterMut` only. The refinement checker compares the functions with upstream's. Only `len`, `is_empty`, `size_hint` and
    // `count` have a contract here, the same as above. The others have none, so they are not checked and nothing is claimed for them: VeriFast refuses those
    // that make a `&mut` to an element, with -track_ref_mut (G235, group B).
    (
        @mut struct $name:ident -> $ptr:ty,
        $elem:ty,
        $raw_mut:tt,
        {$( $mut_:tt )?},
        $into_ref:ident,
        $array_ref:ident,
        {$($extra:tt)*}
    ) => {
        impl<'a, T> $name<'a, T> {
            /// Returns the last element and moves the end of the iterator backwards by 1.
            ///
            /// # Safety
            ///
            /// The iterator must not be empty
            #[inline]
            #[cfg_attr(kani, kani::modifies(self))]
            #[safety::requires(!is_empty!(self))]
            #[safety::ensures(|_| self.is_safe())]
            unsafe fn next_back_unchecked(&mut self) -> $elem
            // Asks only for the last element (see iter_last).
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& iter_range::<T>(self0.ptr, self0.end_or_len, ?n) &*& 1 <= n &*& iter_elems::<'a, T>(true, t, self0.ptr.as_ptr() + (n - 1), 1);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& self1.ptr == self0.ptr &*& iter_range::<T>(self1.ptr, self1.end_or_len, n - 1) &*& ref_mut_end_token::<T>(result as *T, ?y) &*& ref_mut_end_token::<T>(y, ?x) &*& close_full_borrow_token_strong_('a, <T>.full_borrow_content(t, x), q) &*& *(result as *T) |-> ?v &*& <T>.own(t, v);
            //@ on_unwind_ens false;
            {
                // SAFETY: the caller promised it's not empty, so
                // the offsetting is in-bounds and there's an element to return.
                unsafe {
                    let mut tmp = self.pre_dec_end(1);
                    //@ end_ref_mut_::<Self>();
                    //@ let p = tmp.as_ptr();
                    //@ iter_elems_one::<'a, T>(p);
                    //@ elem_lend_begin::<'a, T>(p);
                    let r = nonnull_deref!($into_ref, tmp);
                    //@ lend_step::<'a, T>(t, p, r as *T);
                    r
                }
            }

            // Helper function for creating a slice from the iterator.
            #[inline(always)]
            fn make_slice(&self) -> &'a [T] {
                // SAFETY: the iterator was created from a slice with pointer
                // `self.ptr` and length `len!(self)`. This guarantees that all
                // the prerequisites for `from_raw_parts` are fulfilled.
                unsafe { from_raw_parts(self.ptr.as_ptr(), len!(self)) }
            }

            // Helper function for moving the start of the iterator forwards by `offset` elements,
            // returning the old start.
            // Unsafe because the offset must not exceed `self.len()`.
            #[inline(always)]
            #[cfg_attr(kani, kani::modifies(self))]
            #[safety::requires(offset <= len!(self))]
            #[safety::ensures(|_| self.is_safe())]
            unsafe fn post_inc_start(&mut self, offset: usize) -> NonNull<T>
            //@ req *self |-> ?self0 &*& iter_rep::<'a, T>(?m, ?t, self0.ptr, self0.end_or_len, ?n) &*& offset <= n;
            //@ ens *self |-> ?self1 &*& iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, n - offset) &*& iter_elems::<'a, T>(m, t, self0.ptr.as_ptr(), offset) &*& result == self0.ptr;
            //@ on_unwind_ens false;
            {
                //@ open_points_to(self);
                //@ open iter_rep::<'a, T>(m, t, ?p0, ?e0, n);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, n);
                //@ produce_limits(offset);
                //@ iter_inv_advance::<T>(p, e0, n, offset);
                let old = self.ptr;

                //@ end_or_len_open::<T>(&(*self).end_or_len as **T);
                // SAFETY: the caller guarantees that `offset` doesn't exceed `self.len()`,
                // so this new pointer is inside `self` and thus guaranteed to be non-null.
                unsafe {
                    if_zst!(mut self,
                        // Using the intrinsic directly avoids emitting a UbCheck
                        len => *len = crate::intrinsics::unchecked_sub(*len, offset),
                        _end => self.ptr = self.ptr.add(offset),
                    );
                }
                //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_place_to_ptr::<T>(&(*self).end_or_len as **T); } else { std::ptr::NonNull_place_to_ptr::<T>(&(*self).end_or_len as **T); }
                //@ iter_elems_split::<'a, T>(p, offset);
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, n - offset);
                old
            }

            // Helper function for moving the end of the iterator backwards by `offset` elements,
            // returning the new end.
            // Unsafe because the offset must not exceed `self.len()`.
            #[inline(always)]
            #[cfg_attr(kani, kani::modifies(self))]
            #[safety::requires(offset <= len!(self))]
            #[safety::ensures(|_| self.is_safe())]
            unsafe fn pre_dec_end(&mut self, offset: usize) -> NonNull<T>
            // Only moves a pointer, so it asks for no elements.
            //@ req *self |-> ?self0 &*& iter_range::<T>(self0.ptr, self0.end_or_len, ?n) &*& offset <= n;
            //@ ens *self |-> ?self1 &*& self1.ptr == self0.ptr &*& iter_range::<T>(self1.ptr, self1.end_or_len, n - offset) &*& result.as_ptr() == self0.ptr.as_ptr() + (n - offset) &*& elems_in_limits::<T>(result.as_ptr(), offset) == true;
            //@ on_unwind_ens false;
            {
                //@ open_points_to(self);
                //@ open iter_range::<T>(?p0, ?e0, n);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, n);
                //@ produce_limits(offset);
                //@ iter_inv_retreat::<T>(p, e0, n, offset);
                //@ end_or_len_open::<T>(&(*self).end_or_len as **T);
                let r = if_zst!(mut self,
                    // SAFETY: By our precondition, `offset` can be at most the
                    // current length, so the subtraction can never overflow.
                    len => unsafe {
                        // Using the intrinsic directly avoids emitting a UbCheck
                        *len = crate::intrinsics::unchecked_sub(*len, offset);
                        self.ptr
                    },
                    // SAFETY: the caller guarantees that `offset` doesn't exceed `self.len()`,
                    // which is guaranteed to not overflow an `isize`. Also, the resulting pointer
                    // is in bounds of `slice`, which fulfills the other requirements for `offset`.
                    end => unsafe {
                        *end = end.sub(offset);
                        *end
                    },
                );
                //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_place_to_ptr::<T>(&(*self).end_or_len as **T); } else { std::ptr::NonNull_place_to_ptr::<T>(&(*self).end_or_len as **T); }
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close iter_range::<T>(self1.ptr, self1.end_or_len, n - offset);
                r
            }
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<T> ExactSizeIterator for $name<'_, T> {
            #[inline(always)]
            fn len(&self) -> usize
            //@ req [_](<Self>.share)(?k, ?t, self) &*& [?q]lifetime_token(k);
            //@ ens [q]lifetime_token(k);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.share(k, t, self);
                //@ assert [_]iter_shr::<T>(?m, ?a, t, ?p0, ?e0, ?n);
                //@ open iter_shr::<T>(m, a, t, p0, e0, n);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, n);
                //@ let fq = shared_read::<Self>(self);
                //@ close exists::<usize>(n);
                let r = len!(self);
                //@ assert r == n;
                //@ open exists::<usize>(n);
                //@ shared_unread::<Self>(self);
                r
            }

            #[inline(always)]
            fn is_empty(&self) -> bool
            //@ req [_](<Self>.share)(?k, ?t, self) &*& [?q]lifetime_token(k);
            //@ ens [q]lifetime_token(k);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.share(k, t, self);
                //@ assert [_]iter_shr::<T>(?m, ?a, t, ?p0, ?e0, ?n);
                //@ open iter_shr::<T>(m, a, t, p0, e0, n);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, n);
                //@ let fq = shared_read::<Self>(self);
                //@ open_points_to(self);
                //@ let pr = precreate_ref(&(*self).ptr);
                //@ std::ptr::init_ref_NonNull(pr, 1/2);
                let r = is_empty!(self);
                //@ if std::mem::size_of::<T>() == 0 { leak ref_precreated_token(_, pr); }
                //@ std::ptr::end_ref_NonNull(pr);
                //@ close_points_to(self, fq);
                //@ shared_unread::<Self>(self);
                r
            }
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, T> Iterator for $name<'a, T> {
            type Item = $elem;

            #[inline]
            fn next(&mut self) -> Option<$elem>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0);
            /*@
            ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result) &*&
                match result { Option::None => iter_len::<T>(self0.ptr, self0.end_or_len) == 0, Option::Some(r_) => [_](<Self>.iter_item_ready)(r_ as *T) &*& 1 <= iter_len::<T>(self0.ptr, self0.end_or_len) &*& iter_len::<T>(self1.ptr, self1.end_or_len) == iter_len::<T>(self0.ptr, self0.end_or_len) - 1 };
            @*/
            // Nothing here panics: `without_provenance_mut` cannot (see ../../../TRUSTED-BASE.md).
            //@ on_unwind_ens false;
            {
                // intentionally not using the helpers because this is
                // one of the most mono'd things in the library.

                //@ open_points_to(self);
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(true, t, ?p0, ?e0, ?n);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, n);
                //@ iter_len_eq::<T>(p0, e0, n);
                //@ iter_inv_empty::<T>(p, e0, n);
                let ptr = self.ptr;
                let end_or_len = self.end_or_len;
                // SAFETY: See inner comments. (For some reason having multiple
                // block breaks inlining this -- if you can fix that please do!)
                unsafe {
                    if T::IS_ZST {
                        let len = end_or_len.addr();
                        if len == 0 {
                            //@ close_points_to(self);
                            //@ close iter_rep::<'a, T>(true, t, p0, e0, n);
                            //@ close <Self>.own(t, self0);
                            //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::None);
                            return None;
                        }
                        // SAFETY: just checked that it's not zero, so subtracting one
                        // cannot wrap.  (Ideally this would be `checked_sub`, which
                        // does the same thing internally, but as of 2025-02 that
                        // doesn't optimize quite as small in MIR.)
                        // The iterator is whole again before the call of `without_provenance_mut`.
                        //@ close_points_to(self);
                        //@ close iter_rep::<'a, T>(true, t, p0, e0, n);
                        //@ close <Self>.own(t, self0);
                        self.end_or_len = without_provenance_mut(len.unchecked_sub(1));
                        //@ open <Self>.own(t, self0);
                        //@ open iter_rep::<'a, T>(true, t, p0, e0, ?n1);
                        //@ iter_len_eq::<T>(p0, e0, n1);
                    } else {
                        // SAFETY: by type invariant, the `end_or_len` field is always
                        // non-null for a non-ZST pointee.  (This transmute ensures we
                        // get `!nonnull` metadata on the load of the field.)
                        if ptr == crate::intrinsics::transmute::<$ptr, NonNull<T>>(end_or_len) {
                            //@ close_points_to(self);
                            //@ close iter_rep::<'a, T>(true, t, p0, e0, n);
                            //@ close <Self>.own(t, self0);
                            //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::None);
                            return None;
                        }
                        //@ iter_inv_advance::<T>(p, e0, n, 1);
                        // SAFETY: since it's not empty, per the check above, moving
                        // forward one keeps us inside the slice, and this is valid.
                        self.ptr = ptr.add(1);
                    }
                    //@ iter_inv_advance::<T>(p, e0, n, 1);
                    //@ iter_elems_split::<'a, T>(p, 1);
                    //@ iter_elems_one::<'a, T>(p);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ iter_len_eq::<T>(self1.ptr, self1.end_or_len, n - 1);
                    //@ close iter_rep::<'a, T>(true, t, self1.ptr, self1.end_or_len, n - 1);
                    //@ close <Self>.own(t, self1);
                    // SAFETY: Now that we know it wasn't empty and we've moved past
                    // the first one (to avoid giving a duplicate `&mut` next time),
                    // we can give out a reference to it.
                    let mut tmp = ptr;
                    //@ elem_lend_begin::<'a, T>(p);
                    let r = nonnull_deref!($into_ref, tmp);
                    //@ lend_step::<'a, T>(t, p, r as *T);
                    let o: Option<$elem> = Some(r);
                    /*@
                    match o {
                        Option::None => {}
                        Option::Some(r1) => {
                            lend_end::<'a, T>(t, r as *T, r1 as *T);
                            close_ref_mut_own::<'a, T>(t, r1 as &'a mut T);
                            close <Self>.iter_item_ready(r1 as *T);
                            leak <Self>.iter_item_ready(r1 as *T);
                            close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::Some(r1));
                        }
                    }
                    @*/
                    o
                }
            }

            fn next_chunk<const N:usize>(&mut self) -> Result<[$elem; N], crate::array::IntoIter<$elem, N>> {
                if T::IS_ZST || len!(self) < N {
                    return crate::array::iter_next_chunk(self);
                }

                // SAFETY: the check above ensures len >= N
                unsafe {
                    let r = self
                        .post_inc_start(N)
                        .cast_array() // NonNull<T> -> NonNull<[T; N]>
                        // SAFETY: post_inc_start(N) insures we don't return overlapping `&mut`s
                        .$into_ref() // NonNull<[T; N]> -> &{mut} [T; N]
                        .$array_ref(); // must convert &{mut} [T; N] to [&{mut} T; N]

                    Ok(r)
                }
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>)
            //@ req thread_token(?t) &*& [_](<Self>.share)(?k, t, self) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& result.1 == std::option::Option::Some(result.0);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.share(k, t, self);
                //@ assert [_]iter_shr::<T>(?m, ?a, t, ?p0, ?e0, ?n);
                //@ open iter_shr::<T>(m, a, t, p0, e0, n);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, n);
                //@ let fq = shared_read::<Self>(self);
                //@ close exists::<usize>(n);
                let exact = len!(self);
                //@ open exists::<usize>(n);
                //@ shared_unread::<Self>(self);
                //@ close usize_own(t, exact);
                //@ close usize_own(t, exact);
                //@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(exact));
                let r = (exact, Some(exact));
                //@ close_tuple_2_own::<usize, std::option::Option<usize>>(t, r);
                r
            }

            #[inline]
            fn count(self) -> usize
            //@ req thread_token(?t) &*& <Self>.own(t, self);
            //@ ens thread_token(t);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.own(t, self);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?n);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, n);
                //@ leak iter_elems::<'a, T>(m, t, _, n);
                //@ close exists::<usize>(n);
                let r = len!(self);
                //@ open exists::<usize>(n);
                r
            }

            #[inline]
            fn nth(&mut self, n: usize) -> Option<$elem>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(true, t, ?p0, ?e0, ?len0);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, len0);
                //@ produce_limits(n);
                //@ close exists::<usize>(len0);
                let len_ = len!(self);
                //@ open exists::<usize>(len0);
                if n >= len_ {
                    //@ open_points_to(self);
                    //@ end_or_len_open::<T>(&(*self).end_or_len as **T);
                    // This iterator is now empty.
                    if_zst!(mut self,
                        len => *len = 0,
                        end => self.ptr = *end,
                    );
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_place_to_ptr::<T>(&(*self).end_or_len as **T); } else { std::ptr::NonNull_place_to_ptr::<T>(&(*self).end_or_len as **T); }
                    //@ iter_inv_advance::<T>(p, e0, len0, len0);
                    //@ iter_elems_split::<'a, T>(p, len0);
                    //@ leak iter_elems::<'a, T>(true, t, p, len0);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ close iter_rep::<'a, T>(true, t, self1.ptr, self1.end_or_len, 0);
                    //@ close <Self>.own(t, self1);
                    //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::None);
                    return None;
                }
                //@ close iter_rep::<'a, T>(true, t, p0, e0, len0);
                // SAFETY: We are in bounds. `post_inc_start` does the right thing even for ZSTs.
                unsafe {
                    self.post_inc_start(n);
                    //@ end_ref_mut_::<Self>();
                    //@ leak iter_elems::<'a, T>(true, t, p, n);
                    //@ assert *self |-> ?self1;
                    //@ open iter_rep::<'a, T>(true, t, self1.ptr, self1.end_or_len, len0 - n);
                    //@ iter_inv_advance::<T>(self1.ptr.as_ptr(), self1.end_or_len, len0 - n, 1);
                    //@ iter_inv_facts::<T>(self1.ptr.as_ptr(), self1.end_or_len, len0 - n);
                    //@ close iter_rep::<'a, T>(true, t, self1.ptr, self1.end_or_len, len0 - n);
                    let mut tmp = self.post_inc_start(1);
                    //@ end_ref_mut_::<Self>();
                    //@ assert *self |-> ?self2;
                    //@ close <Self>.own(t, self2);
                    //@ let p1 = tmp.as_ptr();
                    //@ iter_elems_one::<'a, T>(p1);
                    //@ elem_lend_begin::<'a, T>(p1);
                    let r = nonnull_deref!($into_ref, tmp);
                    //@ lend_step::<'a, T>(t, p1, r as *T);
                    let o: Option<$elem> = Some(r);
                    /*@
                    match o {
                        Option::None => {}
                        Option::Some(r1) => {
                            lend_end::<'a, T>(t, r as *T, r1 as *T);
                            close_ref_mut_own::<'a, T>(t, r1 as &'a mut T);
                            close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::Some(r1));
                        }
                    }
                    @*/
                    o
                }
            }

            #[inline]
            fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0);
            /*@
            ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result) &*&
                iter_len::<T>(self1.ptr, self1.end_or_len) == (if n < iter_len::<T>(self0.ptr, self0.end_or_len) { iter_len::<T>(self0.ptr, self0.end_or_len) - n } else { 0 }) &*&
                match result { Result::Ok(u_) => true, Result::Err(k_) => iter_len::<T>(self0.ptr, self0.end_or_len) < n &*& k_.get() == n - iter_len::<T>(self0.ptr, self0.end_or_len) };
            @*/
            //@ on_unwind_ens false;
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?len0);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, len0);
                //@ produce_limits(n);
                //@ close exists::<usize>(len0);
                let advance = cmp::min(len!(self), n);
                //@ open exists::<usize>(len0);
                //@ iter_len_eq::<T>(p0, e0, len0);
                //@ close iter_rep::<'a, T>(m, t, p0, e0, len0);
                // SAFETY: By construction, `advance` does not exceed `self.len()`.
                unsafe { self.post_inc_start(advance) };
                //@ end_ref_mut_::<Self>();
                //@ leak iter_elems::<'a, T>(m, t, p, advance);
                //@ assert *self |-> ?self1;
                //@ open iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, len0 - advance);
                //@ iter_len_eq::<T>(self1.ptr, self1.end_or_len, len0 - advance);
                //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, len0 - advance);
                //@ close <Self>.own(t, self1);
                match NonZero::new(n - advance) {
                    None => {
                        //@ close_tuple_0_own(t);
                        //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Ok(std_tuple_0_ {}));
                        Ok(())
                    }
                    Some(left) => {
                        //@ std::num::NonZero_usize_limits(left);
                        //@ std::num::close_NonZero_usize_own(t, left);
                        //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Err(left));
                        Err(left)
                    }
                }
            }

            #[inline]
            fn last(mut self) -> Option<$elem>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <Self>.own(t, self);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result);
            //@ on_unwind_ens false;
            {
                //@ assert self |-> ?self0;
                //@ IterMut_to_last::<'a, T>(t, self0);
                let r = self.next_back();
                //@ leak iter_range::<T>(_, _, _) &*& iter_before_last::<'a, T>(_, _, _);
                r
            }

            #[inline]
            fn fold<B, F>(self, init: B, mut f: F) -> B
                where
                    F: FnMut(B, Self::Item) -> B,
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <Self>.own(t, self) &*& <B>.own(t, init) &*& <F>.own(t, f);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <B>.own(t, result);
            {
                // this implementation consists of the following optimizations compared to the
                // default implementation:
                // - do-while loop, as is llvm's preferred loop shape,
                //   see https://releases.llvm.org/16.0.0/docs/LoopTerminology.html#more-canonical-loops
                // - bumps an index instead of a pointer since the latter case inhibits
                //   some optimizations, see #111603
                // - avoids Option wrapping/matching
                //@ open <Self>.own(t, ?self0);
                //@ open iter_rep::<'a, T>(true, t, ?p0, ?e0, ?n);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, n);
                //@ iter_inv_empty::<T>(p, e0, n);
                //@ open_points_to(&self);
                if is_empty!(self) {
                    //@ leak iter_elems::<'a, T>(true, t, p, n);
                    //@ close_points_to(&self, 1/2);
                    return init;
                }
                let mut acc = init;
                let mut i = 0;
                //@ close exists::<usize>(n);
                let len = len!(self);
                //@ open exists::<usize>(n);
                //@ iter_inv_end_at_start::<T>(p, e0, n);
                let mut args: (B, $elem);
                loop {
                    //@ inv thread_token(t) &*& [1/2]self.ptr |-> p0 &*& [q]lifetime_token('a) &*& <B>.own(t, acc) &*& *(&args) |-?-> _ &*& f |-> ?f1 &*& <F>.own(t, f1) &*& 0 <= i &*& i < n &*& iter_elems::<'a, T>(true, t, p + i, n - i);
                    //@ iter_inv_advance::<T>(p, e0, n, i);
                    //@ iter_inv_advance::<T>(p, e0, n, i + 1);
                    //@ iter_elems_split::<'a, T>(p + i, 1);
                    //@ iter_elems_one::<'a, T>(p + i);
                    //@ elem_lend_begin::<'a, T>(p + i);
                    // SAFETY: the loop iterates `i in 0..len`, which always is in bounds of
                    // the slice allocation
                    acc = FnMut::call_mut/*@::<F, (B, <Self as std::iter::Iterator>::Item), 'static>@*/(&mut f, {
                        //@ open_points_to_(&args);
                        args =(acc, unsafe { & $( $mut_ )? *self.ptr.add(i).as_ptr() });
                        //@ close_points_to(&args);
                        //@ lend_end::<'a, T>(t, p + i, args.1 as *T);
                        //@ close_ref_mut_own::<'a, T>(t, args.1 as &'a mut T);
                        //@ close_tuple_2_own::<B, <Self as std::iter::Iterator>::Item>(t, args);
                        args
                    });
                    // SAFETY: `i` can't overflow since it'll only reach usize::MAX if the
                    // slice had that length, in which case we'll break out of the loop
                    // after the increment
                    i = unsafe { i.unchecked_add(1) };
                    if i == len {
                        break;
                    }
                }
                //@ leak iter_elems::<'a, T>(true, t, _, _);
                //@ close_points_to(&self, 1/2);
                acc
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile.
            #[inline]
            fn for_each<F>(mut self, mut f: F)
            where
                Self: Sized,
                F: FnMut(Self::Item),
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& <Self>.own(t, self) &*& <F>.own(t, f);
            // The iterator is handed back, also after a panic, so that the safety_proof drops it on both paths.
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& <Self>.own(t, ?self2);
            // The closure (and dropping it) may panic.
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& <Self>.own(t, ?self2);
            /*@
            safety_proof {
                let r = call();
                leak <Self>.own(_t, _);
            }
            @*/
            {
                let mut args: ($elem,);
                loop {
                    //@ inv thread_token(t) &*& [q]lifetime_token('a) &*& self |-> ?self1 &*& <Self>.own(t, self1) &*& *(&args) |-?-> _ &*& f |-> ?f1 &*& <F>.own(t, f1);
                    let Some(x) = self.next() else { break };
                    //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
                    //@ open [_]<Self>.iter_item_ready(x as *T);
                    //@ item_lend_begin::<'a, T>(t, x as *T);
                    FnMut::call_mut/*@::<F, (<Self as std::iter::Iterator>::Item,), 'static>@*/(&mut f, {
                        //@ open_points_to_(&args);
                        args = (x,);
                        //@ close_points_to(&args);
                        //@ lend_end::<'a, T>(t, x as *T, args.0 as *T);
                        //@ close_ref_mut_own::<'a, T>(t, args.0 as &'a mut T);
                        //@ close_tuple_1_own::< <Self as std::iter::Iterator>::Item>(t, args);
                        args
                    });
                    //@ open_tuple_0_own(t);
                };
                //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile.
            #[inline]
            fn all<F>(&mut self, mut f: F) -> bool
            where
                Self: Sized,
                F: FnMut(Self::Item) -> bool,
            {
                while let Some(x) = self.next() {
                    if !f(x) {
                        return false;
                    }
                }
                true
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile.
            #[inline]
            fn any<F>(&mut self, mut f: F) -> bool
            where
                Self: Sized,
                F: FnMut(Self::Item) -> bool,
            {
                while let Some(x) = self.next() {
                    if f(x) {
                        return true;
                    }
                }
                false
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile.
            #[inline]
            fn find<P>(&mut self, mut predicate: P) -> Option<Self::Item>
            where
                Self: Sized,
                P: FnMut(&Self::Item) -> bool,
            {
                while let Some(x) = self.next() {
                    if predicate(&x) {
                        return Some(x);
                    }
                }
                None
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile.
            #[inline]
            fn find_map<B, F>(&mut self, mut f: F) -> Option<B>
            where
                Self: Sized,
                F: FnMut(Self::Item) -> Option<B>,
            {
                while let Some(x) = self.next() {
                    if let Some(y) = f(x) {
                        return Some(y);
                    }
                }
                None
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile. Also, the `assume` avoids a bounds check.
            #[inline]
            fn position<P>(&mut self, mut predicate: P) -> Option<usize> where
                Self: Sized,
                P: FnMut(Self::Item) -> bool,
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0) &*& <P>.own(t, predicate);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::option::Option<usize>>.own(t, result) &*& match result { Option::None => true, Option::Some(i_) => i_ < iter_len::<T>(self0.ptr, self0.end_or_len) };
            // The closure (and dropping it) may panic. The iterator is then valid, with no more elements than at the start.
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& iter_len::<T>(self1.ptr, self1.end_or_len) <= iter_len::<T>(self0.ptr, self0.end_or_len);
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(true, t, ?p0, ?e0, ?len0);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, len0);
                //@ iter_len_eq::<T>(p0, e0, len0);
                //@ close exists::<usize>(len0);
                let n = len!(self);
                //@ open exists::<usize>(len0);
                //@ close iter_rep::<'a, T>(true, t, p0, e0, len0);
                //@ close <Self>.own(t, self0);
                let mut i = 0;
                let mut args: ($elem,);
                loop {
                    //@ inv thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& *(&args) |-?-> _ &*& predicate |-> ?pr &*& <P>.own(t, pr) &*& 0 <= i &*& i + iter_len::<T>(self1.ptr, self1.end_or_len) == n;
                    let Some(x) = self.next() else { break };
                    //@ end_ref_mut_::<Self>();
                    //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
                    //@ open [_]<Self>.iter_item_ready(x as *T);
                    //@ item_lend_begin::<'a, T>(t, x as *T);
                    let b = FnMut::call_mut/*@::<P, (<Self as std::iter::Iterator>::Item,), 'static>@*/(&mut predicate, {
                        //@ open_points_to_(&args);
                        args = (x,);
                        //@ close_points_to(&args);
                        //@ lend_end::<'a, T>(t, x as *T, args.0 as *T);
                        //@ close_ref_mut_own::<'a, T>(t, args.0 as &'a mut T);
                        //@ close_tuple_1_own::< <Self as std::iter::Iterator>::Item>(t, args);
                        args
                    });
                    //@ leak <bool>.own(t, b);
                    if b {
                        // SAFETY: we are guaranteed to be in bounds by the loop invariant:
                        // when `i >= n`, `self.next()` returns `None` and the loop breaks.
                        unsafe { assert_unchecked(i < n) };
                        //@ close usize_own(t, i);
                        //@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(i));
                        return Some(i);
                    }
                    i += 1;
                };
                //@ end_ref_mut_::<Self>();
                //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
                //@ close <std::option::Option<usize>>.own(t, std::option::Option::None);
                None
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile. Also, the `assume` avoids a bounds check.
            #[inline]
            fn rposition<P>(&mut self, mut predicate: P) -> Option<usize> where
                P: FnMut(Self::Item) -> bool,
                Self: Sized + ExactSizeIterator + DoubleEndedIterator
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0) &*& <P>.own(t, predicate);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::option::Option<usize>>.own(t, result) &*& match result { Option::None => true, Option::Some(i_) => i_ < iter_len::<T>(self0.ptr, self0.end_or_len) };
            // The closure (and dropping it) may panic. The iterator is then valid, with no more elements than at the start.
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& iter_len::<T>(self1.ptr, self1.end_or_len) <= iter_len::<T>(self0.ptr, self0.end_or_len);
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(true, t, ?p0, ?e0, ?len0);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, len0);
                //@ iter_len_eq::<T>(p0, e0, len0);
                //@ close exists::<usize>(len0);
                let n = len!(self);
                //@ open exists::<usize>(len0);
                //@ close iter_rep::<'a, T>(true, t, p0, e0, len0);
                //@ close <Self>.own(t, self0);
                let mut i = n;
                loop {
                    //@ inv thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& predicate |-> ?pr &*& <P>.own(t, pr) &*& i <= n &*& i == iter_len::<T>(self1.ptr, self1.end_or_len);
                    //@ IterMut_to_last::<'a, T>(t, self1);
                    let Some(x) = self.next_back() else { break };
                    //@ end_ref_mut_::<Self>();
                    //@ assert *self |-> ?self2;
                    //@ IterMut_from_rest::<'a, T>(t, self2);
                    //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
                    //@ open [_]<Self>.iter_item_ready(x as *T);
                    i -= 1;
                    // No T2 here: because of the `where` clause rustc doesn't see that x is a `&mut T`, so x is moved into the call and not borrowed again.
                    //@ close_tuple_1_own::< <Self as std::iter::Iterator>::Item>(t, std_tuple_1_::< <Self as std::iter::Iterator>::Item> { 0: x });
                    let b = predicate/*@::<P, (<Self as std::iter::Iterator>::Item,), 'static>@*/(x);
                    //@ leak <bool>.own(t, b);
                    if b {
                        // SAFETY: `i` must be lower than `n` since it starts at `n`
                        // and is only decreasing.
                        unsafe { assert_unchecked(i < n) };
                        //@ close usize_own(t, i);
                        //@ close <std::option::Option<usize>>.own(t, std::option::Option::Some(i));
                        return Some(i);
                    }
                };
                //@ end_ref_mut_::<Self>();
                //@ assert *self |-> ?self3;
                //@ IterMut_from_rest::<'a, T>(t, self3);
                //@ open <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, _);
                //@ close <std::option::Option<usize>>.own(t, std::option::Option::None);
                None
            }

            #[inline]
            #[safety::requires(idx < len!(self))]
            unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> Self::Item {
                // SAFETY: the caller must guarantee that `i` is in bounds of
                // the underlying slice, so `i` cannot overflow an `isize`, and
                // the returned references is guaranteed to refer to an element
                // of the slice and thus guaranteed to be valid.
                //
                // Also note that the caller also guarantees that we're never
                // called with the same index again, and that no other methods
                // that will access this subslice are called, so it is valid
                // for the returned reference to be mutable in the case of
                // `IterMut`
                unsafe { & $( $mut_ )? * self.ptr.as_ptr().add(idx) }
            }

            $($extra)*
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, T> DoubleEndedIterator for $name<'a, T> {
            #[inline]
            fn next_back(&mut self) -> Option<$elem>
            // Asks only for the last element (see iter_last). The safety_proof shows that whoever owns the whole iterator can call it too.
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& iter_range::<T>(self0.ptr, self0.end_or_len, ?n) &*& iter_last::<'a, T>(t, self0.ptr.as_ptr(), n);
            /*@
            ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& self1.ptr == self0.ptr &*& iter_range::<T>(self1.ptr, self1.end_or_len, if n == 0 { 0 } else { n - 1 }) &*&
                <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result) &*&
                match result { Option::None => n == 0, Option::Some(r_) => [_](<Self>.iter_item_ready)(r_ as *T) &*& 1 <= n };
            @*/
            //@ on_unwind_ens false;
            /*@
            safety_proof {
                assert *self |-> ?self0;
                IterMut_to_last::<'a, T>(_t, self0);
                let r = call();
                assert *self |-> ?self1;
                IterMut_from_rest::<'a, T>(_t, self1);
            }
            @*/
            {
                // could be implemented with slices, but this avoids bounds checks

                //@ open iter_range::<T>(?p0, ?e0, n);
                //@ open iter_last::<'a, T>(t, p0.as_ptr(), n);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, n);
                //@ open_points_to(self);
                //@ let pr = precreate_ref(&(*self).ptr);
                //@ std::ptr::init_ref_NonNull(pr, 1/2);
                // SAFETY: The call to `next_back_unchecked`
                // is safe since we check if the iterator is empty first.
                unsafe {
                    let empty = is_empty!(self);
                    //@ if std::mem::size_of::<T>() == 0 { leak ref_precreated_token(_, pr); }
                    //@ std::ptr::end_ref_NonNull(pr);
                    //@ close_points_to(self);
                    //@ iter_inv_empty::<T>(p0.as_ptr(), e0, n);
                    //@ close iter_range::<T>(p0, e0, n);
                    if empty {
                        //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::None);
                        None
                    } else {
                        let r = self.next_back_unchecked();
                        //@ end_ref_mut_::<Self>();
                        //@ lend_step2::<'a, T>(t, r as *T);
                        let o: Option<$elem> = Some(r);
                        /*@
                        match o {
                            Option::None => {}
                            Option::Some(r1) => {
                                lend_end::<'a, T>(t, r as *T, r1 as *T);
                                close_ref_mut_own::<'a, T>(t, r1 as &'a mut T);
                                close <Self>.iter_item_ready(r1 as *T);
                                leak <Self>.iter_item_ready(r1 as *T);
                                close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::Some(r1));
                            }
                        }
                        @*/
                        o
                    }
                }
            }

            #[inline]
            fn nth_back(&mut self, n: usize) -> Option<$elem>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0);
            //@ ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, result);
            //@ on_unwind_ens false;
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(true, t, ?p0, ?e0, ?len0);
                //@ let p = p0.as_ptr();
                //@ iter_inv_facts::<T>(p, e0, len0);
                //@ produce_limits(n);
                //@ close exists::<usize>(len0);
                let len_ = len!(self);
                //@ open exists::<usize>(len0);
                if n >= len_ {
                    //@ open_points_to(self);
                    //@ end_or_len_open::<T>(&(*self).end_or_len as **T);
                    // This iterator is now empty.
                    if_zst!(mut self,
                        len => *len = 0,
                        end => *end = self.ptr,
                    );
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_place_to_ptr::<T>(&(*self).end_or_len as **T); } else { std::ptr::NonNull_place_to_ptr::<T>(&(*self).end_or_len as **T); }
                    //@ iter_inv_retreat::<T>(p, e0, len0, len0);
                    //@ iter_inv_end_at_start::<T>(p, e0, len0);
                    //@ iter_elems_split::<'a, T>(p, 0);
                    //@ leak iter_elems::<'a, T>(true, t, _, len0 - 0);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ close iter_rep::<'a, T>(true, t, self1.ptr, self1.end_or_len, 0);
                    //@ close <Self>.own(t, self1);
                    //@ close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::None);
                    return None;
                }
                //@ iter_elems_split::<'a, T>(p, len0 - n);
                //@ leak iter_elems::<'a, T>(true, t, p + (len0 - n), n);
                //@ iter_elems_split::<'a, T>(p, len0 - n - 1);
                //@ close iter_range::<T>(p0, e0, len0);
                // SAFETY: We are in bounds. `pre_dec_end` does the right thing even for ZSTs.
                unsafe {
                    self.pre_dec_end(n);
                    //@ end_ref_mut_::<Self>();
                    let r = self.next_back_unchecked();
                    //@ end_ref_mut_::<Self>();
                    //@ assert *self |-> ?self2;
                    //@ open iter_range::<T>(self2.ptr, self2.end_or_len, len0 - n - 1);
                    //@ close iter_rep::<'a, T>(true, t, self2.ptr, self2.end_or_len, len0 - n - 1);
                    //@ close <Self>.own(t, self2);
                    //@ lend_step2::<'a, T>(t, r as *T);
                    let o: Option<$elem> = Some(r);
                    /*@
                    match o {
                        Option::None => {}
                        Option::Some(r1) => {
                            lend_end::<'a, T>(t, r as *T, r1 as *T);
                            close_ref_mut_own::<'a, T>(t, r1 as &'a mut T);
                            close <std::option::Option< <Self as std::iter::Iterator>::Item>>.own(t, std::option::Option::Some(r1));
                        }
                    }
                    @*/
                    o
                }
            }

            #[inline]
            fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>>
            //@ req thread_token(?t) &*& [?q]lifetime_token('a) &*& *self |-> ?self0 &*& <Self>.own(t, self0);
            /*@
            ens thread_token(t) &*& [q]lifetime_token('a) &*& *self |-> ?self1 &*& <Self>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result) &*&
                iter_len::<T>(self1.ptr, self1.end_or_len) == (if n < iter_len::<T>(self0.ptr, self0.end_or_len) { iter_len::<T>(self0.ptr, self0.end_or_len) - n } else { 0 }) &*&
                match result { Result::Ok(u_) => true, Result::Err(k_) => iter_len::<T>(self0.ptr, self0.end_or_len) < n &*& k_.get() == n - iter_len::<T>(self0.ptr, self0.end_or_len) };
            @*/
            //@ on_unwind_ens false;
            {
                //@ open <Self>.own(t, self0);
                //@ open iter_rep::<'a, T>(?m, t, ?p0, ?e0, ?len0);
                //@ iter_inv_facts::<T>(p0.as_ptr(), e0, len0);
                //@ produce_limits(n);
                //@ close exists::<usize>(len0);
                let advance = cmp::min(len!(self), n);
                //@ open exists::<usize>(len0);
                //@ iter_len_eq::<T>(p0, e0, len0);
                //@ iter_elems_split::<'a, T>(p0.as_ptr(), len0 - advance);
                //@ leak iter_elems::<'a, T>(m, t, p0.as_ptr() + (len0 - advance), advance);
                //@ close iter_range::<T>(p0, e0, len0);
                // SAFETY: By construction, `advance` does not exceed `self.len()`.
                unsafe { self.pre_dec_end(advance) };
                //@ end_ref_mut_::<Self>();
                //@ assert *self |-> ?self1;
                //@ open iter_range::<T>(self1.ptr, self1.end_or_len, len0 - advance);
                //@ iter_len_eq::<T>(self1.ptr, self1.end_or_len, len0 - advance);
                //@ close iter_rep::<'a, T>(m, t, self1.ptr, self1.end_or_len, len0 - advance);
                //@ close <Self>.own(t, self1);
                match NonZero::new(n - advance) {
                    None => {
                        //@ close_tuple_0_own(t);
                        //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Ok(std_tuple_0_ {}));
                        Ok(())
                    }
                    Some(left) => {
                        //@ std::num::NonZero_usize_limits(left);
                        //@ std::num::close_NonZero_usize_own(t, left);
                        //@ close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Err(left));
                        Err(left)
                    }
                }
            }
        }

        #[stable(feature = "fused", since = "1.26.0")]
        impl<T> FusedIterator for $name<'_, T> {}

        #[unstable(feature = "trusted_len", issue = "37572")]
        unsafe impl<T> TrustedLen for $name<'_, T> {}

        #[stable(feature = "default_iters", since = "1.70.0")]
        impl<T> Default for $name<'_, T> {
            /// Creates an empty slice iterator.
            ///
            /// ```
            #[doc = concat!("# use core::slice::", stringify!($name), ";")]
            #[doc = concat!("let iter: ", stringify!($name<'_, u8>), " = Default::default();")]
            /// assert_eq!(iter.len(), 0);
            /// ```
            fn default() -> Self {
                $name::new(& $( $mut_ )? []) // PREP: was (& $( $mut_ )? []).into_iter(), the same call inlined
            }
        }
    }
}

macro_rules! forward_iterator {
    ($name:ident: $elem:ident, $iter_of:ty) => {
        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, $elem, P> Iterator for $name<'a, $elem, P>
        where
            P: FnMut(&T) -> bool,
        {
            type Item = $iter_of;

            #[inline]
            fn next(&mut self) -> Option<$iter_of> {
                self.inner.next()
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>) {
                self.inner.size_hint()
            }
        }

        #[stable(feature = "fused", since = "1.26.0")]
        impl<'a, $elem, P> FusedIterator for $name<'a, $elem, P> where P: FnMut(&T) -> bool {}
    };
}
