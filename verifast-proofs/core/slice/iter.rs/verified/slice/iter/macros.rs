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
    (
        struct $name:ident -> *const T,
        &'a T,
        const,
        {},
        as_ref,
        each_ref,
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
            unsafe fn next_back_unchecked(&mut self) -> &'a T
            //@ req (*self).ptr |-> ?ptr0 &*& (*self).end_or_len |-> ?eol0 &*& [_]array_share::<T>('a, ?t, ptr0.as_ptr(), ?it_len) &*& iter_valid::<T>(ptr0, eol0, it_len) == true &*& 0 < it_len;
            //@ ens (*self).ptr |-> ptr0 &*& (*self).end_or_len |-> ?eol1 &*& [_]array_share::<T>('a, t, ptr0.as_ptr(), it_len - 1) &*& iter_valid::<T>(ptr0, eol1, it_len - 1) == true &*& [_](<T>.share('a, t, result)) &*& [_]frac_borrow('a, ref_initialized_(result));
            //@ on_unwind_ens false;
            {
                //@ assert lifetime_token(?flft);
                // SAFETY: the caller promised it's not empty, so
                // the offsetting is in-bounds and there's an element to return.
                unsafe {
                    let nn = self.pre_dec_end/*@::<'a, T, 'a>@*/(1);
                    //@ open array_share::<T>('a, t, nn.as_ptr(), 1);
                    //@ let q = lifetime_token_trade(flft, 1, 'a);
                    //@ produce_type_interp::<T>();
                    //@ let r_ref = precreate_ref(nn.as_ptr());
                    //@ init_ref_share::<T>('a, t, r_ref);
                    //@ leak type_interp::<T>();
                    //@ open_frac_borrow('a, ref_initialized_(r_ref), q/2);
                    //@ open [?f_r]ref_initialized_::<T>(r_ref)();
                    let r = &*(nn.as_ref() as *const T);
                    //@ close [f_r]ref_initialized_::<T>(r_ref)();
                    //@ close_frac_borrow(f_r, ref_initialized_(r_ref));
                    //@ lifetime_token_trade_back(q, 'a);
                    //@ frac_borrow_mono('a, flft, ref_initialized_(r_ref));
                    r
                }
            }

            // Helper function for creating a slice from the iterator.
            #[inline(always)]
            fn make_slice(&self) -> &'a [T]
            //@ req thread_token(?t) &*& [_](<slice::iter::Iter<'a, T>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& [_](<[T]>.share('a, t, result));
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open slice::iter::Iter_share::<'a, T>()(k, t, self);
                //@ assert [_]exists::<slice::iter::Iter<'a, T>>(?s);
                //@ assert [_]array_share::<T>('a, t, s.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(s.ptr, s.end_or_len, it_len); }
                //@ open_frac_borrow(k, Iter_shared::<'a, T>(self, s), q);
                //@ open [?f]Iter_shared::<'a, T>(self, s)();
                // SAFETY: the iterator was created from a slice with pointer
                // `self.ptr` and length `len!(self)`. This guarantees that all
                // the prerequisites for `from_raw_parts` are fulfilled.
                let r = unsafe { from_raw_parts(self.ptr.as_ptr(), len!(self)) };
                //@ close [f]Iter_shared::<'a, T>(self, s)();
                //@ close_frac_borrow(f, Iter_shared::<'a, T>(self, s));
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
            //@ req (*self).ptr |-> ?ptr0 &*& (*self).end_or_len |-> ?eol0 &*& [_]array_share::<T>('a, ?t, ptr0.as_ptr(), ?it_len) &*& iter_valid::<T>(ptr0, eol0, it_len) == true &*& 0 <= offset &*& offset <= it_len;
            //@ ens (*self).ptr |-> ?ptr1 &*& (*self).end_or_len |-> ?eol1 &*& result == ptr0 &*& [_]array_share::<T>('a, t, ptr0.as_ptr(), offset) &*& [_]array_share::<T>('a, t, ptr1.as_ptr(), it_len - offset) &*& iter_valid::<T>(ptr1, eol1, it_len - offset) == true;
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ array_share_split::<T>('a, t, ptr0.as_ptr(), it_len, offset);
                //@ leak array_share::<T>('a, t, ptr0.as_ptr(), offset);
                //@ leak array_share::<T>('a, t, ptr0.as_ptr() + offset, it_len - offset);
                //@ std::ptr::NonNull_Sized_as_ptr(ptr0);
                let old = self.ptr;

                // SAFETY: the caller guarantees that `offset` doesn't exceed `self.len()`,
                // so this new pointer is inside `self` and thus guaranteed to be non-null.
                unsafe {
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::ptr_cell_to_usize_cell::<T>(&(*self).end_or_len); } else { iter_valid_adv::<T>(ptr0, eol0, it_len, offset); std::ptr::ptr_cell_to_nonnull_cell::<T>(&(*self).end_or_len); }
                    if_zst!(mut self,
                        // Using the intrinsic directly avoids emitting a UbCheck
                        len => *len = crate::intrinsics::unchecked_sub(*len, offset),
                        _end => self.ptr = self.ptr.add(offset),
                    );
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_cell_to_ptr_cell::<T>(&(*self).end_or_len); } else { std::ptr::nonnull_cell_to_ptr_cell::<T>(&(*self).end_or_len); }
                    //@ close slice::iter::Iter_end_or_len::<'a, T>(self, _);
                }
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
            //@ req (*self).ptr |-> ?ptr0 &*& (*self).end_or_len |-> ?eol0 &*& [_]array_share::<T>('a, ?t, ptr0.as_ptr(), ?it_len) &*& iter_valid::<T>(ptr0, eol0, it_len) == true &*& 0 <= offset &*& offset <= it_len;
            //@ ens (*self).ptr |-> ptr0 &*& (*self).end_or_len |-> ?eol1 &*& [_]array_share::<T>('a, t, result.as_ptr(), offset) &*& [_]array_share::<T>('a, t, ptr0.as_ptr(), it_len - offset) &*& iter_valid::<T>(ptr0, eol1, it_len - offset) == true &*& result.as_ptr() == ptr0.as_ptr() + (it_len - offset);
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ array_share_split::<T>('a, t, ptr0.as_ptr(), it_len, it_len - offset);
                //@ leak array_share::<T>('a, t, ptr0.as_ptr(), it_len - offset);
                //@ leak array_share::<T>('a, t, ptr0.as_ptr() + (it_len - offset), offset);
                //@ std::ptr::NonNull_Sized_as_ptr(ptr0);
                //@ if std::mem::size_of::<T>() == 0 { std::ptr::ptr_cell_to_usize_cell::<T>(&(*self).end_or_len); } else { iter_valid_dec::<T>(ptr0, eol0, it_len, offset); std::ptr::ptr_cell_to_nonnull_cell::<T>(&(*self).end_or_len); }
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
                //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_cell_to_ptr_cell::<T>(&(*self).end_or_len); } else { std::ptr::nonnull_cell_to_ptr_cell::<T>(&(*self).end_or_len); }
                //@ close slice::iter::Iter_end_or_len::<'a, T>(self, _);
                r
            }
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<T> ExactSizeIterator for $name<'_, T> {
            #[inline(always)]
            fn len(&self) -> usize
            //@ req thread_token(?t) &*& [_](<slice::iter::Iter<'_0, T>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k);
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open slice::iter::Iter_share::<'_0, T>()(k, t, self);
                //@ assert [_]exists::<slice::iter::Iter<'_0, T>>(?s);
                //@ assert [_]array_share::<T>('_0, t, s.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(s.ptr, s.end_or_len, it_len); }
                //@ open_frac_borrow(k, Iter_shared::<'_0, T>(self, s), q);
                //@ open [?f]Iter_shared::<'_0, T>(self, s)();
                let r = len!(self);
                //@ close [f]Iter_shared::<'_0, T>(self, s)();
                //@ close_frac_borrow(f, Iter_shared::<'_0, T>(self, s));
                r
            }

            #[inline(always)]
            fn is_empty(&self) -> bool
            //@ req thread_token(?t) &*& [_](<slice::iter::Iter<'_0, T>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k);
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open slice::iter::Iter_share::<'_0, T>()(k, t, self);
                //@ assert [_]exists::<slice::iter::Iter<'_0, T>>(?s);
                //@ assert [_]array_share::<T>('_0, t, s.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(s.ptr, s.end_or_len, it_len); }
                //@ open_frac_borrow(k, Iter_shared::<'_0, T>(self, s), q);
                //@ open [?f]Iter_shared::<'_0, T>(self, s)();
                //@ points_to_limits(&(*self).ptr);
                //@ if std::mem::size_of::<T>() > 0 { let _pr = precreate_ref(&(*self).ptr); init_ref_readonly(_pr, 1/2); }
                let r = is_empty!(self);
                //@ if std::mem::size_of::<T>() > 0 { assert ref_readonly_end_token(?_pr, &(*self).ptr, _); end_ref_readonly(_pr); }
                //@ close [f]slice::iter::Iter_ptr::<'_0, T>(self, _);
                //@ close [f]Iter_shared::<'_0, T>(self, s)();
                //@ close_frac_borrow(f, Iter_shared::<'_0, T>(self, s));
                r
            }
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, T> Iterator for $name<'a, T> {
            type Item = &'a T;

            #[inline]
            fn next(&mut self) -> Option<&'a T>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& Iter_own_len::<'a, T>(t, self0, ?len0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& if len0 == 0 { Iter_own_len::<'a, T>(t, self1, 0) &*& result == std::option::Option::None } else { Iter_own_len::<'a, T>(t, self1, len0 - 1) &*& result == std::option::Option::Some(?r) &*& [_](<T>.share('a, t, r)) &*& [_]frac_borrow('a, ref_initialized_(r)) };
            //@ on_unwind_ens false;
            /*@
            safety_proof {
                open <slice::iter::Iter<'a, T>>.own(_t, ?self0);
                assert [_]array_share::<T>('a, _t, self0.ptr.as_ptr(), ?len0);
                close Iter_own_len::<'a, T>(_t, self0, len0);
                let result = call();
                open Iter_own_len::<'a, T>(_t, ?self1, _);
                close <slice::iter::Iter<'a, T>>.own(_t, self1);
                match result {
                    Option::None => {
                        close <std::option::Option<&'a T>>.own(_t, std::option::Option::None);
                    }
                    Option::Some(r) => {
                        close_ref_own::<'a, T>(r);
                        close <std::option::Option<&'a T>>.own(_t, std::option::Option::Some(r));
                    }
                }
            }
            @*/
            {
                //@ assert lifetime_token(?flft);
                // intentionally not using the helpers because this is
                // one of the most mono'd things in the library.
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open Iter_own_len::<'a, T>(t, self0, len0);
                let ptr = self.ptr;
                let end_or_len = self.end_or_len;
                // SAFETY: See inner comments. (For some reason having multiple
                // block breaks inlining this -- if you can fix that please do!)
                unsafe {
                    if T::IS_ZST {
                        let len = end_or_len.addr();
                        if len == 0 {
                            //@ close Iter_own_len::<'a, T>(t, self0, 0);
                            //@ close_points_to(self);
                            return None;
                        }
                        // SAFETY: just checked that it's not zero, so subtracting one
                        // cannot wrap.  (Ideally this would be `checked_sub`, which
                        // does the same thing internally, but as of 2025-02 that
                        // doesn't optimize quite as small in MIR.)
                        self.end_or_len = without_provenance_mut(len.unchecked_sub(1));
                        //@ open array_share::<T>('a, t, ptr.as_ptr(), len0);
                        //@ std::ptr::NonNull_Sized_as_ptr(ptr);
                    } else {
                        //@ iter_valid_offset_from::<T>(ptr, end_or_len, len0);
                        // SAFETY: by type invariant, the `end_or_len` field is always
                        // non-null for a non-ZST pointee.  (This transmute ensures we
                        // get `!nonnull` metadata on the load of the field.)
                        if ptr == crate::intrinsics::transmute::<*const T, NonNull<T>>(end_or_len) {
                            //@ close Iter_own_len::<'a, T>(t, self0, 0);
                            //@ close_points_to(self);
                            return None;
                        }
                        //@ iter_valid_adv::<T>(ptr, end_or_len, len0, 1);
                        //@ open array_share::<T>('a, t, ptr.as_ptr(), len0);
                        // SAFETY: since it's not empty, per the check above, moving
                        // forward one keeps us inside the slice, and this is valid.
                        self.ptr = ptr.add(1);
                    }
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ close Iter_own_len::<'a, T>(t, self1, len0 - 1);
                    // SAFETY: Now that we know it wasn't empty and we've moved past
                    // the first one (to avoid giving a duplicate `&mut` next time),
                    // we can give out a reference to it.
                    //@ let q = lifetime_token_trade(flft, 1, 'a);
                    //@ produce_type_interp::<T>();
                    //@ let r_ref = precreate_ref(ptr.as_ptr());
                    //@ init_ref_share::<T>('a, t, r_ref);
                    //@ leak type_interp::<T>();
                    //@ open_frac_borrow('a, ref_initialized_(r_ref), q/2);
                    //@ open [?f_r]ref_initialized_::<T>(r_ref)();
                    let res = Some(&*({ptr}.as_ref() as *const T));
                    //@ close [f_r]ref_initialized_::<T>(r_ref)();
                    //@ close_frac_borrow(f_r, ref_initialized_(r_ref));
                    //@ lifetime_token_trade_back(q, 'a);
                    //@ frac_borrow_mono('a, flft, ref_initialized_(r_ref));
                    res
                }
            }

            fn next_chunk<const N:usize>(&mut self) -> Result<[&'a T; N], crate::array::IntoIter<&'a T, N>> {
                if T::IS_ZST || len!(self) < N {
                    return crate::array::iter_next_chunk(self);
                }

                // SAFETY: the check above ensures len >= N
                unsafe {
                    let r = self
                        .post_inc_start(N)
                        .cast_array() // NonNull<T> -> NonNull<[T; N]>
                        // SAFETY: post_inc_start(N) insures we don't return overlapping `&mut`s
                        .as_ref() // NonNull<[T; N]> -> &{mut} [T; N]
                        .each_ref(); // must convert &{mut} [T; N] to [&{mut} T; N]

                    Ok(r)
                }
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>)
            //@ req thread_token(?t) &*& [_](<slice::iter::Iter<'a, T>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& [_](<slice::iter::Iter<'a, T>>.size_hint_post(k, t, self, result));
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open slice::iter::Iter_share::<'a, T>()(k, t, self);
                //@ assert [_]exists::<slice::iter::Iter<'a, T>>(?s);
                //@ assert [_]array_share::<T>('a, t, s.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(s.ptr, s.end_or_len, it_len); }
                //@ open_frac_borrow(k, Iter_shared::<'a, T>(self, s), q);
                //@ open [?f]Iter_shared::<'a, T>(self, s)();
                let exact = len!(self);
                //@ close [f]Iter_shared::<'a, T>(self, s)();
                //@ close_frac_borrow(f, Iter_shared::<'a, T>(self, s));
                let r = (exact, Some(exact));
                //@ close usize_own(t, r.0);
                //@ close usize_own(t, r.0);
                //@ close <std::option::Option<usize>>.own(t, r.1);
                //@ std::close_tuple_2_own::<usize, std::option::Option<usize>>(t, r);
                //@ close slice::iter::Iter_size_hint_post::<'a, T>()(k, t, self, r);
                //@ leak slice::iter::Iter_size_hint_post::<'a, T>()(k, t, self, r);
                r
            }

            #[inline]
            fn count(self) -> usize
            //@ req thread_token(?t) &*& <slice::iter::Iter<'a, T>>.own(t, self);
            //@ ens thread_token(t);
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open <slice::iter::Iter<'a, T>>.own(t, self);
                //@ assert [_]array_share::<T>('a, t, self.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self.ptr, self.end_or_len, it_len); }
                len!(self)
            }

            #[inline]
            fn nth(&mut self, n: usize) -> Option<&'a T>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::Iter<'a, T>>.own(t, self0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::Iter<'a, T>>.own(t, self1) &*& <std::option::Option<&'a T>>.own(t, result);
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open <slice::iter::Iter<'a, T>>.own(t, self0);
                //@ assert [_]array_share::<T>('a, t, self0.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, it_len); }
                if n >= len!(self) {
                    // This iterator is now empty.
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::ptr_cell_to_usize_cell::<T>(&(*self).end_or_len); } else { iter_valid_adv::<T>(self0.ptr, self0.end_or_len, it_len, it_len); std::ptr::ptr_cell_to_nonnull_cell::<T>(&(*self).end_or_len); }
                    if_zst!(mut self,
                        len => *len = 0,
                        end => self.ptr = *end,
                    );
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_cell_to_ptr_cell::<T>(&(*self).end_or_len); } else { std::ptr::nonnull_cell_to_ptr_cell::<T>(&(*self).end_or_len); }
                    //@ close slice::iter::Iter_end_or_len::<'a, T>(self, _);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ close array_share::<T>('a, t, self1.ptr.as_ptr(), 0);
                    //@ leak array_share::<T>('a, t, self1.ptr.as_ptr(), 0);
                    //@ close <slice::iter::Iter<'a, T>>.own(t, self1);
                    //@ close <std::option::Option<&'a T>>.own(t, std::option::Option::None);
                    return None;
                }
                // SAFETY: We are in bounds. `post_inc_start` does the right thing even for ZSTs.
                //@ assert lifetime_token(?flft);
                unsafe {
                    self.post_inc_start/*@::<'a, T, 'a>@*/(n);
                    let nn = self.post_inc_start/*@::<'a, T, 'a>@*/(1);
                    //@ open array_share::<T>('a, t, nn.as_ptr(), 1);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ close_Iter_own_with_len::<'a, T>(t, self1, it_len - n - 1);
                    //@ let q = lifetime_token_trade(flft, 1, 'a);
                    //@ produce_type_interp::<T>();
                    //@ let r_ref = precreate_ref(nn.as_ptr());
                    //@ init_ref_share::<T>('a, t, r_ref);
                    //@ leak type_interp::<T>();
                    //@ open_frac_borrow('a, ref_initialized_(r_ref), q/2);
                    //@ open [?f_r]ref_initialized_::<T>(r_ref)();
                    let r = &*(nn.as_ref() as *const T);
                    //@ close_ref_own::<'a, T>(r);
                    //@ close <std::option::Option<&'a T>>.own(t, std::option::Option::Some(r));
                    let res = Some(&*r);
                    //@ close [f_r]ref_initialized_::<T>(r_ref)();
                    //@ close_frac_borrow(f_r, ref_initialized_(r_ref));
                    //@ lifetime_token_trade_back(q, 'a);
                    //@ frac_borrow_mono('a, flft, ref_initialized_(r_ref));
                    res
                }
            }

            #[inline]
            fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::Iter<'a, T>>.own(t, self0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::Iter<'a, T>>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
            //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::Iter<'a, T>>.own(t, self1);
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open <slice::iter::Iter<'a, T>>.own(t, self0);
                //@ assert [_]array_share::<T>('a, t, self0.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, it_len); }
                let advance = cmp::min(len!(self), n);
                // SAFETY: By construction, `advance` does not exceed `self.len()`.
                unsafe { self.post_inc_start/*@::<'a, T, 'a>@*/(advance) };
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close_Iter_own_with_len::<'a, T>(t, self1, it_len - advance);
                let rem = NonZero::new(n - advance);
                /*@
                {
                    match rem {
                        Option::None => {}
                        Option::Some(nz) => {
                            close usize_own(t, nz.get());
                            std::num::close_NonZero_own::<usize>(t, nz);
                        }
                    }
                    close <std::option::Option<std::num::NonZero<usize>>>.own(t, rem);
                    close_tuple_0_own(t);
                    close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Ok(std_tuple_0_ {}));
                    close_tuple_0_own(t);
                }
                @*/
                rem.map_or(Ok(()), Err)
            }

            #[inline]
            fn last(mut self) -> Option<&'a T>
            //@ req thread_token(?t) &*& <slice::iter::Iter<'a, T>>.own(t, self);
            //@ ens thread_token(t) &*& <std::option::Option<&'a T>>.own(t, result);
            //@ on_unwind_ens false;
            {
                //@ open <slice::iter::Iter<'a, T>>.own(t, ?self0);
                //@ assert [_]array_share::<T>('a, t, self0.ptr.as_ptr(), ?it_len);
                //@ close Iter_own_len::<'a, T>(t, self0, it_len);
                let r = self.next_back/*@::<'a, T, 'a>@*/();
                /*@
                {
                    open Iter_own_len::<'a, T>(t, _, _);
                    match r {
                        Option::None => {
                            close <std::option::Option<&'a T>>.own(t, std::option::Option::None);
                        }
                        Option::Some(v) => {
                            close_ref_own::<'a, T>(v);
                            close <std::option::Option<&'a T>>.own(t, std::option::Option::Some(v));
                        }
                    }
                }
                @*/
                r
            }

            #[inline]
            fn fold<B, F>(self, init: B, mut f: F) -> B
                where
                    F: FnMut(B, Self::Item) -> B,
            //@ req thread_token(?t) &*& <slice::iter::Iter<'a, T>>.own(t, self) &*& <B>.own(t, init) &*& <F>.own(t, f);
            //@ ens thread_token(t) &*& <B>.own(t, result);
            //@ on_unwind_ens thread_token(t);
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open <slice::iter::Iter<'a, T>>.own(t, ?self0);
                //@ assert [_]array_share::<T>('a, t, self0.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, it_len); }
                //@ open_points_to(&self);
                //@ points_to_limits(&self.ptr);
                if is_empty!(self) {
                    //@ close [1/2]slice::iter::Iter_ptr::<'a, T>(&self, _);
                    return init;
                }
                //@ close [1/2]slice::iter::Iter_ptr::<'a, T>(&self, _);
                let mut acc = init;
                let mut i = 0;
                let n = len!(self);
                //@ assert lifetime_token(?flft);
                loop {
                    /*@ inv thread_token(t) &*& lifetime_token(flft) &*& 0 <= i &*& i < it_len &*& n == it_len &*&
                            [1/2](*(&self)).ptr |-> self0.ptr &*& [1/2](*(&self)).end_or_len |-> self0.end_or_len &*&
                            [_]array_share::<T>('a, t, self0.ptr.as_ptr(), it_len) &*&
                            iter_valid::<T>(self0.ptr, self0.end_or_len, it_len) == true &*&
                            <B>.own(t, acc) &*& *(&f) |-> ?cur_f &*& <F>.own(t, cur_f); @*/
                    //@ array_share_split::<T>('a, t, self0.ptr.as_ptr(), it_len, i);
                    //@ leak array_share::<T>('a, t, self0.ptr.as_ptr(), i);
                    //@ open array_share::<T>('a, t, self0.ptr.as_ptr() + i, it_len - i);
                    //@ if std::mem::size_of::<T>() > 0 { iter_valid_adv::<T>(self0.ptr, self0.end_or_len, it_len, i); } else { std::ptr::NonNull_Sized_as_ptr(self0.ptr); }
                    // SAFETY: the loop iterates `i in 0..len`, which always is in bounds of
                    // the slice allocation
                    //@ let q = lifetime_token_trade(flft, 1, 'a);
                    //@ produce_type_interp::<T>();
                    //@ let x_ref = precreate_ref(self0.ptr.as_ptr() + i);
                    //@ init_ref_share::<T>('a, t, x_ref);
                    //@ leak type_interp::<T>();
                    //@ open_frac_borrow('a, ref_initialized_(x_ref), q/2);
                    //@ open [?f_x]ref_initialized_::<T>(x_ref)();
                    //@ close_ref_own::<'a, T>(x_ref);
                    //@ std::close_tuple_2_own::<B, &'a T>(t, std_tuple_2_::<B, &'a T> { 0: acc, 1: x_ref });
                    acc = f(acc, unsafe { &*self.ptr.add(i).as_ptr() });
                    //@ close [f_x]ref_initialized_::<T>(x_ref)();
                    //@ close_frac_borrow(f_x, ref_initialized_(x_ref));
                    //@ lifetime_token_trade_back(q, 'a);
                    // SAFETY: `i` can't overflow since it'll only reach usize::MAX if the
                    // slice had that length, in which case we'll break out of the loop
                    // after the increment
                    i = unsafe { i.unchecked_add(1) };
                    if i == n {
                        break;
                    }
                }
                //@ close [1/2]slice::iter::Iter_ptr::<'a, T>(&self, _);
                //@ close [1/2]slice::iter::Iter_end_or_len::<'a, T>(&self, _);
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
            //@ req thread_token(?t) &*& <slice::iter::Iter<'a, T>>.own(t, self) &*& <F>.own(t, f);
            //@ ens thread_token(t);
            //@ on_unwind_ens thread_token(t);
            {
                //@ open <slice::iter::Iter<'a, T>>.own(t, ?self0);
                //@ assert [_]array_share::<T>('a, t, self0.ptr.as_ptr(), ?it_len0);
                //@ close Iter_own_len::<'a, T>(t, self0, it_len0);
                //@ assert lifetime_token(?flft);
                loop {
                    /*@ inv thread_token(t) &*& lifetime_token(flft) &*& *(&self) |-> ?cur_s &*& Iter_own_len::<'a, T>(t, cur_s, ?cur_len) &*&
                            *(&f) |-> ?cur_f &*& <F>.own(t, cur_f); @*/
                    match self.next/*@::<'a, T, 'a>@*/() {
                        Some(x) => {
                            //@ let q = lifetime_token_trade(flft, 1, 'a);
                            //@ open_frac_borrow('a, ref_initialized_(x), q/2);
                            //@ open [?f_x]ref_initialized_::<T>(x)();
                            //@ close_ref_own::<'a, T>(x);
                            //@ std::verifast::close_tuple_1_own::<&'a T>(t, std_tuple_1_::<&'a T> { 0: x });
                            f(x);
                            //@ close [f_x]ref_initialized_::<T>(x)();
                            //@ close_frac_borrow(f_x, ref_initialized_(x));
                            //@ lifetime_token_trade_back(q, 'a);
                            //@ open_tuple_0_own(t);
                        }
                        _ => break,
                    }
                }
                //@ open Iter_own_len::<'a, T>(t, _, _);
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
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& Iter_own_len::<'a, T>(t, self0, ?len0) &*& <P>.own(t, predicate);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& [_]Iter_own_len::<'a, T>(t, self1, _) &*& match result { Option::None => true, Option::Some(idx) => 0 <= idx &*& idx < len0 };
            //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& [_]Iter_own_len::<'a, T>(t, self1, _);
            /*@
            safety_proof {
                open <slice::iter::Iter<'a, T>>.own(_t, ?self0);
                assert [_]array_share::<T>('a, _t, self0.ptr.as_ptr(), ?len0);
                close Iter_own_len::<'a, T>(_t, self0, len0);
                let result = call();
                open [_]Iter_own_len::<'a, T>(_t, ?self1, _);
                close <slice::iter::Iter<'a, T>>.own(_t, self1);
                match result {
                    Option::None => {
                        close <std::option::Option<usize>>.own(_t, std::option::Option::None);
                    }
                    Option::Some(idx) => {
                        close usize_own(_t, idx);
                        close <std::option::Option<usize>>.own(_t, std::option::Option::Some(idx));
                    }
                }
            }
            @*/
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open Iter_own_len::<'a, T>(t, self0, len0);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, len0); }
                let n = len!(self);
                //@ close Iter_own_len::<'a, T>(t, self0, len0);
                //@ close_points_to(self);
                let mut i = 0;
                //@ assert lifetime_token(?flft);
                loop {
                    /*@ inv thread_token(t) &*& lifetime_token(flft) &*& 0 <= i &*& i <= len0 &*& n == len0 &*& len0 <= usize::MAX &*&
                            *self |-> ?cur_s &*& Iter_own_len::<'a, T>(t, cur_s, len0 - i) &*&
                            *(&predicate) |-> ?cur_p &*& <P>.own(t, cur_p); @*/
                    match self.next/*@::<'a, T, 'a>@*/() {
                        Some(x) => {
                            //@ let q = lifetime_token_trade(flft, 1, 'a);
                            //@ open_frac_borrow('a, ref_initialized_(x), q/2);
                            //@ open [?f_x]ref_initialized_::<T>(x)();
                            //@ close_ref_own::<'a, T>(x);
                            //@ std::verifast::close_tuple_1_own::<&'a T>(t, std_tuple_1_::<&'a T> { 0: x });
                            let cond = predicate(x);
                            //@ close [f_x]ref_initialized_::<T>(x)();
                            //@ close_frac_borrow(f_x, ref_initialized_(x));
                            //@ lifetime_token_trade_back(q, 'a);
                            //@ open bool_own(t, cond);
                            if cond {
                                // SAFETY: we are guaranteed to be in bounds by the loop invariant:
                                // when `i >= n`, `self.next()` returns `None` and the loop breaks.
                                unsafe { assert_unchecked(i < n) };
                                //@ leak Iter_own_len::<'a, T>(t, _, _);
                                return Some(i);
                            }
                            i += 1;
                        }
                        _ => break,
                    }
                }
                //@ leak Iter_own_len::<'a, T>(t, _, _);
                None
            }

            // We override the default implementation, which uses `try_fold`,
            // because this simple implementation generates less LLVM IR and is
            // faster to compile. Also, the `assume` avoids a bounds check.
            #[inline]
            fn rposition<P>(&mut self, mut predicate: P) -> Option<usize> where
                P: FnMut(Self::Item) -> bool,
                Self: Sized + ExactSizeIterator + DoubleEndedIterator
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& Iter_own_len::<'a, T>(t, self0, ?len0) &*& <P>.own(t, predicate);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& [_]Iter_own_len::<'a, T>(t, self1, _) &*& match result { Option::None => true, Option::Some(idx) => 0 <= idx &*& idx < len0 };
            //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& [_]Iter_own_len::<'a, T>(t, self1, _);
            /*@
            safety_proof {
                open <slice::iter::Iter<'a, T>>.own(_t, ?self0);
                assert [_]array_share::<T>('a, _t, self0.ptr.as_ptr(), ?len0);
                close Iter_own_len::<'a, T>(_t, self0, len0);
                let result = call();
                open [_]Iter_own_len::<'a, T>(_t, ?self1, _);
                close <slice::iter::Iter<'a, T>>.own(_t, self1);
                match result {
                    Option::None => {
                        close <std::option::Option<usize>>.own(_t, std::option::Option::None);
                    }
                    Option::Some(idx) => {
                        close usize_own(_t, idx);
                        close <std::option::Option<usize>>.own(_t, std::option::Option::Some(idx));
                    }
                }
            }
            @*/
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open Iter_own_len::<'a, T>(t, self0, len0);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, len0); }
                let n = len!(self);
                //@ close Iter_own_len::<'a, T>(t, self0, len0);
                //@ close_points_to(self);
                let mut i = n;
                //@ assert lifetime_token(?flft);
                loop {
                    /*@ inv thread_token(t) &*& lifetime_token(flft) &*& 0 <= i &*& i <= len0 &*& n == len0 &*& len0 <= usize::MAX &*&
                            *self |-> ?cur_s &*& Iter_own_len::<'a, T>(t, cur_s, i) &*&
                            *(&predicate) |-> ?cur_p &*& <P>.own(t, cur_p); @*/
                    match self.next_back/*@::<'a, T, 'a>@*/() {
                        Some(x) => {
                            i -= 1;
                            //@ let q = lifetime_token_trade(flft, 1, 'a);
                            //@ open_frac_borrow('a, ref_initialized_(x), q/2);
                            //@ open [?f_x]ref_initialized_::<T>(x)();
                            //@ close_ref_own::<'a, T>(x);
                            //@ std::verifast::close_tuple_1_own::<&'a T>(t, std_tuple_1_::<&'a T> { 0: x });
                            let cond = predicate(x);
                            //@ close [f_x]ref_initialized_::<T>(x)();
                            //@ close_frac_borrow(f_x, ref_initialized_(x));
                            //@ lifetime_token_trade_back(q, 'a);
                            //@ open bool_own(t, cond);
                            if cond {
                                // SAFETY: `i` must be lower than `n` since it starts at `n`
                                // and is only decreasing.
                                unsafe { assert_unchecked(i < n) };
                                //@ leak Iter_own_len::<'a, T>(t, _, _);
                                return Some(i);
                            }
                        }
                        _ => break,
                    }
                }
                //@ leak Iter_own_len::<'a, T>(t, _, _);
                None
            }

            #[inline]
            #[safety::requires(idx < len!(self))]
            unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a T
            //@ req (*self).ptr |-> ?ptr0 &*& (*self).end_or_len |-> ?eol0 &*& [_]array_share::<T>('a, ?t, ptr0.as_ptr(), ?it_len) &*& iter_valid::<T>(ptr0, eol0, it_len) == true &*& 0 <= idx &*& idx < it_len;
            //@ ens (*self).ptr |-> ptr0 &*& (*self).end_or_len |-> eol0 &*& [_](<T>.share('a, t, result)) &*& ref_origin(result) == ref_origin(ptr0.as_ptr() + idx);
            //@ on_unwind_ens false;
            {
                //@ assert lifetime_token(?flft);
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ array_share_split::<T>('a, t, ptr0.as_ptr(), it_len, idx);
                //@ leak array_share::<T>('a, t, ptr0.as_ptr(), idx);
                //@ open array_share::<T>('a, t, ptr0.as_ptr() + idx, it_len - idx);
                //@ close slice_ptr_valid::<T>(ptr0.as_ptr(), it_len);
                //@ open slice_ptr_valid::<T>(ptr0.as_ptr(), it_len);
                //@ ptr_range_split_limits::<T>(ptr0.as_ptr(), it_len, idx);
                //@ let q = lifetime_token_trade(flft, 1, 'a);
                //@ produce_type_interp::<T>();
                //@ let r_ref = precreate_ref(ptr0.as_ptr() + idx);
                //@ init_ref_share::<T>('a, t, r_ref);
                //@ leak type_interp::<T>();
                //@ open_frac_borrow('a, ref_initialized_(r_ref), q/2);
                //@ open [?f_r]ref_initialized_::<T>(r_ref)();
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
                let r = unsafe { & * self.ptr.as_ptr().add(idx) };
                //@ close [f_r]ref_initialized_::<T>(r_ref)();
                //@ close_frac_borrow(f_r, ref_initialized_(r_ref));
                //@ lifetime_token_trade_back(q, 'a);
                //@ frac_borrow_mono('a, flft, ref_initialized_(r_ref));
                r
            }

            $($extra)*
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, T> DoubleEndedIterator for $name<'a, T> {
            #[inline]
            fn next_back(&mut self) -> Option<&'a T>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& Iter_own_len::<'a, T>(t, self0, ?len0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& if len0 == 0 { Iter_own_len::<'a, T>(t, self1, 0) &*& result == std::option::Option::None } else { Iter_own_len::<'a, T>(t, self1, len0 - 1) &*& result == std::option::Option::Some(?r) &*& [_](<T>.share('a, t, r)) &*& [_]frac_borrow('a, ref_initialized_(r)) };
            //@ on_unwind_ens false;
            /*@
            safety_proof {
                open <slice::iter::Iter<'a, T>>.own(_t, ?self0);
                assert [_]array_share::<T>('a, _t, self0.ptr.as_ptr(), ?len0);
                close Iter_own_len::<'a, T>(_t, self0, len0);
                let result = call();
                open Iter_own_len::<'a, T>(_t, ?self1, _);
                close <slice::iter::Iter<'a, T>>.own(_t, self1);
                match result {
                    Option::None => {
                        close <std::option::Option<&'a T>>.own(_t, std::option::Option::None);
                    }
                    Option::Some(r) => {
                        close_ref_own::<'a, T>(r);
                        close <std::option::Option<&'a T>>.own(_t, std::option::Option::Some(r));
                    }
                }
            }
            @*/
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open Iter_own_len::<'a, T>(t, self0, len0);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, len0); }
                // could be implemented with slices, but this avoids bounds checks

                // SAFETY: The call to `next_back_unchecked`
                // is safe since we check if the iterator is empty first.
                unsafe {
                    //@ points_to_limits(&(*self).ptr);
                    //@ if std::mem::size_of::<T>() > 0 { let _pr = precreate_ref(&(*self).ptr); init_ref_readonly(_pr, 1/2); }
                    if is_empty!(self) {
                        //@ if std::mem::size_of::<T>() > 0 { assert ref_readonly_end_token(?_pr, &(*self).ptr, _); end_ref_readonly(_pr); }
                        //@ close slice::iter::Iter_ptr::<'a, T>(self, _);
                        //@ close Iter_own_len::<'a, T>(t, self0, 0);
                        //@ close_points_to(self);
                        None
                    } else {
                        //@ if std::mem::size_of::<T>() > 0 { assert ref_readonly_end_token(?_pr, &(*self).ptr, _); end_ref_readonly(_pr); }
                        //@ assert lifetime_token(?flft);
                        //@ close slice::iter::Iter_ptr::<'a, T>(self, _);
                        let r = self.next_back_unchecked/*@::<'a, T, 'a>@*/();
                        //@ close_points_to(self);
                        //@ assert *self |-> ?self1;
                        //@ close Iter_own_len::<'a, T>(t, self1, len0 - 1);
                        //@ let q = lifetime_token_trade(flft, 1, 'a);
                        //@ open_frac_borrow('a, ref_initialized_(r), q/2);
                        //@ open [?f_r]ref_initialized_::<T>(r)();
                        let res = Some(&*r);
                        //@ close [f_r]ref_initialized_::<T>(r)();
                        //@ close_frac_borrow(f_r, ref_initialized_(r));
                        //@ lifetime_token_trade_back(q, 'a);
                        res
                    }
                }
            }

            #[inline]
            fn nth_back(&mut self, n: usize) -> Option<&'a T>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::Iter<'a, T>>.own(t, self0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::Iter<'a, T>>.own(t, self1) &*& <std::option::Option<&'a T>>.own(t, result);
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open <slice::iter::Iter<'a, T>>.own(t, self0);
                //@ assert [_]array_share::<T>('a, t, self0.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, it_len); }
                if n >= len!(self) {
                    // This iterator is now empty.
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::ptr_cell_to_usize_cell::<T>(&(*self).end_or_len); } else { iter_valid_dec::<T>(self0.ptr, self0.end_or_len, it_len, it_len); std::ptr::ptr_cell_to_nonnull_cell::<T>(&(*self).end_or_len); }
                    if_zst!(mut self,
                        len => *len = 0,
                        end => *end = self.ptr,
                    );
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_cell_to_ptr_cell::<T>(&(*self).end_or_len); } else { std::ptr::nonnull_cell_to_ptr_cell::<T>(&(*self).end_or_len); }
                    //@ close slice::iter::Iter_end_or_len::<'a, T>(self, _);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ std::ptr::NonNull_Sized_as_ptr(self1.ptr);
                    //@ close array_share::<T>('a, t, self1.ptr.as_ptr(), 0);
                    //@ leak array_share::<T>('a, t, self1.ptr.as_ptr(), 0);
                    //@ close_Iter_own_with_len::<'a, T>(t, self1, 0);
                    //@ close <std::option::Option<&'a T>>.own(t, std::option::Option::None);
                    return None;
                }
                // SAFETY: We are in bounds. `pre_dec_end` does the right thing even for ZSTs.
                //@ assert lifetime_token(?flft);
                unsafe {
                    self.pre_dec_end/*@::<'a, T, 'a>@*/(n);
                    let r = self.next_back_unchecked/*@::<'a, T, 'a>@*/();
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ close_Iter_own_with_len::<'a, T>(t, self1, it_len - n - 1);
                    //@ let q = lifetime_token_trade(flft, 1, 'a);
                    //@ open_frac_borrow('a, ref_initialized_(r), q/2);
                    //@ open [?f_r]ref_initialized_::<T>(r)();
                    //@ close_ref_own::<'a, T>(r);
                    //@ close <std::option::Option<&'a T>>.own(t, std::option::Option::Some(r));
                    let res = Some(&*r);
                    //@ close [f_r]ref_initialized_::<T>(r)();
                    //@ close_frac_borrow(f_r, ref_initialized_(r));
                    //@ lifetime_token_trade_back(q, 'a);
                    res
                }
            }

            #[inline]
            fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::Iter<'a, T>>.own(t, self0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::Iter<'a, T>>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
            //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::Iter<'a, T>>.own(t, self1);
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open <slice::iter::Iter<'a, T>>.own(t, self0);
                //@ assert [_]array_share::<T>('a, t, self0.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, it_len); }
                let advance = cmp::min(len!(self), n);
                // SAFETY: By construction, `advance` does not exceed `self.len()`.
                unsafe { self.pre_dec_end/*@::<'a, T, 'a>@*/(advance) };
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close_Iter_own_with_len::<'a, T>(t, self1, it_len - advance);
                let rem = NonZero::new(n - advance);
                /*@
                {
                    match rem {
                        Option::None => {}
                        Option::Some(nz) => {
                            close usize_own(t, nz.get());
                            std::num::close_NonZero_own::<usize>(t, nz);
                        }
                    }
                    close <std::option::Option<std::num::NonZero<usize>>>.own(t, rem);
                    close_tuple_0_own(t);
                    close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Ok(std_tuple_0_ {}));
                    close_tuple_0_own(t);
                }
                @*/
                rem.map_or(Ok(()), Err)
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
                (& []).into_iter()
            }
        }
    };
    (
        struct $name:ident -> *mut T,
        &'a mut T,
        mut,
        {mut},
        as_mut,
        each_mut,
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
            unsafe fn next_back_unchecked(&mut self) -> &'a mut T
            //@ req thread_token(?t) &*& (*self).ptr |-> ?ptr0 &*& (*self).end_or_len |-> ?eol0 &*& mut_arr::<'a, T>(t, ptr0.as_ptr(), ?it_len) &*& iter_valid::<T>(ptr0, eol0, it_len) == true &*& 0 < it_len;
            //@ ens thread_token(t) &*& (*self).ptr |-> ptr0 &*& (*self).end_or_len |-> ?eol1 &*& mut_arr::<'a, T>(t, ptr0.as_ptr(), it_len - 1) &*& iter_valid::<T>(ptr0, eol1, it_len - 1) == true &*& full_borrow('a, <T>.full_borrow_content(t, result));
            //@ on_unwind_ens false;
            {
                //@ assert lifetime_token(?flft);
                // SAFETY: the caller promised it's not empty, so
                // the offsetting is in-bounds and there's an element to return.
                unsafe {
                    let mut nn = self.pre_dec_end/*@::<'a, T, 'a>@*/(1);
                    //@ open mut_arr::<'a, T>(t, nn.as_ptr(), 1);
                    //@ let q = lifetime_token_trade(flft, 1, 'a);
                    //@ array_fbc_1_to_elem_fb::<T>('a, t, nn.as_ptr());
                    //@ lifetime_token_trade_back(q, 'a);
                    nn.as_mut()
                }
            }

            // Helper function for creating a slice from the iterator.
            #[inline(always)]
            unsafe fn make_slice(&self) -> &'a [T]
            //@ req thread_token(?t) &*& [?f](*self).ptr |-> ?ptr &*& [f](*self).end_or_len |-> ?eol &*& [_]array_share::<T>(?k, t, ptr.as_ptr(), ?it_len) &*& iter_valid::<T>(ptr, eol, it_len) == true;
            //@ ens thread_token(t) &*& [f](*self).ptr |-> ptr &*& [f](*self).end_or_len |-> eol &*& [_](<[T]>.share(k, t, result));
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(ptr, eol, it_len); }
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
            //@ req thread_token(?t) &*& (*self).ptr |-> ?ptr0 &*& (*self).end_or_len |-> ?eol0 &*& mut_arr::<'a, T>(t, ptr0.as_ptr(), ?it_len) &*& iter_valid::<T>(ptr0, eol0, it_len) == true &*& 0 <= offset &*& offset <= it_len;
            //@ ens thread_token(t) &*& (*self).ptr |-> ?ptr1 &*& (*self).end_or_len |-> ?eol1 &*& result == ptr0 &*& mut_arr::<'a, T>(t, ptr0.as_ptr(), offset) &*& mut_arr::<'a, T>(t, ptr1.as_ptr(), it_len - offset) &*& iter_valid::<T>(ptr1, eol1, it_len - offset) == true;
            //@ on_unwind_ens false;
            {
                //@ assert lifetime_token(?flft);
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open mut_arr::<'a, T>(t, ptr0.as_ptr(), it_len);
                //@ let q = lifetime_token_trade(flft, 1, 'a);
                //@ array_fbc_split::<T>('a, t, ptr0.as_ptr(), it_len, offset);
                //@ lifetime_token_trade_back(q, 'a);
                //@ std::ptr::NonNull_Sized_as_ptr(ptr0);
                let old = self.ptr;

                // SAFETY: the caller guarantees that `offset` doesn't exceed `self.len()`,
                // so this new pointer is inside `self` and thus guaranteed to be non-null.
                unsafe {
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::ptr_cell_to_usize_cell::<T>(&(*self).end_or_len); } else { iter_valid_adv::<T>(ptr0, eol0, it_len, offset); std::ptr::ptr_cell_to_nonnull_cell::<T>(&(*self).end_or_len); }
                    if_zst!(mut self,
                        // Using the intrinsic directly avoids emitting a UbCheck
                        len => *len = crate::intrinsics::unchecked_sub(*len, offset),
                        _end => self.ptr = self.ptr.add(offset),
                    );
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_cell_to_ptr_cell::<T>(&(*self).end_or_len); } else { std::ptr::nonnull_cell_to_ptr_cell::<T>(&(*self).end_or_len); }
                    //@ close slice::iter::IterMut_end_or_len::<'a, T>(self, _);
                }
                //@ close mut_arr::<'a, T>(t, ptr0.as_ptr(), offset);
                //@ assert (*self).ptr |-> ?ptr1;
                //@ close mut_arr::<'a, T>(t, ptr1.as_ptr(), it_len - offset);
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
            //@ req thread_token(?t) &*& (*self).ptr |-> ?ptr0 &*& (*self).end_or_len |-> ?eol0 &*& mut_arr::<'a, T>(t, ptr0.as_ptr(), ?it_len) &*& iter_valid::<T>(ptr0, eol0, it_len) == true &*& 0 <= offset &*& offset <= it_len;
            //@ ens thread_token(t) &*& (*self).ptr |-> ptr0 &*& (*self).end_or_len |-> ?eol1 &*& mut_arr::<'a, T>(t, result.as_ptr(), offset) &*& mut_arr::<'a, T>(t, ptr0.as_ptr(), it_len - offset) &*& iter_valid::<T>(ptr0, eol1, it_len - offset) == true &*& result.as_ptr() == ptr0.as_ptr() + (it_len - offset);
            //@ on_unwind_ens false;
            {
                //@ assert lifetime_token(?flft);
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open mut_arr::<'a, T>(t, ptr0.as_ptr(), it_len);
                //@ let q = lifetime_token_trade(flft, 1, 'a);
                //@ array_fbc_split::<T>('a, t, ptr0.as_ptr(), it_len, it_len - offset);
                //@ lifetime_token_trade_back(q, 'a);
                //@ std::ptr::NonNull_Sized_as_ptr(ptr0);
                //@ if std::mem::size_of::<T>() == 0 { std::ptr::ptr_cell_to_usize_cell::<T>(&(*self).end_or_len); } else { iter_valid_dec::<T>(ptr0, eol0, it_len, offset); std::ptr::ptr_cell_to_nonnull_cell::<T>(&(*self).end_or_len); }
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
                //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_cell_to_ptr_cell::<T>(&(*self).end_or_len); } else { std::ptr::nonnull_cell_to_ptr_cell::<T>(&(*self).end_or_len); }
                //@ close slice::iter::IterMut_end_or_len::<'a, T>(self, _);
                //@ close mut_arr::<'a, T>(t, r.as_ptr(), offset);
                //@ close mut_arr::<'a, T>(t, ptr0.as_ptr(), it_len - offset);
                r
            }
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<T> ExactSizeIterator for $name<'_, T> {
            #[inline(always)]
            fn len(&self) -> usize
            //@ req thread_token(?t) &*& [_](<slice::iter::IterMut<'_0, T>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k);
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open slice::iter::IterMut_share::<'_0, T>()(k, t, self);
                //@ assert [_]exists::<slice::iter::IterMut<'_0, T>>(?s);
                //@ assert [_]array_share::<T>(k, t, s.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(s.ptr, s.end_or_len, it_len); }
                //@ open_frac_borrow(k, IterMut_shared::<'_0, T>(self, s), q);
                //@ open [?f]IterMut_shared::<'_0, T>(self, s)();
                let r = len!(self);
                //@ close [f]IterMut_shared::<'_0, T>(self, s)();
                //@ close_frac_borrow(f, IterMut_shared::<'_0, T>(self, s));
                r
            }

            #[inline(always)]
            fn is_empty(&self) -> bool
            //@ req thread_token(?t) &*& [_](<slice::iter::IterMut<'_0, T>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k);
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open slice::iter::IterMut_share::<'_0, T>()(k, t, self);
                //@ assert [_]exists::<slice::iter::IterMut<'_0, T>>(?s);
                //@ assert [_]array_share::<T>(k, t, s.ptr.as_ptr(), ?it_len);
                //@ open_frac_borrow(k, IterMut_shared::<'_0, T>(self, s), q);
                //@ open [?f]IterMut_shared::<'_0, T>(self, s)();
                //@ points_to_limits(&(*self).ptr);
                //@ if std::mem::size_of::<T>() > 0 { let _pr = precreate_ref(&(*self).ptr); init_ref_readonly(_pr, 1/2); }
                let r = is_empty!(self);
                //@ if std::mem::size_of::<T>() > 0 { assert ref_readonly_end_token(?_pr, &(*self).ptr, _); end_ref_readonly(_pr); }
                //@ close [f]slice::iter::IterMut_ptr::<'_0, T>(self, _);
                //@ close [f]IterMut_shared::<'_0, T>(self, s)();
                //@ close_frac_borrow(f, IterMut_shared::<'_0, T>(self, s));
                r
            }
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, T> Iterator for $name<'a, T> {
            type Item = &'a mut T;

            #[inline]
            fn next(&mut self) -> Option<&'a mut T>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& IterMut_own_len::<'a, T>(t, self0, ?len0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& if len0 == 0 { IterMut_own_len::<'a, T>(t, self1, 0) &*& result == std::option::Option::None } else { IterMut_own_len::<'a, T>(t, self1, len0 - 1) &*& result == std::option::Option::Some(?r) &*& full_borrow('a, <T>.full_borrow_content(t, r)) };
            //@ on_unwind_ens false;
            /*@
            safety_proof {
                open <slice::iter::IterMut<'a, T>>.own(_t, ?self0);
                assert [_]exists::<usize>(?len0);
                close IterMut_own_len::<'a, T>(_t, self0, len0);
                let result = call();
                open IterMut_own_len::<'a, T>(_t, ?self1, ?len1);
                close_IterMut_own_with_len::<'a, T>(_t, self1, len1);
                match result {
                    Option::None => {
                        close <std::option::Option<&'a mut T>>.own(_t, std::option::Option::None);
                    }
                    Option::Some(r) => {
                        close_ref_mut_own::<'a, T>(_t, r);
                        close <std::option::Option<&'a mut T>>.own(_t, std::option::Option::Some(r));
                    }
                }
            }
            @*/
            {
                //@ assert lifetime_token(?flft);
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open IterMut_own_len::<'a, T>(t, self0, len0);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, len0); }
                // intentionally not using the helpers because this is
                // one of the most mono'd things in the library.

                let ptr = self.ptr;
                let end_or_len = self.end_or_len;
                // SAFETY: See inner comments. (For some reason having multiple
                // block breaks inlining this -- if you can fix that please do!)
                unsafe {
                    if T::IS_ZST {
                        let len = end_or_len.addr();
                        if len == 0 {
                            //@ close_points_to(self);
                            //@ close IterMut_own_len::<'a, T>(t, self0, 0);
                            return None;
                        }
                        // SAFETY: just checked that it's not zero, so subtracting one
                        // cannot wrap.  (Ideally this would be `checked_sub`, which
                        // does the same thing internally, but as of 2025-02 that
                        // doesn't optimize quite as small in MIR.)
                        self.end_or_len = without_provenance_mut(len.unchecked_sub(1));
                        //@ std::ptr::NonNull_Sized_as_ptr(ptr);
                    } else {
                        // SAFETY: by type invariant, the `end_or_len` field is always
                        // non-null for a non-ZST pointee.  (This transmute ensures we
                        // get `!nonnull` metadata on the load of the field.)
                        if ptr == crate::intrinsics::transmute::<*mut T, NonNull<T>>(end_or_len) {
                            //@ close_points_to(self);
                            //@ close IterMut_own_len::<'a, T>(t, self0, 0);
                            return None;
                        }
                        // SAFETY: since it's not empty, per the check above, moving
                        // forward one keeps us inside the slice, and this is valid.
                        //@ iter_valid_adv::<T>(ptr, end_or_len, len0, 1);
                        self.ptr = ptr.add(1);
                    }
                    //@ let q = lifetime_token_trade(flft, 1, 'a);
                    //@ array_fbc_split::<T>('a, t, ptr.as_ptr(), len0, 1);
                    //@ array_fbc_1_to_elem_fb::<T>('a, t, ptr.as_ptr());
                    //@ lifetime_token_trade_back(q, 'a);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ close IterMut_own_len::<'a, T>(t, self1, len0 - 1);
                    // SAFETY: Now that we know it wasn't empty and we've moved past
                    // the first one (to avoid giving a duplicate `&mut` next time),
                    // we can give out a reference to it.
                    Some({ptr}.as_mut())
                }
            }

            fn next_chunk<const N:usize>(&mut self) -> Result<[&'a mut T; N], crate::array::IntoIter<&'a mut T, N>> {
                if T::IS_ZST || len!(self) < N {
                    return crate::array::iter_next_chunk(self);
                }

                // SAFETY: the check above ensures len >= N
                unsafe {
                    let r = self
                        .post_inc_start(N)
                        .cast_array() // NonNull<T> -> NonNull<[T; N]>
                        // SAFETY: post_inc_start(N) insures we don't return overlapping `&mut`s
                        .as_mut() // NonNull<[T; N]> -> &{mut} [T; N]
                        .each_mut(); // must convert &{mut} [T; N] to [&{mut} T; N]

                    Ok(r)
                }
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>)
            //@ req thread_token(?t) &*& [_](<slice::iter::IterMut<'a, T>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& result.1 == std::option::Option::Some(result.0);
            //@ on_unwind_ens false;
            /*@
            safety_proof {
                let result = call();
                close usize_own(t, result.0);
                close usize_own(t, result.0);
                close <std::option::Option<usize>>.own(t, std::option::Option::Some(result.0));
                std::close_tuple_2_own::<usize, std::option::Option<usize>>(t, result);
                close slice::iter::IterMut_size_hint_post::<'a, T>()(k, t, self, result);
                leak slice::iter::IterMut_size_hint_post::<'a, T>()(k, t, self, result);
            }
            @*/
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open slice::iter::IterMut_share::<'a, T>()(k, t, self);
                //@ assert [_]exists::<slice::iter::IterMut<'a, T>>(?s);
                //@ assert [_]array_share::<T>(k, t, s.ptr.as_ptr(), ?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(s.ptr, s.end_or_len, it_len); }
                //@ open_frac_borrow(k, IterMut_shared::<'a, T>(self, s), q);
                //@ open [?f]IterMut_shared::<'a, T>(self, s)();
                let exact = len!(self);
                //@ close [f]IterMut_shared::<'a, T>(self, s)();
                //@ close_frac_borrow(f, IterMut_shared::<'a, T>(self, s));
                (exact, Some(exact))
            }

            #[inline]
            fn count(self) -> usize
            //@ req thread_token(?t) &*& <slice::iter::IterMut<'a, T>>.own(t, self);
            //@ ens thread_token(t);
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open <slice::iter::IterMut<'a, T>>.own(t, self);
                //@ assert [_]exists::<usize>(?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self.ptr, self.end_or_len, it_len); }
                //@ leak full_borrow('a, array_fbc::<T>(t, self.ptr.as_ptr(), it_len));
                len!(self)
            }

            #[inline]
            fn nth(&mut self, n: usize) -> Option<&'a mut T>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::IterMut<'a, T>>.own(t, self0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::IterMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut T>>.own(t, result);
            //@ on_unwind_ens false;
            {
                //@ assert lifetime_token(?flft);
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open <slice::iter::IterMut<'a, T>>.own(t, self0);
                //@ assert [_]exists::<usize>(?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, it_len); }
                if n >= len!(self) {
                    // This iterator is now empty.
                    //@ let q = lifetime_token_trade(flft, 1, 'a);
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::NonNull_Sized_as_ptr(self0.ptr); array_fbc_split::<T>('a, t, self0.ptr.as_ptr(), it_len, 0); leak full_borrow('a, array_fbc::<T>(t, self0.ptr.as_ptr() + 0, it_len)); std::ptr::ptr_cell_to_usize_cell::<T>(&(*self).end_or_len); } else { array_fbc_split::<T>('a, t, self0.ptr.as_ptr(), it_len, it_len); leak full_borrow('a, array_fbc::<T>(t, self0.ptr.as_ptr(), it_len)); iter_valid_adv::<T>(self0.ptr, self0.end_or_len, it_len, it_len); std::ptr::ptr_cell_to_nonnull_cell::<T>(&(*self).end_or_len); }
                    //@ lifetime_token_trade_back(q, 'a);
                    if_zst!(mut self,
                        len => *len = 0,
                        end => self.ptr = *end,
                    );
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_cell_to_ptr_cell::<T>(&(*self).end_or_len); } else { std::ptr::nonnull_cell_to_ptr_cell::<T>(&(*self).end_or_len); }
                    //@ close slice::iter::IterMut_end_or_len::<'a, T>(self, _);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ std::ptr::NonNull_Sized_as_ptr(self1.ptr);
                    //@ close_IterMut_own_with_len::<'a, T>(t, self1, 0);
                    //@ close <std::option::Option<&'a mut T>>.own(t, std::option::Option::None);
                    return None;
                }
                // SAFETY: We are in bounds. `post_inc_start` does the right thing even for ZSTs.
                unsafe {
                    //@ close mut_arr::<'a, T>(t, self0.ptr.as_ptr(), it_len);
                    self.post_inc_start/*@::<'a, T, 'a>@*/(n);
                    //@ open mut_arr::<'a, T>(t, self0.ptr.as_ptr(), n);
                    //@ leak full_borrow('a, array_fbc::<T>(t, self0.ptr.as_ptr(), n));
                    let mut nn = self.post_inc_start/*@::<'a, T, 'a>@*/(1);
                    //@ open mut_arr::<'a, T>(t, nn.as_ptr(), 1);
                    //@ let q = lifetime_token_trade(flft, 1, 'a);
                    //@ array_fbc_1_to_elem_fb::<T>('a, t, nn.as_ptr());
                    //@ lifetime_token_trade_back(q, 'a);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ open mut_arr::<'a, T>(t, self1.ptr.as_ptr(), it_len - n - 1);
                    //@ close_IterMut_own_with_len::<'a, T>(t, self1, it_len - n - 1);
                    let r = nn.as_mut();
                    //@ close_ref_mut_own::<'a, T>(t, r);
                    //@ close <std::option::Option<&'a mut T>>.own(t, std::option::Option::Some(r));
                    Some(r)
                }
            }

            #[inline]
            fn advance_by(&mut self, n: usize) -> Result<(), NonZero<usize>>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::IterMut<'a, T>>.own(t, self0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::IterMut<'a, T>>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
            //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::IterMut<'a, T>>.own(t, self1);
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open <slice::iter::IterMut<'a, T>>.own(t, self0);
                //@ assert [_]exists::<usize>(?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, it_len); }
                let advance = cmp::min(len!(self), n);
                // SAFETY: By construction, `advance` does not exceed `self.len()`.
                //@ close mut_arr::<'a, T>(t, self0.ptr.as_ptr(), it_len);
                unsafe { self.post_inc_start/*@::<'a, T, 'a>@*/(advance) };
                //@ open mut_arr::<'a, T>(t, self0.ptr.as_ptr(), advance);
                //@ leak full_borrow('a, array_fbc::<T>(t, self0.ptr.as_ptr(), advance));
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ open mut_arr::<'a, T>(t, self1.ptr.as_ptr(), it_len - advance);
                //@ close_IterMut_own_with_len::<'a, T>(t, self1, it_len - advance);
                let rem = NonZero::new(n - advance);
                /*@
                {
                    match rem {
                        Option::None => {}
                        Option::Some(nz) => {
                            close usize_own(t, nz.get());
                            std::num::close_NonZero_own::<usize>(t, nz);
                        }
                    }
                    close <std::option::Option<std::num::NonZero<usize>>>.own(t, rem);
                    close_tuple_0_own(t);
                    close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Ok(std_tuple_0_ {}));
                    close_tuple_0_own(t);
                }
                @*/
                rem.map_or(Ok(()), Err)
            }

            #[inline]
            fn last(mut self) -> Option<&'a mut T>
            //@ req thread_token(?t) &*& <slice::iter::IterMut<'a, T>>.own(t, self);
            //@ ens thread_token(t) &*& <std::option::Option<&'a mut T>>.own(t, result);
            //@ on_unwind_ens false;
            {
                //@ open <slice::iter::IterMut<'a, T>>.own(t, ?self0);
                //@ assert [_]exists::<usize>(?it_len);
                //@ close IterMut_own_len::<'a, T>(t, self0, it_len);
                let r = self.next_back/*@::<'a, T, 'a>@*/();
                //@ open IterMut_own_len::<'a, T>(t, ?self1, ?rem_len);
                //@ leak full_borrow('a, array_fbc::<T>(t, self1.ptr.as_ptr(), rem_len));
                /*@
                {
                    match r {
                        Option::None => {
                            close <std::option::Option<&'a mut T>>.own(t, std::option::Option::None);
                        }
                        Option::Some(x) => {
                            close_ref_mut_own::<'a, T>(t, x);
                            close <std::option::Option<&'a mut T>>.own(t, std::option::Option::Some(x));
                        }
                    }
                }
                @*/
                r
            }

            #[inline]
            fn fold<B, F>(self, init: B, mut f: F) -> B
                where
                    F: FnMut(B, Self::Item) -> B,
            //@ req thread_token(?t) &*& <slice::iter::IterMut<'a, T>>.own(t, self) &*& <B>.own(t, init) &*& <F>.own(t, f);
            //@ ens thread_token(t) &*& <B>.own(t, result);
            //@ on_unwind_ens thread_token(t);
            {
                //@ assert lifetime_token(?flft);
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open <slice::iter::IterMut<'a, T>>.own(t, ?self0);
                //@ assert [_]exists::<usize>(?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, it_len); }
                //@ open_points_to(&self);
                //@ points_to_limits(&self.ptr);
                if is_empty!(self) {
                    //@ leak full_borrow('a, array_fbc::<T>(t, self0.ptr.as_ptr(), 0));
                    //@ close [1/2]slice::iter::IterMut_ptr::<'a, T>(&self, _);
                    return init;
                }
                //@ close [1/2]slice::iter::IterMut_ptr::<'a, T>(&self, _);
                //@ std::ptr::NonNull_Sized_as_ptr(self0.ptr);
                let mut acc = init;
                let mut i = 0;
                let n = len!(self);
                loop {
                    /*@ inv thread_token(t) &*& lifetime_token(flft) &*& 0 <= i &*& i < it_len &*& n == it_len &*&
                            [1/2](*(&self)).ptr |-> self0.ptr &*& [1/2](*(&self)).end_or_len |-> self0.end_or_len &*&
                            full_borrow('a, array_fbc::<T>(t, self0.ptr.as_ptr() + i, it_len - i)) &*&
                            iter_valid::<T>(self0.ptr, self0.end_or_len, it_len) == true &*&
                            <B>.own(t, acc) &*& *(&f) |-> ?cur_f &*& <F>.own(t, cur_f); @*/
                    //@ let q = lifetime_token_trade(flft, 1, 'a);
                    //@ array_fbc_split::<T>('a, t, self0.ptr.as_ptr() + i, it_len - i, 1);
                    //@ array_fbc_1_to_elem_fb::<T>('a, t, self0.ptr.as_ptr() + i);
                    //@ lifetime_token_trade_back(q, 'a);
                    //@ if std::mem::size_of::<T>() > 0 { iter_valid_adv::<T>(self0.ptr, self0.end_or_len, it_len, i); } else { std::ptr::NonNull_Sized_as_ptr(self0.ptr); }
                    // SAFETY: the loop iterates `i in 0..len`, which always is in bounds of
                    // the slice allocation
                    //@ close_ref_mut_own::<'a, T>(t, self0.ptr.as_ptr() + i);
                    //@ std::close_tuple_2_own::<B, &'a mut T>(t, std_tuple_2_::<B, &'a mut T> { 0: acc, 1: self0.ptr.as_ptr() + i });
                    acc = f(acc, unsafe { &mut *self.ptr.add(i).as_ptr() });
                    // SAFETY: `i` can't overflow since it'll only reach usize::MAX if the
                    // slice had that length, in which case we'll break out of the loop
                    // after the increment
                    //@ std::ptr::NonNull_Sized_as_ptr(self0.ptr);
                    //@ assert (self0.ptr.as_ptr() + i) + 1 == self0.ptr.as_ptr() + (i + 1);
                    i = unsafe { i.unchecked_add(1) };
                    if i == n {
                        //@ leak full_borrow('a, array_fbc::<T>(t, self0.ptr.as_ptr() + i, 0));
                        break;
                    }
                }
                //@ close [1/2]slice::iter::IterMut_ptr::<'a, T>(&self, _);
                //@ close [1/2]slice::iter::IterMut_end_or_len::<'a, T>(&self, _);
                acc
            }

            #[inline]
            fn for_each<F>(mut self, mut f: F)
            where
                Self: Sized,
                F: FnMut(Self::Item),
            //@ req thread_token(?t) &*& <slice::iter::IterMut<'a, T>>.own(t, self) &*& <F>.own(t, f);
            //@ ens thread_token(t);
            //@ on_unwind_ens thread_token(t);
            {
                //@ open <slice::iter::IterMut<'a, T>>.own(t, ?self0);
                //@ assert [_]exists::<usize>(?it_len0);
                //@ close IterMut_own_len::<'a, T>(t, self0, it_len0);
                loop {
                    /*@ inv thread_token(t) &*& *(&self) |-> ?cur_s &*& IterMut_own_len::<'a, T>(t, cur_s, ?cur_len) &*&
                            *(&f) |-> ?cur_f &*& <F>.own(t, cur_f); @*/
                    match self.next/*@::<'a, T, 'a>@*/() {
                        Some(x) => {
                            //@ close_ref_mut_own::<'a, T>(t, x);
                            //@ std::verifast::close_tuple_1_own::<&'a mut T>(t, std_tuple_1_::<&'a mut T> { 0: x });
                            f(x);
                            //@ open_tuple_0_own(t);
                        }
                        _ => break,
                    }
                }
                //@ open IterMut_own_len::<'a, T>(t, ?end_s, ?end_len);
                //@ leak full_borrow('a, array_fbc::<T>(t, end_s.ptr.as_ptr(), end_len));
            }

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

            #[inline]
            fn position<P>(&mut self, mut predicate: P) -> Option<usize> where
                Self: Sized,
                P: FnMut(Self::Item) -> bool,
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& IterMut_own_len::<'a, T>(t, self0, ?len0) &*& <P>.own(t, predicate);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& IterMut_own_len::<'a, T>(t, self1, _) &*& match result { Option::None => true, Option::Some(idx) => 0 <= idx &*& idx < len0 };
            //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& IterMut_own_len::<'a, T>(t, self1, _);
            /*@
            safety_proof {
                open <slice::iter::IterMut<'a, T>>.own(_t, ?self0);
                assert [_]exists::<usize>(?len0);
                close IterMut_own_len::<'a, T>(_t, self0, len0);
                let result = call();
                open IterMut_own_len::<'a, T>(_t, ?self1, ?len1);
                close_IterMut_own_with_len::<'a, T>(_t, self1, len1);
                match result {
                    Option::None => {
                        close <std::option::Option<usize>>.own(_t, std::option::Option::None);
                    }
                    Option::Some(idx) => {
                        close usize_own(_t, idx);
                        close <std::option::Option<usize>>.own(_t, std::option::Option::Some(idx));
                    }
                }
            }
            @*/
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open IterMut_own_len::<'a, T>(t, self0, len0);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, len0); }
                let n = len!(self);
                //@ close IterMut_own_len::<'a, T>(t, self0, len0);
                //@ close_points_to(self);
                let mut i = 0;
                loop {
                    /*@ inv thread_token(t) &*& 0 <= i &*& i <= len0 &*& n == len0 &*& len0 <= usize::MAX &*&
                            *self |-> ?cur_s &*& IterMut_own_len::<'a, T>(t, cur_s, len0 - i) &*&
                            *(&predicate) |-> ?cur_p &*& <P>.own(t, cur_p); @*/
                    match self.next/*@::<'a, T, 'a>@*/() {
                        Some(x) => {
                            //@ close_ref_mut_own::<'a, T>(t, x);
                            //@ std::verifast::close_tuple_1_own::<&'a mut T>(t, std_tuple_1_::<&'a mut T> { 0: x });
                            let cond = predicate(x);
                            //@ open bool_own(t, cond);
                            if cond {
                                // SAFETY: we are guaranteed to be in bounds by the loop invariant:
                                // when `i >= n`, `self.next()` returns `None` and the loop breaks.
                                unsafe { assert_unchecked(i < n) };
                                return Some(i);
                            }
                            i += 1;
                        }
                        _ => break,
                    }
                }
                None
            }

            #[inline]
            fn rposition<P>(&mut self, mut predicate: P) -> Option<usize> where
                P: FnMut(Self::Item) -> bool,
                Self: Sized + ExactSizeIterator + DoubleEndedIterator
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& IterMut_own_len::<'a, T>(t, self0, ?len0) &*& <P>.own(t, predicate);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& IterMut_own_len::<'a, T>(t, self1, _) &*& match result { Option::None => true, Option::Some(idx) => 0 <= idx &*& idx < len0 };
            //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& IterMut_own_len::<'a, T>(t, self1, _);
            /*@
            safety_proof {
                open <slice::iter::IterMut<'a, T>>.own(_t, ?self0);
                assert [_]exists::<usize>(?len0);
                close IterMut_own_len::<'a, T>(_t, self0, len0);
                let result = call();
                open IterMut_own_len::<'a, T>(_t, ?self1, ?len1);
                close_IterMut_own_with_len::<'a, T>(_t, self1, len1);
                match result {
                    Option::None => {
                        close <std::option::Option<usize>>.own(_t, std::option::Option::None);
                    }
                    Option::Some(idx) => {
                        close usize_own(_t, idx);
                        close <std::option::Option<usize>>.own(_t, std::option::Option::Some(idx));
                    }
                }
            }
            @*/
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open IterMut_own_len::<'a, T>(t, self0, len0);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, len0); }
                let n = len!(self);
                //@ close IterMut_own_len::<'a, T>(t, self0, len0);
                //@ close_points_to(self);
                let mut i = n;
                loop {
                    /*@ inv thread_token(t) &*& 0 <= i &*& i <= len0 &*& n == len0 &*& len0 <= usize::MAX &*&
                            *self |-> ?cur_s &*& IterMut_own_len::<'a, T>(t, cur_s, i) &*&
                            *(&predicate) |-> ?cur_p &*& <P>.own(t, cur_p); @*/
                    match self.next_back/*@::<'a, T, 'a>@*/() {
                        Some(x) => {
                            i -= 1;
                            //@ close_ref_mut_own::<'a, T>(t, x);
                            //@ std::verifast::close_tuple_1_own::<&'a mut T>(t, std_tuple_1_::<&'a mut T> { 0: x });
                            let cond = predicate(x);
                            //@ open bool_own(t, cond);
                            if cond {
                                // SAFETY: `i` must be lower than `n` since it starts at `n`
                                // and is only decreasing.
                                unsafe { assert_unchecked(i < n) };
                                return Some(i);
                            }
                        }
                        _ => break,
                    }
                }
                None
            }

            #[inline]
            #[safety::requires(idx < len!(self))]
            unsafe fn __iterator_get_unchecked(&mut self, idx: usize) -> &'a mut T
            //@ req thread_token(?t) &*& (*self).ptr |-> ?ptr0 &*& (*self).end_or_len |-> ?eol0 &*& [_]exists::<usize>(?it_len) &*& full_borrow('a, <T>.full_borrow_content(t, ptr0.as_ptr() + idx)) &*& iter_valid::<T>(ptr0, eol0, it_len) == true &*& 0 <= idx &*& idx < it_len;
            //@ ens thread_token(t) &*& (*self).ptr |-> ptr0 &*& (*self).end_or_len |-> eol0 &*& full_borrow('a, <T>.full_borrow_content(t, result)) &*& result == ptr0.as_ptr() + idx;
            //@ on_unwind_ens false;
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ close slice_ptr_valid::<T>(ptr0.as_ptr(), it_len);
                //@ open slice_ptr_valid::<T>(ptr0.as_ptr(), it_len);
                //@ ptr_range_split_limits::<T>(ptr0.as_ptr(), it_len, idx);
                unsafe { &mut * self.ptr.as_ptr().add(idx) }
            }

            $($extra)*
        }

        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, T> DoubleEndedIterator for $name<'a, T> {
            #[inline]
            fn next_back(&mut self) -> Option<&'a mut T>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& IterMut_own_len::<'a, T>(t, self0, ?len0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& if len0 == 0 { IterMut_own_len::<'a, T>(t, self1, 0) &*& result == std::option::Option::None } else { IterMut_own_len::<'a, T>(t, self1, len0 - 1) &*& result == std::option::Option::Some(?r) &*& full_borrow('a, <T>.full_borrow_content(t, r)) };
            //@ on_unwind_ens false;
            /*@
            safety_proof {
                open <slice::iter::IterMut<'a, T>>.own(_t, ?self0);
                assert [_]exists::<usize>(?len0);
                close IterMut_own_len::<'a, T>(_t, self0, len0);
                let result = call();
                open IterMut_own_len::<'a, T>(_t, ?self1, ?len1);
                close_IterMut_own_with_len::<'a, T>(_t, self1, len1);
                match result {
                    Option::None => {
                        close <std::option::Option<&'a mut T>>.own(_t, std::option::Option::None);
                    }
                    Option::Some(r) => {
                        close_ref_mut_own::<'a, T>(_t, r);
                        close <std::option::Option<&'a mut T>>.own(_t, std::option::Option::Some(r));
                    }
                }
            }
            @*/
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open IterMut_own_len::<'a, T>(t, self0, len0);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, len0); }
                unsafe {
                    //@ points_to_limits(&(*self).ptr);
                    //@ if std::mem::size_of::<T>() > 0 { let _pr = precreate_ref(&(*self).ptr); init_ref_readonly(_pr, 1/2); }
                    if is_empty!(self) {
                        //@ if std::mem::size_of::<T>() > 0 { assert ref_readonly_end_token(?_pr, &(*self).ptr, _); end_ref_readonly(_pr); }
                        //@ close slice::iter::IterMut_ptr::<'a, T>(self, _);
                        //@ close IterMut_own_len::<'a, T>(t, self0, 0);
                        //@ close_points_to(self);
                        None
                    } else {
                        //@ if std::mem::size_of::<T>() > 0 { assert ref_readonly_end_token(?_pr, &(*self).ptr, _); end_ref_readonly(_pr); }
                        //@ close slice::iter::IterMut_ptr::<'a, T>(self, _);
                        //@ close mut_arr::<'a, T>(t, self0.ptr.as_ptr(), len0);
                        let r = self.next_back_unchecked/*@::<'a, T, 'a>@*/();
                        //@ open mut_arr::<'a, T>(t, self0.ptr.as_ptr(), len0 - 1);
                        //@ close_points_to(self);
                        //@ assert *self |-> ?self1;
                        //@ close IterMut_own_len::<'a, T>(t, self1, len0 - 1);
                        Some(r)
                    }
                }
            }

            #[inline]
            fn nth_back(&mut self, n: usize) -> Option<&'a mut T>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::IterMut<'a, T>>.own(t, self0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::IterMut<'a, T>>.own(t, self1) &*& <std::option::Option<&'a mut T>>.own(t, result);
            //@ on_unwind_ens false;
            {
                //@ assert lifetime_token(?flft);
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open <slice::iter::IterMut<'a, T>>.own(t, self0);
                //@ assert [_]exists::<usize>(?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, it_len); }
                if n >= len!(self) {
                    // This iterator is now empty.
                    //@ let q = lifetime_token_trade(flft, 1, 'a);
                    //@ std::ptr::NonNull_Sized_as_ptr(self0.ptr);
                    //@ array_fbc_split::<T>('a, t, self0.ptr.as_ptr(), it_len, 0);
                    //@ leak full_borrow('a, array_fbc::<T>(t, self0.ptr.as_ptr() + 0, it_len));
                    //@ lifetime_token_trade_back(q, 'a);
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::ptr_cell_to_usize_cell::<T>(&(*self).end_or_len); } else { iter_valid_dec::<T>(self0.ptr, self0.end_or_len, it_len, it_len); std::ptr::ptr_cell_to_nonnull_cell::<T>(&(*self).end_or_len); }
                    if_zst!(mut self,
                        len => *len = 0,
                        end => *end = self.ptr,
                    );
                    //@ if std::mem::size_of::<T>() == 0 { std::ptr::usize_cell_to_ptr_cell::<T>(&(*self).end_or_len); } else { std::ptr::nonnull_cell_to_ptr_cell::<T>(&(*self).end_or_len); }
                    //@ close slice::iter::IterMut_end_or_len::<'a, T>(self, _);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ close_IterMut_own_with_len::<'a, T>(t, self1, 0);
                    //@ close <std::option::Option<&'a mut T>>.own(t, std::option::Option::None);
                    return None;
                }
                // SAFETY: We are in bounds. `pre_dec_end` does the right thing even for ZSTs.
                unsafe {
                    //@ close mut_arr::<'a, T>(t, self0.ptr.as_ptr(), it_len);
                    self.pre_dec_end/*@::<'a, T, 'a>@*/(n);
                    //@ open mut_arr::<'a, T>(t, ?dec_p, n);
                    //@ leak full_borrow('a, array_fbc::<T>(t, dec_p, n));
                    let r = self.next_back_unchecked/*@::<'a, T, 'a>@*/();
                    //@ open mut_arr::<'a, T>(t, self0.ptr.as_ptr(), it_len - n - 1);
                    //@ close_points_to(self);
                    //@ assert *self |-> ?self1;
                    //@ close_IterMut_own_with_len::<'a, T>(t, self1, it_len - n - 1);
                    //@ close_ref_mut_own::<'a, T>(t, r);
                    //@ close <std::option::Option<&'a mut T>>.own(t, std::option::Option::Some(r));
                    Some(r)
                }
            }

            #[inline]
            fn advance_back_by(&mut self, n: usize) -> Result<(), NonZero<usize>>
            //@ req thread_token(?t) &*& *self |-> ?self0 &*& <slice::iter::IterMut<'a, T>>.own(t, self0);
            //@ ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::IterMut<'a, T>>.own(t, self1) &*& <std::result::Result<(), std::num::NonZero<usize>>>.own(t, result);
            //@ on_unwind_ens thread_token(t) &*& *self |-> ?self1 &*& <slice::iter::IterMut<'a, T>>.own(t, self1);
            {
                //@ std::alloc::Layout_inv(std::alloc::Layout::new::<T>());
                //@ open_points_to(self);
                //@ open <slice::iter::IterMut<'a, T>>.own(t, self0);
                //@ assert [_]exists::<usize>(?it_len);
                //@ if std::mem::size_of::<T>() > 0 { iter_valid_offset_from::<T>(self0.ptr, self0.end_or_len, it_len); }
                let advance = cmp::min(len!(self), n);
                // SAFETY: By construction, `advance` does not exceed `self.len()`.
                //@ close mut_arr::<'a, T>(t, self0.ptr.as_ptr(), it_len);
                unsafe { self.pre_dec_end/*@::<'a, T, 'a>@*/(advance) };
                //@ open mut_arr::<'a, T>(t, ?dec_p, advance);
                //@ leak full_borrow('a, array_fbc::<T>(t, dec_p, advance));
                //@ open mut_arr::<'a, T>(t, self0.ptr.as_ptr(), it_len - advance);
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close_IterMut_own_with_len::<'a, T>(t, self1, it_len - advance);
                let rem = NonZero::new(n - advance);
                /*@
                {
                    match rem {
                        Option::None => {}
                        Option::Some(nz) => {
                            close usize_own(t, nz.get());
                            std::num::close_NonZero_own::<usize>(t, nz);
                        }
                    }
                    close <std::option::Option<std::num::NonZero<usize>>>.own(t, rem);
                    close_tuple_0_own(t);
                    close <std::result::Result<(), std::num::NonZero<usize>>>.own(t, std::result::Result::Ok(std_tuple_0_ {}));
                    close_tuple_0_own(t);
                }
                @*/
                rem.map_or(Ok(()), Err)
            }
        }

        #[stable(feature = "fused", since = "1.26.0")]
        impl<T> FusedIterator for $name<'_, T> {}

        #[unstable(feature = "trusted_len", issue = "37572")]
        unsafe impl<T> TrustedLen for $name<'_, T> {}

        #[stable(feature = "default_iters", since = "1.70.0")]
        impl<T> Default for $name<'_, T> {
            #[doc = concat!("# use core::slice::", stringify!($name), ";")]
            #[doc = concat!("let iter: ", stringify!($name<'_, u8>), " = Default::default();")]
            fn default() -> Self {
                (&mut []).into_iter()
            }
        }
    };
}

macro_rules! forward_iterator {
    (SplitN: $elem:ident, $iter_of:ty) => {
        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, $elem, P> Iterator for SplitN<'a, $elem, P>
        where
            P: FnMut(&T) -> bool,
        {
            type Item = $iter_of;

            #[inline]
            fn next(&mut self) -> Option<$iter_of>
            //@ req thread_token(currentThread) &*& *self |-> ?self0 &*& <slice::iter::SplitN<'a, T, P>>.own(currentThread, self0);
            //@ ens thread_token(currentThread) &*& *self |-> ?self1 &*& <slice::iter::SplitN<'a, T, P>>.own(currentThread, self1) &*& <std::option::Option<&'a [T]>>.own(currentThread, result);
            //@ on_unwind_ens thread_token(currentThread) &*& *self |-> ?self1 &*& <slice::iter::SplitN<'a, T, P>>.own(currentThread, self1);
            {
                //@ open slice::iter::SplitN_own::<'a, T, P>(currentThread, self0);
                //@ open_points_to(self);
                //@ close_points_to(&(*self).inner);
                let r = self.inner.next/*@::<&'a [T], slice::iter::Split<'a, T, P>, 'a>@*/();
                //@ open_points_to(&(*self).inner);
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close slice::iter::SplitN_own::<'a, T, P>(currentThread, self1);
                r
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>)
            //@ req thread_token(?t) &*& [_](<slice::iter::SplitN<'a, T, P>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& [_](<slice::iter::SplitN<'a, T, P>>.size_hint_post(k, t, self, result));
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);
            {
                //@ open slice::iter::SplitN_share::<'a, T, P>()(k, t, self);
                //@ produce_type_interp::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>();
                //@ let inner_ref = precreate_ref(&(*self).inner);
                //@ init_ref_share::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(k, t, inner_ref);
                //@ leak type_interp::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>();
                //@ open_frac_borrow(k, ref_initialized_(inner_ref), q/2);
                //@ open [?f_in]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(inner_ref)();
                //@ let_lft 'k = k;
                let r = self.inner.size_hint/*@::<&'a [T], slice::iter::Split<'a, T, P>, 'k>@*/();
                //@ close [f_in]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::Split<'a, T, P>>>(inner_ref)();
                //@ close_frac_borrow(f_in, ref_initialized_(inner_ref));
                //@ close slice::iter::SplitN_size_hint_post::<'a, T, P>()(k, t, self, r);
                //@ leak slice::iter::SplitN_size_hint_post::<'a, T, P>()(k, t, self, r);
                r
            }
        }

        #[stable(feature = "fused", since = "1.26.0")]
        impl<'a, $elem, P> FusedIterator for SplitN<'a, $elem, P> where P: FnMut(&T) -> bool {}
    };
    (RSplitN: $elem:ident, $iter_of:ty) => {
        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, $elem, P> Iterator for RSplitN<'a, $elem, P>
        where
            P: FnMut(&T) -> bool,
        {
            type Item = $iter_of;

            #[inline]
            fn next(&mut self) -> Option<$iter_of>
            //@ req thread_token(currentThread) &*& *self |-> ?self0 &*& <slice::iter::RSplitN<'a, T, P>>.own(currentThread, self0);
            //@ ens thread_token(currentThread) &*& *self |-> ?self1 &*& <slice::iter::RSplitN<'a, T, P>>.own(currentThread, self1) &*& <std::option::Option<&'a [T]>>.own(currentThread, result);
            //@ on_unwind_ens thread_token(currentThread) &*& *self |-> ?self1 &*& <slice::iter::RSplitN<'a, T, P>>.own(currentThread, self1);
            {
                //@ open slice::iter::RSplitN_own::<'a, T, P>(currentThread, self0);
                //@ open_points_to(self);
                //@ close_points_to(&(*self).inner);
                let r = self.inner.next/*@::<&'a [T], slice::iter::RSplit<'a, T, P>, 'a>@*/();
                //@ open_points_to(&(*self).inner);
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close slice::iter::RSplitN_own::<'a, T, P>(currentThread, self1);
                r
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>)
            //@ req thread_token(?t) &*& [_](<slice::iter::RSplitN<'a, T, P>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& [_](<slice::iter::RSplitN<'a, T, P>>.size_hint_post(k, t, self, result));
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);
            {
                //@ open slice::iter::RSplitN_share::<'a, T, P>()(k, t, self);
                //@ produce_type_interp::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>();
                //@ let inner_ref = precreate_ref(&(*self).inner);
                //@ init_ref_share::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(k, t, inner_ref);
                //@ leak type_interp::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>();
                //@ open_frac_borrow(k, ref_initialized_(inner_ref), q/2);
                //@ open [?f_in]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(inner_ref)();
                //@ let_lft 'k = k;
                let r = self.inner.size_hint/*@::<&'a [T], slice::iter::RSplit<'a, T, P>, 'k>@*/();
                //@ close [f_in]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplit<'a, T, P>>>(inner_ref)();
                //@ close_frac_borrow(f_in, ref_initialized_(inner_ref));
                //@ close slice::iter::RSplitN_size_hint_post::<'a, T, P>()(k, t, self, r);
                //@ leak slice::iter::RSplitN_size_hint_post::<'a, T, P>()(k, t, self, r);
                r
            }
        }

        #[stable(feature = "fused", since = "1.26.0")]
        impl<'a, $elem, P> FusedIterator for RSplitN<'a, $elem, P> where P: FnMut(&T) -> bool {}
    };
    (SplitNMut: $elem:ident, $iter_of:ty) => {
        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, $elem, P> Iterator for SplitNMut<'a, $elem, P>
        where
            P: FnMut(&T) -> bool,
        {
            type Item = $iter_of;

            #[inline]
            fn next(&mut self) -> Option<$iter_of>
            //@ req thread_token(currentThread) &*& *self |-> ?self0 &*& <slice::iter::SplitNMut<'a, T, P>>.own(currentThread, self0);
            //@ ens thread_token(currentThread) &*& *self |-> ?self1 &*& <slice::iter::SplitNMut<'a, T, P>>.own(currentThread, self1) &*& <std::option::Option<&'a mut [T]>>.own(currentThread, result);
            //@ on_unwind_ens thread_token(currentThread) &*& *self |-> ?self1 &*& <slice::iter::SplitNMut<'a, T, P>>.own(currentThread, self1);
            {
                //@ open slice::iter::SplitNMut_own::<'a, T, P>(currentThread, self0);
                //@ open_points_to(self);
                //@ close_points_to(&(*self).inner);
                let r = self.inner.next/*@::<&'a mut [T], slice::iter::SplitMut<'a, T, P>, 'a>@*/();
                //@ open_points_to(&(*self).inner);
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close slice::iter::SplitNMut_own::<'a, T, P>(currentThread, self1);
                r
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>)
            //@ req thread_token(?t) &*& [_](<slice::iter::SplitNMut<'a, T, P>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& [_](<slice::iter::SplitNMut<'a, T, P>>.size_hint_post(k, t, self, result));
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);
            {
                //@ open slice::iter::SplitNMut_share::<'a, T, P>()(k, t, self);
                //@ produce_type_interp::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>();
                //@ let inner_ref = precreate_ref(&(*self).inner);
                //@ init_ref_share::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(k, t, inner_ref);
                //@ leak type_interp::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>();
                //@ open_frac_borrow(k, ref_initialized_(inner_ref), q/2);
                //@ open [?f_in]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(inner_ref)();
                //@ let_lft 'k = k;
                let r = self.inner.size_hint/*@::<&'a mut [T], slice::iter::SplitMut<'a, T, P>, 'k>@*/();
                //@ close [f_in]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::SplitMut<'a, T, P>>>(inner_ref)();
                //@ close_frac_borrow(f_in, ref_initialized_(inner_ref));
                //@ close slice::iter::SplitNMut_size_hint_post::<'a, T, P>()(k, t, self, r);
                //@ leak slice::iter::SplitNMut_size_hint_post::<'a, T, P>()(k, t, self, r);
                r
            }
        }

        #[stable(feature = "fused", since = "1.26.0")]
        impl<'a, $elem, P> FusedIterator for SplitNMut<'a, $elem, P> where P: FnMut(&T) -> bool {}
    };
    (RSplitNMut: $elem:ident, $iter_of:ty) => {
        #[stable(feature = "rust1", since = "1.0.0")]
        impl<'a, $elem, P> Iterator for RSplitNMut<'a, $elem, P>
        where
            P: FnMut(&T) -> bool,
        {
            type Item = $iter_of;

            #[inline]
            fn next(&mut self) -> Option<$iter_of>
            //@ req thread_token(currentThread) &*& *self |-> ?self0 &*& <slice::iter::RSplitNMut<'a, T, P>>.own(currentThread, self0);
            //@ ens thread_token(currentThread) &*& *self |-> ?self1 &*& <slice::iter::RSplitNMut<'a, T, P>>.own(currentThread, self1) &*& <std::option::Option<&'a mut [T]>>.own(currentThread, result);
            //@ on_unwind_ens thread_token(currentThread) &*& *self |-> ?self1 &*& <slice::iter::RSplitNMut<'a, T, P>>.own(currentThread, self1);
            {
                //@ open slice::iter::RSplitNMut_own::<'a, T, P>(currentThread, self0);
                //@ open_points_to(self);
                //@ close_points_to(&(*self).inner);
                let r = self.inner.next/*@::<&'a mut [T], slice::iter::RSplitMut<'a, T, P>, 'a>@*/();
                //@ open_points_to(&(*self).inner);
                //@ close_points_to(self);
                //@ assert *self |-> ?self1;
                //@ close slice::iter::RSplitNMut_own::<'a, T, P>(currentThread, self1);
                r
            }

            #[inline]
            fn size_hint(&self) -> (usize, Option<usize>)
            //@ req thread_token(?t) &*& [_](<slice::iter::RSplitNMut<'a, T, P>>.share(?k, t, self)) &*& [?q]lifetime_token(k);
            //@ ens thread_token(t) &*& [q]lifetime_token(k) &*& <(usize, std::option::Option<usize>)>.own(t, result) &*& [_](<slice::iter::RSplitNMut<'a, T, P>>.size_hint_post(k, t, self, result));
            //@ on_unwind_ens thread_token(t) &*& [q]lifetime_token(k);
            {
                //@ open slice::iter::RSplitNMut_share::<'a, T, P>()(k, t, self);
                //@ produce_type_interp::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>();
                //@ let inner_ref = precreate_ref(&(*self).inner);
                //@ init_ref_share::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(k, t, inner_ref);
                //@ leak type_interp::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>();
                //@ open_frac_borrow(k, ref_initialized_(inner_ref), q/2);
                //@ open [?f_in]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(inner_ref)();
                //@ let_lft 'k = k;
                let r = self.inner.size_hint/*@::<&'a mut [T], slice::iter::RSplitMut<'a, T, P>, 'k>@*/();
                //@ close [f_in]ref_initialized_::<slice::iter::GenericSplitN<slice::iter::RSplitMut<'a, T, P>>>(inner_ref)();
                //@ close_frac_borrow(f_in, ref_initialized_(inner_ref));
                //@ close slice::iter::RSplitNMut_size_hint_post::<'a, T, P>()(k, t, self, r);
                //@ leak slice::iter::RSplitNMut_size_hint_post::<'a, T, P>()(k, t, self, r);
                r
            }
        }

        #[stable(feature = "fused", since = "1.26.0")]
        impl<'a, $elem, P> FusedIterator for RSplitNMut<'a, $elem, P> where P: FnMut(&T) -> bool {}
    };
}
